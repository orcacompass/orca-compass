// Orca MCP server: serves the built corpus (dist/corpus.json, and dist/conflicts.json and
// dist/products.json when present) to MCP clients over stdio. It also reads schema/rail-fact.schema.json
// at start, for the list of rail-fact facets, and will not start without it.
// Eight read-only tools: list_rails, lookup_code, search, compare_code, rail_profile, pending_changes, product_view, cite.
// Design: an unpublished project note (approved 2026-09-17); product_view: an unpublished project note
// section 4 and decision 7 (approved by the maintainer 2026-09-23). Zero dependencies.
//
// Run, after a build:   node scripts/build.mjs && node scripts/mcp.mjs
// Self-test:            node scripts/mcp.mjs --check   (runs the proposal's worked examples; exits 1 on failure)
// Register (Claude Code): claude mcp add orca -- node /absolute/path/to/scripts/mcp.mjs
//
// What this server does not serve: the Orca Core classes and their typed relations. corpus.json
// holds the two published shapes, a reason code and a rail fact, and a Core rail is projected into
// them by the build, so nothing here enumerates classes and a class added to
// schema/core.schema.json changes nothing in this file. dist/core.json is where an agent reads
// LifecycleState, Calendar, Message, Field, CodeSet, Instrument and the rest. Serving any of them
// through a tool means publishing a class into the entry shape, which is the maintainer's decision
// (an unpublished project note, decision 11).
// The one exception the maintainer approved (2026-09-23) is product_view, and it keeps the same rule: it
// reads dist/products.json, which the build derives from core.json, the way this server reads
// conflicts.json. It repeats the build's views and never walks a class or a link itself.
//
// Wire format: newline-delimited JSON-RPC 2.0 on stdin/stdout. Logs go to stderr only.
// Speaks both MCP eras: modern 2026-07-28 (per-request _meta, server/discover) and
// legacy 2025-11-25 and earlier (initialize handshake).
//
// HTTP mode (an unpublished project note, step 1): the same tools and answers over the
// Streamable HTTP transport, from one pinned release directory (an unpublished project note):
//   node scripts/mcp.mjs --http --release <release-dir> [--manifest-sha256 <pin>] [--port N]
//        [--base-url <url>] [--rate-limit <calls a minute>] [--feedback <text>] [--listen-all]
// It verifies the release as `node scripts/export.mjs --verify` does before serving, refuses to start
// on any failure, reads only the release's dist/ (never schema/ or this checkout's dist/), loads it
// once and never reloads. POST /mcp is the MCP endpoint, GET /healthz names the release. It has no
// sign-in of its own and binds 127.0.0.1 unless --listen-all is given. A hosting project wraps the
// exported createHandler (Web-standard Request in, Response out) with its own authorize hook.
// The citation base (record_url, cite) is --base-url or ORCA_PUBLIC_BASE, in either mode; unset, it
// stays https://orcacompass.com/.
import { readFileSync, statSync, existsSync, readdirSync, realpathSync } from "node:fs";
import { join, dirname, resolve, relative, sep } from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";
import { createInterface } from "node:readline";
import { spawn, spawnSync } from "node:child_process";
import { mkdtempSync, mkdirSync, copyFileSync, symlinkSync, writeFileSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { createHash } from "node:crypto";
import { createServer, request as httpRequest } from "node:http";

const ROOT = dirname(dirname(fileURLToPath(import.meta.url)));
// The dist/ this server reads: this checkout's for stdio, the release's own in HTTP mode (pinRelease).
let DIST = join(ROOT, "dist");
let CORPUS_FILE = join(DIST, "corpus.json");
// OC-6 source-conflict register, written by the same build. Optional: without it no answer names a conflict.
let CONFLICTS_FILE = join(DIST, "conflicts.json");
// Product views, written by the same build from core.json. Optional: without it no product is served.
let PRODUCTS_FILE = join(DIST, "products.json");
const SERVER_INFO = { name: "orca", title: "Orca payment rules corpus", version: "1.0.0" };
const MODERN = ["2026-07-28"];
const LEGACY = ["2025-11-25", "2025-06-18", "2025-03-26", "2024-11-05"];
const META = "io.modelcontextprotocol/";
const LIMITS = "Orca describes payment rules. It is not legal advice, it does not move money, and a reply from it does not authorize a payment, a reversal, or a compliance determination.";
const DRAFT_PREFIX = "DRAFT: written by an agent, checked by nobody";
const TIERS = { draft: 0, corroborated: 1, verified: 2 };
const CLASS_TEXT = {
  authoritative_primary: "an authoritative primary source (the governing body's own text)",
  public_primary: "a public primary source (an operator or regulator publication, not the rulebook itself)",
  secondary: "a secondary source (a bank guide, processor documentation, or industry reference)",
};
// Every corroboration in this corpus was made by an agent (scripts/corroborate.mjs, run by a validator
// session); only verified is a person's check. TIER_MEANING says so once in an answer that shows tier
// counts and no single record.
// A corroboration carried over by the 2026-09 Orca Core migration (scripts/migrate.mjs words its note
// this way): an agent checked the source against the record this one was split from, and nobody has
// re-read it for this record. This is the one pattern this server reads a carry by; --check fails if it
// matches no corroboration note in dist/core.json, so a reworded note cannot silently drop the caveat.
const CARRIED_NOTE = /^Carried over by the \d{4}-\d{2} Orca Core migration\b/;
const CARRY_WORDS = "carried over from the record it was split from in the 2026-09 migration and not re-read since";
const TIER_MEANING = "Corroborated means an agent checked the record against public sources (each record's own answer says how many sources on how many hosts); verified means a person checked it against the governing authority's text.";
// Decision (b), the maintainer 2026-10-19: a corroborated record whose every check predates 2026-10-04, the day
// docs/validator.md's rule "Every material part needs a source" took effect, says so. The build derives
// pre_rules_check (scripts/build.mjs, PRE_RULES_CUTOFF) and this server repeats it; a record that reaches
// this server without the field is derived the same way, so a hand-made record still answers. A label,
// not a demotion: no status here moves for it. --check compares the two derivations on every record.
const PRE_RULES_CUTOFF = "2026-10-04";
const PRE_RULES_WORDS = `checked before Orca's ${PRE_RULES_CUTOFF} source rules`;
const PRE_RULES_SAY = ` Every check on this record was made before Orca's ${PRE_RULES_CUTOFF} source rules, which require a source for every material part of a claim, and none has been repeated under them; an agent audit found checks of that age wrong or unsupported far more often than later ones, so weigh it as a lead until it is re-checked.`;
function derivePreRules(cur) {
  if (!cur || typeof cur !== "object") return null;
  const ks = Array.isArray(cur.corroboration) ? cur.corroboration : [];
  if (!ks.length) return null;
  return cur.status === "corroborated" && ks.every(k => !(String((k && k.checked_on) || "") >= PRE_RULES_CUTOFF));
}
const preRulesOf = r => r.pre_rules_check !== undefined ? r.pre_rules_check : derivePreRules(r.currency);
// list_rails counts, beside the corroborated count they qualify: corroborated records carrying the label.
const preRulesCount = recs => recs.filter(r => effStatus(r) === "corroborated" && preRulesOf(r) === true).length;
const preRulesText = n => n ? ` (${n} ${PRE_RULES_WORDS})` : "";
const INSTRUCTIONS = `Orca is a read-only corpus of payment rail reason codes (returns, rejects, return requests) and rail facts (how money moves on a rail: what is final, what can be undone, who decides), with sources, dates, trust status, and confidence on every answer. Trust tiers: draft (agent-written, unchecked), corroborated (checked by an agent, never by a person, against one or more named public sources; every answer says how many sources on how many distinct hosts, counted from the record's own source URLs, and the source class says how strong; a check the 2026-09 Orca Core migration carried over from the record a Core record was split from says so and was not re-read since), verified (checked against the governing authority's text by a human, the only tier that is a human check). Where the governing authority does not publish a spec, the record says so and rests on at least two independent published sources on different hosts. Every entry carries uid "<rail>:<id>", the name it goes by across the corpus, and related holds uids, so a link may cross rails. source_class is the strongest class among an entry's own sources, or null while nothing has checked it. status is the effective tier: an entry whose only sources are secondary and were last checked more than 24 months before the corpus snapshot reads as draft, with stored_status saying what it was recorded as. pre_rules_check is true on a corroborated record whose every check was made before ${PRE_RULES_CUTOFF}, the day Orca's validator rule that every material part of a claim needs a source took effect (false once it is checked otherwise, null while nothing is checked); its tier, trust and cite then say ${PRE_RULES_WORDS}, an agent audit found checks of that age wrong or unsupported far more often than later ones, the label moves no status, and one fresh check clears it. Drafts are returned and marked; pass min_status to exclude them. lookup_code and rail_profile also return boundaries: what the answer depends on and Orca does not hold, derived from the record itself (its own eligibility, a condition on a governing rule, an effective window that has not started or has ended, a governing text the corpus records as not published, or the record's own caveat naming a bank's terms, fraud, sanctions, a legal question or a country). Each says what Orca cannot determine, what the reader would have to know, and where in the record it was read from. An empty list means the record has nothing to qualify; it is not a claim that no condition exists anywhere. They also return conflicts: each place where public sources disagree on a claim the entry makes (id, question, status, and the resolution or, while unresolved, what would settle it), from the build's conflict register. Products: a product is built on a rail (Pix Automatico, PayTo) and has an authorisation, a lifecycle or a code set of its own; list_rails counts each rail's products, and list_rails with detail: true and rail_profile with a rail name them. list_rails answers compactly by default; the full answer is one argument away (detail: true). rail_profile with a rail and no facet answers with a compact index of its facts; pass facet for a fact in full. product_view with no arguments lists them, with rail lists that rail's, and with rail and product returns a summary of one (what it is, who can use it, how it is authorised, its states, its own code sets, its timings, its rule names by facet, what it inherits and the member trust split); pass detail ("rules", a facet, "unfaceted", "codes" or a rule uid) for full rule statements or code values. A product view has no status of its own: every member record carries its own, and many product records are drafts, so read the trust line first. A corroborated product member says the same as every other record: checked by an agent against N public sources on H hosts, and whether that check was carried over from the record it was split from in the 2026-09 migration and not re-read since, read from the member's own check in products.json. An inherited facet means no rule specific to the product is held; the rail's answer is linked and whether it applies to the product unchanged is not asserted, so never read it as the product's own answer. Every answer carries a provenance block (format_version, built, snapshot, commit, licence) and, on every per-record answer, record_url and a one-line cite built from the record's own uid, status, source class and sources; a product member's cite points at core.json by uid, with the source document and section the build carries onto it where one is held. cite(uids), up to 20 at a time, returns just that citation for any uid, never a statement, a summary or a code value; that includes any Core record in core.json (a Rule, an Exception, a Role, a lifecycle state, a mandate and the rest), cited by the record's own status, class, sources, host counts and carry, and a class that has no citation of its own (a rail record) says so. ${LIMITS}`;

const log = (...a) => console.error("[orca-mcp]", ...a);
const today = () => new Date().toISOString().slice(0, 10);
const isIso = s => typeof s === "string" && /^\d{4}-\d{2}-\d{2}$/.test(s);

// ---------- corpus loading ----------

let corpus = null;
let loadedMtime = 0;
let stale = false;
// HTTP mode: the verified release this process serves ({ dir, summary, hashes }), or null in stdio
// mode. Once set, nothing is read again from disk and current() never looks at a file's mtime.
let pinned = null;

// A dist file's text. In HTTP mode every byte parsed is first checked against the SHA-256 the
// verified manifest gives for it, so what is served is what was verified, not a later change.
function readText(file) {
  if (!pinned) return readFileSync(file, "utf8");
  const rel = relative(DIST, file).split(sep).join("/");
  const want = pinned.hashes.get(rel);
  if (!want) throw new Error(`dist/${rel} is not listed in the release manifest`);
  const buf = readFileSync(file);
  if (createHash("sha256").update(buf).digest("hex") !== want) throw new Error(`dist/${rel} changed after the release was verified`);
  return buf.toString("utf8");
}

function newestCorpusMtime(dir) {
  let max = 0;
  for (const e of readdirSync(dir, { withFileTypes: true })) {
    const p = join(dir, e.name);
    max = Math.max(max, e.isDirectory() ? newestCorpusMtime(p) : statSync(p).mtimeMs);
  }
  return max;
}

function load(data) {
  const rails = new Map(data.rails.map(m => [m.rail, m]));
  return {
    built: data.built, format_version: data.format_version ?? null, snapshot: data.snapshot ?? null,
    commit: data.commit ?? null, license: data.license ?? null,
    rails, entries: data.entries, facts: data.facts || [], conflicts: loadConflicts(), products: loadProducts(),
  };
}

// Product views, written by the same build (an unpublished project note). Optional: without the
// file no rail names a product and product_view answers with an error saying to build.
function loadProducts() {
  if (!existsSync(PRODUCTS_FILE)) { log("no dist/products.json; no product views are served"); return null; }
  try {
    const p = JSON.parse(readText(PRODUCTS_FILE));
    return { snapshot: p.snapshot, built: p.built, definition: p.definition, derivation: p.derivation, products: p.products || [], thin: p.thin || [], candidates: p.candidates || [], entry_classes: p.entry_classes || [] };
  } catch (e) { if (pinned) throw e; log(`could not read ${PRODUCTS_FILE} (${e.message}); no product views are served`); return null; }
}

// uid -> the conflicts that name it, each cut to what an answer needs. A missing or unreadable
// register means no conflicts are reported, and the log says so.
function loadConflicts() {
  const byUid = new Map();
  if (!existsSync(CONFLICTS_FILE)) { log("no dist/conflicts.json; answers name no source conflicts"); return byUid; }
  let reg;
  try { reg = JSON.parse(readText(CONFLICTS_FILE)); } catch (e) { if (pinned) throw e; log(`could not read ${CONFLICTS_FILE} (${e.message}); answers name no source conflicts`); return byUid; }
  for (const c of reg.conflicts || []) {
    const brief = { id: c.id, question: c.question, status: c.status, ...(c.status === "unresolved" ? { open: c.open } : { resolution: c.resolution ? { finding: c.resolution.finding, on: c.resolution.on } : null }) };
    for (const u of c.records || []) {
      if (!byUid.has(u)) byUid.set(u, []);
      byUid.get(u).push(brief);
    }
  }
  return byUid;
}
const conflictsOf = (db, uid) => db.conflicts?.get(uid) || [];
function conflictLines(list) {
  return list.map(c => `Source conflict (${c.status}) ${c.id}: ${c.question} ${c.status === "unresolved" ? `Public sources disagree; what would settle it: ${c.open}` : `${c.status === "superseded" ? "Superseded" : "Resolved"} ${c.resolution?.on}: ${c.resolution?.finding}`}`);
}

function current() {
  if (pinned) return corpus; // HTTP mode: loaded once from the verified release, never reloaded
  let st;
  try { st = statSync(CORPUS_FILE); } catch {
    if (corpus) { log(`${CORPUS_FILE} disappeared; serving the copy loaded earlier`); return corpus; }
    throw new Error("dist/corpus.json is missing. Run: node scripts/build.mjs");
  }
  if (st.mtimeMs !== loadedMtime) {
    try {
      corpus = load(JSON.parse(readFileSync(CORPUS_FILE, "utf8")));
      loadedMtime = st.mtimeMs;
      log(`loaded ${corpus.entries.length} records and ${corpus.facts.length} rail facts on ${corpus.rails.size} rails, built ${corpus.built}`);
      const src = join(ROOT, "corpus");
      stale = existsSync(src) && newestCorpusMtime(src) > st.mtimeMs;
      if (stale) log("warning: a file under corpus/ is newer than dist/corpus.json; run node scripts/build.mjs");
    } catch (e) {
      if (!corpus) throw e;
      log(`could not re-read ${CORPUS_FILE} (${e.message}); serving the copy loaded earlier`);
    }
  }
  return corpus;
}

// ---------- answer shaping ----------

const baseCode = id => id.split("@")[0];
const isDated = id => id.includes("@");

// currency.corroboration is a list of sources (multi-source rule, 2026-09-17).
// A record that cites the governing body as well as a bank guide is described by its strongest source.
const CLASS_RANK = { authoritative_primary: 0, public_primary: 1, secondary: 2 };
function sourcesOf(r) {
  const c = r.currency?.corroboration;
  return Array.isArray(c) ? c : c ? [c] : [];
}
// The host of a source URL: lowercased, without a leading www. Null where the URL has no host.
function sourceHost(u) {
  try { return new URL(String(u)).hostname.toLowerCase().replace(/^www\./, "") || null; } catch { return null; }
}
// How many public sources a record's corroboration list names and on how many distinct hosts, counted
// from the record's own list. Null where the list is empty or a source has no readable URL, so an
// answer never states a number it did not compute.
function agentCheck(r) {
  const ks = sourcesOf(r);
  if (!ks.length) return null;
  const hosts = new Set();
  for (const k of ks) { const h = sourceHost(k.source_url); if (!h) return null; hosts.add(h); }
  return checkWords(ks.length, hosts.size);
}
// The words for n sources on h hosts. Shared with a product member, whose counts the build derives and
// writes onto products.json as `check` (sources, hosts, carried), so a member reads as every record does.
function checkWords(n, h) {
  const hostText = `${h} host${h === 1 ? "" : "s"}`;
  return { sources: n, hosts: h, short: `${n} source${n === 1 ? "" : "s"} on ${hostText}`, long: `${n} public source${n === 1 ? "" : "s"} on ${hostText}` };
}
// The migration carry on a record's own corroboration list: null where none is a carry, else how many
// (all or some) and the words for a label and for a sentence.
function carryOf(r) {
  const ks = sourcesOf(r);
  return carryWords(ks.filter(k => k && typeof k.notes === "string" && CARRIED_NOTE.test(k.notes)).length, ks.length);
}
function carryWords(c, n) {
  if (!c) return null;
  const all = c === n;
  return {
    carried: c, of: n, all,
    short: all ? `, ${CARRY_WORDS}` : `, ${c} of ${n} carried over in the 2026-09 migration and not re-read since`,
    say: all ? ` No agent has re-read the source for this record: the check was carried over from the record it was split from in the 2026-09 migration and has not been repeated since.`
      : ` ${c} of its ${n} checks were carried over from the record it was split from in the 2026-09 migration and have not been re-read since.`,
  };
}
// A product member's or Core record's own check as the build writes it ({ sources, hosts, carried }, or
// null where the record holds no corroboration): the words for its counts, null where a source has no URL
// to read a host from (hosts null), so an answer never states a number the build could not compute.
const memberCheck = ck => ck ? { words: ck.hosts == null ? null : checkWords(ck.sources, ck.hosts), carry: carryWords(ck.carried, ck.sources) } : { words: null, carry: null };
const strongest = ks => ks.slice().sort((a, b) => (CLASS_RANK[a.source_class] ?? 9) - (CLASS_RANK[b.source_class] ?? 9))[0];
// effective_status and source_class are written by the build (FR-2). An entry that reaches this
// server without them falls back to what it stores, so a hand-made record still answers.
const effStatus = r => r.effective_status || r.currency.status;
const srcClass = r => r.source_class !== undefined ? r.source_class : (strongest(sourcesOf(r))?.source_class ?? null);
const className = k => String(k).replace(/_/g, " ");
// Tier and class read together: "corroborated (secondary)", "draft (no source yet)".
function tierText(r) {
  const s = effStatus(r);
  const c = srcClass(r);
  if (s === "draft") return c ? `draft (${className(c)} check gone stale)` : "draft (no source yet)";
  if (s === "corroborated") { const ck = agentCheck(r), cy = carryOf(r); return `corroborated by an agent${c ? ` (${className(c)})` : ""}${ck ? `, ${ck.short}` : ""}${cy ? cy.short : ""}${preRulesOf(r) === true ? `, ${PRE_RULES_WORDS}` : ""}`; }
  return c ? `${s} (${className(c)})` : s;
}
const STALE_PREFIX = "DRAFT: the only check on this entry has gone stale";
const NOT_PUBLIC = "The operator's own text is not the source for this record (it is not published, or not under terms Orca can use), so this record rests on independent published sources on different hosts; it never reaches high confidence and cannot be verified without a licensed or human check.";
// PS-2 (the maintainer, 2026-10-19): a primary_not_public record whose own checks include an operator or regulator
// publication (source class public_primary or authoritative_primary) lacks only the rulebook, and says so;
// one resting on secondary sources alone keeps the wording above. The site's tier() chooses the same way.
const NOT_PUBLIC_RULEBOOK = "The operator's rulebook is not the source for this record (it is not published, or not under terms Orca can use); an operator or regulator publication is among its sources, and it rests on independent published sources on different hosts. It never reaches high confidence and cannot be verified without a licensed or human check against the rulebook.";
const RULEBOOK_CLASSES = new Set(["public_primary", "authoritative_primary"]);
const notPublicLabel = cls => RULEBOOK_CLASSES.has(cls) ? "not from the operator's rulebook" : "not from operator's text";

// PS-11: what an answer depends on and Orca does not hold. The build derives this list from the
// record (its typed eligibility, a governing Rule's condition, an effective window, an unpublished
// governing text, or the record's own caveat) and writes it onto the entry; this server repeats it
// and never adds to it. An entry with nothing to qualify carries an empty list, and an older corpus
// with no boundaries field answers the same way: no boundary claimed.
const boundariesOf = r => Array.isArray(r.boundaries) ? r.boundaries : [];
// Two boundaries may ask the reader the same question from different evidence; the text says the
// question once and then each place it was read from.
function boundaryLines(list) {
  const groups = [];
  for (const b of list) {
    const g = groups.find(x => x.needs === b.needs);
    (g || groups[groups.push({ needs: b.needs, lines: [] }) - 1]).lines.push(b);
  }
  return groups.map(g => `  Orca cannot determine ${g.needs}. ${g.lines.map(b => `${b.detail} [${b.kind}, read from ${b.from}]`).join(" ")}`);
}

function notice(r) {
  const c = r.currency;
  if (c.status === "superseded") return c.superseded_by ? `SUPERSEDED: no longer in force; replaced by ${c.superseded_by}.` : "SUPERSEDED: no longer in force; the code was retired.";
  if (effStatus(r) === "draft") return c.status === "draft" ? `${DRAFT_PREFIX}.` : `${STALE_PREFIX}. ${r.effective_status_reason || ""}`.trim();
  return null;
}

function trust(r) {
  const c = r.currency;
  const conf = `Confidence ${r.basis.confidence}.`;
  let s;
  if (c.status === "draft") s = `${DRAFT_PREFIX}. Not corroborated against any source.`;
  else if (c.status === "corroborated") {
    const ks = sourcesOf(r);
    const best = strongest(ks);
    const each = ks.map(k => `${k.source_title} (${k.source_url}), ${CLASS_TEXT[k.source_class] || k.source_class}, checked ${k.checked_on} by ${k.checked_by}`).join("; ");
    const ck = agentCheck(r), cy = carryOf(r);
    s = `Corroborated: ${cy && cy.all ? "an agent checked the record this one was split from in the 2026-09 migration" : "checked by an agent"} against ${ck ? ck.long : `${ks.length} public source${ks.length === 1 ? "" : "s"}`}: ${each}. Not verified`;
    s += best && best.source_class === "authoritative_primary" ? " by a human." : "; not checked against the governing authority's own text.";
    if (cy) s += cy.say;
    if (preRulesOf(r) === true && effStatus(r) === "corroborated") s += PRE_RULES_SAY;
  } else if (c.status === "verified") s = `Verified on ${c.last_verified} by ${c.verified_by} against ${c.source_edition}.`;
  else s = notice(r);
  if (effStatus(r) !== c.status) s = `${STALE_PREFIX}. ${r.effective_status_reason || ""} ${s}`.replace(/\s+/g, " ").trim();
  if (isIso(c.effective_since) && c.effective_since > today()) s = `NOT YET IN FORCE: takes effect ${c.effective_since}. ${s}`;
  if (c.primary_not_public === true) s = `${s} ${RULEBOOK_CLASSES.has(srcClass(r)) ? NOT_PUBLIC_RULEBOOK : NOT_PUBLIC}`;
  return `${s} ${conf}`;
}

function railInfo(db, rail) {
  const m = db.rails.get(rail) || {};
  return { rail, rail_name: m.name, governing_authority: m.governing_authority, rail_snapshot: m.snapshot };
}

// ---------- citations (an unpublished project note, decisions 1, 2 and 6, approved 2026-09-24) ----------
// Everything here is read off corpus.json's own PROV fields and the entry itself; nothing is
// computed that the build did not already stamp on the file, and nothing is hand-kept.
// The base every record_url and cite line names. Unset, it is the current public site; a hosted run
// names its own (--base-url or ORCA_PUBLIC_BASE, setBase below). The files under it are the
// release's dist/, so the paths after the base are the same on any host that serves that release.
const DEFAULT_BASE = "https://orcacompass.com/";
let RECORD_HOST = DEFAULT_BASE;
// The build derives a record's published path from its uid alone (recordPath in scripts/build.mjs);
// this repeats the same rule rather than deriving it a second way.
const recordUrl = r => `${RECORD_HOST}data/records/${r.rail}/${r.id}.json`;
function provenanceOf(db) {
  return { format_version: db.format_version, built: db.built, snapshot: db.snapshot, commit: db.commit, license: db.license };
}
// A sha, a sha the build marked dirty, or "commit unknown" where git could not answer (PROV, build).
function shortCommit(commit) {
  if (!commit) return "commit unknown";
  const dirty = commit.endsWith("-dirty");
  const sha = dirty ? commit.slice(0, -"-dirty".length) : commit;
  return `commit ${sha.slice(0, 8)}${dirty ? "-dirty" : ""}`;
}
// The derived path to the corpus/ file a record came from, for the interim "reopen it yourself"
// answer (decision 5): git show <commit>:<source_path> in this checkout. Best effort; a dated id's
// history is not yet kept as its own file, so it names the current file that holds its lineage.
function sourcePath(r) {
  if (r.kind === "rail-fact") return `corpus/${r.rail}/profile/${baseCode(r.id)}.json`;
  return `corpus/${r.rail}/reason-codes/${baseCode(r.id)}.json`;
}
// The tier phrase a citation names. Superseded and a stale check (effective status moved off the
// stored one) are named explicitly, so a citation never implies a check that no longer holds.
function citeTier(r) {
  const s = effStatus(r), stored = r.currency.status;
  if (s === "superseded") return `superseded${r.currency.superseded_by ? `, superseded by ${r.currency.superseded_by}` : ""}`;
  if (s === "draft") {
    if (stored === "draft") return "draft, checked by nobody";
    const c = srcClass(r);
    return c ? `draft (${className(c)} check gone stale, stored ${stored})` : `draft (no source yet, stored ${stored})`;
  }
  const c = srcClass(r);
  if (s === "corroborated") { const ck = agentCheck(r), cy = carryOf(r); return `corroborated (${c ? className(c) : "source on file"}), checked by an agent against ${ck ? ck.long : "public sources"}${cy ? cy.short : ""}${preRulesOf(r) === true ? `, ${PRE_RULES_WORDS}` : ""}`; }
  return c ? `${s} (${className(c)})` : s;
}
function citeSources(r) {
  const ks = sourcesOf(r);
  return ks.length ? ks.map(k => `${k.source_url} (${className(k.source_class)}, checked ${k.checked_on})`).join("; ") : "no sources checked";
}
// One line, fixed shape, for a log or a design doc: uid, name, tier, effective dates, the build's
// own snapshot and commit, sources, the record's own url, and the licence. Proposal section 2.B.
function citeLine(db, r) {
  let head = `Orca ${r.uid} (${r.name}), ${citeTier(r)}, effective since ${r.currency.effective_since}`;
  if (isIso(r.currency.effective_since) && r.currency.effective_since > today()) head += `; takes effect ${r.currency.effective_since}`;
  if (isDated(r.id)) head += `; earlier meaning, in force until ${r.id.split("@")[1]}`;
  head += `; snapshot ${db.snapshot}, ${shortCommit(db.commit)}`;
  return `${head}. sources: ${citeSources(r)}. ${recordUrl(r)}. ${db.license?.spdx || "licence unknown"}.`;
}

// ---------- product member citations (an unpublished project note decision 3, approved 2026-09-24) ----------
// A product member (a Rule, Mandate, LifecycleState or CodeSet) has no file of its own under
// data/records/: it is reachable only inside core.json (decision 11 of Core v1), so its cite points
// there by uid instead of a record_url. The build carries each member's own RuleSource url, edition
// and section onto products.json (productData's memberSources, scripts/build.mjs), which is what
// lets this line name a document rather than only a uid.
let CORE_URL = `${RECORD_HOST}core.json`;
// An absolute http(s) URL with no query or fragment; the base always ends in one slash.
function setBase(url) {
  let u;
  try { u = new URL(String(url)); } catch { throw new Error(`base URL ${JSON.stringify(url)} is not an absolute URL`); }
  if (!/^https?:$/.test(u.protocol) || u.search || u.hash || u.username || u.password) throw new Error(`base URL ${JSON.stringify(url)} must be http or https, with no query, fragment or credentials`);
  RECORD_HOST = `${u.origin}${u.pathname.replace(/\/+$/, "")}/`;
  CORE_URL = `${RECORD_HOST}core.json`;
  return RECORD_HOST;
}
function memberCiteTier(r) {
  const s = r.status, stored = r.stored_status;
  if (s === "superseded") return "superseded";
  if (s === "draft") {
    if (stored === "draft") return "draft, checked by nobody";
    const c = r.source_class;
    return c ? `draft (${className(c)} check gone stale, stored ${stored})` : `draft (no source yet, stored ${stored})`;
  }
  const c = r.source_class;
  if (s === "corroborated") { const { words, carry } = memberCheck(r.check); return `corroborated (${c ? className(c) : "source on file"}${r.primary_not_public === true ? `, ${notPublicLabel(c)}` : ""}), checked by an agent against ${words ? words.long : "public sources"}${carry ? carry.short : ""}${r.pre_rules_check === true ? `, ${PRE_RULES_WORDS}` : ""}`; }
  return c ? `${s} (${className(c)})` : s;
}
const memberSourcesText = sources => (sources && sources.length)
  ? sources.map(s => `${s.name}${s.section ? `, ${s.section}` : ""} (${s.url}), ${s.edition}`).join("; ")
  : "see core.json";
function memberCite(db, r) {
  const head = `Orca ${r.uid} (${r.name}), ${memberCiteTier(r)}; snapshot ${db.snapshot}, ${shortCommit(db.commit)}`;
  return `${head}. sources: ${memberSourcesText(r.sources)}. ${CORE_URL} (record_locator ${r.uid}). ${db.license?.spdx || "licence unknown"}.`;
}
// A product member carries no file of its own, so record_url is core.json and record_locator is the
// uid to find inside it, never a statement in a cite answer (that would breach decision 11).
const withCite = (db, r) => ({ ...r, record_url: CORE_URL, record_locator: r.uid, cite: memberCite(db, r) });

// A uid among a product's own Core members (Rule, Mandate, LifecycleState, CodeSet or the
// TransactionType itself), for the cite tool. A reason code or rail fact is never looked up here:
// callTool tries db.entries and db.facts first, since those already have a proper record_url.
function findCoreMember(db, uid) {
  for (const p of db.products?.products || []) {
    if (p.uid === uid) return p.transaction_type;
    for (const list of [p.rules, p.mandates, p.states, p.code_sets, p.reason_codes]) {
      const hit = list.find(x => x.uid === uid);
      if (hit) return hit;
    }
  }
  return null;
}
// Any Core record, for the cite tool (cite(uids) returns the citation for any uid). A Rule, an
// Exception, a Role, a lifecycle state and the rest are published only inside dist/core.json, which this
// server reads for nothing else: one lookup by uid, no link walked, read on the first uid the corpus and
// the product views do not hold, and again if the file changes. It is cited as a product member is:
// memberCite over the record's own status, class, RuleSource sections and corroboration counts, which
// this repeats from core.json in the way the build derives a member's `check` (--check compares the two
// on every product member).
let CORE_FILE = join(DIST, "core.json");
let coreCache = { mtime: 0, byUid: null };
function coreIndex() {
  if (pinned) return coreCache.byUid; // HTTP mode: read once, at start, from the verified release
  let st;
  try { st = statSync(CORE_FILE); } catch { return null; }
  if (coreCache.byUid && coreCache.mtime === st.mtimeMs) return coreCache.byUid;
  try {
    const c = JSON.parse(readFileSync(CORE_FILE, "utf8"));
    coreCache = { mtime: st.mtimeMs, byUid: new Map((c.records || []).map(r => [r.uid, r])) };
    return coreCache.byUid;
  } catch (e) { log(`could not read ${CORE_FILE} (${e.message}); no Core record is cited beyond the product members`); return null; }
}
// A Core record as a product member reads: the same fields memberCite and tierLabel read, from the record itself.
function coreMemberOf(rec, idx) {
  const cur = rec.currency || {}, ks = Array.isArray(cur.corroboration) ? cur.corroboration : [];
  let check = null;
  if (ks.length) {
    const hosts = ks.map(k => sourceHost(idx.get(k.source)?.url));
    check = { sources: ks.length, hosts: hosts.every(Boolean) ? new Set(hosts).size : null, carried: ks.filter(k => k && typeof k.notes === "string" && CARRIED_NOTE.test(k.notes)).length };
  }
  const sources = (rec.relations || []).filter(l => l.type === "sourced_from").map(l => {
    const src = idx.get(l.to);
    return src && src.class === "RuleSource" ? { uid: src.uid, name: src.name, url: src.url, source_class: src.source_class, edition: src.edition, section: l.section || null } : null;
  }).filter(Boolean);
  return { uid: rec.uid, name: rec.name, class: rec.class, status: rec.effective_status || cur.status, stored_status: cur.status, source_class: rec.source_class ?? null, check, pre_rules_check: preRulesOf(rec), sources, ...(cur.primary_not_public === true ? { primary_not_public: true } : {}) };
}
// The classes that hold no assertion of their own to cite: a rail record (its name, authority and known
// gaps) and a source document (the thing the others cite). The answer says so, and for a source names
// the document, rather than refusing or inventing a tier.
function noCiteNote(rec) {
  if (rec.class === "Rail") return `${rec.uid} (${rec.name}) is a rail record: its name, authority and known gaps, not an assertion with a status or sources of its own, so it has no citation. Cite the rail's records or rail facts instead.`;
  if (rec.class === "RuleSource") return `${rec.uid} (${rec.name}) is a source document Orca cites, not an assertion with a status of its own, so it has no tier to cite. The document: ${rec.publisher || "publisher not recorded"}, ${rec.edition} (${rec.url}), ${className(rec.source_class)}. Cite the record that rests on it for a claim.`;
  return null;
}
// decision 5's interim (proposal section 3): reopening the exact version cited, for anyone holding
// this checkout. A missing or dirty commit says so rather than naming a sha that does not exist.
function reopenCmd(db, path) {
  if (!db.commit) return "reopen: the build's commit is unknown, so no exact git show command can be given";
  const sha = db.commit.endsWith("-dirty") ? db.commit.slice(0, -"-dirty".length) : db.commit;
  return `reopen: git show ${sha}:${path}`;
}

// Every per-record answer carries sources, confidence, currency, status and notice.
function answer(db, r, full) {
  const out = {
    notice: notice(r),
    ...railInfo(db, r.rail),
    uid: r.uid,
    id: r.id,
    code: baseCode(r.id),
    name: r.name,
    status: effStatus(r),
    stored_status: r.currency.status,
    source_class: srcClass(r),
    tier: tierText(r),
    effective_status_reason: r.effective_status_reason || null,
    pre_rules_check: preRulesOf(r),
    trust: trust(r),
    in_force: !(isIso(r.currency.effective_since) && r.currency.effective_since > today()) && r.currency.status !== "superseded",
    boundaries: boundariesOf(r),
    basis: r.basis,
    currency: r.currency,
    record_url: recordUrl(r),
    cite: citeLine(db, r),
  };
  if (full) out.record = r;
  else out.summary = r.summary.length > 240 ? r.summary.slice(0, 237) + "..." : r.summary;
  return out;
}

// The facets, in the order the rail-fact schema lists them. build.mjs reads the same enum
// (schema/rail-fact.schema.json, properties.facet.enum). In stdio mode this reads the schema and
// stops the server at start if it cannot (D11): a wrong or empty list would silently mislabel gaps
// and reject valid facets. In HTTP mode it reads them from the release instead (facetsFromRelease),
// so nothing outside the release is read. FACETS is filled in place before any tool is listed; the
// rail_profile input enum holds this same array.
const FACETS = [];
const facetListProblem = list => !Array.isArray(list) || !list.length || list.some(x => typeof x !== "string" || !x) || new Set(list).size !== list.length;
function loadFacets() {
  const file = join(ROOT, "schema", "rail-fact.schema.json");
  let list;
  try { list = JSON.parse(readFileSync(file, "utf8")).properties.facet.enum; } catch (e) {
    console.error(`[orca-mcp] cannot read the facet list from ${file}: ${e.message}. The server reads the rail-fact facets from that schema and will not start without them.`);
    process.exit(1);
  }
  if (facetListProblem(list)) {
    console.error(`[orca-mcp] ${file}: properties.facet.enum is not a non-empty list of distinct facet names (${JSON.stringify(list)}). The server will not start without it.`);
    process.exit(1);
  }
  return list;
}
// The release's own copy of the list: dist/compare.html carries the twelve facet rows in an
// orca-compare data block, and the build refuses to write that page unless those rows are the
// schema's enum in the schema's order (scripts/build.mjs, checkCompare and FACET_QUESTION). The
// page is in the manifest, so its bytes were verified with the rest. Every rail fact in corpus.json
// must use one of them, or the server will not start.
function facetsFromRelease(db) {
  const page = readText(join(DIST, "compare.html"));
  const m = /<script type="application\/json" id="orca-compare">([\s\S]*?)<\/script>/.exec(page);
  if (!m) throw new Error("dist/compare.html carries no orca-compare data block, so the release names no facet list");
  let rows;
  try { rows = JSON.parse(m[1].replace(/\\u003c/g, "<")).facets; } catch { throw new Error("dist/compare.html: its orca-compare data block is not valid JSON"); }
  const list = Array.isArray(rows) ? rows.map(r => Array.isArray(r) ? r[0] : null) : null;
  if (facetListProblem(list)) throw new Error(`dist/compare.html: the orca-compare facets are not a non-empty list of distinct facet names (${JSON.stringify(list)})`);
  const odd = db.facts.find(f => !list.includes(f.facet));
  if (odd) throw new Error(`dist/corpus.json: rail fact ${odd.uid} uses facet ${odd.facet}, which dist/compare.html does not list`);
  return list;
}
function setFacets(list) { FACETS.length = 0; FACETS.push(...list); }

// A rail fact answers one of the fixed questions (FACETS, from the schema). Same trust and currency handling as a code.
function factAnswer(db, f, full) {
  const out = {
    notice: notice(f),
    ...railInfo(db, f.rail),
    uid: f.uid,
    id: f.id,
    facet: f.facet,
    question: f.name,
    statement: f.statement,
    status: effStatus(f),
    stored_status: f.currency.status,
    source_class: srcClass(f),
    tier: tierText(f),
    effective_status_reason: f.effective_status_reason || null,
    pre_rules_check: preRulesOf(f),
    trust: trust(f),
    in_force: !(isIso(f.currency.effective_since) && f.currency.effective_since > today()) && f.currency.status !== "superseded",
    boundaries: boundariesOf(f),
    basis: f.basis,
    currency: f.currency,
    conflicts: conflictsOf(db, f.uid),
    record_url: recordUrl(f),
    cite: citeLine(db, f),
  };
  if (full) Object.assign(out, { details: f.details, exceptions: f.exceptions, applies_to: f.applies_to, caveat: f.caveat ?? null, related: f.related });
  return out;
}

// The opening of a statement for an index line: its first sentence, or the first two when the first
// is very short ("Yes."), and never more than 240 characters.
function opening(statement) {
  const sents = String(statement).replace(/\s+/g, " ").trim().split(/(?<=[.!?])\s+(?=[A-Z0-9"'(])/);
  let o = sents[0];
  for (let i = 1; o.length < 60 && i < sents.length; i++) o += " " + sents[i];
  return o.length > 240 ? o.slice(0, 237).replace(/\s+\S*$/, "") + "..." : o;
}

function factText(a) {
  const c = a.currency;
  const ks = Array.isArray(c.corroboration) ? c.corroboration : [];
  const lines = [
    a.notice,
    `${a.rail} ${a.facet}: ${a.question} (${a.rail_name}, ${a.governing_authority})`,
    a.statement,
  ];
  for (const d of a.details || []) lines.push(`  ${d.label}: ${d.value} [${d.rests_on}: ${d.citation}]`);
  if (a.exceptions?.length) lines.push(`  Exceptions: ${a.exceptions.join("; ")}`);
  if (a.applies_to) lines.push(`  Applies to: ${a.applies_to}`);
  if (a.caveat) lines.push(`  Worth knowing: ${a.caveat}`);
  lines.push(...boundaryLines(a.boundaries || []));
  lines.push(...conflictLines(a.conflicts || []));
  lines.push(`Status: ${a.tier}. ${a.trust}`);
  lines.push(`Sources: ${a.basis.sources}`);
  lines.push(`Effective since: ${c.effective_since}. Source edition: ${c.source_edition}. Last verified: ${c.last_verified || "never"}.${ks.length ? ` Corroboration source class${ks.length === 1 ? "" : "es"}: ${ks.map(k => k.source_class).join(", ")}.` : ""} Rail snapshot ${a.rail_snapshot}.`);
  lines.push(`Cite: ${a.cite}`);
  return lines.filter(Boolean).join("\n");
}

function envelope(db, body) {
  const env = { limits: LIMITS, corpus_built: db.built, provenance: provenanceOf(db), ...body };
  if (stale) env.build_warning = "A corpus file is newer than this build; answers may lag the source records.";
  return env;
}

function recordText(a) {
  const c = a.currency;
  const ks = Array.isArray(c.corroboration) ? c.corroboration : c.corroboration ? [c.corroboration] : [];
  return [
    a.notice,
    `${a.rail} ${a.id} (uid ${a.uid}): ${a.name} (${a.rail_name}, ${a.governing_authority})`,
    ...boundaryLines(a.boundaries || []),
    `Status: ${a.tier}. ${a.trust}`,
    `Sources: ${a.basis.sources}`,
    `Effective since: ${c.effective_since}. Source edition: ${c.source_edition}. Last verified: ${c.last_verified || "never"}. Superseded by: ${c.superseded_by || "none"}.${ks.length ? ` Corroboration source class${ks.length === 1 ? "" : "es"}: ${ks.map(k => k.source_class).join(", ")}.` : ""}`,
    `Rail snapshot ${a.rail_snapshot}.`,
    `Cite: ${a.cite}`,
  ].filter(Boolean).join("\n");
}

// lead: the first line (a trust line) goes first and the LIMITS line straight after it, rather than last.
function result(env, lines, lead = false) {
  const built = `Corpus built ${env.corpus_built}.${env.build_warning ? " " + env.build_warning : ""}`;
  const head = (lead ? [lines[0], LIMITS, ...lines.slice(1), built] : [...lines, built, LIMITS]).join("\n");
  return { text: `${head}\n\n${JSON.stringify(env, null, 2)}`, structured: env };
}

// A compact answer: the lines say the whole answer, the structured content carries the same rows, and
// the text does not repeat the envelope as pretty-printed JSON (that copy is most of a large answer's
// bytes). The provenance block the envelope carries is stated on one line instead.
function resultCompact(env, lines) {
  const p = env.provenance;
  const prov = `Provenance: format_version ${p.format_version}, built ${p.built}, snapshot ${p.snapshot}, ${shortCommit(p.commit)}, licence ${p.license?.spdx || "unknown"}.`;
  const built = `Corpus built ${env.corpus_built}.${env.build_warning ? " " + env.build_warning : ""}`;
  return { text: [...lines, prov, built, LIMITS].join("\n"), structured: env };
}

// ---------- product views ----------
// Everything below repeats dist/products.json. Nothing here derives membership, walks a Core link
// or names a Core class; the build does that, and this server only chooses how much of a view to send.

// The build's own wording (scripts/build.mjs, PRODUCT_INHERITED and PRODUCT_INHERITED_NONE), carried
// on every inherited facet this server returns so that no agent reads the rail's answer as the product's.
const PRODUCT_INHERITED = "No rule specific to this product is held for this question. The rail's own answer is linked; whether it applies to this product unchanged is not asserted.";
const PRODUCT_INHERITED_NONE = "No rule specific to this product is held for this question, and the rail holds no record for it either. That is a gap in Orca, not a statement that no rule exists.";
const PRODUCT_NO_STATUS = "A product view has no status of its own: every member record carries its own effective status and source class.";
const DETAIL_WORDS = ["rules", "unfaceted", "codes"];

const productsOn = (db, rail) => (db.products?.products || []).filter(p => p.rail === rail);
// A member's tier label, from its own data. A corroborated member reads as every other record does:
// checked by an agent, its source class, and the counts and carry its own `check` gives (the build
// writes it onto products.json from core.json). Anything else reads as the build's stored label, which
// carries no count. The build's stored wording has one more variant, "not from the operator's rulebook" where
// the member's source class is public_primary or authoritative_primary and "not from operator's text" where it
// is secondary; the build carries it as the member's `primary_not_public` flag (present and true only when the
// record sets currency.primary_not_public), and a corroborated member with the flag says it here as the site does.
const tierLabel = r => {
  if (r.status === "corroborated") {
    const { words, carry } = memberCheck(r.check), c = r.source_class, pre = r.pre_rules_check === true ? `, ${PRE_RULES_WORDS}` : "";
    if (r.primary_not_public === true) return `Corroborated by an agent, ${notPublicLabel(c)}${words ? `, ${words.short}` : ""}${carry ? carry.short : ""}${pre}`;
    return `Corroborated by an agent${c ? ` (${className(c)})` : ""}${words ? `, ${words.short}` : ""}${carry ? carry.short : ""}${pre}`;
  }
  return (typeof r.tier === "string" ? r.tier : r.tier?.label) || r.status;
};
// A product's member records: the transaction type and every rule, authorisation, state, code set and reason code.
const membersOf = p => [p.transaction_type, ...["rules", "mandates", "states", "code_sets", "reason_codes"].flatMap(k => p[k] || [])];
// How many corroborated members rest only on carried-over checks (all) or in part (some), from each member's check.
function carriedMembers(p) {
  const ck = membersOf(p).filter(m => m.status === "corroborated" && m.check && m.check.carried > 0);
  return { all: ck.filter(m => m.check.carried === m.check.sources).length, some: ck.filter(m => m.check.carried < m.check.sources).length };
}
// The sentence about them, as on the product page, or nothing where none was carried.
function carryLine(p) {
  const { all, some } = carriedMembers(p);
  if (!all && !some) return "";
  const n = all + some, rec = k => `${k} record${k === 1 ? "" : "s"}`;
  return ` Of these, ${[all ? `${rec(all)} rest${all === 1 ? "s" : ""} only on checks` : "", some ? `${rec(some)} in part on checks` : ""].filter(Boolean).join(" and ")} carried over from the record${n === 1 ? " it was" : "s they were"} split from in the 2026-09 migration and not re-read since; ${n === 1 ? "its line says" : "their lines say"} so.`;
}

// The member trust split, as data and as the line every product answer leads with.
function productTrust(p) {
  const b = p.trust.by_status, n = p.trust.members;
  const held = ["corroborated", "verified", "draft", "superseded"].filter(t => b[t]);
  const split = held.length === 1 ? `all ${n} ${held[0]}` : held.map(t => `${b[t]} ${t}`).join(", ");
  const cls = p.trust.strongest_source_class;
  const whollyDraft = b.draft === n;
  const split_text = `${n} member record${n === 1 ? "" : "s"}, ${split}; ${cls ? `strongest source class ${className(cls)}` : "no member has been checked against any source"}.${whollyDraft ? " Every member is a draft written by an agent and checked by nobody: treat the whole view as a lead to confirm, not an answer." : b.draft ? ` ${b.draft} of ${n} are drafts, each marked as one.` : ""}${b.corroborated ? ` Corroborated members were checked by an agent against public sources, not by a person; each member's line says against how many sources on how many hosts.${carryLine(p)}` : ""}`;
  const line = `Trust: ${p.name} (${p.uid}) has ${split_text} ${PRODUCT_NO_STATUS}`;
  return { members: n, by_status: b, strongest_source_class: cls, draft_share: `${b.draft} of ${n}`, wholly_draft: whollyDraft, carried_over: carriedMembers(p), split_text, line };
}

function productBrief(p) {
  return { uid: p.uid, id: p.id, slug: p.slug, name: p.name, rail: p.rail, rail_name: p.rail_name, page: p.page, anchor: p.anchor, counts: p.counts, trust: productTrust(p) };
}

function inheritedOf(p) {
  return p.inherited.map(i => ({
    facet: i.facet, label: i.label, question: i.question, product_rule_held: false,
    caveat: i.fact_uid ? PRODUCT_INHERITED : PRODUCT_INHERITED_NONE,
    rail_fact: i.fact_uid ? { uid: i.fact_uid, name: i.fact_name, read_with: { tool: "rail_profile", rail: p.rail, facet: i.facet } } : null,
  }));
}
const inheritedLine = i => `  Inherited, ${i.facet}: ${i.caveat}${i.rail_fact ? ` The rail's answer: ${i.rail_fact.uid} (${i.rail_fact.name}); read it with rail_profile rail ${i.rail_fact.read_with.rail}, facet ${i.facet}.` : ""}`;

const ruleBrief = r => ({ uid: r.uid, name: r.name, status: r.status, tier: tierLabel(r) });
// In the summary a record's tier is its label; the build's longer reader sentence repeats per tier and
// is left to the detail tier and the page. status, stored_status and source_class stay on every record.
const withLabel = r => ({ ...r, tier: tierLabel(r) });
function rulesByFacet(p) {
  const groups = [];
  for (const f of [...FACETS, null]) {
    const rs = p.rules.filter(r => (r.facet || null) === f);
    if (rs.length) groups.push({ facet: f || "unfaceted", count: rs.length, rules: rs.map(ruleBrief) });
  }
  return groups;
}
const ruleLine = r => `  ${r.name} (${r.uid}) [${tierLabel(r)}; confidence ${r.confidence}; ${r.facet || "no facet"}; rests on ${r.rests_on}]: ${r.statement}${r.parameters?.length ? ` ${r.parameters.map(x => `(${x.kind.replace(/_/g, " ")}: ${x.text})`).join(" ")}` : ""}${r.cite ? ` Cite: ${r.cite}` : ""}`;

// A product named by uid, id, slug or name, or by a fragment of its name that fits one product.
function findProduct(db, rail, q) {
  const pool = rail ? productsOn(db, rail) : db.products.products;
  const low = q.toLowerCase();
  const exact = pool.filter(p => [p.uid, p.id, p.slug, p.name].some(x => String(x).toLowerCase() === low));
  if (exact.length === 1) return exact[0];
  const part = exact.length ? exact : pool.filter(p => p.name.toLowerCase().includes(low));
  if (part.length === 1) return part[0];
  const known = pool.map(p => `${p.slug} (${p.name})`).join(", ") || "none";
  if (part.length > 1) throw new ToolError(`product ${q} fits more than one product${rail ? ` on ${rail}` : ""}: ${part.map(p => p.uid).join(", ")}. Name one by slug or uid.`);
  const other = [...db.products.thin, ...db.products.candidates, ...db.products.entry_classes].find(c => {
    const id = c.uid.slice(c.uid.indexOf(":") + 1);
    return (!rail || c.rail === rail) && [c.uid, id, id.replace(/^txn\./, ""), c.name].some(x => String(x).toLowerCase() === low);
  });
  if (other) throw new ToolError(`${other.uid} (${other.name}) is not a product with a view: ${other.why}. Products${rail ? ` on ${rail}` : ""}: ${known}.`);
  throw new ToolError(`no product ${q}${rail ? ` on ${rail}` : ""}. Products${rail ? ` on ${rail}` : ""}: ${known}.`);
}

function productListLines(list) {
  return list.map(b => `${b.rail}/${b.slug}: ${b.name} (${b.uid}). Trust: ${b.trust.split_text} Holds ${b.counts.rules} Rules, ${b.counts.mandates} authorisation${b.counts.mandates === 1 ? "" : "s"}, ${b.counts.states} state${b.counts.states === 1 ? "" : "s"} and ${b.counts.code_sets} code set${b.counts.code_sets === 1 ? "" : "s"} of its own. Page ${b.page}.`);
}

class ToolError extends Error {}

// ---------- argument checks ----------

function str(args, k, required) {
  const v = args[k];
  if (v === undefined || v === null) { if (required) throw new ToolError(`${k} is required`); return undefined; }
  if (typeof v !== "string" || !v.trim()) throw new ToolError(`${k} must be a non-empty string`);
  return v.trim();
}
function bool(args, k) {
  const v = args[k];
  if (v === undefined) return false;
  if (typeof v !== "boolean") throw new ToolError(`${k} must be true or false`);
  return v;
}
function minStatus(args) {
  const v = str(args, "min_status");
  if (v === undefined) return 0;
  if (!(v in TIERS)) throw new ToolError(`min_status must be one of ${Object.keys(TIERS).join(", ")}`);
  return TIERS[v];
}
function railList(db, args) {
  const v = args.rails;
  if (v === undefined) return null;
  if (!Array.isArray(v) || v.some(x => typeof x !== "string")) throw new ToolError("rails must be an array of rail ids");
  for (const x of v) if (!db.rails.has(x)) throw new ToolError(`unknown rail ${x}; known rails: ${[...db.rails.keys()].join(", ")}`);
  return new Set(v);
}
function knownRail(db, rail) {
  if (!db.rails.has(rail)) throw new ToolError(`unknown rail ${rail}; known rails: ${[...db.rails.keys()].join(", ")}`);
  return rail;
}
function noExtra(args, allowed) {
  for (const k of Object.keys(args)) if (!allowed.includes(k)) throw new ToolError(`unknown argument ${k}; allowed: ${allowed.join(", ") || "none"}`);
}
// Superseded records are controlled by include_superseded; min_status applies to the rest.
const passes = (r, min, incSup) => effStatus(r) === "superseded" ? incSup : TIERS[effStatus(r)] >= min;
const history = (db, rail, code) => db.entries.filter(x => x.rail === rail && isDated(x.id) && baseCode(x.id) === code).sort((a, b) => a.id < b.id ? -1 : 1);

// ---------- tools ----------

const STATUS_PROP = { type: "string", enum: ["draft", "corroborated", "verified"], description: "Exclude records below this trust tier. draft (default) returns everything; corroborated drops drafts; verified returns only human-verified records." };
const SUP_PROP = { type: "boolean", description: "Also return superseded records (earlier meanings of a code, kept as history). Default false." };
const RO = { readOnlyHint: true, destructiveHint: false, idempotentHint: true, openWorldHint: false };

const TOOLS = [
  {
    name: "list_rails",
    title: "List Orca rails",
    description: "Every payment rail in the Orca corpus, one short line each: rail id, name, governing authority, record counts by trust tier, rail facts held, number of products built on it and snapshot date. Start here to learn the rail ids other tools take. The default answer is compact. Pass detail: true for the full answer per rail: record label, current codes, stale-check count, known gaps, whether the monthly rule-change watch runs and its last result, and the products by name with member trust split (read one with product_view).",
    inputSchema: { type: "object", properties: { detail: { type: "boolean", description: "Return the full per-rail answer (known gaps, watch status, products by name and trust split, stale-check count) instead of the compact line per rail. Default false." } }, additionalProperties: false },
    run(db, args) {
      noExtra(args, ["detail"]);
      if (!bool(args, "detail")) {
        const rails = [...db.rails.values()].map(m => {
          const recs = db.entries.filter(r => r.rail === m.rail);
          const counts = { total: recs.length };
          for (const t of ["draft", "corroborated", "verified", "superseded"]) counts[t] = recs.filter(r => effStatus(r) === t).length;
          counts.pre_rules = preRulesCount(recs);
          return {
            rail: m.rail, name: m.name, governing_authority: m.governing_authority, snapshot: m.snapshot, counts,
            rail_facts: db.facts.filter(f => f.rail === m.rail && !isDated(f.id)).length, product_count: productsOn(db, m.rail).length,
          };
        });
        const env = envelope(db, { detail: false, returned: rails.length, rails, full_answer: "list_rails with detail: true" });
        const lines = [`${rails.length} rails. Pass detail: true for the full answer per rail (known gaps, watch status, products by name and trust split, stale-check count).`];
        for (const r of rails) lines.push(`${r.rail}: ${r.name} (${r.governing_authority}). ${r.counts.total} records: ${r.counts.draft} draft, ${r.counts.corroborated} corroborated${preRulesText(r.counts.pre_rules)}, ${r.counts.verified} verified, ${r.counts.superseded} superseded. ${r.rail_facts} rail fact${r.rail_facts === 1 ? "" : "s"}, ${r.product_count} product${r.product_count === 1 ? "" : "s"}. Snapshot ${r.snapshot}.`);
        lines.push(TIER_MEANING);
        return resultCompact(env, lines);
      }
      const rails = [...db.rails.values()].map(m => {
        const recs = db.entries.filter(r => r.rail === m.rail);
        const counts = { total: recs.length };
        for (const t of ["draft", "corroborated", "verified", "superseded"]) counts[t] = recs.filter(r => effStatus(r) === t).length;
        counts.pre_rules = preRulesCount(recs);
        const staleChecks = recs.filter(r => effStatus(r) !== r.currency.status).length;
        const w = m.watch;
        return {
          rail: m.rail, name: m.name, governing_authority: m.governing_authority, record_label: m.record_label || "Reason Codes",
          snapshot: m.snapshot, current_codes: recs.filter(r => !isDated(r.id)).length, counts, stale_checks: staleChecks,
          rail_facts: db.facts.filter(f => f.rail === m.rail && !isDated(f.id)).length, known_gaps: m.known_gaps || [],
          watch: w ? { running: w.running, cadence: w.cadence, last_run: w.last_run, result: w.result } : { running: false },
          products: { count: productsOn(db, m.rail).length, items: productsOn(db, m.rail).map(p => ({ uid: p.uid, slug: p.slug, name: p.name, trust: productTrust(p).split_text })), read_with: "product_view" },
        };
      });
      const env = envelope(db, { rails });
      return result(env, [...rails.map(r => `${r.rail}: ${r.name} (${r.governing_authority}). ${r.counts.total} records: ${r.counts.draft} draft, ${r.counts.corroborated} corroborated${preRulesText(r.counts.pre_rules)}, ${r.counts.verified} verified, ${r.counts.superseded} superseded. ${r.rail_facts ? ` ${r.rail_facts} of ${FACETS.length} rail facts (rail_profile).` : ""} ${r.stale_checks ? ` ${r.stale_checks} of these read as draft because their only check rests on secondary sources over 24 months old.` : ""} Snapshot ${r.snapshot}. Watch ${r.watch.running ? `running (${r.watch.cadence}, last ${r.watch.last_run})` : "not running"}.${r.known_gaps.length ? ` Known gaps: ${r.known_gaps.join("; ")}.` : ""}${r.products.count ? ` ${r.products.count} product${r.products.count === 1 ? "" : "s"} (product_view): ${r.products.items.map(x => `${x.name} [${x.slug}; ${x.trust.split(";")[0]}]`).join(", ")}.` : ""}`), TIER_MEANING]);
    },
  },
  {
    name: "lookup_code",
    title: "Look up a reason code",
    description: "The full record for one code on one rail: meaning, triggers, actions, retry rule, return windows, sources, confidence, effective date, and trust status. A dated id such as R17@2026-01-01 returns that earlier meaning as history. boundaries lists what this answer depends on and Orca does not hold, with what you would need to know and where in the record it was read from; empty when the code has none. conflicts lists each place where public sources disagree on this code (id, question, status, and the resolution or what would settle it); empty when none is logged. Draft answers begin with a DRAFT notice.",
    inputSchema: {
      type: "object",
      properties: {
        rail: { type: "string", description: "Rail id from list_rails, e.g. us-ach, sepa-sdd-core." },
        code: { type: "string", description: "Code as the authority writes it, e.g. R01, AC01. A dated id CODE@YYYY-MM-DD names a superseded earlier meaning." },
        min_status: STATUS_PROP,
        include_superseded: { type: "boolean", description: "Return the record even if superseded, and list earlier meanings of the code as history. Default false." },
      },
      required: ["rail", "code"],
      additionalProperties: false,
    },
    run(db, args) {
      noExtra(args, ["rail", "code", "min_status", "include_superseded"]);
      const rail = knownRail(db, str(args, "rail", true));
      const code = str(args, "code", true).toUpperCase();
      const min = minStatus(args);
      let incSup = bool(args, "include_superseded");
      if (isDated(code)) incSup = true; // naming a dated id is asking for history
      const r = db.entries.find(x => x.rail === rail && x.id === code);
      if (!r) {
        const dated = history(db, rail, code);
        throw new ToolError(`no record ${code} on ${rail}.${dated.length ? ` Superseded history exists: ${dated.map(x => x.id).join(", ")}.` : ""}${db.rails.get(rail).known_gaps?.length ? ` Known gaps on this rail: ${db.rails.get(rail).known_gaps.join("; ")}.` : ""}`);
      }
      if (effStatus(r) === "superseded" && !incSup) {
        const env = envelope(db, { found: false, rail, code, superseded: true, superseded_by: r.currency.superseded_by });
        return result(env, [`${rail} ${code} is superseded${r.currency.superseded_by ? ` by ${r.currency.superseded_by}` : " (retired)"}. Pass include_superseded: true to see it.`]);
      }
      if (effStatus(r) !== "superseded" && TIERS[effStatus(r)] < min) {
        const env = envelope(db, { found: false, rail, code, excluded_status: effStatus(r), stored_status: r.currency.status });
        return result(env, [`${rail} ${code} exists but reads as ${tierText(r)}, below min_status. No answer at that trust level.`]);
      }
      const a = answer(db, r, true);
      a.conflicts = conflictsOf(db, r.uid);
      const body = { found: true, answer: a };
      const lines = [recordText(a), ...conflictLines(a.conflicts)];
      if (isDated(code)) {
        const cur = db.entries.find(x => x.rail === rail && x.id === baseCode(code));
        if (cur) body.current = { id: cur.id, name: cur.name, status: cur.currency.status, effective_since: cur.currency.effective_since };
        lines.push(`This is an earlier meaning of ${baseCode(code)}, in force until ${code.split("@")[1]}. Current record: ${baseCode(code)}.`);
      } else if (incSup) {
        body.history = history(db, rail, code).map(x => answer(db, x, true));
        if (body.history.length) lines.push(`Earlier meanings: ${body.history.map(x => x.id).join(", ")}.`);
      }
      return result(envelope(db, body), lines);
    },
  },
  {
    name: "search",
    title: "Search reason codes",
    description: "Text search over code ids, names, summaries, triggers, and actions. All words must match. Returns short hits with status, confidence, sources, and dates; follow up with lookup_code for the full record. Draft hits begin with a DRAFT notice.",
    inputSchema: {
      type: "object",
      properties: {
        query: { type: "string", description: "Words to match, e.g. \"insufficient funds\" or \"closed account\"." },
        rails: { type: "array", items: { type: "string" }, description: "Limit to these rail ids." },
        min_status: STATUS_PROP,
        include_superseded: SUP_PROP,
        limit: { type: "integer", minimum: 1, maximum: 50, description: "Maximum hits, default 20." },
      },
      required: ["query"],
      additionalProperties: false,
    },
    run(db, args) {
      noExtra(args, ["query", "rails", "min_status", "include_superseded", "limit"]);
      const query = str(args, "query", true);
      const rails = railList(db, args);
      const min = minStatus(args);
      const incSup = bool(args, "include_superseded");
      const limit = args.limit === undefined ? 20 : args.limit;
      if (!Number.isInteger(limit) || limit < 1 || limit > 50) throw new ToolError("limit must be an integer from 1 to 50");
      const terms = query.toLowerCase().split(/\s+/).filter(Boolean);
      const hits = [];
      for (const r of db.entries) {
        if (rails && !rails.has(r.rail)) continue;
        if (!passes(r, min, incSup)) continue;
        const fields = [[r.id.toLowerCase(), 8], [r.name.toLowerCase(), 4], [r.summary.toLowerCase(), 2], [r.triggers.join(" ").toLowerCase(), 1], [r.actions.join(" ").toLowerCase(), 1]];
        let score = 0;
        let all = true;
        for (const t of terms) {
          const s = fields.reduce((n, [f, w]) => n + (f.includes(t) ? w : 0), 0) + (r.id.toLowerCase() === t ? 20 : 0);
          if (!s) { all = false; break; }
          score += s;
        }
        if (all) hits.push([score, r]);
      }
      hits.sort((a, b) => b[0] - a[0] || (a[1].rail + a[1].id < b[1].rail + b[1].id ? -1 : 1));
      const shown = hits.slice(0, limit).map(([, r]) => answer(db, r, false));
      const env = envelope(db, { query, total_matches: hits.length, returned: shown.length, hits: shown });
      const lines = [`${hits.length} match(es) for "${query}"; showing ${shown.length}.`];
      for (const h of shown) {
        const ks = Array.isArray(h.currency.corroboration) ? h.currency.corroboration : [];
        lines.push(`${h.notice ? h.notice + " " : ""}${h.rail} ${h.id}: ${h.name}. Status ${h.tier}, confidence ${h.basis.confidence}${ks.length ? `, checked against ${ks.map(k => k.source_class).join(" and ")}` : ""}. Effective since ${h.currency.effective_since}.`);
      }
      return result(env, lines);
    },
  },
  {
    name: "compare_code",
    title: "Compare a code across rails",
    description: "The same code on every rail that has it, side by side: meaning, return windows and deadlines, retry rule, sources, confidence, and trust status. Shows where one ISO code carries different deadlines by scheme.",
    inputSchema: {
      type: "object",
      properties: {
        code: { type: "string", description: "Code as the authority writes it, e.g. AC01." },
        rails: { type: "array", items: { type: "string" }, description: "Limit to these rail ids." },
        min_status: STATUS_PROP,
        include_superseded: SUP_PROP,
      },
      required: ["code"],
      additionalProperties: false,
    },
    run(db, args) {
      noExtra(args, ["code", "rails", "min_status", "include_superseded"]);
      const code = baseCode(str(args, "code", true).toUpperCase());
      const rails = railList(db, args);
      const min = minStatus(args);
      const incSup = bool(args, "include_superseded");
      const all = db.entries.filter(r => r.id === code && (!rails || rails.has(r.rail)));
      const kept = all.filter(r => passes(r, min, incSup));
      const records = kept.map(r => {
        const a = answer(db, r, false);
        Object.assign(a, { group: r.group, applies_to: r.facts.applies_to, return_windows: r.facts.return_windows, retry: r.retry, caveat: r.caveat ?? null });
        if (incSup) a.history = history(db, r.rail, code).map(x => answer(db, x, false));
        return a;
      });
      const env = envelope(db, { code, rails_with_code: all.length, returned: records.length, excluded: all.length - kept.length, records });
      const lines = [`${code} appears on ${all.length} rail(s); returning ${records.length}${all.length - kept.length ? ` (${all.length - kept.length} excluded by min_status or supersession)` : ""}.`];
      for (const a of records) {
        lines.push("", recordText(a));
        for (const w of a.return_windows) lines.push(`  ${w.action} by ${w.by}: ${w.deadline}`);
      }
      return result(env, lines);
    },
  },
  {
    name: "rail_profile",
    title: "How money moves on a rail",
    // A getter, since FACETS is filled at start (from the schema, or from the release in HTTP mode).
    get description() { return `Rail facts: what can happen on a rail before you know any code. ${FACETS.length} fixed questions per rulebook (${FACETS.join(", ")}), each answered by its own record with a statement, detail lines that each cite their section or instrument and say whether they rest on a rule, a law, operator guidance or observed practice, a list of exceptions, sources, dates and trust status. Give a rail and a facet for one full fact, or a facet alone to compare one question across rails. A rail without a facet returns a compact index of its profile, not the full facts (a few KB instead of about 300 KB): each facet present with its fact uid, question, trust status and the opening of its statement, and the facets with no record; pass facet to get that fact in full with its detail lines, boundaries and conflicts. Neither rail nor facet returns a leaner cross-rail index (uid and status per fact, no statements). Facets with no record are reported as gaps. Given a rail, it also names the products built on that rail (read one with product_view); a product's inherited facets point back to these facts, which are the rail's answer and not the product's. Each fact's boundaries lists what its answer depends on and Orca does not hold, with what you would need to know and where it was read from; empty when the fact has none. Each fact's conflicts lists each place where public sources disagree on it (id, question, status, and the resolution or what would settle it); empty when none is logged.`; },
    inputSchema: {
      type: "object",
      properties: {
        rail: { type: "string", description: "Rail id from list_rails, e.g. rtp, pix, us-ach. Omit to compare across every rail." },
        facet: { type: "string", enum: FACETS, description: "One of the questions listed. Omit for the compact index of the rail's profile; give it for the full fact." },
        min_status: STATUS_PROP,
        include_superseded: { type: "boolean", description: "Also return earlier answers kept as history (a facet id with an @date suffix). Default false." },
      },
      additionalProperties: false,
    },
    run(db, args) {
      noExtra(args, ["rail", "facet", "min_status", "include_superseded"]);
      const rail = args.rail === undefined ? null : knownRail(db, str(args, "rail", true));
      const facet = args.facet === undefined ? null : str(args, "facet", true).toLowerCase();
      if (facet && !FACETS.includes(facet)) throw new ToolError(`unknown facet ${facet}; the facets are ${FACETS.join(", ")}`);
      const min = minStatus(args);
      const incSup = bool(args, "include_superseded");
      const pool = db.facts.filter(f => (!rail || f.rail === rail) && (!facet || baseCode(f.id) === facet));
      const kept = pool.filter(f => passes(f, min, incSup) && (incSup || !isDated(f.id)));
      kept.sort((a, b) => (FACETS.indexOf(a.facet) - FACETS.indexOf(b.facet)) || (a.rail < b.rail ? -1 : a.rail > b.rail ? 1 : a.id < b.id ? -1 : 1));
      // A facet with no record is a gap in the corpus, not an answer of "no rule".
      const gaps = [];
      for (const m of rail ? [db.rails.get(rail)] : db.rails.values()) {
        const have = new Set(db.facts.filter(f => f.rail === m.rail && !isDated(f.id)).map(f => f.facet));
        const missing = (facet ? [facet] : FACETS).filter(x => !have.has(x));
        if (missing.length) gaps.push({ rail: m.rail, not_yet_drafted: missing });
      }
      const products = rail ? productsOn(db, rail).map(p => ({ uid: p.uid, slug: p.slug, name: p.name, trust: productTrust(p).split_text, read_with: { tool: "product_view", rail, product: p.slug } })) : null;
      const gapLine = g => `Gap on ${g.rail}: no record yet for ${g.not_yet_drafted.join(", ")}. Absence of a record is a gap in Orca, not a statement that no rule exists.`;
      const passFacet = "Pass facet with a rail for one fact in full, with its detail lines, boundaries and conflicts, or facet alone to compare that question across rails.";
      // No facet: an index, not the facts. A whole rail's facts run to about 300 KB, and a client
      // that asks for a rail is orienting itself (D11, architecture review F7).
      if (!facet && rail) {
        const index = kept.map(f => {
          const row = {
            facet: f.facet, uid: f.uid, id: f.id, question: f.name, status: effStatus(f), pre_rules_check: preRulesOf(f), tier: tierText(f), statement: opening(f.statement),
            boundary_count: boundariesOf(f).length, conflict_count: conflictsOf(db, f.uid).length, record_url: recordUrl(f), cite: citeLine(db, f),
          };
          const n = notice(f);
          return n ? { notice: n, ...row } : row;
        });
        const env = envelope(db, { rail, facet, detail: false, returned: index.length, index, gaps, products, full_answer: `rail_profile with rail ${rail} and a facet (${FACETS.join(", ")})` });
        const lines = [`${index.length} rail fact(s) on ${rail}, as an index. ${passFacet}`];
        if (products?.length) lines.push(`Products on ${rail}: ${products.map(x => `${x.name} (product_view rail ${rail}, product ${x.slug}; ${x.trust.split(";")[0]})`).join("; ")}. These facts are the rail's answer; where a product holds no rule of its own on a question, whether the rail's answer applies to it unchanged is not asserted.`);
        for (const r of index) lines.push(`${r.notice ? r.notice + " " : ""}${r.uid} [${r.tier}]${r.boundary_count ? `, ${r.boundary_count} boundar${r.boundary_count === 1 ? "y" : "ies"}` : ""}${r.conflict_count ? `, ${r.conflict_count} source conflict${r.conflict_count === 1 ? "" : "s"}` : ""}: ${r.question} ${r.statement}`);
        for (const g of gaps) lines.push(gapLine(g));
        lines.push("Cite any of these with the cite tool (uids), or read record_url in the structured content.");
        return resultCompact(env, lines);
      }
      // Neither rail nor facet: the same index across every rail, leaner (uid and status per fact, no
      // statements), since 50 rails of one-line statements would be over 100 KB.
      if (!facet) {
        const byRail = new Map([...db.rails.keys()].map(k => [k, []]));
        for (const f of kept) byRail.get(f.rail)?.push({ facet: f.facet, uid: f.uid, status: effStatus(f) });
        const railsIdx = [...byRail].map(([r, fs]) => ({ rail: r, facts: fs }));
        const env = envelope(db, { rail, facet, detail: false, returned: kept.length, rails: railsIdx, gaps, full_answer: "rail_profile with a rail (an index with statements), then rail and a facet (the full fact)" });
        const lines = [`${kept.length} rail fact(s) across ${railsIdx.length} rails, as an index of facet and status only (the structured content carries each uid). Pass rail for each fact's question and opening statement. ${passFacet}`];
        for (const r of railsIdx) lines.push(`${r.rail}: ${r.facts.length ? r.facts.map(x => `${x.facet} (${x.status})`).join(", ") : "no rail fact"}`);
        for (const g of gaps) lines.push(gapLine(g));
        return resultCompact(env, lines);
      }
      const facts = kept.map(f => factAnswer(db, f, true));
      const env = envelope(db, { rail, facet, returned: facts.length, facts, gaps, ...(rail ? { products } : {}) });
      const lines = [`${facts.length} rail fact(s)${rail ? ` on ${rail}` : " across every rail"}${facet ? ` for the ${facet} facet` : ""}.`];
      if (products?.length) lines.push(`Products on ${rail}: ${products.map(x => `${x.name} (product_view rail ${rail}, product ${x.slug}; ${x.trust.split(";")[0]})`).join("; ")}. These facts are the rail's answer; where a product holds no rule of its own on a question, whether the rail's answer applies to it unchanged is not asserted.`);
      for (const a of facts) lines.push("", factText(a));
      for (const g of gaps) lines.push(`Gap on ${g.rail}: no record yet for ${g.not_yet_drafted.join(", ")}. Absence of a record is a gap in Orca, not a statement that no rule exists.`);
      return result(env, lines);
    },
  },
  {
    name: "pending_changes",
    title: "Pending and past rule changes",
    description: "Rule changes Orca knows about: records not yet in force (future effective date), in-force records whose effective note names a later dated change, and superseded records with their successors. Each item carries its dates, source, and trust status.",
    inputSchema: {
      type: "object",
      properties: {
        rail: { type: "string", description: "Limit to one rail id." },
        min_status: STATUS_PROP,
      },
      additionalProperties: false,
    },
    run(db, args) {
      noExtra(args, ["rail", "min_status"]);
      const rail = args.rail === undefined ? null : knownRail(db, str(args, "rail", true));
      const min = minStatus(args);
      const now = today();
      const pool = db.entries.filter(r => !rail || r.rail === rail);
      const notYet = [], laterChanges = [], superseded = [];
      for (const r of pool) {
        const c = r.currency;
        if (effStatus(r) === "superseded") {
          const succ = c.superseded_by && db.entries.find(x => x.rail === r.rail && x.id === c.superseded_by);
          superseded.push({ ...answer(db, r, false), successor: succ ? { id: succ.id, name: succ.name, status: succ.currency.status, effective_since: succ.currency.effective_since } : null });
          continue;
        }
        if (TIERS[effStatus(r)] < min) continue;
        if (isIso(c.effective_since) && c.effective_since > now) {
          notYet.push({ ...answer(db, r, false), takes_effect: c.effective_since });
          continue;
        }
        // Later dated changes named in the note. Sentences saying the code is kept or unchanged are not changes.
        const dates = new Set();
        for (const s of c.effective_note.split(/(?<=[.;])\s+/)) {
          if (/\b(keeps|unchanged|no change)\b/i.test(s)) continue;
          for (const d of s.match(/\b\d{4}-\d{2}-\d{2}\b/g) || []) if (d > now) dates.add(d);
        }
        if (dates.size) laterChanges.push({ ...answer(db, r, false), later_dates: [...dates].sort() });
      }
      notYet.sort((a, b) => a.takes_effect < b.takes_effect ? -1 : 1);
      laterChanges.sort((a, b) => a.later_dates[0] < b.later_dates[0] ? -1 : 1);
      const env = envelope(db, { as_of: now, not_yet_in_force: notYet, in_force_with_later_changes: laterChanges, superseded });
      const lines = [`As of ${now}: ${notYet.length} record(s) not yet in force, ${laterChanges.length} in force with later dated changes, ${superseded.length} superseded.`];
      for (const a of notYet) lines.push(`${a.notice ? a.notice + " " : ""}${a.rail} ${a.id}: ${a.name}. Takes effect ${a.takes_effect}. Status ${a.tier}, confidence ${a.basis.confidence}. Note: ${a.currency.effective_note}`);
      for (const a of laterChanges) lines.push(`${a.notice ? a.notice + " " : ""}${a.rail} ${a.id}: ${a.name}. Later dates: ${a.later_dates.join(", ")}. Status ${a.tier}, confidence ${a.basis.confidence}. Note: ${a.currency.effective_note}`);
      for (const a of superseded) lines.push(`${a.notice} ${a.rail} ${a.id}: ${a.name}.${a.successor ? ` Successor ${a.successor.id} (${a.successor.status}), effective ${a.successor.effective_since}.` : ""}`);
      return result(env, lines);
    },
  },
  {
    name: "product_view",
    title: "A product built on a rail",
    description: "Products built on a rail (Pix Automatico, Pix Cobranca, PayTo, BLIK and UPI recurring payments, the UK standing order): a named way of using a rail that has an authorisation, a lifecycle or a code set of its own, derived by the build from the records Orca holds. Three tiers. No arguments: every product with its rail, slug, member counts and trust split. rail: that rail's products, plus the transaction types that are not products and why. rail and product (slug, uid, id or name): a summary of one product: what it is, who can use it, how it is authorised, the states Orca holds, its own code sets (codes only), a timings table, its rule names grouped by facet, the facets it inherits from the rail, where the rail's answer differs, and trust. Add detail for full text: \"rules\" (every rule statement), a facet name (that facet's rule statements, or the inherited caveat when the product holds none), \"unfaceted\", \"codes\" (code set values), or one rule uid. Every answer leads with the member trust split: a product view has no status of its own and many product records are drafts. An inherited facet means no rule specific to the product is held: the rail's answer is linked, and whether it applies to the product unchanged is not asserted, so it is never the product's own answer.",
    inputSchema: {
      type: "object",
      properties: {
        rail: { type: "string", description: "Rail id from list_rails, e.g. pix, au-npp. Omit to list every product." },
        product: { type: "string", description: "Product slug (pix-automatico), uid (pix:txn.pix-automatico), id or name, on the given rail. A uid needs no rail." },
        detail: { type: "string", get description() { return `Needs product. "rules" for every rule statement, a facet (${FACETS.join(", ")}) for that facet's rules, "unfaceted" for rules with no facet, "codes" for the values of its own code sets, or a rule uid. Omit for the summary.`; } },
      },
      additionalProperties: false,
    },
    run(db, args) {
      noExtra(args, ["rail", "product", "detail"]);
      if (!db.products) throw new ToolError("dist/products.json is missing, so no product view can be served. Run: node scripts/build.mjs");
      let rail = args.rail === undefined ? null : knownRail(db, str(args, "rail", true));
      const q = str(args, "product");
      const detail = str(args, "detail");
      if (detail && !q) throw new ToolError("detail needs product: name the product whose rules or codes you want");
      if (q && !rail && !q.includes(":")) throw new ToolError(`product ${q} needs rail, since a slug can repeat across rails (blik and in-upi both have recurring); or name the product by uid, e.g. pix:txn.pix-automatico`);
      if (q && !rail) rail = knownRail(db, q.slice(0, q.indexOf(":")));

      // Tiers 0 and 1: the list, everywhere or on one rail.
      if (!q) {
        const list = (rail ? productsOn(db, rail) : db.products.products).map(productBrief);
        const onRail = x => !rail || x.rail === rail;
        const notProducts = {
          thin: db.products.thin.filter(onRail),
          candidates: db.products.candidates.filter(onRail).map(c => ({ uid: c.uid, name: c.name, rail: c.rail, rules: c.rules, why: c.why })),
          entry_classes: db.products.entry_classes.filter(onRail).map(c => ({ uid: c.uid, name: c.name, rail: c.rail, rules: c.rules, sec_code: c.sec_code, why: c.why })),
        };
        const railsWith = new Set(list.map(b => b.rail));
        const head = rail
          ? `${list.length} product${list.length === 1 ? "" : "s"} on ${rail}. ${PRODUCT_NO_STATUS} Each line gives its member trust split first.`
          : `${list.length} product${list.length === 1 ? "" : "s"} on ${railsWith.size} rail${railsWith.size === 1 ? "" : "s"}. ${PRODUCT_NO_STATUS} Each line gives its member trust split first.`;
        const body = { trust_note: PRODUCT_NO_STATUS, rail, definition: db.products.definition, products_snapshot: db.products.snapshot, returned: list.length, products: list, ...(rail ? notProducts : { not_products: { thin: notProducts.thin.length, candidates: notProducts.candidates.length, entry_classes: notProducts.entry_classes.length } }) };
        const lines = [head, ...productListLines(list)];
        if (rail) {
          for (const c of notProducts.thin) lines.push(`Too thin to render: ${c.uid} (${c.name}): ${c.why}`);
          for (const c of notProducts.candidates) lines.push(`Not a product: ${c.uid} (${c.name}), ${c.rules} Rules: ${c.why}.`);
          for (const c of notProducts.entry_classes) lines.push(`Not a product: ${c.uid} (${c.name}): ${c.why}`);
          if (!list.length) lines.push(`No product is derived on ${rail}. That is what the records Orca holds yield, not a statement that no product exists on the rail.`);
        }
        lines.push(`Pass rail and product for one product's summary, and detail for its full rule statements.`);
        return result(envelope(db, body), lines, true);
      }

      const p = findProduct(db, rail, q);
      const trustInfo = productTrust(p);
      const product = { uid: p.uid, id: p.id, slug: p.slug, name: p.name, rail: p.rail, rail_name: p.rail_name, governing_authority: p.governing_authority, snapshot: p.snapshot, page: p.page, file: p.file, anchor: p.anchor, counts: p.counts };
      const inherited = inheritedOf(p);

      // Tier 3: one slice at full length.
      if (detail) {
        const d = detail.toLowerCase();
        let body, lines;
        if (d === "codes") {
          const citedSets = p.code_sets.map(c => withCite(db, c));
          body = { trust: trustInfo, product, detail: "codes", code_sets: citedSets, reason_codes: p.reason_codes };
          lines = [trustInfo.line, `${p.name}: the values of its own code sets${p.reason_codes.length ? " and the reason codes that apply to it" : ""}.`];
          for (const c of citedSets) lines.push(`${c.name} (${c.uid}) [${tierLabel(c)}; ${c.complete ? "complete" : "not complete"}]: ${c.values.map(v => `${v.code} ${v.name}`).join("; ")} Cite: ${c.cite}`);
          for (const c of p.reason_codes) lines.push(`${c.uid} ${c.name} [${tierLabel(c)}]: ${c.summary}`);
          if (!p.code_sets.length && !p.reason_codes.length) lines.push(`${p.name} has no code set or reason code of its own in Orca.`);
        } else {
          let rules, facetInh = null;
          if (d === "rules") rules = p.rules;
          else if (d === "unfaceted") rules = p.rules.filter(r => !r.facet);
          else if (FACETS.includes(d)) { rules = p.rules.filter(r => r.facet === d); facetInh = inherited.find(i => i.facet === d) || null; }
          else {
            const r = p.rules.find(x => x.uid.toLowerCase() === d);
            if (!r) throw new ToolError(`unknown detail ${detail} for ${p.uid}: pass ${DETAIL_WORDS.map(w => `"${w}"`).join(", ")}, a facet (${FACETS.join(", ")}) or the uid of one of its ${p.rules.length} rules (listed in its summary)`);
            rules = [r];
          }
          rules = rules.map(r => withCite(db, r));
          body = { trust: trustInfo, product, detail: d, returned: rules.length, rules, ...(facetInh ? { inherited: facetInh } : {}) };
          lines = [trustInfo.line, `${p.name}: ${rules.length} rule statement${rules.length === 1 ? "" : "s"} for ${d}.`, ...rules.map(ruleLine)];
          if (facetInh) lines.push(inheritedLine(facetInh));
        }
        return result(envelope(db, body), lines, true);
      }

      // Tier 2: the summary. Rule names, not statements.
      const codeSets = p.code_sets.map(({ values, ...c }) => withCite(db, { ...withLabel(c), value_count: values.length, codes: values.map(v => v.code) }));
      const timings = p.rules.filter(r => r.parameters?.length).map(r => ({ uid: r.uid, name: r.name, facet: r.facet, status: r.status, tier: tierLabel(r), parameters: r.parameters }));
      const byFacet = rulesByFacet(p);
      const statesNote = p.states.length ? "The states Orca holds for this product, not a claim that there are no others." : "Orca holds no lifecycle state of its own for this product; that is a gap in Orca, not a statement that the product has none.";
      const body = {
        trust: trustInfo, product,
        what_it_is: withLabel(p.transaction_type),
        who_can_use_it: p.roles,
        // governed_by as uids: each of those rules is named once, under rules_by_facet.
        authorisation: p.mandates.map(m => withCite(db, { ...withLabel(m), governed_by: m.governed_by.map(x => x.uid) })),
        states_note: statesNote, states: p.states.map(s => withCite(db, withLabel(s))),
        own_code_sets: codeSets, reason_codes: p.reason_codes.map(withLabel),
        timings,
        rules_by_facet: byFacet,
        inherited,
        rail_answer_differs: p.differs,
        shared_exceptions: p.exceptions,
        detail_available: [...DETAIL_WORDS, ...byFacet.map(g => g.facet).filter(f => f !== "unfaceted"), "<rule uid>"],
      };
      const tt = p.transaction_type;
      const lines = [trustInfo.line,
        `${p.name} (${p.uid}), a product on ${p.rail_name} (${p.governing_authority}); rail snapshot ${p.snapshot}; page ${p.page}. Its own: ${p.anchor}.`,
        `What it is [${tierLabel(tt)}; confidence ${tt.confidence}]: ${tt.summary}`,
        `Who can use it: ${p.roles.length ? p.roles.map(r => `${r.name} (${r.via.join(", ")})`).join("; ") : "no role named"}.`];
      for (const m of p.mandates) {
        lines.push(`Authorisation: ${m.name} (${m.uid}) [${tierLabel(m)}]: ${m.summary}`);
        if (m.scope?.length) lines.push(`  Scope: ${m.scope.join("; ")}`);
        lines.push(`  Governed by ${m.governed_by.length} rule${m.governed_by.length === 1 ? "" : "s"}${m.revoked_via.length ? `; cancelled through ${m.revoked_via.map(x => x.name).join("; ")}` : ""}${m.disputed_via.length ? `; disputed through ${m.disputed_via.map(x => `${x.name}${x.shared ? " (shared with the rail)" : ""}`).join("; ")}` : ""}.`);
      }
      if (!p.mandates.length) lines.push("Authorisation: no authorisation of its own is held.");
      lines.push(`States: ${statesNote}`);
      for (const s of p.states) lines.push(`  ${s.name} [${tierLabel(s)}]${s.terminal ? ", terminal" : ""}: ${s.visible_as || "no visible value recorded"}${s.precedes.length ? `; then ${s.precedes.map(x => x.name).join(" or ")}` : ""}`);
      for (const c of codeSets) lines.push(`Own code set: ${c.name} (${c.uid}) [${tierLabel(c)}; ${c.complete ? "complete" : "not complete"}]: ${c.value_count} values, ${c.codes.join(", ")}`);
      for (const c of p.reason_codes) lines.push(`Reason code: ${c.uid} ${c.name} [${tierLabel(c)}]`);
      lines.push(`Timings and limits (${timings.length} rule${timings.length === 1 ? "" : "s"} with a typed time window, limit or fee):`);
      for (const t of timings) lines.push(`  ${t.name} [${t.tier}]: ${t.parameters.map(x => `${x.kind.replace(/_/g, " ")}: ${x.text}`).join("; ")}`);
      lines.push(`Its ${p.rules.length} rules by facet (names only; pass detail for statements):`);
      for (const g of byFacet) lines.push(`  ${g.facet} (${g.count}): ${g.rules.map(r => `${r.name} [${r.tier}]`).join("; ")}`);
      lines.push(`Inherited from ${p.rail} (${inherited.length} facet${inherited.length === 1 ? "" : "s"} with no rule specific to this product):`);
      for (const i of inherited) lines.push(inheritedLine(i));
      for (const x of p.differs) lines.push(`Where the rail's answer differs, ${x.facet}: ${x.fact_uid} lists ${x.rules.map(r => r.name).join("; ")}.`);
      for (const e of p.exceptions) lines.push(`Exception: ${e.name} (${e.uid})${e.shared ? ", shared with the rail" : ""}.`);
      lines.push(`For full text pass detail: "rules", a facet, "unfaceted", "codes" or a rule uid.`);
      return result(envelope(db, body), lines, true);
    },
  },
  {
    name: "cite",
    title: "Cite a record by uid",
    description: "The citation for up to 20 uids, whatever tool would otherwise serve them: a one-line cite, record_url, effective and stored status, source class, the sources list, and (for anyone holding this checkout) a source_path and the git show command to reopen the exact version. Never returns a statement, a summary or a code value. For any Core record (a Rule, an Exception, a Role, a LifecycleState, a Mandate, a CodeSet, a TransactionType or a Calendar: reachable only inside core.json, not a record file of its own), it returns provenance only: record_url is core.json and record_locator is the uid to find inside it, and the cite gives the record's own status, source class, sources, and how many sources on how many hosts checked it and whether that check was carried over in the 2026-09 migration. A rail record or a source document holds no assertion to cite, and the answer says so instead. Use this to cite a record already read, without paying for lookup_code or a product summary again, or to cite any uid whichever tool serves it.",
    inputSchema: {
      type: "object",
      properties: {
        uids: { type: "array", items: { type: "string" }, minItems: 1, maxItems: 20, description: "Up to 20 uids, e.g. us-ach:R10, pix:finality, pix:txn.pix-automatico, pix:rule.automatico-retries-on-later-days, mastercard:exc.chargeback." },
      },
      required: ["uids"],
      additionalProperties: false,
    },
    run(db, args) {
      noExtra(args, ["uids"]);
      const uids = args.uids;
      if (!Array.isArray(uids) || !uids.length) throw new ToolError("uids is required and must be a non-empty array of 1 to 20 uids");
      if (uids.length > 20) throw new ToolError(`uids must hold 20 or fewer; got ${uids.length}`);
      for (const u of uids) if (typeof u !== "string" || !u.trim()) throw new ToolError("every uid must be a non-empty string");

      const citeOne = u => {
        if (!u.includes(":") || u.startsWith(":") || u.endsWith(":")) return { uid: u, found: false, error: `${u} is not a uid (the shape is <rail>:<id>)` };
        const entry = db.entries.find(x => x.uid === u);
        const fact = !entry && db.facts.find(x => x.uid === u);
        const r = entry || fact;
        if (r) {
          return {
            uid: r.uid, found: true, kind: r.kind,
            status: effStatus(r), stored_status: r.currency.status, source_class: srcClass(r), pre_rules_check: preRulesOf(r),
            effective_since: r.currency.effective_since, superseded_by: r.currency.superseded_by,
            sources: sourcesOf(r),
            record_url: recordUrl(r), source_path: sourcePath(r),
            cite: citeLine(db, r), reopen: reopenCmd(db, sourcePath(r)),
          };
        }
        const member = findCoreMember(db, u);
        if (member) {
          const rail = u.slice(0, u.indexOf(":")), id = u.slice(u.indexOf(":") + 1);
          const path = `corpus/${rail}/core/${id}.json`;
          return {
            uid: u, found: true, kind: "core-member",
            status: member.status, stored_status: member.stored_status, source_class: member.source_class, pre_rules_check: member.pre_rules_check ?? null,
            sources: member.sources || [],
            record_url: CORE_URL, record_locator: u, source_path: path,
            check: member.check ?? null,
            cite: memberCite(db, member), reopen: reopenCmd(db, path),
          };
        }
        // Any other Core record, read by uid from core.json (a Rule, an Exception, a Role, a lifecycle state...).
        const idx = coreIndex(), rec = idx && idx.get(u);
        if (rec && rec.currency && !noCiteNote(rec)) {
          const m = coreMemberOf(rec, idx);
          const path = `corpus/${rec.rail}/core/${rec.id}.json`;
          return {
            uid: u, found: true, kind: "core-member", class: rec.class,
            status: m.status, stored_status: m.stored_status, source_class: m.source_class, pre_rules_check: m.pre_rules_check,
            sources: m.sources, check: m.check,
            record_url: CORE_URL, record_locator: u, source_path: path,
            cite: memberCite(db, m), reopen: reopenCmd(db, path),
          };
        }
        if (rec) return { uid: u, found: true, kind: "core-record", class: rec.class, cite: null, note: noCiteNote(rec) || `${u} (${rec.name}) is a ${rec.class} record with no status or sources of its own, so it has no citation.`, record_url: CORE_URL, record_locator: u };
        return { uid: u, found: false, error: `no record ${u}` };
      };
      const cites = uids.map(citeOne);
      const env = envelope(db, { requested: uids.length, found: cites.filter(c => c.found).length, cites });
      const lines = [`${cites.filter(c => c.found && c.cite).length} of ${uids.length} uid(s) cited.`];
      for (const c of cites) lines.push(c.cite ? c.cite : c.found ? `${c.uid}: not cited. ${c.note}` : `${c.uid}: ${c.error}`);
      return result(env, lines);
    },
  },
];

function callTool(name, args) {
  const tool = TOOLS.find(t => t.name === name);
  if (!tool) return null;
  const db = current();
  try {
    const { text, structured } = tool.run(db, args || {});
    return { content: [{ type: "text", text }], structured, isError: false };
  } catch (e) {
    if (!(e instanceof ToolError)) throw e;
    const env = envelope(db, { error: e.message });
    return { content: [{ type: "text", text: `${e.message}\n${LIMITS}` }], structured: env, isError: true };
  }
}

// ---------- JSON-RPC ----------

class RpcError extends Error { constructor(code, message, data) { super(message); this.code = code; this.data = data; } }
// The legacy version initialize negotiated. On stdio it is scoped to this process; over HTTP each
// request brings its own (the MCP-Protocol-Version header), so the HTTP handler passes a fresh one.
const stdioSession = { legacyVersion: null, quiet: false };

function handle(msg, session = stdioSession) {
  const params = msg.params ?? {};
  if (typeof params !== "object" || Array.isArray(params)) throw new RpcError(-32602, "params must be an object");
  const meta = params._meta || {};
  const modernVersion = meta[META + "protocolVersion"];
  let version, modern = false;
  if (msg.method === "initialize") {
    const want = params.protocolVersion;
    version = LEGACY.includes(want) ? want : LEGACY[0];
    session.legacyVersion = version;
    if (!session.quiet) log(`initialize: client ${params.clientInfo?.name || "unknown"} asked ${want}, using ${version}`);
    return {
      protocolVersion: version,
      capabilities: { tools: { listChanged: false } },
      serverInfo: SERVER_INFO,
      instructions: INSTRUCTIONS,
    };
  }
  if (modernVersion !== undefined) {
    if (!MODERN.includes(modernVersion)) throw new RpcError(-32022, "Unsupported protocol version", { supported: [...MODERN, ...LEGACY], requested: modernVersion });
    if (msg.method !== "server/discover" && (typeof meta[META + "clientCapabilities"] !== "object" || meta[META + "clientCapabilities"] === null)) {
      throw new RpcError(-32602, `missing required _meta field ${META}clientCapabilities`);
    }
    version = modernVersion;
    modern = true;
  } else {
    version = session.legacyVersion || LEGACY[0];
  }
  const done = r => modern ? { resultType: "complete", ...r, _meta: { [META + "serverInfo"]: SERVER_INFO } } : r;
  switch (msg.method) {
    case "server/discover":
      return { resultType: "complete", supportedVersions: [...MODERN, ...LEGACY], capabilities: { tools: {} }, instructions: INSTRUCTIONS, _meta: { [META + "serverInfo"]: SERVER_INFO } };
    case "ping":
      return done({});
    case "tools/list": {
      // session.securitySchemes is set only by an HTTP handler built with that option; stdio never sets it.
      const ss = session.securitySchemes;
      return done({ tools: TOOLS.map(({ name, title, description, inputSchema }) => ({ name, title, description, inputSchema, annotations: { title, ...RO },
        ...(ss ? { securitySchemes: JSON.parse(ss), _meta: { securitySchemes: JSON.parse(ss) } } : {}) })) });
    }
    case "tools/call": {
      if (typeof params.name !== "string") throw new RpcError(-32602, "tools/call needs a tool name");
      if (params.arguments !== undefined && (typeof params.arguments !== "object" || params.arguments === null || Array.isArray(params.arguments))) throw new RpcError(-32602, "arguments must be an object");
      const r = callTool(params.name, params.arguments);
      if (!r) throw new RpcError(-32602, `Unknown tool: ${params.name}`);
      const out = { content: r.content, isError: r.isError };
      if (version >= "2025-06-18") out.structuredContent = r.structured;
      return done(out);
    }
    default:
      throw new RpcError(-32601, `Method not found: ${msg.method}`);
  }
}

function onLine(line, send) {
  if (!line.trim()) return;
  let msg;
  try { msg = JSON.parse(line); } catch { return send({ jsonrpc: "2.0", id: null, error: { code: -32700, message: "Parse error" } }); }
  if (Array.isArray(msg) || typeof msg !== "object" || msg === null || msg.jsonrpc !== "2.0" || typeof msg.method !== "string") {
    if (msg && typeof msg === "object" && !Array.isArray(msg) && !("method" in msg) && ("result" in msg || "error" in msg)) return; // a response; we send no requests
    return send({ jsonrpc: "2.0", id: msg && typeof msg === "object" && "id" in msg ? msg.id : null, error: { code: -32600, message: "Invalid Request" } });
  }
  const isNote = !("id" in msg);
  if (isNote) {
    if (msg.method === "notifications/initialized") log("client initialized");
    return; // notifications never get a response
  }
  if (msg.id === null || (typeof msg.id !== "string" && typeof msg.id !== "number")) return send({ jsonrpc: "2.0", id: null, error: { code: -32600, message: "Invalid Request: id must be a string or integer" } });
  try {
    send({ jsonrpc: "2.0", id: msg.id, result: handle(msg) });
  } catch (e) {
    if (e instanceof RpcError) send({ jsonrpc: "2.0", id: msg.id, error: { code: e.code, message: e.message, ...(e.data ? { data: e.data } : {}) } });
    else { log("internal error:", e.stack || e); send({ jsonrpc: "2.0", id: msg.id, error: { code: -32603, message: `Internal error: ${e.message}` } }); }
  }
}

// ---------- HTTP mode: Streamable HTTP over one pinned release ----------
// MCP specification 2026-07-28, Streamable HTTP (modelcontextprotocol.io, read 2026-10-04), served
// dual-era as the versioning page allows: a request carrying _meta protocolVersion is modern and
// stateless; anything else is legacy (2025-11-25 and earlier, initialize first). One POST endpoint,
// a JSON object for every answer (no event stream: no tool here sends progress), 202 with no body
// for a notification or a response, 405 for GET and DELETE, no session id minted or echoed, 403 for
// an Origin not allowed. Modern requests must mirror the body in MCP-Protocol-Version, Mcp-Method and
// (tools/call) Mcp-Name, or get 400 HeaderMismatch (-32020); an unsupported version is 400 (-32022)
// and an unknown method 404 (-32601). A legacy request names its version in MCP-Protocol-Version;
// without the header it is 2025-03-26, as the 2025-11-25 transport says.

const HTTP_DEFAULTS = {
  path: "/mcp",
  maxBodyBytes: 64 * 1024, // the largest real request (cite with 20 uids) is under 2 KB
  ratePerMinute: 60,
  feedback: "No feedback address is configured on this server yet.",
};
const LOOPBACK = new Set(["localhost", "127.0.0.1", "[::1]"]);

// Verifies the release (the same function `node scripts/export.mjs --verify` runs, imported, not
// copied), then reads its dist/ once: corpus.json, conflicts.json, products.json, core.json and the
// facet list from compare.html, each checked again against the manifest hash as it is parsed. Any
// failure refuses the release and leaves this process serving nothing. One release per process.
async function pinRelease(dir, pin) {
  const root = resolve(dir);
  if (pinned) {
    if (pinned.dir === root && (pin == null || pin === pinned.summary.manifest_sha256)) return pinned.summary;
    throw new Error(`this process already serves release ${pinned.summary.release_id}; one release per process`);
  }
  const { verifyRelease } = await import("./export.mjs");
  let summary;
  try { summary = verifyRelease(root, pin ?? null); } catch (e) { throw new Error(`release refused: ${e.message}`); }
  const rawManifest = readFileSync(join(root, "manifest.json"));
  if (createHash("sha256").update(rawManifest).digest("hex") !== summary.manifest_sha256) throw new Error("release refused: manifest.json changed while it was being verified");
  const manifest = JSON.parse(rawManifest.toString("utf8"));
  const saved = { DIST, CORPUS_FILE, CONFLICTS_FILE, PRODUCTS_FILE, CORE_FILE };
  DIST = join(root, "dist");
  CORPUS_FILE = join(DIST, "corpus.json"); CONFLICTS_FILE = join(DIST, "conflicts.json");
  PRODUCTS_FILE = join(DIST, "products.json"); CORE_FILE = join(DIST, "core.json");
  pinned = { dir: root, summary, pin: pin ?? null, hashes: new Map(manifest.files.map(f => [f.path, f.sha256])), since: new Date().toISOString() };
  try {
    corpus = load(JSON.parse(readText(CORPUS_FILE)));
    stale = false;
    if (corpus.commit !== summary.source_commit) throw new Error(`dist/corpus.json names commit ${corpus.commit}, the manifest ${summary.source_commit}`);
    setFacets(facetsFromRelease(corpus));
    coreCache = { mtime: 0, byUid: new Map((JSON.parse(readText(CORE_FILE)).records || []).map(r => [r.uid, r])) };
  } catch (e) {
    pinned = null; corpus = null; coreCache = { mtime: 0, byUid: null };
    ({ DIST, CORPUS_FILE, CONFLICTS_FILE, PRODUCTS_FILE, CORE_FILE } = saved);
    throw new Error(`release refused: ${e.message}`);
  }
  log(`release ${summary.release_id} verified (${summary.files} files, manifest sha256 ${summary.manifest_sha256}${pin ? ", equal to the pin given" : "; no pin given, so this proves the release is consistent with itself, not that it is the one released"}); loaded ${corpus.entries.length} records, ${corpus.facts.length} rail facts, ${coreCache.byUid.size} Core records and ${FACETS.length} facets from it, once`);
  return summary;
}

// A Mcp-Name or Mcp-Param value: plain, or the =?base64?...?= sentinel decoded. undefined when the
// sentinel holds something that is not base64.
function headerValue(v) {
  if (v === null) return null;
  const m = /^=\?base64\?(.*)\?=$/.exec(v);
  if (!m) return v;
  return /^[A-Za-z0-9+/]*={0,2}$/.test(m[1]) ? Buffer.from(m[1], "base64").toString("utf8") : undefined;
}

// The body as text, or null when it is larger than max. Reads no more than max bytes and a chunk.
async function readBody(request, max) {
  const len = request.headers.get("content-length");
  if (len !== null && Number(len) > max) return null;
  if (!request.body) return "";
  const reader = request.body.getReader();
  const chunks = [];
  let n = 0;
  for (;;) {
    const { done, value } = await reader.read();
    if (done) break;
    n += value.byteLength;
    if (n > max) { reader.cancel().catch(() => {}); return null; }
    chunks.push(value);
  }
  return Buffer.concat(chunks).toString("utf8");
}

// The one log line a tool call writes: time, account id, tool, rail and record uid, and nothing else.
// A rail or uid is written only when it names something the release holds, so a value a caller typed
// that is not an identifier (a search query, a misspelt code) never reaches the log. No IP address is
// ever read, so none can be written.
function callRecord(db, name, args, account) {
  const a = args && typeof args === "object" && !Array.isArray(args) ? args : {};
  const railOf = v => typeof v === "string" && db.rails.has(v.trim()) ? v.trim() : null;
  let rail = railOf(a.rail);
  if (!rail && Array.isArray(a.rails)) rail = a.rails.map(railOf).filter(Boolean).join(",") || null;
  db.uidIndex ??= new Set([...db.entries, ...db.facts].map(r => r.uid));
  const known = u => typeof u === "string" && (db.uidIndex.has(u) || !!findCoreMember(db, u) || !!coreIndex()?.has(u)) ? u : null;
  let record = null;
  if (name === "lookup_code" && rail && typeof a.code === "string") record = known(`${rail}:${a.code.trim().toUpperCase()}`);
  else if (name === "rail_profile" && rail && typeof a.facet === "string") record = known(`${rail}:${a.facet.trim().toLowerCase()}`);
  else if (name === "product_view" && typeof a.product === "string") {
    const q = a.product.trim().toLowerCase();
    const p = (db.products?.products || []).find(x => x.uid.toLowerCase() === q || (x.rail === rail && [x.id, x.slug, x.name].some(y => String(y).toLowerCase() === q)));
    record = p ? p.uid : null;
  } else if (name === "cite" && Array.isArray(a.uids)) record = a.uids.map(known).filter(Boolean).join(" ") || null;
  return { time: new Date().toISOString(), account, tool: TOOLS.some(t => t.name === name) ? name : null, rail, record };
}

// The request handler a hosting project wraps: Web-standard Request in, Response out.
//   createHandler({ release, manifestSha256?, baseUrl?, authorize?, anonymousKey?, ratePerMinute?,
//                   feedback?, allowedOrigins?, allowLoopbackOrigins?, maxBodyBytes?, path?, log?,
//                   securitySchemes?, toolRefusalStatus? })
// release: the release directory, verified before the handler exists (it rejects otherwise).
// authorize(request): a non-empty string (the account id) or { account } lets the call through; a
//   Response is a refusal and is sent as it is (a 401 with WWW-Authenticate, say); { challenge }
//   is a refusal the handler renders (below); anything else, or a throw, is a 401.
// { challenge: "<WWW-Authenticate value>" } (an object with a challenge key is a refusal whatever
//   else it holds): a 401 with that value in the WWW-Authenticate header. For a tools/call the body
//   is a tool result, { content, _meta: { "mcp/www_authenticate": [value] }, isError: true }, with
//   the request's id, the form OpenAI's Apps SDK auth guide documents for triggering its sign-in UI;
//   for anything else it is the usual 401 JSON-RPC error. The value must be 1 to 2048 printable
//   ASCII characters, or the refusal is the plain 401. The body is read only to find the
//   method and id; nothing is answered and nothing is logged.
// toolRefusalStatus: 401 (the default) or 200, how that tools/call refusal travels. With 200 the
//   same body (the fixed refusal line and the challenge, no tool output) is sent as HTTP 200 with
//   no WWW-Authenticate header, because an MCP SDK client hands a JSON-RPC result to the caller
//   only on a 2xx and treats a 401 as a transport sign-in or error. Only a tools/call with a
//   readable id changes; initialize, tools/list, ping, notifications, batches, unreadable bodies and
//   every other refusal stay 401 with the header, so transport-level linking still works. 200
//   departs from MCP 2026-07-28 Authorization, Token Handling ("Invalid or expired tokens MUST
//   receive a HTTP 401 response"), and a client that starts sign-in only on a transport 401 (Claude's
//   lazy-authentication guide says Claude is one) shows the refusal text instead: a host's choice.
//   Not allowed with anonymous: true.
// securitySchemes: a list of { type: "noauth" } and { type: "oauth2", scopes?: [string] }. When
//   given, every tool in the tools/list answer carries it as securitySchemes and, as OpenAI's
//   reference documents for clients that read only _meta, as _meta.securitySchemes. It describes
//   what the host checks and grants nothing: authorize still decides every call. Not allowed with
//   anonymous: true. Absent, every answer is byte for byte what it was without it.
// Fail closed: the handler is built only with a function authorize, or with anonymous: true (no
//   identity checked, as the command line runs it), never both and never neither. An option name
//   this function does not know is an error too, so a misspelt authorize cannot serve openly.
// anonymousKey(request): the rate-limit key for a call with no account; omitted, one shared key.
// log(record): receives { time, account, tool, rail, record } once per tools/call; default stderr
//   as one JSON line. A custom callback receives the record object as it is, not escaped: the
//   account id is checked (at most 256 characters, no control character, or the call is a 401),
//   but how it is written out is the callback's own business.
// The handler keeps its rate counts in memory, so they are per process and reset on restart.
const HANDLER_OPTIONS = ["release", "manifestSha256", "baseUrl", "authorize", "anonymous", "anonymousKey", "ratePerMinute", "feedback", "allowedOrigins", "allowLoopbackOrigins", "maxBodyBytes", "path", "log", "securitySchemes", "toolRefusalStatus"];
const CHALLENGE_MAX = 2048;
// The securitySchemes option checked and frozen as JSON text, or an error naming what is wrong.
function schemesText(list) {
  const bad = what => { throw new Error(`createHandler: securitySchemes ${what}`); };
  if (!Array.isArray(list) || list.length === 0) bad("must be a non-empty list");
  const out = list.map((s, i) => {
    if (!s || typeof s !== "object" || Array.isArray(s)) bad(`item ${i} must be an object`);
    const extra = Object.keys(s).filter(k => k !== "type" && k !== "scopes");
    if (extra.length) bad(`item ${i} has unknown key ${extra.join(", ")}`);
    if (s.type === "noauth") { if ("scopes" in s) bad(`item ${i}: noauth takes no scopes`); return { type: "noauth" }; }
    if (s.type !== "oauth2") bad(`item ${i}: type must be "noauth" or "oauth2"`);
    if (!("scopes" in s)) return { type: "oauth2" };
    if (!Array.isArray(s.scopes) || !s.scopes.every(x => typeof x === "string" && /^[\x21\x23-\x5b\x5d-\x7e]+$/.test(x))) bad(`item ${i}: scopes must be a list of scope tokens`);
    return { type: "oauth2", scopes: [...s.scopes] };
  });
  return JSON.stringify(out);
}
export async function createHandler(opts = {}) {
  const unknown = Object.keys(opts).filter(k => !HANDLER_OPTIONS.includes(k));
  if (unknown.length) throw new Error(`createHandler: unknown option ${unknown.join(", ")}; known: ${HANDLER_OPTIONS.join(", ")}`);
  if ("anonymous" in opts && typeof opts.anonymous !== "boolean") throw new Error("createHandler: anonymous must be true or false");
  const hasAuth = typeof opts.authorize === "function", anon = opts.anonymous === true;
  if (hasAuth === anon) throw new Error("createHandler fails closed: pass authorize (a function) to check identity, or anonymous: true to serve with none, and not both");
  const schemes = opts.securitySchemes === undefined ? null : schemesText(opts.securitySchemes);
  if (schemes && anon) throw new Error("createHandler: securitySchemes describes what authorize checks; it cannot be given with anonymous: true");
  if (opts.toolRefusalStatus !== undefined && opts.toolRefusalStatus !== 401 && opts.toolRefusalStatus !== 200) throw new Error("createHandler: toolRefusalStatus must be 401 or 200");
  if (opts.toolRefusalStatus !== undefined && anon) throw new Error("createHandler: toolRefusalStatus renders authorize's { challenge } refusal; it cannot be given with anonymous: true");
  const toolRefusal200 = opts.toolRefusalStatus === 200;
  const o = { ...HTTP_DEFAULTS };
  for (const [k, v] of Object.entries(opts)) if (v !== undefined) o[k] = v;
  if (!o.release) throw new Error("createHandler needs release: the release directory to serve");
  const summary = await pinRelease(o.release, o.manifestSha256 ?? null);
  setBase(o.baseUrl ?? process.env.ORCA_PUBLIC_BASE ?? DEFAULT_BASE);
  const limit = o.ratePerMinute;
  if (!Number.isInteger(limit) || limit < 1) throw new Error("ratePerMinute must be a whole number of at least 1");
  const writeLog = typeof o.log === "function" ? o.log : rec => console.error(`[orca-mcp] call ${JSON.stringify(rec)}`);
  const allowed = new Set([new URL(RECORD_HOST).origin, ...(o.allowedOrigins || []).map(x => new URL(x).origin)]);
  const releaseHeaders = { "orca-release": summary.release_id, "orca-manifest-sha256": summary.manifest_sha256 };
  const json = (status, body, extra = {}) => new Response(JSON.stringify(body), { status, headers: { "content-type": "application/json", "cache-control": "no-store", ...releaseHeaders, ...extra } });
  const rpcError = (status, id, code, message, data, extra) => json(status, { jsonrpc: "2.0", id, error: { code, message, ...(data ? { data } : {}) } }, extra);
  const mismatch = (id, what) => rpcError(400, id, -32020, `Header mismatch: ${what}`);
  const originOk = origin => {
    if (origin === null) return true;
    let u;
    try { u = new URL(origin); } catch { return false; }
    return allowed.has(u.origin) || (o.allowLoopbackOrigins === true && LOOPBACK.has(u.hostname));
  };
  // Rate counts: a fixed one-minute window per key, in a Map that never holds more than
  // RATE_MAX_KEYS keys. A key longer than RATE_KEY_MAX characters is cut to that length. When the map
  // is full, a new key evicts the oldest one (Map order is insertion order, and a key whose window
  // restarts moves to the end); eviction only ever restarts that caller's count, so it cannot lock
  // anyone out. Expired windows are swept once a minute on an unref'd timer, not on each call.
  const RATE_MAX_KEYS = 10000, RATE_KEY_MAX = 256, WINDOW = 60000;
  const buckets = new Map();
  setInterval(() => { const now = Date.now(); for (const [k, b] of buckets) if (now - b.start >= WINDOW) buckets.delete(k); }, WINDOW).unref();
  const wait = rawKey => {
    const key = String(rawKey).slice(0, RATE_KEY_MAX);
    const now = Date.now();
    let b = buckets.get(key);
    if (!b || now - b.start >= WINDOW) {
      buckets.delete(key);
      if (buckets.size >= RATE_MAX_KEYS) buckets.delete(buckets.keys().next().value);
      buckets.set(key, b = { start: now, count: 0 });
    }
    return ++b.count <= limit ? 0 : Math.max(1, Math.ceil((b.start + WINDOW - now) / 1000));
  };
  const health = () => ({
    status: "ok", release_id: summary.release_id, manifest_sha256: summary.manifest_sha256, manifest_pinned: pinned.pin !== null,
    source_commit: summary.source_commit, bundle_sha256: summary.bundle_sha256, files: summary.files,
    built: corpus.built, snapshot: corpus.snapshot, citation_base: RECORD_HOST, mcp_path: o.path,
    protocol_versions: [...MODERN, ...LEGACY], tools: TOOLS.length, loaded_at: pinned.since,
  });

  // authorize returned { challenge }: a 401 carrying the challenge in WWW-Authenticate and, for a
  // tools/call, in the tool result's _meta["mcp/www_authenticate"] (that one call as a 200 with no
  // header when toolRefusalStatus is 200). A value that is not a string of 1
  // to 2048 printable ASCII characters gives the plain 401, so a bad value can never be
  // let through or put a broken header on the wire.
  const UNAUTHORIZED = "Unauthorized: this server needs a signed-in account";
  async function challengeRefusal(request, value) {
    if (typeof value !== "string" || value.length > CHALLENGE_MAX || !/^[\x20-\x7e]+$/.test(value)) return rpcError(401, null, -32001, UNAUTHORIZED);
    const extra = { "www-authenticate": value };
    let msg = null;
    try { const text = await readBody(request, o.maxBodyBytes); if (text) msg = JSON.parse(text); } catch {}
    const isCall = msg && typeof msg === "object" && !Array.isArray(msg) && msg.jsonrpc === "2.0" && msg.method === "tools/call" && (typeof msg.id === "string" || typeof msg.id === "number");
    if (!isCall) return rpcError(401, null, -32001, UNAUTHORIZED, null, extra);
    const result = { content: [{ type: "text", text: `${UNAUTHORIZED}. Sign in, then call the tool again.` }], _meta: { "mcp/www_authenticate": [value] }, isError: true };
    // A modern-era request gets the same envelope as every other modern answer (see done() in handle).
    if (msg.params && typeof msg.params === "object" && msg.params._meta?.[META + "protocolVersion"] !== undefined) {
      Object.assign(result, { resultType: "complete" });
      result._meta[META + "serverInfo"] = SERVER_INFO;
    }
    // toolRefusalStatus 200: the same bytes as HTTP 200 and without the header; the challenge
    // travels only in _meta, so a client reading the result gets it and none reads it as transport auth.
    if (toolRefusal200) return json(200, { jsonrpc: "2.0", id: msg.id, result });
    return json(401, { jsonrpc: "2.0", id: msg.id, result }, extra);
  }

  async function handler(request) {
    const url = new URL(request.url);
    if (url.pathname === "/healthz") {
      if (request.method !== "GET" && request.method !== "HEAD") return json(405, { error: "healthz takes GET" }, { allow: "GET, HEAD" });
      return json(200, health());
    }
    if (url.pathname !== o.path) return json(404, { error: `not found; the MCP endpoint is ${o.path} and the release is described at /healthz` });
    if (!originOk(request.headers.get("origin"))) return rpcError(403, null, -32000, "Forbidden: requests from this Origin are not accepted");
    if (request.method !== "POST") return rpcError(405, null, -32000, "Method Not Allowed: this endpoint takes one JSON-RPC message per POST; it opens no event stream and keeps no session", null, { allow: "POST" });

    let account = null;
    if (hasAuth) {
      let a;
      try { a = await o.authorize(request); } catch { a = null; }
      if (a instanceof Response) return a;
      if (a && typeof a === "object" && "challenge" in a) return challengeRefusal(request, a.challenge);
      const id = typeof a === "string" ? a : a && typeof a === "object" ? a.account : null;
      // An account id is at most 256 characters with no control character (C0, DEL or C1), so
      // nothing can be injected through it into a log line; anything else counts as not authorized.
      if (typeof id === "string" && id.length > 0 && id.length <= 256 && !/[\u0000-\u001f\u007f-\u009f]/.test(id)) account = id;
      else return rpcError(401, null, -32001, UNAUTHORIZED);
    }
    const key = account !== null ? `account:${account}` : `anonymous:${(typeof o.anonymousKey === "function" && await o.anonymousKey(request)) || "*"}`;
    const retry = wait(key);
    if (retry) return rpcError(429, null, -32000, `Too Many Requests: at most ${limit} calls a minute ${account !== null ? "for each account" : "for each anonymous caller"}; retry after ${retry} seconds. ${o.feedback}`, null, { "retry-after": String(retry) });

    if (!/^application\/json\s*(;|$)/i.test(request.headers.get("content-type") || "")) return rpcError(415, null, -32600, "Unsupported Media Type: send one JSON-RPC message as application/json");
    const accept = request.headers.get("accept");
    if (accept !== null && !/(^|,)\s*(application\/json|application\/\*|\*\/\*)\s*(;|,|$)/i.test(accept)) return rpcError(406, null, -32600, "Not Acceptable: every answer is application/json");
    const text = await readBody(request, o.maxBodyBytes);
    if (text === null) return rpcError(413, null, -32600, `Payload Too Large: one message may be at most ${o.maxBodyBytes} bytes`);
    let msg;
    try { msg = JSON.parse(text); } catch { return rpcError(400, null, -32700, "Parse error"); }
    if (Array.isArray(msg)) return rpcError(400, null, -32600, "Invalid Request: one JSON-RPC message per POST; batches are not accepted");
    if (msg && typeof msg === "object" && !("method" in msg) && ("result" in msg || "error" in msg)) return new Response(null, { status: 202, headers: releaseHeaders }); // a response; this server sends no requests
    const goodId = msg && typeof msg === "object" && (typeof msg.id === "string" || typeof msg.id === "number");
    if (!msg || typeof msg !== "object" || msg.jsonrpc !== "2.0" || typeof msg.method !== "string") return rpcError(400, goodId ? msg.id : null, -32600, "Invalid Request");
    if (!("id" in msg)) return new Response(null, { status: 202, headers: releaseHeaders }); // a notification
    if (!goodId) return rpcError(400, null, -32600, "Invalid Request: id must be a string or integer");

    const params = msg.params && typeof msg.params === "object" && !Array.isArray(msg.params) ? msg.params : {};
    const bodyVersion = params._meta?.[META + "protocolVersion"];
    const hv = request.headers.get("mcp-protocol-version");
    const session = { legacyVersion: null, quiet: true, securitySchemes: schemes };
    const modern = bodyVersion !== undefined;
    if (modern) {
      if (hv === null) return mismatch(msg.id, "the MCP-Protocol-Version header is missing");
      if (hv !== bodyVersion) return mismatch(msg.id, `MCP-Protocol-Version header ${JSON.stringify(hv)} does not match body value ${JSON.stringify(bodyVersion)}`);
      const hm = request.headers.get("mcp-method");
      if (hm === null) return mismatch(msg.id, "the Mcp-Method header is missing");
      if (hm !== msg.method) return mismatch(msg.id, `Mcp-Method header ${JSON.stringify(hm)} does not match body value ${JSON.stringify(msg.method)}`);
      if (["tools/call", "resources/read", "prompts/get"].includes(msg.method)) {
        const want = msg.method === "resources/read" ? params.uri : params.name;
        const hn = headerValue(request.headers.get("mcp-name"));
        if (hn === null) return mismatch(msg.id, "the Mcp-Name header is missing");
        if (hn === undefined) return mismatch(msg.id, "the Mcp-Name header is not valid base64");
        if (hn !== want) return mismatch(msg.id, `Mcp-Name header ${JSON.stringify(hn)} does not match body value ${JSON.stringify(want)}`);
      }
    } else if (hv !== null) {
      if (MODERN.includes(hv)) return mismatch(msg.id, `MCP-Protocol-Version header ${JSON.stringify(hv)} names a per-request version, but the body carries no _meta ${META}protocolVersion`);
      if (!LEGACY.includes(hv)) return rpcError(400, msg.id, -32022, "Unsupported protocol version", { supported: [...MODERN, ...LEGACY], requested: hv });
      session.legacyVersion = hv;
    } else if (msg.method !== "initialize") session.legacyVersion = "2025-03-26";

    let body, status = 200;
    try {
      body = { jsonrpc: "2.0", id: msg.id, result: handle(msg, session) };
    } catch (e) {
      if (e instanceof RpcError) {
        body = { jsonrpc: "2.0", id: msg.id, error: { code: e.code, message: e.message, ...(e.data ? { data: e.data } : {}) } };
        if (modern) status = e.code === -32022 ? 400 : e.code === -32601 ? 404 : 200;
      } else {
        // The detail goes to the process log only; the response says a fixed string.
        log("internal error:", e.stack || e);
        body = { jsonrpc: "2.0", id: msg.id, error: { code: -32603, message: "Internal error" } };
        status = 500;
      }
    }
    if (msg.method === "tools/call" && typeof params.name === "string") {
      try { writeLog(callRecord(corpus, params.name, params.arguments, account)); } catch (e) { log("the log callback failed:", e.stack || e); }
    }
    return json(status, body);
  }
  handler.release = health();
  handler.rateKeys = () => buckets.size; // how many rate-limit keys are held now, for a health check or a test
  return handler;
}

// The command line's own server: node:http in front of createHandler, with no sign-in, on
// 127.0.0.1 unless --listen-all. The request body reaches the handler as a stream it reads up to its
// limit; what it does not read is discarded (up to 8 MB, then the connection is closed), so a
// refusal still reaches the client.
async function startHttp(argv) {
  const usage = "usage: node scripts/mcp.mjs --http --release <release-dir> [--manifest-sha256 <pin>] [--port N] [--base-url <url>] [--rate-limit <calls a minute>] [--feedback <text>] [--listen-all]";
  const opt = { port: 8787, listenAll: false };
  for (let i = 0; i < argv.length; i++) {
    const a = argv[i], v = argv[i + 1];
    if (a === "--http") continue;
    if (a === "--listen-all") { opt.listenAll = true; continue; }
    const key = { "--release": "release", "--manifest-sha256": "manifestSha256", "--port": "port", "--base-url": "baseUrl", "--rate-limit": "ratePerMinute", "--feedback": "feedback" }[a];
    if (!key || v === undefined) { console.error(usage); process.exit(2); }
    opt[key] = key === "port" || key === "ratePerMinute" ? Number(v) : v;
    i++;
  }
  if (!opt.release || !Number.isInteger(opt.port) || opt.port < 0 || opt.port > 65535) { console.error(usage); process.exit(2); }
  const host = opt.listenAll ? "0.0.0.0" : "127.0.0.1";
  let handler;
  try {
    const { port, listenAll, ...handlerOpts } = opt;
    handler = await createHandler({ ...handlerOpts, anonymous: true, allowLoopbackOrigins: !listenAll });
  } catch (e) {
    console.error(`[orca-mcp] ${e.message}. Not serving.`);
    process.exit(1);
  }
  const DISCARD_CAP = 8 * 1024 * 1024;
  const server = createServer(async (req, res) => {
    let discarding = false, discarded = 0;
    const discard = () => {
      if (discarding) return;
      discarding = true;
      req.removeAllListeners("data");
      req.on("data", d => { discarded += d.length; if (discarded > DISCARD_CAP) req.destroy(); });
      req.resume();
    };
    try {
      const headers = new Headers();
      for (const [k, v] of Object.entries(req.headers)) if (v !== undefined && !["host", "connection", "keep-alive", "transfer-encoding", "upgrade"].includes(k)) headers.set(k, Array.isArray(v) ? v.join(", ") : v);
      const hasBody = req.method !== "GET" && req.method !== "HEAD";
      const body = hasBody ? new ReadableStream({
        start(c) {
          req.on("data", d => { c.enqueue(new Uint8Array(d)); if (c.desiredSize <= 0) req.pause(); });
          req.on("end", () => { try { c.close(); } catch {} });
          req.on("error", e => { try { c.error(e); } catch {} });
        },
        pull() { if (!discarding) req.resume(); },
        cancel() { discard(); },
      }, { highWaterMark: 65536, size: ch => ch.byteLength }) : undefined;
      const response = await handler(new Request(`http://${host}:${server.address().port}${req.url}`, { method: req.method, headers, body, duplex: hasBody ? "half" : undefined }));
      const out = response.body ? Buffer.from(await response.arrayBuffer()) : null;
      res.writeHead(response.status, Object.fromEntries(response.headers));
      res.end(out);
    } catch (e) {
      // A request Node accepted but a Web Request cannot hold (a TRACE method, an absolute-form
      // target). The detail goes to the process log only; the response says a fixed string.
      log("bad request:", e.message);
      if (!res.headersSent) res.writeHead(400, { "content-type": "application/json" });
      res.end(JSON.stringify({ jsonrpc: "2.0", id: null, error: { code: -32600, message: "Bad Request" } }));
    } finally {
      if (!req.complete) discard();
    }
  });
  server.requestTimeout = 30000;
  server.headersTimeout = 15000;
  server.on("error", e => { console.error(`[orca-mcp] cannot listen on ${host}:${opt.port}: ${e.message}`); process.exit(1); });
  server.listen(opt.port, host, () => {
    const port = server.address().port;
    if (opt.listenAll) console.error(`[orca-mcp] WARNING: --listen-all binds every network interface, and this server has no sign-in of its own. Anyone who can reach this machine on port ${port} can call it. Put it behind a wrapper that authenticates (createHandler's authorize hook) before exposing it.`);
    console.error(`[orca-mcp] listening on http://${host}:${port}${HTTP_DEFAULTS.path} (health at /healthz), release ${handler.release.release_id}, citation base ${RECORD_HOST}, ${opt.ratePerMinute || HTTP_DEFAULTS.ratePerMinute} calls a minute per caller, no sign-in`);
  });
  const stop = () => { server.close(() => process.exit(0)); setTimeout(() => process.exit(0), 2000).unref(); };
  process.on("SIGINT", stop);
  process.on("SIGTERM", stop);
}

// ---------- --check: the proposal's worked examples, no client ----------

async function check() {
  let fails = 0;
  const ok = (cond, label) => { console.log(`${cond ? "PASS" : "FAIL"} ${label}`); if (!cond) fails++; };
  const call = (n, a) => callTool(n, a);
  const db = current();

  const lr = call("list_rails", { detail: true });
  const tot = lr.structured.rails.reduce((n, r) => n + r.counts.total, 0);
  const tally = t => lr.structured.rails.reduce((n, r) => n + r.counts[t], 0);
  ok(tot === db.entries.length && lr.structured.rails.length === db.rails.size, `list_rails: ${lr.structured.rails.length} rails, ${tot} records (${tally("draft")} draft, ${tally("corroborated")} corroborated, ${tally("verified")} verified, ${tally("superseded")} superseded)`);

  // D11 (compact list_rails): the default answer is one short line and one lean row per rail, under
  // 25 KB in the text and in the structured content (the maintainer, 2026-10-16: raised from 15 KB to 20 KB at 56 rails; the maintainer, 2026-10-25: raised to 25 KB at 69 rails, option (a) of the list_rails budget ruling); detail: true is the earlier answer, unchanged.
  {
    const lc = call("list_rails", {});
    const textBytes = Buffer.byteLength(lc.content[0].text), structBytes = Buffer.byteLength(JSON.stringify(lc.structured)), wireBytes = Buffer.byteLength(JSON.stringify({ content: lc.content, structuredContent: lc.structured }));
    const keys = Object.keys(lc.structured.rails[0]).join();
    const lcLines = lc.content[0].text.split("\n");
    ok(!lc.isError && lc.structured.rails.length === db.rails.size && textBytes < 25 * 1024 && structBytes < 25 * 1024,
      `list_rails compact: all ${lc.structured.rails.length} rails; text ${(textBytes / 1024).toFixed(1)} KB, structured ${(structBytes / 1024).toFixed(1)} KB, both on the wire ${(wireBytes / 1024).toFixed(1)} KB (full answer ${(Buffer.byteLength(JSON.stringify({ content: lr.content, structuredContent: lr.structured })) / 1024).toFixed(0)} KB)`);
    ok(keys === "rail,name,governing_authority,snapshot,counts,rail_facts,product_count"
      && lc.structured.rails.every(r => r.counts.total === r.counts.draft + r.counts.corroborated + r.counts.verified + r.counts.superseded)
      && lc.structured.rails.every((r, i) => r.rail === lr.structured.rails[i].rail && r.counts.total === lr.structured.rails[i].counts.total && r.rail_facts === lr.structured.rails[i].rail_facts && r.product_count === lr.structured.rails[i].products.count),
      "list_rails compact: each row is rail, name, governing authority, snapshot, counts by status, rail facts and product count, equal to the detail answer's figures");
    ok(/detail: true/.test(lcLines[0]) && lcLines.some(l => l.startsWith("pix: ") && /2 products\./.test(l)) && lc.content[0].text.includes(LIMITS) && lc.content[0].text.includes(`snapshot ${db.snapshot}`) && lc.content[0].text.includes(shortCommit(db.commit)) && lc.structured.provenance.snapshot === db.snapshot,
      "list_rails compact: the first line says how to get the full answer, the text and the structured content both carry provenance and the limits line");
    const ld = call("list_rails", { detail: true });
    ok(ld.structured.rails.length === db.rails.size && ld.structured.rails.every(r => r.products && r.known_gaps && r.watch && "stale_checks" in r) && Object.keys(ld.structured).join() === "limits,corpus_built,provenance,rails" && ld.content[0].text.startsWith(`${ld.structured.rails[0].rail}: `) && call("list_rails", { detail: false }).content[0].text === lc.content[0].text,
      "list_rails detail: true returns the full per-rail answer (record label, known gaps, watch, products by name), and detail: false is the compact answer");
    ok(call("list_rails", { detail: "yes" }).isError && call("list_rails", { extra: 1 }).isError, "list_rails: a non-boolean detail and an unknown argument are tool errors");
  }

  // D11 (whole-rail rail_profile): a rail without a facet is an index under 25 KB, and every row leads
  // to the full fact through the facet argument.
  {
    const ri = call("rail_profile", { rail: "pix" });
    const textBytes = Buffer.byteLength(ri.content[0].text), structBytes = Buffer.byteLength(JSON.stringify(ri.structured));
    const idx = ri.structured.index;
    ok(!ri.isError && idx.length === db.facts.filter(f => f.rail === "pix" && !isDated(f.id)).length && textBytes < 25 * 1024 && structBytes < 25 * 1024,
      `rail_profile index, pix: ${idx.length} facts; text ${(textBytes / 1024).toFixed(1)} KB, structured ${(structBytes / 1024).toFixed(1)} KB (was ${(Buffer.byteLength(JSON.stringify(FACETS.flatMap(fc => call("rail_profile", { rail: "pix", facet: fc }).structured.facts), null, 2)) / 1024).toFixed(0)} KB of facts)`);
    const fulls = idx.map(row => call("rail_profile", { rail: "pix", facet: row.facet }).structured.facts[0]);
    ok(idx.every((row, i) => fulls[i].uid === row.uid && fulls[i].question === row.question && fulls[i].status === row.status && fulls[i].tier === row.tier && fulls[i].statement.startsWith(row.statement.replace(/\.\.\.$/, "")) && fulls[i].boundaries.length === row.boundary_count && fulls[i].conflicts.length === row.conflict_count && fulls[i].record_url === row.record_url && fulls[i].cite === row.cite && (fulls[i].notice || undefined) === row.notice),
      "rail_profile index: each row's uid, question, status, opening statement, boundary and conflict counts, record_url and cite match the full fact that rail and facet return");
    ok(idx.map(r => r.facet).join() === FACETS.filter(fc => idx.some(r => r.facet === fc)).join() && idx.every(r => r.statement.length <= 240 && r.statement.length > 0) && ri.structured.gaps.every(g => g.not_yet_drafted.every(fc => FACETS.includes(fc) && !idx.some(r => r.facet === fc))),
      "rail_profile index: facets in the schema's order, each statement one opening of at most 240 characters, missing facets named as gaps");
    ok(/as an index\. Pass facet with a rail for one fact in full, with its detail lines, boundaries and conflicts/.test(ri.content[0].text.split("\n")[0]) && ri.structured.provenance.snapshot === db.snapshot && ri.content[0].text.includes(LIMITS) && ri.structured.full_answer.includes("a facet") && ri.structured.products.length === 2,
      "rail_profile index: the first line says how to get the full fact, provenance and the limits line are present, and the rail's products are still named");
    const rx = call("rail_profile", {});
    const rxBytes = Buffer.byteLength(rx.content[0].text);
    ok(!rx.isError && rx.structured.rails.length === db.rails.size && rx.structured.returned === db.facts.filter(f => !isDated(f.id)).length && rxBytes < 25 * 1024 && rx.structured.rails.every(r => r.facts.every(f => f.uid === `${r.rail}:${f.facet}`)) && /Pass facet with a rail/.test(rx.content[0].text),
      `rail_profile with no rail and no facet: a cross-rail index of ${rx.structured.returned} facts on ${rx.structured.rails.length} rails, facet and status per fact, text ${(rxBytes / 1024).toFixed(1)} KB`);
    const rs = call("rail_profile", { rail: "pix", min_status: "verified" });
    ok(rs.structured.index.length === 0 && rs.structured.gaps.length === 0, "rail_profile index: min_status still filters the index, and a fact it withholds is not reported as a gap (a gap is a facet with no record at all)");
  }

  // D11 (facets from the data): the list is the rail-fact schema's enum, the same one build.mjs reads,
  // and the tool input enum is built from it. A server started where the schema is unreadable stops.
  {
    const schemaFacets = JSON.parse(readFileSync(join(ROOT, "schema", "rail-fact.schema.json"), "utf8")).properties.facet.enum;
    const listed = TOOLS.find(t => t.name === "rail_profile").inputSchema.properties.facet.enum;
    ok(JSON.stringify(FACETS) === JSON.stringify(schemaFacets) && JSON.stringify(listed) === JSON.stringify(schemaFacets) && db.facts.every(f => FACETS.includes(f.facet)) && new Set(db.facts.map(f => f.facet)).size === FACETS.length,
      `facets from the data: the ${FACETS.length} facets equal schema/rail-fact.schema.json's enum, in its order, the tool input enum is built from them, and every one of the ${db.facts.length} rail facts in corpus.json uses one`);
    const tmp = mkdtempSync(join(tmpdir(), "orca-mcp-facets-"));
    try {
      mkdirSync(join(tmp, "scripts")); mkdirSync(join(tmp, "schema"));
      copyFileSync(fileURLToPath(import.meta.url), join(tmp, "scripts", "mcp.mjs"));
      symlinkSync(join(ROOT, "dist"), join(tmp, "dist"));
      const run = (input) => spawnSync(process.execPath, [join(tmp, "scripts", "mcp.mjs")], { input, encoding: "utf8", stdio: ["pipe", "pipe", "pipe"] });
      const noSchema = run("");
      ok(noSchema.status === 1 && /cannot read the facet list from .*rail-fact\.schema\.json/.test(noSchema.stderr), "facets from the data: with no schema the server stops at start, exit 1, naming the file it could not read");
      writeFileSync(join(tmp, "schema", "rail-fact.schema.json"), JSON.stringify({ properties: { facet: { enum: [] } } }));
      const emptyEnum = run("");
      ok(emptyEnum.status === 1 && /not a non-empty list of distinct facet names/.test(emptyEnum.stderr), "facets from the data: an empty or duplicated facet enum stops the server at start too");
      writeFileSync(join(tmp, "schema", "rail-fact.schema.json"), JSON.stringify({ properties: { facet: { enum: [...schemaFacets, "future-facet"] } } }));
      const tl = run(JSON.stringify({ jsonrpc: "2.0", id: 1, method: "tools/list" }) + "\n");
      const shown = JSON.parse(tl.stdout.split("\n")[0]).result.tools.find(t => t.name === "rail_profile");
      ok(tl.status === 0 && shown.inputSchema.properties.facet.enum.length === schemaFacets.length + 1 && shown.inputSchema.properties.facet.enum.at(-1) === "future-facet" && shown.description.includes("future-facet"),
        "facets from the data: a facet added to the schema reaches the tool's input enum and description with no edit to mcp.mjs");
    } finally { rmSync(tmp, { recursive: true, force: true }); }
  }

  // D11 (drain before exit): a client that writes its requests and closes stdin at once still gets
  // every answer whole. Three answers of 100 KB and more each, well past a pipe's 64 KB buffer,
  // so a server that exits on stdin close cuts the first line and drops the rest.
  {
    const req = (id, name, args) => JSON.stringify({ jsonrpc: "2.0", id, method: "tools/call", params: { name, arguments: args } });
    const input = [req(1, "compare_code", { code: "AC01" }), req(2, "search", { query: "insufficient", limit: 50 }), req(3, "compare_code", { code: "AC04" })].join("\n") + "\n";
    const child = spawnSync(process.execPath, [fileURLToPath(import.meta.url)], { input, encoding: "utf8", maxBuffer: 64 * 1024 * 1024, stdio: ["pipe", "pipe", "ignore"] });
    const outLines = (child.stdout || "").split("\n").filter(Boolean);
    const parsed = outLines.map(l => { try { return JSON.parse(l); } catch { return null; } });
    const want = [call("compare_code", { code: "AC01" }), call("search", { query: "insufficient", limit: 50 }), call("compare_code", { code: "AC04" })];
    ok(child.status === 0 && outLines.length === 3 && parsed.every((m, i) => m && m.id === i + 1 && !m.result.isError && m.result.content[0].text === want[i].content[0].text)
      && outLines.every(l => Buffer.byteLength(l) > 65536),
      `drain: three requests then stdin closed at once return three whole answers (${outLines.map(l => (Buffer.byteLength(l) / 1024).toFixed(0) + " KB").join(", ")}), each equal to the in-process answer, exit ${child.status}`);
  }

  // Citations (an unpublished project note, decisions 1, 2, 6): a provenance block on every envelope,
  // equal to corpus.json's own fields, and record_url plus a one-line cite on every per-record answer.
  const wantProv = { format_version: db.format_version, built: db.built, snapshot: db.snapshot, commit: db.commit, license: db.license };
  for (const [n, a] of [["list_rails", {}], ["search", { query: "insufficient" }], ["compare_code", { code: "AC01" }], ["rail_profile", { rail: "us-ach", facet: "limits" }], ["pending_changes", {}]]) {
    const r = call(n, a);
    ok(JSON.stringify(r.structured.provenance) === JSON.stringify(wantProv), `provenance: ${n} envelope carries format_version, built, snapshot, commit and licence equal to corpus.json's`);
  }
  // A per-record answer reads as the record's own state, whatever that is today: a draft says DRAFT
  // first and in its notice, trust and cite; a corroborated record says none of that, and its trust
  // and cite name an agent's check; a verified one names the person's check. The cases below that
  // ask about a named record (us-ach R01, R10) test this, never that the record is corroborated: a
  // re-check may move it (2026-10-19 returned R01 to draft), which changes the branch, not the result.
  const fromDisk = uid => JSON.parse(readFileSync(CORPUS_FILE, "utf8")).entries.find(e => e.uid === uid);
  const readsAsState = (a, text, rec) => {
    const s = rec.effective_status || rec.currency.status, stored = rec.currency.status;
    if (!a || a.status !== s || a.stored_status !== stored || !a.cite.startsWith(`Orca ${rec.uid} (${rec.name}), ${s}`)) return false;
    if (s === "draft") return text.startsWith("DRAFT") && a.notice.startsWith("DRAFT") && a.trust.includes("DRAFT");
    if (s === "corroborated") return !text.startsWith("DRAFT") && a.notice === null && /(^|\. )Corroborated: /.test(a.trust) && a.trust.includes("Not verified") && a.cite.includes("checked by an agent against");
    if (s === "verified") return !text.startsWith("DRAFT") && a.notice === null && /(^|\. )Verified on /.test(a.trust);
    return s === "superseded" && a.notice.startsWith("SUPERSEDED");
  };
  const rR10 = call("lookup_code", { rail: "us-ach", code: "R10" });
  const aR10 = rR10.structured.answer;
  ok(aR10.record_url === "https://orcacompass.com/data/records/us-ach/R10.json", `lookup_code: record_url ${aR10.record_url}`);
  ok(readsAsState(aR10, rR10.content[0].text, fromDisk("us-ach:R10")) && aR10.cite.includes(`snapshot ${db.snapshot}, commit ${db.commit.replace(/-dirty$/, "").slice(0, 8)}`) && aR10.cite.includes(aR10.record_url) && aR10.cite.includes(db.license.spdx) && rR10.content[0].text.includes(`Cite: ${aR10.cite}`),
    `cite: lookup_code us-ach R10 reads as its own state (${aR10.status}) and carries snapshot, commit, record_url and licence (${aR10.cite})`);
  // Draft fixtures are chosen by state, never by name: a named record leaves the draft tier the day it is corroborated.
  const noSource = db.entries.find(r => effStatus(r) === "draft" && r.currency.status === "draft" && r.currency.corroboration.length === 0);
  const draftHit = noSource ? call("lookup_code", { rail: noSource.rail, code: noSource.id }).structured.answer : null;
  ok(draftHit && draftHit.cite.includes("draft, checked by nobody") && draftHit.cite.includes("no sources checked"), "cite: a draft with no source names both plainly, never a source it has not checked");
  const factLimits = call("rail_profile", { rail: "us-ach", facet: "limits" }).structured.facts[0];
  ok(factLimits.record_url === `https://orcacompass.com/data/records/us-ach/${factLimits.id}.json` && factLimits.cite.startsWith(`Orca ${factLimits.uid} (`), `cite: a rail fact (${factLimits.uid}) carries record_url and cite the same way as a code`);
  const hitSame = call("search", { query: "R10", rails: ["us-ach"] }).structured.hits.find(h => h.id === "R10");
  ok(hitSame && hitSame.cite === aR10.cite && hitSame.record_url === aR10.record_url, "cite: a search hit for a code carries the same cite and record_url as lookup_code for it");
  const cmpCol = call("compare_code", { code: "AC01" }).structured.records[0];
  ok(cmpCol.cite && cmpCol.record_url, "cite: a compare_code column carries record_url and cite");

  // Question 1: R01 retry and return rate. What R01 says is the record's to say and a re-check may
  // change it (2026-10-19 rewrote its retry rule and dates); what is tested is that the server finds
  // it in any case, hands it over as corpus.json holds it, and reads its trust from its own state.
  const q1 = call("lookup_code", { rail: "us-ach", code: "r01" });
  const a01 = q1.structured.answer, r01 = a01?.record, t01 = q1.content[0].text;
  const disk01 = fromDisk("us-ach:R01");
  ok(!q1.isError && r01 && disk01 && r01.id === "R01" && JSON.stringify(r01) === JSON.stringify(disk01) && typeof r01.retry.allowed === "boolean" && r01.retry.rule.length > 0,
    `Q1 lookup_code us-ach r01 (lower case): returns R01 whole, as corpus.json holds it, with its retry decision (${r01 ? (r01.retry.allowed ? "allowed" : "not allowed") : "missing"}) and rule`);
  ok(r01 && r01.facts.return_windows.length > 0 && t01.includes(JSON.stringify(r01.retry.rule)) && r01.facts.return_windows.every(w => w.by && t01.includes(JSON.stringify(w.deadline))) && t01.includes(`"counts_toward": ${JSON.stringify(r01.facts.counts_toward, null, 2).replace(/\n/g, "\n" + " ".repeat(8))}`),
    `Q1 R01: the text an agent reads carries the record's retry rule, each of its ${r01 ? r01.facts.return_windows.length : 0} return windows and the rates it counts toward (${r01 ? r01.facts.counts_toward.join(", ") || "none" : "missing"})`);
  ok(a01 && disk01 && JSON.stringify(a01.currency) === JSON.stringify(disk01.currency) && JSON.stringify(a01.basis) === JSON.stringify(disk01.basis) && a01.source_class === disk01.source_class && t01.includes(`Effective since: ${disk01.currency.effective_since}.`),
    `Q1 R01: currency, basis and source class as the record holds them (effective since ${disk01?.currency.effective_since}, confidence ${disk01?.basis.confidence}, ${disk01?.source_class || "no source class"})`);
  ok(t01.includes(LIMITS) && q1.structured.limits === LIMITS && readsAsState(a01, t01, disk01),
    `Q1 R01: limits line present, and the answer reads as the record's own state (${a01?.status}: ${a01?.status === "draft" ? "DRAFT first, in the notice, trust and cite" : "no DRAFT, an agent's check named in trust and cite"})`);

  // Question 2: AC01 across SEPA. Decoupled from the live corpus (the maintainer, 2026-10-21; Q2 on 2026-10-24): a SEPA
  // AC01 record that holds the trust state the case reads (high confidence, corroborated, every check
  // authoritative primary, basis citing EPC) is read live; one that does not, as when a re-check returns it
  // to draft, is pinned in this check's in-memory copy as a clone with that state and its own facts, and
  // every pin is undone after. The case still fails if compare_code drops a scheme, misreports a record's
  // trust state or loses a scheme's windows, whatever re-checks do to the four records.
  {
    const trusted = r => r.basis.confidence === "high" && effStatus(r) === "corroborated" && sourcesOf(r).every(k => k.source_class === "authoritative_primary") && /EPC/.test(r.basis.sources);
    const pinTrust = r => {
      const currency = { ...r.currency, status: "corroborated", corroboration: sourcesOf(r).map(k => ({ ...k, source_class: "authoritative_primary" })) };
      return { ...r, currency, effective_status: "corroborated", effective_status_reason: null, source_class: currency.corroboration.length ? "authoritative_primary" : null, pre_rules_check: derivePreRules(currency),
        basis: { ...r.basis, confidence: "high", sources: /EPC/.test(r.basis.sources) ? r.basis.sources : `${r.basis.sources} EPC` } };
    };
    const unpin = [], pinned = [];
    try {
      for (const old of db.entries.filter(r => r.id === "AC01" && r.rail.startsWith("sepa-") && !trusted(r))) {
        const i = db.entries.indexOf(old); db.entries[i] = pinTrust(old); pinned.push(old.rail); unpin.push(() => { db.entries[i] = old; });
      }
      const q2 = call("compare_code", { code: "AC01" });
      const recs = q2.structured.records;
      const sepa = recs.filter(a => a.rail.startsWith("sepa-"));
      ok(sepa.length === 4 && recs.length >= 4, `Q2 compare_code AC01: all four SEPA schemes among ${recs.length} records on ${recs.map(a => a.rail).join(", ")}`);
      ok(sepa.every(a => a.basis.confidence === "high" && a.status === "corroborated" && a.currency.corroboration.every(k => k.source_class === "authoritative_primary") && /EPC/.test(a.basis.sources)),
        `Q2 AC01: the four SEPA records are high confidence, corroborated against authoritative primary sources, cited to EPC (${pinned.length ? `pinned: ${pinned.join(", ")}; the rest live` : "all live"})`);
      const dl = rail => recs.find(a => a.rail === rail)?.return_windows.map(w => w.deadline).join(" ") || "";
      ok(/D\+5/.test(dl("sepa-sdd-core")) && /D\+3/.test(dl("sepa-sdd-b2b")) && /3 Banking Business Days/.test(dl("sepa-sct")), "Q2 AC01: SDD Core D+5, SDD B2B D+3, SCT 3 business days after settlement");
    } finally { for (const u of unpin.reverse()) u(); }
  }

  // Question 3: pending changes.
  const q3 = call("pending_changes", {});
  const p = q3.structured;
  const r90 = p.not_yet_in_force.find(a => a.rail === "us-ach" && a.id === "R90");
  const uapa = p.in_force_with_later_changes.find(a => a.status === "draft");
  ok(r90 && r90.takes_effect === "2028-03-17" && r90.status === "corroborated", "Q3 pending_changes: R90 in force 2028-03-17, corroborated");
  ok(uapa && uapa.later_dates.length > 0 && uapa.later_dates.every(x => x > db.snapshot) && uapa.status === "draft" && uapa.notice.startsWith(DRAFT_PREFIX) && q3.content[0].text.includes(`${DRAFT_PREFIX}. ${uapa.rail} ${uapa.id}`), `Q3 pending_changes: a draft with later dates (${uapa && uapa.rail} ${uapa && uapa.id}), marked DRAFT`);
  ok(!p.in_force_with_later_changes.some(a => a.rail === "pix-reject" && a.id === "AB03"), `Q3 pending_changes: codes a later catalog merely keeps are not listed (${p.not_yet_in_force.length} not yet in force, ${p.in_force_with_later_changes.length} with later changes, ${p.superseded.length} superseded)`);
  const q3c = call("pending_changes", { min_status: "corroborated" });
  ok(uapa && !q3c.structured.in_force_with_later_changes.some(a => a.rail === uapa.rail && a.id === uapa.id) && q3c.structured.in_force_with_later_changes.every(a => a.status !== "draft") && q3c.structured.not_yet_in_force.every(a => a.status !== "draft"), "pending_changes min_status corroborated drops drafts");

  // Drafts, min_status, search.
  const d = call("lookup_code", { rail: uapa.rail, code: uapa.id });
  ok(d.content[0].text.startsWith(DRAFT_PREFIX) && d.structured.answer.notice.startsWith(DRAFT_PREFIX), "draft lookup begins with the DRAFT notice");
  const dx = call("lookup_code", { rail: uapa.rail, code: uapa.id, min_status: "corroborated" });
  ok(dx.structured.found === false && !dx.structured.answer, "lookup_code min_status corroborated withholds a draft");
  const s = call("search", { query: "insufficient funds", rails: ["us-ach"] });
  ok(s.structured.hits[0]?.id === "R01", `search "insufficient funds" on us-ach: top hit ${s.structured.hits[0]?.id}, ${s.structured.total_matches} match(es)`);
  const all = call("search", { query: "invalid", limit: 50 });
  const corr = call("search", { query: "invalid", min_status: "corroborated", limit: 50 });
  ok(all.structured.hits.some(h => h.status === "draft") && corr.structured.hits.length && corr.structured.hits.every(h => h.status !== "draft"), `search min_status corroborated excludes drafts (${all.structured.total_matches} vs ${corr.structured.total_matches} matches)`);
  const bad = call("lookup_code", { rail: "nope", code: "R01" });
  const miss = call("lookup_code", { rail: "mastercard-decline", code: "4853" });
  ok(bad.isError && miss.isError && /Known gaps/.test(miss.content[0].text), "bad rail and missing code return tool errors naming known gaps");

  // Multi-source shape: corroboration is a list on every record, never a bare object.
  const withSources = db.entries.filter(r => r.currency.status === "corroborated");
  ok(db.entries.every(r => Array.isArray(r.currency.corroboration)) && withSources.length > 0 && withSources.every(r => r.currency.corroboration.length >= 1),
    `multi-source: corroboration is a list on all ${db.entries.length} records; ${withSources.length} corroborated, each with at least one source`);

  // FR-1: uid names an entry across the corpus, and related holds uids that resolve anywhere.
  const every = [...db.entries, ...db.facts];
  const uids = new Set(every.map(r => r.uid));
  ok(every.every(r => r.uid === `${r.rail}:${r.id}`) && uids.size === every.length,
    `uid: all ${every.length} entries carry uid <rail>:<id>, all unique corpus-wide`);
  const links = every.flatMap(r => (r.related || []).map(x => [r.uid, x]));
  const crossLinks = links.filter(([a, b]) => a.slice(0, a.indexOf(":")) !== b.slice(0, b.indexOf(":")));
  ok(links.every(([, x]) => x.includes(":") && uids.has(x)),
    `related: all ${links.length} links are uids and resolve in the corpus (${crossLinks.length} cross-rail)`);
  ok(every.every(r => r.rail_name && r.governing_authority && r.snapshot),
    "self-contained: every entry names its rail, its governing authority and the rail snapshot");

  // FR-2: source_class is the strongest class an entry has been checked against, or null.
  ok(every.every(r => "source_class" in r && (sourcesOf(r).length ? r.source_class === strongest(sourcesOf(r)).source_class : r.source_class === null)),
    `source_class: strongest class on every entry, null on the ${every.filter(r => r.source_class === null).length} with no source yet`);
  const corrOne = db.entries.find(r => r.currency.status === "corroborated");
  // The draft is chosen by state, a draft with no source at all, not as the first draft in corpus
  // order: since the 2026-10-11 rule 3 pass the first draft (ca-acss:900) keeps the checks it had.
  ok(new RegExp(`^corroborated by an agent \\(.*\\), \\d+ sources? on \\d+ hosts?${preRulesOf(corrOne) === true ? `, ${PRE_RULES_WORDS}` : ""}$`).test(tierText(corrOne)) && tierText(db.entries.find(r => r.currency.status === "draft" && !sourcesOf(r).length)) === "draft (no source yet)",
    `tier and class read together: "${tierText(corrOne)}" and "draft (no source yet)"`);
  ok(every.every(r => "effective_status" in r && "effective_status_reason" in r),
    `effective_status: written on every entry; ${every.filter(r => r.effective_status !== r.currency.status).length} read as draft because their only check has gone stale`);

  // PS-11: a code and a rail fact that carry a boundary say so in both the structured answer and
  // the text; a code and a rail fact that carry none say nothing and are not weakened.
  const bWith = every.filter(r => (r.boundaries || []).length);
  ok(every.every(r => Array.isArray(r.boundaries)),
    `boundaries: a list on every entry; ${bWith.length} of ${every.length} name something Orca cannot determine, ${every.length - bWith.length} carry none`);
  const b61 = call("lookup_code", { rail: "us-ach", code: "R61" }).structured.answer;
  const t61 = call("lookup_code", { rail: "us-ach", code: "R61" }).content[0].text;
  ok(b61.boundaries.some(b => b.kind === "scope" && /transaction type/.test(b.needs) && b.from === "applies_to")
    && b61.boundaries.some(b => b.kind === "eligibility" && b.from === "us-ach:rule.dishonor-codes-exclude-iat")
    && (t61.match(/Orca cannot determine which transaction type the entry used\./g) || []).length === 1
    && /read from us-ach:rule\.dishonor-codes-exclude-iat/.test(t61),
    "boundaries: us-ach R61 carries its own scope and the excluding rule, and the text asks the question once with both places named");
  const b90 = call("lookup_code", { rail: "us-ach", code: "R90" }).structured.answer;
  ok(b90.boundaries.some(b => b.kind === "window" && b.from === "currency.effective_since" && /2028-03-17/.test(b.detail)) && b90.in_force === false,
    "boundaries: us-ach R90, effective 2028-03-17, names the payment date as the thing Orca cannot determine");
  // The account-type boundary is chosen by state, not by name: the build derives it from a record's
  // own applies_to (its self-test covers that on a fixture), and a re-check may widen a named code's
  // scope and so drop it (2026-10-19 did, on us-ach R10 and R11). What is tested here is the server:
  // the boundary reaches the answer as corpus.json holds it, and its question reaches the text.
  const acctType = b => /consumer account or a business account/.test(b.needs);
  const bAcct = db.entries.find(r => !isDated(r.id) && (r.boundaries || []).some(acctType));
  const rAcct = bAcct ? call("lookup_code", { rail: bAcct.rail, code: bAcct.id }) : null;
  ok(rAcct && !rAcct.isError && JSON.stringify(rAcct.structured.answer.boundaries) === JSON.stringify(bAcct.boundaries) && rAcct.structured.answer.boundaries.some(acctType)
    && rAcct.content[0].text.includes("Orca cannot determine whether the account is a consumer account or a business account."),
    `boundaries: a code recorded for one account type (${bAcct ? bAcct.uid : "none in the corpus"}) names the account type in its answer and its text`);
  const bq = db.entries.find(r => !isDated(r.id) && !(r.boundaries || []).length);
  const bqr = call("lookup_code", { rail: bq.rail, code: bq.id });
  ok(bqr.structured.answer.boundaries.length === 0 && !/Orca cannot determine/.test(bqr.content[0].text),
    `boundaries: a code with none (${bq.uid}) returns an empty list and its text carries no qualifier`);
  const bf = call("rail_profile", { rail: "us-ach", facet: "limits" }).structured.facts[0];
  const bft = call("rail_profile", { rail: "us-ach", facet: "limits" }).content[0].text;
  ok(bf.boundaries.some(b => b.kind === "eligibility" && b.from === "us-ach:rule.limits-eligibility-limits-not-just-dollar-limits")
    && bf.boundaries.some(b => b.kind === "not_public") && /Orca cannot determine/.test(bft),
    "boundaries: rail_profile us-ach limits names the rule's eligibility condition and the unpublished governing text");
  // PS-2 (the maintainer, 2026-10-19): the build's not_public boundary names the rulebook where the record's own source class
  // is public_primary or authoritative_primary, and the operator's own text otherwise, on every flagged record.
  {
    const flagged = [...db.entries, ...db.facts].filter(r => r.currency.primary_not_public === true);
    const wrong = flagged.filter(r => { const b = (r.boundaries || []).find(x => x.kind === "not_public"); return !b || b.label !== (RULEBOOK_CLASSES.has(r.source_class) ? "the operator's rulebook" : "the operator's own text") || /own text is not the source/.test(b.detail) === RULEBOOK_CLASSES.has(r.source_class); });
    const book = flagged.filter(r => RULEBOOK_CLASSES.has(r.source_class)).length;
    ok(flagged.length > 0 && wrong.length === 0,
      `boundaries: every primary_not_public record (${flagged.length}; ${book} with an operator or regulator source) names the rulebook or the operator's own text by its own source class${wrong.length ? `; wrong on ${wrong.slice(0, 5).map(r => r.uid).join(", ")}` : ""}`);
  }
  const qf2 = db.facts.find(f => !isDated(f.id) && !(f.boundaries || []).length);
  const qf2r = call("rail_profile", { rail: qf2.rail, facet: qf2.facet });
  ok(qf2r.structured.facts.find(f => f.uid === qf2.uid).boundaries.length === 0 && !/Orca cannot determine/.test(qf2r.content[0].text),
    `boundaries: a rail fact with none (${qf2.uid}) returns an empty list and its text carries no qualifier`);

  // OC-6: lookup_code and rail_profile name the source conflicts that affect the entry.
  if (existsSync(CONFLICTS_FILE)) {
    const reg = JSON.parse(readFileSync(CONFLICTS_FILE, "utf8"));
    const r11 = call("lookup_code", { rail: "us-ach", code: "R11" });
    const k11 = r11.structured.answer?.conflicts || [];
    ok(k11.length === 1 && k11[0].id === "us-ach-r11-unauthorized-return-rate" && k11[0].status === "resolved" && /^R11 counts/.test(k11[0].resolution?.finding) && k11[0].resolution.on === "2026-09-19" && !("open" in k11[0]) && r11.content[0].text.includes("Source conflict (resolved) us-ach-r11-unauthorized-return-rate"),
      "conflicts: lookup_code us-ach R11 returns the resolved R11 conflict with its finding and date");
    const plain01 = call("lookup_code", { rail: "us-ach", code: "R01" });
    ok(Array.isArray(plain01.structured.answer.conflicts) && plain01.structured.answer.conflicts.length === 0 && !plain01.content[0].text.includes("Source conflict"), "conflicts: an unaffected code (us-ach R01) returns none");
    const rr05 = call("lookup_code", { rail: "ch-sps-status", code: "RR05" });
    const krr05 = rr05.structured.answer?.conflicts || [];
    ok(krr05.length === 1 && krr05[0].id === "ch-sps-rr05-scope" && krr05[0].status === "unresolved" && /SIX/.test(krr05[0].open) && !("resolution" in krr05[0]) && /what would settle it/.test(rr05.content[0].text),
      "conflicts: lookup_code ch-sps-status RR05 returns the unresolved scope conflict and what would settle it");
    const hrs = call("rail_profile", { rail: "ch-sic", facet: "hours" });
    const khrs = hrs.structured.facts[0]?.conflicts || [];
    ok(khrs.length === 1 && khrs[0].status === "superseded" && khrs[0].resolution?.finding && /Source conflict \(superseded\)/.test(hrs.content[0].text), "conflicts: rail_profile ch-sic hours returns the superseded weekend hours conflict with its resolution");
    const quiet = db.facts.find(f => !isDated(f.id) && !conflictsOf(db, f.uid).length);
    const qf = call("rail_profile", { rail: quiet.rail, facet: quiet.facet }).structured.facts.find(f => f.uid === quiet.uid);
    ok(qf && qf.conflicts.length === 0, `conflicts: an unaffected rail fact (${quiet.uid}) returns none`);
    // Every reason code and rail fact the register names is reached, and carries that conflict.
    const named = reg.conflicts.flatMap(c => c.affects.filter(a => a.kind === "reason-code" || a.kind === "rail-fact").map(a => [c.id, a]));
    const missed = named.filter(([id, a]) => {
      const [rail, rid] = a.uid.split(":");
      const got = a.kind === "reason-code"
        ? call("lookup_code", { rail, code: rid, include_superseded: true }).structured.answer
        : call("rail_profile", { rail, facet: rid }).structured.facts.find(f => f.uid === a.uid);
      return !got || !got.conflicts.some(c => c.id === id);
    });
    ok(missed.length === 0, `conflicts: all ${named.length} reason code and rail fact uids named in dist/conflicts.json (${reg.conflicts.length} conflicts) return their conflict${missed.length ? `; missed ${missed.map(([id, a]) => `${a.uid} (${id})`).join(", ")}` : ""}`);
  } else ok(false, "conflicts: dist/conflicts.json is missing; run node scripts/build.mjs");

  // product_view (decision 7, approved 2026-09-23): tiers, trust first, the inherited caveat, errors, discoverability.
  if (existsSync(PRODUCTS_FILE)) {
    const pj = JSON.parse(readFileSync(PRODUCTS_FILE, "utf8"));
    const bytes = v => Buffer.byteLength(JSON.stringify(v));
    const first = r => r.content[0].text.split("\n");
    // Pix Automatico's split as products.json states it, so a record changing tier moves the expectation with it.
    const PAT = pj.products.find(v => v.uid === "pix:txn.pix-automatico").trust;
    const paSplit = `${PAT.members} member records, ${["corroborated", "verified", "draft", "superseded"].filter(t => PAT.by_status[t]).map(t => `${PAT.by_status[t]} ${t}`).join(", ")}`;
    const t0 = call("product_view", {});
    const pa0 = t0.structured.products.find(b => b.uid === "pix:txn.pix-automatico");
    // A product every member of which is a draft, whichever that is today (products.json decides).
    const WD = pj.products.find(v => v.trust.members > 0 && v.trust.by_status.draft === v.trust.members);
    const pt0 = WD && t0.structured.products.find(b => b.uid === WD.uid);
    ok(!t0.isError && t0.structured.returned === pj.products.length && t0.structured.products.every(b => b.trust.split_text && b.counts && b.slug && b.rail) && t0.structured.limits === LIMITS && first(t0)[1] === LIMITS,
      `product_view(): lists all ${pj.products.length} products with rail, slug, member counts and trust split, LIMITS on the second line`);
    ok(pa0 && PAT.by_status.corroborated > 0 && pa0.trust.by_status.corroborated === PAT.by_status.corroborated && pa0.trust.by_status.draft === PAT.by_status.draft && !pa0.trust.wholly_draft
      && (!WD || (pt0 && pt0.trust.wholly_draft && pt0.trust.by_status.draft === pt0.trust.members && t0.content[0].text.includes(`Trust: ${pt0.trust.members} member records, all ${pt0.trust.members} draft`)))
      && t0.content[0].text.includes(`Trust: ${paSplit}`),
      `product_view(): trust split on every line (Pix Automatico ${paSplit}; ${WD ? `${WD.name} wholly draft` : "no product is wholly draft in this corpus"})`);
    const t1 = call("product_view", { rail: "pix" });
    ok(!t1.isError && t1.structured.products.map(b => b.slug).sort().join() === "pix-automatico,pix-cobranca" && t1.structured.candidates.some(c => c.uid === "pix:txn.pix-agendado") && /Not a product: pix:txn\.pix-agendado/.test(t1.content[0].text),
      "product_view(rail pix): the rail's two products, and Pix Agendado listed as not a product with the reason");
    const t1a = call("product_view", { rail: "us-ach" });
    ok(!t1a.isError && t1a.structured.returned === 0 && t1a.structured.entry_classes.length === 2 && /No product is derived on us-ach/.test(t1a.content[0].text),
      "product_view(rail us-ach): no product is an answer, not an error, and the two sec_code entry classes say why");

    const full = pj.products.find(p => p.uid === "pix:txn.pix-automatico");
    const sum = call("product_view", { rail: "pix", product: "pix-automatico" });
    const s2 = sum.structured;
    const nRules = s2.rules_by_facet.reduce((n, g) => n + g.count, 0);
    ok(!sum.isError && first(sum)[0].startsWith(`Trust: Pix Automatico (pix:txn.pix-automatico) has ${paSplit}`) && first(sum)[1] === LIMITS
      && Object.keys(s2).slice(0, 4).join() === "limits,corpus_built,provenance,trust" && s2.trust.by_status.draft === PAT.by_status.draft,
      "product_view summary: the trust split leads the text, LIMITS follows, and trust is the first key after limits in the structured content");
    ok(nRules === full.counts.rules && !JSON.stringify(s2).includes('"statement"') && s2.timings.length === full.rules.filter(r => r.parameters.length).length && s2.timings.length > 0
      && s2.own_code_sets.length === 3 && s2.own_code_sets.every(c => c.codes.length === c.value_count && !("values" in c)) && s2.states.length === 5 && s2.authorisation.length === 1 && s2.what_it_is.summary,
      `product_view summary: what it is, authorisation, ${s2.states.length} states, 3 code sets (codes only), ${s2.timings.length} timings, ${nRules} rule names by facet and no rule statement`);
    // A member's own check (the maintainer 2026-09-28): products.json carries { sources, hosts, carried } on each
    // member, and every line here reads as a page does: checked by an agent against N sources on H hosts.
    const sumBody = sum.content[0].text.split("\n\n{")[0];
    const membersFull = membersOf(full);
    const oneFresh = full.rules.find(r => r.status === "corroborated" && r.check && r.check.carried === 0);
    ok(first(sum)[0].includes("Corroborated members were checked by an agent against public sources, not by a person; each member's line says against how many sources on how many hosts.")
      && !first(sum)[0].includes("core.json") && !/\$\{/.test(sum.content[0].text) && !/\[Corroborated \(/.test(sumBody) && !/\[corroborated[;\]]/.test(sumBody),
      "product_view: the trust line says a corroborated member is an agent's check and each member's line gives its counts; no core.json pointer, no unfilled template, no bare Corroborated label");
    ok(oneFresh && tierLabel(oneFresh) === `Corroborated by an agent (${className(oneFresh.source_class)}), ${oneFresh.check.sources} source${oneFresh.check.sources === 1 ? "" : "s"} on ${oneFresh.check.hosts} host${oneFresh.check.hosts === 1 ? "" : "s"}${oneFresh.pre_rules_check === true ? `, ${PRE_RULES_WORDS}` : ""}`
      && sumBody.includes(`${oneFresh.name} [${tierLabel(oneFresh)}]`),
      `product_view member numbers: a fresh member (${oneFresh && oneFresh.uid}) reads "${oneFresh && tierLabel(oneFresh)}" in the summary, from its own check`);
    // Every corroborated member of every product says its numbers, and none is left with the stored label or a pointer.
    const allViews = pj.products.map(p => call("product_view", { rail: p.rail, product: p.slug }));
    const allDetails = pj.products.map(p => call("product_view", { rail: p.rail, product: p.slug, detail: "rules" }));
    ok(allViews.every(r => !r.content[0].text.includes("core.json (currency.corroboration)") && !r.content[0].text.includes("source and host counts")) && allDetails.every(r => !r.content[0].text.includes("source and host counts"))
      && pj.products.every(p => membersOf(p).filter(m => m.status === "corroborated").every(m => m.check && m.check.sources > 0 && m.check.hosts > 0 && tierLabel(m).includes(`${m.check.sources} source`))),
      `product_view: none of the ${pj.products.length} products carries the core.json pointer for counts, and every corroborated member of each has its own numbers`);
    const carriedAll = membersFull.filter(m => m.status === "corroborated" && m.check && m.check.carried === m.check.sources);
    const carriedSome = pj.products.flatMap(membersOf).filter(m => m.status === "corroborated" && m.check && m.check.carried > 0 && m.check.carried < m.check.sources);
    // Since migrate.mjs step 10 (2026-09-29) Pix Automatico may have no member resting only on carried
    // checks; then the trust line carries no carry sentence and no member line a carry label (the
    // sentence itself is covered by the carryLine fixture below).
    const carrySentence = /only on checks carried over|in part on checks carried over/;
    ok(carriedAll.length > 0
      ? first(sum)[0].includes(`Of these, ${carriedAll.length} record${carriedAll.length === 1 ? "" : "s"} rest${carriedAll.length === 1 ? "s" : ""} only on checks carried over from the record${carriedAll.length === 1 ? " it was" : "s they were"} split from in the 2026-09 migration and not re-read since; ${carriedAll.length === 1 ? "its line says" : "their lines say"} so.`)
        && carriedAll.every(m => sumBody.includes(`[${tierLabel(m)}`) && tierLabel(m).endsWith(", carried over from the record it was split from in the 2026-09 migration and not re-read since")) && s2.trust.carried_over.all === carriedAll.length
      : s2.trust.carried_over.all === 0 && (s2.trust.carried_over.some > 0
        || (!carrySentence.test(first(sum)[0]) && !membersFull.some(m => tierLabel(m).includes("carried over")))),
      carriedAll.length > 0
        ? `product_view carry: the ${carriedAll.length} members of Pix Automatico whose every check was carried over say so on their own line and in the trust line`
        : "product_view carry: Pix Automatico has no member resting only on carried checks, and neither the trust line nor any member line says one was carried over");
    // A partly carried member (none today, so a fixture) says "C of N carried over"; a fresh one says nothing of a carry.
    const fx = { status: "corroborated", source_class: "secondary", check: { sources: 3, hosts: 2, carried: 1 } };
    ok(tierLabel(fx) === "Corroborated by an agent (secondary), 3 sources on 2 hosts, 1 of 3 carried over in the 2026-09 migration and not re-read since"
      && tierLabel({ ...fx, check: { sources: 1, hosts: 1, carried: 0 } }) === "Corroborated by an agent (secondary), 1 source on 1 host"
      && tierLabel({ ...fx, check: { sources: 2, hosts: null, carried: 0 } }) === "Corroborated by an agent (secondary)"
      && memberCiteTier({ ...fx, stored_status: "corroborated" }) === "corroborated (secondary), checked by an agent against 3 public sources on 2 hosts, 1 of 3 carried over in the 2026-09 migration and not re-read since"
      && tierLabel({ status: "draft", tier: { label: "Draft, unchecked" }, check: null }) === "Draft, unchecked" && tierLabel({ status: "draft", tier: "Draft, unchecked" }) === "Draft, unchecked",
      "product_view member wording: partly carried reads \"C of N carried over\", fresh reads no carry, a member with no host count states none, a draft keeps its stored label");
    ok(carriedMembers({ transaction_type: { ...fx, status: "corroborated" }, rules: [{ status: "corroborated", check: { sources: 2, hosts: 1, carried: 2 } }, { status: "draft", check: { sources: 1, hosts: 1, carried: 1 } }] }).all === 1
      && carryLine({ transaction_type: fx, rules: [] }).includes("Of these, 1 record in part on checks carried over from the record it was split from"),
      "product_view carry: the trust line counts only corroborated members, all and in part");
    // The stored label's two not-public variants: only a member carrying the build's primary_not_public flag may hold either,
    // the variant follows the member's own source class, and a flagged corroborated member's line says the same variant.
    const NP_RE = /not from (operator's text|the operator's rulebook)/;
    ok(pj.products.every(p => membersOf(p).every(m => !NP_RE.test(m.tier?.label || "") || m.primary_not_public === true))
      && pj.products.every(p => membersOf(p).every(m => !NP_RE.test(m.tier?.label || "") || m.tier.label.includes(notPublicLabel(m.source_class))))
      && pj.products.every(p => membersOf(p).every(m => m.primary_not_public !== true || m.status !== "corroborated" || tierLabel(m).includes(notPublicLabel(m.source_class)))),
      "F1 product members: no member's stored label carries a not-public wording unless the member carries primary_not_public, the wording follows its source class, and a flagged corroborated member's line says the same");
    ok(tierLabel({ ...fx, primary_not_public: true }) === "Corroborated by an agent, not from operator's text, 3 sources on 2 hosts, 1 of 3 carried over in the 2026-09 migration and not re-read since"
      && tierLabel({ ...fx, source_class: "public_primary", primary_not_public: true }) === "Corroborated by an agent, not from the operator's rulebook, 3 sources on 2 hosts, 1 of 3 carried over in the 2026-09 migration and not re-read since"
      && tierLabel({ ...fx, source_class: "authoritative_primary", primary_not_public: true, pre_rules_check: true }) === `Corroborated by an agent, not from the operator's rulebook, 3 sources on 2 hosts, 1 of 3 carried over in the 2026-09 migration and not re-read since, ${PRE_RULES_WORDS}`
      && tierLabel({ ...fx, primary_not_public: false }) === tierLabel(fx) && !/operator/.test(tierLabel(fx))
      && !/operator/.test(tierLabel({ ...fx, source_class: "public_primary" })),
      "product_view member wording: a flagged member with a public_primary or authoritative_primary source says \"not from the operator's rulebook\", one with only secondary sources keeps \"not from operator's text\", an unflagged one says neither, and the pre-rules qualifier still follows");
    ok(memberCiteTier({ ...fx, stored_status: "corroborated", source_class: "public_primary", primary_not_public: true }).startsWith("corroborated (public primary, not from the operator's rulebook), checked by an agent")
      && memberCiteTier({ ...fx, stored_status: "corroborated", primary_not_public: true }).startsWith("corroborated (secondary, not from operator's text), checked by an agent")
      && !/operator/.test(memberCiteTier({ ...fx, stored_status: "corroborated", source_class: "public_primary" })),
      "product member cite: the cite line carries the same not-public variant as the label, chosen by source class, and none when unflagged");
    const det = call("product_view", { rail: "pix", product: "pix-automatico", detail: "rules" });
    const sizes = { full: bytes(full), rules: bytes(full.rules), summary: bytes(s2), statements: bytes(full.rules.map(r => r.statement)), detail: bytes(det.structured) };
    ok(sizes.summary * 2 < sizes.full, `product_view sizes, Pix Automatico: full view ${(sizes.full / 1024).toFixed(1)} KB, its rules ${(sizes.rules / 1024).toFixed(1)} KB (the statements alone ${(sizes.statements / 1024).toFixed(1)} KB); summary ${(sizes.summary / 1024).toFixed(1)} KB structured, ${(Buffer.byteLength(sum.content[0].text) / 1024).toFixed(1)} KB text; detail "rules" ${(sizes.detail / 1024).toFixed(1)} KB`);
    ok(!det.isError && det.structured.returned === full.counts.rules && det.structured.rules.every(r => r.statement) && first(det)[0].startsWith("Trust: Pix Automatico"),
      `product_view detail "rules": all ${full.counts.rules} rule statements, trust line first`);
    const dm = call("product_view", { rail: "pix", product: "pix-automatico", detail: "messages" });
    const du = call("product_view", { rail: "pix", product: "pix-automatico", detail: "unfaceted" });
    const d1 = call("product_view", { product: "pix:txn.pix-automatico", detail: "pix:rule.automatico-retries-on-later-days" });
    const dc = call("product_view", { rail: "pix", product: "pix-automatico", detail: "codes" });
    ok(dm.structured.returned === full.rules.filter(r => r.facet === "messages").length && dm.structured.rules.every(r => r.facet === "messages") && !dm.structured.inherited
      && du.structured.rules.every(r => !r.facet) && d1.structured.returned === 1 && d1.structured.rules[0].uid === "pix:rule.automatico-retries-on-later-days"
      && dc.structured.code_sets.length === 3 && dc.structured.code_sets.every(c => c.values.length) && /ACCL /.test(dc.content[0].text),
      "product_view detail: a facet, unfaceted, one rule by uid (product named by uid, no rail) and codes each return their slice");

    // The inherited-facet caveat, wherever an inherited facet appears.
    const inh = s2.inherited;
    const sumText = sum.content[0].text.split("\n\n{")[0];
    ok(inh.length === full.inherited.length && inh.length > 0 && inh.every(i => i.product_rule_held === false && i.caveat === (i.rail_fact ? PRODUCT_INHERITED : PRODUCT_INHERITED_NONE))
      && inh.every(i => sumText.includes(`Inherited, ${i.facet}: ${i.caveat}`)) && inh.some(i => i.facet === "finality" && i.rail_fact?.uid === "pix:finality" && i.rail_fact.read_with.tool === "rail_profile"),
      `product_view caveat: each of Pix Automatico's ${inh.length} inherited facets says no product rule is held and that the rail's answer is not asserted to apply unchanged, in the structured content and the text`);
    const dfin = call("product_view", { rail: "pix", product: "pix-automatico", detail: "finality" });
    ok(dfin.structured.returned === 0 && dfin.structured.inherited?.caveat === PRODUCT_INHERITED && dfin.content[0].text.includes(PRODUCT_INHERITED),
      "product_view caveat: detail on an inherited facet returns no rule and the caveat, never the rail's answer as the product's");
    const everyInh = pj.products.map(p => call("product_view", { rail: p.rail, product: p.slug }));
    ok(everyInh.every((r, k) => !r.isError && r.structured.inherited.length === pj.products[k].inherited.length && r.structured.inherited.every(i => i.caveat && r.content[0].text.includes(i.caveat)))
      && everyInh.every((r, k) => first(r)[0] === `Trust: ${pj.products[k].name} (${pj.products[k].uid}) has ${r.structured.trust.split_text} ${PRODUCT_NO_STATUS}`),
      `product_view caveat and trust line: all ${pj.products.length} products lead with their trust line and carry the caveat on each of their ${pj.products.reduce((n, p) => n + p.inherited.length, 0)} inherited facets`);
    const payto = call("product_view", { rail: "au-npp", product: "PayTo" });
    const PTJ = pj.products.find(v => v.uid === "au-npp:txn.mandate-payment").trust, ptWhole = PTJ.by_status.draft === PTJ.members;
    ok(!payto.isError && payto.structured.product.uid === "au-npp:txn.mandate-payment" && payto.structured.trust.wholly_draft === ptWhole && first(payto)[0].startsWith("Trust: ") && (!ptWhole || /Every member is a draft/.test(first(payto)[0])),
      `product_view: PayTo found by a fragment of its name, and its trust line (${PTJ.by_status.corroborated} corroborated, ${PTJ.by_status.draft} draft) comes first`);

    // Citations (an unpublished project note decisions 3 and 4, approved 2026-09-24): a product
    // member cites through core.json, and the cite tool serves any uid.
    const withSrc = full.rules.find(r => (r.sources || []).length);
    const detSrc = call("product_view", { rail: "pix", product: "pix-automatico", detail: withSrc.uid }).structured.rules[0];
    ok(detSrc && detSrc.record_url === CORE_URL && detSrc.record_locator === withSrc.uid && detSrc.cite.includes(withSrc.sources[0].url) && detSrc.cite.includes(withSrc.sources[0].edition),
      `product member cite: a Rule's cite (${withSrc.uid}) names its RuleSource url and edition, and record_url points at core.json`);
    const noSrc = full.rules.find(r => !(r.sources || []).length);
    const detNoSrc = noSrc && call("product_view", { rail: "pix", product: "pix-automatico", detail: noSrc.uid }).structured.rules[0];
    ok(!noSrc || (detNoSrc && detNoSrc.cite.includes("see core.json")), `product member cite: a Rule with no sourced_from link cites "see core.json", never an invented source`);
    ok(sum.structured.authorisation.every(m => m.record_url === CORE_URL && m.cite) && sum.structured.states.every(s => s.record_url === CORE_URL && s.cite) && sum.structured.own_code_sets.every(c => c.record_url === CORE_URL && c.cite),
      "product member cite: every mandate, state and code set in the summary carries record_url (core.json) and cite");
    const codesDet = call("product_view", { rail: "pix", product: "pix-automatico", detail: "codes" });
    ok(codesDet.structured.code_sets.every(c => c.record_url === CORE_URL && c.cite) && codesDet.content[0].text.includes(`Cite: ${codesDet.structured.code_sets[0].cite}`),
      "product member cite: detail codes carries cite on every code set, in the structured content and the text");

    // The cite tool: any uid, whatever tool would otherwise serve it, and no statement for a Core member.
    const c1 = call("cite", { uids: ["us-ach:R10"] });
    const wantCiteR10 = call("lookup_code", { rail: "us-ach", code: "R10" }).structured.answer.cite;
    ok(!c1.isError && c1.structured.found === 1 && c1.structured.cites[0].cite === wantCiteR10 && c1.structured.cites[0].record_url && c1.structured.cites[0].source_path === "corpus/us-ach/reason-codes/R10.json" && /^reopen: git show [0-9a-f]{8,40}:corpus\/us-ach\/reason-codes\/R10\.json$/.test(c1.structured.cites[0].reopen),
      `cite: us-ach:R10 matches lookup_code's cite, and names a source_path and a git show command`);
    const c2 = call("cite", { uids: [withSrc.uid] });
    const c2r = c2.structured.cites[0];
    ok(!c2.isError && c2r.found && c2r.kind === "core-member" && c2r.record_url === CORE_URL && c2r.record_locator === withSrc.uid && !("statement" in c2r) && !("summary" in c2r) && c2r.cite.includes(withSrc.sources[0].url),
      `cite: a product Rule (${withSrc.uid}) returns provenance only, core.json as record_url, and never a statement`);
    const c3 = call("cite", { uids: ["us-ach:R10", "nope:NOPE", "pix:not-a-real-uid"] });
    ok(!c3.isError && c3.structured.found === 1 && c3.structured.cites[1].found === false && /no record nope:NOPE/.test(c3.structured.cites[1].error) && c3.content[0].text.includes("1 of 3 uid(s) cited"),
      "cite: an unknown uid in a batch is reported as not found, alongside the ones that are");
    const cBadShape = call("cite", { uids: ["not-a-uid"] });
    ok(!cBadShape.isError && cBadShape.structured.cites[0].found === false && /is not a uid/.test(cBadShape.structured.cites[0].error), "cite: a string with no rail prefix is reported as not a uid, not a crash");
    const cTooMany = call("cite", { uids: Array.from({ length: 21 }, (_, i) => `us-ach:R${i}`) });
    ok(cTooMany.isError && /20 or fewer/.test(cTooMany.content[0].text), "cite: more than 20 uids is a tool error");
    const cEmpty = call("cite", { uids: [] });
    ok(cEmpty.isError, "cite: an empty uids array is a tool error");
    ok(call("cite", { uids: ["us-ach:R10"], extra: 1 }).isError, "cite: an unknown argument is a tool error");

    // Any Core record (cite(uids) returns the citation for any uid): a Rule, an Exception, a
    // Role and the rest, read by uid from dist/core.json and cited as a product member is.
    if (existsSync(CORE_FILE)) {
      const idx = coreIndex(), core = [...idx.values()];
      const pickOf = (cls, rail, pred = () => true) => core.find(r => r.class === cls && r.rail === rail && r.currency && pred(r));
      const mcRule = pickOf("Rule", "mastercard", r => r.currency.status === "corroborated" && (r.relations || []).some(l => l.type === "sourced_from"));
      const mcRuleDraft = pickOf("Rule", "mastercard", r => r.currency.status === "draft" && (r.relations || []).some(l => l.type === "sourced_from"));
      const achRule = pickOf("Rule", "us-ach", r => r.currency.status === "corroborated" && (r.relations || []).some(l => l.type === "sourced_from"));
      const exc = pickOf("Exception", "mastercard", r => r.currency.status === "corroborated") || core.find(r => r.class === "Exception" && r.currency.status === "corroborated");
      const role = core.find(r => r.class === "Role" && r.currency.status === "corroborated" && (r.relations || []).some(l => l.type === "sourced_from"));
      const wanted = [mcRule, mcRuleDraft, achRule, exc, role].filter(Boolean);
      const cc = call("cite", { uids: wanted.map(r => r.uid) });
      const cites = cc.structured.cites;
      ok(!cc.isError && wanted.length === 5 && cites.every((c, i) => c.found && c.kind === "core-member" && c.class === wanted[i].class && c.record_url === CORE_URL && c.record_locator === wanted[i].uid && c.source_path === `corpus/${wanted[i].rail}/core/${wanted[i].id}.json` && c.cite && !("statement" in c) && !("summary" in c))
        && cc.content[0].text.includes(`${wanted.length} of ${wanted.length} uid(s) cited`),
        `cite: a mastercard Rule, a draft mastercard Rule, a us-ach Rule, an Exception and a Role each return a one-line citation over core.json (${wanted.map(r => r.uid).join(", ")}), with record_url core.json, no statement`);
      const [cMc, cMcDraft, cAch, cExc, cRole] = cites;
      const corrCite = (c, r) => { const k = r.currency.corroboration; const hosts = new Set(k.map(x => sourceHost(idx.get(x.source).url))); return c.cite.includes(`corroborated (${className(r.source_class)}), checked by an agent against ${k.length} public source${k.length === 1 ? "" : "s"} on ${hosts.size} host${hosts.size === 1 ? "" : "s"}`); };
      ok(corrCite(cMc, mcRule) && corrCite(cAch, achRule) && corrCite(cExc, exc) && corrCite(cRole, role)
        && cMc.cite.includes(idx.get(mcRule.relations.find(l => l.type === "sourced_from").to).url) && cMc.cite.includes(mcRule.relations.find(l => l.type === "sourced_from").section) && !cMc.cite.includes("see core.json"),
        "cite: a Core Rule, Exception and Role cite their own status, source class, source and section, and how many sources on how many hosts checked them");
      ok(mcRuleDraft && /draft, checked by nobody/.test(cMcDraft.cite) && cMcDraft.status === "draft" && cMcDraft.check === null && !/checked by an agent/.test(cMcDraft.cite),
        "cite: a draft Core Rule says draft, checked by nobody, with no count it did not have");
      const carriedRec = core.find(r => r.currency && (r.currency.corroboration || []).length && r.currency.corroboration.every(k => CARRIED_NOTE.test(k.notes || "")) && r.currency.status === "corroborated");
      const cCarried = carriedRec && call("cite", { uids: [carriedRec.uid] }).structured.cites[0];
      ok(carriedRec && cCarried.cite.includes(`, ${CARRY_WORDS}`) && cCarried.check.carried === cCarried.check.sources,
        `cite: a Core record whose every check was carried over says so (${carriedRec && carriedRec.uid})`);
      // A class with no assertion of its own says so instead of refusing.
      const railRec = core.find(r => r.class === "Rail"), srcRec = core.find(r => r.class === "RuleSource");
      const cNo = call("cite", { uids: [railRec.uid, srcRec.uid] });
      ok(!cNo.isError && cNo.structured.cites.every(c => c.found && c.cite === null && c.note) && /is a rail record/.test(cNo.structured.cites[0].note) && cNo.structured.cites[1].note.includes(srcRec.url)
        && cNo.content[0].text.includes("0 of 2 uid(s) cited") && cNo.content[0].text.includes(`${railRec.uid}: not cited.`),
        `cite: a rail record (${railRec.uid}) and a source document (${srcRec.uid}) are found and say they hold no citation of their own, the document naming itself`);
      ok(!call("cite", { uids: ["us-ach:rule.no-such-rule"] }).structured.cites[0].found && /no record us-ach:rule\.no-such-rule/.test(call("cite", { uids: ["us-ach:rule.no-such-rule"] }).structured.cites[0].error),
        "cite: a Core-shaped uid that no record holds is still reported as not found");
      // The two derivations of a member's check agree: the build's (products.json) and this server's (core.json), on every member of every product.
      const drift = pj.products.flatMap(p => membersOf(p)).filter(m => { const r = idx.get(m.uid); return !r || memberCite(db, coreMemberOf(r, idx)) !== memberCite(db, m) || JSON.stringify(coreMemberOf(r, idx).check) !== JSON.stringify(m.check); });
      ok(drift.length === 0, `cite: over all ${pj.products.flatMap(p => membersOf(p)).length} product members the cite read from core.json is the one products.json gives${drift.length ? `; differs on ${drift.slice(0, 5).map(m => m.uid).join(", ")}` : ""}`);
      // Decision (b): pre_rules_check on the real corpus. The build writes it; this server's own derivation
      // agrees with it on every record, and every surface that answers about a record carries it.
      {
        const pubAll = [...db.entries, ...db.facts], cur = core.filter(r => r.currency && typeof r.currency === "object");
        const off = [...pubAll, ...cur].filter(r => !("pre_rules_check" in r) || r.pre_rules_check !== derivePreRules(r.currency));
        ok(!off.length, `pre-rules: on all ${pubAll.length} entries and facts and ${cur.length} Core records, the build's pre_rules_check equals this server's derivation from the record's own check dates${off.length ? `; differs on ${off.slice(0, 5).map(r => r.uid).join(", ")}` : ""}`);
        // Decoupled from the live corpus (the maintainer, 2026-10-21): a case below that needs a record carrying the
        // label takes a live one while the corpus holds one of that kind, and otherwise pins one in this
        // check's in-memory copy: a clone of a corroborated record of that kind with the field set and every
        // stored check dated before the cutoff, as the fixtures further down are. The server reads a pinned
        // record through the paths it reads a live one, and every pin is undone after, so each case still
        // fails if the server's handling of the label breaks, whatever re-checks have cleared from the corpus.
        const pinPre = r => ({ ...r, pre_rules_check: true, currency: { ...r.currency, corroboration: sourcesOf(r).map(k => ({ ...k, checked_on: "2026-09-20" })) } });
        const unpin = [];
        const swapIn = (list, old) => { const i = list.indexOf(old), p = pinPre(old); list[i] = p; unpin.push(() => { list[i] = old; }); return p; };
        const pinCore = old => { const p = pinPre(old); idx.set(old.uid, p); unpin.push(() => idx.set(old.uid, old)); return p; };
        const how = (live, p) => live ? "live" : p ? "pinned" : "none found";
        try {
        const mems = pj.products.flatMap(p => membersOf(p)), memOff = mems.filter(m => (m.pre_rules_check ?? null) !== (idx.get(m.uid)?.pre_rules_check ?? null));
        // A labelled member: a live one in products.json, else a member whose core.json record is pinned, read
        // as this server reads any Core record (coreMemberOf), and unlabelled again from the unpinned record.
        const memLive = mems.find(m => m.pre_rules_check === true);
        const memBase = !memLive && mems.find(m => m.pre_rules_check === false && m.status === "corroborated" && idx.get(m.uid)?.currency);
        const memPin = memBase && pinPre(idx.get(memBase.uid)), memRead = memPin && coreMemberOf(memPin, idx);
        const memPinOk = !!memRead && derivePreRules(memPin.currency) === true && memRead.pre_rules_check === true && memberCite(db, memRead).includes(`, ${PRE_RULES_WORDS}`)
          && coreMemberOf(idx.get(memBase.uid), idx).pre_rules_check === false && !memberCite(db, coreMemberOf(idx.get(memBase.uid), idx)).includes("source rules");
        ok(!memOff.length && (!!memLive || memPinOk), `pre-rules: all ${mems.length} product members carry core.json's pre_rules_check in products.json, and a labelled member reads as labelled (${how(memLive, memPin)}: ${(memLive || memBase || {}).uid})${memOff.length ? `; differs on ${memOff.slice(0, 5).map(m => m.uid).join(", ")}` : ""}`);
        const fresh = db.entries.find(r => r.pre_rules_check === false && effStatus(r) === "corroborated" && !isDated(r.id));
        const preLive = db.entries.find(r => r.pre_rules_check === true && effStatus(r) === "corroborated" && !isDated(r.id));
        const preBase = !preLive && db.entries.find(r => r !== fresh && r.pre_rules_check === false && effStatus(r) === "corroborated" && !isDated(r.id));
        const pre = preLive || (preBase && swapIn(db.entries, preBase));
        const a1 = pre && call("lookup_code", { rail: pre.rail, code: pre.id }).structured.answer;
        const a2 = fresh && call("lookup_code", { rail: fresh.rail, code: fresh.id }).structured.answer;
        ok(a1 && a1.pre_rules_check === true && a1.status === "corroborated" && a1.stored_status === "corroborated" && a1.tier.endsWith(`, ${PRE_RULES_WORDS}`) && a1.trust.includes(PRE_RULES_SAY.trim()) && a1.cite.includes(`, ${PRE_RULES_WORDS}`),
          `pre-rules: lookup_code on ${pre && pre.uid} (${how(preLive, preBase)}) carries pre_rules_check true, keeps status corroborated, and its tier, trust and cite say it was ${PRE_RULES_WORDS}`);
        ok(a2 && a2.pre_rules_check === false && !(a2.tier + a2.trust + a2.cite).includes("source rules"),
          `pre-rules: lookup_code on ${fresh && fresh.uid}, checked under the current rules, carries pre_rules_check false and no qualifier`);
        // A pinned Rule must not be a product member: cite reads a member from products.json, not core.json.
        const cPost = core.find(r => r.class === "Rule" && r.pre_rules_check === false && r.effective_status === "corroborated");
        const cPreLive = core.find(r => r.class === "Rule" && r.pre_rules_check === true && r.effective_status === "corroborated");
        const cPreBase = !cPreLive && core.find(r => r !== cPost && r.class === "Rule" && r.pre_rules_check === false && r.effective_status === "corroborated" && !findCoreMember(db, r.uid));
        const cPre = cPreLive || (cPreBase && pinCore(cPreBase));
        const [k1, k2] = cPre && cPost ? call("cite", { uids: [cPre.uid, cPost.uid] }).structured.cites : [];
        ok(k1 && k2 && k1.pre_rules_check === true && k1.cite.includes(`, ${PRE_RULES_WORDS}`) && k2.pre_rules_check === false && !k2.cite.includes("source rules"),
          `pre-rules: cite on a Core Rule checked only before the rules (${cPre && cPre.uid}, ${how(cPreLive, cPreBase)}) says so and carries the field; one checked since (${cPost && cPost.uid}) does not`);
        const fLive = db.facts.find(f => f.rail === "us-ach" && f.pre_rules_check === true && effStatus(f) === "corroborated" && !isDated(f.id));
        const fBase = !fLive && db.facts.find(f => f.rail === "us-ach" && f.pre_rules_check === false && effStatus(f) === "corroborated" && !isDated(f.id));
        const fPre = fLive || (fBase && swapIn(db.facts, fBase));
        const idxRows = call("rail_profile", { rail: "us-ach" }).structured.index;
        ok(idxRows.every(row => row.pre_rules_check === db.facts.find(f => f.uid === row.uid).pre_rules_check && row.tier.endsWith(PRE_RULES_WORDS) === (row.pre_rules_check === true && row.status === "corroborated"))
          && !!fPre && idxRows.some(row => row.uid === fPre.uid && row.pre_rules_check === true && row.tier.endsWith(PRE_RULES_WORDS)),
          `pre-rules: each rail_profile index row carries the fact's own pre_rules_check, and its tier is qualified exactly when it is true (labelled fact ${fPre && fPre.uid}, ${how(fLive, fBase)})`);
        const lc = call("list_rails", {}), ld = call("list_rails", { detail: true });
        const want = rail => db.entries.filter(r => r.rail === rail && effStatus(r) === "corroborated" && r.pre_rules_check === true).length;
        const withPre = lc.structured.rails.filter(r => r.counts.pre_rules > 0);
        ok(lc.structured.rails.every(r => r.counts.pre_rules === want(r.rail)) && ld.structured.rails.every(r => r.counts.pre_rules === want(r.rail)) && withPre.length > 0
          && withPre.every(r => lc.content[0].text.includes(`${r.counts.corroborated} corroborated (${r.counts.pre_rules} ${PRE_RULES_WORDS})`)),
          `pre-rules: list_rails counts, compact and detail, give each rail's corroborated records checked only before the rules beside its corroborated count (${lc.structured.rails.reduce((n, r) => n + r.counts.pre_rules, 0)} codes on ${withPre.length} rails; ${how(preLive, preBase)})`);
        } finally { for (const u of unpin.reverse()) u(); }
      }
    } else ok(false, "cite: dist/core.json is missing; run node scripts/build.mjs");

    // Argument errors.
    const errs = [
      [{ rail: "nope" }, /unknown rail nope/],
      [{ rail: "pix", product: "nope" }, /no product nope on pix\. Products on pix: pix-automatico/],
      [{ rail: "pix", product: "pix-agendado" }, /pix:txn\.pix-agendado .* is not a product with a view: no authorisation, lifecycle or code set of its own/],
      [{ rail: "pix", product: "pix-automatico", detail: "bogus" }, /unknown detail bogus for pix:txn\.pix-automatico/],
      [{ rail: "pix", product: "pix-automatico", detail: "pix:rule.not-a-member" }, /unknown detail/],
      [{ detail: "rules" }, /detail needs product/],
      [{ product: "recurring" }, /needs rail/],
      [{ rail: "pix", extra: 1 }, /unknown argument extra/],
    ];
    const errBad = errs.filter(([a, re]) => { const r = call("product_view", a); return !r.isError || !re.test(r.content[0].text) || !r.content[0].text.includes(LIMITS); });
    ok(errBad.length === 0, `product_view errors: unknown rail, unknown product, a transaction type that is not a product, unknown detail, a rule that is not a member, detail without product, a repeated slug without rail and an unknown argument are tool errors${errBad.length ? `; wrong: ${errBad.map(([a]) => JSON.stringify(a)).join(" ")}` : ""}`);

    // Discoverability from list_rails and rail_profile.
    const lrp = lr.structured.rails.find(r => r.rail === "pix");
    const lrPix = lr.content[0].text.split("\n").find(l => l.startsWith("pix: "));
    ok(lrp.products.count === 2 && lrp.products.items.map(x => x.slug).sort().join() === "pix-automatico,pix-cobranca" && lrp.products.read_with === "product_view"
      && lrPix.includes(`2 products (product_view): Pix Automatico [pix-automatico; ${paSplit}]`)
      && lr.structured.rails.find(r => r.rail === "us-ach").products.count === 0 && lr.structured.rails.reduce((n, r) => n + r.products.count, 0) === pj.products.length,
      "list_rails: each rail carries its products (count, names, trust split) and the text points at product_view");
    const rp = call("rail_profile", { rail: "pix" });
    const rpu = call("rail_profile", { rail: "us-ach" });
    ok(rp.structured.products.length === 2 && rp.structured.products.every(x => x.read_with.tool === "product_view" && x.read_with.rail === "pix") && /Products on pix: Pix Automatico \(product_view rail pix, product pix-automatico/.test(rp.content[0].text)
      && Array.isArray(rpu.structured.products) && rpu.structured.products.length === 0 && !/product_view/.test(rpu.content[0].text.split("\n\n{")[0]) && !("products" in call("rail_profile", { facet: "finality" }).structured),
      "rail_profile: a rail's profile names its products and points at product_view; a rail with none and a cross-rail facet say nothing of products");
  } else ok(false, "product_view: dist/products.json is missing; run node scripts/build.mjs");

  // Supersession and dated ids, on a synthetic rail (the corpus has none yet).
  const saved = corpus;
  // The synthetic records' checks are dated after the 2026-10-04 source rules, and pre_rules_check is
  // left to be derived from them, so the wording tests below read without the pre-rules qualifier; the
  // qualifier has its own fixtures.
  const mk = (id, status, since, by, note, rail = "test") => ({
    ...r01, pre_rules_check: undefined, uid: `${rail}:${id}`, id, rail,
    source_class: status === "corroborated" ? r01.source_class : null,
    effective_status: status, effective_status_reason: null,
    currency: { ...r01.currency, status, effective_since: since, superseded_by: by, effective_note: note, corroboration: status === "corroborated" ? r01.currency.corroboration.map(k => ({ ...k, checked_on: "2026-10-05" })) : [] },
  });
  const src = (host, cls) => ({ source_url: `https://${host}/doc`, source_class: cls, source_title: `${host} guide`, checked_on: "2026-10-05", checked_by: "tester", notes: "" });
  const np = { ...mk("NP01", "corroborated", "Long-standing", null, "Operator publishes nothing") };
  np.currency = { ...np.currency, primary_not_public: true, corroboration: [src("one.example", "secondary"), src("two.example", "public_primary")] };
  np.source_class = "public_primary";
  // The same flag on a record whose checks are all secondary keeps the older wording (PS-2, 2026-10-19).
  const ns = { ...mk("NS01", "corroborated", "Long-standing", null, "Secondary sources only") };
  ns.currency = { ...ns.currency, primary_not_public: true, corroboration: [src("three.example", "secondary"), src("four.example", "secondary")] };
  ns.source_class = "secondary";
  // Three sources on two hosts: one URL written with WWW. and capitals, and one on the same host as another.
  const hs = { ...mk("HS01", "corroborated", "Long-standing", null, "Three sources, two hosts"), name: "Zebra fixture", summary: "Zebra fixture.", triggers: [], actions: [] };
  hs.currency = { ...hs.currency, corroboration: [{ ...src("WWW.Alpha.example", "secondary"), source_url: "https://WWW.Alpha.example/one" }, { ...src("alpha.example", "secondary"), source_url: "https://alpha.example/two" }, src("beta.example", "public_primary")] };
  hs.source_class = "public_primary";
  const os = { ...mk("OS01", "corroborated", "Long-standing", null, "One source, one host"), name: "Yak fixture", summary: "Yak fixture.", triggers: [], actions: [] };
  os.currency = { ...os.currency, corroboration: [src("gamma.example", "authoritative_primary")] };
  os.source_class = "authoritative_primary";
  // A check that rests only on secondary sources and has aged past 24 months: stored
  // corroborated, effectively a draft. The build writes these two fields; here they are given.
  const staleOne = { ...mk("ST01", "corroborated", "Long-standing", null, "Checked once, long ago") };
  staleOne.currency = { ...staleOne.currency, corroboration: [{ ...src("old.example", "secondary"), checked_on: "2021-01-04" }] };
  staleOne.source_class = "secondary";
  staleOne.effective_status = "draft";
  staleOne.effective_status_reason = "Corroborated against secondary sources only, newest checked 2021-01-04, more than 24 months before the corpus snapshot 2026-09-17. That check has gone stale, so the entry reads as a draft until someone checks it again.";
  // A related link that names another rail: legal since FR-1, and it resolves by uid.
  const crossRail = mk("R17", "corroborated", "2026-01-01", null, "Same code, second rail", "test2");
  crossRail.related = ["test:R17"];
  // Rail facts: the corpus holds none yet, so the tool is checked against synthetic ones.
  const fact = (facet, status, since, by, note) => ({
    uid: `test:${by ? `${facet}@${since}` : facet}`,
    id: by ? `${facet}@${since}` : facet, rail: "test", kind: "rail-fact", facet,
    source_class: status === "corroborated" ? "authoritative_primary" : null,
    effective_status: status, effective_status_reason: null,
    name: `Question about ${facet}?`, statement: `Answer about ${facet}.`,
    details: [{ label: "Point", value: "A value.", citation: "Test Operating Rules, section I.E", rests_on: "rule" }],
    exceptions: ["none known"], applies_to: "all payments", caveat: null, related: [],
    basis: { sources: "Test Operating Rules I.E.", confidence: "medium" },
    currency: { effective_since: since, effective_note: note, source_edition: "Test rules 2026", last_verified: null, verified_by: null, status, superseded_by: by || null, corroboration: status === "corroborated" ? [src("one.example", "authoritative_primary")] : [] },
  });
  corpus = { built: "test", format_version: "1", snapshot: "2026-01-01", commit: null, license: { spdx: "CC-BY-4.0", name: "Test licence", url: "https://fixture.invalid/licence", attribution: "Test fixture attribution.", notice: "Test fixture notice." }, rails: new Map([
    ["test", { rail: "test", name: "Test", governing_authority: "Test", snapshot: "2026-01-01" }],
    ["test2", { rail: "test2", name: "Test two", governing_authority: "Test two", snapshot: "2026-01-01" }],
  ]), entries: [
    mk("R17", "corroborated", "2026-01-01", null, "Clarified"), mk("R17@2026-01-01", "superseded", "Long-standing", "R17", "Earlier meaning"), mk("R99", "superseded", "Long-standing", null, "Code retired"), np, hs, os, staleOne, crossRail,
  ], facts: [
    fact("limits", "draft", "2027-01-01", null, "New limit"),
    fact("limits", "superseded", "2027-01-01", "limits", "Earlier limit"),
    fact("finality", "corroborated", "2026-01-01", null, "In force"),
  ] };
  try {
    const npc = call("lookup_code", { rail: "test", code: "NP01" });
    const t = npc.structured.answer.trust;
    ok(/checked by an agent against 2 public sources on 2 hosts/.test(t) && /one\.example guide/.test(t) && /two\.example guide/.test(t), "multi-source: both sources named in the trust line");
    const hsc = call("lookup_code", { rail: "test", code: "HS01" });
    const hsa = hsc.structured.answer;
    ok(hsa.tier === "corroborated by an agent (public primary), 3 sources on 2 hosts" && /^Corroborated: checked by an agent against 3 public sources on 2 hosts: /.test(hsa.trust) && hsa.cite.includes("corroborated (public primary), checked by an agent against 3 public sources on 2 hosts,"),
      "F1 corroborated label: three sources on two hosts (a WWW. host and its bare host count once) read as 3 sources on 2 hosts in tier, trust and cite");
    const oneA = call("lookup_code", { rail: "test", code: "OS01" }).structured.answer;
    ok(oneA.tier === "corroborated by an agent (authoritative primary), 1 source on 1 host" && /against 1 public source on 1 host: /.test(oneA.trust) && oneA.cite.includes("checked by an agent against 1 public source on 1 host,") && !/1 sources|1 hosts/.test(oneA.tier + oneA.trust + oneA.cite),
      "F1 corroborated label: one source reads singular and plain (1 source on 1 host)");
    ok(!/checked by an agent|by an agent/.test(call("lookup_code", { rail: "test", code: "R99", include_superseded: true }).structured.answer.tier) && INSTRUCTIONS.includes("checked by an agent, never by a person") && INSTRUCTIONS.includes("the only tier that is a human check"),
      "F1: a superseded record is not called an agent's check, and INSTRUCTIONS say corroborated is an agent check and verified the only human one");
    // F1 (architecture review): a corroboration carried over by the 2026-09 migration reads as carried
    // over and not re-read, in tier, trust and cite; a partly carried list says how many; a verified
    // record is never described as an agent's check whatever its corroboration list holds.
    {
      const CARRY_NOTE = "Carried over by the 2026-09 Orca Core migration from test:old, whose check against this source confirmed this line.";
      const carriedAll = { ...os, currency: { ...os.currency, corroboration: [{ ...src("delta.example", "authoritative_primary"), notes: CARRY_NOTE }] } };
      const carriedSome = { ...hs, currency: { ...hs.currency, corroboration: [{ ...src("epsilon.example", "secondary"), notes: CARRY_NOTE }, src("zeta.example", "public_primary")] } };
      const verifiedOne = { ...os, effective_status: "verified", currency: { ...os.currency, status: "verified", last_verified: "2026-02-01", verified_by: "tester", corroboration: [{ ...src("delta.example", "authoritative_primary"), notes: CARRY_NOTE }] } };
      const wordsAll = "carried over from the record it was split from in the 2026-09 migration and not re-read since";
      ok(tierText(carriedAll) === `corroborated by an agent (authoritative primary), 1 source on 1 host, ${wordsAll}` && /^Corroborated: an agent checked the record this one was split from in the 2026-09 migration against 1 public source on 1 host: /.test(trust(carriedAll)) && /No agent has re-read the source for this record/.test(trust(carriedAll))
        && citeTier(carriedAll) === `corroborated (authoritative primary), checked by an agent against 1 public source on 1 host, ${wordsAll}`,
        "F1 carry: a record whose every corroboration is a migration carry reads as carried over and not re-read in tier, trust and cite");
      ok(/, 1 of 2 carried over in the 2026-09 migration and not re-read since$/.test(tierText(carriedSome)) && /1 of its 2 checks were carried over/.test(trust(carriedSome)) && /^Corroborated: checked by an agent against 2 public sources/.test(trust(carriedSome)),
        "F1 carry: where only some corroborations are carries, the answer says how many of the record's checks were");
      ok(!/carried over/.test(hsa.tier + hsa.trust + hsa.cite + oneA.tier + oneA.trust + oneA.cite),
        "F1 carry: a freshly corroborated record reads exactly as before, with no carry wording");
      ok(tierText(verifiedOne) === "verified (authoritative primary)" && /^Verified on 2026-02-01 by tester/.test(trust(verifiedOne)) && citeTier(verifiedOne) === "verified (authoritative primary)"
        && !/agent|carried/.test(tierText(verifiedOne) + trust(verifiedOne) + citeTier(verifiedOne) + citeLine({ snapshot: "2026-01-01", commit: null, license: { spdx: "CC-BY-4.0" } }, verifiedOne).split(". sources:")[0]),
        "a verified record is never described as an agent's check, or as carried over, in tier, trust or cite");
      ok(memberCiteTier({ status: "corroborated", stored_status: "corroborated", source_class: "authoritative_primary", check: { sources: 2, hosts: 2, carried: 2 } }) === `corroborated (authoritative primary), checked by an agent against 2 public sources on 2 hosts, ${CARRY_WORDS}`
        && INSTRUCTIONS.includes("whether that check was carried over") && !INSTRUCTIONS.includes("products.json does not carry a member"),
        "F1 carry: a product member's cite and the instructions say a carry from the member's own check, and no longer point at core.json for it");
      // Decision (b): the pre-rules qualifier on the synthetic rail. A record whose every check predates
      // the cutoff says so in tier, trust and cite, derived where the build's field is absent; one fresh
      // check clears it; the build's own field wins; a stale record reads draft and is not qualified.
      {
        const old = { ...os, currency: { ...os.currency, corroboration: [{ ...src("gamma.example", "authoritative_primary"), checked_on: "2026-09-20" }] } };
        const renewed = { ...old, currency: { ...old.currency, corroboration: [...old.currency.corroboration, { ...src("eta.example", "authoritative_primary"), checked_on: PRE_RULES_CUTOFF }] } };
        const said = r => tierText(r) + trust(r) + citeTier(r);
        ok(preRulesOf(old) === true && tierText(old) === `corroborated by an agent (authoritative primary), 1 source on 1 host, ${PRE_RULES_WORDS}` && trust(old).includes(PRE_RULES_SAY.trim()) && citeTier(old) === `corroborated (authoritative primary), checked by an agent against 1 public source on 1 host, ${PRE_RULES_WORDS}`,
          "pre-rules: a record checked only on 2026-09-20 reads checked before Orca's 2026-10-04 source rules in tier, trust and cite, derived from its dates where the build's field is absent");
        ok(preRulesOf(renewed) === false && !said(renewed).includes("source rules") && tierText(renewed) === "corroborated by an agent (authoritative primary), 2 sources on 2 hosts",
          "pre-rules: one more check dated on the cutoff day clears it, with no other change");
        ok(preRulesOf({ ...old, pre_rules_check: false }) === false && !said({ ...old, pre_rules_check: false }).includes("source rules") && preRulesOf({ ...renewed, pre_rules_check: true }) === true,
          "pre-rules: the build's pre_rules_check, where present, is what this server repeats");
        ok(preRulesOf(staleOne) === true && tierText(staleOne).startsWith("draft") && !said(staleOne).includes("source rules") && !said(verifiedOne).includes("source rules"),
          "pre-rules: a stale record keeps the label in its data but reads draft and carries no qualifier; a verified record never carries one");
        ok(derivePreRules({ status: "draft", corroboration: [] }) === null && derivePreRules(null) === null && derivePreRules({ status: "draft", corroboration: [{ checked_on: "2026-09-20" }] }) === false,
          "pre-rules: null while nothing is checked, false on a draft that keeps an old check");
        const mem = { status: "corroborated", stored_status: "corroborated", source_class: "authoritative_primary", check: { sources: 1, hosts: 1, carried: 0 } };
        ok(memberCiteTier({ ...mem, pre_rules_check: true }) === `corroborated (authoritative primary), checked by an agent against 1 public source on 1 host, ${PRE_RULES_WORDS}` && tierLabel({ ...mem, pre_rules_check: true }) === `Corroborated by an agent (authoritative primary), 1 source on 1 host, ${PRE_RULES_WORDS}`
          && !memberCiteTier({ ...mem, pre_rules_check: false }).includes("source rules") && !tierLabel(mem).includes("source rules"),
          "pre-rules: a product member's cite and label say it from the member's own pre_rules_check, and say nothing when it is false or absent");
        ok(INSTRUCTIONS.includes("pre_rules_check is true on a corroborated record") && INSTRUCTIONS.includes(PRE_RULES_WORDS) && INSTRUCTIONS.includes("the label moves no status"),
          "pre-rules: the server instructions name the field, its words, and that it moves no status");
      }
      // The carried-over pattern must still match the migration's own note in dist/core.json, so a reworded
      // note cannot quietly turn carries back into fresh-looking checks.
      const coreFile = join(ROOT, "dist", "core.json");
      if (existsSync(coreFile)) {
        const notes = JSON.parse(readFileSync(coreFile, "utf8")).records.flatMap(x => x.currency?.corroboration || []).map(k => String(k.notes ?? ""));
        ok(!notes.length || notes.some(n => CARRIED_NOTE.test(n)), `F1 carry: the carried-over pattern matches ${notes.filter(n => CARRIED_NOTE.test(n)).length} of ${notes.length} corroboration notes in dist/core.json (a reworded migration note would match none)`);
      } else ok(true, "F1 carry: no dist/core.json in this build, so no migration note to match the carried-over pattern against");
    }
    ok(/operator's rulebook is not the source/.test(t) && !/own text is not the source/.test(t) && /cannot be verified without a licensed or human check/.test(t) && /source classes: secondary, public_primary/.test(npc.content[0].text), "multi-source: primary_not_public with a public_primary source marked in the answer as not from the operator's rulebook, both source classes listed");
    {
      const tn = trust(ns), th = trust(hs);
      ok(tn.includes(NOT_PUBLIC) && !/rulebook is not the source/.test(tn) && !th.includes(NOT_PUBLIC) && !th.includes(NOT_PUBLIC_RULEBOOK) && !/not the source for this record/.test(th),
        "PS-2 trust: a primary_not_public record with only secondary sources keeps \"the operator's own text is not the source\"; an unflagged record says neither");
    }
    const plain = call("lookup_code", { rail: "test", code: "R17" });
    const hist = call("lookup_code", { rail: "test", code: "R17", include_superseded: true });
    const dated = call("lookup_code", { rail: "test", code: "R17@2026-01-01" });
    const ret = call("lookup_code", { rail: "test", code: "R99" });
    const srch = call("search", { query: "insufficient" });
    const srchSup = call("search", { query: "insufficient", include_superseded: true });
    const cmp = call("compare_code", { code: "R17@2026-01-01", include_superseded: true });
    const pend = call("pending_changes", {});
    ok(plain.structured.answer.conflicts.length === 0 && ["finality", "limits"].every(fc => call("rail_profile", { rail: "test", facet: fc }).structured.facts.every(f => f.conflicts.length === 0)), "conflicts: a corpus with no register answers with an empty conflicts list");
    ok(!plain.structured.history && hist.structured.history.map(h => h.id).join() === "R17@2026-01-01", "superseded: dated id shows as history of R17 only when asked");
    ok(dated.structured.answer.status === "superseded" && dated.structured.current.id === "R17" && dated.content[0].text.startsWith("SUPERSEDED"), "superseded: dated id maps to its base code R17");
    ok(ret.structured.found === false && srch.structured.hits.length === 4 && srchSup.structured.hits.length === 6, `superseded: withheld from lookup and search unless include_superseded (${srch.structured.hits.length} then ${srchSup.structured.hits.length} hits)`);
    const cmpTest = cmp.structured.records.find(a => a.rail === "test");
    ok(cmp.structured.records.length === 2 && cmpTest.history.length === 1 && pend.structured.superseded.length === 2 && pend.structured.superseded.find(a => a.id === "R17@2026-01-01").successor.id === "R17", "superseded: compare_code maps dated id to base; pending_changes lists successors");

    // cite: a fixture corpus with commit: null prints "commit unknown"; a dated id says which
    // meaning; a superseded record's cite says so.
    ok(plain.structured.answer.cite.includes("commit unknown"), "cite: a build with no git commit reads \"commit unknown\", never a blank or a guess");
    ok(dated.structured.answer.cite.includes("earlier meaning, in force until 2026-01-01"), "cite: a dated id's cite says which meaning and until when");
    const retSup = call("lookup_code", { rail: "test", code: "R99", include_superseded: true }).structured.answer;
    ok(retSup.cite.startsWith("Orca test:R99") && /superseded/.test(retSup.cite), "cite: a superseded record's cite says so");

    // rail_profile: whole profile, one facet, one fact, gaps, supersession, drafts marked.
    const prof = call("rail_profile", { rail: "test" });
    const one = call("rail_profile", { rail: "test", facet: "finality" });
    const across = call("rail_profile", { facet: "limits" });
    const profHist = call("rail_profile", { rail: "test", facet: "limits", include_superseded: true });
    const corrOnly = call("rail_profile", { rail: "test", min_status: "corroborated" });
    const badFacet = call("rail_profile", { rail: "test", facet: "speed" });
    ok(badFacet.isError && badFacet.content[0].text.startsWith("unknown facet speed; the facets are ") && !/\b\d+ facets\b/.test(badFacet.content[0].text), "rail_profile: an unknown facet names the facets from the schema and hard-codes no count");
    ok(prof.structured.index.length === 2 && prof.structured.index.map(f => f.facet).join() === "finality,limits" && !("facts" in prof.structured), `rail_profile(rail): ${prof.structured.index.length} index rows in facet order (${prof.structured.index.map(f => f.facet).join(", ")})`);
    ok(prof.structured.gaps[0]?.not_yet_drafted.length === FACETS.length - 2 && /Absence of a record is a gap/.test(prof.content[0].text), "rail_profile: the facets with no record are reported as gaps, not as silence");
    const f1 = one.structured.facts[0];
    ok(one.structured.facts.length === 1 && f1.facet === "finality" && f1.question && f1.statement && f1.details[0].citation && f1.details[0].rests_on === "rule" && f1.exceptions.length === 1 && f1.applies_to, "rail_profile(rail, facet): one fact with its question, statement, cited detail line, exceptions and applies_to");
    ok(f1.status === "corroborated" && /Corroborated: checked by an agent against 1 public source on 1 host: /.test(f1.trust) && f1.currency.effective_since === "2026-01-01" && one.structured.limits === LIMITS && one.content[0].text.includes(LIMITS), "rail_profile: sources, dates, status and the limits statement on every answer");
    ok(across.structured.facts.length === 1 && across.structured.facts[0].rail === "test" && across.structured.facts[0].notice.startsWith(DRAFT_PREFIX) && /NOT YET IN FORCE/.test(across.structured.facts[0].trust), "rail_profile(facet): compares one question across rails; a draft is marked and a future date is flagged");
    ok(profHist.structured.facts.length === 2 && profHist.structured.facts.some(f => f.id === "limits@2027-01-01" && f.status === "superseded") && prof.structured.index.every(f => !f.id.includes("@")), "rail_profile: earlier answers only with include_superseded");
    ok(corrOnly.structured.index.length === 1 && corrOnly.structured.index[0].facet === "finality" && badFacet.isError, "rail_profile: min_status drops drafts, an unknown facet is a tool error");
    ok(call("list_rails", {}).structured.rails[0].rail_facts === 2, "list_rails counts the rail facts on each rail");
    const noProd = call("product_view", {});
    ok(noProd.isError && /products\.json is missing/.test(noProd.content[0].text) && call("list_rails", { detail: true }).structured.rails.every(r => r.products.count === 0) && call("list_rails", {}).structured.rails.every(r => r.product_count === 0) && prof.structured.products.length === 0,
      "product_view: a corpus with no products.json is a tool error saying to build, and list_rails and rail_profile name no product");

    // A stale check reads as a draft everywhere, without the stored status moving.
    const st = call("lookup_code", { rail: "test", code: "ST01" });
    const sa = st.structured.answer;
    ok(sa.status === "draft" && sa.stored_status === "corroborated" && sa.source_class === "secondary" && sa.tier === "draft (secondary check gone stale)",
      "effective_status: a secondary check over 24 months old reads as draft, stored status kept");
    ok(sa.notice.startsWith("DRAFT") && /gone stale/.test(st.content[0].text) && /2021-01-04/.test(sa.effective_status_reason),
      "effective_status: the answer says plainly that the check has gone stale, and when it was made");
    const stx = call("lookup_code", { rail: "test", code: "ST01", min_status: "corroborated" });
    ok(stx.structured.found === false && stx.structured.excluded_status === "draft" && stx.structured.stored_status === "corroborated",
      "effective_status: min_status corroborated withholds a stale entry");
    ok(call("list_rails", { detail: true }).structured.rails.find(r => r.rail === "test").stale_checks === 1,
      "list_rails names how many entries on a rail read as draft because their check has gone stale");

    // Cross-rail related: the link names another rail and resolves to that rail's entry.
    const x = call("lookup_code", { rail: "test2", code: "R17" });
    const xuids = new Set([...corpus.entries, ...corpus.facts].map(r => r.uid));
    ok(x.structured.answer.uid === "test2:R17" && x.structured.answer.record.related[0] === "test:R17" && xuids.has("test:R17"),
      "cross-rail related: a uid on another rail resolves to that rail's entry");
  } finally { corpus = saved; }

  await checkHttp(ok, db);

  console.log(fails ? `mcp --check: ${fails} failure(s)` : `mcp --check: all passed against dist/corpus.json built ${db.built}`);
  process.exit(fails ? 1 : 0);
}

// ---------- --check, HTTP mode ----------

// A rehearsal release of this checkout's dist/ in the layout scripts/export.mjs writes (dist/,
// manifest.json, evidence.json), which verifyRelease accepts. It is a fixture in a temporary folder,
// deleted when the check ends; its build_line says no export check was run on it. A build from a
// checkout with uncommitted changes stamps "<sha>-dirty", which no release may name, so the fixture's
// corpus.json and core.json then name the bare sha; both children of the check read those same bytes.
const REHEARSAL_CHECKS = { build: "node scripts/build.mjs", self_test: "node scripts/build.mjs --self-test", mcp: "node scripts/mcp.mjs --check", reproducibility: "compare two clean builds" };
const REHEARSAL_RENDERERS = { base: "site/template.html", reach: "site/template.html", search: "site/index.html", compare: "site/compare.html" };
function writeRehearsal(dir) {
  const sha = b => createHash("sha256").update(b).digest("hex");
  const src = join(ROOT, "dist"), dst = join(dir, "dist");
  const files = [];
  const walk = rel => {
    for (const e of readdirSync(join(src, rel), { withFileTypes: true })) {
      const r = rel ? `${rel}/${e.name}` : e.name;
      if (e.isDirectory()) { mkdirSync(join(dst, r), { recursive: true }); walk(r); }
      else if (e.isFile()) { copyFileSync(join(src, r), join(dst, r)); files.push(r); }
    }
  };
  mkdirSync(dst, { recursive: true });
  walk("");
  const corpusJ = JSON.parse(readFileSync(join(dst, "corpus.json"), "utf8")), coreJ = JSON.parse(readFileSync(join(dst, "core.json"), "utf8"));
  let commit = corpusJ.commit;
  if (!/^[0-9a-f]{40}$/.test(String(commit))) {
    commit = /^[0-9a-f]{40}-dirty$/.test(String(commit)) ? commit.slice(0, 40) : "0".repeat(40);
    corpusJ.commit = coreJ.commit = commit;
    writeFileSync(join(dst, "corpus.json"), JSON.stringify(corpusJ));
    writeFileSync(join(dst, "core.json"), JSON.stringify(coreJ));
  }
  const list = files.map(p => { const b = readFileSync(join(dst, p)); return { path: p, bytes: b.length, sha256: sha(b) }; })
    .sort((a, b) => Buffer.compare(Buffer.from(a.path, "utf8"), Buffer.from(b.path, "utf8")));
  const schema = { corpus_format_version: corpusJ.format_version, core_format_version: coreJ.format_version, core_version: coreJ.version, files_sha256: { "schema/rail-fact.schema.json": sha(readFileSync(join(ROOT, "schema", "rail-fact.schema.json"))) } };
  const tally = rs => Object.fromEntries(["draft", "corroborated", "verified", "superseded"].map(s => [s, rs.filter(r => (r.effective_status || r.currency.status) === s).length]));
  const evidenceText = JSON.stringify({
    source_commit: commit, build_date: corpusJ.built, node_version: process.version, schema,
    build_line: "Rehearsal release written by scripts/mcp.mjs --check from this checkout's dist/ to test HTTP mode; no export check was run on it, and it is deleted when the check ends.",
    checks: Object.fromEntries(Object.entries(REHEARSAL_CHECKS).map(([k, command]) => [k, { command, verdict: "PASS", passed: 1, failed: 0 }])),
    record_counts: tally(corpusJ.entries), fact_counts: tally(corpusJ.facts || []), stale_count: 0, conflict_counts: {}, accuracy_audit: null,
    renderers: Object.fromEntries(Object.entries(REHEARSAL_RENDERERS).map(([k, f]) => [k, { sha256: null, changed: null, reviewer_verdict: null, source_file: f, verdict_commit: null }])),
  }, null, 2) + "\n";
  writeFileSync(join(dir, "evidence.json"), evidenceText);
  const manifest = {
    manifest_version: 1, release_id: `${corpusJ.built}-${commit.slice(0, 12)}`, source_repo: "orcacompass/orca-compass", source_commit: commit,
    build_date: corpusJ.built, snapshot: corpusJ.snapshot, node_version: process.version, schema, files: list,
    bundle_sha256: sha(list.map(f => `${f.sha256}  ${f.path}\n`).join("")), evidence_sha256: sha(Buffer.from(evidenceText)),
  };
  const manifestText = JSON.stringify(manifest, null, 2) + "\n";
  writeFileSync(join(dir, "manifest.json"), manifestText);
  return { release_id: manifest.release_id, manifest_sha256: sha(Buffer.from(manifestText)), files: list.length };
}

// HTTP mode, end to end: a rehearsal release, the HTTP server started from a root that holds only
// this script and export.mjs (no schema/, no dist/), stdio started over the same bytes, every tool
// compared byte for byte, then the refusals, the rate limit, the base URL, the log line, the wrapper
// seam and a release that does not verify. Children bind 127.0.0.1 on a port the system picks.
async function checkHttp(ok) {
  const scratch = mkdtempSync(join(tmpdir(), "orca-mcp-http-"));
  const kids = [];
  try {
    const rel = join(scratch, "release");
    let reh;
    try { reh = writeRehearsal(rel); } catch (e) { ok(false, `HTTP: could not write a rehearsal release from dist/ (${e.message})`); return; }
    const bare = join(scratch, "bare"), sroot = join(scratch, "stdio");
    mkdirSync(join(bare, "scripts"), { recursive: true });
    copyFileSync(fileURLToPath(import.meta.url), join(bare, "scripts", "mcp.mjs"));
    copyFileSync(join(ROOT, "scripts", "export.mjs"), join(bare, "scripts", "export.mjs"));
    mkdirSync(join(sroot, "scripts"), { recursive: true }); mkdirSync(join(sroot, "schema"));
    copyFileSync(fileURLToPath(import.meta.url), join(sroot, "scripts", "mcp.mjs"));
    copyFileSync(join(ROOT, "schema", "rail-fact.schema.json"), join(sroot, "schema", "rail-fact.schema.json"));
    symlinkSync(join(rel, "dist"), join(sroot, "dist"));
    const bareScript = join(bare, "scripts", "mcp.mjs");
    const env = { ...process.env };
    delete env.ORCA_PUBLIC_BASE;

    const start = args => new Promise(done => {
      const s = { port: null, err: "", child: spawn(process.execPath, [bareScript, "--http", "--release", rel, "--port", "0", ...args], { env, stdio: ["ignore", "ignore", "pipe"] }) };
      kids.push(s.child);
      const timer = setTimeout(() => done(s), 120000);
      s.child.stderr.on("data", d => {
        s.err += d;
        const m = !s.port && /listening on http:\/\/127\.0\.0\.1:(\d+)\/mcp/.exec(s.err);
        if (m) { s.port = Number(m[1]); clearTimeout(timer); done(s); }
      });
      s.child.on("exit", () => { clearTimeout(timer); done(s); });
    });
    const LEG = LEGACY[0], MOD = MODERN[0];
    const modernMeta = { [META + "protocolVersion"]: MOD, [META + "clientCapabilities"]: {}, [META + "clientInfo"]: { name: "orca-check", version: "1" } };
    const post = (s, body, headers = {}) => fetch(`http://127.0.0.1:${s.port}/mcp`, { method: "POST", headers: { "content-type": "application/json", accept: "application/json, text/event-stream", ...headers }, body: typeof body === "string" ? body : JSON.stringify(body) });
    const legacy = (s, body) => post(s, body, { "mcp-protocol-version": LEG });
    const modernHeaders = (method, name) => ({ "mcp-protocol-version": MOD, "mcp-method": method, ...(name ? { "mcp-name": name } : {}) });

    const main = await start(["--manifest-sha256", reh.manifest_sha256]);
    ok(main.port !== null && /listening on http:\/\/127\.0\.0\.1:/.test(main.err) && !/WARNING/.test(main.err),
      `HTTP: starts from a root with no schema/ and no dist/, against a rehearsal release of this dist/ (${reh.release_id}, ${reh.files} files), verified and pinned, on 127.0.0.1 port ${main.port}`);
    if (main.port === null) { ok(false, `HTTP: the server did not start; it said: ${main.err.trim().split("\n").slice(-3).join(" | ")}`); return; }

    // The eight tools, and the reviewer's five positive and three negative private cases, over both transports.
    const cases = [
      ["list_rails", {}], ["list_rails", { detail: true }],
      ["lookup_code", { rail: "us-ach", code: "R10" }],
      ["search", { query: "insufficient funds", rails: ["us-ach"], min_status: "corroborated", limit: 5 }],
      ["lookup_code", { rail: "us-ach", code: "R01", min_status: "corroborated" }],
      ["cite", { uids: ["us-ach:R01", "pix:txn.pix-automatico", "pix:finality"] }],
      ["compare_code", { code: "AC01", rails: ["sepa-sct", "sepa-sdd-core"], min_status: "corroborated" }],
      ["rail_profile", { rail: "pix", facet: "finality", min_status: "corroborated" }],
      ["rail_profile", { rail: "pix" }],
      ["product_view", { rail: "pix", product: "pix-automatico" }],
      ["pending_changes", { rail: "us-ach", min_status: "corroborated" }],
      ["lookup_code", { rail: "us-ach", code: "FAKE999" }],
      ["lookup_code", { rail: "us-ach", code: "R01", min_status: "verified" }],
      ["execute_payment", {}],
    ];
    const reqs = [
      { jsonrpc: "2.0", id: 0, method: "initialize", params: { protocolVersion: LEG, capabilities: {}, clientInfo: { name: "orca-check", version: "1" } } },
      { jsonrpc: "2.0", method: "notifications/initialized" },
      { jsonrpc: "2.0", id: 1, method: "tools/list" },
      ...cases.map(([name, args], i) => ({ jsonrpc: "2.0", id: 10 + i, method: "tools/call", params: { name, arguments: args } })),
      { jsonrpc: "2.0", id: 100, method: "server/discover", params: { _meta: modernMeta } },
      { jsonrpc: "2.0", id: 101, method: "tools/call", params: { name: "lookup_code", arguments: { rail: "us-ach", code: "R01" }, _meta: modernMeta } },
    ];
    const sr = spawnSync(process.execPath, [join(sroot, "scripts", "mcp.mjs")], { input: reqs.map(r => JSON.stringify(r)).join("\n") + "\n", encoding: "utf8", env, maxBuffer: 256 * 1024 * 1024, stdio: ["pipe", "pipe", "pipe"] });
    const stdioById = new Map((sr.stdout || "").split("\n").filter(Boolean).map(l => [JSON.parse(l).id, l]));
    ok(sr.status === 0 && stdioById.size === reqs.length - 1, `HTTP comparison: stdio over the same release bytes answered ${stdioById.size} of ${reqs.length - 1} requests`);

    const init = await legacy(main, reqs[0]);
    const initText = await init.text();
    ok(init.status === 200 && initText === stdioById.get(0) && init.headers.get("mcp-session-id") === null && JSON.parse(initText).result.protocolVersion === LEG,
      `HTTP initialize: 200, the same bytes as stdio, protocol ${LEG}, no session id minted`);
    const note = await legacy(main, reqs[1]);
    ok(note.status === 202 && (await note.text()) === "", "HTTP notifications/initialized: 202 Accepted with no body");
    const tl = await legacy(main, reqs[2]);
    ok(tl.status === 200 && (await tl.text()) === stdioById.get(1),
      `HTTP tools/list: the same bytes as stdio, whose facets come from schema/; this server read its ${FACETS.length} facets from the release's compare.html`);
    const tools = new Set();
    for (const [i, [name, args]] of cases.entries()) {
      const r = await legacy(main, reqs[3 + i]);
      const t = await r.text();
      const same = r.status === 200 && t === stdioById.get(10 + i);
      if (same && TOOLS.some(x => x.name === name)) tools.add(name);
      ok(same, `HTTP tools/call ${name} ${JSON.stringify(args)}: ${same ? `${(Buffer.byteLength(t) / 1024).toFixed(1)} KB, byte for byte the stdio answer` : `differs from stdio (HTTP ${r.status}, ${Buffer.byteLength(t)} bytes against ${Buffer.byteLength(stdioById.get(10 + i) || "")})`}`);
    }
    ok(tools.size === 8 && TOOLS.length === 8, `HTTP: all ${tools.size} of the ${TOOLS.length} tools answered over HTTP exactly as over stdio`);
    const disc = await post(main, reqs.at(-2), modernHeaders("server/discover"));
    const mcall = await post(main, reqs.at(-1), modernHeaders("tools/call", "lookup_code"));
    ok(disc.status === 200 && (await disc.text()) === stdioById.get(100) && mcall.status === 200 && (await mcall.text()) === stdioById.get(101),
      `HTTP modern era (${MOD}): server/discover and a tools/call with per-request _meta and mirrored headers equal the stdio bytes`);

    // Transport refusals.
    const code = async r => { try { return (await r.json()).error?.code; } catch { return undefined; } };
    const get = (path, init = {}) => fetch(`http://127.0.0.1:${main.port}${path}`, init);
    const r404 = await get("/nope"), rGet = await get("/mcp"), rDel = await get("/mcp", { method: "DELETE" });
    ok(r404.status === 404 && rGet.status === 405 && rGet.headers.get("allow") === "POST" && rDel.status === 405,
      "HTTP: an unknown path is 404; GET and DELETE on /mcp are 405 with Allow: POST (no event stream, no session to end)");
    const bad = [
      ["invalid JSON", await legacy(main, "{not json"), 400, -32700],
      ["a batch", await legacy(main, [reqs[2]]), 400, -32600],
      ["no jsonrpc 2.0", await legacy(main, { id: 5, method: "tools/list" }), 400, -32600],
      ["text/plain", await post(main, JSON.stringify(reqs[2]), { "content-type": "text/plain", "mcp-protocol-version": LEG }), 415, -32600],
      ["a 100 KB body", await legacy(main, { jsonrpc: "2.0", id: 6, method: "ping", params: { pad: "x".repeat(100 * 1024) } }), 413, -32600],
      ["an Origin not allowed", await post(main, reqs[2], { origin: "https://evil.example", "mcp-protocol-version": LEG }), 403, -32000],
      ["an unsupported legacy version header", await post(main, reqs[2], { "mcp-protocol-version": "1900-01-01" }), 400, -32022],
      ["a modern call whose Mcp-Name differs from the body", await post(main, reqs.at(-1), modernHeaders("tools/call", "search")), 400, -32020],
      ["a modern call with no Mcp-Method", await post(main, reqs.at(-1), { "mcp-protocol-version": MOD, "mcp-name": "lookup_code" }), 400, -32020],
      ["a modern call whose version header differs from _meta", await post(main, reqs.at(-1), { ...modernHeaders("tools/call", "lookup_code"), "mcp-protocol-version": LEG }), 400, -32020],
      ["a modern call in an unsupported version", await post(main, { ...reqs.at(-1), params: { ...reqs.at(-1).params, _meta: { ...modernMeta, [META + "protocolVersion"]: "1900-01-01" } } }, { ...modernHeaders("tools/call", "lookup_code"), "mcp-protocol-version": "1900-01-01" }), 400, -32022],
      ["a modern unknown method", await post(main, { jsonrpc: "2.0", id: 7, method: "nope/nothing", params: { _meta: modernMeta } }, modernHeaders("nope/nothing")), 404, -32601],
    ];
    const wrong = [];
    for (const [label, r, status, c] of bad) { const got = await code(r); if (r.status !== status || got !== c) wrong.push(`${label}: ${r.status} ${got}`); }
    ok(wrong.length === 0, `HTTP refusals with their statuses and JSON-RPC codes: ${bad.map(([l, , s, c]) => `${l} ${s} (${c})`).join("; ")}${wrong.length ? `. Wrong: ${wrong.join("; ")}` : ""}`);
    const local = await post(main, reqs[2], { origin: `http://localhost:${main.port}`, "mcp-protocol-version": LEG });
    const b64 = await post(main, reqs.at(-1), { ...modernHeaders("tools/call"), "mcp-name": `=?base64?${Buffer.from("lookup_code").toString("base64")}?=` });
    ok(local.status === 200 && b64.status === 200, "HTTP: a loopback Origin is accepted on a loopback server, and a base64-encoded Mcp-Name is decoded before it is compared");
    // A method Node accepts and a Web Request cannot hold: a fixed "Bad Request", the detail only in the process log.
    const trace = await new Promise(done => {
      const q = httpRequest({ host: "127.0.0.1", port: main.port, path: "/mcp", method: "TRACE" }, r => { let b = ""; r.on("data", d => b += d); r.on("end", () => done({ status: r.statusCode, body: b })); });
      q.on("error", e => done({ status: 0, body: e.message }));
      q.end();
    });
    await new Promise(r => setTimeout(r, 100));
    ok(trace.status === 400 && trace.body === JSON.stringify({ jsonrpc: "2.0", id: null, error: { code: -32600, message: "Bad Request" } }) && /bad request: .*TRACE/i.test(main.err),
      `HTTP: a request the server cannot read answers the fixed body ${trace.body}, and the reason goes only to the process log`);

    const hz = await get("/healthz");
    const hzBody = await hz.json();
    ok(hz.status === 200 && hzBody.release_id === reh.release_id && hzBody.manifest_sha256 === reh.manifest_sha256 && hzBody.manifest_pinned === true && hzBody.citation_base === DEFAULT_BASE && hzBody.tools === 8
      && tl.headers.get("orca-release") === reh.release_id && tl.headers.get("orca-manifest-sha256") === reh.manifest_sha256,
      `HTTP /healthz: release ${hzBody.release_id}, manifest sha256 ${String(hzBody.manifest_sha256).slice(0, 12)}..., pinned, ${hzBody.files} files, citation base ${hzBody.citation_base}; every /mcp answer carries the release in Orca-Release and Orca-Manifest-Sha256 headers`);

    // Loaded once: a change to corpus.json after start changes no answer.
    const before = await (await legacy(main, reqs[3])).text();
    const corpusText = readFileSync(join(rel, "dist", "corpus.json"));
    writeFileSync(join(rel, "dist", "corpus.json"), Buffer.concat([corpusText, Buffer.from(" ")]));
    const after = await (await legacy(main, reqs[3])).text();
    writeFileSync(join(rel, "dist", "corpus.json"), corpusText); // put back, so the release verifies again below
    ok(before === after && before === stdioById.get(10), "HTTP: the release is read once; a later change to its corpus.json changes no answer (no mtime reload)");

    // The log: one line per tool call, five fields, no free text, no address.
    await new Promise(r => setTimeout(r, 100));
    const calls = main.err.split("\n").filter(l => l.startsWith("[orca-mcp] call ")).map(l => JSON.parse(l.slice("[orca-mcp] call ".length)));
    const lr10 = calls.find(c => c.tool === "lookup_code" && c.record === "us-ach:R10");
    const lsearch = calls.find(c => c.tool === "search");
    const lfake = calls.find(c => c.tool === "lookup_code" && c.record === null);
    const lcite = calls.find(c => c.tool === "cite");
    ok(calls.length >= cases.length + 2 && calls.every(c => Object.keys(c).join() === "time,account,tool,rail,record" && c.account === null)
      && lr10 && lr10.rail === "us-ach" && lsearch && lsearch.rail === "us-ach" && lsearch.record === null && lfake && calls.some(c => c.tool === null)
      && lcite && lcite.record === "us-ach:R01 pix:txn.pix-automatico pix:finality"
      && !/insufficient funds|FAKE999|execute_payment/.test(main.err) && calls.every(c => !/\b\d{1,3}(\.\d{1,3}){3}\b/.test(JSON.stringify(c))),
      `HTTP log: ${calls.length} call lines, each exactly time, account, tool, rail and record; a search query, an unknown code and an unknown tool name never appear, and no line holds an IP address`);

    // The citation base, and the rate limit: a second server with --base-url and --rate-limit 3.
    const two = await start(["--base-url", "https://example.org", "--rate-limit", "3", "--feedback", "Feedback: test@feedback.invalid"]);
    if (two.port === null) { ok(false, `HTTP: the second server did not start; it said: ${two.err.trim().split("\n").slice(-3).join(" | ")}`); return; }
    const b1 = await (await legacy(two, reqs[5])).text();
    const b2 = await (await legacy(two, reqs[8])).text();
    const b3 = await legacy(two, reqs[2]);
    const b4 = await legacy(two, reqs[2]);
    const retryAfter = Number(b4.headers.get("retry-after"));
    const b4body = await b4.json();
    // Only record_url and cite move; the licence attribution is corpus.json's own text and stays as published.
    const rebase = t => t.replaceAll(`${DEFAULT_BASE}data/records/`, "https://example.org/data/records/").replaceAll(`${DEFAULT_BASE}core.json`, "https://example.org/core.json");
    ok(two.port !== null && b1 === rebase(stdioById.get(12)) && b1.includes("https://example.org/data/records/us-ach/R10.json") && !b1.includes(`${DEFAULT_BASE}data`)
      && b2 === rebase(stdioById.get(15)) && b2.includes("https://example.org/core.json") && b2.includes("pix:finality") && !b2.includes(`${DEFAULT_BASE}core.json`),
      "HTTP --base-url https://example.org: record_url and cite name the new base on a code, a rail fact and a Core member; every other byte is the stdio answer, the licence attribution included");
    ok(b3.status === 200 && b4.status === 429 && Number.isInteger(retryAfter) && retryAfter >= 1 && retryAfter <= 60 && b4body.error?.code === -32000 && /at most 3 calls a minute/.test(b4body.error.message) && b4body.error.message.includes("Feedback: test@feedback.invalid"),
      `HTTP rate limit: the fourth call in a minute at --rate-limit 3 is 429 with Retry-After ${retryAfter} and the feedback line`);

    // The wrapper seam, imported as a module: createHandler with an authorize hook, in one process.
    const seamCode = `
      const { createHandler } = await import(process.env.ORCA_SEAM_MODULE);
      const R = process.env.ORCA_SEAM_RELEASE;
      const refusedWith = async o => { try { await createHandler(o); return "built"; } catch (e) { return e.message; } };
      const closed = [await refusedWith({ release: R }), await refusedWith({ release: R, authorize: undefined }), await refusedWith({ release: R, authorise: () => "x" }),
        await refusedWith({ release: R, anonymous: true, authorize: () => "x" }), await refusedWith({ release: R, anonymous: "yes" })];
      const logs = [];
      const h = await createHandler({ release: process.env.ORCA_SEAM_RELEASE, ratePerMinute: 2, log: r => logs.push(r),
        authorize: req => { const a = req.headers.get("authorization"); if (a === "Bearer good") return { account: "acct-1" }; if (a === "Bearer newline") return "acct-2\\n[orca-mcp] call {\\"forged\\":true}"; if (a === "Bearer long") return { account: "a".repeat(257) }; if (a === "Bearer refuse") return new Response("refused by the wrapper", { status: 401, headers: { "www-authenticate": "Bearer" } }); return null; } });
      const call = auth => h(new Request("http://wrapper.invalid/mcp", { method: "POST", headers: { "content-type": "application/json", "mcp-protocol-version": "${LEG}", ...(auth ? { authorization: auth } : {}) }, body: JSON.stringify({ jsonrpc: "2.0", id: 1, method: "tools/call", params: { name: "lookup_code", arguments: { rail: "us-ach", code: "R01" } } }) }));
      const out = {};
      let r = await call(null); out.none = [r.status, (await r.json()).error?.code];
      r = await call("Bearer newline"); out.newline = [r.status, (await r.json()).error?.code];
      r = await call("Bearer long"); out.long = [r.status, (await r.json()).error?.code];
      r = await call("Bearer refuse"); out.refuse =[r.status, r.headers.get("www-authenticate"), await r.text()];
      r = await call("Bearer good"); out.good = [r.status, (await r.json()).result?.isError];
      r = await call("Bearer good"); out.good2 = r.status;
      r = await call("Bearer good"); out.limited = [r.status, r.headers.get("retry-after")];
      out.logs = logs; out.release = h.release.release_id; out.closed = closed;
      console.log(JSON.stringify(out));`;
    const seam = spawnSync(process.execPath, ["--input-type=module", "-e", seamCode], { encoding: "utf8", env: { ...env, ORCA_SEAM_MODULE: pathToFileURL(bareScript).href, ORCA_SEAM_RELEASE: rel }, timeout: 120000 });
    let so = null;
    try { so = JSON.parse(seam.stdout.trim().split("\n").pop()); } catch {}
    ok(so && so.none[0] === 401 && so.none[1] === -32001 && so.refuse[0] === 401 && so.refuse[1] === "Bearer" && so.refuse[2] === "refused by the wrapper"
      && so.good[0] === 200 && so.good[1] === false && so.good2 === 200 && so.limited[0] === 429 && so.release === reh.release_id
      && so.logs.length === 2 && so.logs.every(l => Object.keys(l).join() === "time,account,tool,rail,record" && l.account === "acct-1" && l.tool === "lookup_code" && l.rail === "us-ach" && l.record === "us-ach:R01"),
      `HTTP wrapper seam: imported, createHandler serves nothing until called; authorize refusing is 401, a Response from it is sent as it is, an account id is let through, counted on its own key (429 on the third call at 2 a minute) and written to the log line${so ? "" : `; the seam process said: ${(seam.stderr || "").trim().split("\n").slice(-2).join(" | ")}`}`);
    ok(so && so.newline[0] === 401 && so.newline[1] === -32001 && so.long[0] === 401 && so.long[1] === -32001 && so.logs.every(l => l.account === "acct-1"),
      "HTTP wrapper seam: an account id from authorize holding a newline (a forged log line) or longer than 256 characters is a 401, and never reaches the log callback");
    ok(so && so.closed.length === 5 && so.closed.every(m => m !== "built") && /fails closed/.test(so.closed[0]) && /fails closed/.test(so.closed[1]) && /unknown option authorise/.test(so.closed[2]) && /not both/.test(so.closed[3]) && /anonymous must be true or false/.test(so.closed[4]),
      `HTTP wrapper seam fails closed: createHandler throws with no authorize, with authorize: undefined, with a misspelt "authorise", with both authorize and anonymous, and with anonymous: "yes"${so ? ` (${so.closed[0]})` : ""}`);

    // U13: securitySchemes on every tool, and the { challenge } refusal (OpenAI Apps SDK auth guide,
    // "Triggering authentication UI"; read 2026-10-04). Two handlers over one release, one with the
    // option and one without, compared with each other and with the stdio bytes.
    const CH = `Bearer resource_metadata="https://wrapper.invalid/.well-known/oauth-protected-resource", error="invalid_token", error_description="Sign in to use Orca"`;
    const schemeCode = `
      const { createHandler } = await import(process.env.ORCA_SEAM_MODULE);
      const R = process.env.ORCA_SEAM_RELEASE, CH = process.env.ORCA_SEAM_CH;
      const S = [{ type: "oauth2", scopes: ["openid", "email"] }];
      const auth = req => { const a = req.headers.get("authorization");
        if (a === "Bearer good") return { account: "acct-1" };
        if (a === "Bearer chal") return { challenge: CH };
        if (a === "Bearer chal-and-account") return { challenge: CH, account: "acct-1" };
        if (a === "Bearer chal-newline") return { challenge: CH + "\\r\\nset-cookie: x=1" };
        if (a === "Bearer chal-empty") return { challenge: "" };
        if (a === "Bearer chal-long") return { challenge: "Bearer " + "x".repeat(2100) };
        return null; };
      const logs = [];
      const withS = await createHandler({ release: R, authorize: auth, securitySchemes: S, log: r => logs.push(r) });
      const without = await createHandler({ release: R, authorize: auth, log: () => {} });
      const refusedWith = async o => { try { await createHandler(o); return "built"; } catch (e) { return e.message; } };
      const badOpts = [await refusedWith({ release: R, anonymous: true, securitySchemes: S }), await refusedWith({ release: R, authorize: auth, securitySchemes: [] }),
        await refusedWith({ release: R, authorize: auth, securitySchemes: [{ type: "basic" }] }), await refusedWith({ release: R, authorize: auth, securitySchemes: [{ type: "oauth2", scopes: "openid" }] }),
        await refusedWith({ release: R, authorize: auth, securitySchemes: [{ type: "noauth", scopes: [] }] }), await refusedWith({ release: R, authorize: auth, securitySchemes: [{ type: "oauth2", scopes: ["a b"] }] }),
        await refusedWith({ release: R, authorize: auth, securitySchemes: { type: "oauth2" } }), await refusedWith({ release: R, authorize: auth, securitySchemes: [{ type: "oauth2", grants: true }] })];
      const LEG = "${LEG}", MOD = "${MOD}";
      const modernMeta = ${JSON.stringify(modernMeta)};
      const send = (h, auth, body, headers = {}) => h(new Request("http://wrapper.invalid/mcp", { method: "POST", headers: { "content-type": "application/json", "mcp-protocol-version": LEG, ...(auth ? { authorization: auth } : {}), ...headers }, body: JSON.stringify(body) }));
      const list = { jsonrpc: "2.0", id: 1, method: "tools/list" };
      const call = { jsonrpc: "2.0", id: 7, method: "tools/call", params: { name: "lookup_code", arguments: { rail: "us-ach", code: "R01" } } };
      const mcall = { jsonrpc: "2.0", id: "m8", method: "tools/call", params: { name: "lookup_code", arguments: { rail: "us-ach", code: "R01" }, _meta: modernMeta } };
      const mlist = { jsonrpc: "2.0", id: "m9", method: "tools/list", params: { _meta: modernMeta } };
      const full = async r => ({ status: r.status, headers: Object.fromEntries(r.headers), body: await r.text() });
      const out = { badOpts };
      out.listWith = await full(await send(withS, "Bearer good", list));
      out.listWithout = await full(await send(without, "Bearer good", list));
      out.mlistWith = await full(await send(withS, "Bearer good", mlist, { "mcp-protocol-version": MOD, "mcp-method": "tools/list" }));
      out.mlistWithout = await full(await send(without, "Bearer good", mlist, { "mcp-protocol-version": MOD, "mcp-method": "tools/list" }));
      out.callWith = await full(await send(withS, "Bearer good", call));
      out.callWithout = await full(await send(without, "Bearer good", call));
      out.chalCall = await full(await send(withS, "Bearer chal", call));
      out.chalCallNoOption = await full(await send(without, "Bearer chal", call));
      out.chalModern = await full(await send(withS, "Bearer chal", mcall, { "mcp-protocol-version": MOD, "mcp-method": "tools/call", "mcp-name": "lookup_code" }));
      out.chalList = await full(await send(withS, "Bearer chal", list));
      out.chalBoth = await full(await send(withS, "Bearer chal-and-account", call));
      out.chalNewline = await full(await send(withS, "Bearer chal-newline", call));
      out.chalEmpty = await full(await send(withS, "Bearer chal-empty", call));
      out.chalLong = await full(await send(withS, "Bearer chal-long", call));
      out.chalNotJson = await full(await withS(new Request("http://wrapper.invalid/mcp", { method: "POST", headers: { "content-type": "application/json", authorization: "Bearer chal" }, body: "{not json" })));
      out.none = await full(await send(withS, null, call));
      out.logs = logs;
      // toolRefusalStatus: 200 on a third handler (rate 1 a minute, its own log), 401 given explicitly on a fourth.
      const logs200 = [];
      const h200 = await createHandler({ release: R, authorize: auth, securitySchemes: S, toolRefusalStatus: 200, ratePerMinute: 1, log: r => logs200.push(r) });
      const h401 = await createHandler({ release: R, authorize: auth, securitySchemes: S, toolRefusalStatus: 401, log: () => {} });
      out.badStatus = [await refusedWith({ release: R, authorize: auth, toolRefusalStatus: 403 }), await refusedWith({ release: R, authorize: auth, toolRefusalStatus: "200" }),
        await refusedWith({ release: R, anonymous: true, toolRefusalStatus: 200 })];
      const init = { jsonrpc: "2.0", id: 0, method: "initialize", params: { protocolVersion: LEG, capabilities: {}, clientInfo: { name: "check", version: "1" } } };
      const t = {};
      t.call = await full(await send(h200, "Bearer chal", call));
      t.callAgain = await full(await send(h200, "Bearer chal", call));
      t.modern = await full(await send(h200, "Bearer chal", mcall, { "mcp-protocol-version": MOD, "mcp-method": "tools/call", "mcp-name": "lookup_code" }));
      t.both = await full(await send(h200, "Bearer chal-and-account", call));
      t.init = await full(await send(h200, "Bearer chal", init));
      t.list = await full(await send(h200, "Bearer chal", list));
      t.mlist = await full(await send(h200, "Bearer chal", mlist, { "mcp-protocol-version": MOD, "mcp-method": "tools/list" }));
      t.ping = await full(await send(h200, "Bearer chal", { jsonrpc: "2.0", id: 3, method: "ping" }));
      t.note = await full(await send(h200, "Bearer chal", { jsonrpc: "2.0", method: "notifications/initialized" }));
      t.batch = await full(await send(h200, "Bearer chal", [call]));
      t.nullId = await full(await send(h200, "Bearer chal", { ...call, id: null }));
      t.notJson = await full(await h200(new Request("http://wrapper.invalid/mcp", { method: "POST", headers: { "content-type": "application/json", authorization: "Bearer chal" }, body: "{not json" })));
      t.newline = await full(await send(h200, "Bearer chal-newline", call));
      t.empty = await full(await send(h200, "Bearer chal-empty", call));
      t.long = await full(await send(h200, "Bearer chal-long", call));
      t.none = await full(await send(h200, null, call));
      t.good = await full(await send(h200, "Bearer good", call));
      t.limited = await full(await send(h200, "Bearer good", call));
      t.explicit401 = await full(await send(h401, "Bearer chal", call));
      t.explicit401Modern = await full(await send(h401, "Bearer chal", mcall, { "mcp-protocol-version": MOD, "mcp-method": "tools/call", "mcp-name": "lookup_code" }));
      t.logs = logs200;
      out.s200 = t;
      out.chalInit = await full(await send(withS, "Bearer chal", init));
      console.log(JSON.stringify(out));`;
    const sch = spawnSync(process.execPath, ["--input-type=module", "-e", schemeCode], { encoding: "utf8", env: { ...env, ORCA_SEAM_MODULE: pathToFileURL(bareScript).href, ORCA_SEAM_RELEASE: rel, ORCA_SEAM_CH: CH }, timeout: 120000, maxBuffer: 256 * 1024 * 1024 });
    let sc = null;
    try { sc = JSON.parse(sch.stdout.trim().split("\n").pop()); } catch {}
    const said = sc ? "" : `; the process said: ${(sch.stderr || "").trim().split("\n").slice(-2).join(" | ")}`;
    const strip = text => { const j = JSON.parse(text); for (const t of j.result.tools) { delete t.securitySchemes; delete t._meta; } return JSON.stringify(j); };
    const SJ = JSON.stringify([{ type: "oauth2", scopes: ["openid", "email"] }]);
    const lw = sc && JSON.parse(sc.listWith.body).result.tools;
    const mlw = sc && JSON.parse(sc.mlistWith.body).result.tools;
    ok(sc && lw.length === 8 && lw.every(t => JSON.stringify(t.securitySchemes) === SJ && JSON.stringify(t._meta) === JSON.stringify({ securitySchemes: JSON.parse(SJ) }))
      && mlw.length === 8 && mlw.every(t => JSON.stringify(t.securitySchemes) === SJ && JSON.stringify(t._meta?.securitySchemes) === SJ),
      `U13 tools/list with securitySchemes: all ${lw ? lw.length : "?"} tools carry securitySchemes ${SJ} and the same list as _meta.securitySchemes, legacy and modern era${said}`);
    ok(sc && sc.listWith.status === 200 && strip(sc.listWith.body) === sc.listWithout.body && strip(sc.mlistWith.body) === sc.mlistWithout.body,
      "U13 tools/list with securitySchemes: with those two keys taken off each tool, the answer is byte for byte the answer without the option, legacy and modern era");
    ok(sc && sc.listWithout.status === 200 && sc.listWithout.body === stdioById.get(1) && !sc.listWithout.body.includes("securitySchemes") && !stdioById.get(1).includes("securitySchemes"),
      "U13 tools/list without the option: byte for byte the stdio answer, and neither names securitySchemes");
    ok(sc && sc.callWith.status === 200 && sc.callWithout.status === 200 && sc.callWith.body === sc.callWithout.body && JSON.parse(sc.callWith.body).result?.isError === false,
      "U13 tools/call let through: the same bytes with the option as without it (the option changes only tools/list)");
    const cb = sc && JSON.parse(sc.chalCall.body);
    ok(sc && sc.chalCall.status === 401 && sc.chalCall.headers["www-authenticate"] === CH && cb.jsonrpc === "2.0" && cb.id === 7 && !("error" in cb)
      && cb.result.isError === true && JSON.stringify(cb.result._meta) === JSON.stringify({ "mcp/www_authenticate": [CH] }) && cb.result.content.length === 1 && cb.result.content[0].type === "text"
      && Object.keys(cb.result).join() === "content,_meta,isError" && sc.chalCallNoOption.body === sc.chalCall.body,
      `U13 a tools/call authorize refuses with { challenge }: 401, WWW-Authenticate kept, and the body is a tool result with the request's id, isError true and _meta["mcp/www_authenticate"] holding the challenge (the same with or without securitySchemes)${said}`);
    const cm = sc && JSON.parse(sc.chalModern.body);
    ok(sc && sc.chalModern.status === 401 && sc.chalModern.headers["www-authenticate"] === CH && cm.id === "m8" && cm.result.isError === true && cm.result.resultType === "complete"
      && JSON.stringify(cm.result._meta["mcp/www_authenticate"]) === JSON.stringify([CH]) && cm.result._meta[META + "serverInfo"]?.name === SERVER_INFO.name,
      "U13 the same refusal in the modern era: id kept, resultType complete and serverInfo in _meta beside mcp/www_authenticate");
    const plain401 = JSON.stringify({ jsonrpc: "2.0", id: null, error: { code: -32001, message: "Unauthorized: this server needs a signed-in account" } });
    ok(sc && sc.chalList.status === 401 && sc.chalList.headers["www-authenticate"] === CH && sc.chalList.body === plain401
      && sc.chalNotJson.status === 401 && sc.chalNotJson.headers["www-authenticate"] === CH && sc.chalNotJson.body === plain401,
      "U13 a { challenge } refusal of anything but a tools/call (tools/list, a body that is not JSON): 401 with the WWW-Authenticate value and the usual JSON-RPC error");
    ok(sc && sc.chalBoth.status === 401 && JSON.parse(sc.chalBoth.body).result?.isError === true
      && [sc.chalNewline, sc.chalEmpty, sc.chalLong].every(x => x.status === 401 && x.body === plain401 && !("www-authenticate" in x.headers) && !("set-cookie" in x.headers))
      && sc.none.status === 401 && sc.none.body === plain401 && sc.logs.length === 1 && sc.logs[0].account === "acct-1",
      `U13 fails closed: { challenge } with an account is still a refusal; a challenge holding CR LF, empty or over 2048 characters is the plain 401 with no header from it; no token is the plain 401; of the eight tools/call requests only the one let through reaches the log${sc ? ` (${sc.logs.length} line)` : ""}`);
    ok(sc && sc.badOpts.length === 8 && sc.badOpts.every(m => m !== "built") && /anonymous: true/.test(sc.badOpts[0]) && sc.badOpts.slice(1).every(m => /^createHandler: securitySchemes /.test(m)),
      `U13 createHandler refuses securitySchemes with anonymous: true, an empty list, an unknown type, scopes that are not a list of scope tokens, scopes on noauth, a non-list, and an unknown key${sc ? ` (${sc.badOpts[2]})` : ""}`);

    // toolRefusalStatus (review finding P2 1): an MCP SDK client dispatches a
    // JSON-RPC result only on a 2xx, so the opt-in 200 sends the tool-level refusal as HTTP 200.
    const rs = sc && sc.s200;
    const fixedLine = "Unauthorized: this server needs a signed-in account. Sign in, then call the tool again.";
    const want200 = JSON.stringify({ jsonrpc: "2.0", id: 7, result: { content: [{ type: "text", text: fixedLine }], _meta: { "mcp/www_authenticate": [CH] }, isError: true } });
    ok(rs && rs.call.status === 200 && !("www-authenticate" in rs.call.headers) && rs.call.body === want200 && rs.call.body === sc.chalCall.body
      && rs.call.headers["content-type"] === "application/json" && rs.call.headers["cache-control"] === "no-store" && rs.call.headers["orca-release"] === reh.release_id,
      `toolRefusalStatus 200, legacy era: a tools/call refused with { challenge } is HTTP 200 with no WWW-Authenticate header, and its body is byte for byte the 401 body (request id, the fixed line, _meta["mcp/www_authenticate"] holding the challenge, isError true)${said}`);
    const rsm = rs && JSON.parse(rs.modern.body);
    ok(rs && rs.modern.status === 200 && !("www-authenticate" in rs.modern.headers) && rs.modern.body === sc.chalModern.body && rsm.id === "m8" && rsm.result.resultType === "complete"
      && JSON.stringify(rsm.result._meta["mcp/www_authenticate"]) === JSON.stringify([CH]) && rsm.result._meta[META + "serverInfo"]?.name === SERVER_INFO.name,
      "toolRefusalStatus 200, modern era: the same refusal is HTTP 200, no header, byte for byte the modern 401 body (resultType complete, serverInfo beside mcp/www_authenticate)");
    const allowedKeys = rs && [rs.call, rs.callAgain, rs.both, rs.modern].every(x => { const r = JSON.parse(x.body).result; return Object.keys(r).filter(k => k !== "resultType").join() === "content,_meta,isError"
      && r.content.length === 1 && r.content[0].text === fixedLine && Object.keys(r._meta).every(k => k === "mcp/www_authenticate" || k === META + "serverInfo"); });
    const good = rs && JSON.parse(rs.good.body);
    ok(rs && allowedKeys && rs.both.status === 200 && rs.both.body === want200 && rs.callAgain.body === want200
      && ![rs.call, rs.both, rs.modern].some(x => /provenance|record_url|"cite"|us-ach|R01/.test(x.body))
      && good && good.result?.isError === false && /us-ach/.test(rs.good.body) && /provenance/.test(rs.good.body),
      "toolRefusalStatus 200 serves no tool output: every refused call (with or without an account beside the challenge, legacy and modern) holds only the fixed line and the challenge, and none of the provenance, record_url, cite or record text that the same call let through returns");
    const hdr401 = x => x.status === 401 && x.headers["www-authenticate"] === CH && x.body === plain401;
    ok(rs && [rs.init, rs.list, rs.mlist, rs.ping, rs.note, rs.batch, rs.nullId, rs.notJson].every(hdr401) && hdr401(sc.chalInit),
      "toolRefusalStatus 200 keeps transport challenges: initialize, tools/list (legacy and modern), ping, a notification, a batch, a tools/call with a null id and a body that is not JSON are each 401 with the WWW-Authenticate value and the usual JSON-RPC error, as with the default");
    ok(rs && [rs.newline, rs.empty, rs.long].every(x => x.status === 401 && x.body === plain401 && !("www-authenticate" in x.headers) && !("set-cookie" in x.headers))
      && rs.none.status === 401 && rs.none.body === plain401 && !("www-authenticate" in rs.none.headers),
      "toolRefusalStatus 200 fails closed as the default does: a challenge holding CR LF, empty or over 2048 characters, and no token at all, are the plain 401 with no header");
    ok(rs && rs.good.status === 200 && rs.limited.status === 429 && rs.logs.length === 1 && rs.logs[0].account === "acct-1" && rs.logs[0].record === "us-ach:R01",
      `toolRefusalStatus 200: refused calls are never counted or logged (four 200 refusals and twelve 401s, then at 1 call a minute the first let-through call is 200 and the second 429; ${rs ? rs.logs.length : "?"} log line, the let-through call's)`);
    ok(rs && rs.explicit401.status === 401 && rs.explicit401.headers["www-authenticate"] === CH && rs.explicit401.body === sc.chalCall.body
      && rs.explicit401Modern.status === 401 && rs.explicit401Modern.body === sc.chalModern.body
      && sc.badStatus.length === 3 && /toolRefusalStatus must be 401 or 200/.test(sc.badStatus[0]) && /toolRefusalStatus must be 401 or 200/.test(sc.badStatus[1]) && /anonymous: true/.test(sc.badStatus[2]),
      `toolRefusalStatus 401 given explicitly is the default byte for byte (legacy and modern); createHandler refuses 403, the string "200", and the option with anonymous: true${sc ? ` (${sc.badStatus[0]})` : ""}`);

    // The rate-limit map is capped: 200,000 distinct keys leave it at no more than 10,000, and keys
    // that differ only after 256 characters count as one. The calls are refused (415) right after the
    // rate check, so one Request is reused and nothing past the check is exercised.
    const capCode = `
      const { createHandler } = await import(process.env.ORCA_SEAM_MODULE);
      let n = 0, long = false;
      const h = await createHandler({ release: process.env.ORCA_SEAM_RELEASE, anonymous: true, ratePerMinute: 1, log: () => {},
        anonymousKey: () => long ? "x".repeat(300) + (n++) : "k" + (n++) });
      const req = new Request("http://wrapper.invalid/mcp", { method: "POST", headers: { "content-type": "text/plain" }, body: "x" });
      let peak = 0, statuses = new Set();
      for (let i = 0; i < 200000; i++) { const r = await h(req); statuses.add(r.status); if (i % 1000 === 0) peak = Math.max(peak, h.rateKeys()); }
      peak = Math.max(peak, h.rateKeys());
      long = true;
      const a = await h(req), b = await h(req);
      console.log(JSON.stringify({ peak, statuses: [...statuses], longFirst: a.status, longSecond: b.status }));`;
    const cap = spawnSync(process.execPath, ["--input-type=module", "-e", capCode], { encoding: "utf8", env: { ...env, ORCA_SEAM_MODULE: pathToFileURL(bareScript).href, ORCA_SEAM_RELEASE: rel }, timeout: 300000 });
    let co = null;
    try { co = JSON.parse(cap.stdout.trim().split("\n").pop()); } catch {}
    ok(co && co.peak <= 10000 && co.peak >= 9000 && co.statuses.join() === "415" && co.longFirst === 415 && co.longSecond === 429,
      `HTTP rate-limit map: 200000 distinct anonymous keys leave at most ${co ? co.peak : "?"} keys held (cap 10000, oldest evicted, each new key let through); two keys alike in their first 256 characters share one count (second call 429)${co ? "" : `; the process said: ${(cap.stderr || "").trim().split("\n").slice(-2).join(" | ")}`}`);

    // Releases that do not verify are refused before anything is served.
    const refuse = args => spawnSync(process.execPath, [bareScript, "--http", "--port", "0", ...args], { encoding: "utf8", env, timeout: 120000 });
    const tam = join(scratch, "tampered");
    const cp = spawnSync("cp", ["-R", rel, tam]);
    writeFileSync(join(tam, "dist", "llms.txt"), readFileSync(join(tam, "dist", "llms.txt"), "utf8").replace("Orca", "0rca"));
    const t1 = refuse(["--release", tam]);
    const t2 = refuse(["--release", join(scratch, "bare")]);
    const fresh = join(scratch, "fresh");
    const fr = writeRehearsal(fresh);
    const t3 = refuse(["--release", fresh, "--manifest-sha256", "0".repeat(64)]);
    ok(cp.status === 0 && t1.status === 1 && /release refused: dist\/llms\.txt: SHA-256 differs from manifest\.json/.test(t1.stderr) && /Not serving/.test(t1.stderr) && !/listening/.test(t1.stderr)
      && t2.status === 1 && /release refused/.test(t2.stderr) && t3.status === 1 && /is not the pin/.test(t3.stderr) && fr.release_id === reh.release_id,
      "HTTP refuses to start, exit 1, on a release with one changed byte (naming the file), on a directory that is not a release, and on a release that is not the one the --manifest-sha256 pin names");
    const t4 = refuse([]);
    ok(t4.status === 2 && /usage: node scripts\/mcp\.mjs --http --release/.test(t4.stderr), "HTTP with no --release prints its usage and exits 2");
  } catch (e) {
    ok(false, `HTTP: the check stopped part way: ${e.stack || e.message}`);
  } finally {
    for (const c of kids) if (c.exitCode === null) c.kill("SIGTERM");
    await Promise.all(kids.map(c => c.exitCode !== null ? null : new Promise(r => c.on("exit", r))));
    rmSync(scratch, { recursive: true, force: true });
  }
}

// ---------- main ----------
// Run as a script, this file serves (stdio, or HTTP with --http) or checks itself; imported by a
// hosting project, it only defines createHandler and reads nothing until that is called.

const IS_MAIN = (() => {
  try { return !!process.argv[1] && realpathSync(process.argv[1]) === realpathSync(fileURLToPath(import.meta.url)); } catch { return false; }
})();

if (IS_MAIN && process.argv.includes("--http")) await startHttp(process.argv.slice(2));
else if (IS_MAIN) {
setFacets(loadFacets());
const isCheck = process.argv.includes("--check");
// The citation base for stdio: --base-url, else ORCA_PUBLIC_BASE, else the current public site.
// --check always uses the default, since its worked examples name it.
{
  const i = process.argv.indexOf("--base-url");
  const wanted = isCheck ? null : i > 0 ? process.argv[i + 1] : process.env.ORCA_PUBLIC_BASE;
  if (wanted) {
    try { setBase(wanted); } catch (e) { console.error(`[orca-mcp] ${e.message}`); process.exit(2); }
  }
}

if (!existsSync(CORPUS_FILE)) {
  console.error(`[orca-mcp] ${CORPUS_FILE} not found. Run the build first: node scripts/build.mjs`);
  process.exit(1);
}
try { current(); } catch (e) {
  console.error(`[orca-mcp] cannot read ${CORPUS_FILE}: ${e.message}. Run the build first: node scripts/build.mjs`);
  process.exit(1);
}

if (isCheck) await check();
else {
  // A client may close stdin right after its request. Exiting on that close would cut a large
  // answer mid-line (a pipe takes writes asynchronously), so the exit waits until every write
  // has been handed to the operating system (D11, architecture review F7).
  let pending = 0, inputClosed = false;
  const exitWhenDrained = () => { if (inputClosed && pending === 0) process.exit(0); };
  const send = m => {
    pending++;
    process.stdout.write(JSON.stringify(m) + "\n", () => { pending--; exitWhenDrained(); });
  };
  // A client that has gone away entirely (EPIPE) has nothing left to read; stop rather than crash.
  process.stdout.on("error", e => { log(`stdout closed by the client (${e.code || e.message}); exiting`); process.exit(0); });
  const rl = createInterface({ input: process.stdin, crlfDelay: Infinity });
  rl.on("line", line => onLine(line, send));
  rl.on("close", () => { inputClosed = true; exitWhenDrained(); });
  log(`ready on stdio; protocol ${MODERN[0]} (per-request) and ${LEGACY.join(", ")} (initialize)`);
}
}
