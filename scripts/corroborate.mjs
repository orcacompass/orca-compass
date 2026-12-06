// The validator's only write path. Records that a named public source was checked,
// and moves draft -> corroborated. Never touches content. Never sets verified.
// currency.corroboration is a list: each run appends one source, so a record can carry the
// two independent sources the multi-source rule needs (approved 2026-09-17). The same URL is
// never listed twice; pass --replace to update the source already recorded under that URL.
// Run: node scripts/corroborate.mjs us-ach R10 "<url>" <authoritative_primary|public_primary|secondary> "<source title>" "<checked by>" "<notes>" [--replace]
// The id picks the file: an uppercase code is in reason-codes/, a lowercase facet name in
// profile/, and a <prefix>.<slug> id (rule.return-window-2-banking-days) is in core/.
// Every record is in Orca Core form (an unpublished project note, decision 5), so a corroboration names
// a RuleSource uid instead of repeating URL, class and title. The script finds the rail's RuleSource
// with that URL, or creates one as a draft from the title and class given, and appends
// { source, checked_on, checked_by, notes }. A record in the pre-Core shape is refused (D6 step 4).
import { readFileSync, writeFileSync, existsSync, readdirSync, realpathSync } from "node:fs";
import { fileURLToPath } from "node:url";
// Run directly, argv[1] is this file. Imported from node -e, as an unattended watch runs it to avoid a
// cd chain, there is no script path and the arguments start at argv[1].
const direct = (() => { try { return realpathSync(process.argv[1]) === realpathSync(fileURLToPath(import.meta.url)); } catch { return false; } })();
const argv = process.argv.slice(direct ? 2 : 1);
const replace = argv.includes("--replace");
const [rail, id, url, cls, title, by, notes = ""] = argv.filter(a => a !== "--replace");
if (!rail || !id || !url || !cls || !title || !by) {
  console.error('Usage: node scripts/corroborate.mjs <rail> <CODE|facet|prefix.slug> "<url>" <source_class> "<title>" "<checked by>" "<notes>" [--replace]');
  process.exit(1);
}
if (!/^https?:\/\//.test(url)) { console.error("source_url must be a real http(s) URL"); process.exit(1); }
if (!["authoritative_primary","public_primary","secondary"].includes(cls)) { console.error("bad source_class"); process.exit(1); }
// A note must stand alone (FR-1, docs/validator.md): never a phrase that points outside the
// record, at a session, a run, or another document's position. The build checks this on every
// field too; refusing it here catches it before it is ever written.
const BANNED_PHRASES = ["this session", "this run", "see open-checks", "see open checks", "as noted above", "confirmed earlier"];
{
  const low = notes.toLowerCase();
  const hit = BANNED_PHRASES.find(p => low.includes(p));
  if (/["\u201c\u201d]/.test(notes)) { console.error("notes contains a quotation mark; never quote the source. Say what it confirms in your own words (rule 3)."); process.exit(1); }
  if (hit) { console.error(`notes contains the out-of-record phrase "${hit}"; a note must stand alone. Reword it to say plainly what was or was not confirmed.`); process.exit(1); }
}
// Codes are uppercase and live in reason-codes/; rail facts are lowercase facet names in profile/;
// every other Core record is <class prefix>.<slug> in core/. The prefixes come from the schema, so
// a class added to Orca Core can be corroborated without an edit here.
const CORE_PREFIXES = (() => {
  const C = JSON.parse(readFileSync("schema/core.schema.json", "utf8")).classes;
  return Object.keys(C).filter(k => C[k].prefix && k !== "Rail").map(k => C[k].prefix);
})();
const CORE_ID = new RegExp(`^(${CORE_PREFIXES.join("|")})\\.[a-z0-9][a-z0-9-]*(@\\d{4}-\\d{2}-\\d{2})?$`);
const folder = CORE_ID.test(id) ? "core" : /^[a-z]/.test(id) ? "profile" : "reason-codes";
const path = `corpus/${rail}/${folder}/${id}.json`;
if (!existsSync(path)) { console.error(`${path} not found`); process.exit(1); }
const r = JSON.parse(readFileSync(path, "utf8"));
if (r.currency.status === "superseded") { console.error(`${id} is superseded; corroborate its current record instead. A superseded record keeps the corroboration it had.`); process.exit(1); }
if (r.currency.status === "verified") { console.error(`${id} is already verified; corroboration does not downgrade it.`); process.exit(1); }
const today = new Date().toISOString().slice(0, 10);
// A Core record names its class; a Core rail fact lists its Rules. Every rail is in Core form (D6
// step 4), so a record in the pre-Core shape is refused rather than written to.
const isCore = typeof r.class === "string" || Array.isArray(r.rules);
if (!isCore) { console.error(`${path} is not in Orca Core form (no class, no rules list); every rail is in Core form and the build refuses this record, so it is not corroborated.`); process.exit(1); }

// ---------- Orca Core form ----------
// A RuleSource describes a document; it is not itself corroborated (finding F5). Its status stays draft.
if (r.class === "RuleSource") { console.error(`${id} is a RuleSource: it describes a document and is not corroborated. Corroborate the records that cite it.`); process.exit(1); }
// The title becomes a RuleSource name if none exists yet, so it is held to the build's rules for record text.
if (title.includes("\u2014")) { console.error("title contains an em dash; the build refuses one in any record. Use a comma or a colon."); process.exit(1); }
if (/<\/?[A-Za-z][^>]*>/.test(title)) { console.error("title contains an HTML tag; records hold text, not markup."); process.exit(1); }
{ const hit = BANNED_PHRASES.find(p => title.toLowerCase().includes(p)); if (hit) { console.error(`title contains the out-of-record phrase "${hit}".`); process.exit(1); } }
if (notes.includes("\u2014")) { console.error("notes contains an em dash; the build refuses one in any record. Use a comma or a colon."); process.exit(1); }

const srcFile = (u) => { const [rr, sid] = String(u).split(":"); return `corpus/${rr}/core/${sid}.json`; };
const readSrc = u => { const p = srcFile(u); return existsSync(p) ? JSON.parse(readFileSync(p, "utf8")) : null; };
// The rail's RuleSources, one per document; found by URL.
const coreDir = `corpus/${rail}/core`;
const railSources = existsSync(coreDir) ? readdirSync(coreDir).filter(f => /^src\..*\.json$/.test(f)).sort().map(f => JSON.parse(readFileSync(`${coreDir}/${f}`, "utf8"))) : [];
let src = railSources.find(s => s.url === url && !String(s.id).includes("@"));
let created = null;
if (src && src.source_class !== cls) {
  console.error(`${src.uid} records ${url} as ${src.source_class}, not ${cls}. A document has one class, and every record citing it takes that class. Rerun with ${src.source_class}; if that class is wrong, correct source_class in ${coreDir}/${src.id}.json first as its own reviewed change.`);
  process.exit(1);
}
if (!Array.isArray(r.currency.corroboration)) r.currency.corroboration = [];
const sources = r.currency.corroboration;
// Duplicate check by document: an entry names the same RuleSource, or a RuleSource with the same URL.
const at = sources.findIndex(k => (src && k.source === src.uid) || readSrc(k.source)?.url === url);
if (at >= 0 && !replace) { console.error(`${id} already cites ${url} (${sources[at].source}). A second source must be a different document; pass --replace to update this one.`); process.exit(1); }
if (at < 0 && replace) { console.error(`${id} does not cite ${url}, so there is nothing to replace. Drop --replace to add it as a new source.`); process.exit(1); }
if (!src && at >= 0) src = readSrc(sources[at].source);
if (!src) {
  // New document: a draft RuleSource from what the validator gave. It describes the document only as
  // far as the arguments do; a drafter may fill publisher, kind and edition more precisely later.
  const slugOf = s => s.toLowerCase().normalize("NFKD").replace(/[^a-z0-9]+/g, "-").replace(/^-+|-+$/g, "").slice(0, 60).replace(/-+$/, "") || "source";
  const base = `src.${slugOf(title)}`;
  let sid = base;
  for (let n = 2; existsSync(`${coreDir}/${sid}.json`); n++) sid = `${base}-${n}`;
  let host = url;
  try { host = new URL(url).host.toLowerCase().replace(/^www\./, ""); } catch {}
  const isPdf = /\.pdf($|[?#])/i.test(url);
  src = {
    uid: `${rail}:${sid}`, id: sid, rail, class: "RuleSource",
    name: title,
    summary: `A public document at ${host}, created as a RuleSource when ${by} recorded a check of ${rail}:${id} against it on ${today}. Its publisher, kind and edition are as far as that check identified them.`,
    publisher: host,
    url, source_class: cls,
    kind: isPdf ? "pdf_document" : "web_page",
    edition: `as consulted on ${today}`,
    access: "open",
    consulted_on: today,
    relations: [],
    basis: { sources: `The document at its url, as consulted by ${by} on ${today}.`, confidence: "low" },
    currency: {
      effective_since: "See edition", effective_to: null,
      effective_note: `Created by scripts/corroborate.mjs on ${today}. A RuleSource describes one edition of a document; its status stays draft and the monthly watch dates it through consulted_on.`,
      source_edition: `as consulted on ${today}`,
      last_verified: null, verified_by: null, status: "draft", superseded_by: null, corroboration: [],
    },
  };
  created = `${coreDir}/${sid}.json`;
} else if (src.name !== title) {
  console.log(`Note: ${src.uid} is titled ${JSON.stringify(src.name)}; the RuleSource keeps its title, and the published corroboration shows it.`);
}
const entry = { source: src.uid, checked_on: today, checked_by: by, notes };
if (at >= 0) sources[at] = entry; else sources.push(entry);
r.currency.status = "corroborated";
if (created) writeFileSync(created, JSON.stringify(src, null, 2) + "\n");
writeFileSync(path, JSON.stringify(r, null, 2) + "\n");
const what = at >= 0 ? `replaced source ${at + 1}` : `added as source ${sources.length}`;
console.log(`${id} corroborated (${cls}) against ${url} on ${today} through RuleSource ${src.uid}, ${what} of ${sources.length}. Rebuild to publish.`);
if (created) {
  console.log(`Created ${created} as a draft RuleSource for that URL; commit it with ${path}.`);
  console.log(`If that page is a copy of, or one page from, a list another RuleSource already holds, set family on both to the same slug: two sources of one family count as one where the governing authority does not publish the spec.`);
}
// The two-source rule, counted the way the build counts it: a family, where the RuleSource names
// one, otherwise the host. Two pages copied from one list are one source, however many hosts.
if (r.currency.primary_not_public === true) {
  const keyOf = s => s && s.family ? `family ${s.family}` : `host ${(() => { try { return new URL(s.url).host.toLowerCase().replace(/^www\./, ""); } catch { return s && s.url; } })()}`;
  const keys = new Set(sources.map(k => readSrc(k.source)).filter(Boolean).map(keyOf));
  if (keys.size < 2) console.log(`Note: ${id} is marked primary_not_public, and its ${sources.length} source${sources.length === 1 ? "" : "s"} count as one independent source (${[...keys].join(", ") || "none"}). The build needs two before it can publish.`);
}
