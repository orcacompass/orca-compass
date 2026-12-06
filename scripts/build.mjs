// Builds dist/<rail>/index.html (one page per rail, from site/template.html),
// dist/index.html (the rail index), dist/corpus.json (all rails) and dist/llms.txt (an agent guide) from corpus/.
// Every corpus/<rail>/ directory with a meta.json is a rail. Its reason codes live in reason-codes/
// and its rail facts (one per facet, how money moves) live in profile/.
// Every rail is in Orca Core form, with a core/ folder (an unpublished project note, approved 2026-09-19):
// its records are checked against schema/core.schema.json, projected into today's entry and fact
// shape through the same export path, and also written to dist/core.json. A rail without core/
// is refused (decision D6 step 4, section 20.14).
// Zero dependencies. Run: node scripts/build.mjs
// Self-test of the Core checks and projection, on fixtures in a temporary directory, then of
// new.mjs, corroborate.mjs and verify.mjs on a temporary copy of the repo:
//   node scripts/build.mjs --self-test
import { readFileSync, writeFileSync, readdirSync, mkdirSync, existsSync, rmSync, mkdtempSync, cpSync, utimesSync } from "node:fs";
import { join, dirname } from "node:path";
import { tmpdir } from "node:os";
import { spawnSync } from "node:child_process";
import { runInNewContext } from "node:vm";

const schema = JSON.parse(readFileSync("schema/reason-code.schema.json", "utf8"));
const factSchema = JSON.parse(readFileSync("schema/rail-fact.schema.json", "utf8"));
const FACETS = factSchema.properties.facet.enum;
const CORE = JSON.parse(readFileSync("schema/core.schema.json", "utf8"));

// Shared by the PS-7 dashboard (which prints these figures) and by checkPublished (which
// recomputes every one of them from the published files), so the two can never drift apart.
// A gap line counts as a gap in the codes when it names a code.
const TIERS = ["draft", "corroborated", "verified", "superseded"];
const SRC_CLASSES = ["authoritative_primary", "public_primary", "secondary", "none"];
const CODE_GAP = /\bcodes?\b/i;

// FR-2: a check that rests only on secondary sources goes stale after 24 months. Declared here
// with the other figures checkPublished needs, because the self-test calls that check before the
// rest of this file has run.
const STALE_MONTHS = 24;

// Decision (b), the maintainer 2026-10-19: a corroborated record whose every check was
// made before docs/validator.md's rule "Every material part needs a source" took effect on this date
// carries pre_rules_check: true, so a reader can weigh a check made under the older, looser rules (the
// 2026-10-19 agent audit, the 2026-10-19 agent audit report (not included), found such records failing about half
// the time). It is a label, not a demotion: currency.status and effective_status never move for it. The
// build derives it from currency.corroboration and nobody writes it; one fresh check through
// corroborate.mjs clears it. Declared here because the self-test calls checkPublished early.
const PRE_RULES_CUTOFF = "2026-10-04";
// true: stored status corroborated and every check dated before the cutoff. false: something has been
// checked, but the record is not corroborated or one check is on or after the cutoff. null: nothing has
// been checked (or the record carries no currency object at all, as a Rail record does). A check with no
// date cannot show it was made under the current rules, so it counts as before the cutoff.
function preRulesCheck(cur) {
  if (!cur || typeof cur !== "object") return null;
  const ks = Array.isArray(cur.corroboration) ? cur.corroboration : [];
  if (!ks.length) return null;
  return cur.status === "corroborated" && ks.every(k => !(String((k && k.checked_on) || "") >= PRE_RULES_CUTOFF));
}
// The figures the build line, the data page, the workbench and llms.txt print, from published-shape
// records only, so checkPublished recomputes them the same way. queued: corroborated records in the
// verification queue's scope (reason codes, rail facts, and the Core classes verify.mjs can mark) whose
// label is set, split by kind. all: every published uid carrying the label, which adds Core Roles,
// TransactionTypes and earlier meanings the queue leaves out.
function preRulesFigures(entries, facts, coreRecs) {
  const rows = queueRecords({ entries, facts }, { records: coreRecs || [] }).filter(x => x.eff === "corroborated" && x.pre_rules_check === true);
  const codes = rows.filter(x => x.kind === "reason code").length, factN = rows.filter(x => x.kind === "rail fact").length;
  const uids = new Set([...entries, ...facts, ...(coreRecs || [])].filter(r => r.pre_rules_check === true).map(r => r.uid));
  return { queued: rows.length, codes, facts: factN, core: rows.length - codes - factN, all: uids.size };
}

// PS-4: the weights and the word lists the verification queue ranks with. Declared here for the
// same reason: checkVerify re-ranks the published corpus and the self-test calls it early.
const V_TOTAL = 100;
const V_SHOWN = 60; // rows on the page; verify.json holds the whole queue
// The Core classes verify.mjs can mark: a record that makes a claim a person could check against
// the governing text. Role and TransactionType are descriptive labels and RuleSource describes a
// document (finding F5), so neither is in the queue. A v1 class enters the list as it is added, and
// a class with no records adds nothing to the queue.
const V_CORE_CLASSES = ["Rule", "Exception", "Mandate", "LifecycleState", "Calendar", "Message", "Field", "CodeSet", "Instrument"];
// The corpus's own uncertainty markers, plus the plain phrases a drafter writes when a source is
// silent. These are the words the corpus already uses; nothing here guesses at meaning.
const V_UNSURE = /\[(?:Inference|Unverified|Speculation)\b|\bnot stated\b|\bnot specified\b|\bnot published\b|\bnot listed\b|\bno public deadline\b|\bno deadline\b|\bno time limit\b|\bdo(?:es)? not say\b/i;
const V_DAYS = /\bdays?\b|\bweeks?\b|\bmonths?\b|\byears?\b|\bdates?\b/i;
const V_FAST = /\bseconds?\b|\bminutes?\b|\bhours?\b|\bat once\b|\bimmediat|\bon receipt\b|\binstant/i;
// The twelve facets, banded by what turns on them. A facet that decides whether money comes back
// or who bears a loss outranks one that describes the message or the participants.
const V_DECIDES = new Set(["finality", "liability", "recall", "refund", "return", "consumer-law"]);
const V_LIMITS = new Set(["limits", "decision-points", "settlement", "hours"]);
const V_CONSUMER = new Set(["liability", "refund", "recall"]);


const vBand = texts => texts.some(t => V_DAYS.test(t)) ? "days" : texts.some(t => V_FAST.test(t)) ? "fast" : "none";
const vNewest = cur => ((cur && cur.corroboration) || []).map(k => k.checked_on).filter(Boolean).sort().at(-1) || null;

// How each factor is computed and what it is worth. The page prints this list verbatim, so the
// weights a reader sees are the weights the build used; there is no second copy to drift.
const V_FACTORS = [
  ["consequence", "Operational consequence", 20,
    "What turns on the record, 0 to 12, plus whether it carries a deadline, 0 to 8. 12 when it decides whether money comes back or who bears a loss: a reason code that says do not retry, a Core record whose money_moves is true, or a facet among " + [...V_DECIDES].join(", ") + ". 8 when it sets a limit, a cut-off or a choice point: a reason code that allows a retry under conditions, or a facet among " + [...V_LIMITS].join(", ") + ". 4 otherwise (participants, messages, or no facet). A Core record states its deadline, its threshold, who bears the loss and who is eligible as typed parameters, and those are read too: liability_holder scores 12, and time_window, limit or eligibility score 8. Then 8 when a deadline on the record is anchored to a day or a date, 4 when it is measured in seconds, minutes or hours, and 0 when the record carries no deadline."],
  ["frequency", "Likely frequency", 18,
    "Two proxies, because the corpus holds no usage data. 0 to 12 for graded practitioner questions: 12 when three or more questions in a graded competency bank name this uid in answered_by, 8 for two, 4 for one. 0 to 6 for inbound links: 6 when six or more other records point at this uid, 4 for three to five, 2 for one or two, counting related on published records and used_by on Core records."],
  ["draft", "Draft status", 16,
    "16 when effective_status is draft, which covers both a record nobody has checked and a corroboration that has gone stale. 0 when it is corroborated. A verified or superseded record is not in the queue at all."],
  ["evidence", "Evidence strength", 14,
    "From source_class, the strongest class among the record's own corroboration: 10 when nothing has checked it, 8 secondary, 4 public_primary, 0 authoritative_primary. Plus 4 when currency.primary_not_public is true, meaning the governing authority's own text was not the source."],
  ["staleness", "Staleness", 10,
    "The age of the newest checked_on among the record's corroboration, against the corpus snapshot: 10 when the check has already gone stale under the 24 month rule, 6 at 18 months or older, 3 at 12 months or older, 0 when newer or when nothing has been checked (which evidence strength already scores at its maximum)."],
  ["conflict", "Conflicting sources", 10,
    "From the source-conflict register, on the uids each conflict names: 10 unresolved, 5 resolved, 3 superseded, the highest where several name the record. A resolved conflict still scores, because what closed it was a reading of public sources, not the authority's own text."],
  ["compliance", "Compliance or consumer protection", 7,
    "The highest that applies. 7 for the consumer-law facet, or a reason code requiring a written statement of unauthorized debit. 5 for a reason code that feeds a return-rate threshold, sits in the consumer-dispute group, or whose applies_to names a consumer. 3 for a reason code in the authorization group, a Core Mandate, or a facet among " + [...V_CONSUMER].join(", ") + "."],
  ["unclear", "Unclear deadline or retry guidance", 5,
    "3 when the record's deadline carries one of the corpus's own uncertainty markers ([Inference], [Unverified], [Speculation]) or says no deadline is stated or published, or when a reason code carries no return window at all. Plus 2 when a reason code's retry rule carries one of those markers. A rail fact or a Core record has no retry rule and scores 0 on that half."],
];

// What the ranking deliberately does not use, because the corpus cannot support it. Published on
// the page and in verify.json, so a reader is never left to assume a factor is in there.
const V_ABSENT = [
  { factor: "Real usage", why: "Orca holds no request counts, page views, search logs or reader reports, and the published site collects none. Nothing here knows which code a practitioner actually hit last week. Likely frequency is two proxies instead, and they are named." },
  { factor: "Volume on the rail", why: "No rail publishes how often each reason code is used, and the corpus stores no volume field. A code that fires ten thousand times a day and one that fires twice a year score the same." },
  { factor: "Money at stake", why: "No record carries an amount, a limit in currency, or a loss figure. Consequence is read from what the record instructs and whether it names a deadline, not from what it could cost." },
  { factor: "How hard it is to verify", why: "Whether the governing text is reachable is recorded per rail in the rail brief, not per record, so the queue cannot say that the top record needs a licence nobody holds. Several rails are on that held list; read the brief before starting." },
  { factor: "Who asked", why: "The graded competency bank records an asker type per question, but only one rail has a bank, so weighting by asker would rank one rail above the rest for a reason that is about coverage of the bank, not about the record." },
  { factor: "Age of the rule", why: "currency.effective_since is free text and on many records says the edition read gives no date, so the queue does not treat an old rule as safer or a new one as riskier." },
];

// PS-9: the rail comparison view. Declared here with the other figures the self-test needs,
// because --self-test runs before the rest of this file has evaluated.
// The row headings: the facet, a plain label, and the question in general terms. Each cell also
// prints the record's own name, which is the same question phrased for that rail, so the general
// wording below is a heading and never stands in for a rail's answer. The twelve facets and their
// order are the schema's enum (FACETS); this list is checked against it at build time.
const FACET_QUESTION = [
  ["finality", "Finality", "When is a payment final, and can it be undone?"],
  ["settlement", "Settlement", "How and when does the money settle between institutions?"],
  ["hours", "Hours", "When does the rail run, and what are its cut-offs?"],
  ["limits", "Limits", "What limits apply to a payment, and who sets them?"],
  ["return", "Return", "How does a payment come back, and on what deadline?"],
  ["recall", "Recall", "Can the sender ask for a payment back, and who decides?"],
  ["refund", "Refund", "Can the payer get the money back, and on what right?"],
  ["liability", "Liability", "Who bears a loss when something goes wrong?"],
  ["consumer-law", "Consumer law", "What does the law give a consumer here, beyond the rulebook?"],
  ["messages", "Messages", "What messages carry the payment and the answers to it?"],
  ["participants", "Participants", "Who may take part, and in what role?"],
  ["decision-points", "Human decision points", "Where does a rule leave the decision to a bank or a person?"],
];
// The four rails the page opens on, and the order the rest fill in behind them when one of these
// has no profile. A default is never a recommendation; it is a starting point a reader replaces.
const COMPARE_DEFAULT = ["us-ach", "pix", "rtp", "sepa-sct-inst"];

// ---------- Product views (an unpublished project note; decided 2026-09-22, an unpublished planning log) ----------
// A product built on a rail (Pix Automatico, PayTo) is not a rail and gets no directory; its
// records live in the rail's core/ folder, and the build derives a view from them. What counts as
// a product is the definition and the anchor test below, applied to links the records already
// carry. The floor is a page threshold and no part of the definition: a product below it is still a
// product, listed on the rail page as one with too few records to render. Declared here with the
// other figures the self-test needs, because --self-test runs before the rest of this file.
const PRODUCT_FLOOR = 5;
const PRODUCT_TEXT = {
  definition: "A product is a named way of using a rail that a customer or a business sets up or enters separately from the rail's ordinary payment, and that has at least one object of its own the ordinary payment lacks: an authorisation that outlives one payment, a lifecycle that runs before or beside the payment, or a code set of its own. Its money still moves as the rail moves it, under the rail's own authority.",
  anchor: "A TransactionType is a product when it has an anchor of its own: a Mandate whose only authorises link is that type; or two or more LifecycleStates whose governed_by links all land on Rules that apply to that type alone, or on its own Mandate and that Mandate's Rules; or a CodeSet whose see_also links all land there.",
  sec_code: "A TransactionType that carries a sec_code is the rail's own entry class, whatever authorisation rules it has, and is never a product.",
  floor: `The floor of ${PRODUCT_FLOOR} Rules is a page threshold and no part of the definition: below it a derived page tells a reader nothing they can use. A product with fewer Rules is still a product; it is listed as one with too few records held to render a page.`,
  members: "A product's records are the Rules that apply to its TransactionType, the Rules reached through its own Mandate (governed_by, revoked_via, evidenced_by), its own Mandates, LifecycleStates and CodeSets, any ReasonCode that applies to it, and the Roles those bind or name. A record whose links also land outside the product is shared with the rail and is shown as inherited, never as the product's own.",
  own: "Nothing on a product view is written by the build beyond labels and counts. Every sentence is a record's own, and the view carries no status, confidence or corroboration of its own: those belong to the records, and each is shown with its own.",
};
const PRODUCT_INHERITED = "No rule specific to this product is held for this question. The rail's own answer is linked; whether it applies to this product unchanged is not asserted.";
const PRODUCT_INHERITED_NONE = "No rule specific to this product is held for this question, and the rail holds no record for it either. That is a gap in Orca, not a statement that no rule exists.";
const PRODUCT_THIN = "too few records held to render a page";
const P_APPLIES = new Set(["applies_to"]), P_AUTH = new Set(["authorises"]), P_GOV = new Set(["governed_by"]), P_SEE = new Set(["see_also"]);
const P_MANDATE_RULES = new Set(["governed_by", "revoked_via", "evidenced_by"]);
const P_RANK = { authoritative_primary: 0, public_primary: 1, secondary: 2 };
// A corroboration carried over by the 2026-09 Orca Core migration (scripts/migrate.mjs writes its note as
// "Carried over by the 2026-09 Orca Core migration from <uid>, whose check ..."). No agent re-read the
// source for the record it was split into, so every page says so (architecture review F1). This is the
// one pattern the build reads it by; carryCheck refuses the build if it matches no Core corroboration
// note, so a reworded note cannot quietly drop the caveat. Declared here because --self-test runs
// before the rest of this file has evaluated.
const CARRIED_NOTE = /^Carried over by the \d{4}-\d{2} Orca Core migration\b/;
const isCarried = k => !!k && typeof k.notes === "string" && CARRIED_NOTE.test(k.notes);
const PRODUCT_CANDIDATE = "no authorisation, lifecycle or code set of its own, so a transaction type and not a product";
// A uid of the shape <rail>:<facet>, as a fact's own prose writes one.
const FACET_UID = /\b[a-z0-9][a-z0-9-]*:[a-z][a-z-]{2,23}\b/g;
// The text of a fact that talks about time. Read by the PS-4 queue to band a deadline and by the
// PS-9 page to warn that two rails are not measuring the same thing, so the two cannot drift.
const factTimeTexts = f => [String(f.statement || ""), ...(f.details || []).map(d => String(d.value))];
// A deferral is the record saying so in its own words: its statement or its caveat names another
// rail's record for this same facet, by uid, and that uid is in its related list. Both halves are
// written in the record, so nothing here is read out of prose by guesswork, and a record that
// merely links a neighbouring rail (which many do) is not turned into a deferral.
function deferralsOf(f, factUids) {
  const named = new Set(`${f.statement || ""} ${f.caveat || ""}`.match(FACET_UID) || []);
  return (f.related || []).filter(u => named.has(u) && factUids.has(u) && u !== f.uid
    && u.slice(0, u.indexOf(":")) !== f.rail && u.slice(u.indexOf(":") + 1) === f.facet);
}

const esc = s => String(s).replace(/[&<>"]/g, c => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;" }[c]));

// The self-test reads the schemas above and calls checkPublished, so it runs after both.
if (process.argv.includes("--self-test")) { const a = await selfTest(); const b = scriptsSelfTest(); const c = historySelfTest(); const d = workbenchSelfTest(); const e = compareSelfTest(); const g = productSelfTest(); const h = reachSelfTest(); const i = upcomingSelfTest(); const f = refreshSiteSelfTest(); process.exit(a || b || c || d || e || g || h || i || f); }

// Validates a value against the subset of JSON Schema the record schema uses:
// type, const, enum, pattern, required, properties, additionalProperties, items, minItems.
// A rail's name often already says what its list is ("Pix Payment Rejects"); adding the list label again
// would read "Pix Payment Rejects Reject Reasons". Append the label only when the name does not already carry it.
function pageTitle(name, label) {
  const stems = t => t.toLowerCase().split(/[^a-z]+/).filter(w => w.length >= 5).map(w => w.slice(0, 5));
  const inName = new Set(stems(name));
  return stems(label).some(w => inName.has(w)) ? name : `${name} ${label}`;
}

// The Core schema shares its pieces through $ref ("#/$defs/<name>") and gives a Rule parameter
// two allowed shapes through anyOf. The older record schemas use neither, so they validate as before.
function deref(s) { while (s && s.$ref) s = CORE.$defs[s.$ref.replace("#/$defs/", "")]; return s; }
function validate(v, s, path, out) {
  s = deref(s);
  if (s.anyOf) {
    const tries = s.anyOf.map(b => { const o = []; validate(v, b, path, o); return o; });
    if (tries.every(o => o.length)) out.push(`${path}: fits none of the allowed shapes (${tries.map(o => o[0]).join("; or ")})`);
    return;
  }
  const typeOf = x => x === null ? "null" : Array.isArray(x) ? "array" : typeof x;
  if (s.type) {
    const types = [].concat(s.type);
    if (!types.includes(typeOf(v))) { out.push(`${path}: expected ${types.join(" or ")}, got ${typeOf(v)}`); return; }
  }
  if ("const" in s && v !== s.const) out.push(`${path}: must be ${JSON.stringify(s.const)}, got ${JSON.stringify(v)}`);
  if (s.enum && !s.enum.includes(v)) out.push(`${path}: ${JSON.stringify(v)} not in ${s.enum.join(", ")}`);
  if (s.pattern && typeof v === "string" && !new RegExp(s.pattern).test(v)) out.push(`${path}: ${JSON.stringify(v)} does not match ${s.pattern}`);
  if (typeOf(v) === "object") {
    for (const k of s.required || []) if (!(k in v)) out.push(`${path}: missing ${k}`);
    for (const [k, x] of Object.entries(v)) {
      if (s.properties && k in s.properties) validate(x, s.properties[k], `${path}.${k}`, out);
      else if (s.additionalProperties === false) out.push(`${path}: unknown key ${k}`);
    }
  }
  if (typeOf(v) === "array") {
    if (s.minItems && v.length < s.minItems) out.push(`${path}: needs at least ${s.minItems} item(s)`);
    if (s.items) v.forEach((x, i) => validate(x, s.items, `${path}[${i}]`, out));
  }
}

// Required fields carry content (FR-1). A null is fine where the schema allows null
// (last_verified, verified_by, superseded_by, caveat); a required string that is blank is not,
// because the record then publishes an empty answer where a reader expects one. Required lists
// are not forced to hold items: related and counts_toward are legitimately empty.
function checkRequiredContent(v, s, path, out) {
  s = deref(s);
  if (s.anyOf) { const fit = s.anyOf.find(b => { const o = []; validate(v, b, path, o); return !o.length; }); if (fit) checkRequiredContent(v, fit, path, out); return; }
  if (v === null || typeof v !== "object") return;
  if (Array.isArray(v)) { if (s.items) v.forEach((x, i) => checkRequiredContent(x, s.items, `${path}[${i}]`, out)); return; }
  for (const k of s.required || []) {
    const ps = s.properties?.[k];
    if (!ps) continue;
    const types = ps.type ? [].concat(ps.type) : [];
    if (v[k] === null && !types.includes("null")) out.push(`${path}.${k}: required field is null`);
    else if (typeof v[k] === "string" && !v[k].trim()) out.push(`${path}.${k}: required field is empty`);
  }
  for (const [k, x] of Object.entries(v)) if (s.properties?.[k]) checkRequiredContent(x, s.properties[k], `${path}.${k}`, out);
}

// No HTML in record data (FR-1). Records are data, read by agents and by a page that escapes
// what it renders; a tag in a field is markup that does not survive either reading.
const TAG = /<\/?[A-Za-z][^>]*>/;
function checkNoHtml(v, path, out) {
  if (typeof v === "string") { if (TAG.test(v)) out.push(`${path}: contains an HTML tag (${v.match(TAG)[0]}); records hold text, not markup`); return; }
  if (Array.isArray(v)) { v.forEach((x, i) => checkNoHtml(x, `${path}[${i}]`, out)); return; }
  if (v && typeof v === "object") for (const [k, x] of Object.entries(v)) checkNoHtml(x, `${path}.${k}`, out);
}

// Every record must stand alone (FR-1, docs/validator.md). A phrase that points outside the
// record, at a session, a run, or another document's position, does not survive being read on
// its own. The list is exact phrasing, not the bare words, so "earlier of" and "above the
// threshold" stay legitimate.
const BANNED_PHRASES = ["this session", "this run", "see open-checks", "see open checks", "as noted above", "confirmed earlier"];
function checkBannedPhrases(v, path, uid, out) {
  if (typeof v === "string") {
    const low = v.toLowerCase();
    for (const p of BANNED_PHRASES) if (low.includes(p)) out.push(`${uid} ${path}: contains out-of-record phrase "${p}"`);
    // A corroboration note says what the source confirms in Orca's words; a quotation mark means source text was pasted in (rule 3).
    // A Core relation note is held to the same rule.
    if (/\.(corroboration\[\d+\]\.notes|relations\[\d+\]\.note)$/.test(path) &&/["\u201c\u201d]/.test(v)) out.push(`${uid} ${path}: quotes its source; say what the source confirms in your own words (rule 3)`);
    return;
  }
  if (Array.isArray(v)) { v.forEach((x, i) => checkBannedPhrases(x, `${path}[${i}]`, uid, out)); return; }
  if (v && typeof v === "object") for (const [k, x] of Object.entries(v)) checkBannedPhrases(x, `${path}.${k}`, uid, out);
}

// meta.json keys. Required: rail, name, governing_authority, snapshot.
// Optional: rates, record_label, brief (path to docs/rails/<file>.md; several rails may share one), watch, known_gaps.
const META_REQUIRED = { rail: "string", name: "string", governing_authority: "string", snapshot: "string" };
const META_OPTIONAL = { rates: "object", record_label: "string", brief: "string", watch: "object", known_gaps: "array" };
function checkMeta(meta, rail, out) {
  const typeOf = x => x === null ? "null" : Array.isArray(x) ? "array" : typeof x;
  const where = `${rail}/meta.json`;
  for (const [k, t] of Object.entries(META_REQUIRED)) {
    if (!(k in meta)) out.push(`${where}: missing required key ${k}`);
    else if (typeOf(meta[k]) !== t) out.push(`${where}: ${k} must be a ${t}`);
  }
  for (const [k, v] of Object.entries(meta)) {
    if (k in META_REQUIRED) continue;
    if (!(k in META_OPTIONAL)) out.push(`${where}: unknown key ${k}`);
    else if (typeOf(v) !== META_OPTIONAL[k]) out.push(`${where}: ${k} must be a ${META_OPTIONAL[k]}`);
  }
  if (typeof meta.snapshot === "string" && !/^\d{4}-\d{2}-\d{2}$/.test(meta.snapshot)) out.push(`${where}: snapshot must be YYYY-MM-DD`);
  if (typeof meta.brief === "string") {
    if (!/^docs\/rails\/[^/]+\.md$/.test(meta.brief)) out.push(`${where}: brief must be a path like docs/rails/<file>.md`);
    else if (!existsSync(meta.brief)) out.push(`${where}: brief ${meta.brief} does not exist`);
  }
  // A known gap names content not yet sourced. Counts and trust tiers come from the records and
  // the build computes them, so a gap that states one goes stale the day the validator runs.
  if (Array.isArray(meta.known_gaps)) meta.known_gaps.forEach((g, i) => {
    const m = String(g).match(GAP_STATUS);
    if (m) out.push(`${where}: known_gaps[${i}] mentions "${m[0]}"; state only what content is missing, never a validation status or count, which the build computes`);
  });
}
const GAP_STATUS = /\b(drafts?|corroborat\w*|verified|verification|validator|validated|superseded)\b/i;

// Source classes, strongest first. "secondary or better" means one of these three.
const SOURCE_CLASSES = ["authoritative_primary", "public_primary", "secondary"];
function hostOf(url) {
  try { return new URL(url).host.toLowerCase().replace(/^www\./, ""); } catch { return null; }
}

// currency.corroboration is a list of sources (multi-source rule, approved 2026-09-17).
// Every source needs a real URL, a date and a checker; no URL appears twice; a corroborated
// record needs at least one source. Where currency.primary_not_public is set, the governing
// authority does not publish the spec, so the claim rests on independent published sources:
// at least 2 on different hosts before it may be corroborated, each secondary or better,
// and never high confidence.
function checkSources(r, file, out) {
  const sources = Array.isArray(r.currency?.corroboration) ? r.currency.corroboration : [];
  const hosts = new Set();
  const seen = new Set();
  for (const [i, c] of sources.entries()) {
    const where = `${file}: corroboration[${i}]`;
    if (!/^https?:\/\//.test(c.source_url || "")) out.push(`${where} needs a real source_url`);
    else if (urlProblem(c.source_url)) out.push(`${where}: source_url ${JSON.stringify(c.source_url)} is malformed (${urlProblem(c.source_url)})`);
    else {
      if (seen.has(c.source_url)) out.push(`${where} repeats source_url ${c.source_url}; each source is listed once`);
      seen.add(c.source_url);
      const h = hostOf(c.source_url);
      if (h) hosts.add(h);
    }
    if (!c.checked_on || !c.checked_by) out.push(`${where} needs checked_on and checked_by`);
    else if (!isIsoDate(c.checked_on)) out.push(`${where}: checked_on ${JSON.stringify(c.checked_on)} is not a real date`);
    if (!SOURCE_CLASSES.includes(c.source_class)) out.push(`${where}: source_class ${JSON.stringify(c.source_class)} is weaker than secondary`);
  }
  if (r.currency?.status === "corroborated" && !sources.length) out.push(`${file}: corroborated without a corroboration source`);
  if (r.currency?.primary_not_public === true) {
    if (r.basis?.confidence === "high") out.push(`${file}: currency.primary_not_public is set, so confidence must not be high`);
    if (r.currency.status === "corroborated") {
      if (sources.length < 2) out.push(`${file}: currency.primary_not_public is set, so a corroborated record needs at least 2 sources, got ${sources.length}`);
      else if (hosts.size < 2) out.push(`${file}: currency.primary_not_public is set, so its sources must come from at least 2 different hosts, got ${[...hosts].join(", ") || "none"}`);
    }
  }
}

// ---------- PS-12: corpus health checks (the maintainer approved PS-12, 2026-09-19) ----------
// What a reader would take for a broken citation, a contradiction or an impossible date. Each is
// refused, per record, where the record is checked; the counts that the pages, corpus.json and
// llms.txt publish are compared after they are written (checkPublished, below).
// A URL is well formed when it parses, is http(s), has a dotted host and holds no whitespace.
function urlProblem(u) {
  if (typeof u !== "string") return "not text";
  if (/\s/.test(u)) return "contains whitespace";
  let x;
  try { x = new URL(u); } catch { return "does not parse as a URL"; }
  if (!/^https?:$/.test(x.protocol)) return "not http or https";
  if (!x.hostname.includes(".") || /^\.|\.$/.test(x.hostname)) return `host ${JSON.stringify(x.hostname)} is not a domain`;
  return null;
}
// Every URL written anywhere in a record (a basis, a caveat, an edition line) must be well formed too.
function checkTextUrls(v, path, file, out) {
  if (typeof v === "string") {
    for (const m of v.matchAll(/\bhttps?:\/\/[^\s)\]]*/g)) {
      const u = m[0].replace(/[.,;:]+$/, "");
      const p = urlProblem(u);
      if (p) out.push(`${file} ${path}: URL ${JSON.stringify(u)} is malformed (${p})`);
    }
    if (/\bhttps?:\/(?!\/)|\bhttps?\/\/|\bhttps?:\/\/\s/.test(v)) out.push(`${file} ${path}: holds a broken URL scheme (${v.match(/\bhttps?:?\/\/?\s?/)[0].trim()}...)`);
    return;
  }
  if (Array.isArray(v)) { v.forEach((x, i) => checkTextUrls(x, `${path}[${i}]`, file, out)); return; }
  // corroboration source_url has its own check in checkSources.
  if (v && typeof v === "object") for (const [k, x] of Object.entries(v)) if (k !== "source_url") checkTextUrls(x, `${path}.${k}`, file, out);
}
// Retry: only an unambiguous contradiction is refused. The guidance opening with the opposite
// answer ("No." under allowed true, "Yes" under allowed false), or a summary or action that
// opens with a bare instruction to retry, or never to retry, against the flag.
const RETRY_NO = /^(no[.,;:]|never\b|do not retry\b|don't retry\b|retry is not allowed\b|retry not allowed\b|not allowed\b|no retry\b)/i;
const RETRY_YES = /^(yes\b|retry (is )?allowed\b|allowed\b)/i;
function checkRetry(r, file, out) {
  if (!r.retry || typeof r.retry.allowed !== "boolean") return;
  const guidance = String(r.retry.guidance ?? "").trim();
  const field = "retry.guidance";
  if (r.retry.allowed && RETRY_NO.test(guidance)) out.push(`${file}: retry.allowed is true, but ${field} opens with "${guidance.match(RETRY_NO)[0]}"; the flag and the guidance must say the same thing`);
  if (!r.retry.allowed && RETRY_YES.test(guidance)) out.push(`${file}: retry.allowed is false, but ${field} opens with "${guidance.match(RETRY_YES)[0]}"; the flag and the guidance must say the same thing`);
  const lines = [["summary", r.summary], ...(Array.isArray(r.actions) ? r.actions.map((a, i) => [`actions[${i}]`, a]) : [])];
  for (const [p, l] of lines) {
    if (typeof l !== "string") continue;
    if (r.retry.allowed && /^(do not|don't|never) retry\b/i.test(l.trim())) out.push(`${file}: retry.allowed is true, but ${p} says not to retry`);
    if (!r.retry.allowed && /^retry\b/i.test(l.trim())) out.push(`${file}: retry.allowed is false, but ${p} tells the reader to retry`);
  }
}
// Deadlines and dates. A typed window is a positive whole count; a time of day is a real time and a
// list of them runs forward; a window's text that names the same unit with another number
// contradicts its count. No period ends before it starts: effective_to after effective_since, on a
// record and on a link, and a dated id's end date after the date that meaning took effect.
const UNIT_WORDS = { banking_day: "banking days?", calendar_day: "calendar days?", business_day: "business days?", hour: "hours?" };
function checkDates(r, file, out) {
  const cur = r.currency || {};
  const since = cur.effective_since;
  if (isIsoDate(since || "") && typeof cur.effective_to === "string" && isIsoDate(cur.effective_to) && cur.effective_to <= since) out.push(`${file}: currency.effective_to ${cur.effective_to} is not after effective_since ${since}`);
  const dated = /@(\d{4}-\d{2}-\d{2})$/.exec(r.id || "");
  if (dated && isIsoDate(since || "") && dated[1] <= since) out.push(`${file}: dated id ends on ${dated[1]}, which is not after its effective_since ${since}`);
  for (const [i, l] of (Array.isArray(r.relations) ? r.relations : []).entries()) {
    if (l && isIsoDate(l.effective_since || "") && typeof l.effective_to === "string" && l.effective_to <= l.effective_since) out.push(`${file}: relations[${i}] effective_to ${l.effective_to} is not after effective_since ${l.effective_since}`);
  }
  const tw = r.parameters?.time_window;
  if (tw && typeof tw === "object") {
    const at = `${file}: parameters.time_window`;
    if ("count" in tw && (typeof tw.count !== "number" || !Number.isInteger(tw.count) || tw.count <= 0)) out.push(`${at}.count ${JSON.stringify(tw.count)} is not a positive whole number; a window has a length`);
    else if ("count" in tw && UNIT_WORDS[tw.unit] && typeof tw.text === "string") {
      const m = new RegExp(`\\b(\\d+) ${UNIT_WORDS[tw.unit]}\\b`, "i").exec(tw.text);
      if (m && Number(m[1]) !== tw.count) out.push(`${at}: text says ${m[0]} but count is ${tw.count}`);
    }
    if (Array.isArray(tw.times)) {
      const bad = tw.times.filter(t => typeof t === "string" && /^\d{2}:\d{2}$/.test(t) && (Number(t.slice(0, 2)) > 23 || Number(t.slice(3)) > 59));
      if (bad.length) out.push(`${at}.times ${bad.join(", ")} is not a time of day`);
      else if (tw.times.some((t, i) => i && t <= tw.times[i - 1])) out.push(`${at}.times ${tw.times.join(", ")} must run forward, each once`);
    }
  }
}
// Trust labels match the evidence. (corroborated needs a source and verified needs last_verified and
// verified_by: checked in checkSources and checkSet.) Only verify.mjs writes last_verified and
// verified_by, so a record that is not verified and carries either claims a check its status denies.
function checkTrust(r, file, out) {
  const cur = r.currency || {};
  if (cur.status && cur.status !== "verified" && cur.status !== "superseded" && (cur.last_verified || cur.verified_by)) out.push(`${file}: status ${cur.status} but last_verified or verified_by is set; only a verified record carries them`);
  if (typeof cur.last_verified === "string" && !isIsoDate(cur.last_verified)) out.push(`${file}: last_verified ${JSON.stringify(cur.last_verified)} is not a real date`);
}

// D4 (the maintainer, 2026-09-26, an unpublished project note F10): a draft is unchecked by
// anyone, so its basis.confidence may not read high on general knowledge alone. There are two
// ways a draft earns high. A Core record whose own class the relation table lets cite a source
// (sourced_from, the relation the schema uses for a Rule's source) may, when one of those links
// names a RuleSource whose source_class is authoritative_primary and the record's own
// basis.sources text names the section, article, paragraph, clause or rule number it read there.
// A ReasonCode and a rail fact carry no sourced_from of their own (the relation table has no row
// for either), so they never qualify this way. The other way is a RuleSource itself: its confidence is not a claim resting on a
// source, it is Orca's confidence in what document this is, so a RuleSource whose own
// source_class is authoritative_primary is exempt outright (the maintainer, 2026-09-28); one whose
// source_class is public_primary or secondary is not. basis is read defensively: a record whose
// basis is not an object (the schema already refuses that shape elsewhere) never reads as high
// here.
// A pinpoint, not a mention: a section sign and a digit, or one of section, article, art., paragraph,
// para., clause, rule, regla, chapter, capitulo, regulation, reg., sec., s. (only as "s." before a
// number) or part followed closely (only "no." or a sign, or one "of the Name" or "del Name", between)
// by a number of the shape a rulebook uses for one: 3.13, 1.1.1.5, 25a, 78-N, 13, or an upper case Roman
// numeral that is a real numeral from I to XXXIX, such as XVI (so "Rule CIVIL" and "the rules LLC" cite
// nothing). A bare four-digit year is not a section, so "the Rules, 2024 edition" and "Operating Rules
// 2024" cite none. Neither is a quantity: a number followed by a unit of time or count ("rule 12
// months", "rules 2 banking days") is a period, not a pinpoint. (Architecture review F1, the maintainer,
// 2026-09-28: the earlier test accepted any digit within 40 characters of words like "rules"; the
// reviewers then found it admitting "rule 12 months" and refusing "Regulation 17.4".)
// The pieces are built inside the function: the self-test runs before this part of the file has
// been evaluated, so a module-level const here would still be unset when it first calls this.
function citesSection(text) {
  if (typeof text !== "string") return false;
  if (/§\s*\d/.test(text)) return true;
  const key = "(?:sections?|articles?|arts?\\.?|paragraphs?|paras?\\.?|pars?\\.?|clauses?|rules?|reglas?|chapters?|cap[i\\u00ed]tulos?|regulations?|regs?\\.?|secs?\\.?|(?<!['\\u2019])s\\.(?=\\s*\\d)|parts?)";
  const num = "(?<n>\\d+(?:\\.\\d+)+[a-z]?|\\d{1,4}(?:-?[a-z]{1,2})?(?![\\w])|[IVXLC]{2,6}\\b|[VX]\\b)";
  const re = new RegExp(`\\b${key}(?:\\s+(?:del|de la|de los|de|of the|of)\\s+[\\p{L}.]+)?\\s*(?:no\\.?|n\\.?\\u00ba?|#)?\\s*${num}`, "giu");
  const quantity = /^\s*-?\s*(?:(?:business|banking|calendar|working)\s+)?(?:days?|hours?|minutes?|months?|years?|weeks?)\b/i;
  for (const m of text.matchAll(re)) {
    const n = m.groups.n;
    if (/^[ivxlc]+$/i.test(n) && (n !== n.toUpperCase() || !/^(?:X{0,3}(?:IX|IV|V?I{0,3}))$/.test(n))) continue;
    if (/^(19|20)\d\d(?:-?[a-z]{1,2})?$/.test(n)) continue;
    if (quantity.test(text.slice(m.index + m[0].length))) continue;
    return true;
  }
  return false;
}
function checkConfidence(r, file, sourcedFromAuthoritative, out) {
  const conf = (r.basis && typeof r.basis === "object") ? r.basis.confidence : null;
  if ((r.currency || {}).status !== "draft" || conf !== "high") return;
  const exempt = r.class === "RuleSource"
    ? r.source_class === "authoritative_primary"
    : sourcedFromAuthoritative && citesSection(r.basis.sources);
  if (!exempt) out.push(`${file}: ${r.uid} is a draft at confidence high; set it to medium until a validator corroborates it against an authoritative source`);
}
// The published files must agree with each other. Reads what the build wrote (read(path) returns a
// file's text, or null), recounts corpus.json, and compares every count and title a reader sees:
// each rail page's embedded records and its lede, the rail index, llms.txt, and conflicts.json.
// Returns the disagreements; the build refuses on any. The self-test calls it on tampered copies.
// banks: the graded competency banks (checkCompetency's return), whose coverage the PS-7 dashboard
// publishes and nothing else does.
function checkPublished(read, banks = []) {
  const out = [];
  const corpus = JSON.parse(read("corpus.json"));
  const T = ["draft", "corroborated", "verified", "superseded"];
  const tally = recs => T.map(t => recs.filter(r => r.currency.status === t).length);
  const same = (a, b) => JSON.stringify(a) === JSON.stringify(b);
  const say = (what, a, b) => `${what}: ${a.join(", ")}, but corpus.json holds ${b.join(", ")}`;
  const rails = corpus.rails.map(m => m.rail);
  // Every source document core.json publishes carries its own class; a null here once showed as
  // "null" on every citation that read its class from core.json.
  const coreText = read("core.json");
  const coreJson = coreText ? JSON.parse(coreText) : null;
  if (coreText) {
    const nullSrc = [];
    const walk = o => { if (Array.isArray(o)) o.forEach(walk); else if (o && typeof o === "object") { if (o.class === "RuleSource" && !o.source_class) nullSrc.push(o.uid); Object.values(o).forEach(walk); } };
    walk(coreJson);
    if (nullSrc.length) out.push(`dist/core.json: ${nullSrc.length} source document(s) published with no source_class, first ${nullSrc[0]}`);
  }
  // Decision (b): pre_rules_check is derived from each record's own corroboration list, never written by
  // hand. Recomputed here on every published record, and core.json's copy of a projected entry or rail
  // fact must say what corpus.json says. The rail pages and the per-record files are held to corpus.json below.
  {
    const wrong = [];
    for (const r of [...corpus.entries, ...corpus.facts]) if (r.pre_rules_check !== preRulesCheck(r.currency)) wrong.push(`corpus.json ${r.uid}`);
    if (coreJson) {
      const pub = new Map([...corpus.entries, ...corpus.facts].map(r => [r.uid, r.pre_rules_check]));
      for (const r of coreJson.records || []) {
        if (!r.currency || typeof r.currency !== "object") continue;
        if (r.pre_rules_check !== preRulesCheck(r.currency)) wrong.push(`core.json ${r.uid}`);
        else if (pub.has(r.uid) && pub.get(r.uid) !== r.pre_rules_check) wrong.push(`core.json ${r.uid} (corpus.json says ${pub.get(r.uid)})`);
      }
    }
    if (wrong.length) out.push(`pre_rules_check: ${wrong.length} published record(s) carry a value their own corroboration does not give (checks before ${PRE_RULES_CUTOFF}), the first being ${wrong[0]}`);
  }
  const per = new Map(rails.map(r => [r, { entries: corpus.entries.filter(e => e.rail === r), facts: corpus.facts.filter(f => f.rail === r) }]));
  const titles = new Map();
  const title = (html, file) => {
    const t = (/<title>([^<]*)<\/title>/.exec(html || "") || [])[1];
    if (!t || !t.trim()) { out.push(`dist/${file}: has no page title`); return; }
    if (titles.has(t)) out.push(`dist/${file}: page title ${JSON.stringify(t)} is also the title of dist/${titles.get(t)}; every page needs its own`);
    else titles.set(t, file);
  };
  const index = read("index.html");
  title(index, "index.html");
  for (const f of ["data.html", "verify.html"]) { const p = read(f); if (p != null) title(p, f); }
  const productCount = new Map();
  { const pj = read("products.json"); if (pj != null) for (const p of JSON.parse(pj).products || []) productCount.set(p.rail, (productCount.get(p.rail) || 0) + 1); }
  for (const rail of rails) {
    const file = `${rail}/index.html`;
    const html = read(file);
    if (html == null) { out.push(`dist/${file}: missing, but corpus.json lists rail ${rail}`); continue; }
    title(html, file);
    const { entries, facts } = per.get(rail);
    const m = /<script type="application\/json" id="orca-corpus">([\s\S]*?)<\/script>/.exec(html);
    if (!m) { out.push(`dist/${file}: has no embedded records (script#orca-corpus)`); continue; }
    const page = JSON.parse(m[1]);
    const key = r => `${r.uid} ${r.currency.status} ${r.effective_status} ${r.pre_rules_check}`;
    if (!same(page.entries.map(key).sort(), entries.map(key).sort())) out.push(say(`dist/${file}: embeds ${page.entries.length} records`, tally(page.entries), tally(entries)));
    if (!same(page.facts.map(key).sort(), facts.map(key).sort())) out.push(say(`dist/${file}: embeds ${page.facts.length} rail facts`, tally(page.facts), tally(facts)));
    if (page.built !== corpus.built) out.push(`dist/${file}: built ${page.built}, but corpus.json was built ${corpus.built}`);
    const current = entries.filter(e => !e.id.includes("@")).length, currentFacts = facts.filter(f => !f.id.includes("@")).length;
    const lede = (/<p class="lede">([^<]*)<\/p>/.exec(html) || [])[1] || "";
    const n = /^(\d+) codes that/.exec(lede) || /in (\d+) sourced records?/.exec(lede);
    const want = current || currentFacts;
    if (want && (!n || Number(n[1]) !== want)) out.push(`dist/${file}: the lede counts ${n ? n[1] : "nothing"}, but corpus.json holds ${want} current ${current ? "codes" : "rail facts"}`);
    const all = /every debit return, all (\d+) codes/.exec(html);
    if (all && Number(all[1]) !== current) out.push(`dist/${file}: the overall rate counts ${all[1]} codes, but corpus.json holds ${current}`);
    // PS-13: a rail row now prints how much is here, how much still reads draft, and the snapshot.
    // The four-tier split it used to print is in the dashboard's per-rail panel, checked below.
    // A rail with a product view also prints how many; the count is products.json's.
    const row = new RegExp(`<a class="rail" href="${rail.replace(/[.*+?^${}()|[\]\\]/g, "\\$&")}/index.html">[\\s\\S]*?<span class="ct">(?:(\\d+) records)?(?:, )?(?:(\\d+) rail facts, )?(?:(\\d+) products?, )?(\\d+) draft · snapshot (\\d{4}-\\d{2}-\\d{2})</span>`).exec(index || "");
    if (!row) out.push(`dist/index.html: no row for rail ${rail}`);
    else {
      const got = row.slice(1, 5).map(x => x === undefined ? 0 : Number(x));
      const exp = [entries.length, facts.length, productCount.get(rail) || 0, tally(entries)[0] + tally(facts)[0]];
      if (!same(got, exp)) out.push(say(`dist/index.html: the ${rail} row counts`, got, exp));
      const snap = corpus.rails.find(r => r.rail === rail).snapshot;
      if (row[5] !== snap) out.push(`dist/index.html: the ${rail} row says snapshot ${row[5]}, but corpus.json says ${snap}`);
    }
  }
  const llms = read("llms.txt") || "";
  const head = /This snapshot holds (\d+) records across (\d+) rails: (\d+) draft, (\d+) corroborated, (\d+) verified, (\d+) superseded, plus (\d+) rail facts\./.exec(llms);
  const expHead = [corpus.entries.length, rails.length, ...tally(corpus.entries), corpus.facts.length];
  if (!head) out.push("dist/llms.txt: the opening count line is missing");
  else if (!same(head.slice(1).map(Number), expHead)) out.push(say("dist/llms.txt: the opening line counts", head.slice(1), expHead));
  {
    const pf = preRulesFigures(corpus.entries, corpus.facts, coreJson ? coreJson.records || [] : []);
    const pl = /`pre_rules_check`: true when [^\n]*?, (\d+) corroborated records in the verification queue carry it \((\d+) published records in all/.exec(llms);
    if (!pl) out.push("dist/llms.txt: does not describe pre_rules_check");
    else if (!same(pl.slice(1).map(Number), [pf.queued, pf.all])) out.push(`dist/llms.txt: says ${pl[1]} queued and ${pl[2]} published records carry pre_rules_check, but the corpus gives ${pf.queued} and ${pf.all}`);
  }
  for (const rail of rails) {
    const { entries, facts } = per.get(rail);
    const line = llms.split("\n").find(l => l.startsWith("- [") && l.includes(`](${rail}/index.html): `));
    const m = line && /(\d+) records: (\d+) draft, (\d+) corroborated, (\d+) verified, (\d+) superseded\. (\d+) rail facts(?:: (\d+) draft, (\d+) corroborated, (\d+) verified, (\d+) superseded)?\. Snapshot [^ ]+\.$/.exec(line);
    if (!m) { out.push(`dist/llms.txt: no count line for rail ${rail}`); continue; }
    const got = m.slice(1).map(x => x === undefined ? 0 : Number(x));
    const exp = [entries.length, ...tally(entries), facts.length, ...tally(facts)];
    if (!same(got, exp)) out.push(say(`dist/llms.txt: the ${rail} line counts`, got, exp));
  }
  const cf = read("conflicts.json");
  if (cf != null) {
    const k = JSON.parse(cf);
    const n = s => k.conflicts.filter(c => c.status === s).length;
    const exp = { logged: k.conflicts.length, resolved: n("resolved"), unresolved: n("unresolved"), superseded: n("superseded"), records_affected: new Set(k.conflicts.flatMap(c => c.records)).size };
    if (!same(k.counts, exp)) out.push(`dist/conflicts.json: counts ${JSON.stringify(k.counts)}, but its conflicts give ${JSON.stringify(exp)}`);
    const l = /\[conflicts\.json\]\(conflicts\.json\): the source-conflict register, (\d+) places .*?\((\d+) resolved, (\d+) unresolved, (\d+) superseded\)/.exec(llms);
    const want = [exp.logged, exp.resolved, exp.unresolved, exp.superseded];
    if (!l) out.push("dist/llms.txt: conflicts.json is published but llms.txt does not describe it");
    else if (!same(l.slice(1).map(Number), want)) out.push(`dist/llms.txt: the conflicts paragraph counts ${l.slice(1).join(", ")}, but conflicts.json holds ${want.join(", ")}`);
  }
  checkData(read, corpus, out);
  const up = checkUpcoming(read, corpus, coreJson, out);
  checkDashboard(index, corpus, cf == null ? null : JSON.parse(cf), banks, out, read("changes.json"), up);
  checkVerify(read, corpus, cf == null ? null : JSON.parse(cf), banks, out);
  return out;
}

// Change calendar, decision 1: recomputes upcoming.json and upcoming.xml from the published
// corpus.json and core.json, the way checkCompare and checkProducts recompute their own pages,
// and refuses a build where either published file disagrees with that recomputation or with
// itself. Returns the parsed upcoming.json (or null on a hard miss) so checkDashboard can check
// the index page's "Coming up" section against the same numbers.
function checkUpcoming(read, corpus, coreJson, out) {
  const jsonText = read("data/upcoming.json"), xmlText = read("data/upcoming.xml");
  if (jsonText == null) { out.push("dist/data/upcoming.json: missing, and every build publishes it"); return null; }
  if (xmlText == null) { out.push("dist/data/upcoming.xml: missing, and every build publishes it"); return null; }
  let up;
  try { up = JSON.parse(jsonText); } catch { out.push("dist/data/upcoming.json: is not valid JSON"); return null; }
  const exp = computeUpcoming(corpus.entries, corpus.facts, coreJson ? coreJson.records : null, corpus.snapshot, gitFileDate, corpus.built);
  if (exp.problems.length) { out.push(...exp.problems.map(p => `upcoming: ${p}`)); return up; }
  const keyOf = it => `${it.kind}|${it.uid}|${it.date}`;
  for (const tier of ["dated", "mentioned", "passed"]) {
    const got = new Set((up[tier] || []).map(keyOf)), want = new Set(exp[tier].map(keyOf));
    if (got.size !== (up[tier] || []).length) out.push(`dist/data/upcoming.json: ${tier} lists the same (kind, uid, date) more than once`);
    else if (got.size !== want.size || [...want].some(k => !got.has(k))) out.push(`dist/data/upcoming.json: ${tier} lists ${got.size}, but the corpus gives ${want.size}`);
    if (up.counts && up.counts[tier] !== (up[tier] || []).length) out.push(`dist/data/upcoming.json: counts.${tier} says ${up.counts?.[tier]}, but ${tier} holds ${(up[tier] || []).length}`);
  }
  // The feed: one entry per dated and mentioned item, same ids as upcoming.json would derive.
  const year = corpus.built.slice(0, 4);
  const wantIds = new Set([...exp.dated, ...exp.mentioned].map(it => `tag:orcacompass.com,${year}:orca/upcoming/${it.uid}/${it.date}`));
  const gotIds = [...xmlText.matchAll(/<entry>[\s\S]*?<id>([^<]*)<\/id>/g)].map(m => m[1]);
  if (gotIds.length !== wantIds.size || gotIds.some(id => !wantIds.has(id))) out.push(`dist/data/upcoming.xml: ${gotIds.length} entries, but upcoming.json's dated and mentioned tiers give ${wantIds.size}`);
  return up;
}

// Accuracy audit section on the data page (D2). Every figure is read out of the newest
// docs/audit-*-agent-report.md and the corpus at build time. The report is copied unchanged to
// dist/data/audit-report.md so the link works, and checkData rebuilds the section from that copy and
// corpus.json and refuses a page that disagrees. A report that cannot be parsed gives no section.
function newestAuditReport(dir = "docs") {
  if (!existsSync(dir)) return null;
  const names = readdirSync(dir).filter(n => /^audit-\d{4}-\d{2}-\d{2}-agent-report\.md$/.test(n)).sort();
  return names.length ? join(dir, names.at(-1)) : null;
}
// fileName, when given, is the report's file name: its date must be the heading's date.
function parseAuditReport(text, fileName) {
  if (typeof text !== "string") return null;
  const date = /^# Accuracy audit, (\d{4}-\d{2}-\d{2}):/m.exec(text);
  const rnd = /^\| Random draw[^|]*\| (\d+) \| (\d+) \| (\d+) \| (\d+) \| \*\*(\d+\.\d)% ± (\d+\.\d)\*\* \|/m.exec(text);
  const all = /^\| All \| (\d+) \| (\d+) \| (\d+) \| (\d+) \| (\d+\.\d)% ± (\d+\.\d) \|/m.exec(text);
  const iw = text.search(/^### Wrong \(\d+\)/m), iu = text.search(/^### Unsupported \(\d+\)/m);
  if (!date || !rnd || !all || iw < 0 || iu < iw) return null;
  const row = m => ({ n: +m[1], correct: +m[2], unsupported: +m[3], wrong: +m[4], rate: m[5], pm: m[6] });
  const random = row(rnd), every = row(all);
  const uidsIn = s => [...s.matchAll(/^\| `([^`]+)` \|/gm)].map(m => m[1]);
  const wrong = uidsIn(text.slice(iw, iu)), unsupported = uidsIn(text.slice(iu));
  const margin = r => { const p = (r.unsupported + r.wrong) / r.n; return (1.96 * Math.sqrt(p * (1 - p) / r.n) * 100).toFixed(1); };
  const sane = r => r.n > 0 && r.n === r.correct + r.unsupported + r.wrong && ((r.unsupported + r.wrong) / r.n * 100).toFixed(1) === r.rate && margin(r) === r.pm;
  if (fileName != null && !String(fileName).includes(`audit-${date[1]}-agent-report.md`)) return null;
  const uids = [...wrong, ...unsupported];
  if (!sane(random) || !sane(every) || random.n > every.n) return null;
  if (wrong.length !== every.wrong || unsupported.length !== every.unsupported || new Set(uids).size !== uids.length) return null;
  return { date: date[1], random, all: every, uids };
}
// recOf: uid -> the exported record, or undefined. A corroborated record counts as re-checked
// when one of its checks is dated on or after the audit date. The build cannot show which source
// closed the finding (the history at the audit commit is not reliably there offline), so it says
// only that.
function auditCounts(a, recOf) {
  const c = { draft: 0, kept: 0, older: 0, other: 0, missing: 0 };
  for (const uid of a.uids) {
    const r = recOf(uid);
    if (!r) c.missing++;
    else if (r.effective_status === "draft") c.draft++;
    else if (r.effective_status === "corroborated") (r.currency?.corroboration || []).some(k => String(k.checked_on) >= a.date) ? c.kept++ : c.older++;
    else c.other++;
  }
  return c;
}
function auditHtml(a, c) {
  const n = a.uids.length, pct = x => `${x.rate}%`;
  const rest = [
    c.older ? `${c.older} still corroborated on a check older than the audit` : "",
    c.other ? `${c.other} in another state` : "",
    c.missing ? `${c.missing} no longer in the corpus` : "",
  ].filter(Boolean);
  return `<section id="dt-audit" data-audit="${esc(a.date)}">
<h2>Accuracy audit</h2>
<p class="audit-label"><b>Audited by two independent AI models, not checked by a person.</b></p>
<p>Audit date: <b>${esc(a.date)}</b>. Each record was read against its own cited sources by two different AI models, and a third settled disagreements.</p>
<p id="dt-audit-rate">A random sample of <b>${a.random.n}</b> corroborated records had a problem rate of <b>${esc(pct(a.random))}</b>, plus or minus <b>${esc(a.random.pm)}</b> points (<b>${a.random.wrong}</b> wrong and <b>${a.random.unsupported}</b> unsupported). ${a.all.n > a.random.n ? `Across all <b>${a.all.n}</b> records audited, which adds ${a.all.n - a.random.n} chosen one per rail, the rate was <b>${esc(pct(a.all))}</b>.` : `The random draw was the whole audit: all <b>${a.all.n}</b> records audited.`}</p>
<p>A problem means the record was wrong, or said more than its own cited source supports, in our reading, most often a deadline or a scope word.</p>
<p id="dt-audit-fixes">Of the <b>${n}</b> records that failed, <b>${c.draft}</b> are now back at draft and <b>${c.kept}</b> stay corroborated and were re-checked on or after the audit date${rest.length ? `; ${esc(rest.join(", "))}` : ""}.</p>
<p>AI judges can be wrong in both directions, and the rubric is strict by design: a record fails if any material part is unsupported by its own cited sources, so some unsupported calls are claims a person might accept, and unsupported does not mean false. The audit does not measure whether the corpus is missing rules, and it did not look at records outside the ${a.all.n} sampled.</p>
<p>Read the <a href="data/audit-report.md">full audit report</a>.</p>
</section>`;
}
// Decision (b): the data page's statement of the pre-rules label, from preRulesFigures. withAudit: the
// audit report is published beside it (dist/data/audit-report.md), so the paragraph links it.
function preRulesSection(f, withAudit) {
  return `<section id="dt-prerules-s">
<h2>Checks made before the source rules</h2>
<p id="dt-prerules"><b>${f.queued}</b> corroborated records in the verification queue, <b>${f.codes}</b> reason codes, <b>${f.facts}</b> rail facts and <b>${f.core}</b> Core records, rest only on agent checks made before <b>${PRE_RULES_CUTOFF}</b>, the day Orca's validator rule that every material part of a claim needs a source took effect. Each carries <code>pre_rules_check: true</code> in the data and says so beside its trust badge on every page; counting the Core roles, transaction types and earlier meanings the queue leaves out, <b>${f.all}</b> published records carry it.</p>
<p>It is a label, not a demotion: no record's status moves because of it. A check made under the current rules clears it, with no other step. ${withAudit ? `An agent audit found checks of that age wrong or unsupported far more often than later ones; the <a href="data/audit-report.md">audit report</a> gives the figures.` : "An agent audit found checks of that age wrong or unsupported far more often than later ones."}</p>
</section>`;
}
// Rebuilds the section from the published copy of the report and corpus.json, and compares.
function checkAudit(read, page, corpus, out) {
  const report = read("data/audit-report.md");
  const sec = /<section id="dt-audit"[\s\S]*?<\/section>/.exec(page);
  if (report == null && !sec) return;
  if (report == null) { out.push("dist/data.html: prints an accuracy audit section, but dist/data/audit-report.md is not published"); return; }
  if (!sec) { out.push("dist/data/audit-report.md: is published, but dist/data.html prints no accuracy audit section"); return; }
  const a = parseAuditReport(report);
  if (!a) { out.push("dist/data.html: prints an accuracy audit section, but dist/data/audit-report.md cannot be parsed"); return; }
  const recs = new Map();
  const coreText = read("core.json");
  if (coreText != null) for (const r of JSON.parse(coreText).records || []) if (r.uid) recs.set(r.uid, r);
  for (const r of [...corpus.entries, ...corpus.facts]) recs.set(r.uid, r);
  if (auditHtml(a, auditCounts(a, u => recs.get(u))) !== sec[0]) out.push("dist/data.html: the accuracy audit section disagrees with dist/data/audit-report.md and the corpus");
}

// PS-14: the licence and provenance stamp on every published JSON file, the per-rail and
// per-record files under data/, and the data page that lists them. Every path here is derived
// from corpus.json, never stored, so a missing file, a record file that does not match the entry
// it came from, a count that disagrees, or a data page that names something else all refuse the
// build. read is checkPublished's reader, relative to dist/.
function checkData(read, corpus, out) {
  const same = (a, b) => JSON.stringify(a) === JSON.stringify(b);
  const lic = corpus.license;
  const PROV_KEYS = ["format_version", "built", "snapshot", "commit"];
  const provOf = o => Object.fromEntries(PROV_KEYS.map(k => [k, o[k] === undefined ? null : o[k]]));
  if (!lic || lic.spdx !== "CC-BY-4.0" || !lic.attribution) { out.push("dist/corpus.json: carries no CC-BY-4.0 licence block with an attribution string"); return; }
  if (corpus.format_version == null || corpus.snapshot == null) { out.push("dist/corpus.json: carries no format_version and snapshot"); return; }
  const want = provOf(corpus);
  const stamped = (o, f) => {
    if (!same(provOf(o), want)) out.push(`dist/${f}: is stamped ${JSON.stringify(provOf(o))}, but corpus.json is stamped ${JSON.stringify(want)}`);
    if (!same(o.license, lic)) out.push(`dist/${f}: carries a licence block that is not corpus.json's`);
  };
  for (const f of ["core.json", "conflicts.json", "changes.json", "verify.json"]) { const t = read(f); if (t != null) stamped(JSON.parse(t), f); }

  // PS-6: the change history says how many changes it publishes, and holds that many.
  const chText = read("changes.json");
  if (chText == null) out.push("dist/changes.json: missing, and every build publishes it, with a history or with the reason there is none");
  else {
    const ch = JSON.parse(chText);
    const h = ch.history || {};
    if (h.available === true) {
      if (!Array.isArray(ch.changes) || ch.changes.length !== h.published) out.push(`dist/changes.json: says it publishes ${h.published} changes but holds ${Array.isArray(ch.changes) ? ch.changes.length : "none"}`);
      for (const c of ch.changes || []) {
        const n = Object.values(c.counts || {}).reduce((a, b) => a + b, 0);
        const listed = (c.items || []).length + (c.items_omitted || 0);
        if (n !== listed) out.push(`dist/changes.json: change ${String(c.commit).slice(0, 8)} counts ${n} items but lists ${listed}`);
        if (!c.counts || !Object.keys(c.counts).length) out.push(`dist/changes.json: change ${String(c.commit).slice(0, 8)} is published with nothing substantive in it; a reformat must not be listed as a change`);
      }
      const totals = {};
      for (const c of ch.changes || []) for (const [k, v] of Object.entries(c.counts || {})) totals[k] = (totals[k] || 0) + v;
      for (const [k, v] of Object.entries(totals)) if ((ch.totals || {})[k] !== v) out.push(`dist/changes.json: totals say ${k} ${(ch.totals || {})[k]}, but its changes give ${v}`);
    } else if (h.available !== false) out.push("dist/changes.json: does not say whether a history is available");
    else if (!h.reason) out.push("dist/changes.json: says no history is available but does not say why");
    else if ((ch.changes || []).length) out.push("dist/changes.json: says no history is available but lists changes anyway");
  }

  const every = corpus.entries.length + corpus.facts.length;
  const idxText = read("data/rails.json");
  if (idxText == null) { out.push("dist/data/rails.json: missing, but corpus.json holds rails"); return; }
  const idx = JSON.parse(idxText);
  stamped(idx, "data/rails.json");
  if (idx.record_path !== "records/{rail}/{id}.json") out.push(`dist/data/rails.json: says records live at ${JSON.stringify(idx.record_path)}, but the build writes them at records/{rail}/{id}.json`);
  const expCounts = { rails: corpus.rails.length, entries: corpus.entries.length, facts: corpus.facts.length, records: every, rail_files: corpus.rails.length, record_files: every };
  if (!same(idx.counts, expCounts)) out.push(`dist/data/rails.json: counts ${JSON.stringify(idx.counts)}, but corpus.json gives ${JSON.stringify(expCounts)}`);
  if (!same(idx.rails.map(r => r.rail), corpus.rails.map(m => m.rail))) out.push(`dist/data/rails.json: names rails ${idx.rails.map(r => r.rail).join(", ")}, but corpus.json holds ${corpus.rails.map(m => m.rail).join(", ")}`);
  for (const row of idx.rails) {
    const meta = corpus.rails.find(m => m.rail === row.rail);
    if (!meta) { out.push(`dist/data/rails.json: names rail ${row.rail}, which corpus.json does not hold`); continue; }
    const entries = corpus.entries.filter(e => e.rail === row.rail), facts = corpus.facts.filter(f => f.rail === row.rail);
    const c = { entries: entries.length, facts: facts.length, records: entries.length + facts.length };
    if (!same(row.counts, c)) out.push(`dist/data/rails.json: the ${row.rail} row counts ${JSON.stringify(row.counts)}, but corpus.json gives ${JSON.stringify(c)}`);
    if (row.file !== `rails/${row.rail}.json`) { out.push(`dist/data/rails.json: the ${row.rail} row points at ${row.file}, not rails/${row.rail}.json`); continue; }
    const rt = read(`data/${row.file}`);
    if (rt == null) { out.push(`dist/data/${row.file}: missing, but dist/data/rails.json points at it`); continue; }
    const rf = JSON.parse(rt);
    stamped(rf, `data/${row.file}`);
    if (!same(rf.meta, meta)) out.push(`dist/data/${row.file}: its meta block is not the one corpus.json holds for ${row.rail}`);
    if (!same(rf.counts, c)) out.push(`dist/data/${row.file}: counts ${JSON.stringify(rf.counts)}, but corpus.json gives ${JSON.stringify(c)}`);
    if (!same(rf.entries, entries)) out.push(`dist/data/${row.file}: holds ${(rf.entries || []).length} reason codes that are not the ${entries.length} corpus.json holds for ${row.rail}`);
    if (!same(rf.facts, facts)) out.push(`dist/data/${row.file}: holds ${(rf.facts || []).length} rail facts that are not the ${facts.length} corpus.json holds for ${row.rail}`);
  }

  // One file per record, at the path its uid derives, holding that record unchanged.
  let missing = 0, differs = 0, firstMissing = null, firstDiffers = null;
  for (const r of [...corpus.entries, ...corpus.facts]) {
    const f = `data/records/${r.rail}/${r.id}.json`;
    const t = read(f);
    if (t == null) { missing++; firstMissing ??= f; continue; }
    const o = JSON.parse(t);
    if (!same(o.record, r) || o.uid !== r.uid || o.rail !== r.rail || o.kind !== r.kind) { differs++; firstDiffers ??= f; continue; }
    if (!same(provOf(o), want) || !same(o.license, lic)) { differs++; firstDiffers ??= `${f} (its licence or snapshot)`; }
  }
  if (missing) out.push(`dist/data/records: ${missing} of ${every} record files are missing, the first being dist/${firstMissing}`);
  if (differs) out.push(`dist/data/records: ${differs} of ${every} record files do not match the corpus.json record they came from, the first being dist/${firstDiffers}`);

  // The data page lists what exists, and nothing that does not.
  const page = read("data.html");
  if (page == null) { out.push("dist/data.html: missing, but it is what the rail index links to"); return; }
  const pc = /id="dt-counts"><b>(\d+)<\/b> rails hold <b>(\d+)<\/b> records: <b>(\d+)<\/b> reason codes and <b>(\d+)<\/b> rail facts\.[^<]*<code>data\/<\/code>[^<]*<b>1<\/b> rails index, <b>(\d+)<\/b> rail files and <b>(\d+)<\/b> record files/.exec(page);
  const expPage = [corpus.rails.length, every, corpus.entries.length, corpus.facts.length, corpus.rails.length, every];
  if (!pc) out.push("dist/data.html: does not say what is published, so its counts cannot be checked");
  else if (!same(pc.slice(1).map(Number), expPage)) out.push(`dist/data.html: the page counts ${pc.slice(1).join(", ")}, but corpus.json gives ${expPage.join(", ")}`);
  const listed = [...page.matchAll(/data-file="([^"]+)"/g)].map(x => x[1]).sort();
  const expFiles = ["LICENSE-DATA.md", "corpus.json", "data/rails.json", "llms.txt",
    ...(read("changes.json") == null ? [] : ["changes.json"]),
    ...(read("verify.json") == null ? [] : ["verify.json"]),
    ...(read("core.json") == null ? [] : ["core.json"]), ...(read("conflicts.json") == null ? [] : ["conflicts.json"]),
    ...(read("products.json") == null ? [] : ["products.json"]),
    ...(read("data/upcoming.json") == null ? [] : ["data/upcoming.json"]), ...(read("data/upcoming.xml") == null ? [] : ["data/upcoming.xml"]),
    ...(read("data/audit-report.md") == null ? [] : ["data/audit-report.md"])].sort();
  checkAudit(read, page, corpus, out);
  // Decision (b): the pre-rules paragraph, rebuilt from corpus.json and core.json and compared whole.
  {
    const ct = read("core.json");
    const want = preRulesSection(preRulesFigures(corpus.entries, corpus.facts, ct == null ? [] : JSON.parse(ct).records || []), read("data/audit-report.md") != null);
    const got = /<section id="dt-prerules-s">[\s\S]*?<\/section>/.exec(page);
    if (!got) out.push("dist/data.html: does not say how many corroborated records rest only on checks made before the source rules");
    else if (got[0] !== want) out.push(`dist/data.html: the pre-rules section disagrees with corpus.json and core.json (${(/id="dt-prerules"><b>(\d+)/.exec(got[0]) || [])[1] || "no"} against ${(/id="dt-prerules"><b>(\d+)/.exec(want) || [])[1]})`);
  }
  if (!same(listed, expFiles)) out.push(`dist/data.html: lists ${listed.join(", ") || "(nothing)"}, but dist holds ${expFiles.join(", ")}`);
  for (const f of listed) if (read(f) == null) out.push(`dist/data.html: lists ${f}, which is not published`);
  const groups = [...page.matchAll(/data-group="([^"]+)"/g)].map(x => x[1]).sort();
  // One file per product with a page, once any product has one.
  const pj = read("products.json");
  const expGroups = pj != null && ((JSON.parse(pj).counts || {}).rendered || 0) > 0 ? ["products", "rails", "records"] : ["rails", "records"];
  if (!same(groups, expGroups)) out.push(`dist/data.html: lists the file groups ${groups.join(", ") || "(none)"}, but the build writes ${expGroups.join(", ")}`);
  if (!page.includes(lic.spdx)) out.push(`dist/data.html: does not state the licence (${lic.spdx})`);
  if (!page.includes(`<b>${corpus.snapshot}</b>`)) out.push(`dist/data.html: does not state the snapshot ${corpus.snapshot}`);

  // llms.txt sends agents to the same files under the same licence.
  const llms = read("llms.txt") || "";
  const lm = /This snapshot publishes (\d+) record files and (\d+) rail files\./.exec(llms);
  if (!lm) out.push("dist/llms.txt: says nothing about the per-record files under data/");
  else if (!same(lm.slice(1).map(Number), [every, corpus.rails.length])) out.push(`dist/llms.txt: says ${lm[1]} record files and ${lm[2]} rail files, but the build writes ${every} and ${corpus.rails.length}`);
  if (!llms.includes(lic.spdx)) out.push(`dist/llms.txt: does not state the licence (${lic.spdx})`);
}

// PS-7: every figure the coverage dashboard prints, recomputed from corpus.json, conflicts.json
// and the graded banks, and compared with the page. A number on the page that the corpus does not
// give refuses the build, so no figure there can be hand-written or left behind by an edit.
function checkDashboard(index, corpus, register, banks, out, changesText, upcoming) {
  const m = /<section class="dash"[\s\S]*?\n<\/section>/.exec(index || "");
  if (!m) { out.push("dist/index.html: the PS-7 coverage dashboard is missing"); return; }
  const d = m[0];
  const same = (a, b) => JSON.stringify(a) === JSON.stringify(b);
  const cur = r => !r.id.includes("@");
  const every = [...corpus.entries, ...corpus.facts];
  const count = (rs, f) => rs.filter(f).length;
  // A line's numbers, in the order the page prints them, or null with the miss recorded.
  const line = (re, what) => {
    const x = re.exec(d);
    if (!x) { out.push(`dist/index.html: the dashboard says nothing about ${what}`); return null; }
    return x.slice(1).map(Number);
  };
  const cmp = (got, exp, what) => { if (got && !same(got, exp)) out.push(`dist/index.html: the dashboard ${what} counts ${got.join(", ")}, but the corpus gives ${exp.join(", ")}`); };

  cmp(line(/id="d-head"><b>(\d+)<\/b> rails hold <b>(\d+)<\/b> records: (\d+) reason codes and (\d+) rail facts\./, "what is here"),
    [corpus.rails.length, every.length, count(corpus.entries, cur), count(corpus.facts, cur)], "totals");
  cmp(line(/id="d-tier">[^<]*<b>(\d+)<\/b> draft, <b>(\d+)<\/b> corroborated, <b>(\d+)<\/b> verified, <b>(\d+)<\/b> superseded/, "the trust tiers"),
    TIERS.map(t => count(every, r => r.effective_status === t)), "tier");
  cmp(line(/id="d-source"><b>(\d+)<\/b>[^<]*<b>(\d+)<\/b>[^<]*<b>(\d+)<\/b>[^<]*<b>(\d+)<\/b>/, "what the answers rest on"),
    SRC_CLASSES.map(c => count(every, r => (r.source_class || "none") === c)), "source class");
  const stale = count(every, r => r.effective_status !== r.currency.status);
  const st = /id="d-stale"><b>(\d+)<\/b> records? (?:has|have) a check that has gone stale/.exec(d);
  if (!st) out.push("dist/index.html: the dashboard says nothing about stale checks");
  else if (Number(st[1]) !== stale) out.push(`dist/index.html: the dashboard says ${st[1]} records have gone stale, but the corpus gives ${stale}`);

  // PS-6: the movement line, recomputed from dist/changes.json rather than trusted.
  if (changesText == null) out.push("dist/index.html: the dashboard prints a movement line, but dist/changes.json is not published");
  else {
    const ch = JSON.parse(changesText), h = ch.history || {};
    if (!h.available) {
      if (!/id="d-trend">No history is available\./.test(d)) out.push("dist/index.html: changes.json says no history is available, but the dashboard does not say so");
    } else {
      const got = line(/id="d-trend">The last <b>(\d+)<\/b> commits[^<]*<b>(\d+)<\/b> records, removed <b>(\d+)<\/b> and superseded <b>(\d+)<\/b>; changed <b>(\d+)<\/b> deadlines, <b>(\d+)<\/b> actions and <b>(\d+)<\/b> meanings; demoted <b>(\d+)<\/b> records a trust tier and promoted <b>(\d+)<\/b>; added, re-read or dropped <b>(\d+)<\/b> sources; found <b>(\d+)<\/b> newly stale; changed <b>(\d+)<\/b> known gap lines; and changed <b>(\d+)<\/b> other fields\. <b>(\d+)<\/b> further commits/, "movement since the last changes");
      const t = k => (ch.changes || []).reduce((n, c) => n + ((c.counts || {})[k] || 0), 0);
      cmp(got, [(ch.changes || []).length, t("added"), t("removed"), t("superseded"), t("deadline"), t("action"), t("meaning"),
        t("demoted"), t("promoted"), t("sources"), t("stale"), t("gap"), t("other"), h.reformat_only || 0], "movement");
    }
  }

  // Code and facet coverage, recomputed from the rails table and the records it describes.
  const codesOf = rail => count(corpus.entries, e => e.rail === rail && cur(e));
  const factsOf = rail => corpus.facts.filter(f => f.rail === rail && cur(f));
  const ids = corpus.rails.map(r => r.rail);
  const parentOf = id => ids.filter(p => p !== id && id.startsWith(`${p}-`)).sort((a, b) => b.length - a.length)[0] || null;
  const delegated = new Set(ids.filter(codesOf).map(parentOf).filter(Boolean));
  const gapsOf = rail => (corpus.rails.find(r => r.rail === rail).known_gaps) || [];
  const withCodes = ids.filter(codesOf);
  cmp(line(/id="d-codes"><b>(\d+)<\/b> rails publish a code list: (\d+) name no gap at all, (\d+) name gaps that do not touch the codes, (\d+) name a gap in the codes themselves\. <b>(\d+)<\/b> rails keep their codes in directories of their own[^.]*\. <b>(\d+)<\/b> rails hold no reason code/, "code coverage"),
    [withCodes.length,
      count(withCodes, r => !gapsOf(r).length),
      count(withCodes, r => gapsOf(r).length && !gapsOf(r).some(g => CODE_GAP.test(g))),
      count(withCodes, r => gapsOf(r).some(g => CODE_GAP.test(g))),
      count(ids, r => !codesOf(r) && delegated.has(r)),
      count(ids, r => !codesOf(r) && !delegated.has(r))], "code coverage");
  const withFacts = ids.filter(r => factsOf(r).length);
  cmp(line(/id="d-facets"><b>(\d+)<\/b> rails publish a rail profile: (\d+) answer all (\d+) facets, (\d+) answer only some[^.]*\. <b>(\d+)<\/b> rails have no profile/, "facet coverage"),
    [withFacts.length,
      count(withFacts, r => new Set(factsOf(r).map(f => f.facet)).size === FACETS.length),
      FACETS.length,
      count(withFacts, r => new Set(factsOf(r).map(f => f.facet)).size < FACETS.length),
      ids.length - withFacts.length], "facet coverage");
  cmp(line(/id="d-gaps"><b>(\d+)<\/b> gap lines are recorded across (\d+) rails?/, "known gaps"),
    [ids.reduce((n, r) => n + gapsOf(r).length, 0), count(ids, r => gapsOf(r).length)], "known gap");

  // One row per rail, and a row for every rail corpus.json lists.
  for (const rail of ids) {
    const rs = [...corpus.entries, ...corpus.facts].filter(r => r.rail === rail);
    const fx = factsOf(rail);
    const row = new RegExp(`data-rail="${rail.replace(/[.*+?^${}()|[\]\\]/g, "\\$&")}">[^<]*?: (\\d+) codes, (\\d+) rail facts, (\\d+) of \\d+ facets; (\\d+) draft, (\\d+) corroborated, (\\d+) verified, (\\d+) superseded; (\\d+) authoritative primary, (\\d+) public primary, (\\d+) secondary, (\\d+) unchecked; (\\d+) stale; (\\d+) gaps recorded, (\\d+) about codes`).exec(d);
    if (!row) { out.push(`dist/index.html: the dashboard has no row for rail ${rail}`); continue; }
    cmp(row.slice(1).map(Number), [
      codesOf(rail), fx.length, new Set(fx.map(f => f.facet)).size,
      ...TIERS.map(t => count(rs, r => r.effective_status === t)),
      ...SRC_CLASSES.map(c => count(rs, r => (r.source_class || "none") === c)),
      count(rs, r => r.effective_status !== r.currency.status),
      gapsOf(rail).length, count(gapsOf(rail), g => CODE_GAP.test(g)),
    ], `${rail} row`);
  }

  // The competency banks, recomputed from the per-question grades rather than the stored summary.
  const graded = banks.filter(b => b.graded);
  if (!graded.length && !/No rail has a graded question bank/.test(d)) out.push("dist/index.html: no bank is graded, but the dashboard does not say so");
  for (const { rail, bank } of graded) {
    const qs = bank.questions, c = k => count(qs, q => q.coverage === k);
    const got = line(new RegExp(`data-comp="${rail}">Competency <b>[^<]*<\\/b>: (\\d+) practitioner questions, (\\d+) answered in full, (\\d+) in part, (\\d+) not at all, coverage ([\\d.]+)%, (\\d+) answers resting on draft`), `the ${rail} question bank`);
    cmp(got, [qs.length, c("yes"), c("partial"), c("no"), coveragePercent(c("yes"), c("partial"), qs.length), count(qs, q => q.rests_on_draft === true)], `${rail} competency`);
  }

  // Change calendar, decision 1: the "Coming up" section's three headline counts, against the
  // same upcoming.json checkUpcoming already verified against the corpus.
  if (!upcoming) { out.push("dist/index.html: the dashboard's Coming up section cannot be checked because upcoming.json did not read back"); }
  else {
    cmp(line(/id="d-upc-head"><b>(\d+)<\/b> dated change/, "dated changes coming up"), [upcoming.dated.length], "coming up (dated)");
    cmp(line(/id="d-upc-mentioned"><b>(\d+)<\/b> more date/, "dates mentioned only in a note"), [upcoming.mentioned.length], "coming up (mentioned)");
    cmp(line(/id="d-upc-passed"><b>(\d+)<\/b> date/, "dates that have passed"), [upcoming.passed.length], "coming up (passed)");
  }

  // The conflict register, from dist/conflicts.json.
  if (!register) { if (!/id="d-conflicts">Source conflicts: no register is published/.test(d)) out.push("dist/index.html: no conflict register is published, but the dashboard does not say so"); return; }
  const n = s => count(register.conflicts, c => c.status === s);
  cmp(line(/id="d-conflicts">Source conflicts: <b>(\d+)<\/b> logged, (\d+) unresolved, (\d+) resolved, (\d+) superseded, touching (\d+) records?/, "the conflict register"),
    [register.conflicts.length, n("unresolved"), n("resolved"), n("superseded"), new Set(register.conflicts.flatMap(c => c.records)).size], "conflict");
  const listed = [...d.matchAll(/<li>([^<]*) \(([^)]*)\)<\/li>/g)].length;
  if (listed !== n("unresolved")) out.push(`dist/index.html: the dashboard lists ${listed} unresolved conflicts, but conflicts.json holds ${n("unresolved")}`);
}

function healthChecks(r, file, out) {
  checkTextUrls(r, "", file, out);
  checkRetry(r, file, out);
  checkDates(r, file, out);
  checkTrust(r, file, out);
}

const MONTHS = "jan|feb|mar|apr|may|jun|jul|aug|sep|oct|nov|dec";
function looksLikeDate(s) {
  return /\d{4}[-/.]\d{1,2}/.test(s) || /\d{1,2}[-/.]\d{1,2}[-/.]\d{2,4}/.test(s)
    || new RegExp(`\\b(${MONTHS})[a-z]*\\.?\\s+\\d{1,2}(st|nd|rd|th)?,?\\s+\\d{4}|\\d{1,2}\\s+(${MONTHS})[a-z]*\\.?,?\\s+\\d{4}|\\b(${MONTHS})[a-z]*\\.?\\s+\\d{4}`, "i").test(s);
}
function isIsoDate(s) {
  if (!/^\d{4}-\d{2}-\d{2}$/.test(s)) return false;
  const d = new Date(s + "T00:00:00Z");
  return !isNaN(d) && d.toISOString().slice(0, 10) === s;
}

function readFolder(rail, folder) {
  const dir = join("corpus", rail, folder);
  const files = existsSync(dir) ? readdirSync(dir).filter(f => f.endsWith(".json")).sort() : [];
  return files.map(f => ({ name: f, r: JSON.parse(readFileSync(join(dir, f), "utf8")) }));
}

// Checks one folder of one rail: the records there share an id shape, so supersession and
// related links resolve inside the set. base is the id pattern without the dated suffix
// (uppercase codes in reason-codes/, lowercase facet names in profile/), which is how the
// dated-id rules apply to both kinds. extra runs the checks only one kind has.
// For core/, recordSchema is a function of the record (core/ holds every prefixed class but Rail).
// A Core corroboration names a RuleSource uid, so sources and confidence are checked in
// checkCoreLinks once every RuleSource is loaded, not in this pass.
function checkSet(entries, rail, folder, recordSchema, base, out, extra) {
  const records = entries.map(e => e.r);
  const ids = new Set(records.map(r => r.id));
  const datedRe = new RegExp(`^(${base})@(\\d{4}-\\d{2}-\\d{2})$`);
  for (const { name, r } of entries) {
    const file = `${rail}/${folder}/${name}`;
    const sch = typeof recordSchema === "function" ? recordSchema(r) : recordSchema;
    if (!sch) { out.push(`${file}: class ${JSON.stringify(r.class)} does not belong in ${folder}/; core/ holds ${andList(CORE_FOLDER_CLASSES)} records`); continue; }
    validate(r, sch, file, out);
    checkRequiredContent(r, sch, file, out);
    checkNoHtml(r, file, out);
    checkBannedPhrases(r, "", r.uid, out);
    if (`${r.id}.json` !== name) out.push(`${file}: id ${r.id} does not match filename`);
    if (r.rail !== rail) out.push(`${file}: rail ${r.rail} does not match directory ${rail}`);
    // uid is the entry's name across the whole corpus. id stays the code the authority writes.
    if (r.uid !== `${rail}:${r.id}`) out.push(`${file}: uid ${JSON.stringify(r.uid)} must be ${rail}:${r.id}`);
    if (r.currency?.status === "verified" && !r.currency.last_verified) out.push(`${file}: verified without last_verified`);
    if (r.currency?.status === "verified" && !r.currency.verified_by) out.push(`${file}: verified without verified_by`);
    // Supersession: a superseded record points at a successor in this rail (null only for a retired code),
    // and only a superseded record may point at one.
    const cur = r.currency || {};
    // Dated id <ID>@<YYYY-MM-DD>: an earlier meaning of ID that stopped applying on that date.
    // It must be superseded, point at its plain ID, and the next meaning of ID (the next dated
    // record of ID, or the plain ID record if none) must take effect on exactly that date.
    const dated = datedRe.exec(r.id || "");
    if (dated) {
      const [, prior, until] = dated;
      if (!isIsoDate(until)) out.push(`${file}: dated id suffix ${until} is not a real date`);
      if (cur.status !== "superseded") out.push(`${file}: dated id must have status superseded, got ${cur.status}`);
      if (cur.superseded_by !== prior) out.push(`${file}: dated id must have superseded_by ${prior}, got ${JSON.stringify(cur.superseded_by)}`);
      if (!ids.has(prior)) out.push(`${file}: dated id needs the current record ${prior} in ${rail}`);
      else {
        const later = records.map(x => datedRe.exec(x.id || "")).filter(m => m && m[1] === prior && m[2] > until).sort((a, b) => a[2] < b[2] ? -1 : 1);
        const nextId = later.length ? later[0][0] : prior;
        const next = records.find(x => x.id === nextId);
        if (next.currency?.effective_since !== until) out.push(`${file}: ${nextId} must have effective_since ${until} (the date this meaning stopped applying), got ${JSON.stringify(next.currency?.effective_since)}`);
      }
    } else if (typeof cur.superseded_by === "string" && cur.superseded_by.includes("@")) out.push(`${file}: superseded_by must be a plain id, not the dated id ${cur.superseded_by}`);
    if (cur.status === "superseded") {
      if (cur.superseded_by == null) {
        if (!/retired/i.test(cur.effective_note || "")) out.push(`${file}: superseded with superseded_by null, but effective_note does not say the record was retired`);
      } else if (cur.superseded_by === r.id) out.push(`${file}: superseded_by points at itself`);
      else if (!ids.has(cur.superseded_by)) out.push(`${file}: superseded_by ${cur.superseded_by} not in ${rail}`);
    } else if (cur.superseded_by != null) out.push(`${file}: superseded_by is set but status is ${cur.status}, not superseded`);
    // effective_since is free text ("Long-standing"), but anything that looks like a date must be a real ISO YYYY-MM-DD.
    const es = cur.effective_since;
    if (typeof es === "string" && looksLikeDate(es) && !isIsoDate(es)) out.push(`${file}: effective_since ${JSON.stringify(es)} looks like a date but is not ISO YYYY-MM-DD`);
    if (JSON.stringify(r).includes("\u2014")) out.push(`${file}: contains an em dash`);
    healthChecks(r, file, out);
    if (extra) extra(r, file);
  }
  return { records, ids };
}

// ---------- Orca Core (an unpublished project note, an unpublished project note) ----------
// The build tells the three id shapes apart: codes are bare uppercase (R10), facts are bare
// lowercase facet names (return), every other Core record is <class prefix>.<slug>.
// The prefixes come from the schema, so a class added there needs no edit here, and a class with
// no records anywhere costs nothing: nothing below looks for one.
const CODE_BASE = "[A-Z0-9][A-Z0-9._]{1,47}";
const FACET_BASE = "[a-z][a-z-]{2,23}";
// core/ holds every prefixed class except Rail, which is meta.json; ReasonCode stays in reason-codes/.
const CORE_FOLDER_CLASSES = Object.keys(CORE.classes).filter(k => CORE.classes[k].prefix && k !== "Rail");
const CORE_BASE = `(?:${CORE_FOLDER_CLASSES.map(k => CORE.classes[k].prefix).join("|")})\\.[a-z0-9][a-z0-9-]*`;
// A list read as English: "Role, TransactionType and Mandate".
const andList = xs => xs.length < 2 ? xs.join("") : `${xs.slice(0, -1).join(", ")} and ${xs.at(-1)}`;
// Each class schema is the envelope plus the class's own fields. A prefixed class also fixes the
// shape of its id, so a file's name says its class.
function coreSchema(cls) {
  const c = CORE.classes[cls];
  if (!c || c.envelope === false) return null;
  const props = { ...CORE.envelope.properties, ...c.properties };
  if (c.prefix) {
    props.id = { type: "string", pattern: `^${c.prefix}\\.[a-z0-9][a-z0-9-]*(@[0-9]{4}-[0-9]{2}-[0-9]{2})?$` };
    props.uid = { type: "string", pattern: `^[a-z0-9][a-z0-9-]*:${c.prefix}\\.[a-z0-9][a-z0-9-]*(@[0-9]{4}-[0-9]{2}-[0-9]{2})?$` };
  }
  return { type: "object", required: [...CORE.envelope.required, ...c.required], properties: props, additionalProperties: false };
}
// core/ holds every class with no other home: Rail is meta.json, ReasonCode stays in reason-codes/.
const coreFolderSchema = r => (r && typeof r.class === "string" && Object.hasOwn(CORE.classes, r.class) && CORE.classes[r.class].prefix && r.class !== "Rail") ? coreSchema(r.class) : null;
// A function declaration, not a const: computeUpcoming (below) is reached through checkPublished,
// which the self-test harness calls before this module's own top-to-bottom execution gets here, so
// a const arrow function would still be in its temporal dead zone at that point.
function coreClassOf(r) { return r.class || (r.kind === "rail-fact" ? "rail-fact" : r.kind === "reason-code" ? "ReasonCode" : null); }
// Every record any link may name: uid -> { r, cls, file }.
const coreIndex = new Map();

// Reads and checks one Core rail on its own. Links across records and rails are checked in
// checkCoreLinks, once every rail is loaded.
function loadCoreRail(rail, meta) {
  const where = `${rail}/meta.json`;
  const railSchema = CORE.classes.Rail.schema;
  validate(meta, railSchema, where, errors);
  checkRequiredContent(meta, railSchema, where, errors);
  checkNoHtml(meta, where, errors);
  checkBannedPhrases(meta, "", meta.uid || where, errors);
  if (JSON.stringify(meta).includes("\u2014")) errors.push(`${where}: contains an em dash`);
  if (meta.rail !== rail) errors.push(`${where}: rail ${meta.rail} does not match directory`);
  if (meta.id !== `rail.${rail}`) errors.push(`${where}: a Core rail has id rail.${rail}, got ${JSON.stringify(meta.id)}`);
  if (meta.uid !== `${rail}:rail.${rail}`) errors.push(`${where}: uid ${JSON.stringify(meta.uid)} must be ${rail}:rail.${rail}`);
  for (const [k, v] of Object.entries(meta.rates || {})) {
    // A code list here would be maintained twice; it is derived from counts_toward links.
    if (Array.isArray(v?.codes)) errors.push(`${where}: rates.${k}.codes is derived from counts_toward links in a Core rail; name the threshold Rule in rates.${k}.rule and drop the list`);
    else validate(v, CORE.classes.Rail.rate, `${where}: rates.${k}`, errors);
  }
  // A rail is in one form: with core/, every code and fact is Core shaped. (The allowance that let
  // a Core rail keep its facts in today's shape between slices A and B went when slice B landed.)
  const codes = [], facts = [];
  for (const e of readFolder(rail, "reason-codes")) {
    if (e.r.class === "ReasonCode") codes.push(e);
    else errors.push(`${rail}/reason-codes/${e.name}: ${rail} has a core/ folder, so every reason code must be a Core ReasonCode (class ReasonCode); this one is in the old shape. A rail is in one form, never a mix`);
  }
  for (const e of readFolder(rail, "profile")) {
    if (Array.isArray(e.r.rules) && !("details" in e.r)) facts.push(e);
    else errors.push(`${rail}/profile/${e.name}: ${rail} has a core/ folder, so every rail fact must be in Core form (rules listed, no details); this one is in the old shape. A rail is in one form, never a mix`);
  }
  const core = readFolder(rail, "core");
  checkSet(codes, rail, "reason-codes", coreSchema("ReasonCode"), CODE_BASE, errors, null);
  checkSet(facts, rail, "profile", CORE.views["rail-fact"].schema, FACET_BASE, errors, factChecks);
  oneCurrentPerFacet(facts.map(e => e.r), rail);
  checkSet(core, rail, "core", coreFolderSchema, CORE_BASE, errors, (r, file) => { if (r.class === "Rule") facetChecks(r, file); });
  const files = new Map([[meta, where], ...[["reason-codes", codes], ["profile", facts], ["core", core]].flatMap(([f, es]) => es.map(e => [e.r, `${rail}/${f}/${e.name}`]))]);
  coreRails.push({ rail, meta, codes: codes.map(e => e.r), facts: facts.map(e => e.r), core: core.map(e => e.r), files });
  byRail.push({ rail, meta, records: [], facts: [] });
}

// A Core corroboration names a RuleSource; the published shape repeats its URL, class and title.
function expandCorroboration(list) {
  return (list || []).map(k => {
    const s = coreIndex.get(k.source).r;
    return { source_url: s.url, source_class: s.source_class, source_title: s.name, checked_on: k.checked_on, checked_by: k.checked_by, notes: k.notes };
  });
}
const expandRecord = r => ({ ...r, currency: { ...r.currency, corroboration: expandCorroboration(r.currency.corroboration) } });
const coreRecordsOf = c => [c.meta, ...c.core, ...c.codes, ...c.facts];

// Every Core link resolves, has a type in the relation table, starts from a class the table
// allows and ends at a class the table allows. Evidence and corroboration name RuleSources.
// Source rules (a real URL, the multi-source rule) run on the expanded corroboration, the
// same checks today's records get.
// A uid names one record and only one, across every rail and every class.
function indexCore() {
  for (const c of coreRails) for (const r of coreRecordsOf(c)) {
    const file = c.files.get(r);
    const seen = coreIndex.get(r.uid);
    if (seen) errors.push(`${file}: uid ${r.uid} is already used by ${seen.file}`);
    else coreIndex.set(r.uid, { r, cls: coreClassOf(r), file });
  }
}
// One scheme, one home (an unpublished project note item 3, settled on the maintainer's approval of
// 2026-09-20). A scheme spread over several rail directories (uk-fps, uk-fps-reject,
// uk-fps-return; eps and its three code lists) would otherwise grow one Role, Exception or
// LifecycleState per directory for one subject. Instead the scheme's home directory holds one
// record and the member directories point at it by uid, which the build already resolves
// corpus-wide. A member names its home in meta.json as scheme; the home names none. RuleSource
// copies stay per directory, because a corroboration names a document in the record's own rail
// (an unpublished project note section 19), and that half is enforced below too.
const CROSS_RAIL_RELATIONS = new Set(CORE.scheme.cross_rail_relations);
const railPart = u => typeof u === "string" && u.includes(":") ? u.slice(0, u.indexOf(":")) : null;
function schemeHomes() {
  const home = new Map();
  for (const c of coreRails) {
    const s = c.meta.scheme;
    if (typeof s !== "string") continue;
    const where = `${c.rail}/meta.json`;
    const t = coreIndex.get(s);
    if (!t || t.cls !== "Rail") { errors.push(`${where}: scheme ${s} names no Rail record in the corpus`); continue; }
    if (t.r.rail === c.rail) { errors.push(`${where}: scheme ${s} is this rail itself; a member directory names the scheme's home directory, and the home names none`); continue; }
    if (typeof t.r.scheme === "string") { errors.push(`${where}: scheme ${s} is itself a member of ${t.r.scheme}; a scheme has one home and no chain of them`); continue; }
    home.set(c.rail, t.r.rail);
  }
  return home;
}
// Two rail directories are one scheme when one is the other's home, or both name one home.
const oneScheme = (home, a, b) => a === b || home.get(a) === b || home.get(b) === a || (home.has(a) && home.get(a) === home.get(b));
function checkCoreLinks() {
  const need = (u, classes, at, what) => {
    const t = coreIndex.get(u);
    if (!t) { errors.push(`${at}: ${what} ${u} names no record in the corpus`); return null; }
    // "a Rule" but "an Exception": the class names are data, so the article is worked out here.
    const art = w => `${/^[AEIOU]/.test(w) ? "an" : "a"} ${w}`;
    if (!classes.includes(t.cls)) { errors.push(`${at}: ${what} ${u} is ${art(t.cls)}, not ${classes.map(art).join(" or ")}`); return null; }
    return t.r;
  };
  const home = schemeHomes();
  for (const c of coreRails) {
    for (const r of coreRecordsOf(c)) {
      const file = c.files.get(r);
      const from = coreClassOf(r);
      // D4: every Core record is in reach here (meta, core/, reason-codes/ and profile/ alike),
      // and coreIndex now resolves every sourced_from target, so this is where a Core record's
      // exception to checkConfidence is decided: its own class can carry sourced_from, one of
      // those links names an authoritative_primary RuleSource, and only then does checkConfidence
      // read the record's basis.sources for a section, article, paragraph, clause or rule number.
      const sourcedFromRow = CORE.relations.sourced_from[0];
      const sourcedFromAuthoritative = sourcedFromRow.from.includes(from) && (Array.isArray(r.relations) ? r.relations : [])
        .some(l => l && l.type === "sourced_from" && coreIndex.get(l.to)?.cls === "RuleSource" && coreIndex.get(l.to)?.r.source_class === "authoritative_primary");
      checkConfidence(r, file, sourcedFromAuthoritative, errors);
      // A RuleSource copy stays in the directory that cites it, so every directory's check names
      // the document it read. Only a record's own rail may hold the RuleSources it cites.
      const ownRail = (u, at, what) => {
        const rr = railPart(u);
        if (rr && rr !== r.rail) errors.push(`${at}: ${what} ${u} is in ${rr}, and a RuleSource copy stays in the directory that cites it; give ${r.rail} its own src record for that document`);
      };
      for (const [i, l] of (Array.isArray(r.relations) ? r.relations : []).entries()) {
        if (!l || typeof l !== "object") continue;
        const at = `${file}: relations[${i}] (${l.type} ${l.to})`;
        const rows = Object.hasOwn(CORE.relations, l.type) ? CORE.relations[l.type] : null;
        if (!rows) { errors.push(`${at}: relation type ${JSON.stringify(l.type)} is not in the Core relation table`); continue; }
        const allowed = rows.filter(x => x.from.includes("any") || x.from.includes(from));
        if (!allowed.length) { errors.push(`${at}: ${l.type} is not allowed from a ${from}; the table allows it from ${rows.flatMap(x => x.from).join(", ")}`); continue; }
        const t = coreIndex.get(l.to);
        if (!t) errors.push(`${at}: ${l.to} names no record in the corpus`);
        else if (!allowed.some(x => x.to.includes("any") || x.to.includes(t.cls))) errors.push(`${at}: ${l.type} from a ${from} must point at a ${allowed.flatMap(x => x.to).join(" or ")}, and ${l.to} is a ${t.cls}`);
        if ("section" in l && l.type !== "sourced_from") errors.push(`${at}: section belongs on a sourced_from link; give any other link its section through evidence`);
        // The two link attributes v1 adds, each on the one relation that carries it.
        if ("condition" in l && l.type !== "follows" && l.type !== "governed_by") errors.push(`${at}: condition belongs on a follows or governed_by link; anywhere else the record says the condition in its own words`);
        if ("facet" in l && l.type !== "defers_to") errors.push(`${at}: facet belongs on a defers_to link; a Rule's own facet is a field on the Rule`);
        if (l.type === "defers_to") {
          if (!FACETS.includes(l.facet)) errors.push(`${at}: a defers_to link names the facet it defers on, one of ${FACETS.join(", ")}, got ${JSON.stringify(l.facet)}`);
          if (railPart(l.to) === r.rail) errors.push(`${at}: defers_to points inside ${r.rail}; a deferral hands one facet to another rail, and a link within a rail is a typed relation or see_also`);
        }
        // A structural link stays inside one rail directory, or inside one scheme. see_also and
        // defers_to are the two that are meant to cross, and they say so in the schema.
        if (!CROSS_RAIL_RELATIONS.has(l.type) && railPart(l.to) && railPart(l.to) !== r.rail && !oneScheme(home, r.rail, railPart(l.to))) {
          errors.push(`${at}: ${l.type} crosses from ${r.rail} to ${railPart(l.to)}, which is not the same scheme; name the scheme's home in the member directory's meta.json as scheme, or link the two with ${andList([...CROSS_RAIL_RELATIONS])}`);
        }
        if (l.type === "sourced_from") ownRail(l.to, at, "source");
        for (const [j, e] of (l.evidence || []).entries()) { need(e?.source, ["RuleSource"], `${at} evidence[${j}]`, "source"); ownRail(e?.source, `${at} evidence[${j}]`, "source"); }
      }
      const ks = Array.isArray(r.currency?.corroboration) ? r.currency.corroboration : [];
      for (const [i, k] of ks.entries()) { need(k?.source, ["RuleSource"], `${file}: corroboration[${i}]`, "source"); ownRail(k?.source, `${file}: corroboration[${i}]`, "source"); }
      if (Array.isArray(r.currency?.corroboration) && ks.every(k => coreIndex.get(k?.source)?.cls === "RuleSource")) checkSources(expandRecord(r), file, errors);
      // Decision 10: a RuleSource's family names the list its page belongs to, so pages copied
      // from one list stop counting as independent sources. Where the governing authority does not
      // publish the spec, the claim rests on independent sources, and two of one family are one.
      if (r.currency?.primary_not_public === true && r.currency.status === "corroborated" && ks.length >= 2
        && ks.every(k => coreIndex.get(k?.source)?.cls === "RuleSource")) {
        const fams = new Set(ks.map(k => { const s = coreIndex.get(k.source).r; return s.family ? `family ${s.family}` : `host ${hostOf(s.url)}`; }));
        if (fams.size < 2) errors.push(`${file}: currency.primary_not_public is set, so its ${ks.length} sources must be independent, and all of them are one source family (${[...fams][0]}); a page copied from another list is not a second source`);
      }
      if (r.kind === "rail-fact") for (const [i, u] of (r.rules || []).entries()) {
        const rule = need(u, ["Rule"], `${file}: rules[${i}]`, "rule");
        if (rule && !(rule.relations || []).some(l => l?.type === "sourced_from")) errors.push(`${file}: rules[${i}] ${u} has no sourced_from link, so its detail line would have no citation`);
      }
      const elig = [["applies_to", r.applies_to], ["parameters.eligibility", r.parameters?.eligibility]].filter(([, e]) => e && typeof e === "object");
      for (const [path, e] of elig) for (const k of ["transaction_types", "excludes"]) for (const [i, u] of (e[k] || []).entries()) need(u, ["TransactionType"], `${file}: ${path}.${k}[${i}]`, "transaction type");
      const lh = r.parameters?.liability_holder;
      if (lh?.role) need(lh.role, ["Role"], `${file}: parameters.liability_holder.role`, "role");
      // The v1 typed carriers. Each one that names a record resolves to the class it must be, and
      // each one that would say nothing is refused rather than published empty.
      const tw = r.parameters?.time_window;
      if (tw?.actor) need(tw.actor, ["Role"], `${file}: parameters.time_window.actor`, "actor");
      const fee = r.parameters?.fee;
      if (fee) {
        if (fee.paid_by) need(fee.paid_by, ["Role"], `${file}: parameters.fee.paid_by`, "role");
        if (fee.received_by) need(fee.received_by, ["Role"], `${file}: parameters.fee.received_by`, "role");
        if (fee.received_by && fee.received_by === fee.paid_by) errors.push(`${file}: parameters.fee is paid by and received by ${fee.paid_by}; a fee moves between two Roles`);
      }
      for (const [path, e] of elig) {
        const j = e.jurisdictions;
        if (j && !(j.codes || []).length && !(j.regions || []).length) errors.push(`${file}: ${path}.jurisdictions names neither a country code nor a region; name where the scope applies, or drop it`);
      }
      const mc = r.constraints;
      if (from === "Mandate" && mc) {
        if (!Object.keys(mc).length) errors.push(`${file}: constraints is empty; name a constraint the source states, or drop the key`);
        const ar = mc.amount_range;
        if (ar && ar.min == null && ar.max == null) errors.push(`${file}: constraints.amount_range names neither a min nor a max`);
        if (ar && typeof ar.min === "number" && typeof ar.max === "number" && ar.min > ar.max) errors.push(`${file}: constraints.amount_range has min ${ar.min} above max ${ar.max}`);
        const ew = mc.execution_window;
        if (ew && typeof ew.to === "string" && ew.to < ew.from) errors.push(`${file}: constraints.execution_window ends ${ew.to}, before it starts ${ew.from}`);
        const rc = mc.recurrence;
        if (rc && typeof rc.max_occurrences === "number" && (!Number.isInteger(rc.max_occurrences) || rc.max_occurrences < 1)) errors.push(`${file}: constraints.recurrence.max_occurrences ${rc.max_occurrences} is not a whole count of payments from 1 up`);
      }
      // A terminal state is the last one a payment reaches, so it precedes nothing.
      if (from === "LifecycleState" && r.terminal === true && (r.relations || []).some(l => l?.type === "precedes")) {
        errors.push(`${file}: terminal is true, but the record precedes another state; a terminal state is the last one a payment reaches`);
      }
      if (from === "Calendar") {
        const days = new Set();
        for (const [i, h] of (r.holidays || []).entries()) {
          if (days.has(h?.date)) errors.push(`${file}: holidays[${i}] repeats ${h.date}; a date is listed once`);
          days.add(h?.date);
          if (typeof h?.date === "string" && !isIsoDate(h.date)) errors.push(`${file}: holidays[${i}] date ${JSON.stringify(h.date)} is not a real date`);
        }
      }
      if (from === "Field") {
        need(r.message, ["Message"], `${file}: message`, "message");
        for (const k of ["position", "length"]) {
          const v = r[k];
          if (typeof v === "number" && (!Number.isInteger(v) || v < 1)) errors.push(`${file}: ${k} ${v} is not a whole count from 1 up; a layout Orca does not hold is null with a position_note`);
        }
        if (r.position === null && !String(r.position_note || "").trim()) errors.push(`${file}: position is null, so position_note says why the layout is not held (a paid rulebook, a document not read)`);
      }
      if (from === "CodeSet") {
        const codes = new Set();
        for (const [i, v] of (r.values || []).entries()) {
          if (codes.has(v?.code)) errors.push(`${file}: values[${i}] repeats the code ${JSON.stringify(v.code)}; a code set lists each value once`);
          codes.add(v?.code);
          if (v?.signals) need(v.signals, ["LifecycleState"], `${file}: values[${i}].signals`, "lifecycle state");
        }
      }
      if (from === "Instrument") {
        if (r.derived_from === r.uid) errors.push(`${file}: derived_from points at itself`);
        else if (r.derived_from) need(r.derived_from, ["Instrument"], `${file}: derived_from`, "instrument");
        if (r.issued_by) need(r.issued_by, ["Role"], `${file}: issued_by`, "role");
      }
    }
    for (const [k, v] of Object.entries(c.meta.rates || {})) if (v?.rule) need(v.rule, ["Rule"], `${c.rail}/meta.json: rates.${k}.rule`, "rule");
  }
}

// Projection: section 6 of the proposal run backwards, so a Core rail publishes today's entry and
// fact shape through the same export as every other rail. Deleted when the maintainer approves the switch.
// The published counts_toward names for the rates keys, and the Rule whose governed_by link
// means a written statement is required (the uid the proposal names).
const COUNTS_KEY = { unauthorized: "unauth", administrative: "admin", overall: "overall" };
const WSUD_RULE = "rule.written-statement-of-unauthorized-debit";
// An Exception is named as a heading (Return); a window's action reads in running text (return).
// A first word with a capital inside it is a name and keeps its case (PayPal decides ..., the
// PayPal family's rows, 2026-10-07); no Exception before it had one, so no published row moves.
const lcFirst = s => /^[A-Z][a-z][^\sA-Z]*(\s|$)/.test(s) ? s[0].toLowerCase() + s.slice(1) : s;
function projectCurrency(cur) {
  const out = {
    effective_since: cur.effective_since, effective_to: cur.effective_to, effective_note: cur.effective_note, source_edition: cur.source_edition,
    last_verified: cur.last_verified, verified_by: cur.verified_by, status: cur.status, superseded_by: cur.superseded_by,
  };
  if ("primary_not_public" in cur) out.primary_not_public = cur.primary_not_public;
  out.corroboration = expandCorroboration(cur.corroboration);
  return out;
}
function projectCoreRail(c) {
  const { rail, meta } = c;
  const get = u => coreIndex.get(u).r;
  const hasRates = "rates" in meta;
  const rateKey = new Map(Object.entries(meta.rates || {}).map(([k, v]) => [v.rule, k]));
  const links = (r, t) => (r.relations || []).filter(l => l.type === t);
  // related holds only what today's shape can name: codes and facts.
  const related = r => links(r, "see_also").map(l => l.to).filter(u => ["ReasonCode", "rail-fact"].includes(coreIndex.get(u).cls));
  // PS-8: per-claim provenance, collected here, in the same lines that derive each published
  // claim, so a citation cannot drift from the claim it came with. Nothing below is published in
  // corpus.json or the data files; it goes into the rail page's own data block, and core.json
  // already carries the same RuleSources whole for an agent.
  const provSources = {};
  const useSrc = u => {
    const s = get(u);
    if (!provSources[u]) provSources[u] = { name: s.name, publisher: s.publisher, url: s.url, source_class: s.source_class, kind: s.kind, edition: s.edition, access: s.access, consulted_on: s.consulted_on };
    return u;
  };
  // A Rule's own sources, plus any the citing link names as its evidence. section belongs to a
  // sourced_from link; an evidence entry carries its own where the record gives one. via says
  // which of the two the reader is looking at, because the record carries that difference.
  // One document cited at one section is one citation, however many links reach it, so a reader
  // is never shown the same page twice; where both name it, via says both.
  const citesOf = (rule, l) => {
    const out = [], at = new Map();
    for (const [via, s] of [...links(rule, "sourced_from").map(s => ["rule", s]), ...(l?.evidence || []).map(e => ["link", { to: e.source, section: e.section }])]) {
      const key = `${s.to}|${s.section || ""}`;
      if (at.has(key)) { const prev = at.get(key); if (prev.via !== via) prev.via = "rule+link"; continue; }
      const cite = { src: useSrc(s.to), ...(s.section ? { section: s.section } : {}), via };
      at.set(key, cite);
      out.push(cite);
    }
    return out;
  };
  // Rules are shared across codes, so the same citation list serves many claims. It is stored
  // once in refs and every claim that rests on it names the same ref, which keeps a rail page
  // from carrying one long list of sections per code. claims maps the line the page renders to
  // its ref; nothing is merged that the corpus does not make identical.
  const provRefs = {}, provClaims = {}, provRules = {}, provGoverned = {};
  const refAt = new Map();
  const ref = list => {
    if (!list.length) return null;
    const key = JSON.stringify(list);
    if (!refAt.has(key)) { const id = String(refAt.size); refAt.set(key, id); provRefs[id] = list; }
    return refAt.get(key);
  };
  const put = (key, list) => { const id = ref(list); if (id !== null) provClaims[key] = id; };
  // The sources a validator checked the record against, in the order currency.corroboration
  // holds them, so the page can name the document behind each check.
  const checks = r => (r.currency?.corroboration || []).forEach((k, i) => put(`${r.uid}#check.${i}`, [{ src: useSrc(k.source), via: "check" }]));
  const records = c.codes.map(r => {
    const file = c.files.get(r);
    const raised = links(r, "raised_in").map(l => l.to);
    const by = links(r, "returned_by").map(l => l.to);
    // One window per governing Rule that is part of an Exception the code is raised in (the
    // return path's timing, not a precondition such as the written statement). Its action and
    // its actor are the code's own Exceptions and Roles, narrowed to those the Rule is part of
    // and binds. The deadline is the Rule's time_window text; a timing Rule with no duration to
    // type (an operator reject at processing, a window set by agreement) states it in its
    // statement. A governed_by link whose note opens with [Unverified] carries that marker onto
    // the published deadline, since the doubt belongs to the link, not the shared Rule.
    const winPairs = links(r, "governed_by").map(l => ({ l, rule: get(l.to) })).filter(({ rule }) => links(rule, "part_of").some(p => raised.includes(p.to)));
    const windows = winPairs.map(({ l, rule }) => {
      const partOf = links(rule, "part_of").map(x => x.to);
      const binds = links(rule, "binds").map(x => x.to);
      const acts = raised.filter(u => partOf.includes(u));
      const roles = by.filter(u => binds.includes(u));
      return {
        action: acts.map(u => lcFirst(get(u).name)).join(" or "),
        by: (roles.length ? roles : by).map(u => get(u).name).join(" or "),
        deadline: (rule.parameters?.time_window?.text ?? rule.statement) + (/^\[Unverified\]/.test(l.note || "") ? " [Unverified]" : ""),
      };
    });
    const counts = [];
    for (const l of links(r, "counts_toward")) {
      const k = rateKey.get(l.to);
      if (!hasRates) errors.push(`${file}: counts_toward ${l.to} is not allowed; ${rail}/meta.json declares no rates`);
      else if (!k) errors.push(`${file}: counts_toward ${l.to}, but no meta.rates entry names that Rule`);
      else if (!Object.hasOwn(COUNTS_KEY, k)) errors.push(`${file}: counts_toward ${l.to} is rates.${k}, which the published shape has no name for (it knows ${Object.keys(COUNTS_KEY).join(", ")})`);
      else counts.push(COUNTS_KEY[k]);
    }
    const facts = { return_windows: windows };
    if (hasRates) facts.wsud_required = links(r, "governed_by").some(l => get(l.to).id === WSUD_RULE);
    facts.applies_to = r.applies_to.text;
    if (hasRates) facts.counts_toward = counts;
    // PS-8: one citation per published line, and never one citation over several lines. A
    // deadline row, the written statement row and each rate count are derived from a named Rule,
    // so each carries that Rule's sources and the sources the link cites as its evidence.
    winPairs.forEach(({ l, rule }, i) => put(`${r.uid}#deadline.${i}`, citesOf(rule, l)));
    const wsudLink = links(r, "governed_by").find(l => get(l.to).id === WSUD_RULE);
    if (facts.wsud_required && wsudLink) put(`${r.uid}#wsud`, citesOf(get(wsudLink.to), wsudLink));
    for (const l of links(r, "counts_toward")) {
      const k = COUNTS_KEY[rateKey.get(l.to)];
      if (k) put(`${r.uid}#counts.${k}`, citesOf(get(l.to), l));
    }
    // A Rule that governs the code but produced no published line (the reinitiation rule, say).
    // Its statement is shown with its own sources rather than pinned to a sentence it did not
    // produce: the record links the Rule to the code, not to any one line of prose.
    const other = links(r, "governed_by").filter(l => !winPairs.some(p => p.l === l) && get(l.to).id !== WSUD_RULE)
      .map(l => {
        const u = get(l.to);
        // A Rule is shared, so it is described once and every code that it governs names it.
        if (!provRules[l.to]) provRules[l.to] = { name: u.name, statement: u.statement, rests_on: u.rests_on };
        return { rule: l.to, ref: ref(citesOf(u, l)) };
      });
    if (other.length) provGoverned[r.uid] = other;
    checks(r);
    const e = {
      uid: r.uid, id: r.id, rail: r.rail, kind: "reason-code", name: r.name, group: r.group, summary: r.summary,
      triggers: r.triggers, actions: r.actions, retry: { allowed: r.retry.allowed, rule: r.retry.guidance }, facts,
    };
    if ("caveat" in r) e.caveat = r.caveat;
    e.related = related(r);
    e.basis = r.basis;
    e.currency = projectCurrency(r.currency);
    return e;
  });
  // A fact's detail lines are its Rules, in order; each citation is the RuleSource name plus the
  // section on the sourced_from link.
  const facts = c.facts.map(f => {
    const e = {
      uid: f.uid, id: f.id, rail: f.rail, kind: "rail-fact", facet: f.facet, name: f.name, statement: f.statement,
      details: f.rules.map((u, i) => {
        const rule = get(u);
        const citation = links(rule, "sourced_from").map(l => l.section ? `${get(l.to).name}, ${l.section}` : get(l.to).name).join("; ");
        // PS-8: the same sources, structured, keyed by the detail line they belong to. details[i]
        // is rules[i], so a line and its citation cannot come apart.
        put(`${f.uid}#detail.${i}`, citesOf(rule, null));
        return { label: rule.name, value: rule.statement, citation, rests_on: rule.rests_on };
      }),
      exceptions: f.exceptions, applies_to: f.applies_to,
    };
    checks(f);
    if ("caveat" in f) e.caveat = f.caveat;
    e.related = related(f);
    e.basis = f.basis;
    e.currency = projectCurrency(f.currency);
    return e;
  });
  // meta.json keeps today's keys in today's order; a rate's code list is derived from counts_toward.
  const pm = {};
  for (const [k, v] of Object.entries(meta)) {
    if (!(k in META_REQUIRED) && !(k in META_OPTIONAL)) continue;
    pm[k] = k !== "rates" ? v : Object.fromEntries(Object.entries(v).map(([key, rate]) => {
      const { rule, ...rest } = rate;
      if (typeof rest.codes !== "string") rest.codes = c.codes.filter(r => !r.id.includes("@") && links(r, "counts_toward").some(l => l.to === rule)).map(r => r.id);
      return [key, rest];
    }));
  }
  // The projection must fit the published shape exactly; if it does not, a claim would be lost.
  for (const e of records) { validate(e, schema, `${e.uid} (projected)`, errors); checkRequiredContent(e, schema, `${e.uid} (projected)`, errors); }
  for (const e of facts) { validate(e, factSchema, `${e.uid} (projected)`, errors); checkRequiredContent(e, factSchema, `${e.uid} (projected)`, errors); factChecks(e, `${e.uid} (projected)`); }
  checkMeta(pm, rail, errors);
  // form says what the page may claim about this rail's sourcing: per-claim, because a Core
  // record names a source per Rule and per link. A rail with no core/ folder gets no provenance
  // block at all, and its page says it carries one basis for the whole record.
  Object.assign(byRail.find(x => x.rail === rail), { meta: pm, records, facts, provenance: { form: "per-claim", sources: provSources, refs: provRefs, claims: provClaims, rules: provRules, governed_by: provGoverned } });
}

// dist/core.json: every record of every Core rail as stored, plus what the build computes and
// nobody writes by hand: source_class and effective_status per record, status and
// effective_status per link, and used_by (the links that point at each record).
function writeCoreJson() {
  const cutoff = minusMonths(snapshot, STALE_MONTHS);
  // A link is verified when its record is; corroborated when a source it cites as evidence
  // (a sourced_from link cites its target) is among the sources checked on the record; draft
  // otherwise. A link whose checked evidence is secondary only and older than 24 months reads
  // as a draft, the same staleness entries get.
  const linkStatus = (r, l) => {
    if (r.currency?.status === "verified") return { status: "verified", effective_status: "verified", effective_status_reason: null };
    const ev = new Set([...(l.evidence || []).map(e => e.source), ...(l.type === "sourced_from" ? [l.to] : [])]);
    const hits = (r.currency?.corroboration || []).filter(k => ev.has(k.source));
    if (!hits.length) return { status: "draft", effective_status: "draft", effective_status_reason: null };
    const ks = expandCorroboration(hits);
    const newest = ks.map(k => k.checked_on).sort().at(-1);
    if (ks.every(k => k.source_class === "secondary") && newest < cutoff) return {
      status: "corroborated", effective_status: "draft",
      effective_status_reason: `The evidence for this link was checked against secondary sources only, newest ${newest}, more than ${STALE_MONTHS} months before the corpus snapshot ${snapshot}, so the link reads as a draft until someone checks it again.`,
    };
    return { status: "corroborated", effective_status: "corroborated", effective_status_reason: null };
  };
  const rows = coreRails.flatMap(coreRecordsOf).map(r => ({ r, rels: (r.relations || []).map(l => ({ ...l, ...linkStatus(r, l) })) }));
  const usedBy = new Map();
  for (const { r, rels } of rows) for (const l of rels) {
    if (!usedBy.has(l.to)) usedBy.set(l.to, []);
    // The inverse of a link is the same link read from the other end, so an attribute the link
    // carries travels with it: a defers_to names the facet it defers on, and the record deferred
    // to lists who defers to it and about what (decision 7). No other attribute is copied.
    usedBy.get(l.to).push({ from: r.uid, type: l.type, ...("facet" in l ? { facet: l.facet } : {}), status: l.status, effective_status: l.effective_status });
  }
  const records = rows.map(({ r, rels }) => {
    const x = { ...r };
    if (r.currency) {
      const exp = expandRecord(r);
      const eff = effectiveStatus(exp);
      // A RuleSource's own source_class is the class of the document itself, not the strongest of its
      // checks; overwriting it published every source in core.json as null.
      Object.assign(x, { source_class: r.class === "RuleSource" ? r.source_class : sourceClassOf(exp), effective_status: eff.status, effective_status_reason: eff.reason, pre_rules_check: preRulesCheck(r.currency) });
    }
    x.relations = rels;
    x.used_by = usedBy.get(r.uid) || [];
    return x;
  });
  // version is Orca Core's own schema version and is not the published file format version, which
  // PROV carries as format_version alongside it.
  writeFileSync("dist/core.json", JSON.stringify({ corpus: "orca-core", version: "v1", ...PROV, license: LICENSE, rails: coreRails.map(c => c.meta.uid), classes: Object.keys(CORE.classes), relation_types: CORE.relations, records }, null, 2));
  const links = rows.reduce((n, x) => n + x.rels.length, 0);
  const lt = t => rows.reduce((n, x) => n + x.rels.filter(l => l.status === t).length, 0);
  console.log(`  core: ${records.length} Core records on ${coreRails.map(c => c.rail).join(", ")}, ${links} links (${lt("verified")} verified, ${lt("corroborated")} corroborated, ${lt("draft")} draft), written to dist/core.json`);
  // PS-4 reads these records back for the verification queue, which covers the Core Rules,
  // Exceptions and Mandates verify.mjs can mark as well as the entries and facts.
  return records;
}

// ---------- Change calendar, slice 1 (an unpublished project note, decision 1) ----------
// dist/data/upcoming.json and dist/data/upcoming.xml: every dated rail change Orca holds, derived
// from typed fields (dated), from a future ISO date named in a record's own note (mentioned), and
// from a typed or mentioned date that has arrived with nothing superseding the record yet
// (passed). expected stays empty until decision 4 (a rail's watch block) is implemented; nothing
// here invents it. One pass, no new input file (rule 8): everything is read from records already
// built above. Pure and called twice, once to write the files and once by checkUpcoming to
// recompute the same answer from the published corpus.json and core.json, so the two can never
// disagree without the build refusing to publish.
// The cache lives on the function itself, not a module-level const: the self-test harness reaches
// this function through checkPublished before this module's own top-to-bottom execution gets
// here, and a const would still be in its temporal dead zone at that point.
function gitFileDate(path) {
  gitFileDate.cache ??= new Map();
  if (gitFileDate.cache.has(path)) return gitFileDate.cache.get(path);
  let v = null;
  const r = spawnSync("git", ["log", "-1", "--format=%ad", "--date=format:%Y-%m-%d", "--", path], { encoding: "utf8" });
  if (r.status === 0 && r.stdout && r.stdout.trim()) v = r.stdout.trim();
  gitFileDate.cache.set(path, v);
  return v;
}
// A sentence naming the record is kept or unchanged names no change, the same test
// pending_changes used before this moved into the build. Drafted, redrafted, corrected and
// created are excluded too: each dates an editing act on the record itself, not a rule taking
// effect, and on this corpus they are common enough (a bulk-drafting session dates every record
// in it the same day) to swamp the real dates without the exclusion.
//
// Within a sentence that survives that, a date is read one at a time, not the whole sentence at
// once: a citation clause ("the date the BCB page, read 2026-09-24, gives") sits right next to a
// real change date in the same sentence ("in SPI production 2026-10-25, ... read 2026-09-24,
// gives"), and dropping the whole sentence would lose the real one. So a date is dropped only
// when a read, checked, fetched or drafted verb sits within CITATION_WINDOW characters of it,
// on either side (the corpus has both orders: "read 2026-09-22" and "2026-09-22 checked"); a
// verb many words away in an unrelated clause of the same long sentence (seen on rtp:participants,
// where "were not read" sits far past two real dated editions) does not reach across that gap and
// so does not exclude them. Every other future ISO date is read as a change.
//
// The verb, the window and the cache below are not module-level consts: computeUpcoming is
// reached through checkPublished, which the self-test harness calls before this module's own
// top-to-bottom execution gets here (the same reason coreClassOf and gitFileDate's cache, above,
// are not consts either), and a const would still be in its temporal dead zone at that point.
function noteDates(note, cutoff) {
  const citationVerb = /\b(read|checked|fetched|drafted)\b/i;
  const citationWindow = 20;
  const out = [];
  for (const s of String(note || "").split(/(?<=[.;])\s+/)) {
    if (/\b(keeps|unchanged|no change|drafted|redrafted|corrected|created)\b/i.test(s)) continue;
    for (const m of s.matchAll(/\b\d{4}-\d{2}-\d{2}\b/g)) {
      const d = m[0];
      if (d <= cutoff) continue;
      const near = s.slice(Math.max(0, m.index - citationWindow), Math.min(s.length, m.index + d.length + citationWindow));
      if (citationVerb.test(near)) continue;
      out.push([d, s.trim()]);
    }
  }
  return out;
}
function computeUpcoming(entries, facts, coreRecordsList, snapshot, gitDateOf, builtDate) {
  const problems = [];
  const pool = [
    ...(entries || []).map(r => ({ ...r, _rec: "reason-code" })),
    ...(facts || []).map(r => ({ ...r, _rec: "rail-fact" })),
    ...(coreRecordsList || [])
      // ReasonCode and rail-fact are already in entries/facts above, in their published shape;
      // RuleSource describes a document, not a rule, the same reason verify.mjs refuses it.
      .filter(r => coreClassOf(r) !== "ReasonCode" && coreClassOf(r) !== "rail-fact" && coreClassOf(r) !== "RuleSource")
      .map(r => ({ ...r, _rec: r.class || "record" })),
  ];
  const byUid = new Map(pool.map(r => [r.uid, r]));
  const pathOf = r => r._rec === "reason-code" ? `corpus/${r.rail}/reason-codes/${r.id}.json`
    : r._rec === "rail-fact" ? `corpus/${r.rail}/profile/${r.id}.json`
    : `corpus/${r.rail}/core/${r.id}.json`;
  const urlOf = r => (r._rec === "reason-code" || r._rec === "rail-fact") ? `data/records/${r.rail}/${r.id}.json` : "core.json";
  const fields = r => {
    const cur = r.currency || {};
    return {
      uid: r.uid, rail: r.rail, name: r.name, record_url: urlOf(r),
      effective_status: r.effective_status ?? cur.status ?? null, stored_status: cur.status ?? null,
      source_class: r.source_class ?? null,
      sources: (cur.corroboration || []).map(k => ({ url: k.source_url, class: k.source_class, checked_on: k.checked_on })),
      effective_since: cur.effective_since ?? null, effective_to: cur.effective_to ?? null,
      successor: null, note: cur.effective_note ?? null,
      updated: gitDateOf(pathOf(r)) || builtDate,
    };
  };

  // Build refusal: a typed future date on a record already superseded. Its dates are history.
  for (const r of pool) {
    const cur = r.currency || {};
    if (cur.status !== "superseded") continue;
    if (isIsoDate(cur.effective_since || "") && cur.effective_since > snapshot) problems.push(`${r.uid}: currency.status is superseded but effective_since ${cur.effective_since} is after the corpus snapshot ${snapshot}; a superseded record's dates are history, not an upcoming change`);
    if (isIsoDate(cur.effective_to || "") && cur.effective_to > snapshot) problems.push(`${r.uid}: currency.status is superseded but effective_to ${cur.effective_to} is after the corpus snapshot ${snapshot}; a superseded record's dates are history, not an upcoming change`);
  }

  // dated, kind replaced_by: a supersedes relation (Core only) whose successor's own effective_since
  // is in the future. One entry per pair, under the predecessor's identity, naming the successor;
  // the predecessor's own stops_applying and the successor's own takes_effect are suppressed so the
  // one real change is not counted three times.
  const dated = [];
  const noTakesEffect = new Set(), noStopsApplying = new Set();
  for (const r of pool) {
    for (const l of (r.relations || [])) {
      if (!l || l.type !== "supersedes") continue;
      const cur = r.currency || {};
      if (!isIsoDate(cur.effective_since || "")) { problems.push(`${r.uid}: supersedes ${l.to} but its own effective_since ${JSON.stringify(cur.effective_since)} is not an ISO date`); continue; }
      const pred = byUid.get(l.to);
      const predCur = pred ? (pred.currency || {}) : {};
      if (pred && isIsoDate(predCur.effective_to || "") && cur.effective_since < predCur.effective_to) problems.push(`${r.uid}: supersedes ${l.to}, but ${l.to}'s effective_to ${predCur.effective_to} is after ${r.uid}'s own effective_since ${cur.effective_since}`);
      if (cur.effective_since <= snapshot) continue; // already in force: history, not upcoming
      const subject = pred || r;
      dated.push({ date: cur.effective_since, kind: "replaced_by", ...fields(subject), successor: { uid: r.uid, name: r.name, effective_since: cur.effective_since, status: cur.status } });
      noTakesEffect.add(r.uid);
      if (pred) noStopsApplying.add(pred.uid);
    }
  }
  for (const r of pool) {
    const cur = r.currency || {};
    if (cur.status === "superseded") continue;
    if (isIsoDate(cur.effective_since || "") && cur.effective_since > snapshot && !noTakesEffect.has(r.uid)) dated.push({ date: cur.effective_since, kind: "takes_effect", ...fields(r) });
    if (isIsoDate(cur.effective_to || "") && cur.effective_to > snapshot && !noStopsApplying.has(r.uid)) dated.push({ date: cur.effective_to, kind: "stops_applying", ...fields(r) });
  }
  dated.sort((a, b) => a.date < b.date ? -1 : a.date > b.date ? 1 : a.uid < b.uid ? -1 : 1);

  // mentioned: a future ISO date in effective_note the record has no typed entry for. One entry
  // per (record, date), which is how the proposal's inventory counted them.
  //
  // "No typed entry for that date" is read from every record's own currency, not from the dated
  // array above: a supersedes pair's successor is deliberately kept out of dated on its own (it
  // is folded into the pair's one replaced_by entry instead), so building this from dated alone
  // let the successor's own effective_since, restated in its own note, leak through as a second,
  // spurious mentioned entry for the same change (found on the Same Day ceiling successor and
  // three pix *-from-2026 Rule successors once pix's typed pair landed). A successor already
  // named in a replaced_by entry is suppressed a second, explicit way below, for that entry's own
  // date specifically, in case a successor's typed date and its replaced_by date ever differ.
  const typedDates = new Map();
  const addTyped = (uid, date) => { if (!typedDates.has(uid)) typedDates.set(uid, new Set()); typedDates.get(uid).add(date); };
  for (const r of pool) {
    const cur = r.currency || {};
    if (isIsoDate(cur.effective_since || "")) addTyped(r.uid, cur.effective_since);
    if (isIsoDate(cur.effective_to || "")) addTyped(r.uid, cur.effective_to);
  }
  for (const d of dated) if (d.kind === "replaced_by") addTyped(d.successor.uid, d.successor.effective_since);
  const mentioned = [];
  for (const r of pool) {
    const cur = r.currency || {};
    if (cur.status === "superseded") continue;
    const already = typedDates.get(r.uid) || new Set();
    const seen = new Set();
    for (const [date, sentence] of noteDates(cur.effective_note, snapshot)) {
      if (already.has(date) || seen.has(date)) continue;
      seen.add(date);
      mentioned.push({ date, kind: "mentioned", ...fields(r), read_from: sentence });
    }
  }
  mentioned.sort((a, b) => a.date < b.date ? -1 : a.date > b.date ? 1 : a.uid < b.uid ? -1 : 1);

  // passed: a typed effective_to, or a supersedes successor's effective_since, on or before the
  // snapshot, whose record is still not superseded: a stated end that arrived with nothing
  // recorded to replace it, the watch's own debt.
  //
  // Deliberately narrower than "any note-mentioned date now in the past": ordinary prose in
  // effective_note restates a record's own long-past effective_since ("took force 2015-09-18"),
  // names the date a source was read, or otherwise carries a date that is not a promise of a
  // future change. Reading every such date the way mentioned reads a future one (there almost
  // nothing else a future ISO date in prose could be) is not safe once the date is allowed to be
  // in the past: on this corpus it produced thousands of entries, nearly all of them ordinary
  // narration, not debt. A note-mentioned date that slips by therefore leaves the mentioned list
  // (it is no longer future) without moving to passed; that gap is real and stays open, in
  // keeping with section 6 of the proposal: the note tiers rest on a regex over prose and are
  // wrong in the ways prose is. passed stays reliable by resting only on typed fields.
  const passed = [];
  const passedSeen = new Set();
  const addPassed = (r, date, extra) => {
    const key = `${extra.kind}|${r.uid}|${date}`;
    if (passedSeen.has(key)) return;
    passedSeen.add(key);
    passed.push({ date, ...fields(r), ...extra });
  };
  for (const r of pool) {
    const cur = r.currency || {};
    if (cur.status === "superseded") continue;
    if (isIsoDate(cur.effective_to || "") && cur.effective_to <= snapshot) addPassed(r, cur.effective_to, { kind: "stops_applying" });
  }
  for (const r of pool) {
    for (const l of (r.relations || [])) {
      if (!l || l.type !== "supersedes") continue;
      const cur = r.currency || {};
      if (!isIsoDate(cur.effective_since || "") || cur.effective_since > snapshot) continue;
      const pred = byUid.get(l.to);
      if (pred && (pred.currency || {}).status !== "superseded") addPassed(pred, cur.effective_since, { kind: "replaced_by", successor: { uid: r.uid, name: r.name, effective_since: cur.effective_since, status: cur.status } });
    }
  }
  passed.sort((a, b) => a.date < b.date ? -1 : a.date > b.date ? 1 : a.uid < b.uid ? -1 : 1);

  return { dated, mentioned, passed, expected: [], problems };
}
function upcomingAtom(upcoming, builtDate) {
  const year = builtDate.slice(0, 4);
  const feedId = `tag:orcacompass.com,${year}:orca/upcoming`;
  const items = [...upcoming.dated, ...upcoming.mentioned];
  const entry = it => {
    const id = `tag:orcacompass.com,${year}:orca/upcoming/${it.uid}/${it.date}`;
    const title = `${it.kind}: ${it.name} (${it.rail})`;
    const content = [
      it.note,
      it.kind === "mentioned" ? `Date read from the record's own note, not from a typed field: "${it.read_from}"` : null,
      it.successor ? `Successor ${it.successor.uid} (${it.successor.status}), effective ${it.successor.effective_since}.` : null,
      `Trust: ${it.effective_status}${it.source_class ? `, ${it.source_class}` : ""}.`,
    ].filter(Boolean).join(" ");
    return `  <entry>
    <id>${esc(id)}</id>
    <title>${esc(title)}</title>
    <updated>${esc(it.updated)}T00:00:00Z</updated>
    <published>${esc(it.date)}T00:00:00Z</published>
    <link href="${esc(it.record_url)}"/>
    <content type="text">${esc(content)}</content>
  </entry>`;
  };
  return `<?xml version="1.0" encoding="UTF-8"?>
<feed xmlns="http://www.w3.org/2005/Atom">
  <id>${esc(feedId)}</id>
  <title>Orca: upcoming rail changes</title>
  <subtitle>Every dated rail change Orca holds, from typed fields and from a date named in a record's own note. This is a list of what Orca holds, not a claim that it is complete.</subtitle>
  <updated>${esc(builtDate)}T00:00:00Z</updated>
  <link rel="self" href="upcoming.xml"/>
${items.map(entry).join("\n")}
</feed>
`;
}
function upcomingSection(upcoming) {
  const b = n => `<b>${n}</b>`;
  const shown = upcoming.dated.slice(0, 12);
  const row = it => `<div class="drow"><span class="dnm">${esc(it.rail)}: ${esc(it.name)}</span>
<span class="dct" data-upc="${esc(it.uid)}">${esc(it.date)}, ${esc(it.kind)}${it.successor ? `, replaced by ${esc(it.successor.uid)}` : ""}; ${esc(it.effective_status)}${it.source_class ? `, ${esc(it.source_class)}` : ""}</span></div>`;
  return `<div class="dblk">
<h3>Coming up</h3>
<p class="dkey" id="d-upc-head"><b>${upcoming.dated.length}</b> dated change${upcoming.dated.length === 1 ? "" : "s"} Orca holds a typed date for, next ${shown.length} shown.</p>
${shown.map(row).join("\n")}
<p class="dkey" id="d-upc-mentioned"><b>${upcoming.mentioned.length}</b> more date${upcoming.mentioned.length === 1 ? "" : "s"} named only in a record's own note, not yet a typed field.</p>
<p class="dkey" id="d-upc-passed"><b>${upcoming.passed.length}</b> date${upcoming.passed.length === 1 ? "" : "s"} has passed with nothing superseding the record yet.</p>
<p class="dnote">The full list, with sources and trust, is in <a href="data/upcoming.json">upcoming.json</a> and as an Atom feed at <a href="data/upcoming.xml">upcoming.xml</a>. This is what Orca holds a date for, not a claim that every rail change is here.</p>
</div>`;
}

const errors = [];

// Checks every rail fact has, in either form. A Core fact has no details[] (its Rules carry the
// lines), so the detail loop finds nothing to check there.
function factChecks(r, file) {
  if (r.id && r.facet && r.id.split("@")[0] !== r.facet) errors.push(`${file}: id ${r.id} does not name its facet ${r.facet}`);
  for (const [i, d] of (r.details || []).entries()) {
    if (!String(d.citation || "").trim()) errors.push(`${file}: details[${i}] (${d.label}) needs a citation naming the section or instrument it rests on`);
    if (!String(d.value || "").trim()) errors.push(`${file}: details[${i}] (${d.label}) has no value`);
  }
  for (const [i, e] of (r.exceptions || []).entries()) {
    if (!String(e).trim()) errors.push(`${file}: exceptions[${i}] is empty; write "none known" when there are none`);
  }
  facetChecks(r, file);
}
// Held by a fact and, in Core form, by any Rule carrying the same facet.
function facetChecks(r, file) {
  // Orca's reading of where a rule leaves judgment to a bank or a person is never high confidence.
  if (r.facet === "decision-points" && r.basis?.confidence === "high") errors.push(`${file}: the decision-points facet caps at medium confidence`);
  // Limits move faster than rules, so this one must say when it started.
  if (r.facet === "limits" && !isIsoDate(r.currency?.effective_since || "")) errors.push(`${file}: the limits facet needs an ISO effective_since date, got ${JSON.stringify(r.currency?.effective_since)}`);
}
function oneCurrentPerFacet(facts, rail) {
  const facetsSeen = new Set();
  for (const f of facts) {
    if (String(f.id).includes("@")) continue;
    if (facetsSeen.has(f.facet)) errors.push(`${rail}/profile: facet ${f.facet} has more than one current record`);
    facetsSeen.add(f.facet);
  }
}

// OC-5, the competency harness. competency/<rail>.json holds a rail's practitioner question bank
// (OC-1). Once graded, every question carries coverage (yes, partial or no), answer, answered_by
// (the uids that carry the answer), gap, rests_on_draft and graded_on, and coverage_summary holds
// the counts. The build refuses an answered_by uid that resolves to nothing and a stored summary
// that disagrees with the grades, and prints one coverage line per bank. Nothing here reaches
// dist/: publishing coverage is a later item (PS-7). A record's tier moving after grading never
// fails the build; the line says how many grades that leaves out of date.
const COVERAGE = ["yes", "partial", "no"];
// Coverage is (yes + half of partial) / total, as a percentage rounded half up to one decimal,
// computed in integers so every reader of the file gets the same number.
function coveragePercent(y, p, t) {
  if (!t) return 0;
  const n = (2 * y + p) * 1000, d = 2 * t;
  return Math.floor((2 * n + d) / (2 * d)) / 10;
}
// The summary recomputed from the per-question grades. by_class counts, for each Orca Core class,
// the yes and partial questions it helps answer: direct when an answered_by record is of that
// class, via_links when it is or is one link (a relation, or a fact's listed Rule) away from one.
function competencySummary(bank, lookup) {
  const qs = bank.questions;
  const tally = xs => {
    const c = k => xs.filter(q => q.coverage === k).length;
    return { questions: xs.length, yes: c("yes"), partial: c("partial"), no: c("no"), coverage_percent: coveragePercent(c("yes"), c("partial"), xs.length) };
  };
  const reach = (q, via) => {
    const s = new Set(q.answered_by);
    if (via) for (const u of q.answered_by) for (const t of lookup(u)?.links || []) s.add(t);
    return s;
  };
  const usage = via => Object.fromEntries(Object.keys(CORE.classes).map(c => [c, qs.filter(q => q.coverage !== "no" && [...reach(q, via)].some(u => lookup(u)?.cls === c)).length]));
  return {
    graded_on: qs.map(q => q.graded_on).sort().at(-1),
    ...tally(qs),
    rests_on_draft: qs.filter(q => q.rests_on_draft === true).length,
    by_cluster: Object.fromEntries((bank.clusters || []).map(c => [c.id, tally(qs.filter(q => q.cluster === c.id))])),
    by_asker: Object.fromEntries([...new Set(qs.flatMap(q => q.asker || []))].sort().map(a => [a, tally(qs.filter(q => (q.asker || []).includes(a)))])),
    by_class: { direct: usage(false), via_links: usage(true) },
  };
}
// The first path at which two JSON values differ, ignoring key order, or null.
function firstDiff(a, b, p = "") {
  if (a && b && typeof a === "object" && typeof b === "object" && Array.isArray(a) === Array.isArray(b)) {
    for (const k of new Set([...Object.keys(a), ...Object.keys(b)])) { const d = firstDiff(a[k], b[k], `${p}.${k}`); if (d) return d; }
    return null;
  }
  return a === b ? null : `${p || "(root)"}: stored ${JSON.stringify(a)}, grades give ${JSON.stringify(b)}`;
}
// Checks every bank in competency/ against the corpus; returns the graded banks for the
// coverage line. lookup(uid) -> { cls, links, r } or null.
function checkCompetency(lookup, railIds) {
  const banks = [];
  if (!existsSync("competency")) return banks;
  for (const name of readdirSync("competency").filter(n => n.endsWith(".json")).sort()) {
    const where = `competency/${name}`;
    const text = readFileSync(join("competency", name), "utf8");
    let bank;
    try { bank = JSON.parse(text); } catch (e) { errors.push(`${where}: not valid JSON (${e.message})`); continue; }
    if (text.includes("—")) errors.push(`${where}: contains an em dash`);
    const rail = name.replace(/\.json$/, "");
    if (bank.rail !== rail) errors.push(`${where}: rail ${JSON.stringify(bank.rail)} does not match the file name`);
    if (!railIds.includes(rail)) errors.push(`${where}: ${rail} is not a rail in corpus/`);
    const qs = Array.isArray(bank.questions) ? bank.questions : [];
    if (!qs.length) { errors.push(`${where}: no questions`); continue; }
    const graded = qs.filter(q => "coverage" in q);
    if (!graded.length && !("coverage_summary" in bank)) { banks.push({ rail, bank, graded: false }); continue; }
    if (graded.length !== qs.length) errors.push(`${where}: ${graded.length} of ${qs.length} questions are graded; grade every question or none`);
    if (!("coverage_summary" in bank)) errors.push(`${where}: graded questions but no coverage_summary`);
    const clusters = new Set((bank.clusters || []).map(c => c.id));
    const before = errors.length;
    for (const q of qs) {
      const at = `${where}: ${q.id}`;
      if (!COVERAGE.includes(q.coverage)) { errors.push(`${at}: coverage ${JSON.stringify(q.coverage)} is not one of ${COVERAGE.join(", ")}`); continue; }
      if (!clusters.has(q.cluster)) errors.push(`${at}: cluster ${JSON.stringify(q.cluster)} is not in clusters`);
      if (!isIsoDate(q.graded_on)) errors.push(`${at}: graded_on ${JSON.stringify(q.graded_on)} is not an ISO date`);
      if (typeof q.rests_on_draft !== "boolean") errors.push(`${at}: rests_on_draft must be true or false`);
      if (!Array.isArray(q.answered_by)) { errors.push(`${at}: answered_by must be a list of uids`); continue; }
      if (new Set(q.answered_by).size !== q.answered_by.length) errors.push(`${at}: answered_by names a uid twice`);
      for (const u of q.answered_by) if (!lookup(u)) errors.push(`${at}: answered_by ${u} names no record in the corpus`);
      const text = v => typeof v === "string" && v.trim() !== "";
      if (q.coverage === "no") {
        if (q.answered_by.length) errors.push(`${at}: coverage no, yet answered_by names records; a record that is only related does not answer`);
        if (q.answer !== null) errors.push(`${at}: coverage no carries no answer (null)`);
        if (q.rests_on_draft) errors.push(`${at}: coverage no cannot rest on draft records`);
      } else {
        if (!q.answered_by.length) errors.push(`${at}: coverage ${q.coverage} needs the uids that carry the answer in answered_by`);
        if (!text(q.answer)) errors.push(`${at}: coverage ${q.coverage} needs the answer, in the corpus's words`);
      }
      if (q.coverage === "yes") {
        if (q.gap !== null) errors.push(`${at}: coverage yes has no gap (null)`);
        if (q.rests_on_draft) errors.push(`${at}: coverage yes cannot rest on draft records; an answer from drafts is partial`);
      } else if (!text(q.gap)) errors.push(`${at}: coverage ${q.coverage} needs a one line gap naming what is missing`);
    }
    if (errors.length !== before || !("coverage_summary" in bank)) continue;
    // --write-competency-summary rewrites a stale summary from the grades (for merging parallel regrades); it never changes a grade.
    if (process.argv.includes("--write-competency-summary")) {
      bank.coverage_summary = competencySummary(bank, lookup);
      writeFileSync(join("competency", name), JSON.stringify(bank, null, text.match(/^\{\n( +)/)?.[1].length || 1) + "\n");
    }
    const d = firstDiff(bank.coverage_summary, competencySummary(bank, lookup), "coverage_summary");
    if (d) errors.push(`${where}: coverage_summary disagrees with the per-question grades at ${d}; recompute it from the grades`);
    banks.push({ rail, bank, graded: true });
  }
  return banks;
}

// OC-6, the source-conflict register. corpus/conflicts.json lists every place where public sources
// disagree on a claim the corpus makes: the question, the records it touches, each side with its
// sources (a RuleSource uid, or a URL with title and class, plus the section and who read it when),
// and a status. resolved and superseded carry the resolution and the text that settles it, at least
// one of which is not secondary; unresolved carries what would settle it instead. The build refuses
// a record or RuleSource uid that resolves to nothing, and prints one line of counts. Published as
// dist/conflicts.json (the maintainer, 2026-09-19); see the OC-6 block before llms.txt below.
const CONFLICT_STATUS = ["resolved", "unresolved", "superseded"];
// lookup(uid) -> { cls, ... } or null, over entries, facts and Core records alike.
function checkConflicts(lookup, ruleSourceByUrl) {
  const where = "corpus/conflicts.json";
  if (!existsSync(where)) return null;
  const text = readFileSync(where, "utf8");
  let reg;
  try { reg = JSON.parse(text); } catch (e) { errors.push(`${where}: not valid JSON (${e.message})`); return null; }
  if (text.includes("—")) errors.push(`${where}: contains an em dash`);
  const list = Array.isArray(reg.conflicts) ? reg.conflicts : null;
  if (!list) { errors.push(`${where}: conflicts must be a list`); return null; }
  const said = v => typeof v === "string" && v.trim() !== "";
  // Every sentence is Orca's own: no pasted source text, no pointer outside the register.
  const prose = (v, at) => {
    if (!said(v)) { errors.push(`${at}: must be non-empty text`); return; }
    if (/["“”]/.test(v)) errors.push(`${at}: quotes its source; say what it says in your own words (rule 3)`);
    const low = v.toLowerCase();
    for (const p of BANNED_PHRASES) if (low.includes(p)) errors.push(`${at}: contains out-of-record phrase "${p}"`);
  };
  const KEYS = ["id", "question", "records", "sides", "status", "resolution", "open", "logged_on", "logged_by"];
  const SRC_KEYS = ["source", "url", "title", "class", "section", "read_on", "read_by"];
  const classOf = s => s.source ? lookup(s.source)?.r?.source_class : s.class;
  const checkSource = (s, at) => {
    if (!s || typeof s !== "object") { errors.push(`${at}: must be an object`); return; }
    for (const k of Object.keys(s)) if (!SRC_KEYS.includes(k)) errors.push(`${at}: unknown key ${k}`);
    if (("source" in s) === ("url" in s)) { errors.push(`${at}: names its document by exactly one of source (a RuleSource uid) or url`); return; }
    if ("source" in s) {
      const hit = lookup(s.source);
      if (!hit) errors.push(`${at}: source ${s.source} names no record in the corpus`);
      else if (hit.cls !== "RuleSource") errors.push(`${at}: source ${s.source} is a ${hit.cls}, not a RuleSource`);
      for (const k of ["title", "class"]) if (k in s) errors.push(`${at}: ${k} belongs on the RuleSource, not beside its uid`);
    } else {
      if (typeof s.url !== "string" || !/^https?:\/\/[^\s/]+\.[^\s]+$/.test(s.url)) errors.push(`${at}: url ${JSON.stringify(s.url)} is not a real http(s) URL`);
      else if (ruleSourceByUrl.has(s.url)) errors.push(`${at}: url is held by RuleSource ${ruleSourceByUrl.get(s.url)}; cite it by that uid`);
      prose(s.title, `${at}.title`);
      if (!SOURCE_CLASSES.includes(s.class)) errors.push(`${at}: class ${JSON.stringify(s.class)} is not one of ${SOURCE_CLASSES.join(", ")}`);
    }
    prose(s.section, `${at}.section`);
    if (!isIsoDate(s.read_on)) errors.push(`${at}: read_on ${JSON.stringify(s.read_on)} is not an ISO date; nothing is cited unread`);
    if (!said(s.read_by)) errors.push(`${at}: read_by names who opened and read it`);
  };
  const ids = new Set();
  const affected = new Set();
  for (const [i, c] of list.entries()) {
    const at = `${where}: ${c && c.id ? c.id : `conflicts[${i}]`}`;
    if (!c || typeof c !== "object") { errors.push(`${at}: must be an object`); continue; }
    for (const k of Object.keys(c)) if (!KEYS.includes(k)) errors.push(`${at}: unknown key ${k}`);
    if (typeof c.id !== "string" || !/^[a-z0-9]+(-[a-z0-9]+)*$/.test(c.id)) errors.push(`${at}: id must be a lowercase slug`);
    else if (ids.has(c.id)) errors.push(`${at}: id is used twice`);
    else ids.add(c.id);
    prose(c.question, `${at}: question`);
    if (!Array.isArray(c.records) || !c.records.length) errors.push(`${at}: records must list the uids the conflict touches`);
    else for (const u of c.records) {
      if (!lookup(u)) errors.push(`${at}: records ${u} names no record in the corpus`);
      else affected.add(u);
    }
    if (!Array.isArray(c.sides) || c.sides.length < 2) errors.push(`${at}: a conflict has at least two sides`);
    else c.sides.forEach((side, j) => {
      const sat = `${at}: sides[${j}]`;
      prose(side && side.position, `${sat}.position`);
      if (!Array.isArray(side?.sources) || !side.sources.length) errors.push(`${sat}: needs at least one source`);
      else side.sources.forEach((s, k) => checkSource(s, `${sat}.sources[${k}]`));
      for (const k of Object.keys(side || {})) if (!["position", "sources"].includes(k)) errors.push(`${sat}: unknown key ${k}`);
    });
    if (!CONFLICT_STATUS.includes(c.status)) { errors.push(`${at}: status ${JSON.stringify(c.status)} is not one of ${CONFLICT_STATUS.join(", ")}`); continue; }
    if (c.status === "unresolved") {
      if (c.resolution !== null) errors.push(`${at}: unresolved carries no resolution (null)`);
      prose(c.open, `${at}: open (what would settle it)`);
    } else {
      if (c.open !== null) errors.push(`${at}: ${c.status} leaves open null`);
      const r = c.resolution;
      if (!r || typeof r !== "object") { errors.push(`${at}: ${c.status} needs a resolution`); continue; }
      for (const k of Object.keys(r)) if (!["finding", "sources", "on"].includes(k)) errors.push(`${at}: resolution: unknown key ${k}`);
      prose(r.finding, `${at}: resolution.finding`);
      if (!isIsoDate(r.on)) errors.push(`${at}: resolution.on ${JSON.stringify(r.on)} is not an ISO date`);
      if (!Array.isArray(r.sources) || !r.sources.length) errors.push(`${at}: resolution needs the text that settles it`);
      else {
        r.sources.forEach((s, k) => checkSource(s, `${at}: resolution.sources[${k}]`));
        if (!r.sources.some(s => s && ["authoritative_primary", "public_primary"].includes(classOf(s)))) errors.push(`${at}: resolution rests on secondary sources only; a guide cannot settle what the authority's text does not`);
      }
    }
    if (!isIsoDate(c.logged_on)) errors.push(`${at}: logged_on ${JSON.stringify(c.logged_on)} is not an ISO date`);
    if (!said(c.logged_by)) errors.push(`${at}: logged_by names who logged it`);
  }
  const n = s => list.filter(c => c && c.status === s).length;
  return { list, total: list.length, resolved: n("resolved"), unresolved: n("unresolved"), superseded: n("superseded"), records: affected.size };
}

// OC-9, the ISO 20022 crosswalk. corpus/iso20022-crosswalk.json maps each Orca Core class and
// individual records to the nearest ISO 20022 concept: an external code (checked against the
// code lists of the edition the file records), a whole code set, or a message and element named
// in a public implementation guide. relation is exact, broader, narrower, related or none; a none
// holds no ISO target but NARR, the narrative fallback, so a gap is written down rather than left
// out. The build refuses a uid that resolves to nothing, a code not in the recorded edition, a
// source cited unread, and prints one line of counts. Every mapping is draft; nothing reaches dist/.
const XW_RELATIONS = ["exact", "broader", "narrower", "related", "none"];
// The class list is the schema's, so a class added to Orca Core needs a crosswalk row before the
// build will pass: a new class must say where it sits against ISO 20022, if only relation none.
const CORE_CLASSES = Object.keys(CORE.classes);
function checkCrosswalk(lookup, ruleSourceByUrl, entries) {
  const where = "corpus/iso20022-crosswalk.json";
  if (!existsSync(where)) return null;
  const text = readFileSync(where, "utf8");
  let xw;
  try { xw = JSON.parse(text); } catch (e) { errors.push(`${where}: not valid JSON (${e.message})`); return null; }
  if (text.includes("—")) errors.push(`${where}: contains an em dash`);
  const said = v => typeof v === "string" && v.trim() !== "";
  const prose = (v, at) => {
    if (!said(v)) { errors.push(`${at}: must be non-empty text`); return; }
    if (/["“”]/.test(v)) errors.push(`${at}: quotes its source; say what it says in your own words (rule 3)`);
    const low = v.toLowerCase();
    for (const p of BANNED_PHRASES) if (low.includes(p)) errors.push(`${at}: contains out-of-record phrase "${p}"`);
  };
  const keys = (o, allowed, at) => { for (const k of Object.keys(o)) if (!allowed.includes(k)) errors.push(`${at}: unknown key ${k}`); };
  if (!xw || typeof xw !== "object") { errors.push(`${where}: must be an object`); return null; }
  keys(xw, ["about", "quality", "code_sets", "sources", "classes", "records"], where);
  prose(xw.about, `${where}: about`);
  if (xw.quality !== "draft") errors.push(`${where}: quality must be draft; every mapping is agent-drafted until a validator process exists for crosswalks`);

  // Sources: each opened and read, named once, cited by id (or by RuleSource uid).
  const srcs = new Map();
  if (!Array.isArray(xw.sources)) errors.push(`${where}: sources must be a list`);
  else xw.sources.forEach((s, i) => {
    const at = `${where}: sources[${i}]${s && s.id ? ` (${s.id})` : ""}`;
    if (!s || typeof s !== "object") { errors.push(`${at}: must be an object`); return; }
    if (typeof s.id !== "string" || !/^[a-z0-9]+(-[a-z0-9]+)*$/.test(s.id)) errors.push(`${at}: id must be a lowercase slug`);
    else if (srcs.has(s.id)) errors.push(`${at}: id is used twice`);
    else srcs.set(s.id, s);
    // A document the corpus already holds as a RuleSource is cited by its uid; its url, title and class live there.
    if ("source" in s) {
      keys(s, ["id", "source", "read_on", "read_by"], at);
      const hit = [...coreIndex.values()].find(x => x.r.uid === s.source);
      if (!hit || hit.cls !== "RuleSource") errors.push(`${at}: source ${JSON.stringify(s.source)} is not a RuleSource uid`);
      else { s.url = hit.r.url; s.class = hit.r.source_class; }
      if (!isIsoDate(s.read_on)) errors.push(`${at}: read_on ${JSON.stringify(s.read_on)} is not an ISO date; nothing is cited unread`);
      if (!said(s.read_by)) errors.push(`${at}: read_by names who opened and read it`);
      return;
    }
    keys(s, ["id", "url", "title", "class", "read_on", "read_by"], at);
    if (typeof s.url !== "string" || !/^https?:\/\/[^\s/]+\.[^\s]+$/.test(s.url)) errors.push(`${at}: url ${JSON.stringify(s.url)} is not a real http(s) URL`);
    else if (ruleSourceByUrl.has(s.url)) errors.push(`${at}: url is held by RuleSource ${ruleSourceByUrl.get(s.url)}; cite it by that uid`);
    prose(s.title, `${at}.title`);
    if (!SOURCE_CLASSES.includes(s.class)) errors.push(`${at}: class ${JSON.stringify(s.class)} is not one of ${SOURCE_CLASSES.join(", ")}`);
    if (!isIsoDate(s.read_on)) errors.push(`${at}: read_on ${JSON.stringify(s.read_on)} is not an ISO date; nothing is cited unread`);
    if (!said(s.read_by)) errors.push(`${at}: read_by names who opened and read it`);
  });

  // The external code sets, by edition: the codes only, as the recorded edition lists them.
  const cs = xw.code_sets;
  const sets = new Map();
  if (!cs || typeof cs !== "object") errors.push(`${where}: code_sets must be an object`);
  else {
    const at = `${where}: code_sets`;
    keys(cs, ["edition", "source", "file", "sha256_of_zip", "note", "sets"], at);
    if (typeof cs.edition !== "string" || !/^[1-4]Q\d{4}$/.test(cs.edition)) errors.push(`${at}: edition ${JSON.stringify(cs.edition)} is not an ISO release such as 2Q2026`);
    const src = srcs.get(cs.source);
    if (!src) errors.push(`${at}: source ${JSON.stringify(cs.source)} names no entry in sources`);
    else if (src.class !== "authoritative_primary") errors.push(`${at}: source ${cs.source} must be the ISO registration authority's own file (authoritative_primary)`);
    prose(cs.file, `${at}.file`);
    if (typeof cs.sha256_of_zip !== "string" || !/^[0-9a-f]{64}$/.test(cs.sha256_of_zip)) errors.push(`${at}: sha256_of_zip must be the 64 hex digit digest of the file read`);
    prose(cs.note, `${at}.note`);
    if (!cs.sets || typeof cs.sets !== "object" || !Object.keys(cs.sets).length) errors.push(`${at}: sets must name at least one code set`);
    else for (const [name, list] of Object.entries(cs.sets)) {
      if (!/^External[A-Za-z]+\d+Code$/.test(name)) errors.push(`${at}.sets: ${name} is not an ISO external code set name`);
      if (!Array.isArray(list) || !list.length || list.some(c => typeof c !== "string" || !/^[A-Z0-9]{1,35}$/.test(c))) { errors.push(`${at}.sets.${name}: must be a list of codes`); continue; }
      if (new Set(list).size !== list.length) errors.push(`${at}.sets.${name}: a code is listed twice`);
      sets.set(name, new Set(list));
    }
  }
  const edition = cs && cs.edition;

  const checkTarget = (t, at) => {
    if (!t || typeof t !== "object") { errors.push(`${at}: must be an object`); return; }
    keys(t, ["code_set", "code", "message", "element"], at);
    if (("code_set" in t) === ("message" in t)) { errors.push(`${at}: names exactly one of code_set or message`); return; }
    if ("code_set" in t) {
      if ("element" in t) errors.push(`${at}: element belongs with a message, not a code set`);
      const set = sets.get(t.code_set);
      if (!set) { errors.push(`${at}: code set ${t.code_set} is not among code_sets.sets`); return; }
      if ("code" in t && !set.has(t.code)) errors.push(`${at}: ${t.code} is not in ${t.code_set} (edition ${edition})`);
    } else {
      if ("code" in t) errors.push(`${at}: code belongs with a code set, not a message`);
      if (typeof t.message !== "string" || !/^[a-z]{4}\.\d{3}$/.test(t.message)) errors.push(`${at}: message ${JSON.stringify(t.message)} is not an ISO 20022 message identifier such as pacs.004`);
      if ("element" in t && (typeof t.element !== "string" || !/^[A-Z][A-Za-z0-9]*$/.test(t.element))) errors.push(`${at}: element ${JSON.stringify(t.element)} is not an ISO element name`);
    }
  };
  const isNarr = t => t && t.code === "NARR" && !("message" in t);
  const checkMapping = (m, at) => {
    if (!XW_RELATIONS.includes(m.relation)) errors.push(`${at}: relation ${JSON.stringify(m.relation)} is not one of ${XW_RELATIONS.join(", ")}`);
    if (!Array.isArray(m.iso)) errors.push(`${at}: iso must be a list (empty for a gap)`);
    else {
      m.iso.forEach((t, k) => checkTarget(t, `${at}: iso[${k}]`));
      if (m.relation === "none" && m.iso.some(t => !isNarr(t))) errors.push(`${at}: relation none holds no ISO target but the narrative fallback NARR`);
      if (m.relation !== "none" && XW_RELATIONS.includes(m.relation) && (!m.iso.length || m.iso.every(isNarr))) errors.push(`${at}: relation ${m.relation} needs an ISO target other than NARR; a gap is relation none`);
    }
    if (!Array.isArray(m.sources)) errors.push(`${at}: sources must be a list`);
    else {
      m.sources.forEach((s, k) => {
        const sat = `${at}: sources[${k}]`;
        if (!s || typeof s !== "object") { errors.push(`${sat}: must be an object`); return; }
        keys(s, ["source", "section"], sat);
        if (typeof s.source === "string" && s.source.includes(":")) {
          const hit = lookup(s.source);
          if (!hit) errors.push(`${sat}: source ${s.source} names no record in the corpus`);
          else if (hit.cls !== "RuleSource") errors.push(`${sat}: source ${s.source} is a ${hit.cls}, not a RuleSource`);
        } else if (!srcs.has(s.source)) errors.push(`${sat}: source ${JSON.stringify(s.source)} names no entry in sources`);
        prose(s.section, `${sat}.section`);
      });
      if (m.relation !== "none" && !m.sources.length) errors.push(`${at}: a mapping cites at least one source`);
    }
    prose(m.note, `${at}: note`);
  };

  const cls = Array.isArray(xw.classes) ? xw.classes : (errors.push(`${where}: classes must be a list`), []);
  const seenCls = new Set();
  cls.forEach((m, i) => {
    const at = `${where}: classes[${i}]${m && m.class ? ` (${m.class})` : ""}`;
    if (!m || typeof m !== "object") { errors.push(`${at}: must be an object`); return; }
    keys(m, ["class", "relation", "iso", "sources", "note"], at);
    if (!CORE_CLASSES.includes(m.class)) errors.push(`${at}: class ${JSON.stringify(m.class)} is not an Orca Core class`);
    else if (seenCls.has(m.class)) errors.push(`${at}: class is mapped twice`);
    else seenCls.add(m.class);
    checkMapping(m, at);
  });
  const missing = CORE_CLASSES.filter(c => !seenCls.has(c));
  if (missing.length) errors.push(`${where}: classes leaves out ${missing.join(", ")}; map every Orca Core class, with relation none for a gap`);

  const recs = Array.isArray(xw.records) ? xw.records : (errors.push(`${where}: records must be a list`), []);
  const seen = new Set();
  const listed = [];
  recs.forEach((m, i) => {
    const at = `${where}: ${m && m.orca ? m.orca : `records[${i}]`}`;
    if (!m || typeof m !== "object") { errors.push(`${at}: must be an object`); return; }
    keys(m, ["orca", "relation", "iso", "sources", "note"], at);
    const hit = typeof m.orca === "string" ? lookup(m.orca) : null;
    if (!hit) errors.push(`${at}: orca ${JSON.stringify(m.orca)} names no record in the corpus`);
    else if (!CORE_CLASSES.includes(hit.cls)) errors.push(`${at}: orca names a ${hit.cls}; the crosswalk maps Core records`);
    if (seen.has(m.orca)) errors.push(`${at}: mapped twice`);
    seen.add(m.orca);
    checkMapping(m, at);
    // A code pairing that no guide documents rests on Orca's reading of the ISO list alone, and says so.
    if (hit && hit.cls === "ReasonCode" && m.relation !== "none" && Array.isArray(m.sources) && m.sources.every(s => srcs.get(s?.source)?.class === "authoritative_primary" && s?.source === cs?.source) && !(typeof m.note === "string" && m.note.includes("[Inference"))) {
      errors.push(`${at}: a code pairing resting on the ISO list alone is Orca's own reading; mark the note [Inference]`);
    }
    if (hit) listed.push({ uid: m.orca, cls: hit.cls, relation: m.relation });
  });

  // Coverage of the codes of every rail the crosswalk touches: gaps are counted, never a failure,
  // so a watch that adds a new code still builds.
  const railsIn = new Set(listed.map(x => x.uid.split(":")[0]));
  const codesIn = entries.filter(e => railsIn.has(e.rail) && e.kind !== "rail-fact" && e.currency?.status !== "superseded");
  const byRel = r => listed.filter(x => x.relation === r).length;
  const codeRows = listed.filter(x => x.cls === "ReasonCode");
  return {
    edition, classes: seenCls.size, records: listed.length,
    rel: Object.fromEntries(XW_RELATIONS.map(r => [r, byRel(r)])),
    codesListed: codeRows.length, codesTotal: codesIn.length, codesMapped: codeRows.filter(x => x.relation !== "none").length,
    codesExact: codeRows.filter(x => x.relation === "exact").length, rails: [...railsIn].sort(),
    // Per rail, because a rail whose codes are values inside a code set has none of its own to
    // count: saying "pix, us-ach codes 90 of 90" would credit pix with a coverage it does not have.
    codeRails: [...railsIn].sort().map(r => {
      const rows = codeRows.filter(x => x.uid.split(":")[0] === r);
      return {
        rail: r, listed: rows.length, total: codesIn.filter(e => e.rail === r).length,
        mapped: rows.filter(x => x.relation !== "none").length, exact: rows.filter(x => x.relation === "exact").length,
      };
    }),
  };
}

// A merge that left conflict markers in a doc or record must never ship: refuse any line that opens or closes one.
{
  const walk = d => readdirSync(d, { withFileTypes: true }).flatMap(e => e.isDirectory() ? walk(join(d, e.name)) : [join(d, e.name)]);
  const files = [...["docs", "corpus", "competency"].filter(existsSync).flatMap(walk)].filter(f => /\.(md|json)$/.test(f));
  for (const f of files) if (/^(<<<<<<< |>>>>>>> )/m.test(readFileSync(f, "utf8"))) errors.push(`${f}: contains a merge conflict marker`);
}
const rails = readdirSync("corpus").sort().filter(d => existsSync(join("corpus", d, "meta.json")));
let all = [];
let allFacts = [];
const byRail = [];
const coreRails = [];
for (const rail of rails) {
  const meta = JSON.parse(readFileSync(join("corpus", rail, "meta.json"), "utf8"));
  // Every rail is in Core form: checked here, projected once every rail is loaded. The pre-Core
  // shape went with decision D6 step 4 (an unpublished project note section 20.14).
  if (!existsSync(join("corpus", rail, "core"))) { errors.push(`${rail}: no corpus/${rail}/core/ folder; every rail is in Orca Core form, and the pre-Core shape is no longer built (D6 step 4)`); continue; }
  loadCoreRail(rail, meta);
}
if (!rails.length) errors.push("no rails found: no corpus/<rail>/meta.json");

// Core rails: resolve every link across the corpus, then project each rail into today's shape
// and put its entries where the rail's slot in byRail is, so the export below treats it like
// any other rail.
if (coreRails.length) {
  indexCore();
  // Links are resolved only over records that are themselves well formed.
  if (errors.length) { console.error("Build failed:\n  " + errors.join("\n  ")); process.exit(1); }
  checkCoreLinks();
  if (errors.length) { console.error("Build failed:\n  " + errors.join("\n  ")); process.exit(1); }
  for (const c of coreRails) projectCoreRail(c);
  all = byRail.flatMap(x => x.records);
  allFacts = byRail.flatMap(x => x.facts);
}

// uid and related, corpus-wide (FR-1). A uid names one entry and only one, on any rail and of
// either kind. related holds uids, so a link may cross rails; every one of them must resolve.
const byUid = new Map();
const everyEntry = [...all, ...allFacts];
for (const r of everyEntry) {
  const seen = byUid.get(r.uid);
  if (seen) errors.push(`${r.rail}/${r.id}: uid ${r.uid} is already used by ${seen.rail}/${seen.id}`);
  else byUid.set(r.uid, r);
}
for (const r of everyEntry) {
  for (const x of r.related || []) if (!byUid.has(x)) errors.push(`${r.uid}: related ${x} names no entry in the corpus`);
}

// OC-5: any record a grade may cite is an entry, a fact, or a Core record of any class.
const competencyLookup = u => {
  const c = coreIndex.get(u);
  if (c) return { cls: c.cls, links: [...(c.r.relations || []).map(l => l.to), ...(Array.isArray(c.r.rules) ? c.r.rules : [])], r: c.r };
  const e = byUid.get(u);
  return e ? { cls: e.kind === "rail-fact" ? "rail-fact" : "ReasonCode", links: [], r: e } : null;
};
const competency = checkCompetency(competencyLookup, rails);
// OC-6: a conflict names records and RuleSources by the same uids.
const ruleSourceByUrl = new Map([...coreIndex.values()].filter(x => x.cls === "RuleSource").map(x => [x.r.url, x.r.uid]));
const conflicts = checkConflicts(competencyLookup, ruleSourceByUrl);
// OC-9: the ISO 20022 crosswalk names records and RuleSources by the same uids.
const crosswalk = checkCrosswalk(competencyLookup, ruleSourceByUrl, all);

if (errors.length) { console.error("Build failed:\n  " + errors.join("\n  ")); process.exit(1); }

// Export shape (FR-1). Every published entry carries its rail's name, governing authority and
// snapshot, so one entry read on its own says which rail and whose rule it states. The rails
// table in corpus.json stays the source of truth; these are copies of it, written here and
// never by hand.
// ORCA_BUILD_DATE (YYYY-MM-DD) overrides today's date, for tests that compare two builds.
const built = process.env.ORCA_BUILD_DATE || new Date().toISOString().slice(0, 10);
if (!isIsoDate(built)) { console.error(`Build failed:\n  ORCA_BUILD_DATE ${JSON.stringify(built)} is not an ISO YYYY-MM-DD date`); process.exit(1); }
// D5 (the maintainer, 2026-09-26, an unpublished project note F3): the corpus snapshot is the day
// this build ran, not a hand-set field, so staleness, the not-yet-in-force window and the change
// calendar's tiers move on their own. Each rail's own meta.snapshot stays in byRail and on its
// page, as that rail's own date; it no longer sets the corpus-wide snapshot.
const snapshot = built;

// FR-2: source_class is the strongest class among an entry's own corroboration sources, and
// null while it has none, which is what a draft looks like. The build computes it; nobody
// hand-edits it, and currency.corroboration stays the source of truth.
const CLASS_RANK = { authoritative_primary: 0, public_primary: 1, secondary: 2 };
function sourceClassOf(r) {
  const ks = r.currency.corroboration || [];
  if (!ks.length) return null;
  return ks.slice().sort((a, b) => (CLASS_RANK[a.source_class] ?? 9) - (CLASS_RANK[b.source_class] ?? 9))[0].source_class;
}

// FR-2: a check that rests only on secondary sources goes stale after 24 months. The stored
// status is never touched and no date ever fails the build. The export says what the entry
// effectively is, and the site and the MCP server read that.
function minusMonths(iso, n) {
  const d = new Date(iso + "T00:00:00Z");
  d.setUTCMonth(d.getUTCMonth() - n);
  return d.toISOString().slice(0, 10);
}
function effectiveStatus(r) {
  const stored = r.currency.status;
  const ks = r.currency.corroboration || [];
  if (stored === "corroborated" && ks.length && ks.every(k => k.source_class === "secondary")) {
    const newest = ks.map(k => k.checked_on).sort().at(-1);
    if (newest < minusMonths(snapshot, STALE_MONTHS)) return {
      status: "draft",
      reason: `Corroborated against secondary sources only, newest checked ${newest}, more than ${STALE_MONTHS} months before the corpus snapshot ${snapshot}. That check has gone stale, so the entry reads as a draft until someone checks it again.`,
    };
  }
  return { status: stored, reason: null };
}

// ---------- PS-11: decision boundaries (the maintainer, 2026-09-18; "Orca cannot determine this without X") ----------
// Where an answer depends on something the reader knows and Orca does not, the export says so on
// the entry itself, so the page, the search index and the MCP server all carry the same list.
// Every boundary is derived from the record. None is written per record by hand, none is invented,
// and an entry with nothing to qualify carries an empty list, so a clear answer stays clear.
// The six ways a boundary is detected:
//   scope        the entry's own typed eligibility (a Core ReasonCode's applies_to) narrows it on
//                a dimension only the reader can settle: consumer or business account; debit or
//                credit, and only on a rail whose own TransactionTypes run both ways; a named or
//                excluded transaction type, and only where the list is not already every type
//   eligibility  a Rule the entry is governed_by (for a rail fact, a Rule it lists) carries its
//                own eligibility condition, narrow by the same test
//   window       currency.effective_since is a date after the corpus snapshot, or effective_to is
//                a date before it, so the entry does not state the rule in force at the snapshot
//   not_public   currency.primary_not_public, which is the corpus saying the governing text is
//                not published, so terms set by contract are not Orca's to state
//   judgement    a sentence of the entry's own caveat names a call somebody else makes (a bank's
//                or participant's own terms, fraud, sanctions, a legal question) and, in the same
//                sentence, says the answer turns on it or that no source settles it
//   jurisdiction the same test, for a sentence that makes the answer country-specific
// judgement and jurisdiction quote the entry's own sentence as the detail, so the boundary is the
// record's words, never the build's reading of them.
const B_ORDER = ["scope", "eligibility", "window", "not_public", "judgement", "jurisdiction"];
const railDir = new Map(), railTxn = new Map();
for (const { r, cls } of coreIndex.values()) {
  if (cls !== "TransactionType") continue;
  if (!railDir.has(r.rail)) { railDir.set(r.rail, new Set()); railTxn.set(r.rail, new Set()); }
  for (const d of r.directions) railDir.get(r.rail).add(d);
  railTxn.get(r.rail).add(r.uid);
}
const txnName = u => coreIndex.get(u)?.r?.name || u;
const railOfUid = u => u.slice(0, u.indexOf(":"));
// An eligibility object (a ReasonCode's applies_to, a Rule's parameters.eligibility or applies_to)
// leaves a gap only where it is not "any" and the reader is the one who knows the answer.
function eligibilityGaps(el, rail) {
  if (!el || typeof el !== "object") return [];
  const gaps = [];
  if (el.account_type && el.account_type !== "any") gaps.push({
    label: "the account type", needs: "whether the account is a consumer account or a business account",
    says: `recorded for ${el.account_type === "non_consumer" ? "business" : el.account_type} accounts`,
  });
  // On a rail whose own transaction types are all one way, "credit" narrows nothing.
  if (el.direction && el.direction !== "any" && (railDir.get(rail)?.size || 0) > 1) gaps.push({
    label: "debit or credit", needs: "whether the entry is a debit or a credit",
    says: `recorded for ${el.direction}s`,
  });
  const tt = el.transaction_types || [], ex = el.excludes || [];
  const universe = new Set([...tt, ...ex].flatMap(u => [...(railTxn.get(railOfUid(u)) || [])]));
  const namesEveryType = tt.length > 0 && universe.size > 0 && tt.length >= universe.size;
  if ((tt.length && !namesEveryType) || ex.length) gaps.push({
    label: "the transaction type", needs: "which transaction type the entry used",
    says: [tt.length ? `recorded for ${tt.map(txnName).join(", ")}` : "", ex.length ? `not for ${ex.map(txnName).join(", ")}` : ""].filter(Boolean).join(", and "),
  });
  return gaps;
}
// A caveat sentence is a boundary only when it names the decider or the place (the topic) and, in
// that same sentence, says the answer turns on it or that nothing read settles it (the cue).
// Naming fraud or a regulator in passing is not a boundary.
const B_CUE = /\b(?:depends?|depending|vary|varies|own|may|might|can (?:choose|decide|refuse|agree)|not (?:defined|stated|specified|published|recorded|named|listed|set out)|does not (?:define|say|state|specify|name|set|list|tell)|do not (?:define|say|state|specify|name|list)|no (?:public|published|single|scheme|rule|source|text)|unverified|inference|only if|unless|outside|not standardi[sz]|no duty to publish|is not an assumption)\b/i;
const B_TOPIC = [
  ["judgement", "your bank's own terms", "whose terms decide it: the bank's, the participant's or the scheme's",
    /\b(?:at (?:its|their|the bank's|each \w+'s) discretion|discretionary|(?:bank|institution|participant|psp|provider|acquirer|issuer|processor|csm|merchant|scheme member)s?(?:'s)?(?: own)?(?: customer)? (?:policy|policies|terms|rules|judgement|judgment|discretion|choice|assessment)|own (?:customer )?(?:terms|policy|policies|rules|choice)|bilateral(?:ly)? (?:agree\w*|arrang\w*)|by agreement|commercial decision|csm-specific|bank-specific|participant-specific|issuer-specific|acquirer-specific)\b/i],
  ["judgement", "a fraud call", "how the bank judged this payment for fraud",
    /\b(?:fraud(?:ulent)? (?:review|screening|check\w*|controls?|team|judg\w+|assessment|decision|definition)|suspected fraud|define[sd]? fraud|what counts as fraud|fraud for this code)\b/i],
  ["judgement", "a sanctions check", "the outcome of sanctions, AML or KYC screening",
    /\b(?:sanctions?|OFAC|embargo\w*|AML|anti-money|know your customer|KYC)\b/i],
  ["judgement", "a legal question", "a legal question Orca does not answer",
    /\b(?:legal (?:review|advice|opinion|counsel|determination|question)|a court|the courts|litigation|consult (?:your |a )?(?:counsel|lawyer|attorney)|regulator (?:will|would|must|decides|has not))\b/i],
  ["jurisdiction", "the country", "which country the payment or the account is in",
    /\b(?:in certain \w+ countries|country-specific|varies by (?:country|jurisdiction|market|region)|each (?:country|jurisdiction|market)|national law|depends? on the (?:country|jurisdiction|market)|in a country that has adopted|some countries|in (?:listed|certain) \w+ (?:countries|markets)|countries that (?:have|adopt)|local law|per country)\b/i],
];
function boundariesOf(r, meta) {
  const out = [];
  const stored = coreIndex.get(r.uid)?.r;
  const isFact = r.kind === "rail-fact";
  const subject = isFact ? "rail fact" : "code";
  if (stored && stored.applies_to && typeof stored.applies_to === "object") {
    for (const g of eligibilityGaps(stored.applies_to, r.rail)) out.push({
      kind: "scope", label: g.label, needs: g.needs,
      detail: `This ${subject} is ${g.says}. Its own scope line reads: ${stored.applies_to.text}.`, from: "applies_to",
    });
  }
  if (stored) {
    const ruleUids = isFact ? (stored.rules || []) : (stored.relations || []).filter(l => l.type === "governed_by").map(l => l.to);
    for (const u of ruleUids) {
      const rule = coreIndex.get(u)?.r;
      if (!rule || rule.class !== "Rule") continue;
      const el = rule.parameters?.eligibility || (rule.applies_to && typeof rule.applies_to === "object" ? rule.applies_to : null);
      for (const g of eligibilityGaps(el, r.rail)) out.push({
        kind: "eligibility", label: g.label, needs: g.needs,
        detail: `The rule this rests on, ${rule.name}, applies to ${el.text}.`, from: u,
      });
    }
  }
  const cur = r.currency;
  if (isIsoDate(cur.effective_since) && cur.effective_since > snapshot) out.push({
    kind: "window", label: "the payment date", needs: "the date of the payment you are asking about",
    detail: `This ${subject} takes effect ${cur.effective_since}, after the corpus snapshot ${snapshot}, so it does not state the rule in force at that snapshot.`,
    from: "currency.effective_since",
  });
  if (isIsoDate(cur.effective_to) && cur.effective_to < snapshot) out.push({
    kind: "window", label: "the payment date", needs: "the date of the payment you are asking about",
    detail: `This ${subject} stopped applying ${cur.effective_to}, before the corpus snapshot ${snapshot}, so it answers only for a payment made while it was in force.`,
    from: "currency.effective_to",
  });
  if (cur.primary_not_public === true) {
    const n = (cur.corroboration || []).length;
    // PS-2 (the maintainer, 2026-10-19): where the record's own checks include an operator or regulator
    // publication, only the rulebook is missing, and the boundary names the rulebook; otherwise the
    // operator's own text. The same choice the page's notPublicOf makes.
    const cls = sourceClassOf(r);
    const book = cls === "public_primary" || cls === "authoritative_primary";
    out.push(book ? {
      kind: "not_public", label: "the operator's rulebook", needs: "what the operator's rulebook says, which Orca has not read",
      detail: `${meta.governing_authority}'s rulebook is not the source for this ${subject}: it is not public, or not under terms Orca can use. It rests on ${n} named public source${n === 1 ? "" : "s"}, among them an operator or regulator publication, so a term set by agreement rather than by a published rule is not Orca's to state.`,
      from: "currency.primary_not_public",
    } : {
      kind: "not_public", label: "the operator's own text", needs: "what the operator's own text says, which Orca has not read",
      detail: `${meta.governing_authority}'s own text is not the source for this ${subject}: it is not public, or not under terms Orca can use. It rests on ${n} named public source${n === 1 ? "" : "s"}, so a term set by agreement rather than by a published rule is not Orca's to state.`,
      from: "currency.primary_not_public",
    });
  }
  const sentences = String(r.caveat || "").split(/(?<=[.!?])\s+/);
  for (const [kind, label, needs, re] of B_TOPIC) {
    const hit = sentences.find(s => re.test(s) && B_CUE.test(s));
    if (hit) out.push({ kind, label, needs, detail: hit.trim(), from: "caveat" });
  }
  // Fixed order, so two builds agree, and one line per piece of evidence: a record's own scope
  // and the rule it rests on may ask the reader the same question, and each cites its own place.
  // The page and the MCP text group them by needs, so the reader is asked once.
  const seen = new Set();
  return out.sort((a, b) => B_ORDER.indexOf(a.kind) - B_ORDER.indexOf(b.kind))
    .filter(b => { const k = `${b.kind}|${b.needs}|${b.from}`; return seen.has(k) ? false : (seen.add(k), true); });
}

const exportEntry = (r, meta) => {
  const eff = effectiveStatus(r);
  return {
    ...r,
    rail_name: meta.name, governing_authority: meta.governing_authority, snapshot: meta.snapshot,
    source_class: sourceClassOf(r),
    effective_status: eff.status, effective_status_reason: eff.reason,
    pre_rules_check: preRulesCheck(r.currency),
    boundaries: boundariesOf(r, meta),
  };
};
for (const x of byRail) {
  x.records = x.records.map(r => exportEntry(r, x.meta));
  x.facts = x.facts.map(f => exportEntry(f, x.meta));
}
all = byRail.flatMap(x => x.records);
allFacts = byRail.flatMap(x => x.facts);

// ---------- PS-1: the search index behind the one search box on dist/index.html ----------
// Built from the same exported records and rail facts corpus.json holds, and nothing else except
// PLACE below. The page's own search code (site/index.html, between ENGINE-START and ENGINE-END)
// splits the words here too, so the page and the index never disagree on a word. The trust badge,
// the one-sentence answer and the short deadline come from the rail template's own PS-2 and PS-3
// functions, run here, so a result reads exactly like the card it links to.

// Where each rail is, for the region or country filter and for queries that name a place. Keyed by
// the rail brief (meta.brief), whose Identity section states the country or region; the corpus
// itself has no country field. [region, country or area, other words a reader may type].
const PLACE = {
  "docs/rails/us-ach.md": ["Americas", "United States", "usa us america american"],
  "docs/rails/fednow.md": ["Americas", "United States", "usa us america american instant"],
  "docs/rails/rtp.md": ["Americas", "United States", "usa us america american instant tch"],
  "docs/rails/ca-acss.md": ["Americas", "Canada", "canadian"],
  "docs/rails/ca-rtr.md": ["Americas", "Canada", "canadian cad instant rtr real-time"],
  "docs/rails/ca-lynx.md": ["Americas", "Canada", "canadian cad lynx lvts rtgs wire large-value"],
  "docs/rails/pix.md": ["Americas", "Brazil", "brasil brazilian bcb"],
  "docs/rails/sepa.md": ["Europe", "SEPA countries", "euro eur eu european epc"],
  "docs/rails/nordic-nct-inst.md": ["Europe", "Denmark, Norway, Sweden", "nordic nordics danish norwegian swedish dkk nok sek npc"],
  "docs/rails/ch-sic.md": ["Europe", "Switzerland", "swiss liechtenstein chf six"],
  "docs/rails/gcc-afaq.md": ["Middle East", "Gulf states (GCC)", "gulf gcc saudi arabia uae cross-border"],
  "docs/rails/sa-sarie.md": ["Middle East", "Saudi Arabia", "saudi ksa sama sar"],
  "docs/rails/my-duitnow.md": ["Asia-Pacific", "Malaysia", "malaysian bnm myr"],
  "docs/rails/ph-instapay.md": ["Asia-Pacific", "Philippines", "philippine filipino bsp php"],
  "docs/rails/in-upi.md": ["Asia-Pacific", "India", "indian inr npci rbi rupee"],
  "docs/rails/visa.md": ["Global", "Global", "card cards"],
  "docs/rails/mastercard.md": ["Global", "Global", "card cards"],
  "docs/rails/paypal.md": ["Global", "Global", "wallet"],
  "docs/rails/blik.md": ["Europe", "Poland", "polish pln nbp"],
  "docs/rails/eps.md": ["Europe", "Austria", "austrian euro eur"],
  "docs/rails/boleto.md": ["Americas", "Brazil", "brasil brazilian bcb"],
  "docs/rails/bancontact.md": ["Europe", "Belgium", "belgian euro eur wero"],
  "docs/rails/pass-through-wallets.md": ["Global", "Global", "wallet token apple google"],
  "docs/rails/uk-fps.md": ["Europe", "United Kingdom", "british gbp pay.uk"],
  "docs/rails/uk-bacs.md": ["Europe", "United Kingdom", "british gbp pay.uk bacs direct debit direct credit addacs auddis arudd ddic"],
  "docs/rails/fedwire.md": ["Americas", "United States", "usa us america american fedwire federal reserve rtgs wire large-value"],
  "docs/rails/mx-spei.md": ["Americas", "Mexico", "mexican mxn banxico clabe"],
  "docs/rails/au-npp.md": ["Asia-Pacific", "Australia", "australian aud npp payto osko payid"],
  "docs/rails/eurosystem-tips-t2.md": ["Europe", "Euro area", "euro eur eurosystem ecb target tips t2 instant"],
  "docs/rails/target-t2.md": ["Europe", "Euro area", "euro eur eurosystem ecb target t2 target2 rtgs clm large-value"],
  // Briefs approved 2026-10-25, placed before any drafting so no drafting branch edits this table.
  // Several directories may share one brief (uk-open-banking and uk-open-banking-error, ke-mpesa and
  // ke-mpesa-result); each takes the entry through meta.brief. "Africa" is the first African rail's
  // region: the page builds its region list from this table, so a new label needs nothing else.
  "docs/rails/chips.md": ["Americas", "United States", "usa us america american usd chips clearing house interbank payments system tch wire large-value"],
  "docs/rails/us-consumer-error-resolution.md": ["Americas", "United States", "usa us america american usd consumer law regulation reg e z error resolution billing error dispute efta tila cfpb"],
  "docs/rails/uk-open-banking.md": ["Europe", "United Kingdom", "british gbp open banking obl pisp payment initiation api vrp variable recurring payments ukpi cvrp"],
  "docs/rails/uk-chaps.md": ["Europe", "United Kingdom", "british gbp chaps bank of england boe rtgs wire large-value"],
  "docs/rails/co-bre-b.md": ["Americas", "Colombia", "colombian cop bre-b breb banrep banco de la republica spbvi instant dice"],
  "docs/rails/ar-transferencias.md": ["Americas", "Argentina", "argentine argentinian ars bcra transferencias 3.0 debin cimpra coelsa instant"],
  "docs/rails/au-becs.md": ["Asia-Pacific", "Australia", "australian aud becs direct entry bulk electronic clearing system auspaynet"],
  "docs/rails/sg-fast-paynow-giro.md": ["Asia-Pacific", "Singapore", "singaporean sgd mas abs fast paynow giro interbank scha instant"],
  "docs/rails/ke-pesalink-mpesa.md": ["Africa", "Kenya", "kenyan kes cbk pesalink ipsl m-pesa mpesa safaricom daraja mobile money"],
  "docs/rails/bnpl-disputes.md": ["Global", "Global", "bnpl buy now pay later klarna affirm dispute"],
  "docs/rails/jo-cliq.md": ["Middle East", "Jordan", "jordanian jod cliq jopacc cbj instant"],
};
function recordType(label) {
  const l = String(label || "");
  if (/dispute/i.test(l)) return "Dispute reasons";
  if (/decline/i.test(l)) return "Decline codes";
  if (/return request rejection/i.test(l)) return "Return request rejections";
  if (/return request/i.test(l)) return "Return request reasons";
  if (/reject/i.test(l)) return "Reject reasons";
  if (/return/i.test(l)) return "Return reasons";
  if (/status/i.test(l)) return "Status reasons";
  return "Reason codes";
}
// The page's search engine, run here. Refuses the build if its markers are gone.
function engineOf(page) {
  const a = page.indexOf("// ENGINE-START"), b = page.indexOf("// ENGINE-END");
  if (a < 0 || b < a) { console.error("Build failed:\n  site/index.html: the search engine block (ENGINE-START to ENGINE-END) is missing"); process.exit(1); }
  return runInNewContext(page.slice(a, b) + "\n;({ norm, words, terms, pack, prepare, search })", {});
}
// The rail template's own clip, firstSentence, shortDeadline and tier functions, run here with a
// rail's snapshot and authority. Refuses the build if one of them can no longer be found.
function templateHelpers(tpl) {
  const fn = name => {
    const i = tpl.indexOf(`\nfunction ${name}(`);
    if (i < 0) { console.error(`Build failed:\n  site/template.html: function ${name} not found; the search index reuses it`); process.exit(1); }
    let d = 0, j = tpl.indexOf("{", i);
    for (; j < tpl.length; j++) { if (tpl[j] === "{") d++; else if (tpl[j] === "}" && --d === 0) break; }
    return tpl.slice(i, j + 1);
  };
  // The page words the pre-rules label with a date; it must be the build's own cutoff.
  if (!fn("preRulesOf").includes(PRE_RULES_CUTOFF)) { console.error(`Build failed:\n  site/template.html: preRulesOf does not name the cutoff ${PRE_RULES_CUTOFF} the build derives pre_rules_check with`); process.exit(1); }
  const abbr = (/\nconst ABBR = [^\n]*\n/.exec(tpl) || [""])[0];
  const code = abbr + ["clip", "firstSentence", "shortDeadline", "className", "daysSince", "cap", "sourceHost", "agentCheck", "carryOf", "preRulesOf", "notPublicOf", "tier"].map(fn).join("\n");
  return (snapshot, auth) => runInNewContext(code + "\n;({ clip, firstSentence, shortDeadline, cap, tier, agentCheck, notPublicOf })", { SNAPSHOT: snapshot, AUTH: auth });
}
// One record per current code or rail fact (a dated id is an earlier meaning, shown on the card of
// its code). recs: [rail, kind (0 code, 1 fact), id or facet, name, one-sentence answer, first
// action, [deadline label, short deadline] or 0, retry (1, 0, or -1 for a fact), tier, source
// quality, record type]. docs: rec, or [rec, line label] for a detail line of a rail fact,
// which is a document of its own so the line that matched can be shown. The words of each
// document (name, lead, body) are packed into vocab and post by the page's own pack function.
function buildSearchIndex(byRail, built, snapshot, E, products = [], reachByRail = {}, plain = new Map()) {
  const H = templateHelpers(template);
  const tiers = [], srcs = [], types = [], rails = [], recs = [], docs = [], fields = [], unplaced = [], bnds = [];
  const slot = (arr, v) => { const k = JSON.stringify(v); let i = arr.findIndex(x => JSON.stringify(x) === k); if (i < 0) { i = arr.length; arr.push(v); } return i; };
  const toks = (...parts) => [...new Set(E.terms(parts.flat(2).filter(x => x != null && x !== "").join(" ")))];
  const doc = (d, name, lead, body) => { docs.push(d); fields.push([name, lead, body]); };
  const generic = new Set(toks("payment payments bank banks central federal reserve council clearing house interbank national system systems instant credit transfer transfers debit direct funds automated card cards core rules product service services return reject request rejection decline dispute status reasons codes behalf global cross-border wallet participants " +
    "united states owned six run company regional entities inc countries standards inst ip ch ph sa ng"));
  for (const { rail, meta, records, facts } of byRail) {
    const place = PLACE[meta.brief] || (unplaced.push(rail), ["Other", "Other", ""]);
    const r = rails.length;
    // [7] every word of the rail's names, matched like a field of each of its records; [8] the words
    // that name this rail rather than describe it (US, ACH, Pix, Brazil, Nacha), which make a query
    // prefer the rail. Words many rails share in their names (payment, return, bank) never name one.
    rails.push([rail, meta.name, meta.governing_authority, meta.record_label || "", meta.snapshot, place[0], place[1],
      toks(rail.replace(/-/g, " "), meta.name, meta.governing_authority, meta.record_label, place[0], place[1], place[2]).join(" "),
      toks(rail.replace(/-/g, " "), meta.governing_authority, place[1], place[2]).filter(t => !generic.has(t)).join(" ")]);
    const h = H(meta.snapshot, meta.governing_authority);
    const view = x => ({
      status: x.effective_status || x.currency.status, storedStatus: x.currency.status, effReason: x.effective_status_reason || null,
      sourceClass: x.source_class || null, sources: Array.isArray(x.currency.corroboration) ? x.currency.corroboration : [],
      notPublic: x.currency.primary_not_public === true, verified: x.currency.last_verified, edition: x.currency.source_edition,
      preRules: x.pre_rules_check === true,
    });
    const quality = v => v.sources.length
      ? `${v.sources.length} source${v.sources.length === 1 ? "" : "s"} checked, strongest ${String(v.sourceClass || "on file").replace(/_/g, " ")}${v.notPublic ? (h.notPublicOf(v).rulebook ? ", none of them the operator's rulebook" : ", none of them the operator's own text") : ""}`
      : "No source checked yet";
    const tierSlot = v => { const t = h.tier(v); return slot(tiers, [t.k, t.label, v.status]); };
    // PS-11: a result says in a few words what the answer depends on, the same words the card
    // shows, so the reader meets the boundary before the click. One label per question, so two
    // boundaries that ask the same thing count once. 0 means the record has none.
    const bndSlot = x => {
      const seen = new Set(), labels = [];
      for (const b of x.boundaries || []) if (!seen.has(b.needs)) { seen.add(b.needs); labels.push(b.label); }
      return labels.length ? slot(bnds, labels) + 1 : 0;
    };
    const codeType = slot(types, recordType(meta.record_label));
    for (const c of records.filter(x => !x.id.includes("@"))) {
      const v = view(c), w = c.facts.return_windows, act = w.length ? String(w[0].action) : "", i = recs.length;
      recs.push([r, 0, c.id, c.name, h.firstSentence(c.summary), c.actions.length ? h.clip(c.actions[0], 120) : "",
        w.length ? [act.length <= 24 ? h.cap(act) : "Deadline", h.shortDeadline(w[0].deadline) + (w.length > 1 ? ` (+${w.length - 1} more)` : "")] : 0,
        c.retry.allowed ? 1 : 0, tierSlot(v), slot(srcs, quality(v)), codeType, bndSlot(c)]);
      doc(i, toks(c.id, c.name), toks(c.summary),
        toks(c.triggers, c.actions, c.retry.rule, c.facts.applies_to, c.caveat, c.group, w.map(x => [x.by, x.action, x.deadline])));
    }
    const factType = slot(types, "Rail facts");
    for (const f of facts.filter(x => !x.id.includes("@"))) {
      const v = view(f), i = recs.length;
      recs.push([r, 1, f.facet, f.name, h.firstSentence(f.statement), "", 0, -1, tierSlot(v), slot(srcs, quality(v)), factType, bndSlot(f)]);
      doc(i, toks(f.name, f.facet.replace(/-/g, " ")), toks(f.statement), toks(f.exceptions, f.applies_to, f.caveat));
      // A detail line carries only its label, shown as the line that matched; its text is on the fact's card.
      for (const d of f.details) doc([i, d.label], toks(d.label), toks(d.value), []);
      // Rule reach: each record under "More rules Orca holds on this question" is found the same way,
      // as a line of the card that shows it, labelled by its name.
      const R = reachByRail[rail], m = R && R.facts[f.uid];
      if (m) for (const u of [...new Set([...m.groups.flatMap(g => g.rules), ...m.governed])]) {
        const x = R.records[u];
        if (x) doc([i, x.name], toks(x.name), toks(x.text), []);
      }
    }
    // A product view (kind 2): one row per product with a page, found by its name, its summary and
    // the names of its own records, and pointing at its page. Its badge is the TransactionType's.
    for (const p of products.filter(x => x.rail === rail)) {
      const i = recs.length, T = p.transaction_type, t = p.trust;
      const q = `${t.members} records: ${TIERS.filter(k => t.by_status[k]).map(k => `${t.by_status[k]} ${k}`).join(", ")}`;
      recs.push([r, 2, p.slug, p.name, h.firstSentence(T.summary), "", 0, -1, slot(tiers, [(plain.get(T.uid) || T.tier).k, (plain.get(T.uid) || T.tier).label, T.status]), slot(srcs, q), slot(types, "Products"), 0]);
      doc(i, toks(p.name, p.slug.replace(/-/g, " "), "product"), toks(T.summary),
        toks(p.rules.map(x => x.name), p.mandates.map(x => x.name), p.states.map(x => x.name), p.code_sets.map(x => x.name)));
    }
  }
  return { index: { index: "orca-search", built, snapshot, rails, tiers, srcs, types, bnds, recs, docs, ...E.pack(fields) }, unplaced };
}

const tally = (recs, t) => recs.filter(r => r.currency.status === t).length;
const template = readFileSync("site/template.html", "utf8");

// ---------- PS-14: licence, version and snapshot on every published file ----------
// the maintainer approved items 1 to 4 of the PS-14 recommendation on 2026-09-20.
// LICENSE-DATA.md is the full statement and is published alongside the data; LICENSE below is the
// short form every published JSON carries, so a file that travels on its own still says how it may
// be used and that it is not advice. PROV is the same four provenance fields on every file, so two
// files from different fetches can be told apart or matched.
const FORMAT_VERSION = "1";
const LICENSE = {
  name: "Creative Commons Attribution 4.0 International (CC BY 4.0)",
  spdx: "CC-BY-4.0",
  url: "https://creativecommons.org/licenses/by/4.0/",
  attribution: `Data from Orca (https://orcacompass.com/), CC BY 4.0. Snapshot ${snapshot}.`,
  notice: "Reference material about published payment rules. Not legal, compliance or financial advice. Orca cites rulebooks by section and edition and does not reproduce them; rights in the cited documents stay with their authors.",
};
// The commit the build ran from, when git can answer honestly: a clean checkout gives its sha, a
// dirty one says so, and anywhere git cannot answer (a fixture directory, an unpacked tarball)
// gives null rather than a guess.
function buildCommit() {
  const git = a => spawnSync("git", a, { encoding: "utf8" });
  const head = git(["rev-parse", "HEAD"]);
  if (head.status !== 0 || !/^[0-9a-f]{40}$/.test(head.stdout.trim())) return null;
  const st = git(["status", "--porcelain"]);
  if (st.status !== 0) return null;
  return head.stdout.trim() + (st.stdout.trim() ? "-dirty" : "");
}
const commit = buildCommit();
const PROV = { format_version: FORMAT_VERSION, built, snapshot, commit };

// ---------- PS-6: the change history, read out of git ----------
// Orca keeps no history of its own and does not need one. Every corpus edit is already a commit,
// and git holds the exact bytes on both sides of it, so the build reads the history rather than
// storing a second copy that could go stale or be forgotten (PS-6).
// Three plain commands do it: git log for the commits that touched corpus/, git diff-tree for the
// files each one changed, and one git cat-file --batch for every version of those files.
//
// Substantive against formatting. Two versions of a record are compared as parsed JSON at named
// field paths, never as text, and every string is compared with its whitespace collapsed. So
// indentation, key order, a trailing newline, a re-sorted object and a whitespace-only edit cannot
// reach the comparison and produce nothing at all. A file that changed and produced no item is
// counted as a reformat and never presented as a rule change. A field path no rule below names is
// still reported, as "other", so a field added to the schema later cannot go unwatched.
//
// Where git cannot answer (an unpacked tarball, a fixture directory) or the clone is shallow and
// holds no parent to compare against, the build still succeeds and every surface says plainly that
// no history is available.
const EMPTY_TREE = "4b825dc642cb6eb9a060e54bf8d69288fbee4904";
const HIST = { changes: 20, scan: 60, items: 24, value: 160 };

// What a field path means to a reader. First match wins.
const FIELD_KINDS = [
  [/^currency\.superseded_by$/, "superseded"],
  [/^currency\.status$/, "tier"],
  [/^currency\.corroboration/, "sources"],
  [/^basis\b/, "sources"],
  [/^relations\[\d+\]\.(section|evidence|note)$/, "sources"],
  [/^facts\.return_windows/, "deadline"],
  [/^parameters\.(time_window|deadline)/, "deadline"],
  [/^(actions|retry)\b/, "action"],
  [/^facts\.(wsud_required|counts_toward|applies_to)/, "meaning"],
  [/^(name|summary|statement|triggers|details|exceptions|applies_to|caveat|group|facet|class|kind|outcome|money_moves|value|form|scope|sec_code|directions|account_types|rests_on|publisher|url|edition|access|source_class|parameters|governing_authority|record_label)\b/, "meaning"],
  [/^known_gaps/, "gap"],
];
const fieldKind = p => (FIELD_KINDS.find(([re]) => re.test(p)) || [null, "other"])[1];
// Items are listed in the order a reader cares about them, substantive first.
const KIND_ORDER = ["added", "removed", "superseded", "deadline", "action", "meaning", "demoted", "promoted", "sources", "stale", "gap", "other"];
const TIER_RANK = { draft: 0, corroborated: 1, verified: 2 };
// A rail's watch block records when someone last looked at a source, not what a rule says, and
// meta.brief points at a document outside the corpus. Neither is a change to the corpus.
const META_IGNORED = new Set(["watch", "brief"]);

// Comparison normal form: strings lose their leading, trailing and repeated whitespace, object
// keys are sorted, and a missing key reads the same as a null. This is the whole of what makes a
// reformat invisible.
const normJson = v => typeof v === "string" ? v.replace(/\s+/g, " ").trim()
  : Array.isArray(v) ? v.map(normJson)
    : v && typeof v === "object" ? Object.fromEntries(Object.keys(v).sort().map(k => [k, normJson(v[k])]))
      : v === undefined ? null : v;
const sameJson = (a, b) => JSON.stringify(normJson(a)) === JSON.stringify(normJson(b));

// Every field path at which two values differ. Recurses into objects, and into arrays of equal
// length so one changed return window names itself rather than the whole list. Four levels deep is
// as far as a path stays readable; below that the parent path is reported whole.
function diffPaths(a, b, path, out, depth = 0) {
  if (sameJson(a, b)) return;
  const isObj = v => v !== null && typeof v === "object" && !Array.isArray(v);
  if (depth < 4 && isObj(a) && isObj(b)) {
    for (const k of [...new Set([...Object.keys(a), ...Object.keys(b)])].sort()) diffPaths(a[k], b[k], path ? `${path}.${k}` : k, out, depth + 1);
    return;
  }
  if (depth < 4 && Array.isArray(a) && Array.isArray(b) && a.length === b.length) {
    for (let i = 0; i < a.length; i++) diffPaths(a[i], b[i], `${path}[${i}]`, out, depth + 1);
    return;
  }
  out.push({ field: path, from: a, to: b });
}

// A changed value, short enough to read in a list.
function showValue(v) {
  if (v === undefined || v === null) return null;
  const s = typeof v === "string" ? v.replace(/\s+/g, " ").trim() : JSON.stringify(v);
  return s.length > HIST.value ? `${s.slice(0, HIST.value - 3)}...` : s;
}

// Whether a version of a record reads stale on a given day: the same rule effectiveStatus applies,
// measured against the day that version was committed rather than against today's snapshot,
// because that is the day it was true. A Core corroboration names a RuleSource uid instead of
// carrying a class, and resolving it would mean reading another file at that same commit, so such
// a record is not tested here and never reports as newly stale.
function staleOn(r, day) {
  const c = r && r.currency;
  const ks = (c && c.corroboration) || [];
  if (!c || c.status !== "corroborated" || !ks.length) return false;
  if (!ks.every(k => k.source_class)) return false;
  if (!ks.every(k => k.source_class === "secondary")) return false;
  const newest = ks.map(k => k.checked_on).filter(Boolean).sort().at(-1);
  return !!newest && newest < minusMonths(day, STALE_MONTHS);
}

// The sources on a record, keyed the way both record shapes name one: a URL on today's records, a
// RuleSource uid on a Core record.
const sourceKey = s => s.source_url || s.source || JSON.stringify(s);

// What changed between two versions of one corpus file. before or after is null where the file was
// added or deleted. Returns the items a reader would call a change; an empty list means the file's
// bytes moved and its meaning did not.
function fileChanges(path, before, after, day) {
  const isMeta = path.endsWith("/meta.json");
  const r = after || before;
  const uid = r.uid || null;
  const rail = r.rail || path.split("/")[1] || null;
  const name = r.name || null;
  const at = { uid, rail, name, file: path };
  if (isMeta && !before) return [{ kind: "added", ...at, name: r.name || rail, detail: `rail ${rail} added, ${(r.known_gaps || []).length} known gaps recorded` }];
  if (isMeta && !after) return [{ kind: "removed", ...at, name: before.name || rail, detail: `rail ${rail} removed` }];
  if (!before) return [{ kind: "added", ...at, detail: `${r.class || r.kind || "record"}, ${r.currency ? r.currency.status : "no currency block"}` }];
  if (!after) return [{ kind: "removed", ...at, detail: `${before.class || before.kind || "record"}, last ${before.currency ? before.currency.status : "unknown"}` }];

  const items = [];
  // Sources are compared as a set, by the key each shape uses, so an added, dropped or re-read
  // source says which one rather than printing the whole list back.
  const srcOf = v => new Map((((v.currency || {}).corroboration) || []).map(s => [sourceKey(s), s]));
  const [wasSrc, nowSrc] = [srcOf(before), srcOf(after)];
  for (const [k, s] of nowSrc) {
    if (!wasSrc.has(k)) items.push({ kind: "sources", ...at, change: "added", field: "currency.corroboration", to: showValue(`${s.source_class || "class from its RuleSource"}: ${k}`) });
    else if (!sameJson(wasSrc.get(k), s)) items.push({ kind: "sources", ...at, change: "re-read", field: "currency.corroboration", to: showValue(k) });
  }
  for (const k of wasSrc.keys()) if (!nowSrc.has(k)) items.push({ kind: "sources", ...at, change: "dropped", field: "currency.corroboration", from: showValue(k) });

  // Everything else, by field path. meta.json is a rail's own file and carries no record fields.
  const strip = v => { const c = { ...v, currency: { ...(v.currency || {}) } }; delete c.currency.corroboration; return c; };
  const paths = [];
  if (isMeta) {
    const drop = v => Object.fromEntries(Object.entries(v).filter(([k]) => !META_IGNORED.has(k)));
    diffPaths(drop(before), drop(after), "", paths);
  } else diffPaths(strip(before), strip(after), "", paths);
  for (const p of paths) {
    let kind = fieldKind(p.field);
    if (kind === "superseded") { if (!p.to) continue; items.push({ kind: "superseded", ...at, field: p.field, from: showValue(p.from), to: showValue(p.to) }); continue; }
    if (kind === "tier") {
      if (p.to === "superseded") { items.push({ kind: "superseded", ...at, field: p.field, from: showValue(p.from), to: showValue(p.to) }); continue; }
      const [a, b] = [TIER_RANK[p.from] ?? -1, TIER_RANK[p.to] ?? -1];
      kind = b < a ? "demoted" : "promoted";
    }
    items.push({ kind, ...at, field: p.field, from: showValue(p.from), to: showValue(p.to) });
  }
  // Newly stale: the same 24 month rule, read on the day of the commit.
  if (!staleOn(before, day) && staleOn(after, day)) items.push({ kind: "stale", ...at, field: "currency.corroboration", detail: `its checks now rest on secondary sources only, newest more than ${STALE_MONTHS} months before ${day}` });
  return items;
}

// The last commits that touched corpus/, newest first, with what each one changed.
function gitHistory() {
  const git = a => spawnSync("git", a, { maxBuffer: 1 << 29 });
  const out = r => r.status === 0 && r.stdout ? r.stdout.toString("utf8") : null;
  const none = reason => ({ available: false, reason, unit: "commit", branch: null, shallow: false, truncated: false, scanned: 0, published: 0, reformat_only: 0, changes: [] });
  if ((out(git(["rev-parse", "--is-inside-work-tree"])) || "").trim() !== "true") return none("this build did not run inside a git working tree, so there is no history to read");
  const shallow = (out(git(["rev-parse", "--is-shallow-repository"])) || "").trim() === "true";
  const branch = ((out(git(["rev-parse", "--abbrev-ref", "HEAD"])) || "").trim()) || null;
  const logged = out(git(["log", "--first-parent", `-n${HIST.scan}`, "--format=%H%x00%P%x00%aI%x00%s", "--", "corpus"]));
  if (logged == null) return none("git could not read this repository's log");
  const commits = logged.trim() ? logged.trim().split("\n").map(l => {
    const [sha, parents, when, subject] = l.split("\0");
    // A commit subject is the one piece of published text that does not come from the corpus, so
    // it has never been through the build's em dash check and cannot be edited after the fact.
    // Rule 7 holds on what Orca publishes, so an em dash in a subject becomes a semicolon.
    return { sha, parents: (parents || "").trim().split(" ").filter(Boolean), when, subject: (subject || "").replaceAll("—", ";") };
  }) : [];
  if (!commits.length) return none("no commit in this repository has touched corpus/, so there is nothing to compare");

  // One diff-tree per commit gives the changed paths and, free with them, the blob name of each
  // version. A slice of commits is diffed, then every version those commits need is read in one
  // git cat-file --batch: two spawns per twenty commits rather than two per file. Commits are
  // taken in slices because a reformat produces no change, so how far back twenty changes reach
  // is not known until they have been compared.
  const changed = (c) => {
    const base = c.parents[0] || EMPTY_TREE;
    const d = git(["diff-tree", "-r", "--no-renames", "-z", base, c.sha, "--", "corpus"]);
    if (d.status !== 0) return null; // a shallow clone's oldest commit has no parent to read
    const parts = d.stdout.toString("utf8").split("\0");
    const files = [];
    for (let i = 0; i + 1 < parts.length; i += 2) {
      const m = /^:\d+ \d+ ([0-9a-f]+) ([0-9a-f]+) ([A-Z])/.exec(parts[i]);
      if (!m) continue;
      const path = parts[i + 1];
      if (!path.endsWith(".json") || path.split("/").length < 3) continue; // corpus/<rail>/<file> only
      const zero = /^0+$/;
      files.push({ path, a: zero.test(m[1]) ? null : m[1], b: zero.test(m[2]) ? null : m[2] });
    }
    return files;
  };
  const readBlobs = shas => {
    const blobs = new Map();
    if (!shas.length) return blobs;
    const batch = spawnSync("git", ["cat-file", "--batch"], { input: shas.join("\n") + "\n", maxBuffer: 1 << 29 });
    if (batch.status !== 0) return null;
    const buf = batch.stdout;
    let p = 0;
    while (p < buf.length) {
      const nl = buf.indexOf(10, p);
      if (nl < 0) break;
      const [sha, , size] = buf.toString("utf8", p, nl).split(" ");
      const n = Number(size);
      if (!Number.isFinite(n)) break;
      blobs.set(sha, buf.toString("utf8", nl + 1, nl + 1 + n));
      p = nl + 1 + n + 1;
    }
    return blobs;
  };

  const changes = [];
  let scannedCount = 0, reformatOnly = 0, truncated = false;
  for (let i = 0; i < commits.length && changes.length < HIST.changes && !truncated; i += HIST.changes) {
    const slice = [];
    for (const c of commits.slice(i, i + HIST.changes)) {
      const files = changed(c);
      if (files === null) { truncated = true; break; }
      scannedCount++;
      if (files.length) slice.push({ ...c, files });
    }
    const blobs = readBlobs([...new Set(slice.flatMap(c => c.files.flatMap(f => [f.a, f.b])).filter(Boolean))]);
    if (blobs === null) return none("git could not read the record versions the history needs");
    const parse = sha => { if (!sha) return null; try { return JSON.parse(blobs.get(sha)); } catch { return null; } };
    for (const c of slice) {
      const day = c.when.slice(0, 10);
      const items = [];
      let reformatted = 0;
      for (const f of c.files) {
        const before = parse(f.a), after = parse(f.b);
        if (!before && !after) continue;
        const got = fileChanges(f.path, before, after, day);
        if (got.length) items.push(...got); else reformatted++;
      }
      if (!items.length) { reformatOnly++; continue; }
      items.sort((x, y) => KIND_ORDER.indexOf(x.kind) - KIND_ORDER.indexOf(y.kind) || String(x.uid).localeCompare(String(y.uid)));
      const counts = {};
      for (const k of KIND_ORDER) { const n = items.filter(x => x.kind === k).length; if (n) counts[k] = n; }
      changes.push({
        commit: c.sha, date: day, at: c.when, merge: c.parents.length > 1, subject: c.subject,
        rails: [...new Set(items.map(x => x.rail).filter(Boolean))].sort(),
        files_changed: c.files.length, files_reformatted: reformatted,
        counts, items: items.slice(0, HIST.items).map(x => Object.fromEntries(Object.entries(x).filter(([, v]) => v !== undefined && v !== null))),
        items_omitted: Math.max(0, items.length - HIST.items),
      });
      if (changes.length >= HIST.changes) break;
    }
  }
  if (!changes.length) return none("every corpus commit git could read changed formatting only, so there is no substantive change to show");
  return {
    available: true, unit: "commit", branch, shallow, truncated,
    scanned: scannedCount, published: changes.length, reformat_only: reformatOnly, changes,
  };
}
const history = gitHistory();
const historyTotals = () => {
  const t = {};
  for (const k of KIND_ORDER) t[k] = history.changes.reduce((n, c) => n + (c.counts[k] || 0), 0);
  return t;
};
// The movement line the PS-7 dashboard said it could not show. Written once, read back out of
// dist/changes.json by checkDashboard, so the page and the file can never disagree. The numbers
// appear in the order KIND_ORDER lists them, which is also the order the check reads them.
const movement = (() => {
  if (!history.available) return {
    summary: "Movement: no history is available",
    line: `No history is available. ${esc(history.reason)}. <a href="changes.json">changes.json</a> says the same, and publishes no change rather than an invented one.`,
  };
  const t = historyTotals();
  const b = n => `<b>${n}</b>`;
  const dates = history.changes.map(c => c.date).sort();
  return {
    summary: `Movement across the last ${history.published} ${history.published === 1 ? "change" : "changes"} to the corpus`,
    line: `The last ${b(history.published)} commits that changed something, ${esc(dates[0])} to ${esc(dates.at(-1))}, added ${b(t.added)} records, removed ${b(t.removed)} and superseded ${b(t.superseded)}; changed ${b(t.deadline)} deadlines, ${b(t.action)} actions and ${b(t.meaning)} meanings; demoted ${b(t.demoted)} records a trust tier and promoted ${b(t.promoted)}; added, re-read or dropped ${b(t.sources)} sources; found ${b(t.stale)} newly stale; changed ${b(t.gap)} known gap lines; and changed ${b(t.other)} other fields. ${b(history.reformat_only)} further commits changed formatting only and count as no change at all. Read from this repository's git history at build time, not from a stored tally; the list is in <a href="changes.json">changes.json</a>.`,
  };
})();

// PS-8: the conflict register is the only place the corpus itself says that a source has been
// overtaken by a newer document, or that public sources disagree about a claim. A record it names
// carries that beside its citations, so a reader auditing a citation is told before they trust it.
// Nothing is inferred here: only the register's own status and question are shown.
const conflictsByUid = new Map();
for (const k of (conflicts && conflicts.list) || []) {
  for (const u of k.records) {
    if (!conflictsByUid.has(u)) conflictsByUid.set(u, []);
    conflictsByUid.get(u).push({ id: k.id, status: k.status, question: k.question });
  }
}

rmSync("dist", { recursive: true, force: true });
mkdirSync("dist", { recursive: true });
// dist/core.json exists only once a rail is in Core form, so a corpus with none builds exactly as
// before. Written before the rail pages because the product views are derived from its records.
const coreRecords = coreRails.length ? writeCoreJson() : null;
{
  const carryProblems = carryCheck(coreRecords, [...all, ...allFacts]);
  if (carryProblems.length) { rmSync("dist", { recursive: true, force: true }); console.error("Build failed:\n  " + carryProblems.join("\n  ")); process.exit(1); }
}
// Product views (an unpublished project note): derived here from core.json's records and the
// rail table, published below once the rail pages exist. A rail with no product gets no section
// and publishes a page byte-identical to a build without any of this.
const productsView = productData(coreRecords ? { records: coreRecords } : null, { rails: byRail.map(x => x.meta) }, templateHelpers(template), PROV);
if (productsView.problems.length) { rmSync("dist", { recursive: true, force: true }); console.error("Build failed:\n  " + productsView.problems.join("\n  ")); process.exit(1); }
const products = productsView.data;
// Rule reach, Move 1: the further Rules, Exceptions and states each fact card shows, from core.json
// and the product views. A rail with none gets no data key and no renderer.
const reach = reachData(coreRecords ? { records: coreRecords } : null, products);
// Change calendar, decision 1: derived once here, from the records just exported, so the write
// below, the dashboard section and checkUpcoming's later recomputation all read the one answer.
const upcoming = computeUpcoming(all, allFacts, coreRecords, snapshot, gitFileDate, built);
if (upcoming.problems.length) { rmSync("dist", { recursive: true, force: true }); console.error("Build failed:\n  " + upcoming.problems.join("\n  ")); process.exit(1); }
for (const { rail, meta, records, facts, provenance } of byRail) {
  const label = meta.record_label || "Reason Codes";
  const current = records.filter(r => !r.id.includes("@")).length;
  const currentFacts = facts.filter(f => !f.id.includes("@")).length;
  // Static text comes from this rail's own meta, so the page reads right with JavaScript off.
  // Rate wording appears only where meta.rates exists.
  const lede = current
    ? `${current} codes that cover most of what an originator sees. Each one carries the decision: retry or stop, ${meta.rates ? "which return rate it feeds, " : ""}how long the receiving institution has to send it, ${meta.rates ? "whether a written statement is required, " : ""}what the guidance rests on, and when it was last checked.`
    : currentFacts
      ? `How money moves on this rail, in ${currentFacts} sourced record${currentFacts === 1 ? "" : "s"}: what is final, what can be returned, recalled or refunded, who decides, and what the limits are. A profile belongs to the rulebook, so no reason code list is published on this page.`
      : "No records on this rail yet.";
  const gaps = meta.known_gaps || [];
  const gapsHtml = gaps.length ? `<h2>Known gaps in this build</h2><p>Not yet covered: ${gaps.map(esc).join("; ")}.${meta.rates ? ` Treat threshold management as incomplete until the codes in the ${esc(meta.rates.unauthorized?.level || "unauthorized")} bucket are all present.` : ""}</p>` : "";
  const more = reach.byRail[rail];
  const page = reachTemplate(meta.rates ? template : template.replace(/[ \t]*<!--RATES-->[\s\S]*?<!--\/RATES-->\n/, ""), !!more);
  // The page reads the twelve facets in the order the schema lists them, which tells the story
  // from finality to who decides. Files are read alphabetically, so sort here.
  const pageFacts = facts.slice().sort((a, b) => FACETS.indexOf(a.facet) - FACETS.indexOf(b.facet) || (a.id < b.id ? -1 : 1));
  // All per-build data goes in one JSON block (script#orca-corpus), which the renderer script
  // parses; "<" is escaped so no field can close the script element.
  // PS-8: provenance (this rail's RuleSources and the per-claim citations keyed by the line they
  // belong to) and the conflict register's own entries for this rail's records. Neither changes a
  // published record; both are page data, and core.json and conflicts.json already carry them
  // whole for an agent.
  const pageConflicts = Object.fromEntries(records.concat(pageFacts).map(e => [e.uid, conflictsByUid.get(e.uid)]).filter(([, v]) => v));
  const data = JSON.stringify({
    corpus: "orca-reason-codes", built, rails: [meta], entries: records, facts: pageFacts,
    ...(provenance ? { provenance } : {}), ...(Object.keys(pageConflicts).length ? { conflicts: pageConflicts } : {}),
    ...(more ? { more } : {}),
  }).replace(/</g, "\\u003c");
  const html = page
    .replace("__UNAUTH_CODES__", (meta.rates?.unauthorized?.codes || []).join(" "))
    .replace("__ADMIN_CODES__", (meta.rates?.administrative?.codes || []).join(" "))
    .replaceAll("__UNAUTH_LEVEL__", esc(meta.rates?.unauthorized?.level || ""))
    .replaceAll("__ADMIN_LEVEL__", esc(meta.rates?.administrative?.level || ""))
    .replaceAll("__OVERALL_LEVEL__", esc(meta.rates?.overall?.level || ""))
    .replace("__LEDE__", () => esc(lede))
    .replaceAll("__CODES_HIDDEN__", current ? "" : " hidden")
    .replace("__GAPS_HIDDEN__", gaps.length ? "" : " hidden")
    .replace("__GAPS__", () => gapsHtml)
    // The products section is self-contained and appears only where a product exists, so every
    // other rail's page is byte-identical to a build without it.
    .replace("__PRODUCTS__", () => railProductsHtml(products, rail) || "")
    .replace("__CHANGES__", meta.rates ? "Return timeframes and rate calculations" : "Timeframes, limits and procedures")
    .replaceAll("__TITLE__", esc(pageTitle(meta.name, label)))
    .replaceAll("__NAME__", esc(meta.name))
    .replaceAll("__AUTHORITY__", esc(meta.governing_authority))
    .replaceAll("__LABEL_LOWER__", esc(label.toLowerCase().replace(/s$/, "")))
    .replaceAll("__TOTAL__", String(current))
    // Data goes in last, so no placeholder text inside a record is ever substituted.
    .replace("__DATA__", () => data);
  mkdirSync(join("dist", rail), { recursive: true });
  writeFileSync(join("dist", rail, "index.html"), html);
}

// ---------- PS-4: the verification workbench (PS-4) ----------
// Nothing in the corpus is verified. Verification is a human act against the governing authority's
// own current text, and scripts/verify.mjs is the only way to record one, so the only thing a build
// can usefully do is say which record is worth that hour next. This section ranks every record a
// person could verify and publishes the ranking as dist/verify.html and dist/verify.json.
//
// Every factor below is computed from fields the corpus actually holds. The corpus holds no usage
// data of any kind: no request counts, no page views, no reader reports. "Likely frequency" is
// therefore two proxies, both named on the page, and never a claim about real traffic.
//
// The queue holds published reason codes, rail facts, and the Core records verify.mjs can mark
// (Rule, Exception, Mandate). It leaves out dated ids (an earlier meaning, which is history),
// superseded records, and anything already verified: a record whose tier improves leaves.
// RuleSource records describe a document rather than state a rule and verify.mjs refuses them.
// Whole months from a to b, the way a person counts them.
function monthsBetween(a, b) {
  const A = new Date(a + "T00:00:00Z"), B = new Date(b + "T00:00:00Z");
  let m = (B.getUTCFullYear() - A.getUTCFullYear()) * 12 + (B.getUTCMonth() - A.getUTCMonth());
  if (B.getUTCDate() < A.getUTCDate()) m--;
  return m;
}

// One flat row per record a person could verify, from the published files and nothing else:
// corpus.json for reason codes and rail facts, core.json for the Core records verify.mjs can mark.
// The build calls this on what it is about to publish; checkVerify calls it on what it did publish.
function queueRecords(corpus, core) {
  const rows = [];
  const cur = r => !String(r.id).includes("@");
  const live = r => r.effective_status !== "verified" && r.currency.status !== "verified" && r.currency.status !== "superseded";
  const base = (r, kind, name) => ({
    uid: r.uid, rail: r.rail, kind, name,
    eff: r.effective_status, stored: r.currency.status,
    source_class: r.source_class || null, not_public: r.currency.primary_not_public === true,
    newest_check: vNewest(r.currency), pre_rules_check: r.pre_rules_check ?? null,
    facet: r.facet || null, retry_allowed: null, money_moves: null, group: null, params: [],
    deadline: "none", deadline_unclear: false, retry_unclear: false,
    counts_toward: false, wsud: false, consumer: false,
  });
  for (const e of corpus.entries) {
    if (!cur(e) || !live(e)) continue;
    const ds = (e.facts.return_windows || []).map(w => String(w.deadline));
    rows.push({
      ...base(e, "reason code", e.name),
      retry_allowed: e.retry.allowed === true, group: e.group || null,
      deadline: vBand(ds), deadline_unclear: !ds.length || ds.every(t => V_UNSURE.test(t)),
      retry_unclear: V_UNSURE.test(String(e.retry.rule || "")),
      counts_toward: ((e.facts.counts_toward) || []).length > 0, wsud: e.facts.wsud_required === true,
      consumer: /consumer/i.test(String(e.facts.applies_to || "")),
      related: e.related || [],
    });
  }
  for (const f of corpus.facts) {
    if (!cur(f) || !live(f)) continue;
    const ds = factTimeTexts(f);
    rows.push({
      ...base(f, "rail fact", f.name),
      deadline: vBand(ds), deadline_unclear: ds.some(t => V_UNSURE.test(t)),
      related: f.related || [],
    });
  }
  for (const r of (core && core.records) || []) {
    if (!V_CORE_CLASSES.includes(r.class) || !cur(r) || !live(r)) continue;
    const win = (r.parameters && r.parameters.time_window) || null;
    const ds = [win ? String(win.text || `${win.count} ${win.unit}`) : "", String(r.statement || r.outcome || "")].filter(Boolean);
    rows.push({
      ...base(r, r.class, r.name),
      money_moves: r.money_moves === true,
      // A Core Rule states its deadline, its threshold, who bears the loss and who is eligible as
      // typed parameters, which is a stronger signal than any sentence, so the ranking reads those.
      params: Object.keys(r.parameters || {}).sort(),
      deadline: win ? vBand([String(win.unit || ""), String(win.text || "")]) : vBand(ds),
      deadline_unclear: !win && ds.some(t => V_UNSURE.test(t)),
      related: [],
    });
  }
  return rows;
}

// The score, factor by factor, and the few plain words that say why the record is where it is.
// ctx: { questions: Map uid -> question count, inbound: Map uid -> count, conflict: Map uid ->
// status, snapshot, staleMonths }.
function verifyScore(r, ctx) {
  const f = {};
  const par = new Set(r.params || []);
  const decides = r.kind === "reason code" ? (r.retry_allowed === false ? 12 : 8)
    : (r.money_moves === true || par.has("liability_holder") || V_DECIDES.has(r.facet)) ? 12
      : (V_LIMITS.has(r.facet) || par.has("time_window") || par.has("limit") || par.has("eligibility")) ? 8 : 4;
  const dl = r.deadline === "days" ? 8 : r.deadline === "fast" ? 4 : 0;
  f.consequence = decides + dl;

  const q = ctx.questions.get(r.uid) || 0;
  const inb = ctx.inbound.get(r.uid) || 0;
  const qp = q >= 3 ? 12 : q === 2 ? 8 : q === 1 ? 4 : 0;
  const ip = inb >= 6 ? 6 : inb >= 3 ? 4 : inb >= 1 ? 2 : 0;
  f.frequency = qp + ip;

  f.draft = r.eff === "draft" ? 16 : 0;

  f.evidence = (r.source_class === null ? 10 : r.source_class === "secondary" ? 8 : r.source_class === "public_primary" ? 4 : 0)
    + (r.not_public ? 4 : 0);

  const age = r.newest_check ? monthsBetween(r.newest_check, ctx.snapshot) : null;
  f.staleness = r.eff !== r.stored ? 10 : age === null ? 0 : age >= 18 ? 6 : age >= 12 ? 3 : 0;

  const cs = ctx.conflict.get(r.uid) || null;
  f.conflict = cs === "unresolved" ? 10 : cs === "resolved" ? 5 : cs === "superseded" ? 3 : 0;

  f.compliance = (r.facet === "consumer-law" || r.wsud) ? 7
    : (r.counts_toward || r.group === "consumer-dispute" || r.consumer) ? 5
      : (r.group === "authorization" || r.kind === "Mandate" || V_CONSUMER.has(r.facet)) ? 3 : 0;

  f.unclear = (r.deadline_unclear ? 3 : 0) + (r.retry_unclear ? 2 : 0);

  const score = V_FACTORS.reduce((n, [k]) => n + f[k], 0);

  // Why it sits where it does: the three heaviest factors that scored, in plain words.
  const say = {
    consequence: r.kind === "reason code"
      ? (r.retry_allowed === false ? "tells a reader not to retry" : "tells a reader when a retry is allowed")
      : r.money_moves === true ? "decides whether money moves"
        : par.has("liability_holder") ? "names who bears the loss"
          : V_DECIDES.has(r.facet) ? `decides ${String(r.facet).replace(/-/g, " ")}`
            : V_LIMITS.has(r.facet) ? `sets a ${String(r.facet).replace(/-/g, " ")} rule`
              : par.has("time_window") ? "sets a deadline"
                : par.has("limit") ? "sets a threshold"
                  : par.has("eligibility") ? "sets who is eligible" : "describes the mechanics",
    frequency: qp >= ip && q ? `${q} graded practitioner question${q === 1 ? "" : "s"} rest${q === 1 ? "s" : ""} on it`
      : inb ? `${inb} other record${inb === 1 ? "" : "s"} point${inb === 1 ? "s" : ""} at it` : "",
    draft: r.stored === "draft" ? "still a draft, nobody has checked it" : "its check has gone stale, so it reads as a draft",
    evidence: r.source_class === null ? "no source checked"
      : r.not_public ? (r.source_class === "secondary" ? "the operator's own text was not the source" : "the operator's rulebook was not the source")
        : r.source_class === "secondary" ? "secondary sources only" : "checked, but not against the rulebook",
    staleness: r.eff !== r.stored ? "its check is over the staleness line" : `its newest check is ${age} months old`,
    conflict: cs === "unresolved" ? "public sources disagree and nothing has settled it" : "public sources disagreed once",
    compliance: (r.facet === "consumer-law" || r.wsud) ? "carries a consumer protection"
      : r.counts_toward ? "feeds a return-rate threshold"
        : (r.group === "consumer-dispute" || r.consumer) ? "concerns a consumer"
          : r.kind === "Mandate" ? "places a duty on a party" : "concerns authorization or who bears a loss",
    unclear: r.deadline_unclear && r.retry_unclear ? "its deadline and its retry guidance are both marked uncertain"
      : r.deadline_unclear ? "its deadline is marked uncertain or unpublished" : "its retry guidance is marked uncertain",
  };
  // Consequence and frequency are what put a record near the top; the rest say what is wrong with
  // it. Order the phrases by what they scored, and keep the three heaviest.
  const reason = V_FACTORS.map(([k]) => [k, f[k]]).filter(([k, n]) => n > 0 && say[k])
    .sort((a, b) => b[1] - a[1] || V_FACTORS.findIndex(x => x[0] === a[0]) - V_FACTORS.findIndex(x => x[0] === b[0]))
    .slice(0, 3).map(([k]) => say[k]).join("; ");
  return { factors: f, score, reason };
}

// The whole queue, ranked. Deterministic: score, then rail, then uid, so two builds of one corpus
// publish the same order.
function verificationQueue(corpus, core, register, banks, snapshot, staleMonths) {
  const rows = queueRecords(corpus, core);
  const questions = new Map();
  for (const b of banks || []) {
    if (!b.graded) continue;
    for (const q of b.bank.questions) for (const u of new Set(q.answered_by || [])) questions.set(u, (questions.get(u) || 0) + 1);
  }
  // Inbound: distinct other records that name this uid. related on published records, used_by on
  // Core records. A record never counts itself.
  const inboundSets = new Map();
  const point = (to, from) => {
    if (to === from) return;
    if (!inboundSets.has(to)) inboundSets.set(to, new Set());
    inboundSets.get(to).add(from);
  };
  for (const r of [...corpus.entries, ...corpus.facts]) for (const u of r.related || []) point(u, r.uid);
  for (const r of (core && core.records) || []) for (const l of r.used_by || []) point(r.uid, l.from);
  const inbound = new Map([...inboundSets].map(([u, s]) => [u, s.size]));
  const conflict = new Map();
  const rank = { unresolved: 3, resolved: 2, superseded: 1 };
  for (const c of (register && register.conflicts) || []) {
    for (const u of c.records || []) {
      const had = conflict.get(u);
      if (!had || (rank[c.status] || 0) > (rank[had] || 0)) conflict.set(u, c.status);
    }
  }
  const ctx = { questions, inbound, conflict, snapshot, staleMonths };
  const scored = rows.map(r => {
    const s = verifyScore(r, ctx);
    // pre_rules_check rides along as a label; it is not a factor and moves no score.
    return { uid: r.uid, rail: r.rail, kind: r.kind, name: r.name, status: r.eff, pre_rules_check: r.pre_rules_check, score: s.score, factors: s.factors, reason: s.reason };
  });
  scored.sort((a, b) => b.score - a.score || a.rail.localeCompare(b.rail) || a.uid.localeCompare(b.uid));
  scored.forEach((x, i) => { x.rank = i + 1; });
  const byRailCount = {};
  for (const x of scored) byRailCount[x.rail] = (byRailCount[x.rail] || 0) + 1;
  const byKind = {};
  for (const x of scored) byKind[x.kind] = (byKind[x.kind] || 0) + 1;
  return {
    queue: scored,
    counts: {
      queued: scored.length,
      draft: scored.filter(x => x.status === "draft").length,
      corroborated: scored.filter(x => x.status === "corroborated").length,
      // Decision (b): of the corroborated, how many rest only on checks made before PRE_RULES_CUTOFF.
      pre_rules: scored.filter(x => x.status === "corroborated" && x.pre_rules_check === true).length,
      by_kind: byKind, by_rail: byRailCount,
      with_conflict: scored.filter(x => x.factors.conflict > 0).length,
      with_questions: scored.filter(x => x.factors.frequency >= 4).length,
      stale: scored.filter(x => x.factors.staleness === 10).length,
    },
  };
}

// dist/verify.json: the whole queue, every factor's score, the factors and the weights the build
// ranked with, and the factors it could not use. Compact, because it is bulk for machines.
function verifyJson(workbench, verified, prov, license) {
  return JSON.stringify({
    corpus: "orca-verify", ...prov, license,
    about: "The records most worth a human verifying next, ranked. Verification is a human act against the governing authority's own current text, and scripts/verify.mjs is the only way to record one. Derived from the corpus at build time and stored nowhere between builds.",
    verified,
    counts: workbench.counts,
    factors: V_FACTORS.map(([key, label, max, how]) => ({ key, label, max, how })),
    absent: V_ABSENT,
    queue: workbench.queue,
  }, null, 0) + "\n";
}

// dist/verify.html: the same queue as a page, from site/verify.html. Static HTML, no script of
// any kind, so nothing new runs in a reader's browser.
function verifyPage(tpl, workbench, verified, ctx) {
  const q = workbench.queue, c = workbench.counts;
  const plural = (n, one, many = `${one}s`) => `${n} ${n === 1 ? one : many}`;
  const state = verified === 0
    ? `<b>0</b> records are verified, so the queue is untouched. <b>${c.queued}</b> are in the queue: <b>${c.draft}</b> draft and <b>${c.corroborated}</b> corroborated.`
    : `<b>${verified}</b> ${verified === 1 ? "record is" : "records are"} verified. <b>${c.queued}</b> are in the queue: <b>${c.draft}</b> draft and <b>${c.corroborated}</b> corroborated.`;
  // Decision (b): the corroborated records whose every check predates the 2026-10-04 source rules.
  const pre = `<p id="vq-prerules"><b>${c.pre_rules}</b> of the corroborated ${c.pre_rules === 1 ? "record was" : "records were"} checked by an agent only before Orca's ${PRE_RULES_CUTOFF} source rules (docs/validator.md, every material part needs a source), and ${c.pre_rules === 1 ? "its row says" : "their rows say"} so. That is a label, not a factor: it moves no score.</p>`;
  const kinds = Object.entries(c.by_kind).sort((a, b) => b[1] - a[1]).map(([k, n]) => `${n} ${k}${n === 1 || /s$/.test(k) ? "" : "s"}`).join(", ");
  const rows = q.slice(0, V_SHOWN).map(x => `<li class="vq" data-uid="${esc(x.uid)}" data-rank="${x.rank}" data-score="${x.score}"><div class="vh"><span class="vr">${x.rank}</span><code class="vu">${esc(x.uid)}</code><span class="vk">${esc(x.kind)}, ${esc(x.status)}${x.status === "corroborated" && x.pre_rules_check === true ? `, checked before Orca's ${PRE_RULES_CUTOFF} source rules` : ""}</span><span class="vs">${x.score}</span></div>
<div class="vn">${esc(x.name)}</div>
<div class="vw">${esc(x.reason || "nothing in the corpus lifts it")}</div>
<div class="vfs">${V_FACTORS.filter(([k]) => x.factors[k] > 0).map(([k, label]) => `<span>${esc(label.toLowerCase())} ${x.factors[k]}</span>`).join("")}</div></li>`).join("\n");
  const factors = V_FACTORS.map(([key, label, max, how]) => `<li class="vfac" data-factor="${esc(key)}" data-max="${max}"><b>${esc(label)}</b><span class="vmax">up to ${max} of ${V_TOTAL}</span><span class="vhow">${esc(how)}</span></li>`).join("\n");
  const absent = V_ABSENT.map(a => `<li><b>${esc(a.factor)}</b>. ${esc(a.why)}</li>`).join("\n");
  const railRows = Object.entries(c.by_rail).sort((a, b) => b[1] - a[1] || a[0].localeCompare(b[0]))
    .map(([r, n]) => `<div class="vrow"><span class="vrn">${esc(r)}</span><span class="vrc">${plural(n, "record")} queued, top rank ${q.find(x => x.rail === r).rank}, best score ${q.find(x => x.rail === r).score}</span></div>`).join("\n");
  return tpl
    .replace("__TOKENS__", () => ctx.tokens)
    .replaceAll("__SNAPSHOT__", esc(ctx.snapshot))
    .replaceAll("__BUILT__", esc(ctx.built))
    .replaceAll("__COMMIT__", esc(ctx.commit || "unknown, git could not say"))
    .replaceAll("__QUEUED__", String(c.queued))
    .replaceAll("__SHOWN__", String(Math.min(V_SHOWN, q.length)))
    .replaceAll("__KINDS__", esc(kinds))
    .replaceAll("__STALEMONTHS__", String(ctx.staleMonths))
    .replaceAll("__CONFLICTED__", String(c.with_conflict))
    .replaceAll("__QUESTIONED__", String(c.with_questions))
    .replace("__STATE__", () => state)
    .replace("__PRERULES__", () => pre)
    .replace("__QUEUE__", () => rows)
    .replace("__FACTORS__", () => factors)
    .replace("__ABSENT__", () => absent)
    .replace("__RAILS__", () => railRows);
}

// PS-4: the workbench page and dist/verify.json, recomputed from the published corpus rather than
// trusted. The ranking is a pure function of corpus.json, core.json, conflicts.json and the graded
// banks, so running it again here proves the published order was not written by hand. A row on the
// page that the corpus does not give, or a count the queue does not give, refuses the build.
function checkVerify(read, corpus, register, banks, out) {
  const text = read("verify.json");
  if (text == null) { out.push("dist/verify.json: missing, and every build publishes the verification queue"); return; }
  const v = JSON.parse(text);
  const coreText = read("core.json");
  const want = verificationQueue(corpus, coreText == null ? null : JSON.parse(coreText), register, banks, corpus.snapshot, STALE_MONTHS);
  const same = (a, b) => JSON.stringify(a) === JSON.stringify(b);
  if (!same(v.queue, want.queue)) {
    const at = (v.queue || []).findIndex((x, i) => !same(x, want.queue[i]));
    const g = (v.queue || [])[at], e = want.queue[at];
    out.push(`dist/verify.json: its queue is not the one the corpus gives (${(v.queue || []).length} rows against ${want.queue.length}${at >= 0 ? `; first difference at rank ${at + 1}, ${g ? `${g.uid} scoring ${g.score}` : "nothing"} where the corpus gives ${e ? `${e.uid} scoring ${e.score}` : "nothing"}` : ""})`);
    return;
  }
  if (!same(v.counts, want.counts)) out.push(`dist/verify.json: counts ${JSON.stringify(v.counts)}, but its own queue gives ${JSON.stringify(want.counts)}`);
  const verified = [...corpus.entries, ...corpus.facts].filter(r => r.effective_status === "verified").length;
  if (v.verified !== verified) out.push(`dist/verify.json: says ${v.verified} records are verified, but corpus.json holds ${verified}`);
  if (!Array.isArray(v.factors) || !same(v.factors.map(x => [x.key, x.max]), V_FACTORS.map(([k, , m]) => [k, m]))) out.push("dist/verify.json: does not publish the factors and weights the build ranked with");

  const page = read("verify.html");
  if (page == null) { out.push("dist/verify.html: missing, but dist/data.html and dist/index.html link to it"); return; }
  const q = want.queue;
  const pc = /id="vq-state">[^<]*<b>(\d+)<\/b> records? (?:is|are) verified[^<]*<b>(\d+)<\/b> (?:is|are) in the queue: <b>(\d+)<\/b> draft and <b>(\d+)<\/b> corroborated/.exec(page);
  if (!pc) out.push("dist/verify.html: does not say how much is verified and how much is queued, so its figures cannot be checked");
  else if (!same(pc.slice(1).map(Number), [verified, want.counts.queued, want.counts.draft, want.counts.corroborated])) {
    out.push(`dist/verify.html: the page counts ${pc.slice(1).join(", ")}, but the corpus gives ${[verified, want.counts.queued, want.counts.draft, want.counts.corroborated].join(", ")}`);
  }
  const pr = /id="vq-prerules"><b>(\d+)<\/b> of the corroborated/.exec(page);
  if (!pr) out.push("dist/verify.html: does not say how many corroborated records were checked only before the source rules");
  else if (Number(pr[1]) !== want.counts.pre_rules) out.push(`dist/verify.html: says ${pr[1]} corroborated records were checked only before ${PRE_RULES_CUTOFF}, but the corpus gives ${want.counts.pre_rules}`);
  if (verified === 0 && !/the queue is untouched/.test(page)) out.push("dist/verify.html: nothing is verified, but the page does not say the queue is untouched");
  if (verified > 0 && /the queue is untouched/.test(page)) out.push("dist/verify.html: says the queue is untouched, but records have been verified");
  const rows = [...page.matchAll(/data-uid="([^"]+)" data-rank="(\d+)" data-score="(\d+)"/g)].map(m => [m[1], Number(m[2]), Number(m[3])]);
  const expRows = q.slice(0, V_SHOWN).map(x => [x.uid, x.rank, x.score]);
  if (!same(rows, expRows)) out.push(`dist/verify.html: lists ${rows.length} queue rows that are not the first ${expRows.length} of the queue (first difference: ${JSON.stringify(rows.find((r, i) => !same(r, expRows[i])) || null)} against ${JSON.stringify(expRows[rows.findIndex((r, i) => !same(r, expRows[i]))] || null)})`);
  const listed = [...page.matchAll(/data-factor="([^"]+)" data-max="(\d+)"/g)].map(m => [m[1], Number(m[2])]);
  if (!same(listed, V_FACTORS.map(([k, , m]) => [k, m]))) out.push(`dist/verify.html: names the factors ${listed.map(x => x.join(" ")).join(", ") || "(none)"}, but the build ranked with ${V_FACTORS.map(([k, , m]) => `${k} ${m}`).join(", ")}`);
  if (!/verify\.mjs/.test(page)) out.push("dist/verify.html: does not say that scripts/verify.mjs is the only way to record a verification");
}

// ---------- PS-9: comparing rails on the twelve rail facts (PS-9) ----------
// The MCP rail_profile tool already compares one facet across rails for an agent. This is the same
// thing for a person: pick up to four rails, read the twelve questions down the page, each cell in
// the rail's own words with its trust tier and a link to the record.
//
// The two things this page must not do are flatten and blank. It never rewrites, averages or
// normalises an answer: a cell holds the first sentence of the record's own statement and nothing
// composed. And a rail with no profile is not an empty cell; it says Orca does not hold this, which
// is a gap in Orca rather than a claim about the rail. Where a record defers to another rail, the
// cell says so and links, and the other rail's text is never copied into it.
//
// Everything below is computed from corpus.json. checkCompare runs the whole of it again over the
// published corpus and refuses a page whose data or whose rendered default disagrees, so no cell
// here can be hand-written or left behind by an edit.

// The page's own renderer, run here, so the default comparison in the static markup is written by
// the same code that rewrites it in a reader's browser. Refuses the build if its markers are gone.
function compareEngineOf(page) {
  const a = page.indexOf("// COMPARE-START"), b = page.indexOf("// COMPARE-END");
  if (a < 0 || b < a) { console.error("Build failed:\n  site/compare.html: the renderer block (COMPARE-START to COMPARE-END) is missing"); process.exit(1); }
  return runInNewContext(page.slice(a, b) + "\n;({ MAX_RAILS, esc, railsFromQuery, queryFromRails, cellHtml, facetNotes, facetHtml, tableHtml, headHtml })", {});
}

// Every rail and, for each rail that has a profile, its twelve facts cut to what a cell shows.
// corpus is corpus.json's shape, so the build and the check read the same thing. H is
// templateHelpers(template): the rail template's own clip, firstSentence and tier, run per rail
// with that rail's snapshot and governing authority, so a badge here reads exactly as it does on
// the rail page. Tier text is interned because many facts on one rail share it.
// A cell is [question, answer, scope, tier index, time band, unconfirmed, defers, points at,
// confidence]. Dated ids are earlier meanings and are not compared.
function compareData(corpus, H, prov, max, products = [], plain = new Map()) {
  const current = r => !String(r.id).includes("@");
  const facts = corpus.facts.filter(current);
  const factUids = new Set(facts.map(f => f.uid));
  const byRailFacts = new Map();
  for (const f of facts) { if (!byRailFacts.has(f.rail)) byRailFacts.set(f.rail, []); byRailFacts.get(f.rail).push(f); }
  const codeCount = new Map();
  for (const e of corpus.entries) if (current(e)) codeCount.set(e.rail, (codeCount.get(e.rail) || 0) + 1);
  const tiers = [];
  const slot = v => { const k = JSON.stringify(v); let i = tiers.findIndex(x => JSON.stringify(x) === k); if (i < 0) { i = tiers.length; tiers.push(v); } return i; };
  const rails = corpus.rails.map(m => ({
    r: m.rail, n: m.name, a: m.governing_authority,
    codes: codeCount.get(m.rail) || 0, facts: (byRailFacts.get(m.rail) || []).length,
  }));
  const cells = {};
  for (const m of corpus.rails) {
    const mine = byRailFacts.get(m.rail);
    if (!mine || !mine.length) continue;
    const h = H(m.snapshot, m.governing_authority);
    const obj = {};
    for (const f of [...mine].sort((a, b) => FACET_QUESTION.findIndex(x => x[0] === a.facet) - FACET_QUESTION.findIndex(x => x[0] === b.facet))) {
      const view = {
        status: f.effective_status || f.currency.status, storedStatus: f.currency.status,
        effReason: f.effective_status_reason || null, sourceClass: f.source_class || null,
        sources: Array.isArray(f.currency.corroboration) ? f.currency.corroboration : [],
        notPublic: f.currency.primary_not_public === true, verified: f.currency.last_verified,
        edition: f.currency.source_edition, preRules: f.pre_rules_check === true,
      };
      const t = h.tier(view);
      const defers = deferralsOf(f, factUids);
      // A same-facet link to another rail that the record does not defer to. Shown as a pointer to
      // a neighbouring answer, never as this rail's answer.
      const points = (f.related || []).filter(u => factUids.has(u) && u !== f.uid
        && u.slice(0, u.indexOf(":")) !== f.rail && u.slice(u.indexOf(":") + 1) === f.facet && !defers.includes(u));
      const times = factTimeTexts(f);
      obj[f.facet] = [
        h.clip(f.name, 160), h.firstSentence(f.statement), h.clip(String(f.applies_to || ""), 200),
        slot([t.k, t.label, t.say]), vBand(times),
        [...times, String(f.caveat || "")].some(x => V_UNSURE.test(x)) ? 1 : 0,
        defers, points, f.basis.confidence,
      ];
    }
    cells[m.rail] = obj;
  }
  const withProfile = rails.filter(x => x.facts).map(x => x.r);
  const defaults = [...COMPARE_DEFAULT.filter(r => withProfile.includes(r)),
    ...withProfile.filter(r => !COMPARE_DEFAULT.includes(r))].slice(0, max);
  return { index: "orca-compare", ...prov, facets: FACET_QUESTION, defaults, rails, tiers, cells,
    products: compareProducts(products, slot, plain), product_text: { inherited: PRODUCT_INHERITED, none: PRODUCT_INHERITED_NONE } };
}

// Product view slice 4: a product as a column (an unpublished project note, section 11). Cut from
// the build's own product views (products.json's `products`), never composed: per facet, the
// product's own Rules by name with each Rule's own tier and a link to it on the product page; per
// facet with none, the rail fact the view inherits, by uid and name only, so its statement and its
// badge never sit in a product's cell. The trust split is the view's member count, and `lead` marks
// a product whose every member is draft. A view has no status of its own, so none is carried.
// A member's tier as the page says it: the derived page text where the caller holds it, else the stored one.
function tierText(plain, r) { const t = plain.get(r.uid) || r.tier; return [t.k, t.label, t.say]; }
// How many of a product's member records read as carried over by the migration in the page tier
// (all: every check on the record; some: part of them). Zero where the caller holds no page tier.
function carriedMembers(p, plain) {
  const mem = [p.transaction_type, ...["rules", "mandates", "states", "code_sets", "reason_codes"].flatMap(k => p[k] || [])].filter(Boolean);
  const c = mem.map(r => plain.get(r.uid)?.carry);
  return { all: c.filter(x => x === "all").length, some: c.filter(x => x === "some").length };
}
// The product page's sentence about them, or nothing where none was carried.
function carryText(p, plain) {
  const { all, some } = carriedMembers(p, plain);
  if (!all && !some) return "";
  const n = all + some, rec = k => `${k} record${k === 1 ? "" : "s"}`;
  return ` Of these, ${[all ? `${rec(all)} rest${all === 1 ? "s" : ""} only on checks` : "", some ? `${rec(some)} in part on checks` : ""].filter(Boolean).join(" and ")} carried over from the record${n === 1 ? " it was" : "s they were"} split from in the 2026-09 migration and not re-read since; ${n === 1 ? "its badge says" : "their badges say"} so.`;
}
function compareProducts(products, slot, plain = new Map()) {
  return (products || []).map(p => {
    const rows = {};
    for (const f of FACETS) {
      const mine = p.rules.filter(r => r.facet === f);
      if (mine.length) rows[f] = mine.map(r => [r.name, `${p.page}#${productRuleId(r.uid)}`, slot(tierText(plain, r))]);
    }
    const inh = {};
    for (const i of p.inherited) if (!rows[i.facet]) inh[i.facet] = i.fact_uid ? [i.fact_uid, i.fact_name] : null;
    const cm = carriedMembers(p, plain);
    return {
      u: p.uid, r: p.rail, rn: p.rail_name, n: p.name, page: p.page, trust: p.trust,
      lead: p.trust.members > 0 && p.trust.by_status.draft === p.trust.members ? 1 : 0,
      unf: p.rules.filter(r => !r.facet).length, rows, inh,
      ...(cm.all + cm.some ? { cy: cm.all + cm.some } : {}),
    };
  });
}

// dist/compare.html, from site/compare.html: the data block, the rail picker, and the default
// comparison rendered by the page's own renderer so a reader with no JavaScript still gets a page.
function comparePage(tpl, data, E, ctx) {
  const withP = data.rails.filter(x => x.facts), without = data.rails.filter(x => !x.facts);
  const box = x => {
    const on = data.defaults.includes(x.r);
    return `<li><input type="checkbox" id="rx-${esc(x.r)}" value="${esc(x.r)}"${on ? " checked" : ""}><label for="rx-${esc(x.r)}"><span class="rid">${esc(x.r)}</span> ${esc(x.n)}</label></li>`;
  };
  const group = (head, list, each = box) => `<p class="grp">${head}</p>\n<ul>\n${list.map(each).join("\n")}\n</ul>`;
  // A product is ticked by its uid, the same id the address carries; never checked by default.
  const pbox = p => `<li><input type="checkbox" id="rx-${esc(p.u)}" value="${esc(p.u)}"><label for="rx-${esc(p.u)}">${esc(p.n)} <span class="rid">product on ${esc(p.r)}${p.lead ? ", every record draft" : ""}</span></label></li>`;
  const picker = [
    group(`${withP.length} rails with a rail profile, twelve facts each`, withP),
    group(`${without.length} rails with no profile. Pick one to see what Orca not holding a fact looks like.`, without),
    ...(data.products.length ? [group(`${data.products.length} products built on a rail. Each column shows the product's own rules, and links the rail's answer where it holds none.`, data.products, pbox)] : []),
  ].join("\n");
  return tpl
    .replace("__TOKENS__", () => ctx.tokens)
    .replaceAll("__SNAPSHOT__", esc(ctx.snapshot))
    .replaceAll("__BUILT__", esc(ctx.built))
    .replaceAll("__COMMIT__", esc(ctx.commit || "unknown, git could not say"))
    .replaceAll("__MAX__", String(E.MAX_RAILS))
    .replaceAll("__RAILS__", String(data.rails.length))
    .replaceAll("__WITH__", String(withP.length))
    .replaceAll("__WITHOUT__", String(without.length))
    .replaceAll("__PRODUCTS__", String(data.products.length))
    .replace("__URLNOTE__", () => esc(`This page's address now names ${data.defaults.join(", ")}. Copy it to share this comparison.`))
    .replace("__PICKER__", () => picker)
    .replace("__STATIC__", () => E.tableHtml(data, data.defaults))
    .replace("__DATA__", () => JSON.stringify(data).replace(/</g, "\\u003c"));
}

// PS-9: the comparison page, recomputed from the published corpus rather than trusted. The data
// block is a pure function of corpus.json, and the default table is a pure function of the data
// block through the page's own renderer, so running both again here proves every cell came from
// the corpus. A cell the corpus does not give, a rail listed as having a profile it does not have,
// or a rendered table the data does not produce all refuse the build.
function checkCompare(read, corpus, tpl, out) {
  const page = read("compare.html");
  if (page == null) { out.push("dist/compare.html: missing, and dist/index.html links to it"); return; }
  const m = /<script type="application\/json" id="orca-compare">([\s\S]*?)<\/script>/.exec(page);
  if (!m) { out.push("dist/compare.html: carries no orca-compare data block, so its cells cannot be checked"); return; }
  let got;
  try { got = JSON.parse(m[1].replace(/\\u003c/g, "<")); }
  catch { out.push("dist/compare.html: its orca-compare data block is not valid JSON"); return; }
  const E = compareEngineOf(page);
  const prov = { format_version: corpus.format_version ?? null, built: corpus.built ?? null, snapshot: corpus.snapshot ?? null, commit: corpus.commit ?? null };
  // Product columns are recomputed from the published products.json, which checkProducts in turn
  // recomputes from core.json, so a column is two pure steps from the records.
  const pjText = read("products.json");
  let pj = null;
  if (pjText != null) { try { pj = JSON.parse(pjText); } catch { out.push("dist/compare.html: products.json is not valid JSON, so its product columns cannot be checked"); return; } }
  // The page text of a product rule's tier counts hosts, which only core.json can say (products.json
  // keeps the stored tier), so the same derivation the build ran is run again from core.json.
  const coreText = read("core.json");
  const plain = coreText != null ? productData(JSON.parse(coreText), corpus, templateHelpers(tpl), prov).plain : new Map();
  const want = compareData(corpus, templateHelpers(tpl), prov, E.MAX_RAILS, pj ? pj.products || [] : [], plain);
  const same = (a, b) => JSON.stringify(a) === JSON.stringify(b);
  for (const [k, v] of Object.entries(prov)) if ((got[k] ?? null) !== v) out.push(`dist/compare.html: its data block is stamped ${k} ${JSON.stringify(got[k] ?? null)}, but corpus.json is stamped ${JSON.stringify(v)}`);
  if (!same(got.facets, FACET_QUESTION)) { out.push("dist/compare.html: the twelve facet rows it publishes are not the twelve the schema defines"); return; }
  if (!same(got.rails, want.rails)) {
    const at = (got.rails || []).findIndex((x, i) => !same(x, want.rails[i]));
    out.push(`dist/compare.html: its rail list is not the one the corpus gives (first difference: ${JSON.stringify((got.rails || [])[at] ?? null)} against ${JSON.stringify(want.rails[at] ?? null)})`);
    return;
  }
  for (const r of want.rails.map(x => x.r)) {
    const a = got.cells[r], b = want.cells[r];
    if (!a !== !b) { out.push(`dist/compare.html: ${r} ${a ? "is given cells the corpus does not hold" : "holds rail facts the page publishes no cells for"}`); return; }
    if (!b) continue;
    // Tier text is interned, so compare each cell with its tier resolved rather than its index.
    const resolve = (c, tiers) => c && [c[0], c[1], c[2], tiers[c[3]], c[4], c[5], c[6], c[7], c[8]];
    for (const [facet, cell] of Object.entries(b)) {
      if (!same(resolve(a[facet], got.tiers), resolve(cell, want.tiers))) {
        out.push(`dist/compare.html: the cell for ${r}:${facet} is not the one the corpus gives (${JSON.stringify(resolve(a[facet], got.tiers))} against ${JSON.stringify(resolve(cell, want.tiers))})`);
        return;
      }
    }
    for (const facet of Object.keys(a)) if (!b[facet]) { out.push(`dist/compare.html: publishes a cell for ${r}:${facet}, which the corpus does not hold`); return; }
  }
  // Product columns: the same views products.json holds, with each rule's tier resolved.
  const resolveP = (p, tiers) => p && { ...p, rows: Object.fromEntries(Object.entries(p.rows || {}).map(([f, rs]) => [f, rs.map(x => [x[0], x[1], tiers[x[2]]])])) };
  const gp = got.products || [];
  if (gp.length !== want.products.length || want.products.some((p, i) => !same(resolveP(gp[i], got.tiers), resolveP(p, want.tiers)))) {
    const at = Math.max(0, want.products.findIndex((p, i) => !same(resolveP(gp[i], got.tiers), resolveP(p, want.tiers))));
    out.push(`dist/compare.html: its product columns are not the ones products.json gives (first difference at ${(want.products[at] || gp[at] || {}).u || `column ${at}`})`);
  }
  if (!same(got.product_text, want.product_text)) out.push("dist/compare.html: the caveat its inherited product cells carry is not the build's own wording");
  if (!same(got.defaults, want.defaults)) out.push(`dist/compare.html: opens on ${got.defaults.join(", ") || "nothing"}, but the corpus gives ${want.defaults.join(", ")}`);
  const table = /<div id="table">\n([\s\S]*?)\n<\/div>/.exec(page);
  if (!table) out.push("dist/compare.html: carries no rendered comparison, so a reader with no JavaScript is served an empty page");
  else if (table[1] !== E.tableHtml(got, got.defaults)) out.push("dist/compare.html: the comparison in its markup is not the one its own renderer gives for the rails it opens on");
  const heldCells = Object.values(want.cells).reduce((n, o) => n + Object.keys(o).length, 0);
  if (heldCells !== corpus.facts.filter(f => !String(f.id).includes("@")).length) {
    out.push(`dist/compare.html: covers ${heldCells} rail facts, but corpus.json holds ${corpus.facts.filter(f => !String(f.id).includes("@")).length} current ones`);
  }
}

// ---------- Product views: derivation, pages, data and checks ----------
// Everything below is a pure function of core.json (the Core records with their computed
// effective_status and source_class, and the rail facts with the Rules they list) and of
// corpus.json's rail table. checkProducts runs the whole of it again over the published files and
// refuses a products.json, a product page or a rail page section that disagrees, so no view can be
// hand-written or left behind by an edit. Nothing here composes a sentence about a rule: a rail
// fact is linked by name and its statement is never copied, and the view has no status of its own.
function productSlug(id) { return String(id).replace(/^txn\./, ""); }
// The anchor of one Rule on its product page. The comparison page links a product column's rules
// by the same function, so a link there cannot drift from the id the page gives the rule.
function productRuleId(uid) { return `r-${String(uid).replace(/[^A-Za-z0-9-]/g, "_")}`; }
// The order of a product's own states: a state nobody precedes first, then whatever it precedes,
// ties broken by uid, so the page reads the lifecycle from its start.
function orderStates(states) {
  const uids = new Set(states.map(s => s.uid));
  const before = new Map(states.map(s => [s.uid, 0]));
  for (const s of states) for (const l of s.relations || []) if (l.type === "precedes" && uids.has(l.to)) before.set(l.to, before.get(l.to) + 1);
  const out = [], left = new Set(uids);
  while (left.size) {
    const ready = [...left].filter(u => before.get(u) === 0).sort();
    const u = ready.length ? ready[0] : [...left].sort()[0];
    left.delete(u);
    out.push(states.find(s => s.uid === u));
    for (const l of out.at(-1).relations || []) if (l.type === "precedes" && left.has(l.to)) before.set(l.to, before.get(l.to) - 1);
  }
  return out;
}
function productData(core, corpus, H, prov) {
  const problems = [];
  const plain = new Map();
  const recs = new Map((core && core.records ? core.records : []).map(r => [r.uid, r]));
  const current = r => !String(r.id).includes("@");
  const ofClass = cls => [...recs.values()].filter(r => r.class === cls && current(r)).sort((a, b) => a.uid < b.uid ? -1 : 1);
  const links = (r, types) => (r.relations || []).filter(l => !types || types.has(l.type));
  const railMeta = new Map(corpus.rails.map(m => [m.rail, m]));
  const facts = [...recs.values()].filter(r => r.kind === "rail-fact" && Array.isArray(r.rules) && current(r));
  const view = r => ({
    status: r.effective_status || r.currency.status, storedStatus: r.currency.status, effReason: r.effective_status_reason || null,
    sourceClass: r.source_class || null, sources: Array.isArray(r.currency.corroboration) ? r.currency.corroboration : [],
    notPublic: r.currency.primary_not_public === true, verified: r.currency.last_verified, edition: r.currency.source_edition,
    preRules: r.pre_rules_check === true,
  });
  const products = [], thin = [], candidates = [], entryClasses = [];
  for (const T of ofClass("TransactionType")) {
    const m = railMeta.get(T.rail);
    if (!m) continue;
    const h = H(m.snapshot, m.governing_authority);
    // The stored tier counts sources only; the page text also counts hosts, from each RuleSource's URL.
    // That text goes in `plain`, beside the data. What a reader of the data needs to say the same thing
    // (the maintainer, 2026-09-28) goes in `check`: the record's own corroboration list, counted by the page's own
    // agentCheck and isCarried, so a page and a data reader can never count differently. sources is the
    // number of corroborations, hosts the distinct hosts of their source URLs (null where a source has no
    // URL to read one from, as on the page), carried how many of them the 2026-09 migration carried over;
    // null where the record holds no corroboration. It says nothing of status: a stale check keeps its
    // counts, and effective_status is what says whether the check still counts.
    const checkOf = urls => { if (!urls.length) return null; const ck = h.agentCheck(urls); return { sources: urls.length, hosts: ck ? ck.h : null, carried: urls.filter(u => u.carried).length }; };
    const brief = r => { const v = view(r), t = h.tier(v), urls = sourceUrls(recs, r.currency.corroboration); plain.set(r.uid, h.tier({ ...v, sources: urls })); return { uid: r.uid, name: r.name, status: v.status, stored_status: v.storedStatus, source_class: v.sourceClass, confidence: r.basis ? r.basis.confidence : null, tier: { k: t.k, label: t.label, say: t.say }, check: checkOf(urls), pre_rules_check: r.pre_rules_check ?? null, ...(r.currency.primary_not_public === true ? { primary_not_public: true } : {}) }; };
    const rulesDirect = ofClass("Rule").filter(r => links(r, P_APPLIES).some(l => l.to === T.uid));
    const mandOwn = ofClass("Mandate").filter(r => { const a = links(r, P_AUTH); return a.length > 0 && a.every(l => l.to === T.uid); });
    const mandRules = new Set();
    for (const md of mandOwn) for (const l of links(md, P_MANDATE_RULES)) if (recs.get(l.to) && recs.get(l.to).class === "Rule") mandRules.add(l.to);
    const ruleUids = new Set([...rulesDirect.map(r => r.uid), ...mandRules]);
    const rules = [...ruleUids].map(u => recs.get(u)).filter(current);
    // Own: a Rule that applies to this type alone, the type's own Mandates, and the Rules reached
    // through them. A state or code set is the product's own only when every link it hangs on lands here.
    const own = new Set([...rulesDirect.filter(r => links(r, P_APPLIES).every(l => l.to === T.uid)).map(r => r.uid), ...mandRules, ...mandOwn.map(r => r.uid)]);
    const allIn = (r, types) => { const ls = links(r, types); return ls.length > 0 && ls.every(l => own.has(l.to)); };
    const statesOwn = orderStates(ofClass("LifecycleState").filter(r => allIn(r, P_GOV)));
    const codesetsOwn = ofClass("CodeSet").filter(r => allIn(r, P_SEE));
    const reasonCodes = ofClass("ReasonCode").filter(r => links(r, P_APPLIES).some(l => l.to === T.uid));
    const anchors = [];
    if (mandOwn.length) anchors.push(`${mandOwn.length === 1 ? "an authorisation" : `${mandOwn.length} authorisations`} of its own`);
    if (statesOwn.length >= 2) anchors.push(`a lifecycle of its own (${statesOwn.length} states)`);
    if (codesetsOwn.length) anchors.push(`${codesetsOwn.length === 1 ? "a code set" : `${codesetsOwn.length} code sets`} of its own`);
    const anchored = anchors.length > 0;
    const listing = { uid: T.uid, name: T.name, rail: T.rail, rules: rules.length };
    if (!anchored) {
      if (!T.sec_code && rules.length >= PRODUCT_FLOOR) candidates.push({ ...listing, why: PRODUCT_CANDIDATE });
      continue;
    }
    if (T.sec_code) { entryClasses.push({ ...listing, sec_code: T.sec_code, anchor: anchors.join(", "), why: PRODUCT_TEXT.sec_code }); continue; }
    if (rules.length < PRODUCT_FLOOR) { thin.push({ ...listing, anchor: anchors.join(", "), why: `${PRODUCT_THIN}: ${rules.length} of the ${PRODUCT_FLOOR} Rules a page needs` }); continue; }
    const slug = productSlug(T.id);
    if (slug === "index") { problems.push(`${T.uid}: its product page would be ${T.rail}/index.html, which is the rail page; a product's page is named from its TransactionType id, and txn.index cannot be one`); continue; }
    if (!/^[a-z0-9][a-z0-9-]*$/.test(slug)) { problems.push(`${T.uid}: id ${JSON.stringify(T.id)} cannot name a product page`); continue; }
    // Roles: who gives and receives the authorisation, and whom the product's Rules bind.
    const roles = new Map();
    const role = (u, via) => { const r = recs.get(u); if (!r || r.class !== "Role") return; if (!roles.has(u)) roles.set(u, { uid: u, name: r.name, kind: r.kind, via: [] }); if (!roles.get(u).via.includes(via)) roles.get(u).via.push(via); };
    for (const md of mandOwn) for (const l of links(md, new Set(["given_by", "given_to"]))) role(l.to, l.type);
    for (const r of rules) for (const l of links(r, new Set(["binds"]))) role(l.to, "binds");
    const named = u => { const r = recs.get(u); return { uid: u, name: r ? r.name : u }; };
    // citation-proposal.md decision 3: the RuleSource a member cites, carried onto products.json so a
    // product member can be cited by document and section, not only by uid. Read off the member's own
    // sourced_from links; a member with none carries an empty list, which is a fact about the corpus,
    // not something this view invents.
    const memberSources = r => links(r, new Set(["sourced_from"])).map(l => {
      const src = recs.get(l.to);
      return src && src.class === "RuleSource" ? { uid: src.uid, name: src.name, url: src.url, source_class: src.source_class, edition: src.edition, section: l.section || null } : null;
    }).filter(Boolean);
    const excOwn = new Set(ofClass("Exception").filter(e => { const parts = rules.filter(r => links(r, new Set(["part_of"])).some(l => l.to === e.uid)); return parts.length && ofClass("Rule").filter(r => links(r, new Set(["part_of"])).some(l => l.to === e.uid)).every(r => own.has(r.uid)); }).map(e => e.uid));
    const exceptions = new Map();
    const exc = (u, from, type) => { const e = recs.get(u); if (!e || e.class !== "Exception") return; if (!exceptions.has(u)) exceptions.set(u, { uid: u, name: e.name, shared: !excOwn.has(u), via: [] }); exceptions.get(u).via.push({ from, type }); };
    for (const md of mandOwn) for (const l of links(md, new Set(["disputed_via"]))) exc(l.to, md.uid, "disputed_via");
    for (const r of rules) for (const l of links(r, new Set(["part_of"]))) exc(l.to, r.uid, "part_of");
    const facetOf = f => FACET_QUESTION.find(x => x[0] === f);
    const ruleRows = rules.map(r => {
      const applies = links(r, P_APPLIES).map(l => l.to);
      const p = r.parameters || {};
      const direct = rulesDirect.some(x => x.uid === r.uid), viaMandate = mandRules.has(r.uid);
      return {
        ...brief(r), statement: r.statement, facet: r.facet || null, rests_on: r.rests_on,
        via: direct && viaMandate ? "both" : direct ? "applies_to" : "mandate",
        also_applies_to: applies.filter(u => u !== T.uid).map(named),
        parameters: ["time_window", "limit", "fee"].filter(k => p[k] && typeof p[k].text === "string").map(k => ({ kind: k, text: p[k].text })),
        part_of: links(r, new Set(["part_of"])).map(l => l.to),
        sources: memberSources(r),
      };
    }).sort((a, b) => (a.facet ? FACETS.indexOf(a.facet) : FACETS.length) - (b.facet ? FACETS.indexOf(b.facet) : FACETS.length) || (a.uid < b.uid ? -1 : 1));
    const facetsHeld = new Set(ruleRows.map(r => r.facet).filter(Boolean));
    const railFacts = facts.filter(f => f.rail === T.rail);
    const inherited = FACET_QUESTION.filter(([f]) => !facetsHeld.has(f)).map(([facet, label, question]) => {
      const f = railFacts.find(x => x.facet === facet);
      return { facet, label, question, fact_uid: f ? f.uid : null, fact_name: f ? f.name : null };
    });
    const differs = railFacts.filter(f => f.rules.some(u => ruleUids.has(u))).map(f => ({ facet: f.facet, label: (facetOf(f.facet) || [f.facet, f.facet])[1], fact_uid: f.uid, fact_name: f.name, rules: f.rules.filter(u => ruleUids.has(u)).map(named) }))
      .sort((a, b) => FACETS.indexOf(a.facet) - FACETS.indexOf(b.facet));
    const members = [T, ...rules, ...mandOwn, ...statesOwn, ...codesetsOwn, ...reasonCodes];
    const byStatus = Object.fromEntries(TIERS.map(t => [t, members.filter(r => view(r).status === t).length]));
    const strongest = members.map(r => r.source_class).filter(Boolean).sort((a, b) => (P_RANK[a] ?? 9) - (P_RANK[b] ?? 9))[0] || null;
    products.push({
      uid: T.uid, id: T.id, slug, rail: T.rail, rail_name: m.name, governing_authority: m.governing_authority, snapshot: m.snapshot,
      page: `${T.rail}/${slug}.html`, file: `data/products/${T.rail}/${slug}.json`,
      name: T.name, anchor: anchors.join(", "),
      transaction_type: { ...brief(T), summary: T.summary, effective_since: T.currency.effective_since, effective_note: T.currency.effective_note, source_edition: T.currency.source_edition, directions: T.directions, account_types: T.account_types, sources: memberSources(T) },
      counts: { rules: rules.length, mandates: mandOwn.length, states: statesOwn.length, code_sets: codesetsOwn.length, reason_codes: reasonCodes.length, roles: roles.size, members: members.length },
      trust: { members: members.length, by_status: byStatus, strongest_source_class: strongest },
      roles: [...roles.values()].sort((a, b) => a.uid < b.uid ? -1 : 1),
      mandates: mandOwn.map(md => ({
        ...brief(md), summary: md.summary, form: md.form, scope: md.scope, constraints: md.constraints || null,
        governed_by: links(md, P_GOV).map(l => named(l.to)), revoked_via: links(md, new Set(["revoked_via"])).map(l => named(l.to)),
        evidenced_by: links(md, new Set(["evidenced_by"])).map(l => named(l.to)),
        disputed_via: links(md, new Set(["disputed_via"])).map(l => ({ ...named(l.to), shared: !excOwn.has(l.to) })),
        given_by: links(md, new Set(["given_by"])).map(l => ({ ...named(l.to), note: l.note || null })),
        given_to: links(md, new Set(["given_to"])).map(l => ({ ...named(l.to), note: l.note || null })),
        sources: memberSources(md),
      })),
      states: statesOwn.map(s => ({ ...brief(s), summary: s.summary, terminal: s.terminal, money_moved: s.money_moved, visible_as: s.visible_as ?? null, precedes: links(s, new Set(["precedes"])).map(l => named(l.to)), sources: memberSources(s) })),
      code_sets: codesetsOwn.map(c => ({ ...brief(c), summary: c.summary, owner: c.owner, complete: c.complete, values: c.values.map(v => ({ code: v.code, name: v.name })), sources: memberSources(c) })),
      reason_codes: reasonCodes.map(c => ({ ...brief(c), id: c.id, summary: c.summary, sources: memberSources(c) })),
      rules: ruleRows,
      inherited, differs,
      exceptions: [...exceptions.values()].sort((a, b) => a.uid < b.uid ? -1 : 1),
    });
  }
  const railsWith = [...new Set(products.map(p => p.rail))];
  return {
    problems,
    plain,
    data: {
      corpus: "orca-products", ...prov,
      definition: PRODUCT_TEXT.definition, derivation: { anchor: PRODUCT_TEXT.anchor, sec_code: PRODUCT_TEXT.sec_code, floor: PRODUCT_FLOOR, floor_meaning: PRODUCT_TEXT.floor, members: PRODUCT_TEXT.members, view: PRODUCT_TEXT.own },
      counts: { products: products.length + thin.length, rendered: products.length, thin: thin.length, candidates: candidates.length, entry_classes: entryClasses.length, rails: railsWith.length },
      page_path: "{rail}/{slug}.html", file_path: "data/products/{rail}/{slug}.json",
      products, thin, candidates, entry_classes: entryClasses,
    },
  };
}

// The body of one product page. Every sentence is a record's own; the labels and counts are the
// build's. A rail fact is linked by name and its statement never copied.
function productHtml(p, plain = new Map()) {
  // The badge carries the page text of the tier (with the agent check's source and host counts) where
  // the caller holds it; products.json keeps the stored tier, which counts sources only.
  const badge = r => { const t = plain.get(r.uid) || r.tier; return `<span class="tier tk-${esc(t.k)}" title="${esc(t.say)}">${esc(t.label)}</span>`; };
  // Core records are published whole in core.json, not one file each, so a uid is shown as the
  // name it goes by there rather than linked to a file that does not exist.
  const rec = r => `<code class="rid">${esc(r.uid)}</code>`;
  const ruleAnchor = u => `#${esc(productRuleId(u))}`;
  const ruleLink = x => `<a href="${ruleAnchor(x.uid)}">${esc(x.name)}</a>`;
  const factLink = (uid, name) => `<a href="index.html#fact-${esc(uid.slice(uid.indexOf(":") + 1))}">${esc(name)}</a>`;
  const plural = (n, one, many = `${one}s`) => `${n} ${n === 1 ? one : many}`;
  const T = p.transaction_type, c = p.counts, t = p.trust;
  const tiers = TIERS.filter(k => t.by_status[k]).map(k => `${t.by_status[k]} ${k}`).join(", ");
  const blocks = [];
  blocks.push(`<section class="pb" id="what"><h2>What it is</h2>
<p class="pintro">${badge(T)} The name and summary are the TransactionType record's own, with its own status. This product is derived by the build from ${plural(t.members, "record")} that already exist (${tiers}; strongest source class ${esc(t.strongest_source_class ? t.strongest_source_class.replace(/_/g, " ") : "none, nothing checked yet")}), and the page carries no status, confidence or corroboration of its own. Corroborated means an agent checked the record against public sources, and its badge says how many sources on how many hosts; only verified means a person checked it against the governing text.${carryText(p, plain)}</p>
<p class="stmt">${esc(T.summary)}</p>
<dl class="kv"><dt>Anchor</dt><dd>${esc(p.anchor)}</dd><dt>Effective since</dt><dd>${esc(T.effective_since)}</dd><dt>Confidence</dt><dd>${esc(T.confidence || "none")}</dd><dt>Record</dt><dd>${rec(T)}</dd></dl>
</section>`);
  blocks.push(`<section class="pb" id="who"><h2>Who can use it</h2>
${p.roles.length ? `<ul class="roles">${p.roles.map(r => `<li><b>${esc(r.name)}</b> <span class="via">${esc(r.kind)}; ${esc(r.via.map(v => ({ given_by: "gives the authorisation", given_to: "receives the authorisation", binds: "bound by its rules" })[v] || v).join(", "))}</span></li>`).join("")}</ul>` : `<p class="none">No Role is linked from this product's records.</p>`}
</section>`);
  const constraintText = k => ({ amount_range: "Amount", budget: "Budget", recurrence: "Recurrence", execution_window: "Execution window", counterparties: "Counterparties" })[k] || k;
  blocks.push(`<section class="pb" id="auth"><h2>How it is authorised</h2>
${p.mandates.length ? p.mandates.map(md => `<article class="card" id="m-${esc(md.uid.replace(/[^A-Za-z0-9-]/g, "_"))}">
<h3>${esc(md.name)} ${badge(md)}</h3>
<p class="stmt">${esc(md.summary)}</p>
<dl class="kv"><dt>Form</dt><dd>${esc(md.form)}</dd>
<dt>Scope</dt><dd><ul>${md.scope.map(s => `<li>${esc(s)}</li>`).join("")}</ul></dd>
${md.constraints ? Object.entries(md.constraints).map(([k, v]) => `<dt>${esc(constraintText(k))}</dt><dd>${esc(v.text)}</dd>`).join("") : ""}
${md.given_by.length ? `<dt>Given by</dt><dd>${md.given_by.map(x => `${esc(x.name)}${x.note ? ` <span class="note">${esc(x.note)}</span>` : ""}`).join("; ")}</dd>` : ""}
${md.given_to.length ? `<dt>Given to</dt><dd>${md.given_to.map(x => `${esc(x.name)}${x.note ? ` <span class="note">${esc(x.note)}</span>` : ""}`).join("; ")}</dd>` : ""}
${md.governed_by.length ? `<dt>Governed by</dt><dd>${md.governed_by.map(ruleLink).join("; ")}</dd>` : ""}
${md.revoked_via.length ? `<dt>Cancelled through</dt><dd>${md.revoked_via.map(ruleLink).join("; ")}</dd>` : ""}
${md.evidenced_by.length ? `<dt>Evidenced by</dt><dd>${md.evidenced_by.map(ruleLink).join("; ")}</dd>` : ""}
${md.disputed_via.length ? `<dt>Disputed through</dt><dd>${md.disputed_via.map(x => `${esc(x.name)}${x.shared ? " <span class=\"shared\">shared with the rail</span>" : ""}`).join("; ")}</dd>` : ""}
<dt>Record</dt><dd>${rec(md)}</dd></dl>
</article>`).join("\n") : `<p class="none">No authorisation record of its own is held for this product.</p>`}
</section>`);
  blocks.push(`<section class="pb" id="states"><h2>States Orca holds</h2>
${p.states.length ? `<ol class="states">${p.states.map(s => `<li><b>${esc(s.name)}</b> ${badge(s)}<p class="stmt">${esc(s.summary)}</p><p class="meta">${s.visible_as ? `Visible as: ${esc(s.visible_as)}. ` : ""}${s.terminal ? "Terminal. " : ""}Money moved: ${esc(s.money_moved)}.${s.precedes.length ? ` Then: ${s.precedes.map(x => esc(x.name)).join("; ")}.` : ""} ${rec(s)}</p></li>`).join("")}</ol><p class="note">The states listed are the ones Orca holds for this product, in the order their own records give; a state the corpus does not hold is a gap, not an absence.</p>` : `<p class="none">No lifecycle state of its own is held for this product.</p>`}
</section>`);
  blocks.push(`<section class="pb" id="codes"><h2>Its own codes</h2>
${p.code_sets.length || p.reason_codes.length ? [
    ...p.code_sets.map(cs => `<article class="card"><h3>${esc(cs.name)} ${badge(cs)}</h3><p class="stmt">${esc(cs.summary)}</p><p class="meta">Owner: ${esc(cs.owner)}. ${cs.complete ? "The record marks this list complete." : "The record marks this list incomplete."} ${plural(cs.values.length, "value")}. ${rec(cs)}</p><table class="codes"><tbody>${cs.values.map(v => `<tr><td>${esc(v.code)}</td><td>${esc(v.name)}</td></tr>`).join("")}</tbody></table></article>`),
    ...(p.reason_codes.length ? [`<ul class="rcodes">${p.reason_codes.map(r => `<li><b>${esc(r.id)}</b> ${esc(r.name)} ${badge(r)} ${rec(r)}</li>`).join("")}</ul>`] : []),
  ].join("\n") : `<p class="none">No code set or reason code of its own is held for this product.</p>`}
</section>`);
  const timed = p.rules.filter(r => r.parameters.length);
  blocks.push(`<section class="pb" id="timings"><h2>Timings and limits</h2>
${timed.length ? `<table class="params"><thead><tr><th>Rule</th><th>Parameter</th><th>As typed on the record</th></tr></thead><tbody>${timed.flatMap(r => r.parameters.map(q => `<tr><td>${ruleLink(r)} ${badge(r)}</td><td>${esc(q.kind.replace(/_/g, " "))}</td><td>${esc(q.text)}</td></tr>`)).join("")}</tbody></table>` : `<p class="none">No product Rule carries a typed time window, limit or fee.</p>`}
</section>`);
  const groups = [];
  for (const r of p.rules) { const k = r.facet || ""; let g = groups.find(x => x.facet === k); if (!g) { g = { facet: k, rules: [] }; groups.push(g); } g.rules.push(r); }
  const facetLabel = f => f ? (FACET_QUESTION.find(x => x[0] === f) || [f, f])[1] : "No facet on the record";
  blocks.push(`<section class="pb" id="rules"><h2>Its rules, by facet</h2>
<p class="pintro">${plural(p.rules.length, "Rule")}, each in its record's own words with its own status. A rule reached only through the authorisation says so; a rule that also applies to another transaction type names it.</p>
${groups.map(g => `<h3 class="facet">${esc(facetLabel(g.facet))} <span class="n">${g.rules.length}</span></h3>
${g.rules.map(r => `<article class="rule" id="${esc(productRuleId(r.uid))}"><h4>${esc(r.name)} ${badge(r)}</h4><p class="stmt">${esc(r.statement)}</p><p class="meta">Rests on ${esc(r.rests_on)}. Confidence ${esc(r.confidence || "none")}.${r.via === "mandate" ? " Reached through the authorisation, not linked to the transaction type directly." : ""}${r.also_applies_to.length ? ` Also applies to ${r.also_applies_to.map(x => esc(x.name)).join(", ")}.` : ""} ${rec(r)}</p></article>`).join("\n")}`).join("\n")}
</section>`);
  blocks.push(`<section class="pb" id="inherited"><h2>What it inherits from the rail</h2>
${p.inherited.length ? `<ul class="inh">${p.inherited.map(i => `<li><b>${esc(i.label)}</b> <span class="q">${esc(i.question)}</span><p>${i.fact_uid ? `${esc(PRODUCT_INHERITED)} ${factLink(i.fact_uid, i.fact_name)}.` : esc(PRODUCT_INHERITED_NONE)}</p></li>`).join("")}</ul>` : `<p class="none">Every one of the twelve questions has a rule specific to this product above.</p>`}
</section>`);
  blocks.push(`<section class="pb" id="differs"><h2>Where the rail's answer differs for it</h2>
${p.differs.length ? `<ul class="inh">${p.differs.map(d => `<li><b>${esc(d.label)}</b><p>The rail's answer, ${factLink(d.fact_uid, d.fact_name)}, lists ${plural(d.rules.length, "rule")} specific to this product: ${d.rules.map(ruleLink).join("; ")}.</p></li>`).join("")}</ul>` : `<p class="none">No rail fact on ${esc(p.rail_name)} lists a rule specific to this product.</p>`}
</section>`);
  blocks.push(`<section class="pb" id="shared"><h2>Shared with the rail</h2>
${p.exceptions.length ? `<ul class="inh">${p.exceptions.map(e => `<li><b>${esc(e.name)}</b>${e.shared ? ` <span class="shared">shared with the rail</span>` : ""}<p>${e.shared ? "The rail's own exception; this product's records point at it and it is not restated here." : "An exception of this product's own."} Reached from ${e.via.map(v => `<code>${esc(v.from)}</code> (${esc(v.type.replace(/_/g, " "))})`).join(", ")}.</p></li>`).join("")}</ul>` : `<p class="none">No exception is linked from this product's records.</p>`}
</section>`);
  return blocks.join("\n");
}

// dist/<rail>/<slug>.html, from site/product.html. Static: no script, and the data block is the
// same view products.json holds, so a page read on its own says what it was built from.
function productPage(tpl, p, ctx) {
  const c = p.counts;
  const lede = `A product on ${p.rail_name}, derived by the build from ${c.rules} rules, ${c.mandates} authorisation${c.mandates === 1 ? "" : "s"}, ${c.states} states and ${c.code_sets} code set${c.code_sets === 1 ? "" : "s"} that already exist in the corpus. Nothing here is hand-written.`;
  return tpl
    .replace("__TOKENS__", () => ctx.tokens)
    .replaceAll("__TITLE__", esc(`${p.name}: a product on ${p.rail_name}`))
    .replaceAll("__NAME__", esc(p.name))
    .replaceAll("__RAIL__", esc(p.rail))
    .replaceAll("__RAILNAME__", esc(p.rail_name))
    .replaceAll("__AUTHORITY__", esc(p.governing_authority))
    .replaceAll("__SNAPSHOT__", esc(p.snapshot))
    .replaceAll("__BUILT__", esc(ctx.built))
    .replaceAll("__COMMIT__", esc(ctx.commit || "unknown, git could not say"))
    .replaceAll("__FILE__", esc(p.file))
    .replace("__LEDE__", () => esc(lede))
    .replace("__BODY__", () => productHtml(p, ctx.plain))
    .replace("__DATA__", () => JSON.stringify(p).replace(/</g, "\\u003c"));
}

// The "Products on this rail" section of a rail page, or null for a rail with none. Self-contained
// (its style travels with it), so a rail with no product publishes a page byte-identical to before.
function railProductsHtml(data, rail) {
  const products = data.products.filter(p => p.rail === rail), thin = data.thin.filter(p => p.rail === rail), cands = data.candidates.filter(p => p.rail === rail);
  if (!products.length && !thin.length) return null;
  const plural = (n, one, many = `${one}s`) => `${n} ${n === 1 ? one : many}`;
  const card = p => {
    const t = p.trust, tiers = TIERS.filter(k => t.by_status[k]).map(k => `${t.by_status[k]} ${k}`).join(", ");
    return `<a class="pcard" href="${esc(p.slug)}.html"><span class="pname">${esc(p.name)}</span><span class="psum">${esc(p.transaction_type.summary)}</span><span class="pct">${plural(p.counts.rules, "rule")}, ${plural(p.counts.mandates, "authorisation")}, ${plural(p.counts.states, "state")}, ${plural(p.counts.code_sets, "code set")}; ${tiers}</span></a>`;
  };
  return `<section class="products" id="products"><style>.products{margin:30px 0 0}.products h2{font-size:15px;font-weight:600;letter-spacing:-0.01em;margin-bottom:6px}.products .intro{font-size:13.5px;color:var(--soft);margin-bottom:12px;max-width:64ch}.pcard{display:block;background:var(--surface);border:1px solid var(--rule);border-radius:3px;padding:13px 15px;margin-bottom:6px;color:var(--ink);text-decoration:none}.pcard:hover{border-color:var(--ink)}.pname{display:block;font-size:15px;font-weight:600;letter-spacing:-0.01em;line-height:1.3}.psum{display:block;font-size:13.5px;color:var(--soft);line-height:1.45;margin-top:3px}.pct{display:block;font-family:var(--font-mono);font-size:11.5px;color:var(--faint);margin-top:6px}.pthin,.pcand{font-size:13px;color:var(--soft);line-height:1.55;margin-top:8px;max-width:66ch}.pthin b,.pcand b{color:var(--ink);font-weight:600}</style>
<h2>Products on this rail</h2>
<p class="intro">A product is built on this rail and has an object of its own: an authorisation, a lifecycle or a code set. Each view below is derived by the build from records already in the corpus; see <a href="../products.json">products.json</a> for the rule.</p>
${products.map(card).join("\n")}
${thin.map(p => `<p class="pthin"><b>${esc(p.name)}</b>: a product (${esc(p.anchor)}) with ${esc(p.why)}.</p>`).join("\n")}
${cands.length ? `<p class="pcand">${cands.length === 1 ? "One other transaction type holds" : `${cands.length} other transaction types hold`} rules on this rail but no authorisation, lifecycle or code set of their own, so each is a transaction type and not a product: ${cands.map(p => `<b>${esc(p.name)}</b> (${plural(p.rules, "rule")})`).join(", ")}.</p>` : ""}
</section>`;
}

// Everything above, recomputed from the published files. products.json is a pure function of
// core.json and corpus.json; each product page is a pure function of its entry; each rail page's
// section is a pure function of products.json. A disagreement anywhere refuses the build.
function checkProducts(read, corpus, tpl, out) {
  const coreText = read("core.json"), pjText = read("products.json");
  if (coreText == null) { if (pjText != null) out.push("dist/products.json: published, but no core.json exists for it to be derived from"); return; }
  if (pjText == null) { out.push("dist/products.json: missing, but core.json holds Core rails and every build with one publishes the product views"); return; }
  let got;
  try { got = JSON.parse(pjText); } catch { out.push("dist/products.json: is not valid JSON"); return; }
  const prov = { format_version: corpus.format_version ?? null, built: corpus.built ?? null, snapshot: corpus.snapshot ?? null, commit: corpus.commit ?? null };
  const { data: want, problems, plain } = productData(JSON.parse(coreText), corpus, templateHelpers(tpl), prov);
  for (const p of problems) out.push(`dist/products.json: ${p}`);
  const same = (a, b) => JSON.stringify(a) === JSON.stringify(b);
  for (const [k, v] of Object.entries(prov)) if ((got[k] ?? null) !== v) out.push(`dist/products.json: is stamped ${k} ${JSON.stringify(got[k] ?? null)}, but corpus.json is stamped ${JSON.stringify(v)}`);
  if (!same(got.license, corpus.license)) out.push("dist/products.json: carries a licence block that is not corpus.json's");
  if (got.derivation?.floor !== PRODUCT_FLOOR) out.push(`dist/products.json: states a floor of ${JSON.stringify(got.derivation?.floor)}, but the build's page threshold is ${PRODUCT_FLOOR}`);
  if (!same(got.counts, want.counts)) out.push(`dist/products.json: counts ${JSON.stringify(got.counts)}, but core.json gives ${JSON.stringify(want.counts)}`);
  // Each member's `check` (its corroboration counts, the maintainer 2026-09-28) is named on its own, so an edited
  // count is refused as that and not only as a product that differs somewhere.
  {
    const memberKeys = ["rules", "mandates", "states", "code_sets", "reason_codes"];
    const membersOf = p => [p.transaction_type, ...memberKeys.flatMap(k => p[k] || [])].filter(Boolean);
    const before = out.length;
    for (const wp of want.products) {
      const gp = (got.products || []).find(x => x.uid === wp.uid);
      if (!gp) continue;
      const gm = new Map(membersOf(gp).map(m => [m.uid, m]));
      for (const m of membersOf(wp)) {
        const g = gm.get(m.uid);
        if (g && !same(g.check ?? null, m.check)) out.push(`dist/products.json: ${m.uid} in ${wp.uid} carries check ${JSON.stringify(g.check ?? null)}, but core.json gives ${JSON.stringify(m.check)}`);
      }
    }
    if (out.length > before) return;
  }
  for (const k of ["products", "thin", "candidates", "entry_classes"]) {
    const a = got[k] || [], b = want[k];
    if (same(a, b)) continue;
    const at = Math.max(0, a.findIndex((x, i) => !same(x, b[i])));
    out.push(`dist/products.json: ${k} is not what core.json gives (first difference at ${(a[at] || b[at] || {}).uid || `item ${at}`})`);
    if (k === "products") return;
  }
  for (const p of want.products) {
    const page = read(p.page);
    if (page == null) { out.push(`dist/${p.page}: missing, but products.json lists ${p.uid} with a page`); continue; }
    const m = /<script type="application\/json" id="orca-product">([\s\S]*?)<\/script>/.exec(page);
    if (!m) { out.push(`dist/${p.page}: carries no orca-product data block`); continue; }
    let d;
    try { d = JSON.parse(m[1].replace(/\\u003c/g, "<")); } catch { out.push(`dist/${p.page}: its orca-product data block is not valid JSON`); continue; }
    if (!same(d, p)) out.push(`dist/${p.page}: its data block is not the view products.json holds for ${p.uid}`);
    const body = /<main id="product">\n([\s\S]*?)\n<\/main>/.exec(page);
    if (!body) out.push(`dist/${p.page}: carries no rendered product (main#product)`);
    else if (body[1] !== productHtml(p, plain)) out.push(`dist/${p.page}: the product in its markup is not the one its own records give`);
    if (!/<title>[^<]+<\/title>/.test(page)) out.push(`dist/${p.page}: has no page title`);
    if (page.includes("—")) out.push(`dist/${p.page}: contains an em dash`);
    const ft = read(p.file);
    if (ft == null) { out.push(`dist/${p.file}: missing, but products.json points at it`); continue; }
    const f = JSON.parse(ft);
    for (const [k, v] of Object.entries(prov)) if ((f[k] ?? null) !== v) out.push(`dist/${p.file}: is stamped ${k} ${JSON.stringify(f[k] ?? null)}, but corpus.json is stamped ${JSON.stringify(v)}`);
    if (!same(f.license, corpus.license)) out.push(`dist/${p.file}: carries a licence block that is not corpus.json's`);
    if (!same(f.product, p)) out.push(`dist/${p.file}: holds a view that is not the one products.json holds for ${p.uid}`);
  }
  for (const m of corpus.rails) {
    const html = read(`${m.rail}/index.html`);
    if (html == null) continue;
    const sec = railProductsHtml(want, m.rail);
    const has = /<section class="products" id="products">/.test(html);
    if (sec && !html.includes(sec)) out.push(`dist/${m.rail}/index.html: its Products on this rail section is not the one products.json gives`);
    if (!sec && has) out.push(`dist/${m.rail}/index.html: carries a Products on this rail section, but products.json lists no product on ${m.rail}`);
  }
  const llms = read("llms.txt") || "";
  const l = /\[products\.json\]\(products\.json\): (\d+) product views? with a page on (\d+) rails?/.exec(llms);
  if (want.products.length && !l) out.push("dist/llms.txt: products.json is published but llms.txt does not describe it");
  else if (l && !same(l.slice(1).map(Number), [want.counts.rendered, want.counts.rails])) out.push(`dist/llms.txt: the products paragraph counts ${l.slice(1).join(", ")}, but products.json holds ${want.counts.rendered}, ${want.counts.rails}`);
}

// ---------- Rule reach, Move 1: "More rules Orca holds on this question" ----------
// an unpublished project note, decided 2026-09-22. A rail fact's card shows the Rules its author
// listed in `rules`. Below them the page shows, collapsed, every other current Rule on the same
// rail with the same facet that no product view lists, grouped "All entries" (no applies_to link)
// and then "Only for <name>" per applies_to target, plus every Exception or LifecycleState
// governed_by a Rule the card shows (listed or derived) that no product view shows. A pure
// function of core.json and products.json: nothing is written by hand, the fact's own record is
// not touched, and a rail with nothing to add gets no data and no renderer, so its page is
// byte-identical to a build without any of this. checkReach recomputes it from the published files.
// A Core corroboration names a RuleSource by uid. The page counts hosts from the RuleSource's own
// URL (the same URL expandCorroboration publishes on the reason-code and rail-fact shapes), so this
// carries that URL and nothing else; it is page text's input, not a published field.
// The carry caveat's two guards (architecture review F1). One: where Core records hold corroborations,
// CARRIED_NOTE must match at least one note, so a reworded migration note cannot silently turn 126
// unread carries back into fresh-looking checks. Two: the caveat is carried through the Core records'
// sources (sourceUrls), so a projected entry or fact that itself holds a carried note, which its page,
// search row and MCP answer would show as a fresh check, is refused until that surface says so too.
// coreRecords is core.json's record list or null; entries is every projected entry and fact.
function carryCheck(coreRecords, entries) {
  const out = [];
  const notes = (coreRecords || []).flatMap(r => Array.isArray(r.currency?.corroboration) ? r.currency.corroboration : []);
  if (notes.length && !notes.some(isCarried)) out.push(`the carried-over pattern ${CARRIED_NOTE} matches none of the ${notes.length} corroboration notes on Core records, so a reworded migration note would drop the "carried over and not re-read" caveat from every page; set CARRIED_NOTE in scripts/build.mjs to the current wording (or remove this check once no carried corroboration remains)`);
  for (const e of entries || []) if ((e.currency?.corroboration || []).some(isCarried)) out.push(`${e.uid}: a projected entry carries a migration-carried corroboration, which its page, search row and MCP answer would show as a fresh check; extend the carry label to that surface first`);
  return out;
}
// carried marks a corroboration the 2026-09 migration carried over (isCarried), so the page tier says so.
function sourceUrls(recs, list) { return (list || []).map(k => ({ source_url: recs.get(k.source)?.url, ...(isCarried(k) ? { carried: true } : {}) })); }
function reachData(core, products) {
  const recs = new Map((core && core.records ? core.records : []).map(r => [r.uid, r]));
  const live = r => !String(r.id).includes("@") && r.currency?.status !== "superseded" && !r.currency?.superseded_by;
  const links = (r, t) => (r.relations || []).filter(l => l.type === t);
  const byName = (a, b) => (a.name < b.name ? -1 : a.name > b.name ? 1 : a.uid < b.uid ? -1 : a.uid > b.uid ? 1 : 0);
  // A product page shows its type, Rules, authorisations, states, code sets, codes, exceptions and roles.
  const onProduct = new Set();
  for (const p of (products && products.products) || []) {
    onProduct.add(p.uid);
    for (const k of ["rules", "mandates", "states", "code_sets", "reason_codes", "exceptions", "roles"]) for (const x of p[k] || []) onProduct.add(x.uid);
  }
  const rules = [...recs.values()].filter(r => r.class === "Rule" && r.facet && live(r) && !onProduct.has(r.uid));
  const governed = [...recs.values()].filter(r => (r.class === "Exception" || r.class === "LifecycleState") && live(r) && !onProduct.has(r.uid));
  const facts = [...recs.values()].filter(r => r.kind === "rail-fact" && Array.isArray(r.rules) && !String(r.id).includes("@")).sort((a, b) => a.uid < b.uid ? -1 : 1);
  const byRail = {}, counts = {};
  for (const f of facts) {
    const listed = new Set(f.rules);
    const derived = rules.filter(r => r.rail === f.rail && r.facet === f.facet && !listed.has(r.uid)).sort(byName);
    const shown = new Set([...listed, ...derived.map(r => r.uid)]);
    const also = governed.filter(x => links(x, "governed_by").some(l => shown.has(l.to))).sort((a, b) => a.class < b.class ? -1 : a.class > b.class ? 1 : byName(a, b));
    if (!derived.length && !also.length) continue;
    // A Rule applying to several targets appears under each; one with no applies_to link applies to all entries.
    const groups = [], at = new Map();
    const put = (key, label, u) => { if (!at.has(key)) { at.set(key, { label, to: key, rules: [] }); groups.push(at.get(key)); } at.get(key).rules.push(u); };
    for (const r of derived) {
      const to = links(r, "applies_to").map(l => l.to);
      if (!to.length) put(null, "All entries", r.uid);
      else for (const t of [...new Set(to)]) put(t, `Only for ${recs.get(t)?.name || t}`, r.uid);
    }
    groups.sort((a, b) => (a.to === null) !== (b.to === null) ? (a.to === null ? -1 : 1) : a.label < b.label ? -1 : a.label > b.label ? 1 : a.to < b.to ? -1 : 1);
    const R = byRail[f.rail] || (byRail[f.rail] = { facts: {}, records: {}, sources: {} });
    R.facts[f.uid] = { groups, governed: also.map(x => x.uid) };
    // Each entry opens as a detail line, the way a listed Rule does: its own statement or summary,
    // what it rests on, its own sources, and its own trust tier.
    for (const r of [...derived, ...also]) {
      if (R.records[r.uid]) continue;
      const cites = [], seen = new Set();
      for (const l of links(r, "sourced_from")) {
        const key = `${l.to}|${l.section || ""}`;
        if (seen.has(key)) continue;
        seen.add(key);
        const s = recs.get(l.to);
        if (s && !R.sources[l.to]) R.sources[l.to] = { name: s.name, publisher: s.publisher, url: s.url, source_class: s.source_class, kind: s.kind, edition: s.edition, access: s.access, consulted_on: s.consulted_on };
        cites.push({ src: l.to, ...(l.section ? { section: l.section } : {}), via: r.class === "Rule" ? "rule" : "record" });
      }
      R.records[r.uid] = {
        class: r.class, name: r.name, text: r.class === "Rule" ? r.statement : r.summary, ...(r.class === "Rule" ? { rests_on: r.rests_on } : {}), cites,
        trust: { status: r.effective_status || r.currency.status, storedStatus: r.currency.status, sourceClass: r.source_class || null, sources: sourceUrls(recs, r.currency.corroboration), notPublic: r.currency.primary_not_public === true, verified: r.currency.last_verified, edition: r.currency.source_edition, effReason: r.effective_status_reason || null, preRules: r.pre_rules_check === true },
      };
    }
    const c = counts[f.rail] || (counts[f.rail] = { cards: 0, rules: 0, others: 0, rule_uids: new Set(), other_uids: new Set() });
    c.cards++; c.rules += derived.length; c.others += also.length;
    derived.forEach(r => c.rule_uids.add(r.uid)); also.forEach(x => c.other_uids.add(x.uid));
  }
  return { byRail, counts };
}
// The page renderer for the block lives in site/template.html between //MORE{ and //}MORE. A rail
// with a block gets it with the two marker lines removed; every other rail gets none of it.
function reachTemplate(tpl, on) { return on ? tpl.replace(/[ \t]*\/\/(MORE\{|\}MORE)\n/g, "") : tpl.replace(/[ \t]*\/\/MORE\{\n[\s\S]*?[ \t]*\/\/\}MORE\n/g, ""); }
function reachLine(reach) {
  const rails = Object.keys(reach.counts).sort();
  const sum = k => rails.reduce((n, r) => n + reach.counts[r][k], 0);
  const uniq = k => rails.reduce((n, r) => n + reach.counts[r][k].size, 0);
  return `rule reach: ${uniq("rule_uids")} Rules and ${uniq("other_uids")} Exceptions or lifecycle states added under "More rules Orca holds on this question" on ${sum("cards")} fact cards on ${rails.length} rail${rails.length === 1 ? "" : "s"}${rails.length ? ` (${rails.map(r => `${r} ${[[reach.counts[r].rule_uids.size, "Rule", "Rules"], [reach.counts[r].other_uids.size, "other", "others"]].filter(([n]) => n).map(([n, one, many]) => `${n} ${n === 1 ? one : many}`).join(" and ")}`).join("; ")})` : ""}; none is cited by the fact it sits under`;
}
// Every rail page's data block and renderer, recomputed from the published core.json and
// products.json. A block that disagrees, a block where none is due, or a missing one refuses the build.
function checkReach(read, corpus, tpl, out) {
  const coreText = read("core.json"), pjText = read("products.json");
  let core = null, pj = null;
  try { core = coreText == null ? null : JSON.parse(coreText); pj = pjText == null ? null : JSON.parse(pjText); } catch { out.push("dist/core.json or dist/products.json: is not valid JSON, so the fact cards' further rules cannot be checked"); return; }
  const want = reachData(core, pj).byRail;
  const code = (/\/\/MORE\{\n([\s\S]*?)[ \t]*\/\/\}MORE\n/.exec(tpl) || [])[1];
  if (!code) { out.push("site/template.html: carries no //MORE{ renderer for the fact cards' further rules"); return; }
  for (const m of corpus.rails) {
    const html = read(`${m.rail}/index.html`);
    if (html == null) continue;
    const d = /<script type="application\/json" id="orca-corpus">([\s\S]*?)<\/script>/.exec(html);
    let got;
    try { got = d ? JSON.parse(d[1]).more : undefined; } catch { out.push(`dist/${m.rail}/index.html: its data block is not valid JSON`); continue; }
    const w = want[m.rail];
    if (!w && got !== undefined) out.push(`dist/${m.rail}/index.html: carries further rules on its fact cards, but core.json gives none on ${m.rail}`);
    else if (w && JSON.stringify(got) !== JSON.stringify(w)) out.push(`dist/${m.rail}/index.html: the further rules on its fact cards are not the ones core.json and products.json give`);
    if (w && !html.includes(code)) out.push(`dist/${m.rail}/index.html: has further rules on its fact cards but not the renderer that shows them`);
    if (!w && html.includes("function moreBlock(")) out.push(`dist/${m.rail}/index.html: carries the further-rules renderer with nothing to render`);
  }
}

// ---------- PS-7: the coverage and confidence dashboard on dist/index.html ----------
// Volume is not progress. This section says what Orca covers, how far each part has been checked,
// what the answers rest on, and where a reader should stop relying on it. Every figure is computed
// here from the same exported records corpus.json publishes; checkPublished recomputes each one
// from the published files and refuses a page that disagrees, so no number can be written by hand
// or go stale. The section is static HTML: the page's own script neither writes nor reads it.
const TIER_KEY = { draft: "draft", corroborated: "cor", verified: "ver", superseded: "sup" };
const SRC_WORDS = {
  authoritative_primary: "the governing authority's own text",
  public_primary: "another public operator or regulator publication",
  secondary: "secondary sources only",
  none: "nothing checked yet",
};
const SRC_SHORT = { authoritative_primary: "authoritative primary", public_primary: "public primary", secondary: "secondary", none: "unchecked" };
const notDated = r => !r.id.includes("@");
const sum = xs => xs.reduce((n, x) => n + x, 0);
// A percentage to one decimal, of counts the page also prints, so a reader can redo the division.
const share = (a, b) => (b ? Math.round(1000 * a / b) / 10 : 0).toFixed(1);

// One row of figures per rail. sub holds the rails that keep this rail's reason codes in
// directories named after it (pix-reject under pix): a directory belongs to the longest rail id
// it extends, so ch-sic-ip-reject belongs to ch-sic-ip and never to ch-sic.
function railFigures(byRail) {
  const ids = byRail.map(x => x.rail);
  const parentOf = id => ids.filter(p => p !== id && id.startsWith(`${p}-`)).sort((a, b) => b.length - a.length)[0] || null;
  const rows = byRail.map(({ rail, meta, records, facts }) => {
    const all = [...records, ...facts];
    const fx = facts.filter(notDated);
    const gaps = meta.known_gaps || [];
    return {
      rail, name: meta.name, region: (PLACE[meta.brief] || ["Other"])[0], snapshot: meta.snapshot,
      records: all.length, codes: records.filter(notDated).length, facts: fx.length,
      facets: new Set(fx.map(f => f.facet)).size,
      tier: Object.fromEntries(TIERS.map(t => [t, all.filter(r => r.effective_status === t).length])),
      src: Object.fromEntries(SRC_CLASSES.map(c => [c, all.filter(r => (r.source_class || "none") === c).length])),
      stale: all.filter(r => r.effective_status !== r.currency.status).length,
      gaps: gaps.length, codeGaps: gaps.filter(g => CODE_GAP.test(g)), gapLines: gaps, sub: [],
    };
  });
  const by = new Map(rows.map(r => [r.rail, r]));
  for (const r of rows) if (r.codes) { const p = parentOf(r.rail); if (p) by.get(p).sub.push(r.rail); }
  return rows;
}

// The whole section, as HTML. figures: the rows above. competency: the graded question banks.
// conflicts: the source-conflict register, or null.
function dashboard(figures, competency, conflicts, snapshot, upcoming) {
  const T = Object.fromEntries(TIERS.map(t => [t, sum(figures.map(f => f.tier[t]))]));
  const S = Object.fromEntries(SRC_CLASSES.map(c => [c, sum(figures.map(f => f.src[c]))]));
  const records = sum(figures.map(f => f.records)), codes = sum(figures.map(f => f.codes)), facts = sum(figures.map(f => f.facts));
  const checked = T.corroborated + T.verified, stale = sum(figures.map(f => f.stale));
  const gapLines = sum(figures.map(f => f.gaps)), gapRails = figures.filter(f => f.gaps).length;
  // Code coverage. A rail either publishes a code list of its own, keeps its codes in
  // directories named after it, or holds no reason code anywhere under its name.
  const withCodes = figures.filter(f => f.codes);
  const noGap = withCodes.filter(f => !f.gaps).length;
  const otherGap = withCodes.filter(f => f.gaps && !f.codeGaps.length).length;
  const codeGap = withCodes.filter(f => f.codeGaps.length).length;
  const delegated = figures.filter(f => !f.codes && f.sub.length);
  const noCodes = figures.filter(f => !f.codes && !f.sub.length);
  const withFacts = figures.filter(f => f.facts);
  const allFacets = withFacts.filter(f => f.facets === FACETS.length);
  const someFacets = withFacts.filter(f => f.facets < FACETS.length);
  const bar = t => {
    const n = sum(TIERS.map(k => t[k])) || 1;
    return `<span class="bar" aria-hidden="true">${TIERS.filter(k => t[k]).map(k => `<i class="b-${TIER_KEY[k]}" style="width:${share(t[k], n)}%"></i>`).join("")}</span>`;
  };
  const names = fs => fs.map(f => f.rail).join(", ");
  // Two names and a count, so a sentence stays a sentence however many rails match.
  const few = fs => fs.length <= 2 ? names(fs) : `${fs.slice(0, 2).map(f => f.rail).join(", ")} and ${fs.length - 2} more`;
  const plural = (n, one, many = `${one}s`) => `${n} ${n === 1 ? one : many}`;

  // One sentence per rail group, written from that group's own figures. A rail is at its
  // strongest when nothing in it reads draft and at least half of it rests on the governing
  // authority's own text; a reader should hold back where records still read draft, and expect
  // no code list at all where none is held.
  const regions = [...new Set(figures.map(f => f.region))].sort();
  const groups = regions.map(g => {
    const fs = figures.filter(f => f.region === g);
    const rec = sum(fs.map(f => f.records)), chk = sum(fs.map(f => f.tier.corroborated + f.tier.verified));
    const auth = sum(fs.map(f => f.src.authoritative_primary));
    const strong = fs.filter(f => f.records && !f.tier.draft && f.src.authoritative_primary * 2 >= f.records);
    const drafty = fs.filter(f => f.tier.draft);
    const empty = fs.filter(f => !f.codes && !f.sub.length);
    const parts = [
      strong.length ? `Strongest on ${few(strong)}, where nothing reads draft and most of the evidence is the authority's own text` : "No rail here is both free of drafts and mostly on the authority's own text",
      drafty.length ? `hold back on ${few(drafty)}, where ${plural(sum(drafty.map(f => f.tier.draft)), "record")} still read draft` : "no record here reads draft",
      empty.length ? `and expect no reason code from ${few(empty)}, whose rail facts may read well while no code list exists at all` : "and every rail here has a code list under its name",
    ];
    return `<p class="dgrp"><b>${esc(g)}</b>: ${plural(fs.length, "rail")}, ${plural(rec, "record")}, ${share(chk, rec)}% corroborated or better, ${share(auth, rec)}% resting on the authority's own text. ${parts.join("; ")}.</p>`;
  }).join("\n");

  const graded = competency.filter(c => c.graded);
  const compLines = graded.length
    ? graded.map(({ rail, bank }) => {
      const s = bank.coverage_summary;
      return `<p class="dkey" data-comp="${esc(rail)}">Competency <b>${esc(rail)}</b>: ${s.questions} practitioner questions, ${s.yes} answered in full, ${s.partial} in part, ${s.no} not at all, coverage ${s.coverage_percent}%, ${s.rests_on_draft} answers resting on draft records. Graded ${esc(s.graded_on)}.</p>`;
    }).join("\n")
    : `<p class="dkey" data-comp="none">No rail has a graded question bank, so no rail has a competency figure.</p>`;
  // PS-13: the sentences that explain how a figure is arrived at moved out of the reader's path and
  // into one collapsed panel at the foot of the dashboard. Every word of them is kept.
  const method = `<details class="dmore" id="dash-method"><summary>How these figures are made</summary>
<p class="dnote">Every figure here is computed by the build from the corpus itself at snapshot ${esc(snapshot)}; none is written by hand, and the build refuses to publish this page if a figure disagrees with corpus.json.</p>
<p class="dnote">Coverage counts an answer in full as one and an answer in part as a half, over every question in the bank. ${plural(graded.length, "rail")} of ${figures.length} ${graded.length === 1 ? "has" : "have"} a bank; the rest have no measured competency at all, which is not the same as scoring zero.</p>
<p class="dnote">Each sentence under "Where Orca is strong" is written from that group's own figures: a rail counts as strongest when no record in it reads draft and at least half of its records rest on the governing authority's own text, as a lead when any record reads draft, and as holding no codes when no reason code is published under its name.</p>
</details>`;

  const kj = conflicts
    ? `<p class="dkey" id="d-conflicts">Source conflicts: <b>${conflicts.total}</b> logged, ${conflicts.unresolved} unresolved, ${conflicts.resolved} resolved, ${conflicts.superseded} superseded, touching ${plural(conflicts.records, "record")}.</p>
${conflicts.unresolved ? `<ul class="dlist">${conflicts.list.filter(c => c.status === "unresolved").map(c => `<li>${esc(c.question)} (${esc(c.records.join(", "))})</li>`).join("")}</ul>` : ""}`
    : `<p class="dkey" id="d-conflicts">Source conflicts: no register is published, so no conflict is counted.</p>`;

  const rows = figures.map(f => `<div class="drow"><span class="dnm">${esc(f.name)}</span>
<span class="dct" data-rail="${esc(f.rail)}">${esc(f.rail)}: ${f.codes} codes, ${f.facts} rail facts, ${f.facets} of ${FACETS.length} facets; ${TIERS.map(t => `${f.tier[t]} ${t}`).join(", ")}; ${SRC_CLASSES.map(c => `${f.src[c]} ${SRC_SHORT[c]}`).join(", ")}; ${f.stale} stale; ${f.gaps} gaps recorded, ${f.codeGaps.length} about codes.</span>
${bar(f.tier)}</div>`).join("\n");

  return `<section class="dash" aria-labelledby="dash-h">
<h2 id="dash-h">Coverage and confidence</h2>
<p class="dsub">What Orca holds, how far it has been checked, and where it should abstain. Snapshot ${esc(snapshot)}.</p>

<div class="dblk">
<h3>What is here</h3>
<p class="dkey" id="d-head"><b>${figures.length}</b> rails hold <b>${records}</b> records: ${codes} reason codes and ${facts} rail facts.</p>
<p class="dkey" id="d-tier">How far they have been checked: <b>${T.draft}</b> draft, <b>${T.corroborated}</b> corroborated, <b>${T.verified}</b> verified, <b>${T.superseded}</b> superseded. That is ${share(checked, records)}% corroborated or better. Corroborated means an agent checked the record against public sources (each record says how many sources on how many hosts); only verified means a person checked it against the governing text.</p>
${bar(T)}
<div class="dlegend">${TIERS.map(t => `<span><i class="b-${TIER_KEY[t]}"></i>${t} ${T[t]}</span>`).join("")}</div>
<p class="dnote">${T.verified ? `${plural(T.verified, "record")} of ${records} have been checked by a person against a governing authority's own current text.` : `Nothing here is verified: no record has been checked by a person against a governing authority's own current text, so the strongest tier in the corpus today is corroborated, which is an agent's check against public sources. Confirm anything that matters with the authority or your institution.`}</p>
</div>

<div class="dblk">
<h3>What the answers rest on</h3>
<p class="dkey" id="d-source">${SRC_CLASSES.map(c => `<b>${S[c]}</b> on ${SRC_WORDS[c]}`).join(", ")}. ${share(S.authoritative_primary, records)}% of the corpus rests on the authority's own text, ${share(S.secondary + S.none, records)}% on secondary sources or nothing.</p>
<p class="dkey" id="d-stale"><b>${stale}</b> ${stale === 1 ? "record has" : "records have"} a check that has gone stale${stale ? `: each rests only on secondary sources last checked more than ${STALE_MONTHS} months before snapshot ${esc(snapshot)}, and reads as draft above until someone checks it again.` : `: no corroboration resting only on secondary sources is older than ${STALE_MONTHS} months against snapshot ${esc(snapshot)}.`}</p>
</div>

<div class="dblk">
<h3>Coverage</h3>
<p class="dkey" id="d-codes"><b>${withCodes.length}</b> rails publish a code list: ${noGap} name no gap at all, ${otherGap} name gaps that do not touch the codes, ${codeGap} name a gap in the codes themselves. <b>${delegated.length}</b> rails keep their codes in directories of their own (${esc(names(delegated)) || "none"}). <b>${noCodes.length}</b> rails hold no reason code under their name at all.</p>
<p class="dkey" id="d-facets"><b>${withFacts.length}</b> rails publish a rail profile: ${allFacets.length} answer all ${FACETS.length} facets, ${someFacets.length} answer only some${someFacets.length ? ` (${esc(someFacets.map(f => `${f.rail} ${f.facets}`).join(", "))})` : ""}. <b>${figures.length - withFacts.length}</b> rails have no profile.</p>
<p class="dkey" id="d-gaps"><b>${gapLines}</b> gap lines are recorded across ${plural(gapRails, "rail")}; each rail's page lists its own in full.</p>
${noCodes.length ? `<details class="dmore"><summary>Why ${plural(noCodes.length, "rail")} hold${noCodes.length === 1 ? "s" : ""} no reason code, in each rail's own words</summary>
${noCodes.map(f => `<div class="drow"><span class="dnm">${esc(f.name)}</span><span class="dgap">${f.codeGaps.length ? esc(f.codeGaps[0]) : "Its meta records no gap about codes."}</span></div>`).join("\n")}</details>` : ""}
</div>

<div class="dblk">
<h3>Whether Orca can answer a practitioner</h3>
${compLines}
</div>

<div class="dblk">
<h3>Where public sources disagree</h3>
${kj}
</div>

<div class="dblk">
<details class="dmore"><summary>Where Orca is strong, and where it should abstain (${regions.length} regions)</summary>
${groups}
</details>
<details class="dmore"><summary>${movement.summary}</summary>
<p class="dkey" id="d-trend">${movement.line}</p>
</details>
<details class="dmore"><summary>Every rail, rail by rail (${figures.length})</summary>
${rows}
</details>
${method}
</div>

${upcomingSection(upcoming)}
</section>`;
}

// Rail index, with the PS-1 search box. site/index.html holds the page; the build fills in the rail
// rows, the PS-7 dashboard and the search index. Reuses the color tokens from the rail template so both pages match.
const tokens = template.slice(template.indexOf(":root{"), template.indexOf("*,*::before"));
// PS-13: a rail row carries what a reader chooses a rail on: how much is here, how much of it is
// still a draft, and when it was taken. The four-tier and source-class split of each rail moved
// into the dashboard's "Every rail, rail by rail" panel, which already prints all of it.
const rows = byRail.map(({ rail, meta, records, facts }) => {
  const bits = [];
  // A profile-only rail says what it holds, not "0 records".
  if (records.length || !facts.length) bits.push(`${records.length} records`);
  if (facts.length) bits.push(`${facts.length} rail facts`);
  const np = products.products.filter(p => p.rail === rail).length;
  if (np) bits.push(`${np} product${np === 1 ? "" : "s"}`);
  bits.push(`${tally(records, "draft") + tally(facts, "draft")} draft`);
  return `<a class="rail" href="${esc(rail)}/index.html"><span class="nm">${esc(meta.name)}</span><span class="au">${esc(meta.governing_authority)}</span><span class="ct">${bits.join(", ")} · snapshot ${esc(meta.snapshot)}</span></a>`;
}).join("\n");
const indexPage = readFileSync("site/index.html", "utf8");
const searchIndex = buildSearchIndex(byRail, built, snapshot, engineOf(indexPage), products.products, reach.byRail, productsView.plain);
const searchJson = JSON.stringify(searchIndex.index).replace(/</g, "\\u003c");
writeFileSync("dist/index.html", indexPage
  .replace("__TOKENS__", () => tokens)
  .replace("__DASHBOARD__", () => dashboard(railFigures(byRail), competency, conflicts, snapshot, upcoming))
  .replace("__ROWS__", () => rows)
  // Data goes in last, and "<" is escaped so no field can close the script element.
  .replace("__INDEX__", () => searchJson));

// entries holds the reason codes, facts holds the rail facts. Both carry their own kind,
// and they are kept apart so a reader of entries never has to tell the two shapes apart.
writeFileSync("dist/corpus.json", JSON.stringify({ corpus: "orca-reason-codes", ...PROV, license: LICENSE, rails: byRail.map(x => x.meta), entries: all, facts: allFacts }, null, 2));

// ---------- OC-6: dist/conflicts.json and its llms.txt paragraph ----------
// The register as stored, plus what an agent would otherwise need corpus.json or core.json for:
// each conflict's affected uids with rail, rail name, kind, name and effective_status (affects),
// and every RuleSource uid a source cites, with its name, URL, class and edition (rule_sources).
// Written only when corpus/conflicts.json exists; nothing else in dist/ changes apart from the
// one llms.txt paragraph (conflictsLlms, empty without a register).
let conflictsLlms = "";
if (conflicts) {
  const railName = new Map(byRail.map(x => [x.meta.rail, x.meta.name]));
  const exported = new Map([...all, ...allFacts].map(r => [r.uid, r]));
  const affect = u => {
    const e = exported.get(u);
    if (e) return { uid: u, rail: e.rail, rail_name: e.rail_name, kind: e.kind, name: e.name, effective_status: e.effective_status };
    const r = coreIndex.get(u).r;
    return { uid: u, rail: r.rail, rail_name: railName.get(r.rail) || null, kind: r.class, name: r.name, effective_status: r.currency ? effectiveStatus(expandRecord(r)).status : null };
  };
  const cited = new Set(conflicts.list.flatMap(c => [...c.sides.flatMap(s => s.sources), ...(c.resolution?.sources || [])]).filter(s => s.source).map(s => s.source));
  const ruleSources = Object.fromEntries([...cited].sort().map(u => { const r = coreIndex.get(u).r; return [u, { name: r.name, url: r.url, source_class: r.source_class, edition: r.edition }]; }));
  const out = {
    corpus: "orca-conflicts", ...PROV, license: LICENSE,
    counts: { logged: conflicts.total, resolved: conflicts.resolved, unresolved: conflicts.unresolved, superseded: conflicts.superseded, records_affected: conflicts.records },
    rule_sources: ruleSources,
    conflicts: conflicts.list.map(c => ({ ...c, affects: c.records.map(affect) })),
  };
  writeFileSync("dist/conflicts.json", JSON.stringify(out, null, 2));
  conflictsLlms = `- [conflicts.json](conflicts.json): the source-conflict register, ${conflicts.total} places where public sources disagree on a claim Orca makes (${conflicts.resolved} resolved, ${conflicts.unresolved} unresolved, ${conflicts.superseded} superseded). Each conflict has an \`id\`, the \`question\`, the \`records\` it touches (uids) and \`affects\` (the same uids with rail, rail_name, kind, name and effective_status, so corpus.json is not needed to read it), at least two \`sides\` (a \`position\` in Orca's words and its \`sources\`), and a \`status\`: resolved and superseded carry a \`resolution\` ({ finding, sources, on }) resting on at least one text that is not secondary; unresolved carries \`open\`, what would settle it. A source is a RuleSource uid, described in \`rule_sources\` (name, url, source_class, edition), or a url with title and class; either way with the \`section\` read and \`read_on\` and \`read_by\`. Before relying on a record that a conflict affects, read the conflict; an unresolved one means public sources disagree and the governing authority's text has not settled it.
`;
}

// The products paragraph appears only once a product has a page, like the conflicts one.
const productsLlms = products.products.length
  ? `- [products.json](products.json): ${products.counts.rendered} product view${products.counts.rendered === 1 ? "" : "s"} with a page on ${products.counts.rails} rail${products.counts.rails === 1 ? "" : "s"} (${products.products.map(p => p.uid).join(", ")}). A product is built on a rail (Pix Automatico, PayTo) and has an object of its own: an authorisation, a lifecycle or a code set. It is not a rail and has no directory; each view is derived by the build from records core.json already holds, and lists them: the TransactionType, the authorisation (a Mandate with its typed constraints and the Rules it is governed, cancelled and disputed through), the states, the code sets, the Rules grouped by facet with any typed time window, limit or fee, the facets it inherits from the rail (linked, never restated, and never asserted to apply unchanged) and the rail facts that list a rule specific to it. Nothing in a view is written by hand, and a view has no status of its own: every record in it carries its own effective_status and source_class. One product: \`data/products/<rail>/<slug>.json\` under a \`product\` key; its page: \`<rail>/<slug>.html\`. \`thin\` lists the ${products.counts.thin} product${products.counts.thin === 1 ? "" : "s"} that hold too few records to render a page, with the reason; the floor is ${PRODUCT_FLOOR} Rules and is a page threshold, not part of the definition, which \`definition\` and \`derivation\` state in full. \`candidates\` lists transaction types with rules and no anchor of their own.
`
  : "";
// Decision (b): the pre-rules label's figures, read once from the records about to be published.
const preFig = preRulesFigures(all, allFacts, coreRecords || []);
// llms.txt (llmstxt.org convention): a plain guide for agents. All links are relative so the site works under any subpath.
const llms = `# Orca

> Orca is a read-only knowledge corpus of payment rail reason codes (returns, rejects, return requests) for people and AI agents. Every record states what a code means, what to do about it, its return windows, its basis and confidence, and a trust tier that says whether anyone has checked it. This snapshot holds ${all.length} records across ${byRail.length} rails: ${tally(all, "draft")} draft, ${tally(all, "corroborated")} corroborated, ${tally(all, "verified")} verified, ${tally(all, "superseded")} superseded, plus ${allFacts.length} rail facts. Snapshot ${snapshot}, built ${built}.

## What Orca is and is not

- Orca describes payment rules. It is not legal advice, it does not move money, and a reply from it does not authorize a payment, a reversal, or a compliance determination.
- Orca is not a payment processor, a router, or a fraud tool. It informs the systems and agents that do that work.
- Records cite rulebooks by section and edition. They do not reproduce rule text. Check the governing authority's current text before acting on anything that matters.

## Trust tiers

- draft: written by an agent and not checked by anyone. Drafts are published, and every one is marked draft. Treat a draft as a lead, not a fact.
- corroborated: an agent (a validator session, never a person) checked the record, including its return window, against one or more named public sources. Each source carries its URL, source class, date, and who checked. Pages and the MCP server say how many sources and on how many distinct hosts (the hostnames of the source URLs, lowercased, without a leading www.); you can count both from \`currency.corroboration\`. It is not a human check and not a check against the governing text. Where the governing authority does not publish the spec, the record is marked \`currency.primary_not_public\` and needs at least two independent sources on different hosts.
- verified: a person checked the record against the governing authority's own current text. The only tier that is a human check against that text. ${tally(all, "verified") ? `${tally(all, "verified")} records are verified.` : "No record is verified yet."}
- superseded: the rule changed. The old record stays, and currency.superseded_by names the current one.

## Source classes (strongest first)

- authoritative_primary: the governing body's own text (for example the Federal Reserve, EPC, BCB, ISO).
- public_primary: a public operator or regulator publication that is not the rulebook itself.
- secondary: bank guides, processor documentation, industry references. A corroboration against a secondary source is still a corroboration, but it is weaker, and it is not a verification.

## Rail facts

A reason code answers "this came back; what does it mean". A rail fact answers "what can happen on this rail, what can I undo, and who decides", without knowing any code. Each rail fact is one record about one of twelve fixed questions: ${FACETS.join(", ")}. It holds the question, a short statement, a list of detail lines (each with its own citation and whether it rests on a rule, a law, operator guidance, or observed practice), a required list of exceptions, and the same basis, confidence and currency block a reason code carries, so a fact is drafted, corroborated and superseded the same way. A rail with no record for a facet has a gap there; a rail where a path does not exist says so in a record, cited.

## Rails

${byRail.map(({ rail, meta, records, facts }) => `- [${meta.name}](${rail}/index.html): ${meta.governing_authority}. ${records.length} records: ${tally(records, "draft")} draft, ${tally(records, "corroborated")} corroborated, ${tally(records, "verified")} verified, ${tally(records, "superseded")} superseded. ${facts.length} rail facts${facts.length ? `: ${tally(facts, "draft")} draft, ${tally(facts, "corroborated")} corroborated, ${tally(facts, "verified")} verified, ${tally(facts, "superseded")} superseded` : ""}. Snapshot ${meta.snapshot}.`).join("\n")}

## Data

- [corpus.json](corpus.json): every record on every rail in one JSON file. \`rails\` lists each rail's metadata (name, governing_authority, snapshot, known_gaps). \`entries\` holds the reason codes and \`facts\` holds the rail facts; each record names its own \`kind\`. A rail fact carries \`facet\`, \`name\` (the question), \`statement\`, \`details\` (label, value, citation, rests_on), \`exceptions\`, \`applies_to\`, plus the same \`basis\` and \`currency\` as a reason code. The fields an agent needs on a reason code:
  - \`uid\`: the entry's name across the whole corpus, \`<rail>:<id>\`. \`related\` holds uids, so a link may point at an entry on another rail.
  - \`rail\`: the rail id, matching a directory above. \`rail_name\`, \`governing_authority\` and \`snapshot\` are copied onto every entry from that rail, so one entry read on its own says whose rule it states.
  - \`id\`: the code as the authority writes it (R01, AC01). An id with an @date suffix is an earlier meaning that stopped applying on that date.
  - \`source_class\`: the strongest class among the entry's own corroboration sources, and null while nothing has checked it.
  - \`effective_status\` and \`effective_status_reason\`: what the entry is worth today. An entry whose only sources are secondary and whose newest check is more than 24 months before the corpus snapshot reads as \`draft\` here, while \`currency.status\` still says what it was recorded as. Read effective_status before relying on a record.
  - \`pre_rules_check\`: true when the entry is corroborated and every check on it was made before ${PRE_RULES_CUTOFF}, the day Orca's validator rule that every material part of a claim needs a source took effect, false once it has been checked but is not in that state, and null while nothing has checked it; it is a label and not a status, ${preFig.queued} corroborated records in the verification queue carry it (${preFig.all} published records in all, core.json included), an agent audit found checks of that age wrong or unsupported far more often than later ones, and one fresh check under the current rules clears it.
  - \`boundaries\`: what this answer depends on and Orca does not hold, derived by the build from the record itself, never written by hand. Each is { kind, label, needs, detail, from }: \`needs\` is what you would have to know, \`detail\` is what the record says about it, and \`from\` is the field or the Rule uid it was read from. \`kind\` is scope (the record's own eligibility narrows it), eligibility (a condition on a Rule it rests on), window (an effective date that has not arrived or has passed at the snapshot), not_public (the governing text is not one Orca has read), judgement (its caveat names a call a bank, a fraud or sanctions check, or a lawyer makes) or jurisdiction (its caveat makes the answer country-specific). An empty list means the record has nothing to qualify; it is not a claim that no condition exists anywhere. ${[...all, ...allFacts].filter(r => r.boundaries.length).length} of ${all.length + allFacts.length} records carry at least one.
  - \`name\` and \`summary\`: what the code means, in plain words.
  - \`facts.return_windows\`: a list of { action, by, deadline }: who may act and by when.
  - \`basis\`: { sources, confidence }. Confidence is high only when the claim follows directly from a cited authoritative source.
  - \`currency.status\`: draft, corroborated, verified, or superseded. Read this before relying on a record.
  - \`currency.corroboration\`: the list of sources a validator checked, each { source_url, source_class, source_title, checked_on, checked_by, notes }. Empty until someone checks the record.
  - \`currency.primary_not_public\`: true when the governing authority's own text is not the source: it does not publish the spec, or not under terms Orca can use. Such a record rests on at least two independent published sources on different hosts, never reaches high confidence, and cannot be verified without a licensed or human check.
  - Also useful: \`currency.effective_since\`, \`currency.source_edition\`, \`currency.superseded_by\`, \`retry\`, \`related\`.
${coreRails.length ? `- [core.json](core.json): the same rules in Orca Core form, for ${coreRails.map(c => c.rail).join(", ")}. corpus.json above is projected from these records and says the same thing in its own shape. Every record has a \`class\` (Rail, Role, TransactionType, Exception, ReasonCode, Rule, RuleSource, Mandate; a rail fact keeps \`kind: rail-fact\` and lists its Rules in order) and typed \`relations\` ({ type, to, evidence, note }), so one Rule, such as a return window, is a single record that every code it governs points at. Each relation carries a computed \`status\`: verified when its record is verified, corroborated when one of its evidence sources is among the sources a validator checked on that record, draft otherwise; \`effective_status\` applies the same 24 month staleness as entries. \`used_by\` on each record lists the links that point at it. A corroboration names a RuleSource uid; the RuleSource record holds its URL, class and edition.
` : ""}${productsLlms}${conflictsLlms}- [data/rails.json](data/rails.json): the rails index, and the place to start if you do not want the whole dump. It lists every rail with its counts and the path to that rail's own file. One rail: \`data/rails/<rail>.json\`, the rail's metadata with all of its entries and facts. One record: \`data/records/<rail>/<id>.json\`, that record alone under a \`record\` key, unchanged from corpus.json. A uid is \`<rail>:<id>\`, so us-ach:R10 is data/records/us-ach/R10.json; no lookup is needed to build the path. This snapshot publishes ${all.length + allFacts.length} record files and ${byRail.length} rail files.
- [Data page](data.html): what is published, what each file is for, the licence, the snapshot, and how to fetch one record.
- [Rail index](index.html): the human-readable pages.

Every published JSON file, including corpus.json, core.json, conflicts.json and every file under data/, carries \`format_version\` (${FORMAT_VERSION}), \`built\`, \`snapshot\`, \`commit\` (the build's git commit, or null where git could not say) and \`license\`, so a file read on its own says what it is, when it was true, and how it may be used.

## Licence and attribution

Orca's data is published under the Creative Commons Attribution 4.0 International licence (${LICENSE.spdx}, ${LICENSE.url}). Copy it, change it, build on it, commercially or not. Credit Orca and name the snapshot date you used: every published JSON file carries a \`license.attribution\` string ready to quote. The full statement is [LICENSE-DATA.md](LICENSE-DATA.md). ${LICENSE.notice}

## Agent access

- A hosted agent endpoint (a remote MCP server) is not yet available. Fetch one record from data/records/<rail>/<id>.json, one rail from data/rails/<rail>.json, or everything from corpus.json.
- [changes.json](changes.json): what changed. ${history.available ? `The last ${history.published} commits that changed something in the corpus, newest first, ${history.changes.at(-1).date} to ${history.changes[0].date}. Each carries its commit, its date, its rails, a count per kind, and the items themselves: records \`added\`, \`removed\` and \`superseded\`, \`meaning\`, \`action\` and \`deadline\` changes, tiers \`promoted\` and \`demoted\`, \`sources\` added, re-read or dropped, records newly \`stale\`, \`gap\` lines, and \`other\` for a field the build does not recognise. Read \`method\` first: it says what counts as a change. The comparison is on parsed JSON at named field paths with whitespace collapsed and key order ignored, so a reformat produces nothing and is counted under \`files_reformatted\`; ${history.reformat_only} commits here changed formatting only.` : `No history is available in this build: ${history.reason}. The file still publishes, with \`history.available\` false and the reason, rather than an invented list.`} It is derived from the repository's git history at each build and stored nowhere between builds. There is no "changed since a date" query; the full history is in the repository. Per-record dates sit in \`currency.effective_since\`, \`currency.last_verified\` and each corroboration's \`checked_on\`.
- [data/upcoming.json](data/upcoming.json) and [data/upcoming.xml](data/upcoming.xml): the change calendar, what is coming and when. \`dated\`: ${upcoming.dated.length} record(s) with a typed future date (\`takes_effect\`, \`stops_applying\` or \`replaced_by\`, with the successor named). \`mentioned\`: ${upcoming.mentioned.length} date(s) named only in a record's own \`effective_note\`, not a typed field; the record's statement is still the one in force. \`passed\`: ${upcoming.passed.length} date(s) that have arrived with nothing superseding the record yet, the watch's own debt. \`expected\`: a watch expectation, empty until a rail's meta.json holds one. Each entry carries its dates, sources and trust. The Atom feed holds one entry per \`dated\` and \`mentioned\` item, for a feed reader or a GRC platform to subscribe to. This is what Orca holds a date for, not a claim that every rail change is here.
- Snapshot date: ${snapshot}. Rules change. Check each record's currency block and the rail snapshot before relying on it.
`;
if (llms.includes("\u2014")) { console.error("Build failed:\n  dist/llms.txt: contains an em dash"); process.exit(1); }
writeFileSync("dist/llms.txt", llms);

// ---------- PS-14 item 2: per-rail and per-record JSON under dist/data/ ----------
// So an agent never has to fetch the 6 MB dump to read one code. Paths are derived, never stored:
// a record's uid <rail>:<id> is data/records/<rail>/<id>.json. The build refuses an id that would
// not survive that derivation, so the rule an agent follows cannot quietly stop being true.
const RECORD_RULE = "records/{rail}/{id}.json";
const recordPath = r => `data/records/${r.rail}/${r.id}.json`;
const everyRecord = [...all, ...allFacts];
{
  const bad = [], seen = new Map();
  for (const r of everyRecord) {
    // A dated id (R10@2020-01-01, an earlier meaning) keeps its @, which is a legal path
    // character; a slash, a colon or a leading dot would not survive the path and is refused.
    if (!/^[A-Za-z0-9][A-Za-z0-9._@-]*$/.test(r.id)) bad.push(`${r.uid}: id ${JSON.stringify(r.id)} cannot be a file name under data/records/; ids may hold letters, digits, dot, dash, underscore and @, and may not open with a dot`);
    const key = recordPath(r).toLowerCase();
    if (seen.has(key)) bad.push(`${r.uid} and ${seen.get(key)} would both be published at ${recordPath(r)}; two ids on one rail must differ by more than case`);
    else seen.set(key, r.uid);
  }
  if (bad.length) { rmSync("dist", { recursive: true, force: true }); console.error("Build failed:\n  " + bad.join("\n  ")); process.exit(1); }
}
// A record file is the grain a person opens by hand, so it is indented; a rail file is bulk for
// machines and is written compact. Both carry PROV and the licence, like every published file.
const writeData = (rel, obj, indent) => {
  const text = JSON.stringify(obj, null, indent) + "\n";
  mkdirSync(dirname(join("dist", rel)), { recursive: true });
  writeFileSync(join("dist", rel), text);
  return Buffer.byteLength(text);
};
let recordBytes = 0, railBytes = 0, verifyBytes = 0, compareBytes = 0;
for (const r of everyRecord) {
  recordBytes += writeData(recordPath(r), { corpus: "orca-record", ...PROV, license: LICENSE, uid: r.uid, rail: r.rail, kind: r.kind, rail_file: `../../rails/${r.rail}.json`, record: r }, 2);
}
const railIndex = byRail.map(({ rail, meta, records, facts }) => {
  const counts = { entries: records.length, facts: facts.length, records: records.length + facts.length };
  railBytes += writeData(`data/rails/${rail}.json`, { corpus: "orca-rail", ...PROV, license: LICENSE, rail, meta, counts, page: `../../${rail}/index.html`, record_path: `../${RECORD_RULE}`, entries: records, facts }, 0);
  return { rail, name: meta.name, governing_authority: meta.governing_authority, snapshot: meta.snapshot, file: `rails/${rail}.json`, page: `../${rail}/index.html`, counts };
});
const railsIndexBytes = writeData("data/rails.json", {
  corpus: "orca-rails", ...PROV, license: LICENSE,
  counts: { rails: byRail.length, entries: all.length, facts: allFacts.length, records: everyRecord.length, rail_files: byRail.length, record_files: everyRecord.length },
  record_path: RECORD_RULE, rails: railIndex,
}, 2);
// The licence travels with the data, not only with the repo.
const licenseText = readFileSync("LICENSE-DATA.md", "utf8");
writeFileSync("dist/LICENSE-DATA.md", licenseText);

// ---------- PS-6: dist/changes.json, what changed and how it was told from a reformat ----------
// Derived from git at build time and stored nowhere, so there is no second copy to go stale.
const HISTORY_METHOD = {
  derived_from: "the repository's own git history, read at build time with git log, git diff-tree and git cat-file",
  unit: "one commit on this branch's first-parent line that touched corpus/. Git holds no record of what was published, so a commit is the finest honest unit. A merge appears as one change and says so.",
  substantive_test: "two versions of a file are compared as parsed JSON at named field paths, never as text, with every string's leading, trailing and repeated whitespace collapsed and object key order ignored. Indentation, key order, a trailing newline, a re-sorted object and a whitespace-only edit therefore produce nothing. A file that changed and produced no item is counted under files_reformatted and is never presented as a rule change.",
  kinds: KIND_ORDER,
  unknown_fields: "a field path the build does not recognise is reported under \"other\", so a field added to the schema later cannot go unwatched.",
  stale: `a version reads stale under the same rule the corpus applies, secondary sources only and the newest check more than ${STALE_MONTHS} months old, measured against the day of its own commit. A record that crosses that line while nothing touched it is not a commit and is not here; the live figure is on the dashboard. A Core corroboration names a RuleSource uid instead of carrying a class, so such a record is not tested for staleness.`,
  not_counted: "a rail's watch block (when someone last looked at a source, not what a rule says), meta.brief, and the files outside corpus/<rail>/ such as the conflict register and the ISO 20022 crosswalk.",
  limits: `the last ${HIST.changes} substantive changes, at most ${HIST.items} items each, each value cut to ${HIST.value} characters. The full history is in the repository.`,
};
writeFileSync("dist/changes.json", JSON.stringify({
  corpus: "orca-changes", ...PROV, license: LICENSE,
  history: Object.fromEntries(Object.entries(history).filter(([k]) => k !== "changes")),
  method: HISTORY_METHOD,
  totals: history.available ? historyTotals() : null,
  changes: history.changes,
}, null, 1) + "\n");

// ---------- Change calendar, slice 1: dist/data/upcoming.json and dist/data/upcoming.xml ----------
// upcoming was derived above, right after core.json, from the records this build already exported.
let upcomingBytes = 0, upcomingXmlBytes = 0;
{
  const text = JSON.stringify({
    corpus: "orca-upcoming", ...PROV, license: LICENSE,
    counts: { dated: upcoming.dated.length, mentioned: upcoming.mentioned.length, passed: upcoming.passed.length, expected: upcoming.expected.length },
    dated: upcoming.dated, mentioned: upcoming.mentioned, passed: upcoming.passed, expected: upcoming.expected,
  }, null, 2) + "\n";
  mkdirSync("dist/data", { recursive: true });
  writeFileSync("dist/data/upcoming.json", text);
  upcomingBytes = Buffer.byteLength(text);
  const xml = upcomingAtom(upcoming, built);
  if (xml.includes("—")) { console.error("Build failed:\n  dist/data/upcoming.xml: contains an em dash"); process.exit(1); }
  writeFileSync("dist/data/upcoming.xml", xml);
  upcomingXmlBytes = Buffer.byteLength(xml);
  console.log(`  upcoming: ${upcoming.dated.length} dated entries, ${upcoming.mentioned.length} mentioned in a note, ${upcoming.passed.length} passed without a successor, ${upcoming.expected.length} expected; dist/data/upcoming.json and dist/data/upcoming.xml`);
}

// ---------- PS-4: dist/verify.json and dist/verify.html, the verification workbench ----------
// The ranking is computed from the files just written and published twice: as data, and as a page
// a person works from. Both are rendered by verifyJson and verifyPage below, which the self-test
// also calls, so the pair the test checks is the pair the build writes. checkVerify then runs the
// same ranking again over the published files and refuses either one that does not match it, so no
// row and no figure here is hand-written.
const workbench = verificationQueue(
  { entries: all, facts: allFacts, rails: byRail.map(x => x.meta), snapshot },
  coreRecords ? { records: coreRecords } : null,
  conflicts ? { conflicts: conflicts.list } : null,
  competency, snapshot, STALE_MONTHS);
const verifiedNow = [...all, ...allFacts].filter(r => r.effective_status === "verified").length;
{
  const text = verifyJson(workbench, verifiedNow, PROV, LICENSE);
  writeFileSync("dist/verify.json", text);
  verifyBytes = Buffer.byteLength(text);
  const page = verifyPage(readFileSync("site/verify.html", "utf8"), workbench, verifiedNow,
    { tokens, snapshot, built, commit, staleMonths: STALE_MONTHS });
  if (page.includes("\u2014")) { console.error("Build failed:\n  dist/verify.html: contains an em dash"); process.exit(1); }
  writeFileSync("dist/verify.html", page);
  const c = workbench.counts;
  console.log(`  verify: ${c.queued} records in the verification queue (${c.draft} draft, ${c.corroborated} corroborated, ${verifiedNow} verified), top ${Math.min(V_SHOWN, workbench.queue.length)} on dist/verify.html, all of it in dist/verify.json (${Math.max(1, Math.round(verifyBytes / 1024))} KB)`);
}

// ---------- PS-9: dist/compare.html, the twelve rail facts side by side ----------
// The data block is computed from the records just exported and the page's default comparison is
// rendered by the page's own renderer, so the markup a reader gets with no JavaScript and the
// markup the script writes come from one function. checkCompare then recomputes both from the
// published corpus.json and refuses either one that does not match, so no cell is hand-written.
{
  if (JSON.stringify(FACET_QUESTION.map(x => x[0])) !== JSON.stringify(FACETS)) {
    console.error(`Build failed:\n  scripts/build.mjs: the comparison page's facet rows (${FACET_QUESTION.map(x => x[0]).join(", ")}) are not the schema's twelve facets (${FACETS.join(", ")})`);
    process.exit(1);
  }
  const tpl = readFileSync("site/compare.html", "utf8");
  const E = compareEngineOf(tpl);
  // Product columns only where products.json is published (a corpus with a rail in Core form), so
  // the page and checkCompare read the same list.
  const data = compareData({ rails: byRail.map(x => x.meta), entries: all, facts: allFacts }, templateHelpers(template), PROV, E.MAX_RAILS, coreRecords ? products.products : [], productsView.plain);
  const page = comparePage(tpl, data, E, { tokens, snapshot, built, commit });
  if (page.includes("—")) { console.error("Build failed:\n  dist/compare.html: contains an em dash"); process.exit(1); }
  writeFileSync("dist/compare.html", page);
  const withProfile = data.rails.filter(x => x.facts).length;
  const defers = Object.values(data.cells).reduce((n, o) => n + Object.values(o).filter(c => c[6].length).length, 0);
  compareBytes = Buffer.byteLength(page);
  const pOwn = data.products.reduce((n, p) => n + Object.keys(p.rows).length, 0), pInh = data.products.reduce((n, p) => n + Object.values(p.inh).filter(Boolean).length, 0);
  console.log(`  compare: ${allFacts.length} rail facts from ${withProfile} of ${byRail.length} rails on dist/compare.html (${Math.max(1, Math.round(compareBytes / 1024))} KB, ${Math.max(1, Math.round(Buffer.byteLength(JSON.stringify(data)) / 1024))} KB of it the embedded comparison data); ${byRail.length - withProfile} rails have no profile and read as not held; ${defers} cells defer to another rail; ${data.products.length} product column${data.products.length === 1 ? "" : "s"} (${pOwn} facet cells with rules of their own, ${pInh} inherited from the rail and linked, ${data.products.filter(p => p.lead).length} wholly draft and marked as a lead).`);
}

// ---------- Product views: dist/products.json, dist/data/products/<rail>/<slug>.json and dist/<rail>/<slug>.html ----------
// The views were derived above, before the rail pages, from core.json's records. Published only
// once a rail is in Core form, like core.json itself; checkProducts recomputes every one of them
// from the published files and refuses any that disagrees.
let productBytes = 0;
if (coreRecords) {
  const { corpus: pc, format_version, built: pb, snapshot: ps, commit: pcm, ...rest } = products;
  writeData("products.json", { corpus: pc, ...PROV, license: LICENSE, ...rest }, 2);
  const productTpl = readFileSync("site/product.html", "utf8");
  for (const p of products.products) {
    productBytes += writeData(p.file, { corpus: "orca-product", ...PROV, license: LICENSE, uid: p.uid, rail: p.rail, page: `../../../${p.page}`, product: p }, 2);
    const page = productPage(productTpl, p, { tokens, built, commit, plain: productsView.plain });
    if (page.includes("—")) { console.error(`Build failed:\n  dist/${p.page}: contains an em dash`); process.exit(1); }
    writeFileSync(join("dist", p.page), page);
  }
  const c = products.counts;
  console.log(`  products: ${c.rendered} with a page on ${c.rails} rail${c.rails === 1 ? "" : "s"} (${products.products.map(p => p.uid).join(", ") || "none"}); ${c.thin} product${c.thin === 1 ? "" : "s"} too thin to render (${products.thin.map(p => p.uid).join(", ") || "none"}); ${c.candidates} transaction type${c.candidates === 1 ? "" : "s"} with rules and no anchor; ${c.entry_classes} anchored entry class${c.entry_classes === 1 ? "" : "es"} excluded by sec_code; floor ${PRODUCT_FLOOR} Rules; dist/products.json`);
}

// ---------- PS-14 item 4: dist/data.html, what is published and how to fetch one record ----------
// The file list and every count on the page are written from the files just written, and
// checkPublished recomputes both from corpus.json and refuses a page that disagrees.
{
  const size = n => n >= 1048576 ? `${(n / 1048576).toFixed(1)} MB` : `${Math.max(1, Math.round(n / 1024))} KB`;
  const bytes = f => Buffer.byteLength(readFileSync(join("dist", f)));
  const file = (path, bytesLabel, desc) => `<li class="df" data-file="${esc(path)}"><a class="fn" href="${esc(path)}">${esc(path)}</a><span class="fs">${esc(bytesLabel)}</span><span class="fd">${desc}</span></li>`;
  const group = (name, count, bytesLabel, pattern, desc) => `<li class="df" data-group="${esc(name)}"><span class="fn">${esc(pattern)}</span><span class="fs">${count} files, ${esc(bytesLabel)}</span><span class="fd">${desc}</span></li>`;
  // The accuracy audit: the newest report, parsed; no section and no copied file when it cannot be.
  const auditSrc = newestAuditReport();
  const auditText = auditSrc ? readFileSync(auditSrc, "utf8") : null;
  const audit = parseAuditReport(auditText, auditSrc ? auditSrc.split("/").at(-1) : undefined);
  let auditSection = "", auditFiles = [];
  if (audit) {
    const recs = new Map();
    for (const r of coreRecords || []) if (r.uid) recs.set(r.uid, r);
    for (const r of everyRecord) recs.set(r.uid, r);
    const ac = auditCounts(audit, u => recs.get(u));
    writeFileSync("dist/data/audit-report.md", auditText);
    auditSection = auditHtml(audit, ac);
    auditFiles = [file("data/audit-report.md", size(Buffer.byteLength(auditText)), `The full accuracy audit report of ${esc(audit.date)}: method, results, limits and the ${audit.uids.length} records that failed. Audited by two independent AI models, not checked by a person. Copied unchanged from <code>${esc(auditSrc)}</code>, under the same licence as the data.`)];
    console.log(`  audit: ${audit.date}, random ${audit.random.n} records ${audit.random.rate}% problem rate, all ${audit.all.n} ${audit.all.rate}%; of ${audit.uids.length} failing records ${ac.draft} draft, ${ac.kept} corroborated and re-checked on or after the audit date, ${ac.older} corroborated on older checks, ${ac.other} other, ${ac.missing} missing; dist/data/audit-report.md`);
  } else console.log(`  audit: section omitted, ${auditSrc ? `${auditSrc} could not be parsed` : "no docs/audit-*-agent-report.md found"}`);
  const files = [
    file("data/rails.json", size(railsIndexBytes), "The rails index. Every rail with its governing authority, its snapshot, its counts and the path to its own file. Start here."),
    group("rails", byRail.length, size(railBytes), "data/rails/<rail>.json", "One rail: its metadata, all of its reason codes under <code>entries</code> and all of its rail facts under <code>facts</code>, the same records corpus.json holds."),
    group("records", everyRecord.length, size(recordBytes), "data/records/<rail>/<id>.json", "One record on its own, under a <code>record</code> key, unchanged from corpus.json, with the licence and snapshot around it."),
    file("corpus.json", size(bytes("corpus.json")), "The whole corpus in one file: every rail's metadata, every reason code under <code>entries</code> and every rail fact under <code>facts</code>. Fetch this only when you want all of it."),
    ...(coreRails.length ? [file("core.json", size(bytes("core.json")), `The same rules in Orca Core form for ${esc(coreRails.map(c => c.rail).join(", "))}: typed records and typed relations, so one rule, such as a return window, is a single record that every code it governs points at.`)] : []),
    ...(conflicts ? [file("conflicts.json", size(bytes("conflicts.json")), "The source-conflict register: every place where public sources disagree on a claim Orca makes, which records it touches, and either the resolution or what would settle it.")] : []),
    ...(coreRecords ? [file("products.json", size(bytes("products.json")), `The product views: ${products.counts.rendered} product${products.counts.rendered === 1 ? "" : "s"} built on a rail (an authorisation, a lifecycle or a code set of its own), each derived by the build from records core.json already holds, plus the definition, the derivation rule, the products too thin to render a page and the transaction types with rules and no anchor.`)] : []),
    ...(products.products.length ? [group("products", products.products.length, size(productBytes), "data/products/<rail>/<slug>.json", "One product view on its own, under a <code>product</code> key, the same view products.json holds; its page is <code>&lt;rail&gt;/&lt;slug&gt;.html</code>.")] : []),
    file("changes.json", size(bytes("changes.json")), `What changed, ${history.available ? `the last <b>${history.published}</b> substantive corpus commits` : "when a history can be read"}: records added, removed and superseded, meanings, actions and deadlines changed, trust tiers promoted and demoted, sources added, re-read and dropped, records newly stale, and known gaps. Derived from the repository's git history at build time, not stored between builds.`),
    file("data/upcoming.json", size(upcomingBytes), `The change calendar: <b>${upcoming.dated.length}</b> dated change${upcoming.dated.length === 1 ? "" : "s"} from typed fields, <b>${upcoming.mentioned.length}</b> more named only in a record's own note, and <b>${upcoming.passed.length}</b> whose date has passed with nothing superseding the record yet. Every entry carries its dates, sources and trust.`),
    file("data/upcoming.xml", size(upcomingXmlBytes), "The same dated and mentioned changes as an Atom feed, one entry per change, for a feed reader or a GRC platform to subscribe to."),
    ...auditFiles,
    file("verify.json", size(verifyBytes), `The verification queue: all <b>${workbench.counts.queued}</b> records a person could verify next, ranked, with every factor's score and a plain reason for each place, plus the factors the corpus cannot support. Worked from at <a href="verify.html">verify.html</a>.`),
    file("llms.txt", size(bytes("llms.txt")), "The agent guide: the trust tiers, the source classes, the fields to read, and these paths, in plain text."),
    file("LICENSE-DATA.md", size(bytes("LICENSE-DATA.md")), "The full licence and attribution statement, including what it does not cover."),
  ];
  const preRulesHtml = preRulesSection(preFig, !!audit);
  const counts = `<b>${byRail.length}</b> rails hold <b>${everyRecord.length}</b> records: <b>${all.length}</b> reason codes and <b>${allFacts.length}</b> rail facts. Under <code>data/</code> the build writes <b>1</b> rails index, <b>${byRail.length}</b> rail files and <b>${everyRecord.length}</b> record files, one for every record above.`;
  const licenseHtml = `<p id="dt-licence">Orca's data is published under the <b>${esc(LICENSE.name)}</b>, SPDX <code>${esc(LICENSE.spdx)}</code>, at <a href="${esc(LICENSE.url)}">${esc(LICENSE.url)}</a>. Copy it, change it, build on it, commercially or not. Credit Orca and name the snapshot date you used.</p>
<pre>${esc(LICENSE.attribution)}</pre>
<p>Every published JSON file carries that same string at <code>license.attribution</code>, so nothing has to be composed by hand. The full statement, including the rulebooks it does not cover, is in <a href="LICENSE-DATA.md">LICENSE-DATA.md</a>.</p>
<p>${esc(LICENSE.notice)}</p>`;
  // A worked example beats a rule. Prefer a rail a reader is likely to recognise.
  const sampleRail = byRail.find(x => x.rail === "us-ach" && x.records.length) || byRail.find(x => x.records.length) || byRail[0];
  const sample = sampleRail && (sampleRail.records[0] || sampleRail.facts[0]);
  const examples = [
    ["data/rails.json", "every rail, its counts, and the path to its file"],
    [`data/rails/${sampleRail.rail}.json`, `every record on ${sampleRail.meta.name}`],
    ...(sample ? [[`data/records/${sample.rail}/${sample.id}.json`, `the one record whose uid is ${sample.uid}`]] : []),
  ].map(([p, d]) => `${p.padEnd(38)}${d}`).join("\n");
  // PS-6: the recent history, on the page, from the same dist/changes.json an agent fetches.
  const KIND_WORD = {
    added: ["record added", "records added"], removed: ["record removed", "records removed"],
    superseded: ["record superseded", "records superseded"], deadline: ["deadline changed", "deadlines changed"],
    action: ["action changed", "actions changed"], meaning: ["meaning changed", "meanings changed"],
    demoted: ["trust tier demoted", "trust tiers demoted"], promoted: ["trust tier promoted", "trust tiers promoted"],
    sources: ["source", "sources"], stale: ["newly stale", "newly stale"],
    gap: ["known gap line", "known gap lines"], other: ["other field", "other fields"],
  };
  const word = (k, n) => esc((KIND_WORD[k] || [k, k])[n === 1 ? 0 : 1]);
  const PAGE_ITEMS = 10; // the page shows a taste of each change; changes.json holds the rest
  const itemLine = i => {
    const who = i.uid ? `<code>${esc(i.uid)}</code>` : `<code>${esc(i.file)}</code>`;
    const what = i.detail ? esc(i.detail)
      : `<code>${esc(i.field)}</code>${i.change ? ` ${esc(i.change)}` : ""}${i.from != null ? `: was ${esc(i.from)}` : ""}${i.to != null ? `${i.from != null ? ", now " : ": now "}${esc(i.to)}` : ""}`;
    return `<li><b>${word(i.kind, 1)}</b> ${who}${i.name ? ` ${esc(i.name)}` : ""}. ${what}</li>`;
  };
  const historyHtml = !history.available
    ? `<p id="dt-history">No history is available. ${esc(history.reason)}. <a href="changes.json">changes.json</a> is still published, and says the same rather than inventing a list.</p>`
    : `<p id="dt-history">${movement.line}</p>
<p class="note">How a rule change is told from a reformat: the build compares the two versions of a record as parsed JSON, field by field, with whitespace collapsed and key order ignored. Indentation, re-sorted keys and a whitespace-only edit produce nothing and are counted as reformats, never as changes. A field the build does not recognise is still listed, as "other field".${history.shallow ? " This clone is shallow, so the history reaches only as far back as it holds." : ""}${history.truncated ? " The walk stopped early: git could not read the parent of the oldest commit here." : ""}</p>
<ul class="chg">
${history.changes.map(c => `<li class="ch"><div class="ch-h"><span class="ch-d">${esc(c.date)}</span><span class="ch-s">${esc(c.subject)}</span><code class="ch-c">${esc(c.commit.slice(0, 8))}${c.merge ? " merge" : ""}</code></div>
<div class="ch-k">${Object.entries(c.counts).map(([k, n]) => `<span>${n} ${word(k, n)}</span>`).join("")}${c.files_reformatted ? `<span>${c.files_reformatted} reformatted, not counted</span>` : ""}</div>
<details><summary>${Math.min(PAGE_ITEMS, c.items.length)} of ${c.items.length + c.items_omitted} item${c.items.length + c.items_omitted === 1 ? "" : "s"}${c.items.length + c.items_omitted > PAGE_ITEMS ? ", the rest in changes.json" : ""}</summary><ul class="ch-i">
${c.items.slice(0, PAGE_ITEMS).map(itemLine).join("\n")}
</ul></details></li>`).join("\n")}
</ul>`;
  const dataPage = readFileSync("site/data.html", "utf8")
    .replace("__TOKENS__", () => tokens)
    .replace("__HISTORY__", () => historyHtml)
    .replace("__AUDIT__", () => auditSection)
    .replace("__PRERULES__", () => preRulesHtml)
    .replaceAll("__SNAPSHOT__", esc(snapshot))
    .replaceAll("__BUILT__", esc(built))
    .replaceAll("__FORMATVER__", esc(FORMAT_VERSION))
    .replaceAll("__COMMIT__", esc(commit || "unknown, git could not say"))
    .replace("__LICENSE__", () => licenseHtml)
    .replace("__COUNTS__", () => counts)
    .replace("__FILES__", () => `<ul class="files">\n${files.join("\n")}\n</ul>`)
    .replace("__EXAMPLES__", () => esc(examples));
  if (dataPage.includes("—")) { console.error("Build failed:\n  dist/data.html: contains an em dash"); process.exit(1); }
  writeFileSync("dist/data.html", dataPage);
  console.log(`  data: ${everyRecord.length} record files and ${byRail.length} rail files under dist/data/, ${size(railsIndexBytes + railBytes + recordBytes)} in all, listed on dist/data.html; ${LICENSE.spdx}, commit ${commit || "unknown"}`);
}

// PS-12: the files just written must agree with each other. On a disagreement nothing is left in
// dist/ for anyone to publish.
{
  const read = f => existsSync(join("dist", f)) ? readFileSync(join("dist", f), "utf8") : null;
  const bad = checkPublished(read, competency);
  // PS-9: the comparison page's cells, recomputed from the published corpus.json.
  checkCompare(read, JSON.parse(read("corpus.json")), template, bad);
  // Product views: products.json, each product page and each rail page's section, recomputed
  // from the published core.json and corpus.json.
  checkProducts(read, JSON.parse(read("corpus.json")), template, bad);
  // Rule reach: each rail page's further rules on its fact cards, recomputed the same way.
  checkReach(read, JSON.parse(read("corpus.json")), template, bad);
  if (bad.length) { rmSync("dist", { recursive: true, force: true }); console.error("Build failed:\n  " + bad.join("\n  ")); process.exit(1); }
}

for (const { rail, records, facts } of byRail) console.log(`  ${rail}: ${records.length} records, ${tally(records, "draft")} draft, ${tally(records, "corroborated")} corroborated, ${tally(records, "verified")} verified, ${tally(records, "superseded")} superseded, ${facts.length} rail facts`);
const staleCount = [...all, ...allFacts].filter(r => r.effective_status !== r.currency.status).length;
console.log(`  stale: ${staleCount} entr${staleCount === 1 ? "y" : "ies"} corroborated against secondary sources only and last checked more than ${STALE_MONTHS} months before snapshot ${snapshot}; each reads as draft (effective_status).`);
console.log(`  pre-rules: ${preFig.queued} corroborated records in the verification queue (${preFig.codes} reason codes, ${preFig.facts} rail facts, ${preFig.core} Core records) rest only on agent checks made before ${PRE_RULES_CUTOFF}, when docs/validator.md's "Every material part needs a source" took effect; ${preFig.all} published records carry pre_rules_check: true in all. A label, not a demotion; a fresh corroborate.mjs check clears it.`);
// PS-11: how much of the corpus says out loud what it cannot determine, and on what evidence.
const bAll = [...all, ...allFacts];
const bWith = bAll.filter(r => r.boundaries.length);
const bKind = k => bAll.reduce((n, r) => n + (r.boundaries.some(b => b.kind === k) ? 1 : 0), 0);
console.log(`  boundaries: ${bWith.length} of ${bAll.length} entries name something Orca cannot determine (${B_ORDER.map(k => `${bKind(k)} ${k}`).join(", ")}); ${bAll.length - bWith.length} carry none and answer without a qualifier.`);
console.log(`  ${reachLine(reach)}`);
console.log(`  search: ${searchIndex.index.recs.length} records in ${searchIndex.index.docs.length} documents, index ${(Buffer.byteLength(searchJson) / 1024).toFixed(0)} KB embedded in dist/index.html${searchIndex.unplaced.length ? `; no region for ${searchIndex.unplaced.join(", ")} (add its brief to PLACE in scripts/build.mjs)` : ""}`);
console.log(`Built dist/index.html and dist/corpus.json: ${all.length} records, ${tally(all, "draft")} draft, ${tally(all, "corroborated")} corroborated, ${tally(all, "verified")} verified, ${tally(all, "superseded")} superseded, ${allFacts.length} rail facts, snapshot ${snapshot}.`);

// OC-5 coverage, one line per bank, printed and not published. A grade is out of date when a yes
// now rests on a record that reads draft, or when rests_on_draft no longer matches its records.
const published = new Map([...all, ...allFacts].map(r => [r.uid, r.effective_status]));
const liveStatus = u => {
  if (published.has(u)) return published.get(u);
  const r = coreIndex.get(u)?.r;
  return r?.currency ? effectiveStatus(expandRecord(r)).status : null;
};
for (const { rail, bank, graded } of competency) {
  if (!graded) { console.log(`competency ${rail}: ${bank.questions.length} questions, not graded`); continue; }
  const s = bank.coverage_summary;
  const stale = bank.questions.filter(q => {
    const anyDraft = q.answered_by.some(u => liveStatus(u) === "draft");
    return (q.coverage === "yes" && anyDraft) || (q.coverage === "partial" && q.rests_on_draft !== anyDraft);
  }).map(q => q.id);
  console.log(`competency ${rail}: ${s.questions} questions, ${s.yes} yes, ${s.partial} partial, ${s.no} no, coverage ${s.coverage_percent}%; ${s.rests_on_draft} answers rest on draft records${stale.length ? `; ${stale.length} grade${stale.length === 1 ? "" : "s"} out of date since ${s.graded_on}, regrade: ${stale.join(", ")}` : ""}`);
  const r = searchRecall(bank, rail);
  console.log(`search ${rail}: recall at 5 ${r.hit} of ${r.held} questions whose graded answer the search index holds (${pct(r.hit, r.held)}), ${r.hitRail} with the ${rail} rail filter (${pct(r.hitRail, r.held)}); ${r.coreOnly} more are answered only by Core records no page shows, ${r.none} have no answer`);
}

// PS-1 quality: the bank's own questions through the page's own ranking. A question counts when a
// record its grade names in answered_by is among the first five results. A Core Rule named there
// counts through the rail fact whose card shows it as a detail line, or under that card's "More
// rules Orca holds on this question" (Rule reach, Move 1), or through a product page that lists it;
// any other Core record (a Mandate or Role outside a product, a Rule with no facet) is on no page
// and cannot be found. Printed, not published.
function pct(a, b) { return b ? `${(100 * a / b).toFixed(1)}%` : "n/a"; }
function searchRecall(bank, rail) {
  const E = engineOf(indexPage), P = E.prepare(searchIndex.index), IX = searchIndex.index;
  const uidOf = i => `${IX.rails[IX.recs[i][0]][0]}:${IX.recs[i][2]}`;
  const held = new Set(IX.recs.map((x, i) => uidOf(i)));
  const factOf = new Map([...coreIndex.values()].filter(x => x.cls === "rail-fact" && Array.isArray(x.r.rules)).flatMap(x => x.r.rules.map(u => [u, x.r.uid])));
  // A Core record a product page shows (its TransactionType, Rules, Mandates, states and code
  // sets) counts through that page's own row, the way a Rule counts through its fact's card.
  // Rule reach: a Rule, Exception or state shown under "More rules Orca holds on this question"
  // is on that fact's card too, so it counts through the fact the way a listed Rule does.
  // An Exception or state can sit under several cards, so it counts through each of them.
  const reachOf = new Map();
  for (const R of Object.values(reach.byRail)) for (const [f, b] of Object.entries(R.facts)) for (const u of [...b.groups.flatMap(g => g.rules), ...b.governed]) reachOf.set(u, [...(reachOf.get(u) || []), f]);
  const productOf = new Map(products.products.flatMap(p => [p.uid, ...p.rules.map(x => x.uid), ...p.mandates.map(x => x.uid), ...p.states.map(x => x.uid), ...p.code_sets.map(x => x.uid)].map(u => [u, `${p.rail}:${p.slug}`])));
  const inRail = i => IX.rails[IX.recs[i][0]][0] === rail;
  const out = { held: 0, hit: 0, hitRail: 0, coreOnly: 0, none: 0 };
  for (const q of bank.questions) {
    if (!q.answered_by.length) { out.none++; continue; }
    const want = new Set(q.answered_by.flatMap(u => held.has(u) ? [u] : [factOf.get(u), productOf.get(u), ...(reachOf.get(u) || [])]).filter(u => u && held.has(u)));
    if (!want.size) { out.coreOnly++; continue; }
    out.held++;
    if (E.search(P, q.question).slice(0, 5).some(h => want.has(uidOf(h.rec)))) out.hit++;
    if (E.search(P, q.question, inRail).slice(0, 5).some(h => want.has(uidOf(h.rec)))) out.hitRail++;
  }
  return out;
}
if (conflicts) console.log(`conflicts: ${conflicts.total} logged, ${conflicts.resolved} resolved, ${conflicts.unresolved} unresolved, ${conflicts.superseded} superseded; ${conflicts.records} records affected`);
if (crosswalk) console.log(`iso20022 crosswalk (draft, code sets ${crosswalk.edition}): ${crosswalk.classes} of ${CORE_CLASSES.length} classes; ${crosswalk.records} records, ${XW_RELATIONS.map(r => `${crosswalk.rel[r]} ${r}`).join(", ")}; ${crosswalk.codeRails.map(c => c.total === 0
  ? `${c.rail} carries no code of its own to count, so its code sets are mapped whole`
  : `${c.rail} codes ${c.listed} of ${c.total} listed, ${c.mapped} mapped (${c.exact} exact), ${c.listed - c.mapped} answered as no ISO counterpart, ${c.total - c.listed} not yet examined`).join("; ") || "no rail"}`);

// ---------- --self-test: the build date for any test that builds the real corpus ----------
// Since D5 the corpus snapshot is the build date, and the build refuses a superseded record whose
// effective_to or effective_since is after it. A self-test that built the real corpus at a fixed
// past date therefore failed as soon as the corpus recorded a supersession dated after that day
// (rtp-return-request:UAPA, effective_to 2026-09-30, broke the 2026-09-19 and 2026-09-24 builds).
// A real-corpus build in a self-test uses today's date, which is what a production build uses, so
// it cannot precede the corpus's own history. A test that needs a fixed date to assert one
// calendar state builds a fixture whose records it controls instead. A function declaration, not
// a const: the self-test runs before this module's own top-to-bottom execution gets here.
function realCorpusBuildDate() { return new Date().toISOString().slice(0, 10); }

// ---------- --self-test: Core checks and projection on fixtures ----------
// Builds small corpora in a temporary directory with this same script, and nothing in the repo
// changes. The fixture is the six us-ach codes R10 links to (R05, R07, R08, R10, R11, R29) and the
// us-ach return fact, re-expressed in Core form from their published entries, plus one record of
// every other class. The fixture build must publish those same entries, every field and key order.
// (Until D6 step 4 the oracle was a second build of the published entries in the pre-Core shape,
// which no longer builds.) Then each Core build check is shown refusing a deliberately broken copy.
// Fixture wording ("Self-test fixture ...") never leaves the temporary directory.
async function selfTest() {
  const read = p => JSON.parse(readFileSync(p, "utf8"));
  const clone = x => structuredClone(x);
  let fails = 0;
  const ok = (cond, label) => { console.log(`${cond ? "PASS" : "FAIL"} ${label}`); if (!cond) fails++; };
  const RAIL = "us-ach", DATE = "2026-09-19";
  const CODES = ["R05", "R07", "R08", "R10", "R11", "R29"];
  const U = id => `${RAIL}:${id}`;

  // Decision (b): the derivation itself. true only for a corroborated record whose every check
  // predates the cutoff; false once anything is checked otherwise; null while nothing is checked.
  {
    const cur = (status, ...ons) => ({ status, corroboration: ons.map(on => ({ checked_on: on })) });
    const cases = [
      ["corroborated on one September check", cur("corroborated", "2026-09-20"), true],
      ["corroborated on two checks, both before the cutoff", cur("corroborated", "2026-09-20", "2026-10-03"), true],
      ["a check with no date, which cannot show it was made under the rules", { status: "corroborated", corroboration: [{}] }, true],
      ["the same record after a fresh check on the cutoff day", cur("corroborated", "2026-09-20", PRE_RULES_CUTOFF), false],
      ["corroborated on an October check only", cur("corroborated", "2026-10-19"), false],
      ["a draft that keeps an old check (returned to draft by an edit)", cur("draft", "2026-09-20"), false],
      ["verified with an old agent check on it", cur("verified", "2026-09-20"), false],
      ["superseded on old checks", cur("superseded", "2026-09-20"), false],
      ["a draft nothing has checked", cur("draft"), null],
      ["no currency block at all (a Rail record)", null, null],
      ["a currency that is a string (a Rail record)", "see the rail brief", null],
    ];
    const wrong = cases.filter(([, c, want]) => preRulesCheck(c) !== want);
    ok(!wrong.length, `pre-rules derivation: true, false and null on ${cases.length} cases, and a fresh check clears it${wrong.length ? `; wrong on ${wrong.map(w => w[0]).join("; ")}` : ""}`);
  }
  const P = {
    meta: `corpus/${RAIL}/meta.json`, fact: `corpus/${RAIL}/profile/return.json`,
    code: c => `corpus/${RAIL}/reason-codes/${c}.json`, core: id => `corpus/${RAIL}/core/${id}.json`,
  };

  // Today's shape of the us-ach records. Once us-ach is in Core form (step 3, slice A) its code
  // files are no longer in today's shape, so the fixture takes every record from a build of the
  // repo's own us-ach folder, with the fields the export adds removed. That is the published
  // shape, which is what the Core fixture below must reproduce.
  const todayDir = mkdtempSync(join(tmpdir(), "orca-core-today-"));
  let today;
  const strip = e => Object.fromEntries(Object.entries(e).filter(([k]) => !["rail_name", "governing_authority", "snapshot", "source_class", "effective_status", "effective_status_reason", "boundaries"].includes(k)));
  try {
    for (const f of ["scripts/build.mjs", "schema/reason-code.schema.json", "schema/rail-fact.schema.json", "schema/core.schema.json", "site/template.html", "site/index.html", "site/data.html", "site/verify.html", "site/compare.html", "site/product.html", "LICENSE-DATA.md", `corpus/${RAIL}`, "docs/rails"]) cpSync(f, join(todayDir, f), { recursive: true });
    // Pinned carry note. This copy is a corpus that holds Core corroborations, so the build's carry
    // guard (carryCheck: CARRIED_NOTE must match at least one of them) applies to it. Whether the real
    // us-ach still holds a migration-carried check is live state: decision (a) re-checks replace those
    // notes by design, and once all are replaced this build would refuse for a reason that is no change
    // in this script. So the copy pins one: the first Core record, in file order, that holds a
    // corroboration gets the carried wording on its first check. The guard runs here unchanged and the
    // F1 carry cases below still show it refusing a corpus whose notes no longer match. A Core record
    // file (not a reason code, which the second guard refuses to carry the note) and never the
    // published fixture entries, whose trust state is pinned separately below.
    {
      const coreDir = join(todayDir, "corpus", RAIL, "core");
      const files = existsSync(coreDir) ? readdirSync(coreDir).filter(f => f.endsWith(".json")).sort() : [];
      for (const f of files) {
        const p = join(coreDir, f), r = JSON.parse(readFileSync(p, "utf8"));
        const k = Array.isArray(r.currency?.corroboration) ? r.currency.corroboration[0] : null;
        if (!k) continue;
        k.notes = `Carried over by the 2026-09 Orca Core migration from ${r.uid || `${RAIL}:${r.id}`}, whose check confirmed this. Self-test fixture pin.`;
        writeFileSync(p, `${JSON.stringify(r, null, 2)}\n`);
        break;
      }
    }
    const res = spawnSync(process.execPath, ["scripts/build.mjs"], { cwd: todayDir, env: { ...process.env, ORCA_BUILD_DATE: realCorpusBuildDate() }, encoding: "utf8" });
    if (res.status !== 0) { console.log(`FAIL the repo's own ${RAIL} records do not build, so there is no fixture: ${`${res.stdout}${res.stderr}`.trim().split("\n").slice(0, 3).join(" | ")}`); return 1; }
    const pub = JSON.parse(readFileSync(join(todayDir, "dist", "corpus.json"), "utf8"));
    today = { meta: pub.rails.find(m => m.rail === RAIL), codes: new Map(pub.entries.map(e => [e.id, strip(e)])), facts: new Map(pub.facts.map(e => [e.id, strip(e)])) };
  } finally { rmSync(todayDir, { recursive: true, force: true }); }

  // Pinned trust state. The tests below need a known check on each fixture record (R10 and R11 on
  // one public primary source, so a test can add a second or make the only one stale; every check
  // dated before the pre-rules cutoff; the return fact flagged primary_not_public on two hosts), and
  // that is the fixture's to say, not the live corpus's: a re-check of a real record adds sources,
  // re-dates them or returns it to draft (us-ach R01, R10 and R11 on 2026-10-19), and none of that is
  // a change in this script's behaviour. So the fixture copies keep each record's words and take
  // this state instead, with pre_rules_check derived again from it. The fixture is still written
  // from these entries and must still publish them back byte for byte.
  {
    const PIN_ON = "2026-09-17";
    const pinSrc = (url, cls, title) => ({ source_url: url, source_class: cls, source_title: title, checked_on: PIN_ON, checked_by: "self-test", notes: "Self-test fixture check." });
    const unauth = [pinSrc("https://unauthorized.fixture.invalid/returns", "public_primary", "Self-test unauthorized returns source")];
    const banks = [pinSrc("https://banka.fixture.invalid/return-codes", "secondary", "Self-test bank A return codes"), pinSrc("https://bankb.fixture.invalid/return-codes", "secondary", "Self-test bank B return codes")];
    const operator = [pinSrc("https://operator.fixture.invalid/rules", "public_primary", "Self-test operator rule pages"), pinSrc("https://authority.fixture.invalid/circular", "authoritative_primary", "Self-test operating circular")];
    // Every key keeps its place (the projection is compared in key order); primary_not_public, where
    // set, sits just before corroboration, where the projection writes it.
    const pin = (e, sources, notPublic) => {
      const { primary_not_public, corroboration, ...rest } = e.currency;
      e.currency = { ...rest, last_verified: null, verified_by: null, status: "corroborated", superseded_by: null, ...(notPublic ? { primary_not_public: true } : {}), corroboration: clone(sources) };
      e.pre_rules_check = preRulesCheck(e.currency);
      // A primary_not_public record never claims high confidence, whatever the live one says.
      if (notPublic && e.basis.confidence === "high") e.basis = { ...e.basis, confidence: "medium" };
    };
    for (const c of CODES) pin(today.codes.get(c), c === "R10" || c === "R11" ? unauth : banks, false);
    pin(today.facts.get("return"), operator, true);
  }

  // The published shape: the six codes, the return fact with its links narrowed to the fixture,
  // and the rail entry with its rate code lists narrowed the same way. The Core fixture below is
  // written from these, and its build must publish them back.
  const realMeta = today.meta;
  const legacyCodes = CODES.map(c => today.codes.get(c));
  const inSet = new Set(legacyCodes.map(r => r.uid));
  const realFact = today.facts.get("return");
  const legacyFact = { ...realFact, related: realFact.related.filter(u => inSet.has(u)) };
  const legacyMeta = clone(realMeta);
  for (const v of Object.values(legacyMeta.rates || {})) if (Array.isArray(v.codes)) v.codes = v.codes.filter(c => CODES.includes(c));

  // Core form of the same records.
  const F = {};
  const slug = s => s.toLowerCase().replace(/[^a-z0-9]+/g, "-").replace(/^-|-$/g, "");
  const blankCur = (more = {}) => ({ effective_since: "Long-standing", effective_to: null, effective_note: "Self-test fixture.", source_edition: "Self-test fixture", last_verified: null, verified_by: null, status: "draft", superseded_by: null, corroboration: [], ...more });
  const make = (id, cls, name, more) => {
    const r = { uid: U(id), id, rail: RAIL, class: cls, name, relations: [], ...more };
    r.basis = more.basis || { sources: "Self-test fixture.", confidence: "low" };
    r.currency = more.currency || blankCur();
    return r;
  };
  const ensure = (id, build) => { if (!F[P.core(id)]) F[P.core(id)] = build(); return F[P.core(id)]; };
  const srcs = new Map();
  const srcOf = (url, title, cls, on) => {
    const key = `${url}|${title}|${cls}`;
    if (!srcs.has(key)) {
      const id = `src.fixture-${srcs.size + 1}`;
      srcs.set(key, id);
      ensure(id, () => make(id, "RuleSource", title, { summary: "Self-test fixture source.", publisher: "Self-test", url, source_class: cls, kind: "fixture", edition: "fixture", access: "open", consulted_on: on }));
    }
    return U(srcs.get(key));
  };
  const coreCur = cur => ({
    effective_since: cur.effective_since, effective_to: cur.effective_to ?? null, effective_note: cur.effective_note, source_edition: cur.source_edition,
    last_verified: cur.last_verified, verified_by: cur.verified_by, status: cur.status, superseded_by: cur.superseded_by,
    ...("primary_not_public" in cur ? { primary_not_public: cur.primary_not_public } : {}),
    corroboration: cur.corroboration.map(k => ({ source: srcOf(k.source_url, k.source_title, k.source_class, k.checked_on), checked_on: k.checked_on, checked_by: k.checked_by, notes: k.notes })),
  });
  const role = (name, kind = "institution") => ensure(`role.${slug(name)}`, () => make(`role.${slug(name)}`, "Role", name, { summary: "Self-test fixture role.", kind })).uid;
  const exc = action => ensure(`exc.${slug(action)}`, () => make(`exc.${slug(action)}`, "Exception", action[0].toUpperCase() + action.slice(1), { summary: "Self-test fixture exception.", money_moves: true, outcome: "Self-test fixture outcome." })).uid;
  const rule = (id, name, more = {}) => ensure(id, () => make(id, "Rule", name, { statement: "Self-test fixture rule.", rests_on: "rule", ...more }));
  const windowRule = deadline => {
    const m = /^(\d+) (calendar|banking) days?$/.exec(deadline);
    return rule(`rule.window-${slug(deadline)}`, `Self-test window: ${deadline}`, { facet: "return", parameters: { time_window: { count: m ? Number(m[1]) : 1, unit: m ? `${m[2]}_day` : "calendar_day", from: "settlement_date", text: deadline } } });
  };
  // PS-8: the written statement row, each rate count and the rules that produce no published
  // line all name a source, so the fixture exercises every per-claim citation the page can show.
  // The reinitiation source was consulted long before the snapshot, which is what a stale
  // citation looks like.
  const wsudSrc = srcOf("https://fixture.invalid/written-statement", "Self-test written statement source", "public_primary", DATE);
  const rateSrc = srcOf("https://fixture.invalid/return-rates", "Self-test return rate source", "authoritative_primary", DATE);
  const oldSrc = srcOf("https://fixture.invalid/reinitiation", "Self-test reinitiation source", "secondary", "2023-01-10");
  const wsud = rule("rule.written-statement-of-unauthorized-debit", "Self-test written statement", { relations: [{ type: "sourced_from", to: wsudSrc, section: "self-test section 2.1" }] }).uid;
  const threshold = key => rule(`rule.${key}-return-rate-threshold`, `Self-test threshold: ${key}`, { parameters: { limit: { rate: parseFloat(realMeta.rates[key].level), unit: "percent", measured_over: "self-test fixture", text: realMeta.rates[key].level } }, relations: [{ type: "sourced_from", to: rateSrc, section: `self-test ${key} rate` }] }).uid;
  // A Rule that governs a code and produces no published line: the page shows its statement with
  // its own citation rather than pinning it to a sentence it did not write.
  // Its only corroboration is worded as the 2026-09 migration wrote it, so the build's carry guard
  // (carryCheck) finds the pattern it reads a carry by in every fixture that has Core records.
  const noReinit = rule("rule.fixture-no-reinitiation", "Self-test no reinitiation", { statement: "Self-test: a returned debit is not sent again without a new authorization.", relations: [{ type: "sourced_from", to: oldSrc, section: "self-test section 9" }],
    currency: blankCur({ status: "corroborated", corroboration: [{ source: oldSrc, checked_on: DATE, checked_by: "self-test", notes: "Carried over by the 2026-09 Orca Core migration from us-ach:fixture, whose check against this source confirmed this fixture line." }] }) }).uid;
  const KEYS = { unauth: "unauthorized", admin: "administrative", overall: "overall" };
  for (const r of legacyCodes) {
    const rel = [];
    const first = r.currency.corroboration[0];
    const ev = first ? [{ source: srcOf(first.source_url, first.source_title, first.source_class, first.checked_on) }] : null;
    for (const w of r.facts.return_windows) {
      const e = exc(w.action), roles = w.by.split(" or ").map(x => role(x)), win = windowRule(w.deadline);
      rel.push({ type: "raised_in", to: e });
      for (const x of roles) rel.push({ type: "returned_by", to: x });
      rel.push({ type: "governed_by", to: win.uid, ...(ev ? { evidence: ev } : {}) });
      if (!win.relations.some(l => l.to === e)) win.relations.push({ type: "part_of", to: e });
      for (const x of roles) if (!win.relations.some(l => l.to === x)) win.relations.push({ type: "binds", to: x });
    }
    if (r.facts.wsud_required) rel.push({ type: "governed_by", to: wsud });
    if (!r.retry.allowed) rel.push({ type: "governed_by", to: noReinit });
    for (const k of r.facts.counts_toward || []) rel.push({ type: "counts_toward", to: threshold(KEYS[k]) });
    for (const u of r.related) rel.push({ type: "see_also", to: u });
    F[P.code(r.id)] = {
      uid: r.uid, id: r.id, rail: RAIL, class: "ReasonCode", name: r.name, group: r.group, summary: r.summary,
      triggers: r.triggers, actions: r.actions, retry: { allowed: r.retry.allowed, guidance: r.retry.rule },
      applies_to: { direction: "any", account_type: "any", transaction_types: [], excludes: [], text: r.facts.applies_to },
      ...("caveat" in r ? { caveat: r.caveat } : {}),
      relations: rel, basis: r.basis, currency: coreCur(r.currency),
    };
  }
  // The fact: one Rule per detail line. Each citation is split into RuleSource name and section
  // at its last comma, so the projection has to recompose it.
  const factRules = legacyFact.details.map((d, i) => rule(`rule.fixture-${legacyFact.facet}-${i + 1}`, d.label, {
    statement: d.value, rests_on: d.rests_on, facet: legacyFact.facet,
    relations: d.citation.split("; ").map(part => {
      const at = part.lastIndexOf(", ");
      const name = at > 0 ? part.slice(0, at) : part;
      return { type: "sourced_from", to: srcOf(`https://fixture.invalid/${slug(name)}`, name, "secondary", DATE), ...(at > 0 ? { section: part.slice(at + 2) } : {}) };
    }),
  }).uid);
  F[P.fact] = {
    uid: legacyFact.uid, id: legacyFact.id, rail: RAIL, kind: "rail-fact", facet: legacyFact.facet, name: legacyFact.name,
    statement: legacyFact.statement, rules: factRules, exceptions: legacyFact.exceptions, applies_to: legacyFact.applies_to,
    ...("caveat" in legacyFact ? { caveat: legacyFact.caveat } : {}),
    relations: legacyFact.related.map(u => ({ type: "see_also", to: u })), basis: legacyFact.basis, currency: coreCur(legacyFact.currency),
  };
  // One record of every other class, and the other parameter shapes, none of which projects.
  const railSrc = srcOf("https://fixture.invalid/rail", "Self-test rail source", "secondary", DATE);
  const receiver = role("Receiver", "party"), originator = role("Originator", "party");
  const web = ensure("txn.web", () => make("txn.web", "TransactionType", "Self-test WEB entry", { summary: "Self-test fixture transaction type.", sec_code: "WEB", directions: ["debit", "credit"], account_types: ["consumer"], value: true, relations: [{ type: "sourced_from", to: railSrc, section: "fixture" }] })).uid;
  const mandate = ensure("mandate.consumer-debit-authorization", () => make("mandate.consumer-debit-authorization", "Mandate", "Self-test consumer debit authorization", {
    summary: "Self-test fixture mandate.", form: "electronic", scope: ["single", "recurring"],
    relations: [{ type: "given_by", to: receiver }, { type: "given_to", to: originator }, { type: "authorises", to: web }, { type: "governed_by", to: wsud }, { type: "disputed_via", to: exc("return") }],
  })).uid;
  F[P.code("R10")].relations.push({ type: "concerns", to: mandate });
  const limit = rule("rule.fixture-entry-limit", "Self-test per entry limit", {
    facet: "limits", parameters: { limit: { amount: 1000000, currency: "USD", per: "entry", text: "fixture amount" }, eligibility: { direction: "any", account_type: "any", transaction_types: [], excludes: [web], text: "fixture" } },
    relations: [{ type: "binds", to: originator }], currency: blankCur({ effective_since: "2022-03-18", effective_to: "2027-09-17" }),
  }).uid;
  rule("rule.fixture-entry-limit-next", "Self-test next per entry limit", {
    facet: "limits", parameters: { limit: { amount: 10000000, currency: "USD", per: "entry", text: "fixture amount" } },
    relations: [{ type: "supersedes", to: limit }], currency: blankCur({ effective_since: "2027-09-17" }),
  });
  const deadlines = rule("rule.fixture-deadlines", "Self-test deadlines", {
    facet: "hours", parameters: { time_window: { times: ["10:30", "14:45"], timezone: "America/New_York", on: "banking_day", text: "fixture times" }, liability_holder: { role: role("RDFI"), condition: "fixture condition", text: "fixture" } },
    relations: [{ type: "binds", to: originator }, { type: "applies_to", to: web }],
  }).uid;
  // ---------- Orca Core v1: one record of each new class, and every typed carrier ----------
  // None of this projects, so the fixture proves the second half of decision 11 as well as the
  // first: a rail that holds a LifecycleState, a Calendar, a Message, a Field, a CodeSet and an
  // Instrument publishes exactly what the same rail published without them.
  const rdfi = role("RDFI");
  const settled = ensure("state.settled", () => make("state.settled", "LifecycleState", "Self-test settled state", {
    summary: "Self-test fixture state: value has moved between the settlement accounts.", terminal: false, money_moved: "yes",
    visible_as: "the fixture app may still show pending",
    relations: [{ type: "precedes", to: U("state.returned") }, { type: "governed_by", to: wsud }, { type: "sourced_from", to: railSrc, section: "fixture state" }],
  })).uid;
  const returnedState = ensure("state.returned", () => make("state.returned", "LifecycleState", "Self-test returned state", {
    summary: "Self-test fixture state: the entry came back and nothing further happens to it.", terminal: true, money_moved: "yes", visible_as: null,
    relations: [{ type: "sourced_from", to: railSrc, section: "fixture state" }],
  })).uid;
  F[P.core(exc("return").split(":")[1])].relations.push({ type: "enters", to: returnedState });
  const cal = ensure("cal.fixture-banking-days", () => make("cal.fixture-banking-days", "Calendar", "Self-test banking day calendar", {
    summary: "Self-test fixture calendar: the days the fixture operator does not settle.",
    timezone: "America/New_York", business_days: ["Mon", "Tue", "Wed", "Thu", "Fri"],
    holidays: [{ date: "2026-11-26", name: "Self-test autumn holiday" }, { date: "2026-12-25", name: "Self-test winter holiday" }],
    observed: "A fixture holiday falling on a Sunday is kept on the following Monday.", year_range: "2026 only, as the fixture states",
    relations: [{ type: "sourced_from", to: railSrc, section: "fixture holiday table" }],
  })).uid;
  const file = ensure("msg.fixture-file", () => make("msg.fixture-file", "Message", "Self-test file", {
    summary: "Self-test fixture message: the file the fixture rail carries entries in.",
    standard: "nacha", identifier: "Self-test File", direction: "originator to operator", carries_value: true,
    relations: [{ type: "sourced_from", to: railSrc, section: "fixture file layout" }],
  })).uid;
  const entry = ensure("msg.fixture-entry-detail", () => make("msg.fixture-entry-detail", "Message", "Self-test entry detail record", {
    summary: "Self-test fixture message: one entry inside the fixture file.",
    standard: "nacha", identifier: "Self-test Entry Detail Record", direction: "originator to operator", carries_value: true,
    relations: [{ type: "part_of", to: file }, { type: "sourced_from", to: railSrc, section: "fixture record layout" }],
  })).uid;
  const codes = ensure("codeset.fixture-transaction-codes", () => make("codeset.fixture-transaction-codes", "CodeSet", "Self-test transaction codes", {
    summary: "Self-test fixture code set: the transaction codes the fixture entry carries.",
    owner: "Self-test fixture authority", complete: false,
    values: [{ code: "21", name: "Self-test return or NOC", terminal: false, signals: settled }, { code: "22", name: "Self-test credit", terminal: false }],
    relations: [{ type: "sourced_from", to: railSrc, section: "fixture code list" }],
  })).uid;
  ensure("field.fixture-trace-number", () => make("field.fixture-trace-number", "Field", "Self-test trace number", {
    summary: "Self-test fixture field: the number that names one entry.",
    message: entry, kind: "identifier", position: 80, length: 15, inclusion: "mandatory", format: "15 digits",
    relations: [{ type: "takes_values", to: codes }, { type: "applies_to", to: web }, { type: "sourced_from", to: railSrc, section: "fixture field table" }],
  }));
  // The other Field shape: a layout Orca does not hold says so instead of guessing at a position.
  ensure("field.fixture-individual-id", () => make("field.fixture-individual-id", "Field", "Self-test individual identification number", {
    summary: "Self-test fixture field: the payer's own identification number, whose position is not held.",
    message: entry, kind: "identifier", position: null, length: null,
    position_note: "Self-test fixture: the position is in a paid rulebook and was not read.", inclusion: null, format: null,
    relations: [{ type: "sourced_from", to: railSrc, section: "fixture field table" }],
  }));
  const account = ensure("instr.fixture-account", () => make("instr.fixture-account", "Instrument", "Self-test account", {
    summary: "Self-test fixture instrument: the account the fixture entry debits.",
    kind: "account", account_type: "consumer", derived_from: null, issued_by: null,
    relations: [{ type: "sourced_from", to: railSrc, section: "fixture instrument" }],
  })).uid;
  const token = ensure("instr.fixture-token", () => make("instr.fixture-token", "Instrument", "Self-test tokenized account number", {
    summary: "Self-test fixture instrument: a token standing in for the account behind it.",
    kind: "token", account_type: "consumer", derived_from: account, issued_by: rdfi,
    relations: [{ type: "sourced_from", to: railSrc, section: "fixture instrument" }],
  })).uid;
  F[P.core("txn.web")].relations.push({ type: "uses", to: token });
  // The Mandate gains what v1 gives it: typed constraints, a source of its own, and the Mandate
  // it was granted under.
  const parentMandate = ensure("mandate.fixture-standing-authorization", () => make("mandate.fixture-standing-authorization", "Mandate", "Self-test standing authorization", {
    summary: "Self-test fixture mandate: the standing authorization this one was granted under.", form: "electronic", scope: ["recurring"],
    relations: [{ type: "given_by", to: receiver }, { type: "given_to", to: originator }, { type: "sourced_from", to: railSrc, section: "fixture mandate" }],
  })).uid;
  Object.assign(F[P.core("mandate.consumer-debit-authorization")], {
    constraints: {
      amount_range: { min: 1, max: 250000, currency: "USD", text: "Self-test fixture: between 1 and 250000 USD a payment." },
      budget: { amount: 500000, currency: "USD", period: "month", text: "Self-test fixture: 500000 USD in any calendar month." },
      recurrence: { max_occurrences: 12, every: "month", text: "Self-test fixture: at most twelve payments, one a month." },
      execution_window: { from: "2026-01-01", to: "2026-12-31", text: "Self-test fixture: during 2026 only." },
      counterparties: { text: "Self-test fixture: the one originator named in the authorization." },
    },
  });
  F[P.core("mandate.consumer-debit-authorization")].relations.push(
    { type: "authorises", to: token },
    { type: "derived_from", to: parentMandate },
    { type: "sourced_from", to: railSrc, section: "fixture mandate" },
  );
  // An Exception that follows another only under a stated condition (finding 8).
  const dishonored = ensure("exc.fixture-dishonored-return", () => make("exc.fixture-dishonored-return", "Exception", "Self-test dishonored return", {
    summary: "Self-test fixture exception: the return itself is refused.", money_moves: true, outcome: "Self-test fixture outcome.",
    relations: [{ type: "follows", to: exc("return"), condition: "Self-test fixture: only where the return was late or wrongly coded." },
      { type: "initiated_by", to: originator }, { type: "decided_by", to: rdfi }],
  })).uid;
  // Rules carrying the rest of the v1 parameters. None is part_of an Exception a fixture code is
  // raised in, so none of them publishes a deadline and the projection is untouched.
  rule("rule.fixture-same-day-entry-fee", "Self-test same day entry fee", {
    facet: "settlement",
    parameters: { fee: { amount: 0.052, currency: "USD", per: "entry", paid_by: originator, received_by: rdfi, text: "Self-test fixture: 0.052 USD an entry, paid by the originator to the RDFI." } },
    relations: [{ type: "sourced_from", to: railSrc, section: "fixture fee schedule" }],
  });
  rule("rule.fixture-minimum-amount", "Self-test minimum amount", {
    facet: "limits",
    parameters: { limit: { amount: 1, currency: "USD", per: "entry", kind: "floor", text: "Self-test fixture: no entry below 1 USD." } },
    currency: blankCur({ effective_since: "2022-03-18" }),
    relations: [{ type: "sourced_from", to: railSrc, section: "fixture floor" }],
  });
  // The v1 time units and the processing_date anchor, the window's actor, and a jurisdiction scope.
  rule("rule.fixture-acknowledgement-clock", "Self-test acknowledgement clock", {
    facet: "messages",
    parameters: {
      time_window: { count: 45, unit: "second", from: "processing_date", actor: rdfi, text: "Self-test fixture: 45 seconds from processing." },
      eligibility: { direction: "any", account_type: "any", transaction_types: [], excludes: [], jurisdictions: { codes: ["US", "PR"], regions: ["the fixture territories"], text: "Self-test fixture: the United States and Puerto Rico." }, text: "fixture jurisdictions" },
    },
    relations: [{ type: "about", to: entry }, { type: "about", to: U("field.fixture-trace-number") }, { type: "counted_on", to: cal }, { type: "sourced_from", to: railSrc, section: "fixture clock" }],
  });
  rule("rule.fixture-monthly-statement", "Self-test monthly statement window", {
    facet: "consumer-law",
    parameters: { time_window: { count: 2, unit: "month", from: "statement", actor: receiver, text: "Self-test fixture: two months from the statement." } },
    relations: [{ type: "applies_to", to: token }, { type: "sourced_from", to: railSrc, section: "fixture statement window" }],
  });
  const coreMeta = { uid: U(`rail.${RAIL}`), id: `rail.${RAIL}`, class: "Rail" };
  for (const [k, v] of Object.entries(legacyMeta)) {
    coreMeta[k] = k !== "rates" ? v : Object.fromEntries(Object.entries(v).map(([key, rate]) => [key, { level: rate.level, kind: rate.kind, rule: threshold(key), ...(typeof rate.codes === "string" ? { codes: rate.codes } : {}) }]));
  }
  coreMeta.relations = [{ type: "sourced_from", to: railSrc, section: "fixture" }];
  F[P.meta] = coreMeta;

  // Builds one fixture corpus in its own directory with this script and the repo's schema,
  // template and brief.
  const root = mkdtempSync(join(tmpdir(), "orca-core-selftest-"));
  const COPY = ["scripts/build.mjs", "schema/reason-code.schema.json", "schema/rail-fact.schema.json", "schema/core.schema.json", "site/template.html", "site/index.html", "site/data.html", "site/verify.html", "site/compare.html", "site/product.html", "LICENSE-DATA.md", realMeta.brief];
  let n = 0;
  const run = files => {
    const dir = join(root, String(n++));
    for (const f of COPY) { mkdirSync(dirname(join(dir, f)), { recursive: true }); writeFileSync(join(dir, f), readFileSync(f)); }
    for (const [p, r] of Object.entries(files)) { mkdirSync(dirname(join(dir, p)), { recursive: true }); writeFileSync(join(dir, p), typeof r === "string" ? r : JSON.stringify(r, null, 2) + "\n"); }
    const res = spawnSync(process.execPath, ["scripts/build.mjs"], { cwd: dir, env: { ...process.env, ORCA_BUILD_DATE: DATE }, encoding: "utf8" });
    const out = f => existsSync(join(dir, "dist", f)) ? readFileSync(join(dir, "dist", f), "utf8") : null;
    return { code: res.status, text: `${res.stdout || ""}${res.stderr || ""}`, out };
  };
  // The PS-7 dashboard section of a rail index, for the tests that say what may change it.
  const dashOf = html => /<section class="dash"[\s\S]*?\n<\/section>/.exec(html || "")[0];
  // A rail page is its embedded data block plus the HTML around it; the tests below compare the
  // two separately, so a change to what the page carries is never hidden by a change to the page.
  const DATA_RE = /<script type="application\/json" id="orca-corpus">([\s\S]*?)<\/script>/;
  const pageData = h => JSON.parse(DATA_RE.exec(h)[1].replace(/\\u003c/g, "<"));
  const shell = h => h.replace(DATA_RE, "");
  const diffPaths = (a, b, p = "") => {
    if (JSON.stringify(a) === JSON.stringify(b)) return [];
    if (a && b && typeof a === "object" && typeof b === "object") {
      const d = [...new Set([...Object.keys(a), ...Object.keys(b)])].flatMap(k => diffPaths(a[k], b[k], `${p}.${k}`));
      return d.length ? d : [`${p || "(root)"} (key order only)`];
    }
    return [p || "(root)"];
  };

  try {
    // 1. The projection publishes exactly the published entries the fixture was written from.
    const A = run(F);
    ok(A.code === 0, `Core form: the fixture builds (${A.code === 0 ? A.text.trim().split("\n").find(l => l.includes("core:"))?.trim() : A.text.trim()})`);
    if (A.code === 0) {
      const ja = JSON.parse(A.out("corpus.json"));
      const ra = ja.entries.find(e => e.id === "R10"), rb = today.codes.get("R10");
      const d10 = ra ? diffPaths(strip(ra), rb) : ["(missing)"];
      ok(!!ra && d10.length === 0 && JSON.stringify(strip(ra)) === JSON.stringify(rb), `projection: us-ach R10 from Core equals the published R10 entry it was written from, every field and key order${d10.length ? `; differs at ${d10.join(", ")}` : ""}`);
      const got = { rails: ja.rails, entries: ja.entries.map(strip), facts: ja.facts.map(strip) };
      const want = { rails: [legacyMeta], entries: legacyCodes, facts: [legacyFact] };
      const dAll = diffPaths(got, want);
      ok(JSON.stringify(got) === JSON.stringify(want), `projection: dist/corpus.json publishes the rail entry, the 6 codes and the return fact (${legacyFact.details.length} recomposed citations, the rail's rates block) byte for byte as they were written from${dAll.length ? `; differs at ${dAll.slice(0, 5).join(", ")}` : ""}`);
      // The rail page embeds the same records corpus.json publishes, beside the PS-8 provenance
      // block and the Rule reach block, which only Core records can give. (Until D6 step 4 this
      // compared the page and the rail index with a build of the pre-Core shape.)
      const { provenance: provA, more: moreA, ...restA } = pageData(A.out(`${RAIL}/index.html`));
      const pageGot = { rails: restA.rails, entries: restA.entries.map(strip), facts: restA.facts.map(strip) };
      const dPage = diffPaths(pageGot, got);
      ok(!dPage.length && JSON.stringify(pageGot) === JSON.stringify(got),
        `projection: the rail page embeds the rail entry, the 6 codes and the return fact exactly as corpus.json publishes them${dPage.length ? `; differs at ${dPage.slice(0, 5).join(", ")}` : ""}`);
      ok(provA && provA.form === "per-claim" && Object.keys(provA.sources).length > 0 && Object.keys(provA.claims).length > 0,
        `PS-8: the Core rail page carries per-claim provenance (${provA ? `${Object.keys(provA.sources).length} sources, ${Object.keys(provA.refs).length} citation lists, ${Object.keys(provA.claims).length} claims` : "none"})`);
      // Every claim names a citation list that exists, and every citation a source the block
      // describes, so a page can never show a citation the build did not write.
      const badRef = Object.entries(provA.claims).filter(([, id]) => !provA.refs[id]);
      const badSrc = Object.values(provA.refs).flat().filter(k => !provA.sources[k.src]);
      ok(!badRef.length && !badSrc.length, `PS-8: every claim resolves to a citation list and every citation to a described source${badRef.length ? `; ${badRef.length} dangling refs` : ""}${badSrc.length ? `; ${badSrc.length} undescribed sources` : ""}`);
      // A fact's detail lines and its claims line up one for one (details[i] is rules[i]), and
      // the structured citation names the same document the flat citation text names.
      const factA = restA.facts.find(f => f.id === "return");
      const factCites = factA.details.map((d, i) => provA.claims[`${factA.uid}#detail.${i}`]);
      ok(factCites.every(id => id != null) && factCites.every((id, i) => provA.refs[id].every(k => factA.details[i].citation.includes(provA.sources[k.src].name))),
        `PS-8 Core rail fact: each of the ${factA.details.length} detail lines carries its own citation list, naming the documents its citation text names`);
      // A code's deadline, written statement and rate count each carry their own list, and the
      // reinitiation Rule, which produced no published line, is described rather than pinned to one.
      const r10p = restA.entries.find(e => e.id === "R10");
      ok(r10p.facts.return_windows.every((w, i) => provA.claims[`${r10p.uid}#deadline.${i}`] != null)
        && provA.claims[`${r10p.uid}#wsud`] != null && r10p.facts.counts_toward.every(k => provA.claims[`${r10p.uid}#counts.${k}`] != null)
        && (provA.governed_by[r10p.uid] || []).length === 1 && provA.rules[provA.governed_by[r10p.uid][0].rule].statement.includes("new authorization")
        && !r10p.facts.return_windows.some((w, i) => provA.governed_by[r10p.uid].some(g => g.ref === provA.claims[`${r10p.uid}#deadline.${i}`])),
        "PS-8 Core reason code: every deadline row, the written statement row and each rate count carry their own citation list, and the one Rule that produced no published line is described on its own rather than pinned to a line it did not write");
      const coreLine = A.out("llms.txt").split("\n").filter(l => l.startsWith("- [core.json]"));
      ok(coreLine.length === 1 && coreLine[0].includes(`for ${RAIL}.`), "llms.txt: one core.json paragraph, naming the Core rail");
      const cj = JSON.parse(A.out("core.json"));
      const rec = u => cj.records.find(r => r.uid === u);
      const r10 = rec(U("R10"));
      const win = r10.relations.find(l => l.type === "governed_by" && l.to.includes("rule.window-"));
      ok(win.status === "corroborated" && r10.relations.find(l => l.type === "concerns").status === "draft" && r10.relations.filter(l => l.type === "see_also").every(l => l.status === "draft"),
        "relation tier: R10's window link (evidence among its checked sources) reads corroborated; its concerns and see_also links read draft");
      const w60 = rec(win.to);
      ok(w60.used_by.filter(l => l.type === "governed_by").map(l => l.from).join(" ") === ["R05", "R07", "R10", "R11"].map(U).join(" "), `used_by: the 60 day window lists the four codes it governs (${w60.used_by.map(l => l.from.split(":")[1]).join(", ")})`);
      // Every class the schema holds has at least one fixture record, so a class added there
      // without a fixture fails here rather than going untested.
      const have = new Set(cj.records.map(r => r.class || r.kind));
      const missingCls = [...Object.keys(CORE.classes), "rail-fact"].filter(c => !have.has(c));
      ok(!missingCls.length && cj.records.every(r => Array.isArray(r.used_by)),
        `core.json: one or more records of all ${Object.keys(CORE.classes).length} classes plus the rail fact view, each with used_by${missingCls.length ? `; no fixture record of ${missingCls.join(", ")}` : ""}`);
      ok(rec(U("rule.fixture-return-1")).relations[0].status === "draft" && rec(U("R10")).effective_status === "corroborated" && rec(U("R10")).source_class === ra.source_class, "core.json: per record effective_status and source_class agree with corpus.json");
    }

    // 2. Staleness: a date never fails the build; a secondary check over 24 months old reads as draft.
    const S = clone(F);
    const k11 = S[P.code("R11")].currency.corroboration[0];
    S[P.core("src.fixture-stale")] = { ...clone(S[P.core(k11.source.split(":")[1])]), uid: U("src.fixture-stale"), id: "src.fixture-stale", source_class: "secondary" };
    k11.source = U("src.fixture-stale"); k11.checked_on = "2021-01-04";
    for (const l of S[P.code("R11")].relations) if (l.evidence) l.evidence = [{ source: U("src.fixture-stale") }];
    const St = run(S);
    const sj = St.code === 0 ? JSON.parse(St.out("corpus.json")).entries.find(e => e.id === "R11") : null;
    const sl = St.code === 0 ? JSON.parse(St.out("core.json")).records.find(r => r.uid === U("R11")).relations.find(l => l.evidence) : null;
    ok(St.code === 0 && /stale: 1 entry/.test(St.text) && sj.effective_status === "draft" && sj.currency.status === "corroborated" && sl.status === "corroborated" && sl.effective_status === "draft" && /2021-01-04/.test(sl.effective_status_reason),
      `staleness: R11 checked 2021-01-04 against a secondary source builds, reads as draft in corpus.json and on its window link in core.json, stored status kept`);
    // Decision (b): a stale record keeps its pre-rules label in the data (it is a fact about the check
    // dates), while its status reads draft; the label never moves a status in either direction.
    ok(St.code === 0 && sj.pre_rules_check === true && sj.effective_status === "draft" && sj.currency.status === "corroborated",
      "pre-rules: a stale check from 2021 still carries pre_rules_check true in corpus.json, and the label moves no status");

    // Decision (b): pre_rules_check, end to end on the fixture. Every fixture code is corroborated on
    // checks from 2026-09, so R10 reads true; its check re-read on the cutoff day (what corroborate.mjs
    // --replace writes) clears it in corpus.json, core.json and its record file, the build line counts
    // one fewer, and nothing else moves.
    {
      const X = clone(F), Y = clone(F);
      const yk = Y[P.code("R10")].currency.corroboration;
      Object.assign(yk.at(-1), { checked_on: PRE_RULES_CUTOFF, notes: "Self-test: re-read on the day the source rules took effect." });
      const Rx = run(X), Ry = run(Y);
      const ent = R => JSON.parse(R.out("corpus.json")).entries.find(e => e.id === "R10");
      const cor = R => JSON.parse(R.out("core.json")).records.find(r => r.uid === U("R10"));
      const fil = R => JSON.parse(R.out(`data/records/${RAIL}/R10.json`)).record;
      const cnt = R => Number((/pre-rules: (\d+) corroborated records in the verification queue/.exec(R.text) || [])[1]);
      ok(Rx.code === 0 && Ry.code === 0, `pre-rules: both fixtures build (${Rx.code === 0 ? "" : Rx.text.trim().split("\n").slice(0, 2).join(" | ")}${Ry.code === 0 ? "" : Ry.text.trim().split("\n").slice(0, 2).join(" | ")})`);
      if (Rx.code === 0 && Ry.code === 0) {
        ok(ent(Rx).pre_rules_check === true && cor(Rx).pre_rules_check === true && fil(Rx).pre_rules_check === true && ent(Rx).currency.status === "corroborated",
          "pre-rules: R10, corroborated only on checks before the cutoff, carries pre_rules_check true in corpus.json, core.json and its record file");
        ok(ent(Ry).pre_rules_check === false && cor(Ry).pre_rules_check === false && fil(Ry).pre_rules_check === false
          && ent(Ry).currency.status === ent(Rx).currency.status && ent(Ry).effective_status === ent(Rx).effective_status && cnt(Ry) === cnt(Rx) - 1,
          `pre-rules: one fresh check dated ${PRE_RULES_CUTOFF} clears it everywhere, status and effective_status unchanged, and the build line counts one fewer (${cnt(Rx)} then ${cnt(Ry)})`);
        const cj = JSON.parse(Rx.out("core.json")).records;
        ok(cj.some(r => r.currency && typeof r.currency === "object" && !(r.currency.corroboration || []).length && r.pre_rules_check === null)
          && cj.filter(r => r.currency && typeof r.currency === "object").every(r => "pre_rules_check" in r),
          "pre-rules: every Core record with a currency block carries the field, and one nothing has checked carries null");
      }
    }

    // The allowance between slices A and B is gone: Core codes with every fact still in today's
    // shape are refused, not published.
    const T = clone(F);
    T[P.fact] = legacyFact;
    const Tr = run(T);
    const trLine = Tr.text.split("\n").find(l => l.includes("never a mix"));
    ok(Tr.code === 1 && !!trLine, `refused: Core codes with every fact still in today's shape${trLine ? ` (${trLine.trim()})` : `; got exit ${Tr.code}`}`);

    // A timing Rule with no duration to type publishes its statement as the deadline, and a
    // governed_by link whose note opens with [Unverified] marks the published deadline.
    const W = clone(F);
    W[P.core("rule.fixture-untyped-window")] = make("rule.fixture-untyped-window", "Rule", "Self-test untyped window", { statement: "Fixture timing, set by agreement", rests_on: "rule", facet: "return", relations: [{ type: "part_of", to: exc("return") }, { type: "binds", to: role("RDFI") }] });
    const w29 = W[P.code("R29")].relations.find(l => l.type === "governed_by" && l.to.includes("rule.window-"));
    Object.assign(w29, { to: U("rule.fixture-untyped-window"), note: "[Unverified] Self-test fixture." });
    const Wr = run(W);
    const d29 = Wr.code === 0 ? JSON.parse(Wr.out("corpus.json")).entries.find(e => e.id === "R29").facts.return_windows : null;
    ok(Wr.code === 0 && d29.length === 1 && d29[0].deadline === "Fixture timing, set by agreement [Unverified]" && d29[0].by === "RDFI" && d29[0].action === "return", `projection: an untyped timing Rule publishes its statement, and an [Unverified] link note marks the deadline (${JSON.stringify(d29)})`);

    // OC-5: a graded competency bank is checked and counted, and publishes nothing. The summary
    // below is worked by hand from the three grades, so the build's own arithmetic is under test.
    const C = "competency/us-ach.json";
    const fq = (id, cluster, asker, coverage, answered_by, more = {}) => ({ id, question: "Self-test fixture question?", cluster, asker, rail: RAIL, classes: ["Rule"], coverage,
      answer: coverage === "no" ? null : "Self-test fixture answer.", answered_by, gap: coverage === "yes" ? null : "Self-test fixture gap.", rests_on_draft: coverage === "partial", graded_on: DATE, ...more });
    const tl = (questions, yes, partial, no, coverage_percent) => ({ questions, yes, partial, no, coverage_percent });
    const byClass = counts => Object.fromEntries(Object.keys(CORE.classes).map(c => [c, counts[c] || 0]));
    const bank = {
      rail: RAIL, clusters: [{ id: "c1" }, { id: "c2" }],
      questions: [fq("q1", "c1", ["developer"], "yes", [U("R11")]), fq("q2", "c1", ["developer", "risk"], "partial", [wsud]), fq("q3", "c2", ["risk"], "no", [])],
      coverage_summary: {
        graded_on: DATE, ...tl(3, 1, 1, 1, 50), rests_on_draft: 1,
        by_cluster: { c1: tl(2, 1, 1, 0, 75), c2: tl(1, 0, 0, 1, 0) },
        by_asker: { developer: tl(2, 1, 1, 0, 75), risk: tl(2, 0, 1, 1, 25) },
        // Read from the schema's class list, so a class added to Orca Core needs no edit here and
        // a class with no records in the fixture counts zero, which is what a new class looks like.
        by_class: {
          direct: byClass({ ReasonCode: 1, Rule: 1 }),
          via_links: byClass({ Role: 1, Exception: 1, ReasonCode: 1, Rule: 2, RuleSource: 1 }),
        },
      },
    };
    const Q = run({ ...F, [C]: bank });
    const qLine = Q.text.split("\n").find(l => l.startsWith("competency us-ach:"));
    ok(Q.code === 0 && qLine === "competency us-ach: 3 questions, 1 yes, 1 partial, 1 no, coverage 50%; 1 answers rest on draft records",
      `competency: a graded bank builds and prints its coverage line (${qLine || Q.text.trim().split("\n").slice(0, 2).join(" | ")})`);
    // A bank changes nothing an agent reads and nothing on a rail page. Since PS-7 it does change
    // the rail index, which is where the bank's coverage is now published, and only there.
    if (Q.code === 0 && A.code === 0) {
      ok(["corpus.json", "core.json", "llms.txt", `${RAIL}/index.html`].every(f => Q.out(f) === A.out(f)), "competency: corpus.json, core.json, llms.txt and the rail page are byte-identical with and without the bank");
      const withBank = dashOf(Q.out("index.html")), without = dashOf(A.out("index.html"));
      ok(Q.out("index.html") !== A.out("index.html") && Q.out("index.html").replace(withBank, without) === A.out("index.html"),
        "competency: the bank changes dist/index.html inside the PS-7 dashboard and nowhere else");
      ok(/Competency <b>us-ach<\/b>: 3 practitioner questions, 1 answered in full, 1 in part, 1 not at all, coverage 50%, 1 answers resting on draft records/.test(withBank) && /No rail has a graded question bank/.test(without),
        "competency: the dashboard publishes the bank's own counts, and says so plainly when no bank exists");
    }
    const Qs = run({ ...S, [C]: bank });
    ok(Qs.code === 0 && /1 grade out of date since 2026-09-19, regrade: q1$/m.test(Qs.text), `competency: a yes whose record has since gone stale builds and is named for regrading (${Qs.text.split("\n").find(l => l.startsWith("competency")) || Qs.text.trim().split("\n")[0]})`);
    const brokenBank = [
      ["an answered_by uid that resolves to nothing", b => { b.questions[0].answered_by = [U("R99")]; }, "answered_by us-ach:R99 names no record"],
      ["a stored summary that disagrees with the grades", b => { b.coverage_summary.yes = 2; }, "coverage_summary disagrees with the per-question grades at coverage_summary.yes"],
      ["a class count that disagrees with the grades", b => { b.coverage_summary.by_class.direct.Role = 1; }, "at coverage_summary.by_class.direct.Role"],
      ["a yes resting on draft records", b => { b.questions[0].rests_on_draft = true; }, "coverage yes cannot rest on draft records"],
      ["a no that names records", b => { b.questions[2].answered_by = [U("R10")]; }, "coverage no, yet answered_by names records"],
      ["a partial with no gap", b => { b.questions[1].gap = null; }, "needs a one line gap"],
      ["a yes with no answer", b => { b.questions[0].answer = ""; }, "needs the answer"],
      ["a coverage value outside yes, partial, no", b => { b.questions[0].coverage = "mostly"; }, "is not one of yes, partial, no"],
      ["a bank graded only in part", b => { delete b.questions[2].coverage; }, "2 of 3 questions are graded"],
      ["an em dash in an answer", b => { b.questions[0].answer = "Self-test — fixture."; }, "competency/us-ach.json: contains an em dash"],
    ];
    for (const [label, mutate, expect] of brokenBank) {
      const b = clone(bank);
      mutate(b);
      const res = run({ ...F, [C]: b });
      const line = res.text.split("\n").find(l => l.includes(expect));
      ok(res.code === 1 && !!line, `refused: competency, ${label}${line ? ` (${line.trim()})` : `; expected "${expect}", got exit ${res.code}: ${res.text.trim().split("\n").slice(0, 3).join(" | ")}`}`);
    }
    const Qx = run({ ...F, "competency/rtp.json": { ...clone(bank), rail: "rtp" } });
    ok(Qx.code === 1 && /competency\/rtp\.json: rtp is not a rail in corpus\//.test(Qx.text), "refused: competency, a bank for a rail that is not in corpus/");

    // OC-6: the source-conflict register is checked and counted, and published as dist/conflicts.json.
    const K = "corpus/conflicts.json";
    const fixSrc = Object.values(F).find(r => r && r.class === "RuleSource");
    const side = (position, source) => ({ position, sources: [{ ...source, section: "Self-test section", read_on: DATE, read_by: "self-test" }] });
    const guide = { url: "https://selftest.invalid/guide", title: "Self-test guide", class: "secondary" };
    const reg = {
      about: "Self-test fixture register.",
      conflicts: [
        { id: "fixture-resolved", question: "Does the fixture code count toward the fixture rate?", records: [U("R11")], sides: [side("It counts.", { source: fixSrc.uid }), side("It does not count.", guide)],
          status: "resolved", resolution: { finding: "The authority text says it counts.", sources: [{ url: "https://selftest.invalid/authority", title: "Self-test authority page", class: "public_primary", section: "Self-test section", read_on: DATE, read_by: "self-test" }], on: DATE }, open: null, logged_on: DATE, logged_by: "self-test" },
        { id: "fixture-open", question: "Which fixture deadline applies?", records: [U("R10"), U("R11")], sides: [side("One day.", guide), side("Two days.", { url: "https://selftest.invalid/other", title: "Self-test other guide", class: "secondary" })],
          status: "unresolved", resolution: null, open: "The fixture authority's own text would settle it.", logged_on: DATE, logged_by: "self-test" },
      ],
    };
    const Kr = run({ ...F, [K]: reg });
    const kLine = Kr.text.split("\n").find(l => l.startsWith("conflicts:"));
    ok(Kr.code === 0 && kLine === "conflicts: 2 logged, 1 resolved, 1 unresolved, 0 superseded; 2 records affected", `conflicts: a register builds and prints its line (${kLine || Kr.text.trim().split("\n").slice(0, 2).join(" | ")})`);
    if (Kr.code === 0 && A.code === 0) {
      ok(["corpus.json", "core.json"].every(f => Kr.out(f) === A.out(f)), "conflicts: corpus.json and core.json are byte-identical with and without the register");
      // PS-8: the register is the only thing the corpus knows about a source being overtaken or
      // disputed, so a rail page now carries the entries that name its own records. Nothing else
      // on the page moves, and a corpus with no register carries none.
      const { conflicts: kc, ...kRest } = pageData(Kr.out(`${RAIL}/index.html`));
      const dK = diffPaths(kRest, pageData(A.out(`${RAIL}/index.html`)));
      ok(!dK.length && shell(Kr.out(`${RAIL}/index.html`)) === shell(A.out(`${RAIL}/index.html`)) && !pageData(A.out(`${RAIL}/index.html`)).conflicts,
        `PS-8: the register changes the rail page only by adding its own entries${dK.length ? `; also differs at ${dK.slice(0, 5).join(", ")}` : ""}`);
      ok(kc && Object.keys(kc).sort().join(" ") === `${U("R10")} ${U("R11")}` && kc[U("R11")].length === 2 && kc[U("R10")].length === 1
        && kc[U("R10")][0].status === "unresolved" && kc[U("R11")].some(x => x.status === "resolved") && kc[U("R11")].some(x => x.status === "unresolved"),
        "PS-8: each record carries the register entries that name it, with the register's own status (R11 in 2, R10 in 1)");
      const withReg = dashOf(Kr.out("index.html")), without = dashOf(A.out("index.html"));
      ok(Kr.out("index.html").replace(withReg, without) === A.out("index.html") && /Source conflicts: <b>2<\/b> logged, 1 unresolved, 1 resolved, 0 superseded, touching 2 records/.test(withReg) && /no register is published/.test(without),
        "conflicts: the register changes dist/index.html only inside the PS-7 dashboard, which publishes its counts");
      const kl = Kr.out("llms.txt").split("\n").filter(l => l.startsWith("- [conflicts.json]"));
      ok(kl.length === 1 && Kr.out("llms.txt").replace(kl[0] + "\n", "") === A.out("llms.txt") && kl[0].includes("2 places") && kl[0].includes("1 resolved, 1 unresolved, 0 superseded"), "conflicts: llms.txt identical apart from the one conflicts.json paragraph, with the register's counts");
      ok(A.out("conflicts.json") === null, "conflicts: a corpus with no register writes no dist/conflicts.json");
      const kj = JSON.parse(Kr.out("conflicts.json"));
      const ents = new Map(JSON.parse(Kr.out("corpus.json")).entries.map(e => [e.uid, e]));
      ok(kj.corpus === "orca-conflicts" && kj.built === DATE && JSON.stringify(kj.counts) === JSON.stringify({ logged: 2, resolved: 1, unresolved: 1, superseded: 0, records_affected: 2 }), "conflicts.json: corpus name, built date and counts");
      ok(JSON.stringify(kj.conflicts.map(({ affects, ...c }) => c)) === JSON.stringify(reg.conflicts), "conflicts.json: every conflict as stored, field for field");
      const af = kj.conflicts.find(c => c.id === "fixture-open").affects;
      ok(af.length === 2 && af.every(a => { const e = ents.get(a.uid); return e && a.rail === RAIL && a.rail_name === e.rail_name && a.name === e.name && a.kind === "reason-code" && a.effective_status === e.effective_status; }), "conflicts.json: affects expands each record uid with rail, rail_name, kind, name and effective_status from corpus.json");
      ok(Object.keys(kj.rule_sources).join() === fixSrc.uid && kj.rule_sources[fixSrc.uid].url === fixSrc.url && kj.rule_sources[fixSrc.uid].source_class === fixSrc.source_class, "conflicts.json: rule_sources describes every RuleSource uid a source cites, and only those");
    }
    const brokenReg = [
      ["a record uid that resolves to nothing", g => { g.conflicts[0].records = [U("R99")]; }, "records us-ach:R99 names no record"],
      ["a RuleSource uid that resolves to nothing", g => { g.conflicts[0].sides[0].sources[0].source = U("src.missing"); }, "source us-ach:src.missing names no record"],
      ["a source uid that is not a RuleSource", g => { g.conflicts[0].sides[0].sources[0].source = U("R10"); }, "source us-ach:R10 is a ReasonCode, not a RuleSource"],
      ["a URL a RuleSource already holds", g => { g.conflicts[1].sides[0].sources[0] = { url: fixSrc.url, title: "Same", class: fixSrc.source_class, section: "s", read_on: DATE, read_by: "self-test" }; }, `cite it by that uid`],
      ["a source cited unread", g => { delete g.conflicts[1].sides[0].sources[0].read_on; }, "nothing is cited unread"],
      ["a resolution resting on secondary sources only", g => { g.conflicts[0].resolution.sources = [{ ...guide, section: "s", read_on: DATE, read_by: "self-test" }]; }, "resolution rests on secondary sources only"],
      ["an unresolved conflict with nothing saying what would settle it", g => { g.conflicts[1].open = null; }, "open (what would settle it): must be non-empty text"],
      ["a resolved conflict with no resolution", g => { g.conflicts[0].resolution = null; }, "resolved needs a resolution"],
      ["a status outside resolved, unresolved, superseded", g => { g.conflicts[0].status = "settled"; }, "is not one of resolved, unresolved, superseded"],
      ["a conflict with one side", g => { g.conflicts[0].sides.pop(); }, "a conflict has at least two sides"],
      ["quotation marks in a position", g => { g.conflicts[0].sides[1].position = "It says “no”."; }, "quotes its source"],
      ["an id used twice", g => { g.conflicts[1].id = "fixture-resolved"; }, "id is used twice"],
      ["an em dash", g => { g.conflicts[0].question = "Counts — or not?"; }, "corpus/conflicts.json: contains an em dash"],
    ];
    for (const [label, mutate, expect] of brokenReg) {
      const g = clone(reg);
      mutate(g);
      const res = run({ ...F, [K]: g });
      const line = res.text.split("\n").find(l => l.includes(expect));
      ok(res.code === 1 && !!line, `refused: conflicts, ${label}${line ? ` (${line.trim()})` : `; expected "${expect}", got exit ${res.code}: ${res.text.trim().split("\n").slice(0, 3).join(" | ")}`}`);
    }

    // OC-9: the ISO 20022 crosswalk is checked against the code lists of its recorded edition,
    // counted, and publishes nothing.
    const X = "corpus/iso20022-crosswalk.json";
    const SR = "ExternalStatusReason1Code", LI = "ExternalLocalInstrument1Code";
    const xs = (source, section = "Self-test section") => [{ source, section }];
    const xw = {
      about: "Self-test fixture crosswalk.", quality: "draft",
      code_sets: { edition: "2Q2026", source: "fixture-iso", file: "fixture.json", sha256_of_zip: "0".repeat(64), note: "Self-test fixture codes.", sets: { [SR]: ["AG01", "AG07", "DS02", "NARR"], [LI]: ["WEB"] } },
      sources: [
        { id: "fixture-iso", url: "https://selftest.invalid/iso", title: "Self-test ISO list", class: "authoritative_primary", read_on: DATE, read_by: "self-test" },
        { id: "fixture-guide", url: "https://selftest.invalid/mapping-guide", title: "Self-test mapping guide", class: "public_primary", read_on: DATE, read_by: "self-test" },
      ],
      // The class list is the schema's, so a class added to Orca Core is mapped here without an
      // edit and the fixture proves the build still wants a row for every one of them.
      classes: Object.keys(CORE.classes).map(c => c === "Rule" ? { class: c, relation: "none", iso: [], sources: [], note: "Self-test gap." } : { class: c, relation: "related", iso: [{ code_set: SR }], sources: xs("fixture-iso"), note: "Self-test fixture." }),
      records: [
        { orca: U("R10"), relation: "related", iso: [{ code_set: SR, code: "AG01" }], sources: xs("fixture-guide"), note: "Self-test pairing from the guide." },
        { orca: U("R11"), relation: "none", iso: [{ code_set: SR, code: "NARR" }], sources: xs("fixture-guide"), note: "Self-test gap with the narrative fallback." },
        { orca: U("txn.web"), relation: "exact", iso: [{ code_set: LI, code: "WEB" }], sources: xs("fixture-iso"), note: "Self-test local instrument." },
        { orca: U("role.rdfi"), relation: "related", iso: [{ message: "pain.001", element: "CreditorAgent" }], sources: xs(fixSrc.uid), note: "Self-test party role, citing a RuleSource by uid." },
      ],
    };
    const Xr = run({ ...F, [X]: xw });
    const xLine = Xr.text.split("\n").find(l => l.startsWith("iso20022 crosswalk"));
    const nCls = Object.keys(CORE.classes).length;
    const xExpect = `iso20022 crosswalk (draft, code sets 2Q2026): ${nCls} of ${nCls} classes; 4 records, 1 exact, 0 broader, 0 narrower, 2 related, 1 none; us-ach codes 2 of 6 listed, 1 mapped (0 exact), 1 answered as no ISO counterpart, 4 not yet examined`;
    ok(Xr.code === 0 && xLine === xExpect, `crosswalk: a crosswalk builds and prints its line (${xLine || Xr.text.trim().split("\n").slice(0, 2).join(" | ")})`);
    if (Xr.code === 0 && A.code === 0) ok(["corpus.json", "core.json", "llms.txt", "index.html", `${RAIL}/index.html`].every(f => Xr.out(f) === A.out(f)), "crosswalk: corpus.json, core.json, llms.txt and the pages are byte-identical with and without the crosswalk");
    const brokenXw = [
      ["an Orca uid that resolves to nothing", x => { x.records[0].orca = U("R99"); }, "orca \"us-ach:R99\" names no record"],
      ["an ISO code not in the recorded edition", x => { x.records[0].iso[0].code = "AM04"; }, "AM04 is not in ExternalStatusReason1Code (edition 2Q2026)"],
      ["a code set the file does not record", x => { x.records[0].iso[0].code_set = "ExternalReturnReason1Code"; }, "code set ExternalReturnReason1Code is not among code_sets.sets"],
      ["a gap that holds an ISO target", x => { x.records[1].iso = [{ code_set: SR, code: "AG07" }]; }, "relation none holds no ISO target but the narrative fallback NARR"],
      ["a mapping whose only target is NARR", x => { x.records[0].iso = [{ code_set: SR, code: "NARR" }]; }, "needs an ISO target other than NARR"],
      ["a relation outside the five", x => { x.records[0].relation = "close"; }, "is not one of exact, broader, narrower, related, none"],
      ["an Orca Core class left out", x => { x.classes = x.classes.filter(c => c.class !== "Mandate"); }, "classes leaves out Mandate"],
      ["a source cited unread", x => { delete x.sources[1].read_on; }, "nothing is cited unread"],
      ["a source id that names nothing", x => { x.records[0].sources[0].source = "fixture-missing"; }, "source \"fixture-missing\" names no entry in sources"],
      ["a code pairing on the ISO list alone without [Inference]", x => { x.records[0].sources = xs("fixture-iso"); }, "mark the note [Inference]"],
      ["a message that is not an ISO identifier", x => { x.records[3].iso[0].message = "pacs4"; }, "is not an ISO 20022 message identifier"],
      ["a record mapped twice", x => { x.records.push(clone(x.records[0])); }, "mapped twice"],
      ["quality other than draft", x => { x.quality = "corroborated"; }, "quality must be draft"],
      ["quotation marks in a note", x => { x.records[0].note = "ISO says “forbidden”."; }, "quotes its source"],
      ["an em dash", x => { x.records[0].note = "Close — but not exact."; }, "corpus/iso20022-crosswalk.json: contains an em dash"],
    ];
    for (const [label, mutate, expect] of brokenXw) {
      const x = clone(xw);
      mutate(x);
      const res = run({ ...F, [X]: x });
      const line = res.text.split("\n").find(l => l.includes(expect));
      ok(res.code === 1 && !!line, `refused: crosswalk, ${label}${line ? ` (${line.trim()})` : `; expected "${expect}", got exit ${res.code}: ${res.text.trim().split("\n").slice(0, 3).join(" | ")}`}`);
    }

    // 3. Every Core build check refuses a broken copy.
    // Decision 10: R10 marked primary_not_public with two checks on two hosts. Given the same
    // family on both RuleSources the two count as one source; given different families they do
    // not, and the build is happy. The two calls below are the same fixture read both ways.
    const famSources = (S, famA, famB) => {
      const k0 = S[P.code("R10")].currency.corroboration[0];
      const first = S[P.core(k0.source.split(":")[1])];
      first.family = famA;
      S[P.core("src.fixture-second-list")] = { ...clone(first), uid: U("src.fixture-second-list"), id: "src.fixture-second-list", name: "Self-test second list", url: "https://second.invalid/copy", family: famB };
      S[P.code("R10")].currency.corroboration.push({ source: U("src.fixture-second-list"), checked_on: DATE, checked_by: "self-test", notes: "Self-test fixture: the same list on another host." });
      S[P.code("R10")].currency.primary_not_public = true;
      S[P.code("R10")].basis = { ...S[P.code("R10")].basis, confidence: "medium" };
    };
    const broken = [
      ["schema: a Rule without its statement", S => { delete S[P.core("rule.written-statement-of-unauthorized-debit")].statement; }, "missing statement"],
      ["schema: a parameter that fits neither allowed shape", S => { S[P.core("rule.window-60-calendar-days")].parameters.time_window = { count: 60, text: "60" }; }, "fits none of the allowed shapes"],
      ["schema: effective_to that is not ISO", S => { S[P.core("rule.fixture-entry-limit")].currency.effective_to = "Sept 2027"; }, "effective_to: \"Sept 2027\" does not match"],
      ["schema: a class that does not belong in core/", S => { S[P.core("mandate.odd")] = { ...clone(S[P.core("mandate.consumer-debit-authorization")]), uid: U("mandate.odd"), id: "mandate.odd", class: "Rail" }; }, "does not belong in core/"],
      ["uid: must be <rail>:<id>", S => { S[P.core("rule.written-statement-of-unauthorized-debit")].uid = U("rule.other"); }, "must be us-ach:rule.written-statement-of-unauthorized-debit"],
      ["uid: used twice", S => { S[P.core("rule.duplicate")] = clone(S[P.core("rule.written-statement-of-unauthorized-debit")]); }, "is already used by"],
      ["rail: a Core rail's id is rail.<rail>", S => { S[P.meta].id = "rail.other"; }, "a Core rail has id rail.us-ach"],
      ["one form: a code in today's shape inside a Core rail", S => { S[P.code("R01")] = today.codes.get("R01"); }, "never a mix"],
      ["one form: a fact in today's shape beside a Core fact", S => { S[`corpus/${RAIL}/profile/finality.json`] = { ...today.facts.get("finality"), related: [] }; }, "never a mix"],
      ["relation type not in the table", S => { S[P.code("R10")].relations.push({ type: "caused_by", to: U("R11") }); }, "is not in the Core relation table"],
      ["relation type from a class the table does not allow", S => { S[P.code("R10")].relations.push({ type: "binds", to: U("role.rdfi") }); }, "binds is not allowed from a ReasonCode"],
      ["relation target of the wrong class", S => { S[P.code("R10")].relations.push({ type: "governed_by", to: U("role.rdfi") }); }, "must point at a Rule, and us-ach:role.rdfi is a Role"],
      ["relation that resolves to nothing", S => { S[P.code("R10")].relations.push({ type: "see_also", to: U("rule.missing") }); }, "us-ach:rule.missing names no record"],
      ["evidence that is not a RuleSource", S => { S[P.code("R10")].relations.find(l => l.evidence).evidence = [{ source: U("role.rdfi") }]; }, "source us-ach:role.rdfi is a Role, not a RuleSource"],
      ["section on a link that is not sourced_from", S => { S[P.code("R10")].relations[0].section = "fixture"; }, "section belongs on a sourced_from link"],
      ["corroboration naming no RuleSource", S => { S[P.code("R10")].currency.corroboration[0].source = U("src.missing"); }, "source us-ach:src.missing names no record"],
      ["a fact's rule that is not a Rule", S => { S[P.fact].rules[0] = U("role.rdfi"); }, "rule us-ach:role.rdfi is a Role, not a Rule"],
      ["a fact's Rule with no citation", S => { S[P.core("rule.fixture-return-1")].relations = []; }, "has no sourced_from link"],
      ["transaction type in an eligibility that is not a TransactionType", S => { S[P.core("rule.fixture-entry-limit")].parameters.eligibility.excludes = [U("role.rdfi")]; }, "is a Role, not a TransactionType"],
      ["em dash in a Rule", S => { S[P.core("rule.written-statement-of-unauthorized-debit")].statement += " \u2014 fixture"; }, "contains an em dash"],
      ["banned phrase in a Rule", S => { S[P.core("rule.written-statement-of-unauthorized-debit")].statement = "As noted above, fixture."; }, "out-of-record phrase \"as noted above\""],
      ["quotation marks in a corroboration note", S => { S[P.code("R10")].currency.corroboration[0].notes = "Says \"fixture\"."; }, "corroboration[0].notes: quotes its source"],
      ["quotation marks in a relation note", S => { S[P.code("R10")].relations[0].note = "Says \u201cfixture\u201d."; }, "relations[0].note: quotes its source"],
      ["computed tier: a relation carrying a hand-written status", S => { S[P.code("R10")].relations[0].status = "corroborated"; }, "unknown key status"],
      ["primary_not_public with one source", S => { S[P.code("R10")].currency.primary_not_public = true; }, "needs at least 2 sources"],
      ["limits facet on a Rule without an ISO effective_since", S => { S[P.core("rule.fixture-entry-limit")].currency.effective_since = "Long-standing"; }, "the limits facet needs an ISO effective_since"],
      ["decision-points facet on a Rule at high confidence", S => { Object.assign(S[P.core("rule.fixture-deadlines")], { facet: "decision-points", basis: { sources: "Self-test fixture.", confidence: "high" } }); }, "caps at medium confidence"],
      // D4 (the maintainer, 2026-09-26): a draft at confidence high is refused unless a Core class the
      // relation table lets cite a source is sourced_from an authoritative_primary RuleSource and
      // its own basis.sources names the section it read. The WSUD rule is sourced_from a
      // public_primary source, so high never clears the bar there; a ReasonCode carries no
      // sourced_from of its own at all, so it never clears the bar regardless of what it cites.
      ["D4: a draft Rule at confidence high sourced from a public_primary RuleSource", S => { S[P.core("rule.written-statement-of-unauthorized-debit")].basis = { sources: "Self-test fixture, section 2.1.", confidence: "high" }; }, "us-ach:rule.written-statement-of-unauthorized-debit is a draft at confidence high; set it to medium"],
      ["D4: a draft ReasonCode at confidence high never qualifies for the Core exception", S => { S[P.code("R10")].basis = { sources: "Self-test fixture, section 3.2.", confidence: "high" }; S[P.code("R10")].currency.status = "draft"; }, "us-ach:R10 is a draft at confidence high; set it to medium"],
      // the maintainer, 2026-09-28: a RuleSource's confidence is not a claim resting on a source, it is
      // Orca's confidence in what document this is, so it is exempt outright when its own
      // source_class is authoritative_primary and refused like any other draft otherwise. oldSrc
      // is a secondary RuleSource in this fixture.
      ["D4: a secondary RuleSource at confidence high is refused", S => { S[P.core(oldSrc.split(":")[1])].basis = { sources: "Self-test fixture.", confidence: "high" }; }, `${oldSrc} is a draft at confidence high; set it to medium`],
      // D4 tightened (F1, the maintainer, 2026-09-28): a mention of "the Rules" and a year is not a pinpoint, even on a
      // Rule sourced_from an authoritative_primary RuleSource (rule.unauthorized-return-rate-threshold).
      ["D4: a draft Rule at confidence high whose basis names the rules and a year, not a section", S => { S[P.core("rule.unauthorized-return-rate-threshold")].basis = { sources: "Self-test fixture, Operating Rules, 2024 edition, read 2026-09-19.", confidence: "high" }; }, "us-ach:rule.unauthorized-return-rate-threshold is a draft at confidence high; set it to medium"],
      // F1 (architecture review): the carry caveat rests on one pattern (CARRIED_NOTE). The build refuses
      // when it matches no Core corroboration note, and when a projected entry, which the caveat is not
      // yet carried to, holds a carried note.
      ["F1 carry: a migration note reworded so the carried-over pattern matches nothing", S => { S[P.core("rule.fixture-no-reinitiation")].currency.corroboration[0].notes = "Migrated from the earlier record, whose check confirmed this line."; }, "the carried-over pattern"],
      ["F1 carry: a projected reason code holding a migration-carried corroboration", S => { S[P.code("R10")].currency.corroboration[0].notes = "Carried over by the 2026-09 Orca Core migration from us-ach:R10, whose check confirmed this."; }, "us-ach:R10: a projected entry carries a migration-carried corroboration"],
      ["rates: a code list kept by hand", S => { S[P.meta].rates.unauthorized.codes = ["R10"]; }, "is derived from counts_toward links"],
      ["rates: a threshold Rule that resolves to nothing", S => { S[P.meta].rates.unauthorized.rule = U("rule.nope"); }, "rates.unauthorized.rule: rule us-ach:rule.nope names no record"],
      ["counts_toward a Rule no rates entry names", S => { S[P.code("R10")].relations.push({ type: "counts_toward", to: deadlines }); }, "no meta.rates entry names that Rule"],
      ["projection: a code with no window Rule cannot fill today's return_windows", S => { S[P.code("R10")].relations = S[P.code("R10")].relations.filter(l => !(l.type === "governed_by" && l.to.includes("rule.window-"))); }, "(projected).facts.return_windows: needs at least 1 item"],
      // Orca Core v1: one refusal per rule the schema commit adds.
      ["v1: a defers_to link that names no facet", S => { S[P.code("R10")].relations.push({ type: "defers_to", to: U("return"), facet: "nothing" }); }, "names the facet it defers on"],
      ["v1: a defers_to link inside one rail", S => { S[P.code("R10")].relations.push({ type: "defers_to", to: U("return"), facet: "return" }); }, "defers_to points inside us-ach"],
      ["envelope: condition on a link outside follows and governed_by", S => { S[P.code("R10")].relations[0].condition = "Self-test fixture."; }, "condition belongs on a follows or governed_by link"],
      ["v1: facet on a link that is not defers_to", S => { S[P.code("R10")].relations[0].facet = "return"; }, "facet belongs on a defers_to link"],
      ["v1: a Field whose message is not a Message", S => { S[P.core("field.fixture-trace-number")].message = U("role.rdfi"); }, "message us-ach:role.rdfi is a Role"],
      ["v1: a Field with a null position and nothing saying why", S => { S[P.core("field.fixture-individual-id")].position_note = "  "; }, "position_note says why the layout is not held"],
      ["v1: a Field position that is not a whole count", S => { S[P.core("field.fixture-trace-number")].position = 0; }, "position 0 is not a whole count from 1 up"],
      ["v1: a CodeSet value signalling something that is not a state", S => { S[P.core("codeset.fixture-transaction-codes")].values[0].signals = U("role.rdfi"); }, "values[0].signals: lifecycle state us-ach:role.rdfi is a Role"],
      ["v1: a CodeSet listing one code twice", S => { S[P.core("codeset.fixture-transaction-codes")].values[1].code = "21"; }, "repeats the code \"21\""],
      ["v1: a terminal state that precedes another", S => { S[P.core("state.returned")].relations.push({ type: "precedes", to: U("state.settled") }); }, "terminal is true, but the record precedes another state"],
      ["v1: a Calendar listing one date twice", S => { S[P.core("cal.fixture-banking-days")].holidays[1].date = "2026-11-26"; }, "holidays[1] repeats 2026-11-26"],
      ["v1: a Calendar timezone that is not an IANA name", S => { S[P.core("cal.fixture-banking-days")].timezone = "Eastern"; }, "cal.fixture-banking-days.json.timezone: \"Eastern\" does not match"],
      ["v1: an Instrument derived from itself", S => { S[P.core("instr.fixture-token")].derived_from = U("instr.fixture-token"); }, "derived_from points at itself"],
      ["v1: an Instrument derived from something that is not an Instrument", S => { S[P.core("instr.fixture-token")].derived_from = U("role.rdfi"); }, "derived_from: instrument us-ach:role.rdfi is a Role"],
      ["v1: an Instrument issued by something that is not a Role", S => { S[P.core("instr.fixture-token")].issued_by = U("txn.web"); }, "issued_by: role us-ach:txn.web is a TransactionType"],
      ["v1: a time_window actor that is not a Role", S => { S[P.core("rule.fixture-acknowledgement-clock")].parameters.time_window.actor = U("txn.web"); }, "parameters.time_window.actor: actor us-ach:txn.web is a TransactionType"],
      ["v1: a time unit the schema does not list", S => { S[P.core("rule.fixture-acknowledgement-clock")].parameters.time_window.unit = "fortnight"; }, "fits none of the allowed shapes"],
      ["v1: a fee paid by something that is not a Role", S => { S[P.core("rule.fixture-same-day-entry-fee")].parameters.fee.paid_by = U("txn.web"); }, "parameters.fee.paid_by: role us-ach:txn.web is a TransactionType"],
      ["v1: a fee paid and received by one Role", S => { const f = S[P.core("rule.fixture-same-day-entry-fee")].parameters.fee; f.received_by = f.paid_by; }, "a fee moves between two Roles"],
      ["v1: a limit kind the schema does not list", S => { S[P.core("rule.fixture-minimum-amount")].parameters.limit.kind = "ceiling"; }, "fits none of the allowed shapes"],
      ["v1: jurisdictions naming neither a country nor a region", S => { S[P.core("rule.fixture-acknowledgement-clock")].parameters.eligibility.jurisdictions = { text: "Self-test fixture." }; }, "names neither a country code nor a region"],
      ["v1: a Mandate amount range with its min above its max", S => { S[P.core("mandate.consumer-debit-authorization")].constraints.amount_range.min = 999999; }, "min 999999 above max 250000"],
      ["v1: a Mandate execution window that ends before it starts", S => { S[P.core("mandate.consumer-debit-authorization")].constraints.execution_window.to = "2025-12-31"; }, "ends 2025-12-31, before it starts 2026-01-01"],
      ["v1: a Mandate recurrence count that is not whole", S => { S[P.core("mandate.consumer-debit-authorization")].constraints.recurrence.max_occurrences = 1.5; }, "max_occurrences 1.5 is not a whole count"],
      ["v1: two sources of one family under the two-source rule", S => { famSources(S, "fixture-list", "fixture-list"); }, "are one source family (family fixture-list)"],
    ];
    for (const [label, mutate, expect] of broken) {
      const X = clone(F);
      mutate(X);
      const res = run(X);
      const line = res.text.split("\n").find(l => l.includes(expect));
      ok(res.code === 1 && !!line, `refused: ${label}${line ? ` (${line.trim()})` : `; expected "${expect}", got exit ${res.code}: ${res.text.trim().split("\n").slice(0, 3).join(" | ")}`}`);
    }

    // D4's exception: a Core Rule sourced_from an authoritative_primary RuleSource, with its own
    // basis.sources naming the section, article, paragraph, clause or rule number it read, keeps
    // confidence high while still a draft. rule.unauthorized-return-rate-threshold is sourced_from
    // rateSrc, whose source_class is authoritative_primary.
    {
      const Cite = clone(F);
      Cite[P.core("rule.unauthorized-return-rate-threshold")].basis = { sources: "Self-test fixture rate schedule, section 3.2, read 2026-09-19.", confidence: "high" };
      const cr = run(Cite);
      const kept = cr.code === 0 && JSON.parse(cr.out("core.json") || "null")?.records?.some(r => r.uid === U("rule.unauthorized-return-rate-threshold") && r.basis.confidence === "high");
      ok(kept, `D4: a Core Rule sourced_from an authoritative_primary RuleSource with a section cited keeps confidence high (${cr.code === 0 ? "builds" : cr.text.trim().split("\n").slice(0, 2).join(" | ")})`);
    }

    // D4 tightened (F1, the maintainer, 2026-09-28): the section test wants a pinpoint (a section sign, or a
    // section, article, paragraph, clause, rule, regla or chapter word followed closely by a
    // section-style number), never a bare year or a mention of the rules.
    {
      const yes = ["art. 13", "section 3.13", "Regla 25a", "\u00a723", "Reglas del SPEI 25a", "arts. 6 and 7", "Regulamento Pix art. 78-N", "art. 2 inciso XVI", "paragraph 1.1.1.5", "sections 6.4, 6.8 and 7.1.13", "chapter 15", "clause 4.2(b)",
        "Regulation 17.4", "Reg. 17.4(c)(i)", "Sec. 4", "s. 4.2", "Part III", "Part XXIV", "rule 12 months, then section 3.2"];
      const no = ["Operating Rules, 2024 edition", "Operating Rules 2024", "the rule applies", "Rules I think", "read on 2026-09-19", "Article 2024", "rule text, 3 times", "", null,
        "rule 12 months", "rules 24 months old", "rule 90 days", "rule 2 banking days", "rule 3 business days", "rule 24-hour window", "rule 1 week", "part 30 minutes", "Rule CIVIL", "the rules LLC", "the rules MIX", "Rule Civil", "part of the network", "Nacha's. 4 items", "in s. four"];
      const wrongYes = yes.filter(t => !citesSection(t)), wrongNo = no.filter(t => citesSection(t));
      ok(!wrongYes.length && !wrongNo.length, `D4 section test: art. 13, section 3.13, Regla 25a and \u00a723 are pinpoints; "Operating Rules, 2024 edition" and a bare year are not${wrongYes.length ? `; refused wrongly: ${wrongYes.join(" | ")}` : ""}${wrongNo.length ? `; accepted wrongly: ${wrongNo.join(" | ")}` : ""}`);
    }

    // the maintainer, 2026-09-28: an authoritative_primary RuleSource's own confidence is exempt outright,
    // with no section citation needed (it is confidence in what document this is, not a claim
    // resting on one). rateSrc's source_class is authoritative_primary.
    {
      const SrcCite = clone(F);
      SrcCite[P.core(rateSrc.split(":")[1])].basis = { sources: "Self-test fixture.", confidence: "high" };
      const sr = run(SrcCite);
      const keptSrc = sr.code === 0 && JSON.parse(sr.out("core.json") || "null")?.records?.some(r => r.uid === rateSrc && r.basis.confidence === "high");
      ok(keptSrc, `D4: an authoritative_primary RuleSource keeps confidence high with no section needed (${sr.code === 0 ? "builds" : sr.text.trim().split("\n").slice(0, 2).join(" | ")})`);
    }

    // 3a2. Decision envelope (an unpublished project note, decision 7): condition is also
    // allowed on a governed_by link, so a Rule's application can name the fact it turns on without
    // the record restating it in prose. Accepted here; a link type still outside {follows,
    // governed_by} stays refused, above.
    {
      const Cond = clone(F);
      const gov = Cond[P.code("R10")].relations.find(l => l.type === "governed_by");
      gov.condition = "Self-test fixture: the account was not already closed.";
      const cr = run(Cond);
      ok(cr.code === 0, `envelope: condition on a governed_by link is accepted (${cr.code === 0 ? "builds" : cr.text.trim().split("\n").slice(0, 2).join(" | ")})`);
    }

    // 3a3. Schema decision 2026-09-26: supersedes is also allowed from a CodeSet to a CodeSet, not
    // only Rule to Rule, so a code list's successor can be linked the same way a Rule's is.
    {
      const CS = clone(F);
      CS[P.core("codeset.fixture-transaction-codes-next")] = {
        ...clone(CS[P.core("codeset.fixture-transaction-codes")]),
        uid: U("codeset.fixture-transaction-codes-next"), id: "codeset.fixture-transaction-codes-next",
        name: "Self-test transaction codes (next)",
        relations: [{ type: "supersedes", to: U("codeset.fixture-transaction-codes") }, { type: "sourced_from", to: CS[P.core("codeset.fixture-transaction-codes")].relations.find(l => l.type === "sourced_from").to, section: "fixture code list, next edition" }],
        currency: { ...CS[P.core("codeset.fixture-transaction-codes")].currency, effective_since: "2027-09-17", status: "draft" },
      };
      const csr = run(CS);
      ok(csr.code === 0, `supersedes: CodeSet to CodeSet is accepted (${csr.code === 0 ? "builds" : csr.text.trim().split("\n").slice(0, 2).join(" | ")})`);

      const CSbad = clone(F);
      CSbad[P.core("codeset.fixture-transaction-codes")].relations.push({ type: "supersedes", to: `${RAIL}:rule.fixture-entry-limit` });
      const csb = run(CSbad);
      const csbLine = csb.text.split("\n").find(l => l.includes("supersedes from a CodeSet must point at a CodeSet"));
      ok(csb.code === 1 && !!csbLine, `refused: supersedes CodeSet to Rule (${csbLine ? csbLine.trim() : `expected the CodeSet-target refusal, got exit ${csb.code}: ${csb.text.trim().split("\n").slice(0, 3).join(" | ")}`})`);
    }

    // 3b. Decision 10 read the other way: two sources of two families on two hosts are two
    // sources, so family narrows the two-source rule and never widens the refusal.
    {
      const Fam = clone(F);
      famSources(Fam, "fixture-list", "another-list");
      const fr = run(Fam);
      ok(fr.code === 0, `family: the same record with its two sources in two families builds, so family refuses only a copied list (${fr.code === 0 ? "builds" : fr.text.trim().split("\n").slice(0, 2).join(" | ")})`);
    }

    // 3c. One scheme, one home, and a deferral across rails. A second rail directory of the same
    // scheme holds one Rule that is part of the home's Exception and defers one facet to the
    // home's fact. Without the scheme declaration the structural link is refused; with it the
    // build passes and core.json carries the deferral and its inverse, facet and all.
    {
      const SIB = "us-ach-reject", SU = id => `${SIB}:${id}`;
      const sibCur = () => ({ effective_since: "Long-standing", effective_to: null, effective_note: "Self-test fixture.", source_edition: "Self-test fixture", last_verified: null, verified_by: null, status: "draft", superseded_by: null, corroboration: [] });
      const sibRec = (id, cls, name, more) => ({ uid: SU(id), id, rail: SIB, class: cls, name, relations: [], ...more, basis: { sources: "Self-test fixture.", confidence: "low" }, currency: sibCur() });
      const sibling = (opts = {}) => ({
        [`corpus/${SIB}/meta.json`]: {
          uid: SU(`rail.${SIB}`), id: `rail.${SIB}`, class: "Rail", rail: SIB, name: "Self-test sibling directory",
          governing_authority: "Self-test fixture authority",
          ...("scheme" in opts ? (opts.scheme === null ? {} : { scheme: opts.scheme }) : { scheme: U(`rail.${RAIL}`) }),
          snapshot: legacyMeta.snapshot, relations: [],
        },
        [`corpus/${SIB}/core/src.fixture-sibling.json`]: sibRec("src.fixture-sibling", "RuleSource", "Self-test sibling source", {
          summary: "Self-test fixture source held by the sibling directory.", publisher: "Self-test", url: "https://fixture.invalid/sibling",
          source_class: "secondary", kind: "fixture", edition: "fixture", access: "open", consulted_on: DATE,
        }),
        [`corpus/${SIB}/core/rule.fixture-sibling-window.json`]: sibRec("rule.fixture-sibling-window", "Rule", "Self-test sibling window", {
          statement: "Self-test fixture: the sibling directory's own rule, part of the home directory's exception.", rests_on: "rule",
          relations: [
            { type: "sourced_from", to: opts.crossSource || SU("src.fixture-sibling"), section: "fixture" },
            { type: "part_of", to: exc("return") },
            { type: "defers_to", to: U("return"), facet: "return", note: "Self-test fixture: the home directory answers this facet." },
          ],
        }),
      });
      const Dr = run({ ...F, ...sibling() });
      ok(Dr.code === 0, `scheme: a member directory that names its home links into the home and builds (${Dr.code === 0 ? Dr.text.trim().split("\n").find(l => l.includes("core:"))?.trim() : Dr.text.trim().split("\n").slice(0, 3).join(" | ")})`);
      if (Dr.code === 0) {
        const dj = JSON.parse(Dr.out("core.json"));
        const fact = dj.records.find(r => r.uid === U("return"));
        const inv = (fact.used_by || []).find(l => l.type === "defers_to");
        ok(inv && inv.from === SU("rule.fixture-sibling-window") && inv.facet === "return",
          `defers_to: core.json carries the deferral's inverse on the record deferred to, with the facet the link names (${inv ? `${inv.from} ${inv.facet}` : "no inverse"})`);
        ok(dj.version === "v1", `core.json: version reads v1 (${dj.version})`);
        // Publishing safety with a second directory in play: the home rail's own page and every
        // published record of it are what they were before the sibling existed.
        ok(Dr.out(`${RAIL}/index.html`) === A.out(`${RAIL}/index.html`) && JSON.stringify(JSON.parse(Dr.out("corpus.json")).entries.filter(e => e.rail === RAIL)) === JSON.stringify(JSON.parse(A.out("corpus.json")).entries.filter(e => e.rail === RAIL)),
          "scheme: the home rail's page and its published entries are byte-identical with and without the member directory");
      }
      const brokenScheme = [
        ["a structural link between directories that are not one scheme", { scheme: null }, "part_of crosses from us-ach-reject to us-ach, which is not the same scheme"],
        ["a scheme naming the directory itself", { scheme: SU(`rail.${SIB}`) }, "is this rail itself"],
        ["a scheme naming a directory that is not in the corpus", { scheme: "not-a-rail:rail.not-a-rail" }, "names no Rail record in the corpus"],
        ["a scheme that is not a Rail uid at all", { scheme: U("rule.written-statement-of-unauthorized-debit") }, "meta.json.scheme: \"us-ach:rule.written-statement-of-unauthorized-debit\" does not match"],
        ["a sourced_from naming a RuleSource in another directory", { crossSource: U("src.fixture-1") }, "a RuleSource copy stays in the directory that cites it"],
      ];
      for (const [label, opts, expect] of brokenScheme) {
        const res = run({ ...F, ...sibling(opts) });
        const line = res.text.split("\n").find(l => l.includes(expect));
        ok(res.code === 1 && !!line, `refused: scheme, ${label}${line ? ` (${line.trim()})` : `; expected "${expect}", got exit ${res.code}: ${res.text.trim().split("\n").slice(0, 3).join(" | ")}`}`);
      }
      // A chain: the home names the member as its own home. One scheme has one home and no chain.
      {
        const Chain = { ...clone(F), ...sibling() };
        Chain[P.meta] = { ...clone(Chain[P.meta]), scheme: SU(`rail.${SIB}`) };
        const res = run(Chain);
        const line = res.text.split("\n").find(l => l.includes("is itself a member of"));
        ok(res.code === 1 && !!line, `refused: scheme, a chain of homes${line ? ` (${line.trim()})` : `; got exit ${res.code}: ${res.text.trim().split("\n").slice(0, 3).join(" | ")}`}`);
      }
      // A corroboration on a record of the member directory naming the home's RuleSource.
      {
        const X = { ...clone(F), ...sibling() };
        const rule = X[`corpus/${SIB}/core/rule.fixture-sibling-window.json`];
        rule.currency = { ...rule.currency, status: "corroborated", corroboration: [{ source: U("src.fixture-1"), checked_on: DATE, checked_by: "self-test", notes: "Self-test fixture." }] };
        const res = run(X);
        const line = res.text.split("\n").find(l => l.includes("corroboration[0]") && l.includes("a RuleSource copy stays in the directory that cites it"));
        ok(res.code === 1 && !!line, `refused: scheme, a corroboration naming a RuleSource in another directory${line ? ` (${line.trim()})` : `; got exit ${res.code}: ${res.text.trim().split("\n").slice(0, 3).join(" | ")}`}`);
      }
    }

    // 4. PS-12 health checks: each refuses a broken copy in Core form. (Until D6 step 4 some ran on
    // the pre-Core shape; each is now run on the Core record the same check reads.)
    const withCorr = legacyCodes.find(r => r.currency.corroboration.length).id;
    const dated = "R10@2020-01-01";
    const health = [
      ["C", "a URL with whitespace inside a basis", S => { S[P.code("R10")].basis.sources += " (https://exa mple.org/x)"; }, "URL \"https://exa\" is malformed"],
      ["C", "a broken URL scheme in a caveat", S => { S[P.code("R10")].caveat = "Self-test: see https//selftest.invalid/page."; }, "holds a broken URL scheme"],
      ["C", "a RuleSource URL that is not a domain", S => { Object.values(S).find(r => r && r.class === "RuleSource").url = "https://fixture/rail"; }, "is malformed (host \"fixture\" is not a domain)"],
      ["C", "a corroboration checked_on that is not a real date", S => { S[P.code(withCorr)].currency.corroboration[0].checked_on = "2026-02-30"; }, "checked_on \"2026-02-30\" is not a real date"],
      ["C", "retry allowed while the guidance opens with No", S => { S[P.code("R10")].retry = { allowed: true, guidance: "No. Self-test fixture." }; }, "retry.allowed is true, but retry.guidance opens with \"No.\""],
      ["C", "retry not allowed while the guidance opens with Yes (Core)", S => { S[P.code("R10")].retry = { allowed: false, guidance: "Yes, self-test." }; }, "retry.allowed is false, but retry.guidance opens with \"Yes\""],
      ["C", "retry allowed while an action says never to retry", S => { S[P.code("R10")].retry = { allowed: true, guidance: "Self-test fixture." }; S[P.code("R10")].actions[0] = "Do not retry this entry."; }, "retry.allowed is true, but actions[0] says not to retry"],
      ["C", "retry not allowed while the summary says to retry", S => { S[P.code("R10")].retry = { allowed: false, guidance: "Self-test fixture." }; S[P.code("R10")].summary = "Retry the entry tomorrow."; }, "retry.allowed is false, but summary tells the reader to retry"],
      ["C", "a typed window of zero length", S => { S[P.core("rule.window-60-calendar-days")].parameters.time_window.count = 0; }, "count 0 is not a positive whole number"],
      ["C", "a typed window of negative length", S => { S[P.core("rule.window-60-calendar-days")].parameters.time_window.count = -60; }, "count -60 is not a positive whole number"],
      ["C", "a typed window whose text names another count", S => { S[P.core("rule.window-60-calendar-days")].parameters.time_window.count = 30; }, "text says 60 calendar days but count is 30"],
      ["C", "times of day that run backward", S => { S[P.core("rule.fixture-deadlines")].parameters.time_window.times = ["14:45", "10:30"]; }, "must run forward, each once"],
      ["C", "a time of day that does not exist", S => { S[P.core("rule.fixture-deadlines")].parameters.time_window.times = ["24:10"]; }, "24:10 is not a time of day"],
      ["C", "effective_to before effective_since", S => { S[P.core("rule.fixture-entry-limit")].currency.effective_to = "2021-01-01"; }, "effective_to 2021-01-01 is not after effective_since 2022-03-18"],
      ["C", "a link that ends before it starts", S => { Object.assign(S[P.code("R10")].relations[0], { effective_since: "2024-01-01", effective_to: "2023-01-01" }); }, "relations[0] effective_to 2023-01-01 is not after effective_since 2024-01-01"],
      ["C", "a dated id that ends before its meaning took effect", S => { S[P.code(dated)] = { ...clone(S[P.code("R10")]), id: dated, uid: U(dated), currency: { ...clone(S[P.code("R10")].currency), status: "superseded", superseded_by: "R10", effective_since: "2021-05-01", corroboration: [] } }; }, "dated id ends on 2020-01-01, which is not after its effective_since 2021-05-01"],
      ["C", "a draft that carries a verification", S => { Object.assign(S[P.code("R10")].currency, { status: "draft", last_verified: "2026-09-01", verified_by: "Self-test" }); }, "status draft but last_verified or verified_by is set"],
      ["C", "a verified record with no last_verified (existing check)", S => { Object.assign(S[P.code("R10")].currency, { status: "verified", last_verified: null, verified_by: "Self-test" }); }, "verified without last_verified"],
      ["C", "a corroborated record with no source (existing check)", S => { Object.assign(S[P.code("R10")].currency, { status: "corroborated", corroboration: [] }); }, "corroborated without a corroboration source"],
      ["C", "two rails whose pages share a title", S => {
        const twin = "us-ach-twin", src = Object.values(S).find(r => r && r.class === "RuleSource");
        S[`corpus/${twin}/meta.json`] = { uid: `${twin}:rail.${twin}`, id: `rail.${twin}`, class: "Rail", rail: twin, name: legacyMeta.name, governing_authority: legacyMeta.governing_authority, snapshot: legacyMeta.snapshot, record_label: legacyMeta.record_label, brief: legacyMeta.brief };
        S[`corpus/${twin}/core/${src.id}.json`] = { ...clone(src), uid: `${twin}:${src.id}`, rail: twin };
      }, "is also the title of dist/us-ach/index.html"],
    ];
    for (const [form, label, mutate, expect] of health) {
      const X = clone(F);
      mutate(X);
      const res = run(X);
      const line = res.text.split("\n").find(l => l.includes(expect));
      ok(res.code === 1 && !!line, `refused (PS-12): ${label}${line ? ` (${line.trim()})` : `; expected "${expect}", got exit ${res.code}: ${res.text.trim().split("\n").slice(0, 3).join(" | ")}`}`);
    }
    // D6 step 4: a rail directory with no core/ folder is refused, never built in the pre-Core shape.
    {
      const X = clone(F);
      X["corpus/selftest-pre-core/meta.json"] = { rail: "selftest-pre-core", name: "Self-test pre-Core rail", governing_authority: "Self-test fixture", snapshot: DATE };
      const res = run(X);
      const line = res.text.split("\n").find(l => l.includes("no corpus/selftest-pre-core/core/ folder"));
      ok(res.code === 1 && !!line, `refused: a rail with no core/ folder${line ? ` (${line.trim()})` : `; got exit ${res.code}: ${res.text.trim().split("\n").slice(0, 3).join(" | ")}`}`);
    }

    // 5. PS-12: the published files agree. The real outputs pass; each tampered copy is caught.
    if (A.code === 0 && Kr.code === 0) {
      ok(checkPublished(A.out).length === 0 && checkPublished(Kr.out).length === 0, "published counts: corpus.json, the rail page, the rail index, llms.txt and conflicts.json agree");
      const bump = (s, re) => s.replace(re, (m, a, n) => `${a}${Number(n) + 1}`);
      const embed = (html, f) => html.replace(/(<script type="application\/json" id="orca-corpus">)([\s\S]*?)(<\/script>)/, (m, a, j, b) => { const d = JSON.parse(j); f(d); return a + JSON.stringify(d).replace(/</g, "\\u003c") + b; });
      const page = `${RAIL}/index.html`;
      const tamper = [
        ["llms.txt counts one record more than corpus.json", "llms.txt", s => bump(s, /(This snapshot holds )(\d+)/), "dist/llms.txt: the opening line counts"],
        ["llms.txt counts one more draft on the rail's line", "llms.txt", s => bump(s, new RegExp(`(\\]\\(${RAIL}/index\\.html\\): .*?records: )(\\d+)`)), `dist/llms.txt: the ${RAIL} line counts`],
        ["the rail index counts one record more", "index.html", s => bump(s, /(<span class="ct">)(\d+)/), `dist/index.html: the ${RAIL} row counts`],
        ["a rail page embeds one record fewer", page, s => embed(s, d => d.entries.pop()), `dist/${page}: embeds 5 records`],
        ["a rail page embeds a record under another tier", page, s => embed(s, d => { d.entries[0].currency.status = "verified"; }), `dist/${page}: embeds 6 records`],
        ["a rail page's lede counts another number of codes", page, s => bump(s, /(<p class="lede">)(\d+)/), `dist/${page}: the lede counts`],
        ["a rail page's rate panel counts another number of codes", page, s => bump(s, /(every debit return, all )(\d+)/), `dist/${page}: the overall rate counts`],
        ["the rail index and a rail page share a title", "index.html", s => s.replace(/<title>[^<]*<\/title>/, `<title>${/<title>([^<]*)<\/title>/.exec(A.out(page))[1]}</title>`), "is also the title of dist/index.html"],
        ["conflicts.json counts another number of conflicts", "conflicts.json", s => { const k = JSON.parse(s); k.counts.logged += 1; return JSON.stringify(k); }, "dist/conflicts.json: counts"],
        ["llms.txt describes the register with other counts", "llms.txt", s => bump(s, /(the source-conflict register, )(\d+)/), "dist/llms.txt: the conflicts paragraph counts"],
        // PS-14: the licence and version stamp, the per-rail and per-record files, and the data
        // page. Each one moved, emptied or left out is caught, so nothing under data/ can drift
        // from corpus.json and the data page cannot advertise a file that is not there.
        ["corpus.json loses its licence block", "corpus.json", s => { const c = JSON.parse(s); delete c.license; return JSON.stringify(c); }, "carries no CC-BY-4.0 licence block"],
        ["corpus.json loses its format_version", "corpus.json", s => { const c = JSON.parse(s); delete c.format_version; return JSON.stringify(c); }, "carries no format_version and snapshot"],
        ["conflicts.json is stamped with another snapshot", "conflicts.json", s => { const k = JSON.parse(s); k.snapshot = "2001-01-01"; return JSON.stringify(k); }, "dist/conflicts.json: is stamped"],
        ["the rails index counts one record more", "data/rails.json", s => { const j = JSON.parse(s); j.counts.records += 1; return JSON.stringify(j); }, "dist/data/rails.json: counts"],
        ["the rails index leaves a rail out", "data/rails.json", s => { const j = JSON.parse(s); j.rails.pop(); return JSON.stringify(j); }, "dist/data/rails.json: names rails"],
        ["the rails index points a rail at another file", "data/rails.json", s => s.replace(`rails/${RAIL}.json`, "rails/elsewhere.json"), `dist/data/rails.json: the ${RAIL} row points at`],
        ["the rails index describes another record path", "data/rails.json", s => s.replace("records/{rail}/{id}.json", "records/{id}.json"), "dist/data/rails.json: says records live at"],
        ["a rail file holds one record fewer", `data/rails/${RAIL}.json`, s => { const j = JSON.parse(s); j.entries.pop(); return JSON.stringify(j); }, `dist/data/rails/${RAIL}.json: holds 5 reason codes`],
        ["a rail file is missing", `data/rails/${RAIL}.json`, () => null, `dist/data/rails/${RAIL}.json: missing`],
        ["a record file holds a changed record", `data/records/${RAIL}/R10.json`, s => { const j = JSON.parse(s); j.record.summary = "Self-test: tampered."; return JSON.stringify(j); }, "record files do not match the corpus.json record they came from"],
        ["a record file carries another snapshot", `data/records/${RAIL}/R11.json`, s => { const j = JSON.parse(s); j.snapshot = "2001-01-01"; return JSON.stringify(j); }, "its licence or snapshot"],
        ["a record file is missing", `data/records/${RAIL}/R29.json`, () => null, `record files are missing, the first being dist/data/records/${RAIL}/R29.json`],
        ["the data page counts one record more", "data.html", s => bump(s, /(id="dt-counts"><b>\d+<\/b> rails hold <b>)(\d+)/), "dist/data.html: the page counts"],
        ["the data page names a file that is not published", "data.html", s => s.replace('data-file="llms.txt"', 'data-file="everything.zip"'), "dist/data.html: lists"],
        ["the data page stops listing the per-record files", "data.html", s => s.replace('data-group="records"', 'data-group="gone"'), "dist/data.html: lists the file groups"],
        ["the data page is gone", "data.html", () => null, "dist/data.html: missing"],
        ["llms.txt counts another number of record files", "llms.txt", s => bump(s, /(This snapshot publishes )(\d+)/), "record files and 1 rail files, but the build writes"],
        // Decision (b): pre_rules_check is derived; a published copy that disagrees with the record's
        // own check dates, or with corpus.json, is refused wherever it sits, and so is every count of it.
        ...(() => {
          const flip = r => { r.pre_rules_check = r.pre_rules_check === true ? false : true; };
          return [
            ["corpus.json gives a record the other pre-rules label", "corpus.json", s => { const c = JSON.parse(s); flip(c.entries.find(e => e.id === "R10")); return JSON.stringify(c); }, `carry a value their own corroboration does not give (checks before ${PRE_RULES_CUTOFF}), the first being corpus.json ${U("R10")}`],
            ["core.json gives a Core record the other pre-rules label", "core.json", s => { const c = JSON.parse(s); flip(c.records.find(r => r.uid === U("R10"))); return JSON.stringify(c); }, `the first being core.json ${U("R10")}`],
            ["core.json drops the field from a record", "core.json", s => { const c = JSON.parse(s); delete c.records.find(r => r.uid === U("R10")).pre_rules_check; return JSON.stringify(c); }, `the first being core.json ${U("R10")}`],
            ["a rail page embeds a record with the other pre-rules label", page, s => embed(s, d => flip(d.entries.find(e => e.id === "R10"))), `dist/${page}: embeds 6 records`],
            ["a record file carries the other pre-rules label", `data/records/${RAIL}/R10.json`, s => { const j = JSON.parse(s); flip(j.record); return JSON.stringify(j); }, "record files do not match the corpus.json record they came from"],
            ["the data page counts one more record checked before the source rules", "data.html", s => bump(s, /(id="dt-prerules"><b>)(\d+)/), "dist/data.html: the pre-rules section disagrees"],
            ["the data page drops the pre-rules section", "data.html", s => s.replace(/<section id="dt-prerules-s">[\s\S]*?<\/section>/, ""), "dist/data.html: does not say how many corroborated records rest only on checks made before the source rules"],
            ["llms.txt counts one more record carrying pre_rules_check", "llms.txt", s => bump(s, /(, )(\d+)(?= corroborated records in the verification queue carry it)/), "dist/llms.txt: says"],
            ["the workbench counts one more pre-rules record", "verify.html", s => bump(s, /(id="vq-prerules"><b>)(\d+)/), "dist/verify.html: says"],
          ];
        })(),
      ];
      for (const [label, file, change, expect] of tamper) {
        const got = checkPublished(f => f === file ? change(Kr.out(f)) : Kr.out(f));
        const line = got.find(l => l.includes(expect));
        ok(!!line, `refused (PS-12): ${label}${line ? ` (${line})` : `; expected "${expect}", got ${JSON.stringify(got.slice(0, 2))}`}`);
      }

      // D2: the accuracy audit section on the data page. Three fixture builds: no report (no
      // section, no file), a report that cannot be parsed (the same, and the build says so), and the
      // real report (the section, its copy under data/, and every number refused when it moves).
      const auditSrc = newestAuditReport();
      const auditText = auditSrc ? readFileSync(auditSrc, "utf8") : "";
      const au = parseAuditReport(auditText);
      ok(!!au && au.uids.length === au.all.wrong + au.all.unsupported && au.random.n <= au.all.n, `audit: the newest report (${auditSrc}) parses, ${au ? `${au.uids.length} failing records` : "it did not"}`);
      // Unit cases on the parser, the date comparison and the choice of report.
      if (au) {
        const sub = (re, to) => auditText.replace(re, to);
        const rndRow = new RegExp(`^(\\| Random draw[^|]*\\| )${au.random.n}( \\|)`, "m");
        ok(parseAuditReport(sub(rndRow, `$1${au.random.n + 1}$2`)) === null, "audit: a headline whose records do not add up (wrong n) is refused");
        const dup = au.uids[1];
        ok(parseAuditReport(sub(`| \`${au.uids[0]}\` |`, `| \`${dup}\` |`)) === null, "audit: a uid listed twice is refused");
        const bold = `**${au.random.rate}% ± ${au.random.pm}**`, badPm = (Number(au.random.pm) + 2).toFixed(1);
        ok(auditText.includes(bold) && parseAuditReport(auditText.replace(bold, `**${au.random.rate}% ± ${badPm}**`)) === null, "audit: a printed margin that is not 1.96 * sqrt(p(1-p)/n) is refused");
        const zero = { draft: 0, kept: 0, older: 0, other: 0, missing: 0 };
        const strat = auditHtml({ ...au, all: { ...au.all, n: au.random.n + 50, rate: "12.3" } }, zero), whole = auditHtml({ ...au, all: { ...au.random } }, zero);
        ok(strat.includes("which adds 50 chosen one per rail, the rate was <b>12.3%</b>") && !strat.includes("was the whole audit") && whole.includes(`The random draw was the whole audit: all <b>${au.random.n}</b> records audited.`) && !whole.includes("chosen one per rail"), "audit: a stratified addition is described, and a random-only audit says the draw was the whole audit");
        ok(parseAuditReport(auditText, "audit-2026-10-04-agent-report.md") === null && parseAuditReport(auditText, `audit-${au.date}-agent-report.md`) !== null, "audit: a file name dated differently from the heading is refused");
        const mk = (status, on) => ({ effective_status: status, currency: { corroboration: [{ checked_on: on }] } });
        const day = au.date, before = new Date(Date.parse(`${au.date}T00:00:00Z`) - 864e5).toISOString().slice(0, 10);
        const fake = { uids: ["a:1", "a:2", "a:3", "a:4", "a:5", "a:6"], date: day };
        const recs = { "a:1": mk("corroborated", day), "a:2": mk("corroborated", before), "a:3": mk("draft", day), "a:4": mk("verified", day), "a:5": undefined };
        const cc = auditCounts(fake, u => recs[u]);
        ok(cc.kept === 1 && cc.older === 1 && cc.draft === 1 && cc.other === 1 && cc.missing === 2, `audit: a check dated on the audit date counts as re-checked, the day before does not (${JSON.stringify(cc)})`);
        const tmpDocs = mkdtempSync(join(tmpdir(), "orca-audit-docs-"));
        try {
          for (const n of ["audit-2026-09-01-agent-report.md", "audit-2026-12-31-agent-report.md", "audit-2026-10-03-agent-report.md", "audit-notes.md"]) writeFileSync(join(tmpDocs, n), "x");
          ok(newestAuditReport(tmpDocs) === join(tmpDocs, "audit-2026-12-31-agent-report.md"), "audit: of several reports the newest by file name is chosen");
        } finally { rmSync(tmpDocs, { recursive: true, force: true }); }
      }
      const noRep = A, badRep = run({ ...F, "docs/audit-2026-10-03-agent-report.md": "# Accuracy audit, 2026-10-03: nothing parseable\n" }), realRep = run({ ...F, [`docs/audit-${au ? au.date : "2026-10-03"}-agent-report.md`]: auditText });
      const omitted = r => r.code === 0 && !/id="dt-audit"/.test(r.out("data.html")) && r.out("data/audit-report.md") == null && !/audit-report/.test(r.out("data.html"));
      ok(omitted(noRep) && /audit: section omitted, no docs\/audit-\*-agent-report\.md found/.test(noRep.text), "audit: with no report the data page has no section and lists no file");
      ok(omitted(badRep) && /audit: section omitted, docs\/audit-2026-10-03-agent-report\.md could not be parsed/.test(badRep.text), "audit: an unparseable report leaves the section out, no file, and the build says so");
      ok(!!au && realRep.code === 0 && checkPublished(realRep.out).length === 0, "audit: with the real report the published files agree");
      if (au && realRep.code === 0) {
        const pg = realRep.out("data.html");
        const sec = /<section id="dt-audit"[\s\S]*?<\/section>/.exec(pg)?.[0] || "";
        const txt = sec.replace(/<[^>]+>/g, "");
        ok(txt.includes("Audited by two independent AI models, not checked by a person") && txt.includes(au.date) && txt.includes(`${au.random.n} corroborated records`) && txt.includes(`${au.random.rate}%`) && txt.includes(`${au.all.n} records audited`) && txt.includes(`${au.all.rate}%`) && txt.includes(`${au.random.wrong} wrong and ${au.random.unsupported} unsupported`) && txt.includes(`Of the ${au.uids.length} records that failed`) && !/verified/i.test(txt) && sec.includes('href="data/audit-report.md"'),
          "audit: the section carries the label, date, both rates, the counts and the link, and never says verified");
        ok(/data-file="data\/audit-report\.md"/.test(pg) && realRep.out("data/audit-report.md") === auditText, "audit: the report is listed on the data page and published unchanged");
        // The fixture holds almost none of the failing records. Count by hand from its own files:
        // what is absent reads as missing, and nothing is invented.
        const held = new Map();
        for (const r of JSON.parse(realRep.out("core.json")).records) if (r.uid) held.set(r.uid, r.effective_status);
        const cj = JSON.parse(realRep.out("corpus.json"));
        for (const r of [...cj.entries, ...cj.facts]) held.set(r.uid, r.effective_status);
        const nDraft = au.uids.filter(u => held.get(u) === "draft").length, nMissing = au.uids.filter(u => !held.has(u)).length;
        ok(nMissing > 0 && sec.includes(`<b>${nDraft}</b> are now back at draft and <b>0</b> stay corroborated`) && sec.includes(`${nMissing} no longer in the corpus`), `audit: draft and missing counts follow the corpus (${nDraft} draft, ${nMissing} missing of ${au.uids.length})`);
        // Swap one failing uid so the counts move: a held one for an absent one, or, when the fixture
        // holds none of them, an absent one for a held record the report does not list.
        const heldFail = au.uids.find(u => held.has(u));
        const swap = heldFail ? [heldFail, "zz-fixture:nothing"] : [au.uids[0], [...held.keys()].find(u => !au.uids.includes(u))];
        const edits = [
          ["the random rate is raised", "data.html", s => s.replace(`<b>${au.random.rate}%</b>`, `<b>${(Number(au.random.rate) + 1).toFixed(1)}%</b>`), "the accuracy audit section disagrees"],
          ["a failing record is counted as back at draft", "data.html", s => s.replace(`<b>${nDraft}</b> are now back at draft`, `<b>${nDraft + 1}</b> are now back at draft`), "the accuracy audit section disagrees"],
          ["the section is removed while the file stays", "data.html", s => s.replace(/<section id="dt-audit"[\s\S]*?<\/section>/, ""), "prints no accuracy audit section"],
          ["the report copy is gone while the section stays", "data/audit-report.md", () => null, "audit-report.md is not published"],
          ["the report copy names another failing record", "data/audit-report.md", s => s.replace(`| \`${swap[0]}\` |`, `| \`${swap[1]}\` |`), "the accuracy audit section disagrees"],
          ["the report copy says another rate", "data/audit-report.md", s => s.replace(`${au.random.rate}% ± `, "99.0% ± "), "cannot be parsed"],
          ["the report copy cannot be parsed", "data/audit-report.md", () => "Not a report.\n", "cannot be parsed"],
        ];
        for (const [label, file, change, expect] of edits) {
          const got = checkPublished(f => f === file ? change(realRep.out(f)) : realRep.out(f));
          const line = got.find(l => l.includes(expect));
          ok(!!line, `refused (D2): ${label}${line ? ` (${line})` : `; expected "${expect}", got ${JSON.stringify(got.slice(0, 2))}`}`);
        }
      }

      // PS-7: every figure the dashboard prints, recomputed from the published files. The real
      // page passes; each figure moved by one is caught, so no number there can be hand-written.
      const banks = Q.code === 0 ? [{ rail: RAIL, bank, graded: true }] : [];
      ok(Q.code === 0 && checkPublished(Q.out, banks).length === 0,
        "dashboard: the figures on dist/index.html agree with corpus.json, conflicts.json and the graded bank");
      const dashTamper = [
        ["the dashboard counts one record more than corpus.json", Kr, [], s => bump(s, /(id="d-head"><b>\d+<\/b> rails hold <b>)(\d+)/), "the dashboard totals counts"],
        ["the dashboard counts one draft more", Kr, [], s => bump(s, /(id="d-tier">[^<]*<b>)(\d+)/), "the dashboard tier counts"],
        ["the dashboard counts one authoritative primary source more", Kr, [], s => bump(s, /(id="d-source"><b>)(\d+)/), "the dashboard source class counts"],
        ["the dashboard reports a stale check where there is none", Kr, [], s => bump(s, /(id="d-stale"><b>)(\d+)/), "records have gone stale, but the corpus gives 0"],
        ["the dashboard counts one code list more", Kr, [], s => bump(s, /(id="d-codes"><b>)(\d+)/), "the dashboard code coverage counts"],
        ["the dashboard counts one rail profile more", Kr, [], s => bump(s, /(id="d-facets"><b>)(\d+)/), "the dashboard facet coverage counts"],
        ["the dashboard counts one known gap more", Kr, [], s => bump(s, /(id="d-gaps"><b>)(\d+)/), "the dashboard known gap counts"],
        ["the dashboard counts one conflict more", Kr, [], s => bump(s, /(id="d-conflicts">Source conflicts: <b>)(\d+)/), "the dashboard conflict counts"],
        ["the dashboard leaves out one unresolved conflict", Kr, [], s => s.replace(/<ul class="dlist"><li>[\s\S]*?<\/li>/, '<ul class="dlist">'), "lists 0 unresolved conflicts, but conflicts.json holds 1"],
        ["a rail's dashboard row counts one code more", Kr, [], s => bump(s, new RegExp(`(data-rail="${RAIL}">${RAIL}: )(\\d+)`)), `the dashboard ${RAIL} row counts`],
        ["a rail has no dashboard row", Kr, [], s => s.replace(new RegExp(`<div class="drow"><span class="dnm">[^<]*</span>\\n<span class="dct" data-rail="${RAIL}">[\\s\\S]*?</div>`), ""), `the dashboard has no row for rail ${RAIL}`],
        ["the dashboard is gone", Kr, [], s => s.replace(/<section class="dash"[\s\S]*?\n<\/section>/, ""), "the PS-7 coverage dashboard is missing"],
        ["the dashboard counts one answered question more than the bank grades", Q, banks, s => bump(s, /(data-comp="[^"]*">Competency <b>[^<]*<\/b>: \d+ practitioner questions, )(\d+)/), `the dashboard ${RAIL} competency counts`],
        ["the dashboard hides a graded bank", Q, banks, s => s.replace(/data-comp="[^"]*"/, 'data-comp="gone"'), `the dashboard says nothing about the ${RAIL} question bank`],
      ];
      for (const [label, from, bs, change, expect] of dashTamper) {
        if (from.code !== 0) { ok(false, `refused (PS-7): ${label}; the fixture it needs did not build`); continue; }
        const got = checkPublished(f => f === "index.html" ? change(from.out(f)) : from.out(f), bs);
        const line = got.find(l => l.includes(expect));
        ok(!!line, `refused (PS-7): ${label}${line ? ` (${line})` : `; expected "${expect}", got ${JSON.stringify(got.slice(0, 2))}`}`);
      }
    }

    // 6. PS-10 shareable record URLs, without a browser: the page's own script runs against a
    // stand-in document that records what it renders and what it is asked to open, scroll and focus.
    const renderPage = (html, hash = "") => {
      const data = /<script type="application\/json" id="orca-corpus">([\s\S]*?)<\/script>/.exec(html)[1];
      const script = html.slice(html.lastIndexOf("<script>") + 8, html.lastIndexOf("</script>"));
      const calls = [], handlers = {};
      const staticIds = ["orca-corpus", ...[...html.slice(0, html.indexOf("<script type=\"application/json\"")).matchAll(/\sid="([^"]+)"/g)].map(m => m[1])];
      const els = new Map();
      const rendered = () => ["list", "profile"].map(k => els.get(k)?.innerHTML || "").join("");
      const stub = id => ({
        id, hidden: false, innerHTML: "", value: "", dataset: {}, textContent: id === "orca-corpus" ? data : "",
        addEventListener: (t, f) => { handlers[`${id} ${t}`] = f; }, querySelectorAll: () => [], querySelector: q => stub(`${id} ${q}`),
        classList: { add: c => calls.push(`add ${c} ${id}`), remove() {}, toggle() {}, contains: () => false },
        setAttribute: (k, v) => calls.push(`attr ${k}=${v} ${id}`), focus: () => calls.push(`focus ${id}`), scrollIntoView: () => calls.push(`scroll ${id}`),
      });
      const location = { hash, href: `https://selftest.invalid/orca/${RAIL}/index.html${hash}` };
      const document = {
        getElementById: id => {
          if (!els.has(id)) { if (!staticIds.includes(id) && !rendered().includes(` id="${id}"`)) return null; els.set(id, stub(id)); }
          return els.get(id);
        },
        querySelectorAll: () => [], addEventListener: (t, f) => { handlers[`document ${t}`] = f; }, createElement: () => stub("textarea"), body: stub("body"),
      };
      const copied = [];
      const navigator = { clipboard: { writeText: async u => { copied.push(u); } } };
      const window = { addEventListener: (t, f) => { handlers[`window ${t}`] = f; } };
      runInNewContext(script, { document, window, location, navigator, console });
      return { html: () => rendered(), calls, handlers, location, copied, staticIds, el: id => els.get(id), script };
    };
    if (A.code === 0) {
      const html = A.out(`${RAIL}/index.html`);
      const pageData = JSON.parse(/<script type="application\/json" id="orca-corpus">([\s\S]*?)<\/script>/.exec(html)[1]);
      const cards = [...pageData.entries.filter(e => !e.id.includes("@")).map(e => [e.uid, `code-${e.id}`]), ...pageData.facts.filter(f => !f.id.includes("@")).map(f => [f.uid, `fact-${f.facet}`])];
      const p0 = renderPage(html);
      const out0 = p0.html();
      const ids = [...p0.staticIds, ...[...out0.matchAll(/\sid="([^"]+)"/g)].map(m => m[1])];
      ok(new Set(ids).size === ids.length && cards.every(([, a]) => ids.includes(a)), `anchors: every code and fact card has its own id attribute, and no id is used twice on the page (${cards.length} cards, ${ids.length} ids)`);
      const missing = cards.filter(([u, a]) => !out0.includes(`<a class="uid" href="#${a}"`) || !out0.includes(`>${u}</a><button type="button" class="copy" data-copy="${a}" aria-label="Copy link to ${u}">`));
      ok(!missing.length && (out0.match(/class="copy"/g) || []).length === cards.length, `copy link: every card shows its uid, linked to its anchor, beside a labelled copy control${missing.length ? `; missing on ${missing.map(x => x[0]).join(", ")}` : ""}`);
      const p1 = renderPage(html, "#code-R10");
      ok(p1.html().includes('class="code open" data-id="R10" id="code-R10"') && p1.calls.includes("scroll code-R10") && p1.calls.includes("focus code-R10 .bar"), "on load: #code-R10 opens R10, scrolls to it and focuses its toggle");
      const p2 = renderPage(html, "#fact-return");
      ok(p2.calls.includes("add open fact-return") && p2.calls.includes("attr aria-expanded=true fact-return .bar") && p2.calls.includes("scroll fact-return"), "on load: #fact-return opens the return fact and scrolls to it");
      const p3 = renderPage(html, `#${encodeURIComponent(U("R11"))}`);
      ok(p3.html().includes('class="code open" data-id="R11"') && p3.calls.includes("scroll code-R11"), "on load: a uid (#us-ach:R11, percent-encoded) opens the same record as its anchor");
      const p4 = renderPage(html, `#code-${encodeURIComponent("R10@2020-01-01")}`);
      ok(p4.html().includes('class="code open" data-id="R10"'), "on load: a dated id opens the card of the code it belongs to");
      const p5 = renderPage(html, "#code-NOPE");
      ok(!p5.html().includes("code open") && !p5.calls.some(c => c.startsWith("scroll")), "on load: an anchor that names no record opens nothing and does not fail");
      const p6 = renderPage(html);
      p6.location.hash = "#code-R05";
      p6.handlers["window hashchange"]?.();
      ok(p6.html().includes('class="code open" data-id="R05"') && p6.calls.includes("scroll code-R05"), "on hash change: #code-R05 opens R05 and scrolls to it");
      const p7 = renderPage(html, "#code-R11");
      const status = { textContent: "" };
      const btn = { dataset: { copy: "code-R10" }, parentElement: { querySelector: () => status }, focus() {} };
      await p7.handlers["document click"]({ target: { closest: q => q === "[data-copy]" ? btn : null } });
      ok(p7.copied[0] === `https://selftest.invalid/orca/${RAIL}/index.html#code-R10` && status.textContent === "Link copied", `copy link: copies the canonical URL, this page with the record's anchor and no other hash (${p7.copied[0]})`);

      // 7. PS-2 trust at the point of action and PS-3 collapsed cards, without a browser. The page
      // data is edited in place (never the build), so each tier can be shown on a known record.
      const JSON_RE = /(<script type="application\/json" id="orca-corpus">)([\s\S]*?)(<\/script>)/;
      const withData = (h, f) => { const d = JSON.parse(JSON_RE.exec(h)[2]); f(d); return h.replace(JSON_RE, (m, a, b, c) => a + JSON.stringify(d).replace(/</g, "\\u003c") + c); };
      const cardOf = (out, anchor) => out.split("<article").find(a => a.includes(`id="${anchor}"`)) || "";
      const barOf = card => card.slice(card.indexOf('<button class="bar'), card.indexOf("</button>"));
      const bodyOf = card => card.slice(card.indexOf('<div class="body">'));
      const entry = (d, id) => d.entries.find(e => e.id === id);
      const LONG = "Inside the fixture time limit: the self-test switch refuses anything not settled within 40 seconds on the primary channel or 45 minutes on the secondary one (self-test section 1.1)";
      const AUTHN = String(pageData.rails[0].governing_authority).replace(/[&<>"]/g, c => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", "\"": "&quot;" }[c]));
      const tiers = withData(html, d => {
        Object.assign(entry(d, "R05"), { effective_status: "draft", source_class: null });
        Object.assign(entry(d, "R05").currency, { status: "draft", corroboration: [] });
        Object.assign(entry(d, "R07"), { effective_status: "corroborated", source_class: "secondary" });
        entry(d, "R07").currency.status = "corroborated";
        Object.assign(entry(d, "R08"), { effective_status: "corroborated", source_class: "secondary" });
        Object.assign(entry(d, "R08").currency, { status: "corroborated", primary_not_public: true });
        Object.assign(entry(d, "R10"), { effective_status: "corroborated", source_class: "public_primary", summary: "Yes. The self-test consumer says the debit was never authorized, e.g. by a stolen account number. Later sentence." });
        entry(d, "R10").currency.status = "corroborated";
        entry(d, "R10").facts.return_windows[0].deadline = LONG;
      });
      const pt = renderPage(tiers);
      const outT = pt.html();
      const codeCards = pageData.entries.filter(e => !e.id.includes("@")).map(e => [e, cardOf(outT, `code-${e.id}`)]);
      const badCollapsed = codeCards.filter(([e, c]) => {
        const bar = barOf(c);
        return !bar.includes('class="cid"') || !bar.includes('class="cname"') || !/class="cmean">[^<]{1,221}<\/span>/.test(bar) || !/Retry allowed|Do not retry/.test(bar)
          || !bar.includes('class="tier tk-') || (e.facts.return_windows.length && !bar.includes('class="cdl"'))
          || bar.includes("WSUD") || bar.includes("Counts to") || bar.includes(e.basis.sources.slice(0, 40)) || (e.caveat && bar.includes(e.caveat.slice(0, 40)));
      });
      ok(codeCards.length > 0 && !badCollapsed.length, `PS-3 collapsed: every code card shows code, name, one sentence, retry, short deadline and tier, and no basis, caveat, WSUD or rate count${badCollapsed.length ? `; wrong on ${badCollapsed.map(x => x[0].id).join(", ")}` : ""}`);
      const r10 = cardOf(outT, "code-R10");
      ok(barOf(r10).includes("Yes. The self-test consumer says the debit was never authorized, e.g. by a stolen account number.</span>") && !barOf(r10).includes("Later sentence") && bodyOf(r10).includes("Later sentence"),
        "PS-3 collapsed: one sentence of meaning (a very short opening joins the next; e.g. does not end it); the full summary is in the body");
      ok(barOf(r10).includes("<b>Inside the fixture time limit …</b>") && !barOf(r10).includes("40 seconds") && bodyOf(r10).includes(LONG),
        "PS-3 collapsed: a long deadline shows only its opening clause, marked as cut; the full timing and its citation are in the body");
      // PS-13: the tier tag stays on the headings a reader acts from, and is not repeated on
      // every heading of the card. The label itself is unchanged.
      const noTag = codeCards.filter(([e, c]) => ["Retry", ...(e.facts.return_windows.length ? ["Deadlines"] : [])].some(h => !bodyOf(c).includes(`<h3>${h}<span class="tt tk-`)));
      ok(!noTag.length, `PS-2 point of action: the Retry and Deadlines headings of every code card carry the tier${noTag.length ? `; missing on ${noTag.map(x => x[0].id).join(", ")}` : ""}`);
      const repeated = codeCards.filter(([, c]) => ["Do this", "Facts", "What happened", "Why it happens"].some(h => bodyOf(c).includes(`<h3>${h}<span class="tt tk-`)));
      ok(!repeated.length, `PS-13: the tier is not repeated on the headings a reader only reads${repeated.length ? `; repeated on ${repeated.map(x => x[0].id).join(", ")}` : ""}`);
      const fcard = cardOf(outT, "fact-return");
      ok(bodyOf(fcard).includes('<h3>In short<span class="tt tk-') && !bodyOf(fcard).includes('<h3>Detail<span class="tt tk-') && barOf(fcard).includes('class="tier tk-') && barOf(fcard).includes('class="cmean">'),
        "PS-2 and PS-3 on a rail fact: tier in the collapsed card and beside In short, once, not on every heading");
      const r05 = cardOf(outT, "code-R05");
      ok(r05.includes('data-tier="draft"') && barOf(r05).includes('<span class="tier tk-draft">Draft, unchecked</span>') && bodyOf(r05).includes("nobody has checked it") && bodyOf(r05).includes('<h3>Retry<span class="tt tk-draft"')
        && !cardOf(outT, "code-R29").includes('data-tier="draft"'),
        "PS-2 draft: a draft card is marked draft (dashed, labelled), its badge and retry tag say unchecked, and a corroborated card is not marked draft");
      const r07 = cardOf(outT, "code-R07");
      ok(barOf(r07).includes("Corroborated by an agent, secondary sources only") && bodyOf(r07).includes('<h3>Retry<span class="tt tk-weak" title="An agent checked this against') && bodyOf(r07).includes("all secondary") && bodyOf(r07).includes("nobody has checked it against the rulebook"),
        "PS-2 secondary only: the collapsed card and the retry heading say the record rests on secondary sources only");
      const r08 = cardOf(outT, "code-R08");
      ok(barOf(r08).includes("Corroborated by an agent, not from operator&#39;s text") || barOf(r08).includes("Corroborated by an agent, not from operator's text"), "PS-2 primary_not_public: the collapsed card says the record is not from the operator's text");
      ok(bodyOf(r08).includes(`${AUTHN}'s own text was not the source for this record`) && bodyOf(r08).includes(`Not ${AUTHN}'s own text.`) && !/does not publish/.test(outT + html),
        "PS-2 primary_not_public: the card says the operator's own text was not the source, and nothing on the page claims the operator publishes nothing");
      // F1 (architecture review, Change): a corroborated card says an agent checked it, with the record's
      // own count of sources and of distinct hosts (URL hostname, lowercased, without a leading www.).
      const src = (u, cls) => ({ source_url: u, source_class: cls, source_title: "Self-test source", checked_on: "2026-01-01", checked_by: "self-test", notes: "Self-test fixture." });
      const counted = withData(html, d => {
        Object.assign(entry(d, "R07"), { effective_status: "corroborated", source_class: "secondary" });
        Object.assign(entry(d, "R07").currency, { status: "corroborated", primary_not_public: false, corroboration: [src("https://WWW.Selftest-a.example/x", "secondary"), src("https://selftest-a.example/y", "secondary"), src("https://selftest-b.example/z", "secondary")] });
        Object.assign(entry(d, "R10"), { effective_status: "corroborated", source_class: "public_primary" });
        Object.assign(entry(d, "R10").currency, { status: "corroborated", primary_not_public: false, corroboration: [src("https://selftest-c.example/only", "public_primary")] });
        Object.assign(entry(d, "R29"), { effective_status: "verified", source_class: "public_primary" });
        Object.assign(entry(d, "R29").currency, { status: "verified", last_verified: "2026-01-01", corroboration: [src("https://selftest-c.example/only", "public_primary")] });
      });
      const outC = renderPage(counted).html();
      const c07 = cardOf(outC, "code-R07"), c10 = cardOf(outC, "code-R10"), c29 = cardOf(outC, "code-R29");
      ok(barOf(c07).includes("Corroborated by an agent, secondary sources only, 3 sources on 2 hosts") && bodyOf(c07).includes("An agent checked this against 3 public sources on 2 hosts"),
        "F1 corroborated label: three sources on two hosts (one written with WWW. and capitals) read as 3 sources on 2 hosts, on the badge and in the sentence");
      ok(barOf(c10).includes("Corroborated by an agent (public primary), 1 source on 1 host") && bodyOf(c10).includes("An agent checked this against 1 public source on 1 host,") && !/\b1 (public )?sources\b|\b1 hosts\b/.test(c10),
        "F1 corroborated label: one source reads singular and plain (1 source on 1 host), and keeps its source class");
      ok(barOf(c29).includes("Verified") && !/checked by an agent|An agent checked this against/i.test(c29) && /A person checked this against/.test(c29),
        "F1 verified label: a verified card is a person's check, never described as an agent's");
      // PS-2 wording (the maintainer, 2026-10-19): a primary_not_public record whose checks include an operator or
      // regulator publication says it is not from the operator's rulebook; one whose checks are all
      // secondary keeps "not from operator's text" (R08 above); an unflagged one says neither (R10 here).
      {
        const npPage = withData(html, d => {
          Object.assign(entry(d, "R11"), { effective_status: "corroborated", source_class: "public_primary" });
          Object.assign(entry(d, "R11").currency, { status: "corroborated", primary_not_public: true, corroboration: [src("https://selftest-op.example/page", "public_primary"), src("https://selftest-guide.example/x", "secondary")] });
          Object.assign(entry(d, "R08"), { effective_status: "corroborated", source_class: "secondary" });
          Object.assign(entry(d, "R08").currency, { status: "corroborated", primary_not_public: true, corroboration: [src("https://selftest-a.example/x", "secondary"), src("https://selftest-b.example/y", "secondary")] });
        });
        const outN = renderPage(npPage).html(), n11 = cardOf(outN, "code-R11"), n08 = cardOf(outN, "code-R08");
        const says = (s, w) => s.includes(w) || s.includes(w.replace(/'/g, "&#39;"));
        ok(says(barOf(n11), "Corroborated by an agent, not from the operator's rulebook, 2 sources on 2 hosts") && !says(n11, "not from operator's text")
          && bodyOf(n11).includes(`${AUTHN}'s rulebook was not the source for this record`) && bodyOf(n11).includes("the strongest being an operator or regulator publication")
          && bodyOf(n11).includes(`Not ${AUTHN}'s rulebook, which is not public or not under terms Orca can use.`) && !bodyOf(n11).includes("published by others") && !bodyOf(n11).includes(`Not ${AUTHN}'s own text.`),
          "PS-2 primary_not_public with a public_primary source: the card says not from the operator's rulebook, on the badge, in the trust sentence and beside Primary source");
        ok(says(barOf(n08), "Corroborated by an agent, not from operator's text, 2 sources on 2 hosts") && !says(n08, "operator's rulebook") && bodyOf(n08).includes("published by others") && bodyOf(n08).includes(`Not ${AUTHN}'s own text.`),
          "PS-2 primary_not_public with only secondary sources: the card keeps \"not from operator's text\" and says nothing of the rulebook variant");
        ok(!says(c10, "not from operator's text") && !says(c10, "operator's rulebook") && !c10.includes("Primary source"),
          "PS-2 unflagged record with a public_primary source: the card carries neither not-public wording");
        const Hn = templateHelpers(readFileSync("site/template.html", "utf8"))("2026-09-20", "Self-test fixture authority");
        const base = { status: "corroborated", storedStatus: "corroborated", sources: [src("https://selftest-op.example/page", "public_primary")], notPublic: true };
        ok(Hn.tier({ ...base, sourceClass: "authoritative_primary" }).label.includes(", not from the operator's rulebook") && Hn.tier({ ...base, sourceClass: "public_primary" }).label.includes(", not from the operator's rulebook")
          && Hn.tier({ ...base, sourceClass: "secondary" }).label.includes(", not from operator's text") && !/operator/.test(Hn.tier({ ...base, sourceClass: "public_primary", notPublic: false }).label)
          && Hn.tier({ ...base, sourceClass: "public_primary", preRules: true }).label.endsWith(", not from the operator's rulebook, 1 source on 1 host, checked before Orca's 2026-10-04 source rules"),
          "PS-2 tier(): either primary class gives the rulebook wording, secondary keeps the old wording, an unflagged record gets neither, and the pre-rules qualifier still follows");
      }
      ok(/An agent, not a person, checked it against one or more named public sources/.test(html) && /The only tier that is a human check against the governing text/.test(html),
        "F1 tier key: corroborated is an agent check and verified is the human check against the governing text");
      // Decision (b): the pre-rules qualifier. A corroborated card whose pre_rules_check is true says so
      // on its badge, on the tags a reader acts from and in its trust sentence, and keeps its look; a
      // corroborated card whose label is false, and a draft card even with the label set, say nothing of it.
      {
        const PRE = "checked before Orca's 2026-10-04 source rules";
        const marked = withData(tiers, d => {
          for (const e of d.entries) e.pre_rules_check = false;
          for (const f of d.facts) f.pre_rules_check = false;
          entry(d, "R10").pre_rules_check = true; entry(d, "R05").pre_rules_check = true;
        });
        const pp = renderPage(marked), op = pp.html();
        const m10 = cardOf(op, "code-R10"), m07 = cardOf(op, "code-R07"), m05 = cardOf(op, "code-R05");
        ok(barOf(m10).includes(`Corroborated by an agent (public primary), 1 source on 1 host, ${PRE}</span>`) && m10.includes('data-tier="cor"')
          && bodyOf(m10).includes(`<h3>Retry<span class="tt tk-cor" title="`) && bodyOf(m10).includes(`, ${PRE}</span></h3>`)
          && bodyOf(m10).includes("Every check on this record was made before Orca's 2026-10-04 source rules, which require a source for every material part of a claim"),
          "pre-rules page: a corroborated card with pre_rules_check true says it was checked before the 2026-10-04 source rules on its badge, its Retry tag and its trust sentence, and keeps the corroborated look");
        ok(!m07.includes(PRE) && !m05.includes(PRE) && !m05.includes("Every check on this record was made before") && m05.includes('data-tier="draft"'),
          "pre-rules page: a corroborated card whose label is false, and a draft card even with the label set, carry no pre-rules qualifier");
        const kn = pp.el("key-now")?.textContent || "";
        ok(kn.includes(`1 corroborated record was ${PRE.replace("checked before", "checked only before")}, and its badge says so.`),
          `pre-rules page: the key's opening line counts the corroborated records checked only before the source rules (${kn.slice(kn.indexOf(" draft") + 1, kn.length) || "no key line"})`);
      }
      // D5 (the maintainer, 2026-09-26): the page's "Corpus snapshot" is the corpus snapshot, which is the build
      // date the page carries, not the rail's own meta.snapshot, and a record effective after the rail's
      // own date but on or before the build date is in force. Both dates are set apart here so the two
      // readings cannot agree by accident.
      {
        const RAIL_DAY = "2026-01-01", BUILD_DAY = "2026-06-01", AFTER_RAIL = "2026-03-01", AFTER_BUILD = "2026-09-01";
        const snap = withData(html, d => {
          d.built = BUILD_DAY; d.snapshot = BUILD_DAY; d.rails[0].snapshot = RAIL_DAY;
          entry(d, "R10").currency.effective_since = AFTER_RAIL;
          entry(d, "R11").currency.effective_since = AFTER_BUILD;
        });
        const ps = renderPage(snap), outS = ps.html();
        const statusS = ps.el("status")?.innerHTML || "";
        ok(statusS.includes(`<dt>Corpus snapshot</dt><dd>${BUILD_DAY},`) && !statusS.includes(RAIL_DAY),
          `D5 rail page: the snapshot line reads the corpus snapshot (the build date ${BUILD_DAY}), not the rail's own meta.snapshot (${RAIL_DAY})`);
        const sR10 = cardOf(outS, "code-R10"), sR11 = cardOf(outS, "code-R11");
        ok(!/not yet in force/i.test(sR10) && !sR10.includes("Not yet in force") && /not yet in force at snapshot 2026-06-01/.test(sR11) && sR11.includes("Not yet in force"),
          `D5 rail page: a record effective ${AFTER_RAIL}, after the rail's own date but before the build date, shows no not-yet-in-force warning; one effective ${AFTER_BUILD}, after the build date, does`);
      }
      const corTexts = [...outT.matchAll(/<div class="trust tk-cor">([\s\S]*?)<\/div>/g)].map(m => m[1]);
      ok(corTexts.length > 0 && corTexts.every(t => t.includes("It is not verified")) && /Corroborated does not mean checked against the governing rulebook/.test(html),
        "PS-2 key and corroborated cards: corroborated is never presented as checked against the rulebook");
      ok(/<details class="key" id="key">[\s\S]*tk-draft">Draft<[\s\S]*tk-cor">Corroborated<[\s\S]*tk-ver">Verified<[\s\S]*<\/details>/.test(html) && html.indexOf('id="key"') < html.indexOf('id="list"'),
        "PS-2 key: the page carries a short key for draft, corroborated and verified, above the list, with JavaScript off too");
      // PS-13: method talk is collapsed or moved down, and the payment answer comes first.
      ok(!/<details class="key" id="key" open/.test(html) && html.indexOf('id="status"') > html.indexOf('<details class="key"') && html.indexOf('id="status"') < html.indexOf("</header>"),
        "PS-13: the tier key and the build's own figures sit in one collapsed panel, not open above every answer");
      ok(/<footer>\s*<p>[^<]*Reference material, not legal or compliance advice\.[\s\S]{0,200}?<\/p>\s*<details class="how">/.test(html) && /data\.html/.test(html)
        && /Preview of the [\s\S]*corpus, governed by/.test(html) && /never implies more checking than was done/.test(html),
        "PS-13: the footer keeps one open line (not advice, and where the data and its licence live) with the sourcing and method paragraphs collapsed behind it");
      const trustFirst = codeCards.filter(([, c]) => { const b = bodyOf(c); const t = b.indexOf("How far to trust this"), a = b.indexOf("<h3>What happened</h3>"); return t >= 0 && a >= 0 && t < a; });
      ok(!trustFirst.length && codeCards.every(([, c]) => bodyOf(c).includes("How far to trust this")),
        `PS-13: every card still carries the full trust sentence, below the answer and never before it${trustFirst.length ? `; before it on ${trustFirst.map(x => x[0].id).join(", ")}` : ""}`);
      const r05body = bodyOf(cardOf(outT, "code-R05")), r10body = bodyOf(r10);
      ok(r05body.indexOf('class="trust tk-draft"') < r05body.indexOf("<h3>What happened") && r05body.includes("Unchecked. Confirm it before you act.")
        && bodyOf(r07).includes("Nobody has checked this against the rulebook. Confirm it before you act.")
        && !/class="trust tk-cor"[\s\S]*<h3>What happened/.test(r10body) && r10body.indexOf('class="trust tk-cor"') > r10body.indexOf("<h3>What happened"),
        "PS-13: a draft or secondary-only card opens with a few words of caution; a corroborated card opens with the answer");
      const kn = pt.el("key-now")?.textContent || "";
      ok(/^No record on this page is verified yet: nobody has checked any of these \d+ records/.test(kn) && /1 is a draft/.test(kn), `PS-2 zero verified: the key says plainly that no record is verified yet (${kn.slice(0, 80)}...)`);
      const pv = renderPage(withData(tiers, d => { Object.assign(entry(d, "R29"), { effective_status: "verified" }); Object.assign(entry(d, "R29").currency, { status: "verified", last_verified: DATE }); }));
      const kv = pv.el("key-now")?.textContent || "";
      ok(/^1 of \d+ records on this page are verified/.test(kv) && barOf(cardOf(pv.html(), "code-R29")).includes('<span class="tier tk-ver">Verified</span>'), "PS-2 one verified: the key stops saying none is verified, and the verified card says so");

      // 7b. PS-8 citation inspection on the Core fixture, which names a source per Rule and per link.
      const srcCards = s => [...s.matchAll(/<details class="src">([\s\S]*?)<\/details>/g)].map(m => m[1]);
      const blockOf = (card, h3) => { const i = card.indexOf(`<h3>${h3}`); if (i < 0) return ""; const j = card.indexOf('<div class="blk"', i); return card.slice(i, j < 0 ? card.length : j); };
      const out8 = p0.html();
      const r10c = cardOf(out8, "code-R10"), f8 = cardOf(out8, "fact-return");
      // Every deadline row, the written statement row and each rate count carries its own list,
      // and a card never shows more lists than the build wrote claims for it.
      const dlBlock = blockOf(bodyOf(r10c), "Deadlines");
      const cite0 = srcCards(dlBlock)[0] || "";
      ok(srcCards(dlBlock).length >= 1 && /<dt>Authority<\/dt><dd>Self-test<\/dd>/.test(cite0) && /<dt>Edition<\/dt><dd>fixture<\/dd>/.test(cite0)
        && /<dt>Source class<\/dt><dd>(authoritative|public) primary<\/dd>/.test(cite0) && /<dt>Section<\/dt><dd>/.test(cite0) && /<dt>Last read<\/dt><dd[^>]*>\d{4}-\d{2}-\d{2}, /.test(cite0)
        && /<dd><a href="https?:\/\/[^"]+" target="_blank" rel="noopener">[^<]+<\/a> \([a-z0-9.]+\)<\/dd>/.test(cite0),
        `PS-8 Core code: the deadline row carries its own citation, giving the authority, the linked document and its host, the edition, the section, the class and when it was last read (${srcCards(dlBlock).length} on the row)`);
      const factsBlock = blockOf(bodyOf(r10c), "Facts");
      ok(/Required \(WSUD\)[\s\S]*?self-test section 2\.1/.test(factsBlock) && /self-test unauthorized rate/.test(factsBlock) && /self-test overall rate/.test(factsBlock),
        "PS-8 Core code: the written statement row and each rate count carry the section of the rule that produced them");
      // Not one citation over several claims: the sections that belong to the written statement
      // and to each rate stay on their own row and are not repeated on the others.
      const rowOf = (block, label) => { const i = block.indexOf(label); const j = block.indexOf("<dt>", i + 1); return block.slice(i, j < 0 ? block.length : j); };
      ok(!rowOf(factsBlock, "Required (WSUD)").includes("self-test unauthorized rate") && !rowOf(factsBlock, "Applies to").includes("<details class=\"src\">"),
        "PS-8: a citation stays on the line it supports; a line with no source of its own borrows none");
      // A Rule that governs the code and produced no published line: its statement, its uid and
      // its own citation, never pinned to a sentence it did not write.
      const govBlock = blockOf(bodyOf(r10c), "Other rules this code is governed by");
      ok(govBlock.includes("not sent again without a new authorization") && govBlock.includes(U("rule.fixture-no-reinitiation")) && govBlock.includes("self-test section 9")
        && !blockOf(bodyOf(r10c), "Retry").includes('<details class="src">'),
        "PS-8 Core code: a rule that produced no published line is shown with its own citation, and the retry sentence is not given a citation the record does not make");
      // The reinitiation source was last read long before the snapshot, which is what the corpus
      // knows about a source that can no longer be relied on.
      ok(/past the 24 month line, so treat it as unread/.test(govBlock) && /class="sflag">check this</.test(govBlock)
        && !/past the 24 month line/.test(dlBlock),
        "PS-8 stale source: a source last read more than 24 months before the snapshot is flagged where it is cited, and a fresh one is not");
      // Each detail line of a rail fact carries its own list, one per line, in the line's order.
      const dlines = blockOf(bodyOf(f8), "Detail").split('<div class="dline">').slice(1);
      ok(dlines.length === pageData.facts.find(f => f.id === "return").details.length && dlines.every(d => srcCards(d).length >= 1)
        && bodyOf(f8).includes("<b>Sourced line by line.</b>"),
        `PS-8 Core rail fact: every one of the ${dlines.length} detail lines carries its own citation, and the card says the record is sourced line by line`);
      // A check shows what it covered, so no corroboration reads as backing the whole card. (Until
      // D6 step 4 this and two cases before it also rendered the pre-Core build of the same records.)
      const notes = s => srcCards(s).filter(c => c.includes("<dt>What the check covered</dt>"));
      ok(notes(blockOf(bodyOf(r10c), "Currency")).length === 1,
        "PS-8: a corroboration shows the document, the date, who checked and what the check covered, on a Core rail");
      // A document nobody outside the scheme can open is not an audit a reader can finish, and a
      // claim the corpus gives no source for says so rather than showing the line above it.
      const shut = renderPage(withData(html, d => {
        for (const s of Object.values(d.provenance.sources)) s.access = "participant_only";
        delete d.provenance.claims[`${U("R10")}#wsud`];
      }));
      const r10s = bodyOf(cardOf(shut.html(), "code-R10"));
      ok(/participants only: the link may not open the text/.test(r10s)
        && rowOf(blockOf(r10s, "Facts"), "Required (WSUD)").includes("The rule behind this requirement names no source document in the corpus."),
        "PS-8: a participant-only document is flagged as one a reader may not be able to open, and a claim with no source says so instead of borrowing one");
      // The conflict register is the only place the corpus says a source has been overtaken.
      const disputed = renderPage(withData(html, d => {
        d.conflicts = {
          [U("R10")]: [{ id: "fixture-overtaken", status: "superseded", question: "Which fixture edition applies?" }],
          [U("R11")]: [{ id: "fixture-open", status: "unresolved", question: "Which fixture deadline applies?" }],
        };
      }));
      const dOut = disputed.html();
      ok(bodyOf(cardOf(dOut, "code-R10")).includes("A source behind this record has been overtaken.")
        && bodyOf(cardOf(dOut, "code-R10")).includes("Which fixture edition applies?")
        && bodyOf(cardOf(dOut, "code-R11")).includes("Public sources disagree about this record.")
        && !bodyOf(cardOf(dOut, "code-R05")).includes("conflict register")
        && !bodyOf(cardOf(out8, "code-R10")).includes("conflict register"),
        "PS-8: a record the register says rests on an overtaken source, or that sources disagree about, says so; a record it does not name says nothing");
      // The corpus's own markers become a marker, with the record's note left as its own text.
      // Nothing the record does not mark is marked, and the collapsed card is untouched. R05 is the
      // unmarked card: its own words may carry markers after a re-check (2026-10-19 marked one action
      // [Inference]), so the page copy takes them out first and the negative case is always tested.
      const unmark = s => typeof s === "string" ? s.replace(/\s*\[(Inference|Unverified|Speculation)\b[^\]]*\]/g, "") : s;
      const marked = renderPage(withData(html, d => {
        entry(d, "R07").summary = "Fixture opening sentence that is long enough to stand alone. Later [Inference: a fixture guess] and [Unverified] and [Speculation].";
        entry(d, "R07").caveat = "Fixture caveat [Unverified].";
        const r05 = entry(d, "R05");
        for (const k of ["summary", "caveat"]) if (k in r05) r05[k] = unmark(r05[k]);
        r05.triggers = r05.triggers.map(unmark); r05.actions = r05.actions.map(unmark);
        r05.retry = { ...r05.retry, rule: unmark(r05.retry.rule) };
        r05.facts = { ...r05.facts, applies_to: unmark(r05.facts.applies_to), return_windows: r05.facts.return_windows.map(w => ({ ...w, deadline: unmark(w.deadline) })) };
        if (r05.currency.effective_note) r05.currency = { ...r05.currency, effective_note: unmark(r05.currency.effective_note) };
        r05.basis = { ...r05.basis, sources: unmark(r05.basis.sources) };
      }));
      const r07m = cardOf(marked.html(), "code-R07");
      ok(bodyOf(r07m).includes('<span class="mk mk-inference" title="Orca\'s inference, not a statement any source makes">Inference</span> a fixture guess')
        && bodyOf(r07m).includes('<span class="mk mk-unverified" title="not confirmed against a source">Unverified</span>')
        && bodyOf(r07m).includes('<span class="mk mk-speculation"')
        && !barOf(r07m).includes('class="mk ') && !bodyOf(cardOf(marked.html(), "code-R05")).includes('class="mk '),
        "PS-8 markers: [Inference], [Speculation] and [Unverified] render as a marker with the record's own note beside them, only in the opened card, and only where the record marks them");

      // Search, the rate filters and keyboard access still work on the new cards.
      // Every other card's searchable words lose their mentions of R10 first (a re-check may name R10
      // in all of them, as 2026-10-19 did), so the filter has something to leave out.
      const noR10 = s => typeof s === "string" ? s.replace(/R10\b/g, "the unauthorized code") : s;
      const pq = renderPage(withData(html, d => {
        for (const e of d.entries) if (e.id !== "R10") {
          e.name = noR10(e.name); e.summary = noR10(e.summary); if ("caveat" in e) e.caveat = noR10(e.caveat);
          e.triggers = e.triggers.map(noR10); e.actions = e.actions.map(noR10); e.facts = { ...e.facts, applies_to: noR10(e.facts.applies_to) };
        }
      }));
      pq.handlers["q input"]({ target: { value: "R10" } });
      const qOut = pq.html();
      ok(qOut.includes('id="code-R10"') && /^1 of \d+ codes$/.test(pq.el("count").textContent), `search: typing R10 filters the list to R10 (${pq.el("count").textContent})`);
      pq.handlers["q input"]({ target: { value: "" } });
      pq.handlers["rateRow click"]({ target: { closest: () => ({ dataset: { k: "unauth" } }) } });
      const shown = [...pq.html().matchAll(/data-id="([^"]+)" id="code-/g)].map(m => m[1]);
      ok(shown.length > 0 && shown.every(id => (entry(pageData, id).facts.counts_toward || []).includes("unauth")) && shown.length < codeCards.length, `rate filter: the unauthorized rate shows only the codes that count toward it (${shown.join(", ")})`);
      const bars = outT.split('<button class="bar').slice(1).map(s => s.slice(0, s.indexOf("</button>")));
      ok(bars.length === codeCards.length + pageData.facts.filter(f => !f.id.includes("@")).length && bars.every(b => b.includes('aria-expanded="') && !b.includes("<button") && !b.includes("<a ")),
        "keyboard: every card still opens from one native button, with no link or button nested inside it");
      ok(!/\bfetch\s*\(|XMLHttpRequest|WebSocket|EventSource|sendBeacon|\bimport\s*\(|new Image|\.src\s*=|<script[^>]+src=/.test(pt.script + html.slice(html.lastIndexOf("<script>"))),
        "page script: makes no network call and loads nothing");

      // 7b. PS-11: one fixture per way a boundary is derived, and one record that must stay clean.
      // Each case is set on a different code, so a failure names the detector that broke.
      const Bd = clone(F);
      // (a) the code's own eligibility narrows it: a consumer debit, on a rail that carries both
      // directions, so the reader has to know the account type and which way the entry ran.
      Bd[P.code("R05")].applies_to = { direction: "debit", account_type: "consumer", transaction_types: [], excludes: [], text: "consumer debit, self-test fixture" };
      // (b) an eligibility condition on a Rule the code is governed_by, excluding one type.
      Bd[P.core("rule.fixture-eligibility")] = make("rule.fixture-eligibility", "Rule", "Self-test eligibility condition", {
        statement: "Self-test fixture rule.", rests_on: "rule",
        parameters: { eligibility: { direction: "any", account_type: "any", transaction_types: [], excludes: [web], text: "every entry except a self-test WEB entry" } },
      });
      Bd[P.code("R07")].relations.push({ type: "governed_by", to: U("rule.fixture-eligibility") });
      // (c) an effective date that has not arrived at the corpus snapshot.
      Bd[P.code("R08")].currency.effective_since = "2030-01-01";
      // (d) a caveat that names a call somebody else makes, and says no text settles it.
      Bd[P.code("R10")].caveat = "Whether a given entry falls inside this code is the receiving institution's own judgement, and the fixture texts do not define it.";
      // (e) nothing to qualify: the answer must stay clean.
      Bd[P.code("R29")].caveat = "Two banking days is the whole of it, and the fixture texts say so.";
      const Br = run(Bd);
      const bj = Br.code === 0 ? JSON.parse(Br.out("corpus.json")) : null;
      const bnd = id => (bj.entries.find(e => e.id === id) || {}).boundaries || [];
      ok(Br.code === 0, `PS-11: the boundary fixture builds${Br.code === 0 ? "" : `: ${Br.text.trim().split("\n").slice(0, 3).join(" | ")}`}`);
      if (Br.code === 0) {
        const b05 = bnd("R05");
        ok(b05.length === 2 && b05.every(b => b.kind === "scope" && b.from === "applies_to")
          && b05.some(b => /consumer account or a business account/.test(b.needs)) && b05.some(b => /debit or a credit/.test(b.needs))
          && b05.every(b => b.detail.includes("consumer debit, self-test fixture")),
          `PS-11 applies_to: a consumer debit asks the reader for the account type and the direction, quoting the record's own scope line (${b05.map(b => b.label).join(", ") || "none"})`);
        const b07 = bnd("R07").filter(b => b.kind === "eligibility");
        ok(b07.length === 1 && b07[0].from === U("rule.fixture-eligibility") && /which transaction type/.test(b07[0].needs) && /every entry except a self-test WEB entry/.test(b07[0].detail),
          `PS-11 eligibility: a condition on the governing Rule is read from that Rule and names it (${b07[0]?.detail || "none"})`);
        const b08 = bnd("R08").filter(b => b.kind === "window");
        // D5: the corpus snapshot is the build date (DATE, this run's ORCA_BUILD_DATE), not the
        // rail's own meta.snapshot.
        ok(b08.length === 1 && b08[0].from === "currency.effective_since" && /the date of the payment/.test(b08[0].needs) && b08[0].detail.includes("2030-01-01") && b08[0].detail.includes(DATE),
          `PS-11 window: a date that has not arrived asks the reader for the payment date and names both dates (${b08[0]?.detail || "none"})`);
        const b10 = bnd("R10").filter(b => b.kind === "judgement");
        ok(b10.length === 1 && b10[0].from === "caveat" && /whose terms decide it/.test(b10[0].needs) && b10[0].detail === Bd[P.code("R10")].caveat,
          `PS-11 caveat: a named judgement becomes a boundary whose detail is the record's own sentence, unchanged (${b10[0]?.needs || "none"})`);
        ok(bnd("R29").length === 0 && bnd("R11").length === 0,
          `PS-11 clean: a record with nothing to qualify carries an empty list and is not weakened (R29 ${bnd("R29").length}, R11 ${bnd("R11").length})`);
        // A caveat that mentions the same words without saying the answer turns on them is not a
        // boundary: the topic alone never fires.
        const Nb = clone(Bd);
        Nb[P.code("R29")].caveat = "The institution rules on fraud and sanctions cases within two banking days, and the fixture texts set that out in full.";
        const Nr = run(Nb);
        const n29 = Nr.code === 0 ? (JSON.parse(Nr.out("corpus.json")).entries.find(e => e.id === "R29").boundaries || []) : null;
        ok(Nr.code === 0 && n29.length === 0, `PS-11: a caveat that names fraud and sanctions but says the texts settle it raises no boundary (${n29 ? n29.length : "build failed"})`);
        // The page: a few words on the collapsed bar, the whole list behind the fold, nothing at
        // all on a record with no boundary.
        const bh = Br.out(`${RAIL}/index.html`);
        const pb = renderPage(bh);
        const outB = pb.html();
        const c05 = cardOf(outB, "code-R05"), c10 = cardOf(outB, "code-R10"), c29 = cardOf(outB, "code-R29");
        ok(/<span class="chip lim"[^>]*>Depends on the account type \+1<\/span>/.test(barOf(c05)) && !barOf(c05).includes("consumer debit, self-test fixture"),
          "PS-11 card: the collapsed bar carries a few words, not the detail");
        const blk05 = bodyOf(c05);
        ok(blk05.includes("<h3>What Orca cannot determine</h3>") && (blk05.match(/Orca cannot determine /g) || []).length === 2
          && blk05.includes("read from applies_to") && blk05.indexOf("<h3>What Orca cannot determine</h3>") > blk05.indexOf("<h3>Do this</h3>") && blk05.indexOf("<h3>What Orca cannot determine</h3>") < blk05.indexOf("<h3>Retry"),
          "PS-11 card: the body lists both questions with the field each was read from, between Do this and Retry");
        ok(bodyOf(c10).includes(esc(Bd[P.code("R10")].caveat)) && barOf(c10).includes("Depends on your bank's own terms"),
          "PS-11 card: a caveat boundary shows the record's own sentence behind the fold");
        ok(!c29.includes("chip lim") && !c29.includes("What Orca cannot determine"),
          "PS-11 card: a record with no boundary shows no chip and no block, so a clear answer is not weakened");
        const bfact = cardOf(outB, "fact-return");
        ok(!/Depends on/.test(barOf(bfact)) || bodyOf(bfact).includes("<h3>What Orca cannot determine</h3>"),
          "PS-11 rail fact: a chip on the bar is always matched by the block in the body");
      }
    }
    // 8. PS-1 search on the rail index, without a browser: the index page's own script runs against
    // a stand-in document. The index holds every current code and fact once, under the same trust
    // badge its rail page shows; results link to anchors that exist; filters narrow; nothing is fetched.
    if (A.code === 0) {
      const home = A.out("index.html");
      const IXJ = /<script type="application\/json" id="orca-index">([\s\S]*?)<\/script>/.exec(home);
      const IX = IXJ ? JSON.parse(IXJ[1]) : null;
      const pub = JSON.parse(A.out("corpus.json"));
      const uidOf = i => `${IX.rails[IX.recs[i][0]][0]}:${IX.recs[i][2]}`;
      const want = [...pub.entries.filter(e => !e.id.includes("@")).map(e => e.uid), ...pub.facts.filter(f => !f.id.includes("@")).map(f => f.uid)].sort();
      ok(IX && JSON.stringify(IX.recs.map((r, i) => uidOf(i)).sort()) === JSON.stringify(want), `search index: holds every current code and rail fact of corpus.json once, and nothing else (${IX ? IX.recs.length : 0} of ${want.length})`);
      const railOut = renderPage(A.out(`${RAIL}/index.html`)).html();
      const card = anchor => railOut.split("<article").find(a => a.includes(`id="${anchor}"`)) || "";
      const badge = anchor => { const c = card(anchor); return (/<span class="tier tk-([a-z]+)">([^<]*)<\/span>/.exec(c.slice(0, c.indexOf("</button>"))) || []).slice(1).join(" "); };
      const ours = IX ? IX.recs.filter(r => IX.rails[r[0]][0] === RAIL) : [];
      const tierOff = ours.filter(r => `${IX.tiers[r[8]][0]} ${IX.tiers[r[8]][1]}` !== badge(`${r[1] ? "fact" : "code"}-${r[2]}`));
      ok(ours.length > 0 && !tierOff.length, `search index: every result carries the same PS-2 trust badge as its card on the rail page (${ours.length} records)${tierOff.length ? `; differs on ${tierOff.map(r => r[2]).join(", ")}` : ""}`);
      const script = home.slice(home.lastIndexOf("<script>") + 8, home.lastIndexOf("</script>"));
      ok(!/\bfetch\s*\(|XMLHttpRequest|WebSocket|EventSource|sendBeacon|\bimport\s*\(|new Image|\.src\s*=|<script[^>]+src=/.test(home.slice(home.indexOf("<script"))), "search page: its script makes no network call and loads nothing");
      const handlers = {}, els = new Map();
      const el = id => els.get(id) || els.set(id, { id, value: "", hidden: true, innerHTML: "", textContent: id === "orca-index" ? IXJ[1] : "",
        insertAdjacentHTML(p, s) { this.innerHTML += s; }, addEventListener: (t, f) => { handlers[`${id} ${t}`] = f; }, focus() {}, querySelectorAll: () => [] }).get(id);
      runInNewContext(script, { document: { getElementById: el }, setTimeout: f => f(), clearTimeout() {}, console });
      const type = q => { el("q").value = q; handlers["q input"](); return el("hits").innerHTML; };
      const hrefs = h => [...h.matchAll(/<a class="hit" href="([^"]+)"/g)].map(m => m[1]);
      const r10 = type("R10");
      ok(!el("find").hidden && hrefs(r10)[0] === `${RAIL}/index.html#code-R10` && r10.includes('<span class="tier tk-'), `search page: the box shows, and the code R10 is the first result, linked to its PS-10 anchor with its tier badge (${hrefs(r10)[0]})`);
      const anchors = new Set([...railOut.matchAll(/\sid="((?:code|fact)-[^"]+)"/g)].map(m => m[1]));
      ok(ours.every(r => anchors.has(`${r[1] ? "fact" : "code"}-${r[2]}`)), "search page: every record's result link lands on an anchor that exists on its rail page");
      const fr = type("unauthorized debit");
      ok(hrefs(fr).length > 0 && hrefs(fr).length <= 10 && /matching record/.test(el("count").textContent), `search page: a plain phrase lists matches, best first, ten at a time (${el("count").textContent})`);
      el("f-type").value = String(IX.types.indexOf("Rail facts"));
      handlers["f-type change"]();
      ok(hrefs(el("hits").innerHTML).length > 0 && hrefs(el("hits").innerHTML).every(h => h.includes("#fact-")), "search page: the record type filter narrows the results to rail facts");
      el("f-tier").value = "verified";
      handlers["f-tier change"]();
      ok(/Nothing matches with these filters/.test(el("hits").innerHTML), "search page: filters that exclude everything say so");
    }
    if (St.code === 0) {
      const ps = renderPage(St.out(`${RAIL}/index.html`), "#code-R11");
      const card = ps.html().split("<article").find(a => a.includes('id="code-R11"')) || "";
      ok(card.includes("check over 24 months old") && card.includes("Check gone stale") && card.includes("Stored status: corroborated"), "stale: the rail page shows a stale record as a draft, says why, and names its stored status");
      const bar = card.slice(card.indexOf('<button class="bar'), card.indexOf("</button>"));
      ok(card.includes('data-tier="draft"') && bar.includes('<span class="tier tk-draft">Draft: secondary check over 24 months old</span>') && card.includes('<h3>Retry<span class="tt tk-draft"'),
        "PS-2 stale: the collapsed card and the retry heading say the check is over 24 months old, and the card looks like a draft");
      const sx = JSON.parse(/<script type="application\/json" id="orca-index">([\s\S]*?)<\/script>/.exec(St.out("index.html"))[1]);
      const s11 = sx.recs.find(r => r[1] === 0 && r[2] === "R11");
      ok(s11 && sx.tiers[s11[8]].join("|") === "draft|Draft: secondary check over 24 months old|draft", `PS-1 stale: the search index gives a stale record the rail page's draft badge and files it under draft for the tier filter (${s11 ? sx.tiers[s11[8]].join("|") : "missing"})`);
    }
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
  console.log(fails ? `build --self-test: ${fails} failure(s)` : "build --self-test: all passed");
  return fails ? 1 : 0;
}

// A small rail in Orca Core form that the PS-6 history self-test writes itself, so what the change
// list should say is known exactly. Until D6 step 4 (2026-10-12) this rail was in the pre-Core shape
// (oldFormFixture); that shape no longer builds. Four codes in the states the test uses: the first is
// edited, the second is corroborated, the other two are live drafts. All four are governed by one
// window Rule, whose own check is worded as the 2026-09 migration wrote it, because the build refuses
// Core corroborations of which none reads as carried (carryCheck). A second RuleSource is cited by
// nothing yet, so a check added against it is a source added and no file added. Nothing links
// outside the rail, and meta.json names no brief (the key is optional). Returns repo-relative path ->
// record.
function coreFixture(rail, date) {
  const U = id => `${rail}:${id}`;
  const cur = (status, corroboration = []) => ({ effective_since: "2020-01-01", effective_to: null, effective_note: "Self-test fixture.", source_edition: "Self-test fixture", last_verified: null, verified_by: null, status, superseded_by: null, corroboration });
  const env = (id, cls, name, more, confidence = "medium", currency = cur("draft")) => ({ uid: U(id), id, rail, class: cls, name, ...more, basis: { sources: "Self-test fixture.", confidence }, currency });
  const src = (id, name, url) => env(id, "RuleSource", name, { summary: "Self-test fixture source.", publisher: "Self-test", url, source_class: "secondary", kind: "fixture", edition: "fixture", access: "open", consulted_on: date, relations: [] }, "low");
  const check = (notes) => [{ source: U("src.code-list"), checked_on: date, checked_by: "self-test", notes }];
  const code = (id, status, confidence) => env(id, "ReasonCode", `Self-test Core code ${id}`, {
    group: "administrative", summary: `Self-test fixture summary for ${id}.`, triggers: ["Self-test fixture trigger."], actions: ["Self-test fixture action."],
    retry: { allowed: false, guidance: "Self-test fixture retry guidance." },
    applies_to: { direction: "any", account_type: "any", transaction_types: [], excludes: [], text: "Self-test fixture" },
    caveat: null,
    relations: [{ type: "raised_in", to: U("exc.return") }, { type: "returned_by", to: U("role.receiving-institution") }, { type: "governed_by", to: U("rule.return-window") }],
  }, confidence, cur(status, status === "corroborated" ? check("Self-test fixture check.") : []));
  const codes = [["T01", "draft", "medium"], ["T02", "corroborated", "medium"], ["T03", "draft", "medium"], ["T04", "draft", "low"]];
  const at = (folder, r) => [`corpus/${rail}/${folder}/${r.id}.json`, r];
  return Object.fromEntries([
    [`corpus/${rail}/meta.json`, { uid: U(`rail.${rail}`), id: `rail.${rail}`, class: "Rail", rail, name: "Self-test Core rail", governing_authority: "Self-test fixture", record_label: "Return Reason Codes", snapshot: date, known_gaps: [] }],
    at("core", src("src.code-list", "Self-test code list", "https://selftest.invalid/code-list")),
    at("core", src("src.history", "Self-test history source", "https://selftest.invalid/history")),
    at("core", env("role.receiving-institution", "Role", "Receiving institution", { summary: "Self-test fixture role.", kind: "institution", relations: [] })),
    at("core", env("exc.return", "Exception", "Return", { summary: "Self-test fixture exception.", money_moves: true, outcome: "Self-test fixture outcome.", relations: [] })),
    at("core", env("rule.return-window", "Rule", "Self-test return window", {
      statement: "Self-test fixture rule.", rests_on: "rule", facet: "return",
      parameters: { time_window: { count: 2, unit: "banking_day", from: "settlement_date", text: "within 2 banking days" } },
      relations: [{ type: "part_of", to: U("exc.return") }, { type: "binds", to: U("role.receiving-institution") }, { type: "sourced_from", to: U("src.code-list"), section: "self-test section 1" }],
    }, "medium", cur("corroborated", check(`Carried over by the 2026-09 Orca Core migration from ${U("T01")}, whose check confirmed this fixture window.`)))),
    ...codes.map(([id, s, c]) => at("reason-codes", code(id, s, c))),
  ]);
}
function writeFixture(root, files) { for (const [rel, r] of Object.entries(files)) { mkdirSync(dirname(join(root, rel)), { recursive: true }); writeFileSync(join(root, rel), JSON.stringify(r, null, 2) + "\n"); } }

// ---------- --self-test, part 2: the write scripts on a copy of the repo ----------
// Runs new.mjs, corroborate.mjs and verify.mjs against a temporary copy of the repo's own corpus,
// on us-ach (in Orca Core form, like every rail), then builds the copy with this script. Nothing in the repo changes. One call is made the way an unattended watch makes it
// (node -e with process.chdir and import), since a watch cannot use a cd chain.
function scriptsSelfTest() {
  let fails = 0;
  const ok = (cond, label) => { console.log(`${cond ? "PASS" : "FAIL"} ${label}`); if (!cond) fails++; };
  const RAIL = "us-ach", DATE = realCorpusBuildDate(); // the real corpus is built here, so today's date, not a fixed past one
  const dir = mkdtempSync(join(tmpdir(), "orca-scripts-selftest-"));
  try {
    for (const f of ["scripts", "schema", "site", "corpus", "docs", "LICENSE-DATA.md"]) cpSync(f, join(dir, f), { recursive: true });
    const read = p => JSON.parse(readFileSync(join(dir, p), "utf8"));
    const write = (p, r) => writeFileSync(join(dir, p), JSON.stringify(r, null, 2) + "\n");
    const has = p => existsSync(join(dir, p));
    const sh = (script, args) => {
      const res = spawnSync(process.execPath, [`scripts/${script}`, ...args], { cwd: dir, env: { ...process.env, ORCA_BUILD_DATE: DATE }, encoding: "utf8" });
      return { code: res.status, text: `${res.stdout || ""}${res.stderr || ""}`.trim() };
    };
    // The unattended watch form: node -e "process.chdir('<worktree>'); import('<worktree>/scripts/<x>.mjs')" <args>
    const shE = (script, args) => {
      const res = spawnSync(process.execPath, ["-e", `process.chdir(${JSON.stringify(dir)}); import(${JSON.stringify(join(dir, "scripts", script))})`, ...args], { encoding: "utf8" });
      return { code: res.status, text: `${res.stdout || ""}${res.stderr || ""}`.trim() };
    };
    const build = () => sh("build.mjs", []);
    const first = t => t.split("\n")[0];
    const lastLine = t => t.split("\n").filter(l => l.startsWith("Built ")).at(-1) || t.split("\n").slice(0, 3).join(" | ");
    const refused = (label, res, expect) => ok(res.code === 1 && res.text.includes(expect), `refused: ${label} (${first(res.text)})`);
    const code = id => `corpus/${RAIL}/reason-codes/${id}.json`, core = id => `corpus/${RAIL}/core/${id}.json`;
    const srcCount = () => readdirSync(join(dir, "corpus", RAIL, "core")).filter(f => f.startsWith("src.")).length;

    const b0 = build();
    ok(b0.code === 0, `copy of the repo builds before any script runs (${lastLine(b0.text)})`);
    if (b0.code !== 0) return 1;

    // new.mjs: a Core ReasonCode on a Core rail, made the way a watch makes it.
    const n1 = shE("new.mjs", [RAIL, "R99", "Self-test return reason", "administrative"]);
    const r99 = n1.code === 0 ? read(code("R99")) : null;
    ok(n1.code === 0 && r99.class === "ReasonCode" && r99.currency.status === "draft" && r99.currency.effective_to === null && !("facts" in r99) && r99.relations.length === 3, `new.mjs (called through node -e) writes a draft Core ReasonCode on ${RAIL} (${first(n1.text)})`);
    if (n1.code !== 0) return 1;
    const nb = build();
    ok(nb.code === 1 && nb.text.includes("us-ach/reason-codes/R99.json"), "build refuses the unfilled skeleton and names it");
    // Fill it as a drafter would, taking the window links from R01.
    const r01 = read(code("R01"));
    const pick = t => r01.relations.find(l => l.type === t);
    Object.assign(r99, {
      summary: "Self-test fixture summary.", triggers: ["Self-test fixture trigger."], actions: ["Self-test fixture action."],
      retry: { allowed: false, guidance: "Self-test fixture guidance." },
      applies_to: { direction: "any", account_type: "any", transaction_types: [], excludes: [], text: "Self-test fixture" },
      relations: [{ type: "raised_in", to: pick("raised_in").to }, { type: "returned_by", to: pick("returned_by").to }, { type: "governed_by", to: pick("governed_by").to }],
      basis: { sources: "Self-test fixture.", confidence: "low" },
    });
    Object.assign(r99.currency, { effective_since: "2026-10-01", effective_note: "Approved 2026-09-19; in force 2026-10-01 (self-test fixture).", source_edition: "Self-test fixture" });
    write(code("R99"), r99);
    const b1 = build();
    const pub = () => JSON.parse(readFileSync(join(dir, "dist", "corpus.json"), "utf8")).entries.find(e => e.uid === `${RAIL}:R99`);
    ok(b1.code === 0 && pub().currency.status === "draft" && pub().facts.return_windows.length === 1, `the filled draft builds and publishes with its window (${b1.code === 0 ? JSON.stringify(pub().facts.return_windows[0]) : first(b1.text)})`);

    // corroborate.mjs: a new URL creates a draft RuleSource and the entry names its uid.
    const URL1 = "https://selftest.invalid/ach-return-guide.pdf";
    const before = srcCount();
    const c1 = sh("corroborate.mjs", [RAIL, "R99", URL1, "secondary", "Self-test ACH Return Guide", "self-test", "Confirms the 2 banking day window for the self-test code."]);
    const k1 = c1.code === 0 ? read(code("R99")).currency.corroboration : [];
    const s1 = k1.length && has(core(k1[0].source.split(":")[1])) ? read(core(k1[0].source.split(":")[1])) : null;
    ok(c1.code === 0 && k1.length === 1 && Object.keys(k1[0]).join() === "source,checked_on,checked_by,notes" && s1?.class === "RuleSource" && s1.url === URL1 && s1.source_class === "secondary" && s1.name === "Self-test ACH Return Guide" && s1.currency.status === "draft" && srcCount() === before + 1,
      `corroborate.mjs on a Core code appends { source, checked_on, checked_by, notes } and creates the draft RuleSource ${k1[0]?.source} (${first(c1.text)})`);
    const b2 = build();
    const p2 = b2.code === 0 ? pub() : null;
    ok(b2.code === 0 && p2.currency.status === "corroborated" && p2.currency.corroboration[0].source_url === URL1 && p2.currency.corroboration[0].source_title === "Self-test ACH Return Guide" && p2.source_class === "secondary", `the build passes and publishes the check with URL, class and title expanded from the RuleSource (${lastLine(b2.text)})`);
    refused("the same URL again without --replace", sh("corroborate.mjs", [RAIL, "R99", URL1, "secondary", "Self-test ACH Return Guide", "self-test", "Confirms the window."]), "already cites");
    const c3 = sh("corroborate.mjs", [RAIL, "R99", URL1, "secondary", "Self-test ACH Return Guide", "self-test", "Re-read: confirms the 2 banking day window.", "--replace"]);
    const k3 = read(code("R99")).currency.corroboration;
    ok(c3.code === 0 && k3.length === 1 && k3[0].notes.startsWith("Re-read") && k3[0].source === k1[0]?.source && srcCount() === before + 1, `--replace updates the one entry and reuses the RuleSource (${first(c3.text)})`);
    refused("--replace on a URL the record does not cite", sh("corroborate.mjs", [RAIL, "R99", "https://selftest.invalid/other", "secondary", "Other", "self-test", "Note.", "--replace"]), "nothing to replace");
    // A URL the rail already has a RuleSource for: the entry names that RuleSource, and no file is added.
    const known = read(core(r01.currency.corroboration[0].source.split(":")[1]));
    const c4 = sh("corroborate.mjs", [RAIL, "R99", known.url, known.source_class, "A different title for the same document", "self-test", "Confirms the 2 banking day window."]);
    const k4 = read(code("R99")).currency.corroboration;
    ok(c4.code === 0 && k4.length === 2 && k4[1].source === known.uid && srcCount() === before + 1, `a URL the rail already holds reuses ${known.uid} and keeps its title (${c4.text.split("\n").join(" | ")})`);
    const other = ["authoritative_primary", "public_primary", "secondary"].find(c => c !== known.source_class);
    refused("a class that disagrees with the RuleSource's", sh("corroborate.mjs", [RAIL, "R01", known.url, other, known.name, "self-test", "Note.", "--replace"]), `records ${known.url} as ${known.source_class}`);
    refused("an out-of-record phrase in the note", sh("corroborate.mjs", [RAIL, "R99", "https://selftest.invalid/b", "secondary", "B", "self-test", "Checked in this session."]), "out-of-record phrase");
    refused("a quotation mark in the note", sh("corroborate.mjs", [RAIL, "R99", "https://selftest.invalid/b", "secondary", "B", "self-test", "Says \"returned\"."]), "quotation mark");
    refused("an em dash in the note", sh("corroborate.mjs", [RAIL, "R99", "https://selftest.invalid/b", "secondary", "B", "self-test", "Confirms \u2014 the window."]), "em dash");
    refused("an em dash in a new RuleSource title", sh("corroborate.mjs", [RAIL, "R99", "https://selftest.invalid/b", "secondary", "B \u2014 guide", "self-test", "Confirms the window."]), "em dash");
    refused("a URL that is not http(s)", sh("corroborate.mjs", [RAIL, "R99", "ftp://selftest.invalid/b", "secondary", "B", "self-test", "Note."]), "real http(s) URL");
    refused("a RuleSource as the record", sh("corroborate.mjs", [RAIL, known.id, "https://selftest.invalid/b", "secondary", "B", "self-test", "Note."]), "is a RuleSource");
    ok(srcCount() === before + 1, "no refusal wrote a RuleSource");
    const b3 = build();
    ok(b3.code === 0, `the build passes after the corroborations (${lastLine(b3.text)})`);

    // Decision (b): the real corpus holds codes whose every check predates the 2026-10-04 source rules.
    // One fresh corroborate.mjs check clears the label with no other step, and no status moves.
    {
      const ents = () => JSON.parse(readFileSync(join(dir, "dist", "corpus.json"), "utf8")).entries;
      const preN = t => Number((/pre-rules: (\d+) corroborated records in the verification queue/.exec(t) || [])[1]);
      // The re-checks of decision (a) clear the label from the real corpus over time, so the copy
      // ages one corroborated code's check dates itself rather than depending on one still being old.
      const pick = b3.code === 0 ? ents().find(e => e.rail === RAIL && e.currency.status === "corroborated" && e.effective_status === "corroborated" && !e.id.includes("@") && !["R01", "R99"].includes(e.id)) : null;
      if (pick) { const f = read(code(pick.id)); for (const k of f.currency.corroboration) k.checked_on = "2026-09-15"; write(code(pick.id), f); }
      const b3a = pick ? build() : b3;
      const old = pick && b3a.code === 0 ? ents().find(e => e.uid === pick.uid && e.pre_rules_check === true && e.effective_status === "corroborated") : null;
      ok(!!old && ents().find(e => e.uid === `${RAIL}:R99`).pre_rules_check === false,
        `pre-rules: the copy holds ${old ? old.uid : "no us-ach code"} resting only on checks before ${PRE_RULES_CUTOFF}, and R99, checked today, does not carry the label`);
      if (old) {
        const c5 = sh("corroborate.mjs", [RAIL, old.id, "https://selftest.invalid/fresh-check", "secondary", "Self-test fresh check", "self-test", "Confirms the meaning and the return window for the self-test."]);
        const b6 = build();
        const now = b6.code === 0 ? ents().find(e => e.uid === old.uid) : null;
        ok(c5.code === 0 && b6.code === 0 && now.pre_rules_check === false && now.currency.status === old.currency.status && now.effective_status === old.effective_status && preN(b6.text) === preN(b3a.text) - 1,
          `pre-rules: one corroborate.mjs check today clears ${old.uid} (status ${now ? now.currency.status : "?"} kept), and the build line counts ${preN(b3a.text)} then ${preN(b6.text)} (${first(c5.text)})`);
      }
    }

    // verify.mjs on a Core code (human only in the repo; here on the copy), then corroboration refuses it.
    const v1 = sh("verify.mjs", [RAIL, "R99", "Self-test edition", "Self-test human"]);
    const v99 = read(code("R99"));
    ok(v1.code === 0 && v99.currency.status === "verified" && v99.currency.verified_by === "Self-test human" && v99.currency.effective_to === null, `verify.mjs works on a Core ReasonCode (${first(v1.text)})`);
    refused("corroborating a verified record", sh("corroborate.mjs", [RAIL, "R99", "https://selftest.invalid/c", "secondary", "C", "self-test", "Note."]), "already verified");
    const b4 = build();
    ok(b4.code === 0 && pub().currency.status === "verified", `the build passes with the verified Core code (${lastLine(b4.text)})`);

    // Dated id on a Core code (an unpublished project note step 3): the old meaning keeps R99@2028-03-17, a new draft takes R99.
    const old = read(code("R99"));
    Object.assign(old, { id: "R99@2028-03-17", uid: `${RAIL}:R99@2028-03-17` });
    // The old meaning has been in force a while by the time it is superseded; effective_since and
    // effective_to move out of the future they were drafted with a few lines up, or a superseded
    // record with a typed future date would be refused (change calendar decision 1's own
    // refusal). The note still names the real date this fixture is narrating.
    Object.assign(old.currency, { status: "superseded", superseded_by: "R99", effective_since: "2022-01-01", effective_to: "2026-01-01", effective_note: `${old.currency.effective_note} Superseded on 2028-03-17 by R99 (https://selftest.invalid/change).` });
    write(code("R99@2028-03-17"), old);
    rmSync(join(dir, code("R99")));
    const n2 = sh("new.mjs", [RAIL, "R99", "Self-test return reason, new meaning", "administrative"]);
    const r99b = read(code("R99"));
    for (const k of ["summary", "triggers", "actions", "retry", "applies_to", "relations", "basis"]) r99b[k] = old[k];
    Object.assign(r99b.currency, { effective_since: "2028-03-17", effective_note: "Approved 2026-09-19; in force 2028-03-17 (self-test fixture).", source_edition: "Self-test fixture" });
    write(code("R99"), r99b);
    const b5 = build();
    ok(n2.code === 0 && b5.code === 0, `a Core code's dated id: R99@2028-03-17 superseded by a new draft R99 builds (${lastLine(b5.text)})`);
    write(code("R99"), { ...r99b, currency: { ...r99b.currency, effective_since: "2028-03-18" } });
    const b5x = build();
    write(code("R99"), r99b);
    ok(b5x.code === 1 && b5x.text.includes("must have effective_since 2028-03-17"), "and the build refuses the pair when the dates disagree");

    // new.mjs: a Core Rule with a known end, its successor, and the rename on the day it changes.
    const n3 = sh("new.mjs", [RAIL, "rule.self-test-entry-limit", "Self-test per entry limit"]);
    const lim = has(core("rule.self-test-entry-limit")) ? read(core("rule.self-test-entry-limit")) : null;
    ok(n3.code === 0 && lim?.class === "Rule" && lim.currency.status === "draft" && lim.relations[0]?.type === "sourced_from", `new.mjs writes a draft Core Rule into core/ (${first(n3.text)})`);
    if (!lim) return 1;
    const role = pick("returned_by").to;
    const fillRule = (r, since, to, amount, more = []) => Object.assign(r, {
      statement: "Self-test fixture statement.", rests_on: "rule", facet: "limits",
      parameters: { limit: { amount, currency: "USD", per: "entry", text: `${amount} USD per entry (self-test)` } },
      relations: [{ type: "sourced_from", to: known.uid, section: "self-test" }, { type: "binds", to: role }, ...more],
      basis: { sources: "Self-test fixture.", confidence: "low" },
      currency: { ...r.currency, effective_since: since, effective_to: to, effective_note: "Self-test fixture.", source_edition: "Self-test fixture" },
    });
    write(core("rule.self-test-entry-limit"), fillRule(lim, "2022-03-18", "2027-09-17", 1000000));
    const n3b = sh("new.mjs", [RAIL, "rule.self-test-entry-limit-10m", "Self-test per entry limit from 2027-09-17"]);
    if (n3b.code !== 0) { ok(false, `new.mjs successor Rule (${first(n3b.text)})`); return 1; }
    const next = fillRule(read(core("rule.self-test-entry-limit-10m")), "2027-09-17", null, 10000000, [{ type: "supersedes", to: `${RAIL}:rule.self-test-entry-limit` }]);
    write(core("rule.self-test-entry-limit-10m"), next);
    const b6 = build();
    ok(b6.code === 0, `before the date: the Rule with effective_to 2027-09-17 and its draft successor with a supersedes link build (${lastLine(b6.text)})`);
    const cur = read(core("rule.self-test-entry-limit"));
    Object.assign(cur, { id: "rule.self-test-entry-limit@2027-09-17", uid: `${RAIL}:rule.self-test-entry-limit@2027-09-17` });
    // effective_to moves out of the future it was drafted with above, for the same reason as the
    // R99 case a few lines up: a superseded record with a typed future date is refused.
    Object.assign(cur.currency, { status: "superseded", superseded_by: "rule.self-test-entry-limit", effective_to: "2026-01-01", effective_note: "Self-test fixture. Superseded on 2027-09-17 by rule.self-test-entry-limit (https://selftest.invalid/change)." });
    write(core("rule.self-test-entry-limit@2027-09-17"), cur);
    Object.assign(next, { id: "rule.self-test-entry-limit", uid: `${RAIL}:rule.self-test-entry-limit` });
    next.relations.find(l => l.type === "supersedes").to = `${RAIL}:rule.self-test-entry-limit@2027-09-17`;
    write(core("rule.self-test-entry-limit"), next);
    rmSync(join(dir, core("rule.self-test-entry-limit-10m")));
    const b7 = build();
    ok(b7.code === 0, `on the date: the old Rule as rule.self-test-entry-limit@2027-09-17, superseded, and the successor under the plain id build (${lastLine(b7.text)})`);

    // new.mjs starts every class the schema holds, with every field that class requires, so a
    // drafter can begin a v1 record today and the build's refusal names a missing value rather
    // than a missing key. The skeletons are removed again, since an unfilled record never builds.
    {
      const CORE_S = JSON.parse(readFileSync("schema/core.schema.json", "utf8"));
      const startable = Object.keys(CORE_S.classes).filter(k => CORE_S.classes[k].prefix && k !== "Rail");
      const missed = [];
      for (const cls of startable) {
        const id = `${CORE_S.classes[cls].prefix}.self-test-new-class`;
        const res = sh("new.mjs", [RAIL, id, `Self-test ${cls}`]);
        const rec = res.code === 0 && has(core(id)) ? read(core(id)) : null;
        const need = [...CORE_S.envelope.required, ...CORE_S.classes[cls].required];
        if (!rec || rec.class !== cls || rec.currency.status !== "draft" || need.some(k => !(k in rec))) missed.push(`${cls} (${first(res.text)})`);
        if (rec) rmSync(join(dir, core(id)));
      }
      ok(!missed.length, `new.mjs starts a draft of every one of the ${startable.length} classes core/ holds, each with every field the schema requires${missed.length ? `; not ${missed.join("; ")}` : ""}`);
    }

    // new.mjs on a rail whose directory holds only its Rail meta.json: every rail is in Core form
    // (D6 step 4), so a Core id is written and starts core/. Until then new.mjs refused a Core id on a
    // rail with no core/, which was in the pre-Core shape. The rail is removed again before the copy
    // is built, since a rail with no record but its meta says nothing.
    {
      const fresh = "selftest-new-rail";
      mkdirSync(join(dir, "corpus", fresh));
      write(`corpus/${fresh}/meta.json`, { uid: `${fresh}:rail.${fresh}`, id: `rail.${fresh}`, class: "Rail", rail: fresh, name: "Self-test new rail", governing_authority: "Self-test fixture", snapshot: DATE });
      const nr = sh("new.mjs", [fresh, "rule.self-test", "Self-test rule"]);
      const made = has(`corpus/${fresh}/core/rule.self-test.json`) ? read(`corpus/${fresh}/core/rule.self-test.json`) : null;
      ok(nr.code === 0 && made?.class === "Rule" && made.currency.status === "draft", `new.mjs: a Core id on a rail with no core/ yet writes a draft Core record and starts core/ (${first(nr.text)})`);
      rmSync(join(dir, "corpus", fresh), { recursive: true, force: true });
    }
    refused("new.mjs: a Core id with a prefix the schema does not have", sh("new.mjs", [RAIL, "law.self-test", "x"]), "<prefix>.<slug>");
    refused("new.mjs: a dated id", sh("new.mjs", [RAIL, "R98@2028-03-17", "x", "administrative"]), "never created here");
    refused("new.mjs: a group the schema does not list", sh("new.mjs", [RAIL, "R98", "x", "nonsense"]), "group must be one of");
    const facts = readdirSync(join(dir, "corpus", RAIL, "profile")).filter(f => f.endsWith(".json") && !f.includes("@"));
    const fp = `corpus/${RAIL}/profile/${facts[0]}`;
    const saved = readFileSync(join(dir, fp));
    rmSync(join(dir, fp));
    const n4 = sh("new.mjs", [RAIL, facts[0].replace(/\.json$/, ""), "Self-test question?"]);
    const nf = has(fp) ? read(fp) : null;
    ok(n4.code === 0 && !!nf && Array.isArray(nf.rules) && !("details" in nf), `new.mjs writes a ${RAIL} fact in the Core view (rules listed, no details)`);
    writeFileSync(join(dir, fp), saved);

    // corroborate.mjs refuses a record in the pre-Core shape rather than writing to it (D6 step 4).
    // Until then it wrote such a record its own URL, class and title entry; the Core entry is shown
    // above on R99. The record is removed again before the copy is built.
    {
      const pre = code("T98");
      write(pre, { uid: `${RAIL}:T98`, id: "T98", rail: RAIL, kind: "reason-code", name: "Self-test pre-Core code", currency: { status: "draft", corroboration: [] } });
      refused("corroborate.mjs: a record in the pre-Core shape", sh("corroborate.mjs", [RAIL, "T98", "https://selftest.invalid/pre-core", "secondary", "Self-test pre-Core source", "self-test", "Confirms the window."]), "is not in Orca Core form");
      ok(read(pre).currency.corroboration.length === 0, "and leaves the record as it was");
      rmSync(join(dir, pre));
    }
    const b8 = build();
    ok(b8.code === 0, `the copy builds at the end (${lastLine(b8.text)})`);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
  console.log(fails ? `scripts self-test: ${fails} failure(s)` : "scripts self-test: all passed");
  return fails ? 1 : 0;
}

// ---------- --self-test, part 3: the PS-6 change history, on a fixture repository ----------
// A repository the test builds itself, so what the change list should say is known exactly.
// Five commits on one small rail in Core form: the corpus arrives, then one commit changes meaning,
// action, deadline, tier, sources and known gaps at once, then one commit reformats and changes
// nothing, then one commit lets a check go stale, then one commit returns that record to Core form.
// Nothing in this repo is touched, and the same tree is built once more with no .git at all, which
// is the case a published tarball is in.
function historySelfTest() {
  let fails = 0;
  const ok = (cond, label) => { console.log(`${cond ? "PASS" : "FAIL"} ${label}`); if (!cond) fails++; };
  // The fixture is a rail the test writes itself (coreFixture) and copies nothing of the corpus. It
  // was in the pre-Core shape until D6 step 4 (2026-10-12); every change below now lands on a Core
  // record and is read the same way, except the stale check (commit 4), which is explained there.
  const RAIL = "selftest-core";
  const DATE = realCorpusBuildDate(); // the fixture's check dates are today's, so none is stale before commit 4
  const fixture = coreFixture(RAIL, DATE);
  const nCodes = Object.keys(fixture).filter(f => f.includes("/reason-codes/")).length;
  console.log(`PASS history: the fixture is ${RAIL}, a Core rail of ${nCodes} codes and ${Object.keys(fixture).length} files the self-test writes itself`);
  const COPY = ["scripts", "schema", "site", "LICENSE-DATA.md", "docs/rails"];
  const dir = mkdtempSync(join(tmpdir(), "orca-history-selftest-"));
  const bare = mkdtempSync(join(tmpdir(), "orca-history-nogit-"));
  try {
    for (const f of COPY) cpSync(f, join(dir, f), { recursive: true });
    writeFixture(dir, fixture);
    COPY.push(`corpus/${RAIL}`); // the tree with no .git below copies the fixture rail too
    const p = rel => join(dir, rel);
    const code = c => `corpus/${RAIL}/reason-codes/${c}.json`;
    const read = rel => JSON.parse(readFileSync(p(rel), "utf8"));
    const write = (rel, r, indent = 2) => writeFileSync(p(rel), JSON.stringify(r, null, indent) + "\n");
    const git = (...a) => spawnSync("git", ["-C", dir, "-c", "user.name=orca-self-test", "-c", "user.email=self-test@orca.invalid", "-c", "commit.gpgsign=false", ...a], { encoding: "utf8" });
    const commit = subject => { git("add", "-A"); return git("commit", "-q", "-m", subject).status === 0; };
    const init = spawnSync("git", ["-C", dir, "-c", "init.defaultBranch=main", "init", "-q"], { encoding: "utf8" });
    if (init.status !== 0) { console.log("FAIL the history self-test could not make a fixture repository, so git is not available here"); return 1; }

    const codes = readdirSync(p(`corpus/${RAIL}/reason-codes`)).map(f => f.replace(/\.json$/, "")).sort();
    if (codes.length < 4) { console.log(`FAIL the history fixture needs four codes on ${RAIL} and found ${codes.length}`); return 1; }
    if (!commit("fixture: the rail arrives")) { console.log("FAIL the fixture repository refused the first commit"); return 1; }

    // Commit 2: one of every kind of substantive change, each on a named record and field. The
    // demotion needs a corroborated code, so the second, third and fourth codes are chosen by status
    // (a corroborated one first, then two that are not superseded), not by position.
    const live = codes.slice(1).filter(c => read(code(c)).currency.status !== "superseded");
    const c2 = live.find(c => read(code(c)).currency.status === "corroborated");
    const [c3, c4] = live.filter(c => c !== c2);
    if (!c2 || !c4) { console.log(`FAIL the history fixture needs a corroborated code and two more live codes on ${RAIL}`); return 1; }
    const first = read(code(codes[0]));
    const second = read(code(c2));
    first.summary = "Self-test fixture: the meaning of this code was rewritten by the history self-test.";
    first.actions = [...first.actions, "Self-test fixture: an action the history self-test added."];
    write(code(codes[0]), first);
    // A Core code's deadline is its window Rule's: the change lands on the Rule's own time_window.
    const windowRule = `corpus/${RAIL}/core/rule.return-window.json`;
    const win = read(windowRule);
    win.parameters.time_window.text = "Self-test fixture deadline: within 2 banking days of the settlement date.";
    write(windowRule, win);
    // The demotion a corroborated record takes when someone edits what it says. D4: a draft
    // record carries no check behind it, so its confidence drops with its status (high to medium,
    // anything lower one step further), and the drop is itself a change the history lists.
    second.currency.status = "draft";
    second.basis = { ...second.basis, confidence: second.basis.confidence === "high" ? "medium" : "low" };
    write(code(c2), second);
    const added = { ...structuredClone(first), uid: `${RAIL}:ZZ99`, id: "ZZ99", name: "Self-test fixture code" };
    added.currency = { ...added.currency, status: "draft", corroboration: [], last_verified: null, verified_by: null };
    added.basis = { ...added.basis, confidence: "medium" };
    write(code("ZZ99"), added);
    const meta = read(`corpus/${RAIL}/meta.json`);
    meta.known_gaps = [...(meta.known_gaps || []), "self-test fixture gap: one gap line the history self-test added"];
    write(`corpus/${RAIL}/meta.json`, meta);
    const third = read(code(c3));
    // A Core check names a RuleSource the rail already holds, so the commit adds a source and no file.
    third.currency.corroboration = [...third.currency.corroboration, { source: `${RAIL}:src.history`, checked_on: DATE, checked_by: "self-test", notes: "Added by the history self-test." }];
    write(code(c3), third);
    commit("fixture: one of every substantive change");

    // Commit 3: the same records, rewritten. Four space indentation, reversed key order, and a
    // string whose internal spacing changed. No meaning moves, so this must produce nothing.
    for (const c of codes) {
      const r = read(code(c));
      const flipped = Object.fromEntries(Object.entries(r).reverse());
      flipped.summary = flipped.summary.replace(/ /g, "  ");
      write(code(c), flipped, 4);
    }
    commit("fixture: reformatted, and nothing else");

    // Commit 4: a record whose only source is secondary and older than the staleness rule allows.
    // The history reads a check's class from the check itself (staleOn): a Core check names a
    // RuleSource uid and carries no class, so a Core record never reads as newly stale there. The
    // record versions that can are the pre-Core ones git history holds from before each family's
    // migration, which the history still reads. So this commit writes c4 in that shape, as a past
    // commit holds it, and commit 5 returns it to Core form, since the build refuses the shape.
    const coreC4 = read(code(c4));
    const goneStale = {
      uid: coreC4.uid, id: coreC4.id, rail: RAIL, kind: "reason-code", name: coreC4.name, group: coreC4.group,
      summary: coreC4.summary, triggers: coreC4.triggers, actions: coreC4.actions, retry: { allowed: false, rule: coreC4.retry.guidance },
      facts: { return_windows: [{ action: "return", by: "receiving institution", deadline: "within 2 banking days" }], applies_to: "Self-test fixture" },
      caveat: null, related: [], basis: coreC4.basis,
      currency: { effective_since: "2020-01-01", effective_note: "Self-test fixture.", source_edition: "Self-test fixture", last_verified: null, verified_by: null, status: "corroborated", superseded_by: null,
        corroboration: [{ source_url: "https://selftest.invalid/old", source_class: "secondary", source_title: "Self-test old source", checked_on: "2020-01-02", checked_by: "self-test", notes: "Read once, long ago." }] },
    };
    write(code(c4), goneStale);
    commit("fixture: a check that has gone stale");
    // Commit 5: the record back in Core form, as it was before commit 4.
    write(code(c4), coreC4);
    commit("fixture: the record returns to Core form");

    const build = spawnSync(process.execPath, ["scripts/build.mjs"], { cwd: dir, env: { ...process.env, ORCA_BUILD_DATE: DATE }, encoding: "utf8" });
    if (build.status !== 0) { console.log(`FAIL the fixture repository does not build: ${`${build.stdout}${build.stderr}`.trim().split("\n").slice(-3).join(" | ")}`); return 1; }
    const ch = JSON.parse(readFileSync(join(dir, "dist", "changes.json"), "utf8"));
    const h = ch.history;
    const bySubject = s => ch.changes.find(c => c.subject === s);
    const kinds = c => Object.entries(c.counts).map(([k, n]) => `${k} ${n}`).sort().join(", ");
    const item = (c, kind, uid) => (c.items || []).find(i => i.kind === kind && i.uid === uid);

    ok(h.available === true && h.branch === "main" && h.published === 4 && h.reformat_only === 1,
      `history: the fixture repository gives a history on branch ${h.branch}, ${h.published} changes and ${h.reformat_only} reformat (expected main, 4, 1)`);
    ok(ch.changes.map(c => c.subject).join(" | ") === "fixture: the record returns to Core form | fixture: a check that has gone stale | fixture: one of every substantive change | fixture: the rail arrives",
      `history: the changes are newest first and the reformat is not among them (${ch.changes.map(c => c.subject.replace("fixture: ", "")).join(" | ")})`);

    const arrival = bySubject("fixture: the rail arrives");
    const nFiles = Object.keys(fixture).length;
    ok(arrival && kinds(arrival) === `added ${nFiles}` && arrival.items.some(i => i.uid === `${RAIL}:${codes[0]}` && i.kind === "added"),
      `history: the first commit reads as ${nFiles} records added and nothing else (${arrival ? kinds(arrival) : "missing"})`);

    const edit = bySubject("fixture: one of every substantive change");
    // D4: the demoted record's confidence drops with it (a draft carries no check behind it), so
    // the demotion commit now carries two sources-kind changes: that confidence edit and the
    // corroboration source commit 2 adds elsewhere, on c3.
    ok(edit && kinds(edit) === "action 1, added 1, deadline 1, demoted 1, gap 1, meaning 1, sources 2",
      `history: the substantive commit reads as one of every kind (${edit ? kinds(edit) : "missing"})`);
    const dl = edit && item(edit, "deadline", `${RAIL}:rule.return-window`);
    ok(dl && dl.field === "parameters.time_window.text" && /settlement date/.test(dl.to),
      `history: the changed deadline names the one window field that moved, not the whole parameters block (${dl ? dl.field : "missing"})`);
    ok(edit && item(edit, "action", `${RAIL}:${codes[0]}`)?.field === "actions", "history: the added action reads as an action change");
    const dem = edit && item(edit, "demoted", `${RAIL}:${c2}`);
    ok(dem && dem.from === "corroborated" && dem.to === "draft" && !edit.items.some(i => i.kind === "promoted"),
      `history: the tier demotion is caught and is not called a promotion (${dem ? `${dem.from} to ${dem.to}` : "missing"})`);
    const src = edit && item(edit, "sources", `${RAIL}:${c3}`);
    ok(src && src.change === "added" && src.to.includes(`${RAIL}:src.history`),
      "history: the new corroboration source is listed as a source added, by its RuleSource uid");
    ok(edit && edit.items.some(i => i.kind === "gap" && /known_gaps/.test(i.field) && i.file.endsWith("meta.json")),
      "history: the new known gap line is listed against the rail's meta file");

    ok(!ch.changes.some(c => /reformat/.test(c.subject)) && h.reformat_only === 1,
      "history: the commit that only reformatted is counted as a reformat and listed as no change at all");

    const wentStale = bySubject("fixture: a check that has gone stale");
    ok(wentStale && wentStale.counts.stale === 1 && item(wentStale, "stale", `${RAIL}:${c4}`),
      `history: a record whose only check is secondary and older than the staleness window reads as newly stale (${wentStale ? JSON.stringify(wentStale.counts) : "missing"})`);

    const total = k => ch.changes.reduce((n, c) => n + (c.counts[k] || 0), 0);
    ok(ch.totals && Object.keys(ch.totals).every(k => ch.totals[k] === total(k)), "history: the totals agree with the changes they came from");
    const page = readFileSync(join(dir, "dist", "data.html"), "utf8");
    ok(page.includes('data-file="changes.json"') && /id="dt-history">The last <b>4<\/b> commits/.test(page),
      "history: the data page lists changes.json and prints the same movement line");

    // The case a published tarball is in: the same tree with no .git anywhere.
    for (const f of COPY) cpSync(join(dir, f), join(bare, f), { recursive: true });
    const noGit = spawnSync(process.execPath, ["scripts/build.mjs"], { cwd: bare, env: { ...process.env, ORCA_BUILD_DATE: DATE }, encoding: "utf8" });
    const bareCh = noGit.status === 0 ? JSON.parse(readFileSync(join(bare, "dist", "changes.json"), "utf8")) : null;
    ok(noGit.status === 0 && bareCh && bareCh.history.available === false && bareCh.history.reason && !bareCh.changes.length,
      `history: with no git the build still succeeds and says why there is no history (${bareCh ? bareCh.history.reason : `build exited ${noGit.status}`})`);
    ok(noGit.status === 0 && /id="d-trend">No history is available\./.test(readFileSync(join(bare, "dist", "index.html"), "utf8")),
      "history: with no git the dashboard says no history is available rather than showing a figure");
  } finally {
    rmSync(dir, { recursive: true, force: true });
    rmSync(bare, { recursive: true, force: true });
  }
  console.log(fails ? `history self-test: ${fails} failure(s)` : "history self-test: all passed");
  return fails ? 1 : 0;
}

// ---------- --self-test, part 4: the PS-4 verification queue, on a corpus small enough to add up ----------
// Five records whose every factor can be counted by hand, so the expected scores below are
// arithmetic and not a snapshot of whatever the code happens to do. Then the three moves that
// matter: a record whose tier improves leaves the queue, a new conflict lifts the records it
// names, and the published pair is refused when either one stops agreeing with the corpus.
// Fixture wording ("Self-test fixture ...") never leaves this function.
function workbenchSelfTest() {
  let fails = 0;
  const ok = (cond, label) => { console.log(`${cond ? "PASS" : "FAIL"} ${label}`); if (!cond) fails++; };
  const SNAP = "2026-09-20";
  const clone = x => structuredClone(x);
  const src = (cls, on) => ({ source_url: `https://fixture.invalid/${cls}`, source_class: cls, source_title: "Self-test fixture source", checked_on: on, checked_by: "workbench-self-test", notes: "Self-test fixture note." });
  const cur = (status, corroboration = [], more = {}) => ({ effective_since: "Long-standing", effective_note: "Self-test fixture.", source_edition: "Self-test fixture", last_verified: null, verified_by: null, status, superseded_by: null, corroboration, ...more });
  const shape = (uid, name, status, sc) => ({ uid, id: uid.split(":")[1], rail: "fix", name, source_class: sc, effective_status: status, effective_status_reason: null });

  // A: do not retry, a deadline in days, draft, nothing checked, counts toward a rate.
  // 12 + 8 consequence, 2 frequency (B points at it), 16 draft, 10 evidence, 5 compliance = 53.
  const A = {
    ...shape("fix:A", "Self-test A", "draft", null), kind: "reason-code", group: "authorization",
    summary: "Self-test fixture.", triggers: [], actions: [], caveat: "", related: [],
    retry: { allowed: false, rule: "Self-test fixture: never reinitiate." },
    facts: { return_windows: [{ action: "return", by: "RDFI", deadline: "2 banking days" }], applies_to: "fixture", counts_toward: ["unauth"] },
    basis: { sources: "Self-test fixture.", confidence: "low" }, currency: cur("draft"),
  };
  // B: retry allowed, a deadline in seconds, corroborated on a fresh secondary source.
  // 8 + 4 consequence, 8 evidence = 20.
  const B = {
    ...shape("fix:B", "Self-test B", "corroborated", "secondary"), kind: "reason-code", group: "technical",
    summary: "Self-test fixture.", triggers: [], actions: [], caveat: "", related: ["fix:A"],
    retry: { allowed: true, rule: "Self-test fixture: retry once." },
    facts: { return_windows: [{ action: "reject", by: "CSM", deadline: "within 10 seconds" }], applies_to: "fixture" },
    basis: { sources: "Self-test fixture.", confidence: "low" }, currency: cur("corroborated", [src("secondary", "2026-09-01")]),
  };
  // C: do not retry, no deadline published, corroborated on an authoritative source read long ago,
  // and three graded questions rest on it. 12 consequence, 12 frequency, 6 staleness, 3 unclear = 33.
  const C = {
    ...shape("fix:C", "Self-test C", "corroborated", "authoritative_primary"), kind: "reason-code", group: "technical",
    summary: "Self-test fixture.", triggers: [], actions: [], caveat: "", related: [],
    retry: { allowed: false, rule: "Self-test fixture: no reattempt." },
    facts: { return_windows: [{ action: "return", by: "RDFI", deadline: "None applies; no time limit is set." }], applies_to: "fixture" },
    basis: { sources: "Self-test fixture.", confidence: "low" }, currency: cur("corroborated", [src("authoritative_primary", "2024-01-01")]),
  };
  // A rail fact on the liability facet, corroborated on a public primary source that is not the
  // operator's own text. 12 + 8 consequence, 4 + 4 evidence, 3 compliance = 31.
  const L = {
    ...shape("fix:liability", "Who bears the loss?", "corroborated", "public_primary"), kind: "rail-fact", facet: "liability",
    statement: "Self-test fixture: the sender bears it for 15 banking days.", details: [], exceptions: [], applies_to: "fixture", caveat: "", related: [],
    basis: { sources: "Self-test fixture.", confidence: "low" },
    currency: cur("corroborated", [src("public_primary", "2026-09-10")], { primary_not_public: true }),
  };
  // A Core Rule with a typed window and six records using it. 8 + 8 consequence, 6 frequency,
  // 16 draft, 10 evidence = 48.
  const R = {
    ...shape("fix:rule.window", "Self-test window: 5 banking days", "draft", null), class: "Rule",
    statement: "Self-test fixture rule.", rests_on: "rule", relations: [],
    parameters: { time_window: { count: 5, unit: "banking_day", from: "settlement_date", text: "5 banking days" } },
    used_by: [1, 2, 3, 4, 5, 6].map(n => ({ from: `fix:user${n}`, type: "governed_by", status: "draft", effective_status: "draft" })),
    basis: { sources: "Self-test fixture.", confidence: "low" }, currency: cur("draft"),
  };
  const corpus = { snapshot: SNAP, rails: [{ rail: "fix", name: "Self-test fixture rail", snapshot: SNAP }], entries: [A, B, C], facts: [L] };
  const core = { records: [R] };
  const banks = [{ rail: "fix", graded: true, bank: { questions: [1, 2, 3].map(n => ({ id: `fix-q-${n}`, answered_by: ["fix:C"] })) } }];
  const run = (cp, reg) => verificationQueue(cp, core, reg, banks, SNAP, STALE_MONTHS);

  // 1. Every score is arithmetic on the corpus, and the order follows from it.
  const q1 = run(corpus, null);
  const got = q1.queue.map(x => `${x.uid} ${x.score}`);
  const want = ["fix:A 53", "fix:rule.window 48", "fix:C 33", "fix:liability 31", "fix:B 20"];
  ok(JSON.stringify(got) === JSON.stringify(want), `PS-4 ranking: every factor is counted from the corpus and the order follows (${got.join(", ")})`);
  const a = q1.queue[0].factors;
  ok(a.consequence === 20 && a.frequency === 2 && a.draft === 16 && a.evidence === 10 && a.staleness === 0 && a.conflict === 0 && a.compliance === 5 && a.unclear === 0 && q1.queue[0].rank === 1,
    `PS-4 ranking: the factors of one record add to its score (${JSON.stringify(a)})`);
  const c = q1.queue.find(x => x.uid === "fix:C").factors;
  ok(c.frequency === 12 && c.staleness === 6 && c.unclear === 3,
    `PS-4 ranking: three graded questions, a check 32 months old and an unpublished deadline each score (${JSON.stringify(c)})`);
  ok(/3 graded practitioner questions rest on it/.test(q1.queue.find(x => x.uid === "fix:C").reason),
    `PS-4 reason: the place is explained in plain words, not by a score alone (${q1.queue.find(x => x.uid === "fix:C").reason})`);
  ok(q1.counts.queued === 5 && q1.counts.draft === 2 && q1.counts.corroborated === 3, `PS-4 counts: ${JSON.stringify(q1.counts.queued)} queued, ${q1.counts.draft} draft, ${q1.counts.corroborated} corroborated`);

  // 2. A record whose tier improves leaves the queue, and the ranks close up behind it.
  const better = clone(corpus);
  const cv = better.entries.find(x => x.uid === "fix:C");
  cv.effective_status = "verified"; cv.currency.status = "verified"; cv.currency.last_verified = SNAP; cv.currency.verified_by = "Self-test fixture";
  const q2 = run(better, null);
  ok(!q2.queue.some(x => x.uid === "fix:C") && q2.queue.length === 4 && q2.counts.queued === 4
    && JSON.stringify(q2.queue.map(x => `${x.uid} ${x.rank}`)) === JSON.stringify(["fix:A 1", "fix:rule.window 2", "fix:liability 3", "fix:B 4"]),
    `PS-4 tier improves: a verified record leaves the queue and the ranks close up (${q2.queue.map(x => x.uid).join(", ")})`);
  const sup = clone(corpus);
  sup.entries.find(x => x.uid === "fix:B").currency.status = "superseded";
  ok(!run(sup, null).queue.some(x => x.uid === "fix:B"), "PS-4 tier improves: a superseded record is history and is not queued either");

  // 3. A new conflict lifts the records it names, by exactly what the register is worth.
  const reg = { conflicts: [{ id: "fix-conflict", question: "Self-test fixture question?", records: ["fix:liability"], status: "unresolved" }] };
  const q3 = run(corpus, reg);
  const l1 = q1.queue.find(x => x.uid === "fix:liability"), l3 = q3.queue.find(x => x.uid === "fix:liability");
  ok(l3.score === l1.score + 10 && l3.rank === 3 && l1.rank === 4 && l3.factors.conflict === 10 && /public sources disagree/.test(l3.reason),
    `PS-4 conflict: an unresolved conflict lifts the record it names from rank ${l1.rank} to ${l3.rank}, by 10 points, and says so`);
  const resolved = { conflicts: [{ ...reg.conflicts[0], status: "resolved" }] };
  ok(run(corpus, resolved).queue.find(x => x.uid === "fix:liability").factors.conflict === 5,
    "PS-4 conflict: a resolved conflict still lifts, at half, because what closed it was not the authority's own text");
  ok(q1.queue.every(x => x.factors.conflict === 0), "PS-4 conflict: with no register, no record is lifted for one");

  // 4. The page and the file must agree with the corpus, and are refused when they stop.
  const tpl = readFileSync("site/verify.html", "utf8");
  const prov = { format_version: "1", built: SNAP, snapshot: SNAP, commit: null };
  const lic = { name: "Self-test fixture licence", spdx: "CC-BY-4.0", url: "https://fixture.invalid/", attribution: "Self-test fixture attribution", notice: "Self-test fixture notice." };
  const published = (wb, verified, tweak = {}) => {
    const files = {
      "verify.json": verifyJson(wb, verified, prov, lic),
      "verify.html": verifyPage(tpl, wb, verified, { tokens: ":root{}", snapshot: SNAP, built: SNAP, commit: null, staleMonths: STALE_MONTHS }),
      "core.json": JSON.stringify(core),
      ...tweak,
    };
    return f => (f in files ? files[f] : null);
  };
  const complaints = (read, cp = corpus, r = null) => { const out = []; checkVerify(read, cp, r, banks, out); return out; };
  ok(!complaints(published(q1, 0)).length, "PS-4 published: the page and the file the build writes agree with the corpus");
  const page0 = published(q1, 0)("verify.html");
  ok(/the queue is untouched/.test(page0) && /verify\.mjs/.test(page0) && !/<script/i.test(page0.slice(page0.indexOf("</style>"))),
    "PS-4 published: nothing is verified, so the page says the queue is untouched, names verify.mjs, and carries no script");
  const bentScore = JSON.parse(verifyJson(q1, 0, prov, lic));
  bentScore.queue[2].score = 99;
  const badScore = complaints(published(q1, 0, { "verify.json": JSON.stringify(bentScore) }));
  ok(badScore.length === 1 && /its queue is not the one the corpus gives/.test(badScore[0]) && /rank 3/.test(badScore[0]),
    `PS-4 refused: a score in verify.json that the corpus does not give (${badScore[0] || "nothing"})`);
  const bentOrder = JSON.parse(verifyJson(q1, 0, prov, lic));
  bentOrder.queue.reverse();
  ok(complaints(published(q1, 0, { "verify.json": JSON.stringify(bentOrder) })).some(x => /queue is not the one the corpus gives/.test(x)),
    "PS-4 refused: a queue published in an order the ranking does not give");
  const bentPage = published(q1, 0)("verify.html").replace("<b>5</b> are in the queue", "<b>9</b> are in the queue");
  const badPage = complaints(published(q1, 0, { "verify.html": bentPage }));
  ok(badPage.length === 1 && /the page counts/.test(badPage[0]), `PS-4 refused: a count on the page that the corpus does not give (${badPage[0] || "nothing"})`);
  const droppedRow = published(q1, 0)("verify.html").replace(/<li class="vq" data-uid="fix:C"[\s\S]*?<\/li>\n/, "");
  ok(complaints(published(q1, 0, { "verify.html": droppedRow })).some(x => /queue rows that are not the first/.test(x)),
    "PS-4 refused: a page that leaves a record out of the queue it prints");
  const bentFactor = published(q1, 0)("verify.html").replace('data-factor="draft" data-max="16"', 'data-factor="draft" data-max="40"');
  ok(complaints(published(q1, 0, { "verify.html": bentFactor })).some(x => /names the factors/.test(x)),
    "PS-4 refused: a weight printed on the page that the build did not rank with");
  ok(complaints(f => (f === "verify.html" ? published(q1, 0)("verify.html") : null)).some(x => /verify\.json: missing/.test(x)),
    "PS-4 refused: a build that publishes no verification queue at all");
  // A verified record must change what the page says about itself.
  const q2v = run(better, null);
  const verifiedPage = published(q2v, 1)("verify.html");
  ok(!/the queue is untouched/.test(verifiedPage) && /<b>1<\/b> record is verified/.test(verifiedPage)
    && !complaints(published(q2v, 1), better).length,
    "PS-4 published: once one record is verified the page stops saying the queue is untouched, and still agrees with the corpus");
  ok(complaints(published(q2v, 0), better).some(x => /says 0 records are verified/.test(x)),
    "PS-4 refused: a file that undercounts what has been verified");

  console.log(fails ? `workbench --self-test: ${fails} failure(s)` : "workbench --self-test: all passed");
  return fails ? 1 : 0;
}

// ---------- --self-test, part 5: the PS-9 comparison page, on a corpus small enough to read ----------
// Three rails: one whose fact defers to another rail in its own words, one that answers and merely
// links the first, and one with no profile at all. Everything the page must never do is tested as
// a refusal: a blank cell where Orca holds nothing, a deferral flattened into an answer, a rail
// list the URL cannot round-trip, and a cell the corpus does not give.
// Fixture wording ("Self-test fixture ...") never leaves this function.
function compareSelfTest() {
  let fails = 0;
  const ok = (cond, label) => { console.log(`${cond ? "PASS" : "FAIL"} ${label}`); if (!cond) fails++; };
  const SNAP = "2026-09-20";
  const src = cls => ({ source_url: `https://fixture.invalid/${cls}`, source_class: cls, source_title: "Self-test fixture source", checked_on: SNAP, checked_by: "compare-self-test", notes: "Self-test fixture note." });
  const fact = (rail, facet, statement, extra = {}) => ({
    uid: `${rail}:${facet}`, id: facet, rail, kind: "rail-fact", facet,
    name: `Self-test fixture question about ${facet} on ${rail}?`,
    statement, details: [{ label: "Self-test fixture line", value: extra.detail || "Self-test fixture detail.", citation: "Self-test fixture section 1", rests_on: "rule" }],
    exceptions: ["None known."], applies_to: `Self-test fixture scope for ${rail}`,
    caveat: extra.caveat ?? null, related: extra.related || [],
    basis: { sources: "Self-test fixture.", confidence: "medium" },
    currency: { effective_since: "Long-standing", effective_note: "Self-test fixture.", source_edition: "Self-test fixture", last_verified: null, verified_by: null, status: "corroborated", superseded_by: null, corroboration: [src("authoritative_primary")] },
    rail_name: `Self-test fixture rail ${rail}`, governing_authority: "Self-test fixture authority",
    snapshot: SNAP, source_class: "authoritative_primary", effective_status: "corroborated", effective_status_reason: null,
  });
  // fixa:finality names fixb:finality in its own caveat and lists it in related: a deferral.
  // fixa:return talks in banking days and fixb:return in seconds, so that row is not like for like.
  // fixb:finality lists fixa:finality in related but never names it in its text: a pointer, not a deferral.
  const facts = [
    fact("fixa", "finality", "Self-test fixture: this rail does not decide finality.", { caveat: "Read fixb:finality for the answer.", related: ["fixb:finality"] }),
    fact("fixa", "return", "Self-test fixture: a return runs for 2 banking days.", { detail: "Self-test fixture: 2 banking days." }),
    fact("fixb", "finality", "Self-test fixture: final on settlement.", { related: ["fixa:finality"] }),
    fact("fixb", "return", "Self-test fixture: a reject comes back within 20 seconds. [Unverified]", { detail: "Self-test fixture: within 20 seconds." }),
  ];
  const corpus = {
    format_version: "1", built: SNAP, snapshot: SNAP, commit: "selftest",
    rails: [
      { rail: "fixa", name: "Self-test fixture rail fixa", governing_authority: "Self-test fixture authority", snapshot: SNAP },
      { rail: "fixb", name: "Self-test fixture rail fixb", governing_authority: "Self-test fixture authority", snapshot: SNAP },
      { rail: "fixc", name: "Self-test fixture rail fixc", governing_authority: "Self-test fixture authority", snapshot: SNAP },
    ],
    entries: [1, 2, 3].map(n => ({ uid: `fixc:C${n}`, id: `C${n}`, rail: "fixc" })),
    facts,
  };
  const tpl = readFileSync("site/template.html", "utf8");
  const pageTpl = readFileSync("site/compare.html", "utf8");
  const E = compareEngineOf(pageTpl);
  const prov = { format_version: "1", built: SNAP, snapshot: SNAP, commit: "selftest" };
  const data = compareData(corpus, templateHelpers(tpl), prov, E.MAX_RAILS);

  // 1. The rows are the schema's twelve facets, in the schema's order.
  ok(JSON.stringify(data.facets.map(x => x[0])) === JSON.stringify(FACETS),
    `PS-9 rows: the page's facet rows are the schema's twelve, in order (${FACETS.length} facets)`);

  // 2. A rail with no profile reads as not held, in every one of the twelve cells, never blank.
  const noProfile = FACETS.map(f => E.cellHtml(data, "fixc", f));
  ok(!data.cells.fixc && noProfile.length === 12
    && noProfile.every(h => /data-state="noprofile"/.test(h) && /<b>Not held\.<\/b>/.test(h) && /gap in Orca/.test(h)),
    "PS-9 not held: a rail with no profile says so in all twelve cells, and calls it a gap in Orca rather than an answer");
  ok(/3 reason codes for this rail and no rail facts/.test(noProfile[0]),
    "PS-9 not held: the cell says what Orca does hold for that rail instead");
  ok(noProfile.every(h => !/class="ca"/.test(h) && !/class="tier/.test(h)),
    "PS-9 not held: a not-held cell carries no answer and no trust badge, so it cannot be read as one");
  const missing = E.cellHtml(data, "fixa", "limits");
  ok(/data-state="nofacet"/.test(missing) && /<b>Not held\.<\/b>/.test(missing),
    "PS-9 not held: a facet a rail with a profile does not answer reads as not held, not as blank");
  ok(/data-state="norail"/.test(E.cellHtml(data, "nope", "finality")),
    "PS-9 not held: a rail id the corpus does not know says so rather than rendering an empty column");

  // 3. A deferral renders as a deferral and links to the rail it defers to.
  const defer = E.cellHtml(data, "fixa", "finality");
  ok(data.cells.fixa.finality[6].join(",") === "fixb:finality",
    "PS-9 deferral: found from the record itself, whose caveat names fixb:finality and whose related lists it");
  ok(/data-state="defer"/.test(defer) && /<b>Defers to another rail\.<\/b>/.test(defer)
    && defer.includes('href="fixb/index.html#fact-finality"'),
    "PS-9 deferral: the cell says it defers and links the record it defers to");
  ok(!defer.includes("final on settlement"),
    "PS-9 deferral: the other rail's answer is not copied into the cell");
  const points = E.cellHtml(data, "fixb", "finality");
  ok(data.cells.fixb.finality[6].length === 0 && data.cells.fixb.finality[7].join(",") === "fixa:finality"
    && /data-state="answer"/.test(points) && /Also points at/.test(points)
    && points.includes('href="fixa/index.html#fact-finality"'),
    "PS-9 deferral: a record that links a neighbouring rail without naming it in its text is a pointer, not a deferral");
  const linked = new Set();
  for (const o of Object.values(data.cells)) for (const c of Object.values(o)) for (const u of [...c[6], ...c[7]]) linked.add(u);
  ok([...linked].every(u => facts.some(f => f.uid === u)), `PS-9 deferral: every uid a cell links resolves to a record (${linked.size} links)`);

  // 4. Nothing incomparable is flattened.
  const notes = f => E.facetNotes(data, ["fixa", "fixb", "fixc"], f).map(n => n[1]);
  ok(notes("finality").some(t => /2 of 3 rails answer this question/.test(t)),
    "PS-9 incomparable: a row says how many of the chosen rails answer it at all");
  ok(notes("finality").some(t => /fixa defers to another rail here/.test(t) && /pointer and not an answer/.test(t)),
    "PS-9 incomparable: a row warns that a deferring cell must not be lined up beside the rails that answer");
  ok(notes("return").some(t => /Not like for like/.test(t) && /fixa record states its periods here in days or longer/.test(t) && /fixb record states its periods in seconds, minutes or hours/.test(t)),
    "PS-9 incomparable: a row whose rails do not talk about time on one scale says so, and names which is which");
  ok(!notes("finality").some(t => /Not like for like/.test(t)),
    "PS-9 incomparable: the time warning is not printed where the records do not disagree on scale");
  ok(notes("return").some(t => /fixb marks part of this answer unconfirmed/.test(t)) && data.cells.fixb.return[5] === 1 && data.cells.fixa.return[5] === 0,
    "PS-9 unknown: a record carrying the corpus's own uncertainty marker says so, on the cell and above the row");
  ok(E.facetNotes(data, [], "finality").length === 0 && /No rails chosen/.test(E.tableHtml(data, [])),
    "PS-9: choosing no rails says so rather than rendering twelve empty rows");

  // 5. The URL round-trips a chosen set of rails.
  const trip = set => E.railsFromQuery(E.queryFromRails(set), data);
  const sets = [["fixa"], ["fixb", "fixa"], ["fixc", "fixa", "fixb"], []];
  ok(sets.every(s => trip(s).join(",") === s.join(",")),
    `PS-9 URL: every chosen set round-trips through the address unchanged (${sets.length} sets, order kept)`);
  ok(E.queryFromRails(["fixa", "fixb"]) === "?rails=fixa,fixb" && E.queryFromRails([]) === "",
    "PS-9 URL: the address names the rails in the order they are shown, and says nothing when none is chosen");
  ok(E.railsFromQuery("?rails=fixa,fixa,fixb", data).join(",") === "fixa,fixb",
    "PS-9 URL: a rail named twice is read once");
  ok(E.railsFromQuery("?rails=nosuchrail,fixb", data).join(",") === "fixb",
    "PS-9 URL: a rail the corpus does not hold is dropped rather than guessed at");
  ok(E.railsFromQuery("?rails=fixa,fixb,fixc,fixa,fixb", data).length <= E.MAX_RAILS
    && E.railsFromQuery("?other=1&rails=fixb", data).join(",") === "fixb"
    && E.railsFromQuery("", data).length === 0 && E.railsFromQuery("?rails=", data).length === 0,
    `PS-9 URL: the list is capped at ${E.MAX_RAILS}, other parameters are ignored, and an empty address chooses nothing`);

  // 6. Every cell agrees with the corpus, and the published page is refused when one stops doing so.
  const page = comparePage(pageTpl, data, E, { tokens: ":root{--x:1}", snapshot: SNAP, built: SNAP, commit: "selftest" });
  const complaints = (over = {}) => {
    const out = [];
    checkCompare(f => (Object.hasOwn(over, f) ? over[f] : f === "compare.html" ? page : null), corpus, tpl, out);
    return out;
  };
  const cellCount = Object.values(data.cells).reduce((n, o) => n + Object.keys(o).length, 0);
  ok(complaints().length === 0, `PS-9 published: the page the build writes agrees with the corpus cell for cell (${cellCount} cells)`);
  ok(complaints({ "compare.html": null }).some(x => /compare\.html: missing/.test(x)),
    "PS-9 refused: a build that publishes no comparison page at all");
  ok(complaints({ "compare.html": page.replace(/<script type="application\/json" id="orca-compare">[\s\S]*?<\/script>/, "") }).some(x => /no orca-compare data block/.test(x)),
    "PS-9 refused: a page with no comparison data in it");
  const bentCell = page.replace('"Self-test fixture: final on settlement."', '"Self-test fixture: reversible for 60 days."');
  ok(bentCell !== page && complaints({ "compare.html": bentCell }).some(x => /the cell for fixb:finality is not the one the corpus gives/.test(x)),
    "PS-9 refused: an answer in the page that the corpus does not give");
  const corLabel = (data.tiers.find(t => t[0] === "cor") || [])[1];
  const bentTier = corLabel ? page.replace(JSON.stringify(corLabel), '"Verified"') : page;
  ok(bentTier !== page && complaints({ "compare.html": bentTier }).some(x => /is not the one the corpus gives/.test(x)),
    "PS-9 refused: a trust badge stronger than the record's own sources");
  const extraCell = page.replace('"cells":{"fixa"', '"cells":{"fixc":{"finality":["q","a","s",0,"none",0,[],[],"medium"]},"fixa"');
  ok(extraCell !== page && complaints({ "compare.html": extraCell }).some(x => /fixc is given cells the corpus does not hold/.test(x)),
    "PS-9 refused: a cell invented for a rail that has no profile");
  const bentTable = page.replace("<b>Not held.</b>", "<b>Held.</b>");
  ok(bentTable !== page && complaints({ "compare.html": bentTable }).some(x => /not the one its own renderer gives/.test(x)),
    "PS-9 refused: markup a reader with no JavaScript would see that the renderer did not write");
  const bentStamp = page.replace('"snapshot":"2026-09-20"', '"snapshot":"2020-01-01"');
  ok(bentStamp !== page && complaints({ "compare.html": bentStamp }).some(x => /stamped snapshot/.test(x)),
    "PS-9 refused: a comparison stamped with a snapshot that is not the corpus's");
  ok(/id="rx-fixa"[^>]* checked/.test(page) && data.defaults.join(",") === "fixa,fixb",
    "PS-9 published: the picker opens with exactly the rails the static comparison shows, so the two never disagree");
  ok(!page.includes("—"), "PS-9 published: no em dash anywhere on the page");

  // 7. Product columns (product view slice 4). Two fixture views in products.json's shape: one with
  // mixed trust, rules on return and one rule with no facet; one wholly draft, a rule on finality.
  const tierOf = (k, label) => ({ k, label, say: `Self-test fixture tier ${k}.` });
  const pview = (rail, id, name, by, rules, inheritedFacets) => ({
    uid: `${rail}:${id}`, rail, rail_name: `Self-test fixture rail ${rail}`, name, page: `${rail}/${id.replace(/^txn\./, "")}.html`,
    trust: { members: Object.values(by).reduce((a, b) => a + b, 0), by_status: { draft: 0, corroborated: 0, verified: 0, superseded: 0, ...by }, strongest_source_class: by.corroborated ? "authoritative_primary" : null },
    rules: rules.map(([rid, facet, t]) => ({ uid: `${rail}:${rid}`, name: `Self-test fixture rule ${rid}`, facet, tier: t })),
    inherited: FACETS.filter(f => inheritedFacets.includes(f)).map(f => {
      const held = facts.find(x => x.rail === rail && x.facet === f);
      return { facet: f, fact_uid: held ? held.uid : null, fact_name: held ? held.name : null };
    }),
  });
  const pviews = [
    pview("fixa", "txn.auto", "Self-test fixture product auto", { draft: 2, corroborated: 1 },
      [["rule.a1", "return", tierOf("cor", "Corroborated (authoritative primary)")], ["rule.a2", "return", tierOf("draft", "Draft, unchecked")], ["rule.a3", null, tierOf("draft", "Draft, unchecked")]],
      FACETS.filter(f => f !== "return")),
    pview("fixb", "txn.lead", "Self-test fixture product lead", { draft: 2 },
      [["rule.l1", "finality", tierOf("draft", "Draft, unchecked")]], FACETS.filter(f => f !== "finality")),
  ];
  const pdata = compareData(corpus, templateHelpers(tpl), prov, E.MAX_RAILS, pviews);
  // F1: a product rule's cell in the comparison carries the page text of its tier (with the agent
  // check's counts) where the caller holds it, and the stored tier where it does not.
  const pdataPlain = compareData(corpus, templateHelpers(tpl), prov, E.MAX_RAILS, pviews, new Map([["fixa:rule.a1", tierOf("cor", "Corroborated by an agent (authoritative primary), 2 sources on 2 hosts")]]));
  ok(pdataPlain.tiers.some(t => t[1].includes("2 sources on 2 hosts")) && !pdata.tiers.some(t => t[1].includes("hosts")),
    "F1 compare column: a product rule's badge reads the derived page text (2 sources on 2 hosts) when given it, and the stored tier when not");
  const A = "fixa:txn.auto", L = "fixb:txn.lead";
  const own = E.cellHtml(pdata, A, "return");
  ok(/data-state="prule"/.test(own) && own.includes("Self-test fixture rule rule.a1") && own.includes("Self-test fixture rule rule.a2")
    && own.includes('href="fixa/auto.html#r-fixa_rule_a1"') && own.includes("Corroborated (authoritative primary)") && own.includes("Draft, unchecked"),
    "product column: a facet with rules of the product's own lists them by name, each with its own tier and a link to its anchor on the product page");
  ok(own.includes(`#${productRuleId("fixa:rule.a1")}"`),
    "product column: the rule link is built by productRuleId, the function the product page names its rules with");
  const inh = E.cellHtml(pdata, A, "finality");
  ok(/data-state="inherit"/.test(inh) && inh.includes(PRODUCT_INHERITED) && inh.includes('href="fixa/index.html#fact-finality"'),
    "product column: an inherited facet carries the build's caveat that the rail's answer is not asserted to apply unchanged, and links the rail fact");
  ok(!inh.includes("this rail does not decide finality") && !/class="tier/.test(inh) && !/class="ca"/.test(inh),
    "product column: an inherited cell copies neither the rail fact's statement nor its trust badge, so it cannot read as the product's answer");
  const gap = E.cellHtml(pdata, A, "limits");
  ok(/data-state="nofacet"/.test(gap) && gap.includes(PRODUCT_INHERITED_NONE),
    "product column: where neither the product nor its rail holds a record, the cell says both are missing");
  const head = E.headHtml(pdata, ["fixa", A]);
  ok(head.includes("3 records: 2 draft, 1 corroborated by an agent; strongest source class authoritative primary") && head.includes("no status of its own")
    && head.includes("1 rule carries no facet") && !/A lead, not an answer/.test(head),
    "product column: the header carries the member trust split, says the view has no status of its own, and counts the rules on no row");
  const leadTable = E.tableHtml(pdata, ["fixb", L]);
  const leadCells = FACETS.map(f => E.cellHtml(pdata, L, f));
  ok(/A lead, not an answer\.<\/b> Every one of its 2 records is a draft/.test(E.headHtml(pdata, [L])) && leadCells.every(h => /A lead, not an answer/.test(h)) && leadTable.includes('id="columns"'),
    "product column: a wholly draft product is marked a lead, not an answer, in its header and in every one of its twelve cells");
  ok(!/A lead, not an answer/.test(E.cellHtml(pdata, A, "return")),
    "product column: a product with a corroborated member is not marked a lead");
  const pnotes = f => E.facetNotes(pdata, ["fixa", A, L], f).map(n => n[1]);
  ok(pnotes("return").some(t => /Self-test fixture product lead holds no rule of its own here/.test(t) && /not asserted to apply unchanged/.test(t))
    && pnotes("return").some(t => /2 of 3 columns answer this question with a record of their own\.$/.test(t)),
    "product column: a row names an inheriting product as a pointer to the rail's answer, and counts only records of a column's own as answers");
  ok(E.tableHtml(pdata, ["fixa", "fixb"]) === E.tableHtml(data, ["fixa", "fixb"]) && E.headHtml(pdata, ["fixa", "fixb"]) === ""
    && JSON.stringify(E.facetNotes(pdata, ["fixa", "fixb", "fixc"], "finality")) === JSON.stringify(E.facetNotes(data, ["fixa", "fixb", "fixc"], "finality")),
    "product column: a comparison of rails alone renders exactly as it did before products could be chosen");
  ok(!("status" in pdata.products[0]) && !("confidence" in pdata.products[0]) && pdata.products[0].lead === 0 && pdata.products[1].lead === 1,
    "product column: a column carries no status or confidence of its own, only the trust split and the lead flag derived from it");
  // The address: product uids ride in rails=, old links are untouched, unknown ids are dropped.
  ok(E.railsFromQuery("?rails=fixa,fixb", pdata).join(",") === "fixa,fixb" && E.queryFromRails(["fixa", A]) === `?rails=fixa,${A}`,
    "product URL: an old rails= link reads as before, and a product joins the same list by its uid with the colon left readable");
  ok([["fixa", A], [L, "fixb", A], [A]].every(s => E.railsFromQuery(E.queryFromRails(s), pdata).join(",") === s.join(",")),
    "product URL: every mixed set of rails and products round-trips through the address, order kept");
  ok(E.railsFromQuery("?rails=fixa:txn.nope,FIXA:TXN.AUTO,fixa%3Atxn.auto", pdata).join(",") === A && E.railsFromQuery(`?rails=${A}`, data).length === 0,
    "product URL: an unknown product uid is dropped as an unknown rail is, a uid matches without regard to case or encoding, and a corpus without that product drops it");
  ok(/data-state="norail"/.test(E.cellHtml(pdata, "fixa:txn.nope", "finality")) && /No such product/.test(E.cellHtml(pdata, "fixa:txn.nope", "finality")),
    "product URL: a product uid the corpus does not hold says so rather than rendering an empty column");
  // The published page: its product columns are checked against products.json.
  const ppage = comparePage(pageTpl, pdata, E, { tokens: ":root{--x:1}", snapshot: SNAP, built: SNAP, commit: "selftest" });
  const pj = JSON.stringify({ products: pviews });
  const pcomplaints = (over = {}) => {
    const files = { "compare.html": ppage, "products.json": pj, ...over };
    const out = [];
    checkCompare(f => (Object.hasOwn(files, f) ? files[f] : null), corpus, tpl, out);
    return out;
  };
  ok(pcomplaints().length === 0 && ppage.includes(`id="rx-${A}" value="${A}"`) && !new RegExp(`id="rx-${A}"[^>]* checked`).test(ppage),
    `product published: the page's product columns agree with products.json, and the picker offers each product by uid, unticked (${pcomplaints().join(" | ") || "no complaint"})`);
  ok(pcomplaints({ "compare.html": ppage.replace('"Self-test fixture rule rule.a1"', '"Self-test fixture rule invented"') }).some(x => /product columns are not the ones products\.json gives \(first difference at fixa:txn\.auto\)/.test(x)),
    "product refused: a rule in a product column that the product view does not hold");
  ok(pcomplaints({ "compare.html": ppage.replace('"lead":1', '"lead":0') }).some(x => /product columns are not the ones products\.json gives/.test(x)),
    "product refused: a wholly draft product published without its lead marker");
  ok(pcomplaints({ "compare.html": ppage.replace('"draft":2,"corroborated":1', '"draft":0,"corroborated":3') }).some(x => /product columns are not the ones/.test(x)),
    "product refused: a trust split in a column header that is not the view's");
  ok(pcomplaints({ "compare.html": ppage.replace(JSON.stringify(PRODUCT_INHERITED).slice(1, -1), "The rail's answer applies unchanged.") }).some(x => /not the build's own wording/.test(x)),
    "product refused: an inherited cell whose caveat is not the build's own wording");
  ok(pcomplaints({ "products.json": null }).some(x => /product columns are not the ones products\.json gives/.test(x)),
    "product refused: product columns published with no products.json to derive them from");
  ok(!ppage.includes("—"), "product published: no em dash anywhere on the page");

  console.log(fails ? `compare --self-test: ${fails} failure(s)` : "compare --self-test: all passed");
  return fails ? 1 : 0;
}

// ---------- --self-test: product views on an in-memory fixture ----------
// One rail with a product, a product too thin to render, a transaction type with rules and no
// anchor, and an anchored entry class; one rail with nothing. The derivation, the view, the page
// and every refusal in checkProducts are shown on records that never leave this function.
function productSelfTest() {
  let fails = 0;
  const ok = (cond, label) => { console.log(`${cond ? "PASS" : "FAIL"} ${label}`); if (!cond) fails++; };
  const SNAP = "2026-09-20", RAIL = "fixp";
  const LIC = { name: "Self-test fixture licence", spdx: "CC-BY-4.0", url: "https://fixture.invalid/licence", attribution: "Self-test fixture.", notice: "Self-test fixture." };
  const cur = () => ({ effective_since: "Long-standing", effective_to: null, effective_note: "Self-test fixture.", source_edition: "Self-test fixture", last_verified: null, verified_by: null, status: "draft", superseded_by: null, corroboration: [] });
  const rel = (type, to, more = {}) => ({ type, to, ...more });
  const rec = (cls, id, more = {}, rail = RAIL) => ({
    uid: `${rail}:${id}`, id, rail, class: cls, name: more.name || `Self-test fixture ${id}`, relations: [], basis: { sources: "Self-test fixture.", confidence: "low" },
    currency: cur(), source_class: null, effective_status: "draft", effective_status_reason: null, ...more,
  });
  const txn = (id, more = {}) => rec("TransactionType", id, { summary: `Self-test fixture summary of ${id}.`, sec_code: null, directions: ["credit"], account_types: ["any"], value: true, ...more });
  const rule = (id, applies, more = {}) => rec("Rule", id, { statement: `Self-test fixture statement of ${id}.`, rests_on: "rule", relations: applies.map(t => rel("applies_to", `${RAIL}:${t}`)), ...more });
  const T = "txn.thing";
  const records = [
    txn(T, { name: "Self-test fixture product" }), txn("txn.other"), txn("txn.thin"), txn("txn.cand"), txn("txn.sec", { sec_code: "WEB" }), txn("txn.basic"),
    rec("Role", "role.p", { kind: "party", summary: "Self-test fixture payer." }), rec("Role", "role.q", { kind: "institution", summary: "Self-test fixture bank." }),
    rec("Exception", "exc.e", { summary: "Self-test fixture exception.", money_moves: false, outcome: "Self-test fixture outcome." }),
    rec("RuleSource", "src.fixture", { name: "Self-test fixture rulebook", summary: "Self-test fixture source.", publisher: "Self-test fixture publisher", url: "https://fixture.invalid/rulebook", source_class: "authoritative_primary", kind: "rulebook", edition: "Self-test fixture edition 1", access: "open", consulted_on: "2026-01-01" }),
    rule("rule.r0", [], { facet: "finality", relations: [rel("part_of", `${RAIL}:exc.e`)] }),
    rule("rule.r1", [T], { facet: "limits", relations: [rel("applies_to", `${RAIL}:${T}`), rel("binds", `${RAIL}:role.p`), rel("sourced_from", `${RAIL}:src.fixture`, { section: "Self-test fixture section 4.2" })] }),
    rule("rule.r2", [T], { facet: "recall" }),
    rule("rule.r3", [T], { facet: "refund", relations: [rel("applies_to", `${RAIL}:${T}`), rel("part_of", `${RAIL}:exc.e`)] }),
    rule("rule.r4", [T], { facet: "hours", parameters: { time_window: { count: 2, unit: "banking_day", from: "settlement_date", text: "Self-test fixture: 2 banking days" } } }),
    rule("rule.r5", [T]),
    rule("rule.r6", [T, "txn.other"], { facet: "messages" }),
    rec("Mandate", "mandate.m", { summary: "Self-test fixture mandate.", form: "Self-test fixture form.", scope: ["Self-test fixture scope."], constraints: { recurrence: { max_occurrences: null, text: "Self-test fixture recurrence." } },
      relations: [rel("authorises", `${RAIL}:${T}`), rel("governed_by", `${RAIL}:rule.r1`), rel("revoked_via", `${RAIL}:rule.r2`), rel("disputed_via", `${RAIL}:exc.e`), rel("given_by", `${RAIL}:role.p`), rel("given_to", `${RAIL}:role.q`, { note: "Self-test fixture note." })] }),
    rec("LifecycleState", "state.s1", { summary: "Self-test fixture state one.", terminal: false, money_moved: "no", visible_as: "S1", relations: [rel("precedes", `${RAIL}:state.s2`), rel("governed_by", `${RAIL}:rule.r1`)] }),
    rec("LifecycleState", "state.s2", { summary: "Self-test fixture state two.", terminal: true, money_moved: "no", relations: [rel("governed_by", `${RAIL}:rule.r2`)] }),
    rec("LifecycleState", "state.s3", { summary: "Self-test fixture state three.", terminal: true, money_moved: "no", relations: [rel("governed_by", `${RAIL}:rule.r6`)] }),
    rec("CodeSet", "codeset.c", { summary: "Self-test fixture code set.", owner: "Self-test fixture", complete: true, values: [{ code: "AA", name: "Self-test fixture value" }], relations: [rel("see_also", `${RAIL}:rule.r1`)] }),
    // Too thin: an authorisation of its own and two Rules.
    rec("Mandate", "mandate.m2", { summary: "Self-test fixture mandate two.", form: "Self-test fixture form.", scope: ["Self-test fixture scope."], relations: [rel("authorises", `${RAIL}:txn.thin`)] }),
    rule("rule.t1", ["txn.thin"]), rule("rule.t2", ["txn.thin"]),
    // A transaction type with rules and no anchor.
    ...[1, 2, 3, 4, 5].map(n => rule(`rule.c${n}`, ["txn.cand"])),
    // An anchored entry class: an authorisation of its own, six Rules, and a sec_code.
    rec("Mandate", "mandate.m3", { summary: "Self-test fixture mandate three.", form: "Self-test fixture form.", scope: ["Self-test fixture scope."], relations: [rel("authorises", `${RAIL}:txn.sec`)] }),
    ...[1, 2, 3, 4, 5, 6].map(n => rule(`rule.w${n}`, ["txn.sec"])),
    rule("rule.b1", ["txn.basic"]),
  ];
  const FACT_TEXT = "Self-test fixture fact statement that must never be copied onto a product page.";
  const fact = (facet, rules) => ({ uid: `${RAIL}:${facet}`, id: facet, rail: RAIL, kind: "rail-fact", facet, name: `Self-test fixture question about ${facet}?`, statement: FACT_TEXT, rules: rules.map(r => `${RAIL}:${r}`), exceptions: ["None known."], applies_to: "Self-test fixture scope", caveat: null, relations: [], basis: { sources: "Self-test fixture.", confidence: "low" }, currency: cur(), source_class: null, effective_status: "draft", effective_status_reason: null });
  records.push(fact("limits", ["rule.r1", "rule.r0"]), fact("finality", ["rule.r0"]));
  const corpus = {
    format_version: "1", built: SNAP, snapshot: SNAP, commit: "selftest", license: LIC,
    rails: [{ rail: RAIL, name: "Self-test fixture rail fixp", governing_authority: "Self-test fixture authority", snapshot: SNAP }, { rail: "fixq", name: "Self-test fixture rail fixq", governing_authority: "Self-test fixture authority", snapshot: SNAP }],
    entries: [], facts: [],
  };
  const tpl = readFileSync("site/template.html", "utf8");
  const pageTpl = readFileSync("site/product.html", "utf8");
  const prov = { format_version: "1", built: SNAP, snapshot: SNAP, commit: "selftest" };
  const { data, problems } = productData({ records }, corpus, templateHelpers(tpl), prov);
  const uids = xs => xs.map(x => x.uid).join(",");

  // 0. F1 (architecture review, Change): a corroborated product member says an agent checked it, with
  // its own source and host counts. The wording is page text: products.json keeps the stored tier, which
  // counts sources only, and the page and the compare column read the text the build derives from
  // core.json beside it; the numbers themselves are in each member's `check` (the maintainer 2026-09-28).
  {
    const srcAt = (id, url) => rec("RuleSource", id, { name: `Self-test fixture ${id}`, summary: "Self-test fixture source.", publisher: "Self-test fixture publisher", url, source_class: "secondary", kind: "guide", edition: "Self-test fixture edition 1", access: "open", consulted_on: "2026-01-01" });
    const chk = id => ({ source: `${RAIL}:${id}`, checked_on: "2026-01-01", checked_by: "self-test", notes: "Self-test fixture." });
    const checked = [...records.map(r => r.uid === `${RAIL}:rule.r1` ? { ...r, effective_status: "corroborated", source_class: "authoritative_primary", currency: { ...r.currency, status: "corroborated", corroboration: [chk("src.fixture"), chk("src.f2"), chk("src.f3")] } } : r),
      srcAt("src.f2", "https://WWW.Fixture.invalid/second"), srcAt("src.f3", "https://other.invalid/third")];
    const plainRes = productData({ records: checked }, { rails: [{ rail: RAIL, name: "Self-test fixture rail fixp", governing_authority: "Self-test fixture authority", snapshot: SNAP }] }, templateHelpers(readFileSync("site/template.html", "utf8")), { format_version: "1", built: SNAP, snapshot: SNAP, commit: "selftest" });
    const r1 = plainRes.data.products[0].rules.find(r => r.uid === `${RAIL}:rule.r1`);
    const page = productHtml(plainRes.data.products[0], plainRes.plain);
    ok(r1 && /3 sources on 2 hosts/.test(plainRes.plain.get(r1.uid)?.label || "") && /An agent checked this against 3 public sources on 2 hosts/.test(plainRes.plain.get(r1.uid)?.say || "") && page.includes("Corroborated by an agent (authoritative primary), 3 sources on 2 hosts"),
      "F1 product page: a corroborated member reads as checked by an agent, 3 sources on 2 hosts (a www. host and its bare host count once)");
    ok(r1 && r1.tier.label === "Corroborated (authoritative primary)" && !/host/.test(JSON.stringify(plainRes.data).replace(/"hosts":(\d+|null)/g, "")) && !productHtml(plainRes.data.products[0]).includes("on 2 hosts"),
      "F1 product data: products.json keeps the stored tier, with no host count in its wording; the page text derived beside it has one, and the member's own numbers are in `check`");
    // the maintainer 2026-09-28: each member carries `check`, the same numbers the page counts, so a data reader
    // (the MCP server) can say what the page says. Null where the record holds no corroboration.
    const r2 = plainRes.data.products[0].rules.find(r => r.uid === `${RAIL}:rule.r2`);
    ok(r1 && JSON.stringify(r1.check) === '{"sources":3,"hosts":2,"carried":0}' && r2 && r2.check === null && plainRes.data.products[0].transaction_type.check === null,
      "product member check: a member with three corroborations on two hosts (a www. host and its bare host count once) carries sources 3, hosts 2, carried 0; a member with none carries null");
    const noUrl = productData({ records: checked.map(r => r.uid === `${RAIL}:rule.r1` ? { ...r, currency: { ...r.currency, corroboration: [chk("src.f2"), chk("src.absent")] } } : r) },
      { rails: [{ rail: RAIL, name: "Self-test fixture rail fixp", governing_authority: "Self-test fixture authority", snapshot: SNAP }] }, templateHelpers(readFileSync("site/template.html", "utf8")), { format_version: "1", built: SNAP, snapshot: SNAP, commit: "selftest" });
    ok(JSON.stringify(noUrl.data.products[0].rules.find(r => r.uid === `${RAIL}:rule.r1`).check) === '{"sources":2,"hosts":null,"carried":0}',
      "product member check: a source with no URL to read a host from leaves hosts null, as the page states no host count then, and sources still counts");

    // F1 (architecture review): a corroboration carried over by the 2026-09 migration is read from its
    // note (CARRIED_NOTE), and the page, the compare column and the badge say no agent re-read it.
    const CARRY = "Carried over by the 2026-09 Orca Core migration from fixp:rule.old, whose check against this source confirmed this line.";
    const withNotes = f => productData({ records: checked.map(r => r.uid === `${RAIL}:rule.r1` ? { ...r, currency: { ...r.currency, corroboration: r.currency.corroboration.map((k, i) => ({ ...k, notes: f(i) })) } } : r) },
      { rails: [{ rail: RAIL, name: "Self-test fixture rail fixp", governing_authority: "Self-test fixture authority", snapshot: SNAP }] }, templateHelpers(readFileSync("site/template.html", "utf8")), { format_version: "1", built: SNAP, snapshot: SNAP, commit: "selftest" });
    const allC = withNotes(() => CARRY), someC = withNotes(i => i === 0 ? CARRY : "Self-test fixture.");
    const tA = allC.plain.get(`${RAIL}:rule.r1`), tS = someC.plain.get(`${RAIL}:rule.r1`), pageA = productHtml(allC.data.products[0], allC.plain), pageS = productHtml(someC.data.products[0], someC.plain);
    ok(tA && tA.carry === "all" && tA.label === "Corroborated by an agent (authoritative primary), 3 sources on 2 hosts, carried over from the record it was split from in the 2026-09 migration and not re-read since"
      && /no agent has re-read the source for it since/.test(tA.say) && /^An agent checked the record this one was split from in the 2026-09 migration against 3 public sources on 2 hosts/.test(tA.say),
      "F1 carry: a record whose every corroboration is a migration carry reads as carried over and not re-read, on the badge and in the sentence");
    ok(tS && tS.carry === "some" && /3 sources on 2 hosts, 1 of 3 carried over in the 2026-09 migration and not re-read since$/.test(tS.label) && /^An agent checked this against 3 public sources/.test(tS.say) && /1 of its 3 checks were carried over/.test(tS.say),
      "F1 carry: where only some corroborations are carries, the label says how many of the record's checks were");
    ok(plainRes.plain.get(`${RAIL}:rule.r1`).carry === undefined && !/carried over/.test(plainRes.plain.get(`${RAIL}:rule.r1`).label + plainRes.plain.get(`${RAIL}:rule.r1`).say),
      "F1 carry: a freshly corroborated record reads exactly as before, with no carry wording");
    ok(pageA.includes("carried over from the record it was split from in the 2026-09 migration and not re-read since") && /Of these, 1 record rests only on checks carried over from the record it was split from/.test(pageA) && /Of these, 1 record in part on checks carried over/.test(pageS) && !/carried over/.test(productHtml(plainRes.data.products[0], plainRes.plain)),
      "F1 carry: the product page badge and its introduction say so, for all and for some, and a fresh page says nothing of it");
    const noCheck = d => JSON.stringify(d).replace(/"check":(\{[^}]*\}|null)/g, '"check":0');
    const carriedOf = res => res.data.products[0].rules.find(r => r.uid === `${RAIL}:rule.r1`).check.carried;
    ok(noCheck(allC.data) === noCheck(plainRes.data) && noCheck(someC.data) === noCheck(plainRes.data) && !/carried over|migration/.test(JSON.stringify(allC.data))
      && carriedOf(allC) === 3 && carriedOf(someC) === 1 && carriedOf(plainRes) === 0 && JSON.stringify(allC.data.products[0].rules.find(r => r.uid === `${RAIL}:rule.r1`).check) === '{"sources":3,"hosts":2,"carried":3}',
      "product member check: products.json differs between a carried and a fresh corroboration only in that member's check.carried (3 of 3, 1 of 3, 0 of 3), and its wording never mentions a carry");
    ok(compareProducts(allC.data.products, () => 0, allC.plain)[0].cy === 1 && !("cy" in compareProducts(plainRes.data.products, () => 0, plainRes.plain)[0]) && tierText(allC.plain, r1)[1] === tA.label,
      "F1 carry: the compare column counts the carried members and its rule badge reads the carried label");
  }

  // 1. The derivation: definition and anchor decide what is a product; the floor decides what gets a page.
  ok(problems.length === 0 && uids(data.products) === `${RAIL}:${T}`, `product derivation: the anchored type with ${PRODUCT_FLOOR} or more Rules is the one product with a page (${uids(data.products)})`);
  ok(uids(data.thin) === `${RAIL}:txn.thin` && /too few records held to render a page/.test(data.thin[0]?.why || "") && /an authorisation of its own/.test(data.thin[0]?.anchor || ""),
    "product derivation: an anchored type below the floor is a product with too few records to render, and is listed as exactly that");
  ok(uids(data.candidates) === `${RAIL}:txn.cand` && /no authorisation, lifecycle or code set of its own/.test(data.candidates[0]?.why || ""),
    "product derivation: a type with rules and no anchor is a candidate, said differently from a thin product");
  ok(uids(data.entry_classes) === `${RAIL}:txn.sec` && data.entry_classes[0].sec_code === "WEB",
    "product derivation: an anchored type carrying a sec_code is the rail's own entry class, not a product");
  const listed = [...data.products, ...data.thin, ...data.candidates, ...data.entry_classes].map(x => x.uid);
  ok(!listed.includes(`${RAIL}:txn.basic`) && !listed.includes(`${RAIL}:txn.other`),
    "product derivation: a type with one rule and no anchor is listed nowhere");
  ok(JSON.stringify(data.counts) === JSON.stringify({ products: 2, rendered: 1, thin: 1, candidates: 1, entry_classes: 1, rails: 1 }) && data.derivation.floor === PRODUCT_FLOOR && /page threshold/.test(data.derivation.floor_meaning),
    "product derivation: the counts add up, and products.json states the floor as a page threshold");
  const p = data.products[0];
  ok(p.counts.rules === 6 && p.rules.some(r => r.uid === `${RAIL}:rule.r6` && r.also_applies_to.length === 1) && p.rules.every(r => r.via === "applies_to" || r.via === "both"),
    "product membership: every Rule applying to the type is a member, and one that also applies to another type says so");
  ok(uids(p.states) === `${RAIL}:state.s1,${RAIL}:state.s2`,
    "product membership: a state governed by a Rule shared with another type is not the product's own, and own states run in precedes order");
  ok(uids(p.code_sets) === `${RAIL}:codeset.c` && uids(p.mandates) === `${RAIL}:mandate.m`,
    "product membership: the code set and the authorisation that point only at the product's own records are its own");
  ok(p.exceptions.length === 1 && p.exceptions[0].shared === true && p.exceptions[0].via.length === 2,
    "product membership: an exception a rail-wide Rule is part of is shared with the rail, reached from the authorisation and from a product Rule");
  ok(p.roles.map(r => `${r.uid}:${r.via.join("+")}`).join(",") === `${RAIL}:role.p:given_by+binds,${RAIL}:role.q:given_to`,
    "product membership: roles come from the authorisation's given_by and given_to and from binds on product Rules");
  ok(p.differs.length === 1 && p.differs[0].facet === "limits" && uids(p.differs[0].rules) === `${RAIL}:rule.r1`,
    "product view: a rail fact that lists a product Rule is where the rail's answer differs, naming that Rule");
  ok(p.inherited.some(i => i.facet === "finality" && i.fact_uid === `${RAIL}:finality`) && p.inherited.some(i => i.facet === "return" && i.fact_uid === null)
    && !p.inherited.some(i => ["limits", "recall", "refund", "hours", "messages"].includes(i.facet)),
    "product view: every facet with no product Rule is inherited, with the rail's fact where one exists and a gap where none does");
  ok(!("status" in p) && !("confidence" in p) && !("basis" in p) && !("currency" in p) && p.transaction_type.status === "draft" && p.trust.by_status.draft === p.trust.members,
    "product view: the view carries no status, confidence, basis or currency of its own; the records do, and the trust block only counts them");
  ok(!JSON.stringify(p).includes(FACT_TEXT), "product view: no rail fact statement is copied into the view");
  ok(p.rules.find(r => r.uid === `${RAIL}:rule.r4`).parameters[0].text === "Self-test fixture: 2 banking days",
    "product view: a typed time window on a product Rule is carried as the record's own text");
  const r1src = p.rules.find(r => r.uid === `${RAIL}:rule.r1`).sources;
  const r2src = p.rules.find(r => r.uid === `${RAIL}:rule.r2`).sources;
  ok(r1src.length === 1 && r1src[0].uid === `${RAIL}:src.fixture` && r1src[0].url === "https://fixture.invalid/rulebook" && r1src[0].edition === "Self-test fixture edition 1" && r1src[0].source_class === "authoritative_primary" && r1src[0].section === "Self-test fixture section 4.2",
    "product member sources (citation-proposal decision 3): a Rule's sourced_from RuleSource carries its url, edition, source class and section onto products.json");
  ok(Array.isArray(r2src) && r2src.length === 0, "product member sources: a Rule with no sourced_from link carries an empty sources list, not an invented one");
  ok(Array.isArray(p.transaction_type.sources) && Array.isArray(p.mandates[0].sources) && Array.isArray(p.states[0].sources) && Array.isArray(p.code_sets[0].sources),
    "product member sources: every member kind (transaction type, mandate, state, code set) carries a sources list, empty where the record cites nothing");

  // 2. The page: every block renders from the records, and the page says what it does not assert.
  const html = productHtml(p);
  const page = productPage(pageTpl, p, { tokens: ":root{--x:1}", built: SNAP, commit: "selftest" });
  for (const id of ["what", "who", "auth", "states", "codes", "timings", "rules", "inherited", "differs", "shared"]) ok(html.includes(`id="${id}"`), `product page: renders the ${id} block`);
  ok(html.includes(PRODUCT_INHERITED) && html.includes(PRODUCT_INHERITED_NONE) && html.includes('href="index.html#fact-finality"'),
    "product page: an inherited facet says the rail's answer is linked and that whether it applies unchanged is not asserted, and links the fact");
  ok(!html.includes(FACT_TEXT) && !page.includes(FACT_TEXT), "product page: no rail fact statement appears on the page");
  ok(html.includes("shared with the rail") && html.includes("Self-test fixture: 2 banking days") && html.includes("Self-test fixture value") && html.includes("Self-test fixture note."),
    "product page: the shared exception, the typed window, the code set values and the authorisation's link notes all render");
  ok(!page.includes("—") && /<title>Self-test fixture product: a product on Self-test fixture rail fixp<\/title>/.test(page) && page.includes('id="orca-product"'),
    "product page: no em dash, a title of its own, and the view embedded as data");
  ok(page.includes(`<main id="product">\n${html}\n</main>`), "product page: the rendered product is the one productHtml gives, so the check can compare it");

  // 3. The rail page section: present with the product, the thin product and the candidate; absent elsewhere.
  const sec = railProductsHtml(data, RAIL);
  ok(sec && sec.includes('href="thing.html"') && /Self-test fixture txn\.thin<\/b>: a product \(an authorisation of its own\) with too few records held to render a page/.test(sec)
    && /One other transaction type holds rules on this rail but no authorisation, lifecycle or code set of their own, so each is a transaction type and not a product: <b>Self-test fixture txn\.cand<\/b> \(5 rules\)/.test(sec) && !sec.includes("txn.sec") && !sec.includes(FACT_TEXT),
    "rail page section: lists the product with its page, the thin product as too few records to render, and the candidates once under a shared reason, in different words");
  ok(railProductsHtml(data, "fixq") === null, "rail page section: a rail with no product gets no section at all, so its page is byte-identical");

  // 4. Every published file agrees with the records, and the build is refused when one stops doing so.
  const { corpus: pc, format_version, built: pb, snapshot: ps, commit: pcm, ...rest } = data;
  const files = {
    "core.json": JSON.stringify({ records }),
    "products.json": JSON.stringify({ corpus: pc, ...prov, license: LIC, ...rest }),
    [p.page]: page,
    [p.file]: JSON.stringify({ corpus: "orca-product", ...prov, license: LIC, uid: p.uid, rail: p.rail, page: `../../../${p.page}`, product: p }),
    [`${RAIL}/index.html`]: `<html><body><section class="profile" id="profile" hidden></section>${sec}</body></html>`,
    "fixq/index.html": `<html><body><section class="profile" id="profile" hidden></section></body></html>`,
    "llms.txt": `- [products.json](products.json): 1 product view with a page on 1 rail (${p.uid}).\n`,
  };
  const complaints = (over = {}) => { const out = []; checkProducts(f => Object.hasOwn(over, f) ? over[f] : (Object.hasOwn(files, f) ? files[f] : null), corpus, tpl, out); return out; };
  ok(complaints().length === 0, `product published: products.json, the page, the data file, both rail pages and llms.txt agree with the records (${complaints().join(" | ") || "no complaint"})`);
  ok(complaints({ "products.json": null }).some(x => /products\.json: missing/.test(x)), "product refused: a build with Core rails that publishes no products.json");
  ok(complaints({ "core.json": null }).some(x => /no core\.json exists/.test(x)), "product refused: a products.json with no core.json to derive it from");
  ok(complaints({ "products.json": files["products.json"].replace('"rendered":1', '"rendered":2') }).some(x => /products\.json: counts/.test(x)), "product refused: counts products.json does not get from core.json");
  ok(complaints({ "products.json": files["products.json"].replace(`"slug":"thing"`, `"slug":"thong"`) }).some(x => /products is not what core\.json gives/.test(x)), "product refused: a product view that is not the one the records give");
  ok(complaints({ "products.json": files["products.json"].replace("https://fixture.invalid/rulebook", "https://fixture.invalid/tampered") }).some(x => /products is not what core\.json gives/.test(x)), "product refused (decision 3): a member's source url that products.json does not get from core.json");
  ok(complaints({ "products.json": files["products.json"].replace('"check":null', '"check":{"sources":9,"hosts":9,"carried":0}') }).some(x => /dist\/products\.json: \S+ in \S+ carries check \{"sources":9,"hosts":9,"carried":0\}, but core\.json gives null/.test(x)), "product refused (the maintainer 2026-09-28): a member's check that products.json does not get from core.json");
  ok(complaints({ [p.file]: files[p.file].replace('"check":null', '"check":{"sources":9,"hosts":9,"carried":0}') }).some(x => /holds a view that is not the one products\.json holds/.test(x)), "product refused (the maintainer 2026-09-28): the same edit in a product's own data file");
  ok(complaints({ "products.json": files["products.json"].replace('"snapshot":"2026-09-20"', '"snapshot":"2020-01-01"') }).some(x => /stamped snapshot/.test(x)), "product refused: a products.json stamped with a snapshot that is not the corpus's");
  ok(complaints({ [p.page]: null }).some(x => /thing\.html: missing/.test(x)), "product refused: a product listed with a page that was not written");
  ok(complaints({ [p.page]: page.replace('"slug":"thing"', '"slug":"thong"') }).some(x => /data block is not the view products\.json holds/.test(x)), "product refused: a page whose data block is not its product's view");
  ok(complaints({ [p.page]: page.replace("Self-test fixture statement of rule.r1.", "Self-test fixture: a sentence the records do not say.") }).some(x => /not the one its own records give/.test(x)), "product refused: a sentence on the page that its records do not give");
  ok(complaints({ [p.file]: null }).some(x => /thing\.json: missing/.test(x)), "product refused: a product listed with a data file that was not written");
  ok(complaints({ [`${RAIL}/index.html`]: files["fixq/index.html"] }).some(x => /Products on this rail section is not the one products\.json gives/.test(x)), "product refused: a rail page with products that carries no section, or another one");
  ok(complaints({ "fixq/index.html": files[`${RAIL}/index.html`] }).some(x => /lists no product on fixq/.test(x)), "product refused: a section on a rail page that products.json gives no product");
  ok(complaints({ "llms.txt": "" }).some(x => /llms\.txt does not describe it/.test(x)), "product refused: products.json published and llms.txt silent about it");
  const bad = productData({ records: [...records, txn("txn.index"), ...[1, 2, 3, 4, 5].map(n => rule(`rule.i${n}`, ["txn.index"])), rec("Mandate", "mandate.m4", { summary: "Self-test fixture mandate four.", form: "Self-test fixture form.", scope: ["Self-test fixture scope."], relations: [rel("authorises", `${RAIL}:txn.index`)] })] }, corpus, templateHelpers(tpl), prov);
  ok(bad.problems.length === 1 && /txn\.index cannot be one/.test(bad.problems[0]) && uids(bad.data.products) === `${RAIL}:${T}`,
    "product refused: a product whose page would collide with the rail's index.html");

  console.log(fails ? `products --self-test: ${fails} failure(s)` : "products --self-test: all passed");
  return fails ? 1 : 0;
}

// ---------- --self-test: Rule reach, Move 1, on an in-memory fixture ----------
// One rail whose limits card gains Rules, an exception and a state, and one rail whose fact already
// lists its only faceted Rule. The derivation, the byte-identical page for the second rail and every
// refusal in checkReach are shown on records that never leave this function.
function reachSelfTest() {
  let fails = 0;
  const ok = (cond, label) => { console.log(`${cond ? "PASS" : "FAIL"} ${label}`); if (!cond) fails++; };
  const A = "fixr", B = "fixs";
  const cur = (status = "draft") => ({ effective_since: "Long-standing", effective_to: null, effective_note: "Self-test fixture.", source_edition: "Self-test fixture", last_verified: null, verified_by: null, status, superseded_by: null, corroboration: [] });
  const rel = (type, to, more = {}) => ({ type, to, ...more });
  const rec = (rail, cls, id, more = {}) => ({ uid: `${rail}:${id}`, id, rail, class: cls, name: `Self-test fixture ${id}`, relations: [], basis: { sources: "Self-test fixture.", confidence: "low" }, currency: cur(), source_class: null, effective_status: "draft", effective_status_reason: null, ...more });
  const rule = (rail, id, facet, rels = [], more = {}) => rec(rail, "Rule", id, { statement: `Self-test fixture statement of ${id}.`, rests_on: "rule", ...(facet ? { facet } : {}), relations: rels, ...more });
  const fact = (rail, facet, rules) => ({ uid: `${rail}:${facet}`, id: facet, rail, kind: "rail-fact", facet, name: `Self-test fixture question about ${facet}?`, statement: "Self-test fixture fact.", rules: rules.map(r => `${rail}:${r}`), exceptions: ["None known."], applies_to: "Self-test fixture scope", caveat: null, relations: [], basis: { sources: "Self-test fixture.", confidence: "low" }, currency: cur(), source_class: null, effective_status: "draft", effective_status_reason: null });
  const u = id => `${A}:${id}`;
  const records = [
    rec(A, "TransactionType", "txn.a", { name: "Self-test fixture type A", summary: "Self-test fixture.", sec_code: null, directions: ["credit"], account_types: ["any"], value: true }),
    rec(A, "TransactionType", "txn.b", { name: "Self-test fixture type B", summary: "Self-test fixture.", sec_code: null, directions: ["credit"], account_types: ["any"], value: true }),
    rec(A, "RuleSource", "src.s", { summary: "Self-test fixture source.", publisher: "Self-test", url: "https://fixture.invalid/s", source_class: "secondary", kind: "fixture", edition: "fixture", access: "open", consulted_on: "2026-09-01" }),
    rule(A, "rule.l1", "limits"),
    rule(A, "rule.d1", "limits", [rel("sourced_from", u("src.s"), { section: "Self-test section 1" })], { effective_status: "corroborated", currency: cur("corroborated") }),
    rule(A, "rule.d2", "limits", [rel("applies_to", u("txn.a")), rel("applies_to", u("txn.b"))]),
    rule(A, "rule.p1", "limits"),
    rule(A, "rule.s1", "limits", [], { currency: cur("superseded") }),
    rule(A, "rule.n1", null),
    rule(A, "rule.f1", "finality"),
    rec(A, "Exception", "exc.e1", { summary: "Self-test fixture exception one.", money_moves: true, outcome: "Self-test fixture.", relations: [rel("governed_by", u("rule.l1"))] }),
    rec(A, "Exception", "exc.e2", { summary: "Self-test fixture exception two.", money_moves: true, outcome: "Self-test fixture.", relations: [rel("governed_by", u("rule.p1"))] }),
    rec(A, "Exception", "exc.e3", { summary: "Self-test fixture exception three.", money_moves: true, outcome: "Self-test fixture.", relations: [rel("governed_by", u("rule.l1"))] }),
    rec(A, "LifecycleState", "state.s1", { summary: "Self-test fixture state.", terminal: false, money_moved: "no", relations: [rel("governed_by", u("rule.d1"))] }),
    fact(A, "limits", ["rule.l1"]), fact(A, "finality", ["rule.f1"]),
    rule(B, "rule.k1", "limits"), fact(B, "limits", ["rule.k1"]),
  ];
  // A product that lists rule.p1 and exc.e3; reachData reads only the uids a product page shows.
  const products = { products: [{ uid: u("txn.p"), rules: [{ uid: u("rule.p1") }], mandates: [], states: [], code_sets: [], reason_codes: [], exceptions: [{ uid: u("exc.e3") }], roles: [] }] };
  const { byRail, counts } = reachData({ records }, products);
  const blk = byRail[A]?.facts[u("limits")];
  ok(blk && JSON.stringify(blk.groups.map(g => [g.label, g.rules])) === JSON.stringify([["All entries", [u("rule.d1")]], ["Only for Self-test fixture type A", [u("rule.d2")]], ["Only for Self-test fixture type B", [u("rule.d2")]]]),
    "rule reach: a card gains the same-facet Rules its fact does not list, All entries first, and a Rule applying to two types under each");
  ok(blk && !JSON.stringify(blk).match(/rule\.(l1|p1|s1|n1|f1)/),
    "rule reach: a listed Rule, one a product view lists, a superseded one, one with no facet and one on another facet are not added");
  ok(blk && JSON.stringify(blk.governed) === JSON.stringify([u("exc.e1"), u("state.s1")]),
    "rule reach: an exception governed by a listed Rule and a state governed by a derived Rule are listed; one governed by a Rule the card does not show, or shown on a product, is not");
  ok(!byRail[A].facts[u("finality")] && !byRail[B], "rule reach: a card with nothing to add gets no block, and a rail with nothing to add gets no data at all");
  const d1 = byRail[A].records[u("rule.d1")];
  ok(d1.text === "Self-test fixture statement of rule.d1." && d1.rests_on === "rule" && d1.cites[0].section === "Self-test section 1" && byRail[A].sources[u("src.s")]?.url === "https://fixture.invalid/s" && d1.trust.status === "corroborated",
    "rule reach: an added Rule opens with its own statement, what it rests on, its own sources and its own trust tier");
  ok(counts[A].rules === 2 && counts[A].others === 2 && counts[A].cards === 1 && /2 Rules and 2 Exceptions or lifecycle states .* on 1 fact cards on 1 rail \(fixr 2 Rules and 2 others\)/.test(reachLine({ counts })),
    "rule reach: the build line counts the Rules and the exceptions or states added, per rail");
  // F1 (architecture review): an added Rule whose only corroboration is a migration carry carries that
  // into the trust the page reads, and the page's own tier() words it as carried over and not re-read.
  {
    const chk = notes => ({ source: u("src.s"), checked_on: "2026-09-01", checked_by: "self-test", notes });
    const carried = records.map(r => r.uid === u("rule.d1") ? { ...r, currency: { ...cur("corroborated"), corroboration: [chk("Carried over by the 2026-09 Orca Core migration from fixr:old, whose check confirmed this line.")] } } : r);
    const fresh = records.map(r => r.uid === u("rule.d1") ? { ...r, currency: { ...cur("corroborated"), corroboration: [chk("Self-test fixture.")] } } : r);
    const tC = reachData({ records: carried }, products).byRail[A].records[u("rule.d1")].trust, tF = reachData({ records: fresh }, products).byRail[A].records[u("rule.d1")].trust;
    const H = templateHelpers(readFileSync("site/template.html", "utf8"))("2026-09-20", "Self-test fixture authority");
    ok(tC.sources.length === 1 && tC.sources[0].carried === true && tF.sources[0].carried === undefined
      && /^Corroborated by an agent \(.*\), 1 source on 1 host, carried over from the record it was split from in the 2026-09 migration and not re-read since$/.test(H.tier(tC).label) && !/carried/.test(H.tier(tF).label),
      "F1 carry: a Rule under \"More rules\" whose corroboration is a migration carry reads as carried over and not re-read; a fresh one reads as before");
  }

  // The page. A rail with nothing to add is rendered from the template with the renderer removed
  // whole, which is the template as it was before this block existed: byte-identical.
  const tpl = readFileSync("site/template.html", "utf8");
  const lines = tpl.split("\n"), kept = [];
  let inside = false;
  for (const l of lines) { if (/^\s*\/\/MORE\{$/.test(l)) inside = true; else if (/^\s*\/\/\}MORE$/.test(l)) inside = false; else if (!inside) kept.push(l); }
  const without = reachTemplate(tpl, false), withIt = reachTemplate(tpl, true);
  ok(without === kept.join("\n") && !/MORE|moreInto|moreBlock/.test(without),
    "rule reach, byte-identical: a rail with nothing to add gets the template with every trace of the renderer removed");
  ok(withIt.includes("function moreBlock(") && withIt.includes("moreInto();") && !/\/\/(MORE\{|\}MORE)/.test(withIt),
    "rule reach: a rail with something to add gets the renderer and its call, and no marker lines");
  const page = (t, more) => t.replace("__DATA__", () => JSON.stringify({ corpus: "orca-reason-codes", facts: [], ...(more ? { more } : {}) }).replace(/</g, "\\u003c"));
  const files = {
    "core.json": JSON.stringify({ records }), "products.json": JSON.stringify(products),
    [`${A}/index.html`]: page(withIt, byRail[A]), [`${B}/index.html`]: page(without, null),
  };
  const corpus = { rails: [{ rail: A }, { rail: B }] };
  const complaints = (over = {}) => { const out = []; checkReach(f => Object.hasOwn(over, f) ? over[f] : (Object.hasOwn(files, f) ? files[f] : null), corpus, tpl, out); return out; };
  ok(complaints().length === 0, `rule reach published: both rail pages agree with core.json and products.json (${complaints().join(" | ") || "no complaint"})`);
  const edited = structuredClone(byRail[A]); edited.facts[u("limits")].groups[0].rules.push(u("rule.l1"));
  ok(complaints({ [`${A}/index.html`]: page(withIt, edited) }).some(x => /not the ones core\.json and products\.json give/.test(x)), "rule reach refused: a card listing a Rule the records do not add there");
  ok(complaints({ [`${A}/index.html`]: page(without, null) }).some(x => /not the ones core\.json and products\.json give/.test(x)), "rule reach refused: a rail page missing the further rules its records give");
  ok(complaints({ [`${A}/index.html`]: page(without, byRail[A]) }).some(x => /not the renderer that shows them/.test(x)), "rule reach refused: further rules in the data with no renderer to show them");
  ok(complaints({ [`${B}/index.html`]: page(without, byRail[A]) }).some(x => /core\.json gives none on fixs/.test(x)), "rule reach refused: further rules on a rail page whose records give none");
  ok(complaints({ [`${B}/index.html`]: page(withIt, null) }).some(x => /renderer with nothing to render/.test(x)), "rule reach refused: the renderer on a rail page with nothing to render, which would break byte-identity");
  ok(complaints({ "products.json": JSON.stringify({ products: [] }) }).some(x => /not the ones core\.json and products\.json give/.test(x)), "rule reach refused: a card that leaves out what a product view no longer lists");

  console.log(fails ? `rule reach --self-test: ${fails} failure(s)` : "rule reach --self-test: all passed");
  return fails ? 1 : 0;
}

// ---------- --self-test: the change calendar (an unpublished project note, decision 1) ----------
// Part A tests computeUpcoming directly, in memory, against small fixture records: the schema
// field's meaning (a future effective_since or effective_to, a supersedes pair collapsing to one
// replaced_by entry, a note-mentioned date with the keeps exclusion, the two build refusals, the
// typed-only passed tier, and the git-unavailable fallback). Part B runs one real build of the
// whole repository at today's date, as a production build runs it (realCorpusBuildDate), and
// checks what that build published against the corpus it was built from. Since D5 the snapshot is
// the build date, so which changes are upcoming and which have passed moves every day and with
// every merge: Part B therefore asserts properties that hold at any date (every typed future date
// is listed, a pair is one entry, no note restates a typed date, the three tiers sit on the right
// side of the snapshot) and leaves each specific calendar state (a takes_effect date, a stops_applying
// date restated in its own note, a supersedes pair, the Rule pairs that carry a date in their own
// note) to Part A's fixtures, whose records and dates it controls. It then checks refusals against
// that build's own published files with checkPublished directly, the same way the PS-12 and PS-7
// tamper tables above do, plus two rebuilds for the two refusals that only a fresh build (schema
// validation; the corpus-wide integrity checks) can raise.
function upcomingSelfTest() {
  let fails = 0;
  const ok = (cond, label) => { console.log(`${cond ? "PASS" : "FAIL"} ${label}`); if (!cond) fails++; };

  // ---- Part A: computeUpcoming on small fixtures ----
  {
    const SNAP = "2026-09-20", BUILT = "2026-09-24";
    const gitDate = () => "2026-09-01";
    const cur = (more = {}) => ({ effective_since: "2020-01-01", effective_to: null, effective_note: "Self-test fixture.", source_edition: "fixture", last_verified: null, verified_by: null, status: "corroborated", superseded_by: null, corroboration: [], ...more });
    const entry = (uid, more = {}) => { const [rail, id] = uid.split(":"); return { uid, rail, id, name: `Self-test ${id}`, effective_status: more.currency?.status || "corroborated", source_class: "secondary", currency: cur(), ...more }; };
    const core = (uid, cls, more = {}) => { const [rail, id] = uid.split(":"); return { uid, rail, id, class: cls, name: `Self-test ${id}`, effective_status: more.currency?.status || "corroborated", source_class: "secondary", relations: [], currency: cur(), ...more }; };

    const e1 = entry("fx:E1", { currency: cur({ effective_since: "2027-01-01" }) });
    const e2 = entry("fx:E2", { currency: cur({ effective_to: "2027-06-01" }) });
    const e5 = entry("fx:E5", { currency: cur({ effective_note: "Keeps the same window, unchanged through 2030-01-01. A further change is due 2027-08-15." }) });
    const pred = core("fx:rule.old", "Rule", { currency: cur({ effective_to: "2027-03-01" }) });
    const succ = core("fx:rule.new", "Rule", { currency: cur({ effective_since: "2027-03-01", status: "draft" }), relations: [{ type: "supersedes", to: "fx:rule.old" }] });
    const rA = computeUpcoming([e1, e2, e5], [], [pred, succ], SNAP, gitDate, BUILT);
    const has = (list, f) => list.find(f);
    ok(rA.problems.length === 0, `positive fixture: no problems (${rA.problems.join("; ")})`);
    ok(has(rA.dated, d => d.uid === "fx:E1" && d.kind === "takes_effect" && d.date === "2027-01-01"), "dated: a typed future effective_since reads takes_effect");
    ok(has(rA.dated, d => d.uid === "fx:E2" && d.kind === "stops_applying" && d.date === "2027-06-01"), "dated: a typed future effective_to reads stops_applying");
    const rep = has(rA.dated, d => d.kind === "replaced_by");
    ok(rep && rep.uid === "fx:rule.old" && rep.date === "2027-03-01" && rep.successor?.uid === "fx:rule.new" && rep.successor.status === "draft", `dated: a supersedes pair collapses to one replaced_by entry naming the successor (${JSON.stringify(rep)})`);
    ok(!has(rA.dated, d => d.uid === "fx:rule.new") && !has(rA.dated, d => d.uid === "fx:rule.old" && d.kind === "stops_applying"), "dated: the pair's own takes_effect and stops_applying are suppressed, not counted a second and third time");
    ok(rA.dated.length === 3, `dated: exactly three entries, one per real change (${rA.dated.length})`);

    // Schema decision 2026-09-26: supersedes also runs CodeSet to CodeSet, and computeUpcoming
    // collapses that pair into one replaced_by entry the same way it does for Rules, with no
    // class check of its own (it reads relations and currency alone).
    const predCS = core("fx:codeset.old", "CodeSet", { currency: cur({ effective_to: "2027-05-01" }) });
    const succCS = core("fx:codeset.new", "CodeSet", { currency: cur({ effective_since: "2027-05-01", status: "draft" }), relations: [{ type: "supersedes", to: "fx:codeset.old" }] });
    const rCS = computeUpcoming([], [], [predCS, succCS], SNAP, gitDate, BUILT);
    const repCS = has(rCS.dated, d => d.kind === "replaced_by");
    ok(repCS && repCS.uid === "fx:codeset.old" && repCS.date === "2027-05-01" && repCS.successor?.uid === "fx:codeset.new" && repCS.successor.status === "draft", `dated: a CodeSet supersedes pair collapses to one replaced_by entry naming the successor (${JSON.stringify(repCS)})`);
    ok(rCS.dated.length === 1, `dated: the CodeSet pair reads as exactly one entry (${rCS.dated.length})`);
    ok(rA.mentioned.length === 1 && rA.mentioned[0].uid === "fx:E5" && rA.mentioned[0].date === "2027-08-15", `mentioned: the kept date is excluded and the other future date is read once (${JSON.stringify(rA.mentioned)})`);

    // Defect 1 (reviewer, HIGH, double count): a supersedes pair whose successor's own note
    // restates the same date its currency.effective_since already types (the corpus does this on
    // us-ach:rule.limits-the-ceiling-that-is-coming and three pix *-from-2026 Rules) must not also
    // publish a second, mentioned entry for the one change the replaced_by entry already names.
    const pred2 = core("fx:rule.old2", "Rule", { currency: cur({ effective_to: "2027-04-01" }) });
    const succ2 = core("fx:rule.new2", "Rule", {
      currency: cur({ effective_since: "2027-04-01", status: "draft", effective_note: "The line itself dates this from 2027-04-01." }),
      relations: [{ type: "supersedes", to: "fx:rule.old2" }],
    });
    const rG = computeUpcoming([], [], [pred2, succ2], SNAP, gitDate, BUILT);
    ok(rG.dated.length === 1 && rG.dated[0].kind === "replaced_by" && rG.mentioned.length === 0,
      `defect 1 (double count): a successor's own note restating its typed effective_since is not also read as mentioned (${rG.dated.length} dated, ${JSON.stringify(rG.mentioned)})`);

    // Defect 2 (reviewer, MEDIUM-HIGH, a citation date read as a change): a read/checked/fetched/
    // drafted verb next to a date in the same sentence marks a citation, not a change, even next
    // to a real change date in the same sentence (the corpus does this on the pix pain012 and
    // pain014 *-from-2026 CodeSets: "in SPI production 2026-10-25, ... read 2026-09-24, gives").
    // A verb many words away in an unrelated clause of a long sentence must not reach across that
    // gap and suppress a real date near it (the corpus does this on rtp:participants: "Editions
    // effective 2026-09-30 and 2026-10-04 add ... arrangements and were not read").
    const e10 = entry("fx:E10", { currency: cur({ effective_note: "In production 2027-05-01, the date the source page, read 2027-04-20, gives for the edition." }) });
    const e11 = entry("fx:E11", { currency: cur({ effective_note: "The count as published, read 2027-04-21, and moves on. Editions effective 2027-05-02 and 2027-05-03 add new arrangements and were not yet read in full." }) });
    const rH = computeUpcoming([e10, e11], [], [], SNAP, gitDate, BUILT);
    ok(has(rH.mentioned, m => m.uid === "fx:E10" && m.date === "2027-05-01") && !has(rH.mentioned, m => m.uid === "fx:E10" && m.date === "2027-04-20"),
      `defect 2: a citation date next to "read" is dropped, the real change date next to it in the same sentence is kept (${JSON.stringify(rH.mentioned.filter(m => m.uid === "fx:E10"))})`);
    ok(has(rH.mentioned, m => m.uid === "fx:E11" && m.date === "2027-05-02") && has(rH.mentioned, m => m.uid === "fx:E11" && m.date === "2027-05-03") && !has(rH.mentioned, m => m.uid === "fx:E11" && m.date === "2027-04-21"),
      `defect 2: a verb far away in an unrelated clause of a long sentence does not suppress the real dates near it (${JSON.stringify(rH.mentioned.filter(m => m.uid === "fx:E11"))})`);

    // A typed date restated in the record's own note is one change, not two (moved here from the
    // real-corpus build, which asserted it on rtp-return-request:UAPA, typed effective_to
    // 2026-09-30 with the same date in its note). Fixed dates, so it stays true as the corpus moves.
    const e12 = entry("fx:E12", { currency: cur({ effective_to: "2027-02-01", effective_note: "Stops applying 2027-02-01 when the new edition takes over." }) });
    const e13 = entry("fx:E13", { currency: cur({ effective_since: "2027-02-02", effective_note: "In force from 2027-02-02 for new participants." }) });
    const rI = computeUpcoming([e12, e13], [], [], SNAP, gitDate, BUILT);
    ok(has(rI.dated, d => d.uid === "fx:E12" && d.kind === "stops_applying" && d.date === "2027-02-01") && has(rI.dated, d => d.uid === "fx:E13" && d.kind === "takes_effect" && d.date === "2027-02-02") && rI.mentioned.length === 0,
      `dated: a typed effective_to or effective_since restated in the record's own note reads once, as dated, and is not also mentioned (${rI.dated.length} dated, ${JSON.stringify(rI.mentioned)})`);
    // The same record once its date has arrived, with nothing superseding it: passed, not dated
    // and not mentioned (the state UAPA is in on 2026-10-01, with fixed dates).
    const rJ = computeUpcoming([e12, e13], [], [], "2027-03-01", gitDate, "2027-03-01");
    ok(rJ.dated.length === 0 && rJ.mentioned.length === 0 && rJ.passed.length === 1 && rJ.passed[0].uid === "fx:E12" && rJ.passed[0].kind === "stops_applying",
      `passed: the same typed effective_to, once the snapshot is past it, moves from dated to passed and is not mentioned (${JSON.stringify({ dated: rJ.dated.length, mentioned: rJ.mentioned.length, passed: rJ.passed.map(p => p.uid) })})`);
    // A supersedes pair is dated before its date (rA above) and passed after it, the state the
    // three pix Rule pairs reached on 2026-10-01 (moved here from the real-corpus build, which
    // asserted them as upcoming at a fixed past date).
    const rK = computeUpcoming([], [], [pred, succ], "2027-03-02", gitDate, "2027-03-02");
    ok(rK.dated.length === 0 && rK.passed.some(p => p.kind === "replaced_by" && p.uid === "fx:rule.old" && p.successor?.uid === "fx:rule.new") && rK.passed.every(p => p.uid === "fx:rule.old"),
      `passed: a supersedes pair whose date has arrived, with the predecessor not yet marked superseded, reads as a replaced_by entry naming the successor in passed (beside the predecessor's own stops_applying) and none in dated (${JSON.stringify({ dated: rK.dated.length, passed: rK.passed.map(p => `${p.kind} ${p.uid}`) })})`);

    // Refusal: a typed future date on a record already superseded.
    const e7 = entry("fx:E7", { currency: cur({ status: "superseded", effective_since: "2099-01-01" }) });
    const rB = computeUpcoming([e7], [], [], SNAP, gitDate, BUILT);
    ok(rB.problems.some(p => p.includes("fx:E7") && p.includes("superseded") && p.includes("2099-01-01")), `refused: a superseded record with a typed future date (${rB.problems.join("; ")})`);

    // Refusal: a supersedes link whose successor has no ISO effective_since.
    const badSucc = core("fx:rule.bad", "Rule", { currency: cur({ effective_since: "not-a-date", status: "draft" }), relations: [{ type: "supersedes", to: "fx:rule.old" }] });
    const rC = computeUpcoming([], [], [pred, badSucc], SNAP, gitDate, BUILT);
    ok(rC.problems.some(p => p.includes("fx:rule.bad") && p.includes("not an ISO date")), `refused: a supersedes link whose successor's effective_since is not ISO (${rC.problems.join("; ")})`);

    // Refusal: a supersedes link whose successor's effective_since precedes the predecessor's effective_to.
    const earlySucc = core("fx:rule.early", "Rule", { currency: cur({ effective_since: "2026-01-01", status: "draft" }), relations: [{ type: "supersedes", to: "fx:rule.old" }] });
    const rD = computeUpcoming([], [], [pred, earlySucc], SNAP, gitDate, BUILT);
    ok(rD.problems.some(p => p.includes("fx:rule.early") && p.includes("2027-03-01") && p.includes("2026-01-01")), `refused: a supersedes link ending before it starts (${rD.problems.join("; ")})`);

    // passed: a typed effective_to in the past, on an unsuperseded record, and nothing else: a
    // note-mentioned past date is deliberately not read (see computeUpcoming's own comment).
    const e8 = entry("fx:E8", { currency: cur({ effective_to: "2020-06-01" }) });
    const e9 = entry("fx:E9", { currency: cur({ effective_note: "This took force 2019-01-01." }) });
    const rE = computeUpcoming([e8, e9], [], [], SNAP, gitDate, BUILT);
    ok(rE.passed.length === 1 && rE.passed[0].uid === "fx:E8" && rE.passed[0].kind === "stops_applying", `passed: a typed effective_to that has arrived, and only that (${JSON.stringify(rE.passed)})`);

    // updated: gitDateOf returning null (no git, or a file it cannot trace) falls back to built.
    const rF = computeUpcoming([e1], [], [], SNAP, () => null, BUILT);
    ok(rF.dated[0]?.updated === BUILT, `updated falls back to the build date when git cannot answer (${rF.dated[0]?.updated})`);
  }

  // ---- Part B: one real build of the whole repository ----
  const dir = mkdtempSync(join(tmpdir(), "orca-upcoming-selftest-"));
  const DATE = realCorpusBuildDate(); // the real corpus at a production build date; specific calendar states are Part A fixtures
  try {
    for (const f of ["scripts", "schema", "site", "corpus", "docs/rails", "LICENSE-DATA.md"]) cpSync(f, join(dir, f), { recursive: true });
    const git = (...a) => spawnSync("git", ["-C", dir, "-c", "user.name=orca-self-test", "-c", "user.email=self-test@orca.invalid", "-c", "commit.gpgsign=false", ...a], { encoding: "utf8" });
    if (spawnSync("git", ["-C", dir, "-c", "init.defaultBranch=main", "init", "-q"], { encoding: "utf8" }).status !== 0) { console.log("FAIL the change calendar self-test could not make a fixture repository, so git is not available here"); return 1; }
    git("add", "-A"); git("commit", "-q", "-m", "fixture: the corpus arrives");
    const build = () => { const res = spawnSync(process.execPath, ["scripts/build.mjs"], { cwd: dir, env: { ...process.env, ORCA_BUILD_DATE: DATE }, encoding: "utf8" }); return { code: res.status, text: `${res.stdout || ""}${res.stderr || ""}` }; };
    const read = f => existsSync(join(dir, "dist", f)) ? readFileSync(join(dir, "dist", f), "utf8") : null;
    const readJson = f => JSON.parse(read(f));
    const lastLine = t => t.trim().split("\n").filter(l => l.startsWith("  upcoming:")).at(-1) || t.trim().split("\n").slice(-3).join(" | ");

    const b0 = build();
    ok(b0.code === 0, `the whole repository builds (${lastLine(b0.text)})`);
    if (b0.code !== 0) return fails ? 1 : 0;
    const up = readJson("data/upcoming.json");
    ok(up.corpus === "orca-upcoming" && up.format_version && up.built && up.snapshot && up.commit && up.license?.spdx, `upcoming.json carries the standard envelope (${up.license?.spdx})`);
    ok(up.counts.dated === up.dated.length && up.counts.mentioned === up.mentioned.length && up.counts.passed === up.passed.length, "upcoming.json's counts agree with its own lists");
    // What the real build published, checked against the corpus it was built from and true at any
    // build date. Each of these used to name one real record in its calendar state at a fixed past
    // date (us-ach:R90 takes effect 2028-03-17; the Same Day ceiling pair as replaced_by;
    // rtp-return-request:UAPA stops_applying 2026-09-30 and not mentioned; the three pix Rule pairs
    // as replaced_by 2026-10-01; six spurious mentioned entries absent). Those states move with the
    // corpus, so each is now stated as a rule over whatever the corpus holds, and the same
    // calendar states are asserted on fixed-date fixtures in Part A.
    ok(up.snapshot === DATE && up.built === DATE, `the real build is taken at the build date: snapshot ${up.snapshot} and built ${up.built} are ${DATE}`);
    ok(up.dated.every(d => d.date > DATE) && up.mentioned.every(m => m.date > DATE) && up.passed.every(x => x.date <= DATE),
      `dated and mentioned entries are all after the snapshot and passed entries are all on or before it (${up.dated.length} dated, ${up.mentioned.length} mentioned, ${up.passed.length} passed)`);
    const reps = up.dated.filter(d => d.kind === "replaced_by");
    const badRep = reps.filter(d => !(d.successor?.uid && d.successor.effective_since === d.date
      && !up.dated.some(x => x.uid === d.successor.uid && x.kind === "takes_effect") && !up.dated.some(x => x.uid === d.uid && x.kind === "stops_applying")));
    ok(!badRep.length, `each of the ${reps.length} replaced_by entries names a successor taking effect on its date, and neither half of the pair is counted again as takes_effect or stops_applying (${badRep.length ? JSON.stringify(badRep.map(d => d.uid)) : "none counted twice"})`);
    const restated = up.mentioned.filter(m => m.date === m.effective_since || m.date === m.effective_to || up.dated.some(d => d.uid === m.uid && d.date === m.date) || up.dated.some(d => d.successor?.uid === m.uid && d.successor.effective_since === m.date));
    ok(!restated.length, `none of the ${up.mentioned.length} mentioned entries restates a date its own record already types, or a pair's date already read as replaced_by (${restated.length ? JSON.stringify(restated.map(m => [m.uid, m.date])) : "none present"})`);
    // Independent of computeUpcoming: every typed future date on a record that is not superseded
    // must be listed, as its own entry or as the replaced_by entry that names its pair.
    const pubCorpus = JSON.parse(read("corpus.json")), pubCore = JSON.parse(read("core.json"));
    const typed = [];
    for (const r of [...pubCorpus.entries, ...pubCorpus.facts, ...pubCore.records.filter(r => r.class !== "RuleSource" && r.class !== "ReasonCode")]) {
      const c = r.currency;
      if (!c || c.status === "superseded") continue;
      for (const date of [c.effective_since, c.effective_to]) if (isIsoDate(date || "") && date > DATE) typed.push([r.uid, date]);
    }
    const unlisted = typed.filter(([uid, date]) => !up.dated.some(d => (d.uid === uid && d.date === date) || (d.successor?.uid === uid && d.successor.effective_since === date)));
    ok(!unlisted.length, `every typed future effective_since or effective_to the corpus holds on a record not yet superseded (${typed.length}) is a dated entry or the pair it belongs to (${unlisted.length ? JSON.stringify(unlisted.slice(0, 5)) : "none missing"})`);
    const xml = read("data/upcoming.xml");
    const xmlEntries = (xml.match(/<entry>/g) || []).length;
    ok(xmlEntries === up.dated.length + up.mentioned.length && !xml.includes("\u2014") && xml.startsWith("<?xml"), `upcoming.xml: ${xmlEntries} entries, one per dated and mentioned item (${up.dated.length} + ${up.mentioned.length})`);
    const index = read("index.html");
    const headCount = /id="d-upc-head"><b>(\d+)<\/b>/.exec(index || "");
    ok(!!headCount && Number(headCount[1]) === up.dated.length, `index.html: the Coming up section's dated count agrees with upcoming.json (${headCount ? headCount[1] : "missing"} vs ${up.dated.length})`);

    // Refused, checked directly against this build's own published files (no rebuild needed).
    const tamper = [
      ["an entry is dropped from the feed", "data/upcoming.xml", s => s.replace(/<entry>[\s\S]*?<\/entry>\n/, ""), "dist/data/upcoming.xml:"],
      ["upcoming.json's dated count disagrees with its own list", "data/upcoming.json", s => { const j = JSON.parse(s); j.counts.dated += 1; return JSON.stringify(j); }, "counts.dated says"],
      ["the index page's Coming up count is tampered", "index.html", s => s.replace(/id="d-upc-head"><b>\d+/, `id="d-upc-head"><b>${up.dated.length + 1}`), "coming up (dated)"],
    ];
    for (const [label, file, change, expect] of tamper) {
      const got = checkPublished(f => f === file ? change(read(f)) : read(f));
      const line = got.find(l => l.includes(expect));
      ok(!!line, `refused: ${label}${line ? ` (${line})` : `; expected "${expect}", got ${JSON.stringify(got.slice(0, 3))}`}`);
    }

    // Refused, which needs a fresh build: schema validation on a plain (non-Core) rail record.
    const rtpReject = readdirSync(join(dir, "corpus/rtp-reject/reason-codes")).find(f => f.endsWith(".json"));
    const rrPath = join(dir, "corpus/rtp-reject/reason-codes", rtpReject);
    const rr = JSON.parse(readFileSync(rrPath, "utf8"));
    const rrBefore = JSON.stringify(rr);
    rr.currency.effective_to = "15 September 2027";
    writeFileSync(rrPath, JSON.stringify(rr, null, 2) + "\n");
    const b1 = build();
    ok(b1.code === 1 && /effective_to/.test(b1.text), `refused: a non-ISO effective_to on a plain rail's reason code (schema) (${b1.text.trim().split("\n").slice(-1)[0]})`);
    writeFileSync(rrPath, rrBefore);

    // Refused: a supersedes link ending before it starts, on a real pair. This was the Same Day
    // ceiling pair by name; the refusal does not depend on the date or on which pair it is, so the
    // first real supersedes pair (in uid order) whose predecessor has a typed effective_to is used,
    // and the test stays true when that pair's date arrives and the corpus renames it.
    const pairs = pubCore.records.filter(r => r.class !== "ReasonCode" && r.class !== "RuleSource" && isIsoDate(r.currency?.effective_since || ""))
      .flatMap(r => (r.relations || []).filter(l => l.type === "supersedes").map(l => ({ r, pred: pubCore.records.find(x => x.uid === l.to) })))
      .filter(({ r, pred }) => pred && isIsoDate(pred.currency?.effective_to || "") && existsSync(join(dir, "corpus", r.rail, "core", `${r.id}.json`)))
      // A pair whose predecessor already carries a dated id (id@date) is also held to the Core
      // check that the successor starts on the day the old meaning stopped, which fires first; a
      // pair still under its plain id reaches the calendar's own refusal. Prefer the latter.
      .sort((x, y) => (x.pred.id.includes("@") - y.pred.id.includes("@")) || (x.r.uid < y.r.uid ? -1 : 1));
    ok(pairs.length > 0, `the corpus holds a supersedes pair with a typed predecessor end to refuse against (${pairs.length} found)`);
    if (pairs.length) {
      const { r: succ, pred } = pairs[0];
      const succPath = join(dir, "corpus", succ.rail, "core", `${succ.id}.json`);
      const succBefore = readFileSync(succPath, "utf8");
      const succJson = JSON.parse(succBefore);
      succJson.currency.effective_since = "1900-01-01";
      writeFileSync(succPath, JSON.stringify(succJson, null, 2) + "\n");
      const b2 = build();
      ok(b2.code === 1 && (pred.id.includes("@") ? /must have effective_since/ : /supersedes/).test(b2.text), `refused: ${succ.uid}'s effective_since moved before its predecessor ${pred.uid}'s effective_to ${pred.currency.effective_to} (${b2.text.trim().split("\n").slice(-1)[0]})`);
      writeFileSync(succPath, succBefore);
    }
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }

  console.log(fails ? `change calendar self-test: ${fails} failure(s)` : "change calendar self-test: all passed");
  return fails ? 1 : 0;
}

// ---------- --self-test, part 6: scripts/refresh-site.mjs's own preconditions ----------
// refresh-site.mjs drives a second repository and that repository's own Python test
// suites, neither of which belongs in this repo's self-test. What is checked here instead: the
// script parses, and its two refusal conditions (a dirty Orca working tree, dist older than the
// newest file under corpus/) actually refuse, on a throwaway git repository standing in for the
// Orca main checkout. Nothing under this repo's own corpus/ or dist/ is touched.
function refreshSiteSelfTest() {
  let fails = 0;
  const ok = (cond, label) => { console.log(`${cond ? "PASS" : "FAIL"} ${label}`); if (!cond) fails++; };

  const parsed = spawnSync(process.execPath, ["--check", "scripts/refresh-site.mjs"], { encoding: "utf8" });
  ok(parsed.status === 0, `refresh-site.mjs parses (node --check)${parsed.status === 0 ? "" : `: ${(parsed.stderr || "").split("\n")[0]}`}`);

  const dir = mkdtempSync(join(tmpdir(), "orca-refresh-selftest-"));
  const main = join(dir, "main");
  try {
    mkdirSync(join(main, "corpus", "zz"), { recursive: true });
    mkdirSync(join(main, "dist"), { recursive: true });
    writeFileSync(join(main, "corpus", "zz", "a.json"), "{}\n");
    writeFileSync(join(main, "dist", "index.html"), "<html></html>\n");
    const git = (...a) => spawnSync("git", a, { cwd: main, encoding: "utf8" });
    git("init", "-q");
    git("-c", "user.email=self-test@orca.invalid", "-c", "user.name=orca-self-test", "add", "-A");
    git("-c", "user.email=self-test@orca.invalid", "-c", "user.name=orca-self-test", "-c", "commit.gpgsign=false", "commit", "-q", "-m", "fixture: clean baseline");

    const run = () => spawnSync(process.execPath, ["scripts/refresh-site.mjs", "--dry-run"], {
      encoding: "utf8",
      env: { ...process.env, ORCA_REFRESH_MAIN: main, ORCA_REFRESH_SITE: join(dir, "no-such-site") },
    });
    const text = r => `${r.stdout || ""}${r.stderr || ""}`;

    // Clean tree, fresh dist: neither refusal fires, so the script gets past both checks and only
    // then stops, on the site checkout this fixture does not give it. Proves the refusals are the
    // gate and not a fluke of a script that always refuses.
    const clean = run();
    ok(clean.status === 1 && /is not a git checkout/.test(text(clean)) && !/uncommitted changes/.test(text(clean)) && !/older than the newest file/.test(text(clean)),
      `a clean tree with a fresh dist passes both refusals and stops only on the missing site checkout (${text(clean).split("\n")[0]})`);

    // Refusal 1: a dirty Orca working tree.
    writeFileSync(join(main, "corpus", "zz", "dirty.txt"), "self-test\n");
    const dirty = run();
    ok(dirty.status === 1 && /uncommitted changes/.test(text(dirty)), `refuses on an uncommitted change under corpus/ (${text(dirty).split("\n")[0]})`);
    rmSync(join(main, "corpus", "zz", "dirty.txt"));
    ok(!git("status", "--porcelain").stdout.trim(), "fixture tree is clean again before the next case");

    // Refusal 2: dist older than the newest file under corpus/.
    const past = new Date(Date.now() - 2 * 24 * 3600 * 1000);
    utimesSync(join(main, "dist", "index.html"), past, past);
    const stale = run();
    ok(stale.status === 1 && /older than the newest file/.test(text(stale)), `refuses when dist is older than corpus/ (${text(stale).split("\n")[0]})`);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }

  console.log(fails ? `refresh-site self-test: ${fails} failure(s)` : "refresh-site self-test: all passed");
  return fails ? 1 : 0;
}
