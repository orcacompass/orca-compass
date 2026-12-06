// Creates a draft record skeleton so the schema is never bypassed. Every record carries
// uid "<rail>:<id>", the id a link from another rail uses. The id shape picks the kind:
// an uppercase code is a reason code in reason-codes/, a lowercase facet name is a rail fact in profile/.
// Reason code: node scripts/new.mjs us-ach R51 "Item related to RCK entry is ineligible" authorization
// Rail fact:   node scripts/new.mjs rtp finality "When does a payment become final, and can it be reversed?"
// Every rail is in Orca Core form (an unpublished project note; the pre-Core shape went with D6
// step 4, section 20.14). A code is a Core ReasonCode, a facet a Core rail fact, and a <prefix>.<slug>
// id writes any other Core record into core/:
// Core record: node scripts/new.mjs us-ach rule.same-day-entry-limit-10m "Same Day ACH per entry dollar limit from 2027-09-17"
// The prefixes are read from schema/core.schema.json, so every class it holds can be started here,
// including the v1 classes state, cal, msg, field, codeset and instr:
// Core record: node scripts/new.mjs us-ach state.settled "Settled at the Reserve Bank"
import { readFileSync, writeFileSync, existsSync, mkdirSync, readdirSync, realpathSync } from "node:fs";
import { fileURLToPath } from "node:url";
// Run directly, argv[1] is this file. Imported from node -e, as an unattended watch runs it to avoid a
// cd chain, there is no script path and the arguments start at argv[1].
const direct = (() => { try { return realpathSync(process.argv[1]) === realpathSync(fileURLToPath(import.meta.url)); } catch { return false; } })();
const groups = JSON.parse(readFileSync("schema/reason-code.schema.json", "utf8")).properties.group.enum;
const facets = JSON.parse(readFileSync("schema/rail-fact.schema.json", "utf8")).properties.facet.enum;
// The Core classes and their id prefixes come from the schema, so a class added there can be
// created here without an edit to this list, and a prefix it does not have is refused.
const CORE = JSON.parse(readFileSync("schema/core.schema.json", "utf8"));
const CORE_FOLDER_CLASSES = Object.keys(CORE.classes).filter(k => CORE.classes[k].prefix && k !== "Rail");
const PREFIXES = CORE_FOLDER_CLASSES.map(k => CORE.classes[k].prefix);
const [rail, id, name, group] = process.argv.slice(direct ? 2 : 1);
const usage = () => {
  console.error(`Usage, reason code: node scripts/new.mjs <rail> <CODE> "<name>" <${groups.join("|")}>`);
  console.error(`Usage, rail fact:   node scripts/new.mjs <rail> <facet> "<the question>"   facets: ${facets.join(", ")}`);
  console.error(`Usage, Core record: node scripts/new.mjs <rail> <${PREFIXES.join("|")}>.<slug> "<name>"`);
  process.exit(1);
};
if (!rail || !id || !name) usage();
const metaPath = `corpus/${rail}/meta.json`;
if (!existsSync(metaPath)) { console.error(`${metaPath} not found; a rail needs its directory, meta.json, and brief before any record`); process.exit(1); }
if (id.includes("@")) { console.error("A dated id (ID@YYYY-MM-DD) is never created here. It comes from renaming the old record; see an unpublished project note, step 3."); process.exit(1); }
const CORE_ID = new RegExp(`^(${PREFIXES.join("|")})\\.[a-z0-9][a-z0-9-]*$`);
if (/^[a-z]+\./.test(id) || CORE_ID.test(id)) {
  if (!CORE_ID.test(id)) { console.error(`A Core record id is <prefix>.<slug>, prefix one of ${PREFIXES.join(", ")}, slug lowercase letters, digits and hyphens; got ${id}`); process.exit(1); }
  if (group) { console.error("a Core record takes no fourth argument; set its fields in the file"); process.exit(1); }
}
const isFact = /^[a-z]/.test(id) && !CORE_ID.test(id);
const folder = CORE_ID.test(id) ? "core" : isFact ? "profile" : "reason-codes";
const path = `corpus/${rail}/${folder}/${id}.json`;
if (existsSync(path)) { console.error(`${path} already exists`); process.exit(1); }
let rec;
const notes = [];
{
  // ---------- Orca Core form ----------
  const coreCurrency = { effective_since: "", effective_to: null, effective_note: "", source_edition: "", last_verified: null, verified_by: null, status: "draft", superseded_by: null, corroboration: [] };
  const envelope = cls => ({ uid: `${rail}:${id}`, id, rail, class: cls, name });
  const tail = { basis: { sources: "", confidence: "low" }, currency: coreCurrency };
  const readDir = d => existsSync(`corpus/${rail}/${d}`) ? readdirSync(`corpus/${rail}/${d}`).filter(f => f.endsWith(".json")).sort().map(f => JSON.parse(readFileSync(`corpus/${rail}/${d}/${f}`, "utf8"))) : [];
  const core = readDir("core").filter(r => !String(r.id).includes("@") && r.currency?.status !== "superseded");
  const list = cls => core.filter(r => r.class === cls).map(r => `${r.uid} (${r.name})`);
  let cls, required;
  if (isFact) {
    if (!facets.includes(id)) { console.error(`facet must be one of: ${facets.join(", ")}`); process.exit(1); }
    if (group) { console.error("a rail fact takes no group; it is keyed by its facet"); process.exit(1); }
    // Finding F1: the fact is a synthesis listing its Rules in order; each detail line is a Rule.
    cls = "rail-fact";
    required = CORE.views["rail-fact"].schema.required;
    rec = {
      uid: `${rail}:${id}`, id, rail, kind: "rail-fact", facet: id,
      name, statement: "", rules: [""], exceptions: [""], applies_to: "",
      caveat: null, relations: [], ...tail,
    };
    notes.push(`List the fact's Rules in order in rules[], one per detail line. Each Rule needs a sourced_from link; create one with node scripts/new.mjs ${rail} rule.<slug> "<label>".`);
  } else if (!CORE_ID.test(id)) {
    const cgroups = CORE.classes.ReasonCode.properties.group.enum;
    if (!group) usage();
    if (!/^[A-Z0-9][A-Z0-9._]{1,47}$/.test(id)) { console.error("CODE must be the code as the authority writes it: 2 to 48 capital letters, digits, dots or underscores, starting with a letter or digit"); process.exit(1); }
    if (!cgroups.includes(group)) { console.error(`group must be one of: ${cgroups.join(", ")}`); process.exit(1); }
    cls = "ReasonCode";
    rec = {
      ...envelope("ReasonCode"), group,
      summary: "", triggers: [], actions: [],
      retry: { allowed: false, guidance: "" },
      applies_to: { direction: "any", account_type: "any", transaction_types: [], excludes: [], text: "" },
      caveat: null,
      relations: [{ type: "raised_in", to: "" }, { type: "returned_by", to: "" }, { type: "governed_by", to: "" }],
      ...tail,
    };
    // The return window, the written statement and the rate thresholds are links to shared Rules.
    const meta = JSON.parse(readFileSync(metaPath, "utf8"));
    const windows = core.filter(r => r.class === "Rule" && (r.relations || []).some(l => l.type === "part_of")).map(r => `${r.uid} (${r.parameters?.time_window?.text || r.name})`);
    notes.push(`Fill each relation's to, and add one per further link (section 4 of an unpublished project note). What ${rail} holds today:`);
    notes.push(`  raised_in, an Exception: ${list("Exception").join("; ") || "none"}`);
    notes.push(`  returned_by, a Role: ${list("Role").join("; ") || "none"}`);
    notes.push(`  governed_by, a window Rule (part of an Exception; the published deadline comes from it): ${windows.join("; ") || "none"}`);
    if (meta.rates) notes.push(`  counts_toward, a threshold Rule: ${Object.entries(meta.rates).map(([k, v]) => `${v.rule} (${k})`).join("; ")}`);
    notes.push(`  concerns a Mandate, applies_to a TransactionType, see_also any code or fact. Give a link evidence [{ "source": "<RuleSource uid>" }] only where a checked source confirms it.`);
  } else {
    const prefix = id.split(".")[0];
    cls = Object.keys(CORE.classes).find(k => CORE.classes[k].prefix === prefix);
    const own = {
      Role: { summary: "", kind: "" },
      TransactionType: { summary: "", sec_code: null, directions: [], account_types: [], value: null },
      Exception: { summary: "", money_moves: null, outcome: "" },
      Rule: { statement: "", rests_on: "" },
      RuleSource: { summary: "", publisher: "", url: "", source_class: "", kind: "", edition: "", access: "", consulted_on: "" },
      Mandate: { summary: "", form: "", scope: [] },
      LifecycleState: { summary: "", terminal: null, money_moved: "", visible_as: null },
      Calendar: { summary: "", timezone: "", business_days: [], holidays: [], observed: null, year_range: "" },
      Message: { summary: "", standard: "", identifier: "", direction: "", carries_value: null },
      Field: { summary: "", message: "", kind: "", position: null, length: null, position_note: "", inclusion: null, format: null },
      CodeSet: { summary: "", values: [], owner: "", complete: null },
      Instrument: { summary: "", kind: "", account_type: "", derived_from: null, issued_by: null },
    }[cls];
    if (!own) { console.error(`new.mjs does not know how to start a ${cls}; the Core schema has moved on. Stop and ask for the tooling to catch up.`); process.exit(1); }
    rec = { ...envelope(cls), ...own, relations: cls === "Rule" ? [{ type: "sourced_from", to: "" }] : [], ...tail };
    const enums = Object.entries(CORE.classes[cls].properties).filter(([, s]) => s.enum).map(([k, s]) => `${k}: ${s.enum.map(v => v === null ? "null" : v).join(", ")}`);
    if (enums.length) notes.push(`Allowed values, ${enums.join("; ")}.`);
    if (cls === "Mandate") {
      notes.push(`A Mandate may carry constraints (${Object.keys(CORE.$defs.mandate_constraints.properties).join(", ")}), each stating what the source says and no more, plus its own text.`);
      notes.push(`Link it given_by and given_to (Roles), authorises (a TransactionType or an Instrument), governed_by, revoked_via and evidenced_by (Rules), disputed_via (an Exception), derived_from (the Mandate it was granted under) and sourced_from (a RuleSource).`);
    }
    if (cls === "Rule") {
      notes.push(`A Rule may carry facet (${CORE.classes.Rule.properties.facet.enum.join(", ")}), parameters (${Object.keys(CORE.$defs.parameters.properties).join(", ")}) and applies_to; see section 3 of an unpublished project note and section 4 of an unpublished project note.`);
      notes.push(`A time_window may name the actor who must act, a limit may say its kind (${CORE.$defs.limit.anyOf[0].properties.kind.enum.join(", ")}), a fee says who pays and who receives, and an eligibility may name the jurisdictions it applies in. A window counted in banking or business days links counted_on to a Calendar.`);
      notes.push(`Cite it with a sourced_from link to a RuleSource (with section); link it with binds (a Role), part_of (an Exception), applies_to (a TransactionType), supersedes (the Rule it replaces).`);
      notes.push(`A Rule with a known end sets currency.effective_to; its successor takes effect on that date with a supersedes link (an unpublished project note, Core rails).`);
    }
    if (cls === "RuleSource") {
      notes.push(`scripts/corroborate.mjs creates a RuleSource for a new URL by itself; write one here only for a document a Rule cites before any check.`);
      notes.push(`Set family when this page is a copy of, or one page from, a list another RuleSource already holds: two sources of one family count as one where the governing authority does not publish the spec.`);
    }
    if (cls === "LifecycleState") {
      notes.push(`One condition a payment can be in on this rail. terminal says whether anything can still happen to it, money_moved is yes, no or unknown, visible_as is what an app typically shows.`);
      notes.push(`Link it precedes (the next state), governed_by (a Rule) and sourced_from (a RuleSource). An Exception reaches it with enters, and a CodeSet value may name it in signals. A terminal state precedes nothing.`);
    }
    if (cls === "Calendar") {
      notes.push(`The business day rule of one operator or rail. timezone is an IANA name such as America/New_York, business_days is the short day names, holidays is { date, name } for the years year_range states, observed says how a weekend holiday moves.`);
      notes.push(`Dates are facts and may be copied; the page's prose is not (rule 3). A Rule that counts a window in banking or business days links to it with counted_on.`);
    }
    if (cls === "Message") {
      notes.push(`One message, file, record type or API object the rail carries. identifier is what the rail calls it (pacs.008, Entry Detail Record), direction says who sends it to whom, carries_value says whether it moves money.`);
      notes.push(`Link it part_of (a larger Message) and sourced_from. A Rule about it links about; its elements are Field records naming it in message.`);
    }
    if (cls === "Field") {
      notes.push(`One named element of a Message: set message to that Message's uid. position and length are whole numbers, or null with position_note saying why the layout is not held (a paid rulebook, a document not read).`);
      notes.push(`Link it takes_values (a CodeSet), applies_to (a TransactionType, where the layout varies by entry type) and sourced_from. A Rule about it links about.`);
    }
    if (cls === "CodeSet") {
      notes.push(`An enumeration the rail defines that is not a reason code list. Each value is { code, name }, with terminal and signals (a LifecycleState uid) where the source says so. complete is false while Orca does not hold the whole set.`);
      notes.push(`A Field that carries the set links takes_values to it. Cite it with sourced_from.`);
    }
    if (cls === "Instrument") {
      notes.push(`What the payer pays with as the rail sees it. derived_from names the Instrument behind this one (a token points at its card); issued_by names a Role.`);
      notes.push(`A TransactionType that carries it links uses; a Rule that turns on it links applies_to; a Mandate may authorise it. Cite it with sourced_from.`);
    }
  }
  if (rec) {
    // The Core schema is the contract. If it now requires a field this skeleton does not start, the
    // tooling is behind the schema: refuse rather than write a record the build would reject.
    const need = required || [...CORE.envelope.required, ...CORE.classes[cls].required];
    const missing = need.filter(k => !(k in rec));
    if (missing.length) { console.error(`The Core schema requires ${missing.join(", ")} on a ${cls}, which new.mjs does not start. The shape is not settled in the tooling; stop and log it.`); process.exit(1); }
  }
}
mkdirSync(`corpus/${rail}/${folder}`, { recursive: true });
writeFileSync(path, JSON.stringify(rec, null, 2) + "\n");
console.log(`Created ${path} as a draft${rec.class ? ` ${rec.class}` : ""}. Fill every empty field; the build will refuse a record with missing required keys.`);
for (const n of notes) console.log(n);
