// Marks one record as verified against a named rulebook edition, by a named person.
// Run: node scripts/verify.mjs us-ach R10 "Nacha Operating Rules, 2026 edition" "Your Name"
// A rail fact is named by its facet: node scripts/verify.mjs rtp finality "<edition>" "Your Name"
// On a rail in Orca Core form, any other Core record is named by its id: node scripts/verify.mjs us-ach rule.return-window-2-banking-days "<edition>" "Your Name"
// This script never guesses. It records exactly what you tell it and today's date.
import { readFileSync, writeFileSync, existsSync, realpathSync } from "node:fs";
import { fileURLToPath } from "node:url";
// Run directly, argv[1] is this file; imported from node -e, the arguments start at argv[1].
const direct = (() => { try { return realpathSync(process.argv[1]) === realpathSync(fileURLToPath(import.meta.url)); } catch { return false; } })();
const [rail, id, edition, by] = process.argv.slice(direct ? 2 : 1);
if (!rail || !id || !edition || !by) {
  console.error('Usage: node scripts/verify.mjs <rail> <CODE|facet|prefix.slug> "<edition consulted>" "<verified by>"');
  process.exit(1);
}
// Codes are uppercase and live in reason-codes/; rail facts are lowercase facet names in profile/;
// every other Core record is <class prefix>.<slug> in core/. The fields written are the same in
// both forms. The prefixes come from the schema, so a class added to Orca Core can be verified
// without an edit here.
const CORE_PREFIXES = (() => {
  const C = JSON.parse(readFileSync("schema/core.schema.json", "utf8")).classes;
  return Object.keys(C).filter(k => C[k].prefix && k !== "Rail").map(k => C[k].prefix);
})();
const folder = new RegExp(`^(${CORE_PREFIXES.join("|")})\\.[a-z0-9][a-z0-9-]*(@\\d{4}-\\d{2}-\\d{2})?$`).test(id) ? "core" : /^[a-z]/.test(id) ? "profile" : "reason-codes";
const path = `corpus/${rail}/${folder}/${id}.json`;
if (!existsSync(path)) { console.error(`${path} not found`); process.exit(1); }
const r = JSON.parse(readFileSync(path, "utf8"));
// A RuleSource describes a document; verifying one would say nothing about any rule (finding F5).
if (r.class === "RuleSource") { console.error(`${id} is a RuleSource; verify the records that cite it.`); process.exit(1); }
r.currency.source_edition = edition;
r.currency.last_verified = new Date().toISOString().slice(0, 10);
r.currency.verified_by = by;
// A superseded record can be confirmed as history; it stays superseded.
const superseded = r.currency.status === "superseded";
if (!superseded) r.currency.status = "verified";
writeFileSync(path, JSON.stringify(r, null, 2) + "\n");
console.log(`${id} ${superseded ? "(superseded, status unchanged) confirmed as history" : "marked verified"} against "${edition}" by ${by} on ${r.currency.last_verified}. Rebuild to publish.`);
