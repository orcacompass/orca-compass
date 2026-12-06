// Orca release export (an unpublished project note): the Orca side of the release boundary.
//
//   node scripts/export.mjs [--out <dir>]     cut a release from the pushed head of main
//   node scripts/export.mjs --verify <dir> [--manifest-sha256 <pin>]
//                                             check a release directory with no other tool
//
// A release is a directory, written once and then made read-only:
//   dist/            the whole built tree, unchanged
//   manifest.json    release id, source commit, build date, schema versions, every file under dist/
//                    with its size and SHA-256, the bundle digest, and the SHA-256 of evidence.json
//   evidence.json    the checks that passed on that commit and the figures a reader needs
//
// The bundle digest is the SHA-256 of one line per file, "<sha256>  <path>\n", sorted by path in
// byte order: the sha256sum format, so it can be recomputed with standard tools and does not
// depend on how JSON is formatted.
//
// The export refuses to start unless the tree is clean, HEAD is on main and HEAD is on origin. It
// builds the commit twice in two fresh detached worktrees with ORCA_BUILD_DATE set, and stops
// unless the build, the self-test and mcp --check pass and the two builds are identical file for
// file. Any failure writes nothing. It never pushes, never writes a file inside this repository
// (the temporary worktrees and the local tag are git's own records, and the worktrees are removed
// even when a step fails), never runs on a schedule, and tags the commit locally only. Run by a
// person, on request.
// --out is the one option of the export itself; the default folder is outside both repositories.
//
// --verify recomputes every hash, the inventory, the bundle digest and the evidence binding, and
// prints PASS or the first failure. Alone it proves a release is consistent with itself, which a
// rewrite of manifest.json and evidence.json together would also be. The manifest SHA-256 it
// prints is the pin to hand over by another channel; give it back with --manifest-sha256 and a
// release that is not the one the pin names fails.
//
// Zero dependencies: Node's standard library and the git command.

import { spawn, spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import {
  chmodSync, closeSync, constants as FS, existsSync, fstatSync, lstatSync, mkdirSync, mkdtempSync,
  openSync, readFileSync, readdirSync, realpathSync, renameSync, rmSync, writeFileSync,
} from "node:fs";
import { tmpdir } from "node:os";
import { basename, dirname, join, resolve, sep } from "node:path";
import { fileURLToPath } from "node:url";

const ROOT = resolve(dirname(fileURLToPath(import.meta.url)), "..");
const DEFAULT_OUT = resolve(ROOT, "..", "releases-out");
const SOURCE_REPO = "orcacompass/orca-compass";
const MANIFEST_VERSION = 1;
const STATUSES = ["draft", "corroborated", "verified", "superseded"];
// The same ceilings the downstream verifier applies, so the exporter cannot write what it would refuse.
const LIMITS = { files: 10000, fileBytes: 64 * 1024 * 1024, totalBytes: 512 * 1024 * 1024, manifestBytes: 4 * 1024 * 1024, evidenceBytes: 1024 * 1024 };
const STEP_TIMEOUT_MS = 30 * 60 * 1000;
// The checks the evidence records, with the command each one stands for.
const CHECKS = {
  build: "node scripts/build.mjs",
  self_test: "node scripts/build.mjs --self-test",
  mcp: "node scripts/mcp.mjs --check",
  reproducibility: "compare two clean builds",
};
// The four renderer scripts the downstream importer pins, and the source file each one is built from.
const RENDERERS = { base: "site/template.html", reach: "site/template.html", search: "site/index.html", compare: "site/compare.html" };
const MANIFEST_KEYS = ["manifest_version", "release_id", "source_repo", "source_commit", "build_date", "snapshot", "node_version", "schema", "files", "bundle_sha256", "evidence_sha256"];
// evidence.json repeats node_version and schema from manifest.json. Neither can be recomputed from
// a release, so the second copy, bound to the manifest by evidence_sha256, is what lets --verify
// notice a changed byte in the manifest's own copy.
const EVIDENCE_KEYS = ["source_commit", "build_date", "node_version", "schema", "build_line", "checks", "record_counts", "fact_counts", "stale_count", "conflict_counts", "accuracy_audit", "renderers"];
const RENDERER_KEYS = ["sha256", "changed", "reviewer_verdict", "source_file", "verdict_commit"];

class ExportError extends Error {}
class Refusal extends ExportError {} // the export declined to start; nothing was built
const fail = message => { throw new ExportError(message); };
const need = (condition, message) => { if (!condition) fail(message); };

const sha = buffer => createHash("sha256").update(buffer).digest("hex");
const isHex = s => typeof s === "string" && /^[0-9a-f]{64}$/.test(s);
const isCommit = s => typeof s === "string" && /^[0-9a-f]{40}$/.test(s);
const isCount = n => Number.isInteger(n) && n >= 0;
const isDay = s => {
  if (typeof s !== "string" || !/^\d{4}-\d{2}-\d{2}$/.test(s)) return false;
  const d = new Date(`${s}T00:00:00Z`);
  return !Number.isNaN(d.getTime()) && d.toISOString().slice(0, 10) === s;
};
const releaseIdOf = (date, commit) => `${date}-${commit.slice(0, 12)}`;
// Built from code points so this file stays ASCII (the repo allows no em dash anywhere).
const EM_DASH = String.fromCharCode(0x2014), REPLACEMENT = String.fromCharCode(0xfffd), PLUS_MINUS = String.fromCharCode(0xb1);
const byteCompare = (a, b) => Buffer.compare(Buffer.from(a, "utf8"), Buffer.from(b, "utf8"));
const jsonText = value => `${JSON.stringify(value, null, 2)}\n`;
const mb = bytes => `${(bytes / 1048576).toFixed(1)} MB`;

// ---------- paths and files ----------

// A manifest path is UTF-8, slash-separated, relative to dist/. These rules are the ones the
// consumer applies; the carriage return and newline rule keeps the sha256sum-format digest
// unambiguous, since a path with a newline in it would read as two lines.
function safePath(p, what) {
  const shown = JSON.stringify(p);
  need(typeof p === "string" && p.length > 0, `${what}: empty or not text`);
  need(!/[\r\n]/.test(p), `${what} ${shown}: contains a carriage return or newline`);
  need(!/[\u0000-\u001f\u007f]/.test(p), `${what} ${shown}: contains a control character`);
  need(Buffer.from(p, "utf8").toString("utf8") === p && !p.includes(REPLACEMENT), `${what} ${shown}: is not valid UTF-8`);
  need(!p.startsWith("/"), `${what} ${shown}: is an absolute path`);
  need(!p.includes("\\") && !p.includes(":"), `${what} ${shown}: contains a backslash or colon`);
  const parts = p.split("/");
  need(!parts.includes(".."), `${what} ${shown}: uses .. traversal`);
  need(!parts.includes("") && !parts.includes("."), `${what} ${shown}: has an empty or . component`);
  need(Buffer.byteLength(p, "utf8") <= 1024 && parts.length <= 32 && parts.every(x => Buffer.byteLength(x, "utf8") <= 255), `${what} ${shown}: too long or too deeply nested`);
  return p;
}

// Every file under root, sorted by path in byte order. A symlink, a special file, a hard-linked
// file or an unsafe name is a failure, never skipped, so what the walk returns is all there is.
function inventory(root, what) {
  const out = [];
  let total = 0, nodes = 0;
  const walk = (abs, rel) => {
    for (const name of readdirSync(abs)) {
      nodes++;
      need(nodes <= LIMITS.files * 4, `${what}: too many filesystem entries`);
      const relPath = rel ? `${rel}/${name}` : name;
      safePath(relPath, `${what} path`);
      const st = lstatSync(join(abs, name));
      need(!st.isSymbolicLink(), `${what}: symlink forbidden: ${relPath}`);
      if (st.isDirectory()) { walk(join(abs, name), relPath); continue; }
      need(st.isFile(), `${what}: special file forbidden: ${relPath}`);
      need(st.nlink === 1, `${what}: hard-linked file forbidden: ${relPath}`);
      need(st.size <= LIMITS.fileBytes, `${what}: ${relPath} exceeds ${LIMITS.fileBytes} bytes`);
      total += st.size;
      out.push({ path: relPath, bytes: st.size });
      need(out.length <= LIMITS.files && total <= LIMITS.totalBytes, `${what}: holds more than ${LIMITS.files} files or ${LIMITS.totalBytes} bytes`);
    }
  };
  walk(root, "");
  return out.sort((a, b) => byteCompare(a.path, b.path));
}

// Reads one regular file without following a symlink at the last step.
function readRegular(abs, label) {
  let fd;
  try { fd = openSync(abs, FS.O_RDONLY | FS.O_NOFOLLOW); }
  catch (e) { fail(`${label}: cannot be opened as a plain file (${e.code || e.message})`); }
  try {
    need(fstatSync(fd).isFile(), `${label}: not a regular file`);
    return readFileSync(fd);
  } finally { closeSync(fd); }
}

function snapshotOf(distDir) {
  const map = new Map();
  for (const f of inventory(distDir, "dist")) {
    const buffer = readRegular(join(distDir, f.path), `dist/${f.path}`);
    need(buffer.length === f.bytes, `dist/${f.path}: changed size while being read`);
    map.set(f.path, { bytes: f.bytes, sha256: sha(buffer) });
  }
  return map;
}

function differences(a, b, nameA, nameB) {
  const out = [];
  for (const [path, x] of a) {
    const y = b.get(path);
    if (!y) out.push(`${path}: only in ${nameA}`);
    else if (x.sha256 !== y.sha256) out.push(`${path}: differs between ${nameA} and ${nameB}`);
  }
  for (const path of b.keys()) if (!a.has(path)) out.push(`${path}: only in ${nameB}`);
  return out;
}

function lockTree(path) {
  const st = lstatSync(path);
  if (st.isDirectory()) {
    for (const name of readdirSync(path)) lockTree(join(path, name));
    chmodSync(path, 0o555);
  } else if (st.isFile()) chmodSync(path, 0o444);
}

function unlockTree(path) {
  if (!existsSync(path)) return;
  const st = lstatSync(path);
  if (st.isDirectory()) {
    chmodSync(path, 0o755);
    for (const name of readdirSync(path)) unlockTree(join(path, name));
  } else if (st.isFile()) chmodSync(path, 0o644);
}

function writable(path) {
  const st = lstatSync(path);
  if (st.isSymbolicLink()) return false;
  if ((st.mode & 0o222) !== 0) return true;
  return st.isDirectory() && readdirSync(path).some(name => writable(join(path, name)));
}

function parseJson(buffer, label) {
  try { return JSON.parse(buffer.toString("utf8")); }
  catch { return fail(`${label}: not valid JSON`); }
}

function sameJson(a, b) {
  if (a === b) return true;
  if (a === null || b === null || typeof a !== "object" || typeof b !== "object" || Array.isArray(a) !== Array.isArray(b)) return false;
  const ka = Object.keys(a), kb = Object.keys(b);
  return ka.length === kb.length && ka.every(k => Object.hasOwn(b, k) && sameJson(a[k], b[k]));
}

function exactKeys(value, keys, label) {
  need(value !== null && typeof value === "object" && !Array.isArray(value), `${label}: not an object`);
  const have = Object.keys(value);
  const extra = have.filter(k => !keys.includes(k)), missing = keys.filter(k => !have.includes(k));
  need(!extra.length && !missing.length, `${label}: ${extra.length ? `unexpected field ${extra.join(", ")}` : ""}${extra.length && missing.length ? "; " : ""}${missing.length ? `missing field ${missing.join(", ")}` : ""}`);
}

// ---------- --verify ----------

function checkEvidence(ev, manifest) {
  exactKeys(ev, EVIDENCE_KEYS, "evidence.json");
  need(ev.source_commit === manifest.source_commit && ev.build_date === manifest.build_date, "evidence.json names a different source commit or build date than manifest.json");
  need(ev.node_version === manifest.node_version && sameJson(ev.schema, manifest.schema), "evidence.json and manifest.json disagree on node_version or the schema versions and digests");
  need(typeof ev.build_line === "string" && ev.build_line.length > 0, "evidence.json: build_line is missing");
  exactKeys(ev.checks, Object.keys(CHECKS), "evidence.json checks");
  for (const [name, command] of Object.entries(CHECKS)) {
    const c = ev.checks[name];
    exactKeys(c, ["command", "verdict", "passed", "failed"], `evidence.json check ${name}`);
    need(c.command === command, `evidence.json check ${name}: unexpected command ${JSON.stringify(c.command)}`);
    need(isCount(c.passed) && isCount(c.failed), `evidence.json check ${name}: passed and failed must be counts`);
    need(c.verdict === "PASS" && c.failed === 0 && c.passed > 0, `evidence.json check ${name}: not a pass (${c.verdict}, ${c.passed} passed, ${c.failed} failed)`);
  }
  for (const key of ["record_counts", "fact_counts"]) {
    exactKeys(ev[key], STATUSES, `evidence.json ${key}`);
    need(STATUSES.every(s => isCount(ev[key][s])), `evidence.json ${key}: every count must be a whole number`);
  }
  need(isCount(ev.stale_count), "evidence.json: stale_count must be a whole number");
  need(ev.conflict_counts && typeof ev.conflict_counts === "object" && !Array.isArray(ev.conflict_counts) && Object.values(ev.conflict_counts).every(isCount), "evidence.json: conflict_counts must map names to whole numbers");
  if (ev.accuracy_audit !== null) {
    const a = ev.accuracy_audit;
    need(a && typeof a === "object" && typeof a.kind === "string" && typeof a.checked_by_person === "boolean" && isHex(a.report_sha256), "evidence.json: accuracy_audit must be null (not yet audited) or say its kind, whether a person checked it, and its report digest");
  }
  exactKeys(ev.renderers, Object.keys(RENDERERS), "evidence.json renderers");
  for (const [name, source] of Object.entries(RENDERERS)) {
    const r = ev.renderers[name];
    exactKeys(r, RENDERER_KEYS, `evidence.json renderer ${name}`);
    need(r.sha256 === null || isHex(r.sha256), `evidence.json renderer ${name}: sha256 must be a SHA-256 or null`);
    need(r.changed === null || typeof r.changed === "boolean", `evidence.json renderer ${name}: changed must be true, false or null`);
    need(r.reviewer_verdict === null || (typeof r.reviewer_verdict === "string" && r.reviewer_verdict.length > 0), `evidence.json renderer ${name}: reviewer_verdict must be a line of text or null`);
    need(r.source_file === source, `evidence.json renderer ${name}: source_file must be ${source}`);
    need(r.verdict_commit === null || isCommit(r.verdict_commit), `evidence.json renderer ${name}: verdict_commit must be a commit or null`);
  }
}

// Returns a summary or throws ExportError naming the first problem. pin, when given, is the
// manifest.json SHA-256 the holder was handed separately; without it the check proves the release
// is consistent with itself, which a rewrite of manifest.json and evidence.json together would also be.
export function verifyRelease(dirArg, pin = null) {
  const root = resolve(dirArg);
  let rst;
  try { rst = lstatSync(root); } catch { return fail(`${root}: no such release directory`); }
  need(rst.isDirectory() && !rst.isSymbolicLink(), "release root must be a plain directory");
  const names = readdirSync(root);
  const unexpected = names.filter(n => !["dist", "manifest.json", "evidence.json"].includes(n));
  const missing = ["dist", "manifest.json", "evidence.json"].filter(n => !names.includes(n));
  need(!unexpected.length && !missing.length, `release root must hold exactly dist, manifest.json and evidence.json${unexpected.length ? `; unexpected: ${unexpected.join(", ")}` : ""}${missing.length ? `; missing: ${missing.join(", ")}` : ""}`);
  const dist = join(root, "dist");
  const dst = lstatSync(dist);
  need(dst.isDirectory() && !dst.isSymbolicLink(), "dist must be a plain directory, not a symlink");

  const rawManifest = readRegular(join(root, "manifest.json"), "manifest.json");
  need(rawManifest.length <= LIMITS.manifestBytes, "manifest.json: too large");
  need(pin === null || (isHex(pin) && sha(rawManifest) === pin), `manifest.json: its SHA-256 ${sha(rawManifest)} is not the pin ${JSON.stringify(pin)} you gave`);
  const manifest = parseJson(rawManifest, "manifest.json");
  exactKeys(manifest, MANIFEST_KEYS, "manifest.json");
  need(manifest.manifest_version === MANIFEST_VERSION, `manifest.json: unsupported manifest_version ${JSON.stringify(manifest.manifest_version)}`);
  need(manifest.source_repo === SOURCE_REPO, `manifest.json: source_repo is not ${SOURCE_REPO}`);
  need(isCommit(manifest.source_commit), "manifest.json: source_commit is not a full 40 character commit");
  need(isDay(manifest.build_date) && isDay(manifest.snapshot), "manifest.json: build_date and snapshot must be YYYY-MM-DD dates");
  need(manifest.release_id === releaseIdOf(manifest.build_date, manifest.source_commit), "manifest.json: release_id is not <build date>-<first 12 of source_commit>");
  need(typeof manifest.node_version === "string" && /^v\d+\.\d+\.\d+$/.test(manifest.node_version), "manifest.json: node_version is not vMAJOR.MINOR.PATCH");
  const schema = manifest.schema;
  exactKeys(schema, ["corpus_format_version", "core_format_version", "core_version", "files_sha256"], "manifest.json schema");
  need([schema.corpus_format_version, schema.core_format_version, schema.core_version].every(v => typeof v === "string" && v), "manifest.json schema: versions must be text");
  need(schema.files_sha256 !== null && typeof schema.files_sha256 === "object" && !Array.isArray(schema.files_sha256) && Object.keys(schema.files_sha256).length > 0, "manifest.json schema: files_sha256 must map schema/ paths to SHA-256 digests");
  for (const [name, digest] of Object.entries(schema.files_sha256)) {
    safePath(name, "manifest.json schema path");
    need(name.startsWith("schema/") && isHex(digest), `manifest.json schema: ${JSON.stringify(name)} must be a schema/ path with a SHA-256`);
  }

  // The file list: shape, uniqueness, byte order, and the bundle digest recomputed from it.
  const files = manifest.files;
  need(Array.isArray(files) && files.length > 0 && files.length <= LIMITS.files, "manifest.json: files must be a non-empty list");
  const bundle = createHash("sha256");
  let total = 0, previous = null;
  for (const item of files) {
    exactKeys(item, ["path", "bytes", "sha256"], "manifest.json file entry");
    safePath(item.path, "manifest.json file path");
    need(isCount(item.bytes) && item.bytes <= LIMITS.fileBytes && isHex(item.sha256), `manifest.json: ${item.path} needs a size and a SHA-256`);
    need(previous === null || byteCompare(previous, item.path) < 0, `manifest.json: files are not unique and sorted in byte order at ${JSON.stringify(item.path)}`);
    previous = item.path;
    total += item.bytes;
    bundle.update(`${item.sha256}  ${item.path}\n`, "utf8");
  }
  need(total <= LIMITS.totalBytes, "manifest.json: the release exceeds the byte limit");
  need(files.some(f => f.path === "corpus.json") && files.some(f => f.path === "core.json"), "manifest.json: corpus.json or core.json is not listed");
  const bundleSha = bundle.digest("hex");
  need(isHex(manifest.bundle_sha256), "manifest.json: bundle_sha256 is not a SHA-256");
  need(manifest.bundle_sha256 === bundleSha, `bundle digest mismatch: manifest.json says ${manifest.bundle_sha256}, the file list gives ${bundleSha}`);

  // Evidence binding, before the large reads.
  const rawEvidence = readRegular(join(root, "evidence.json"), "evidence.json");
  need(rawEvidence.length <= LIMITS.evidenceBytes, "evidence.json: too large");
  need(isHex(manifest.evidence_sha256), "manifest.json: evidence_sha256 is not a SHA-256");
  const evidenceSha = sha(rawEvidence);
  need(evidenceSha === manifest.evidence_sha256, `evidence.json: its SHA-256 ${evidenceSha} is not the evidence_sha256 ${manifest.evidence_sha256} that manifest.json records`);
  const evidence = parseJson(rawEvidence, "evidence.json");

  // The dist inventory against the list: no extra file and no missing file.
  const found = inventory(dist, "dist");
  const listed = new Set(files.map(f => f.path)), held = new Set(found.map(f => f.path));
  const extra = found.filter(f => !listed.has(f.path)).map(f => f.path), absent = files.filter(f => !held.has(f.path)).map(f => f.path);
  need(!extra.length && !absent.length, `dist inventory differs from manifest.json: ${extra.length ? `${extra.length} extra file(s), first ${JSON.stringify(extra[0])}` : ""}${extra.length && absent.length ? "; " : ""}${absent.length ? `${absent.length} missing file(s), first ${JSON.stringify(absent[0])}` : ""}`);
  const sizes = new Map(found.map(f => [f.path, f.bytes]));
  const headers = {};
  for (const item of files) {
    need(sizes.get(item.path) === item.bytes, `dist/${item.path}: ${sizes.get(item.path)} bytes on disk, manifest.json says ${item.bytes}`);
    const buffer = readRegular(join(dist, item.path), `dist/${item.path}`);
    need(buffer.length === item.bytes && sha(buffer) === item.sha256, `dist/${item.path}: SHA-256 differs from manifest.json`);
    if (item.path === "corpus.json" || item.path === "core.json") headers[item.path] = parseJson(buffer, `dist/${item.path}`);
  }
  for (const [name, versionKey] of [["corpus.json", "corpus_format_version"], ["core.json", "core_format_version"]]) {
    const h = headers[name];
    need(h && h.format_version === schema[versionKey] && h.built === manifest.build_date && h.snapshot === manifest.snapshot && h.commit === manifest.source_commit,
      `dist/${name}: format_version, built, snapshot or commit disagrees with manifest.json`);
  }
  need(headers["core.json"].version === schema.core_version, "dist/core.json: version disagrees with manifest.json schema.core_version");

  checkEvidence(evidence, manifest);
  return {
    release_id: manifest.release_id, source_commit: manifest.source_commit, files: files.length, bytes: total,
    bundle_sha256: bundleSha, manifest_sha256: sha(rawManifest), evidence_sha256: evidenceSha, writable: writable(root),
  };
}

// ---------- the export: preconditions ----------

function git(cwd, args, extra = {}) {
  return spawnSync("git", args, { cwd, encoding: "utf8", maxBuffer: 1 << 28, ...extra });
}
function gitOut(cwd, args) {
  const r = git(cwd, args);
  need(r.status === 0, `git ${args.join(" ")} failed: ${(r.stderr || "").trim()}`);
  return r.stdout.trim();
}

function insideRepo(p) {
  let cur = resolve(p);
  const tail = [];
  while (!existsSync(cur)) { tail.unshift(basename(cur)); cur = dirname(cur); }
  const real = join(realpathSync(cur), ...tail), repo = realpathSync(ROOT);
  return real === repo || real.startsWith(repo + sep);
}

function onOrigin(commit) {
  const r = git(ROOT, ["ls-remote", "origin", "refs/heads/main"], { timeout: 60000, env: { ...process.env, GIT_TERMINAL_PROMPT: "0", GIT_SSH_COMMAND: process.env.GIT_SSH_COMMAND || "ssh -o BatchMode=yes" } });
  need(r.status === 0, `cannot read origin, so HEAD cannot be shown to be pushed (${((r.stderr || "") + (r.error ? r.error.message : "")).trim() || "no answer"})`);
  const line = r.stdout.split("\n").find(l => l.endsWith("\trefs/heads/main"));
  need(line, "origin has no main branch");
  const tip = line.split("\t")[0];
  if (tip === commit) return;
  const known = git(ROOT, ["cat-file", "-e", `${tip}^{commit}`]).status === 0;
  const behind = known && git(ROOT, ["merge-base", "--is-ancestor", commit, tip]).status === 0;
  need(behind, `HEAD ${commit.slice(0, 12)} is not on origin main (origin main is ${tip.slice(0, 12)}${known ? "" : ", not fetched here"}); push main first, or fetch if origin is ahead`);
}

// Every refusal below happens before anything is built or written.
function preflight(out) {
  try {
    const top = gitOut(ROOT, ["rev-parse", "--show-toplevel"]);
    need(realpathSync(top) === realpathSync(ROOT), `scripts/export.mjs must run from the repository it belongs to (${top} is not ${ROOT})`);
    const dirty = git(ROOT, ["status", "--porcelain"]).stdout.split("\n").filter(Boolean);
    need(dirty.length === 0, `the tree is not clean (${dirty.length} change(s), first: ${dirty[0]}); commit or remove them first`);
    const branch = git(ROOT, ["symbolic-ref", "--short", "-q", "HEAD"]).stdout.trim();
    need(branch === "main", `HEAD is on ${branch || "a detached commit"}, not main`);
    const commit = gitOut(ROOT, ["rev-parse", "HEAD"]);
    need(isCommit(commit), "HEAD is not a commit");
    need(!insideRepo(out), `--out ${out} is inside this repository; a release goes outside it`);
    onOrigin(commit);
    const date = new Date().toISOString().slice(0, 10);
    const id = releaseIdOf(date, commit);
    need(!existsSync(join(out, id)), `release ${id} already exists in ${out}; a release is never overwritten`);
    need(git(ROOT, ["rev-parse", "-q", "--verify", `refs/tags/release/${id}`]).status !== 0, `tag release/${id} already exists`);
    return { commit, date, id };
  } catch (e) {
    throw e instanceof ExportError ? new Refusal(e.message) : e;
  }
}

// ---------- the export: building and checking ----------

// The child a step is waiting on, so a signal sent to the exporter can stop it. The steps wait on
// their child asynchronously for that reason: a synchronous wait would hold the signal handler off
// until the whole export had finished.
let running = null;

// The child runs in its own process group, so a signal or the timeout stops it together with the
// builds the self-test starts, not only the one process.
function stopChild(child, signal) {
  try { process.kill(-child.pid, signal); } catch { try { child.kill(signal); } catch { /* already gone */ } }
}

// Runs node with the given arguments in cwd and resolves with its stdout, or fails naming the
// command, how it ended and the last lines it printed. tmp is a folder inside the export's own
// temporary root, so whatever the self-test leaves in its temporary directories, even when it is
// interrupted, goes with the root.
function runNode(cwd, args, date, tmp) {
  const label = `node ${args.join(" ")}`;
  return new Promise((resolveRun, rejectRun) => {
    const child = spawn(process.execPath, args, { cwd, detached: true, env: { ...process.env, ORCA_BUILD_DATE: date, TMPDIR: tmp }, stdio: ["ignore", "pipe", "pipe"] });
    running = child;
    const out = [], err = [];
    child.stdout.on("data", d => out.push(d));
    child.stderr.on("data", d => err.push(d));
    const timer = setTimeout(() => stopChild(child, "SIGKILL"), STEP_TIMEOUT_MS);
    child.on("error", e => { clearTimeout(timer); running = null; rejectRun(new ExportError(`${label} could not start (${e.code || e.message}); nothing was written`)); });
    child.on("close", (code, signal) => {
      clearTimeout(timer);
      running = null;
      const stdout = Buffer.concat(out).toString("utf8"), stderr = Buffer.concat(err).toString("utf8");
      if (code === 0) return resolveRun(stdout);
      const tail = `${stdout}${stderr ? `\n${stderr}` : ""}`.trim().split("\n").slice(-8).join("\n");
      rejectRun(new ExportError(`${label} exited ${code === null ? `on ${signal}` : code}; nothing was written. Last output:\n${tail}`));
    });
  });
}

function countLines(text, word) { return text.split("\n").filter(l => l.startsWith(`${word} `)).length; }

function selfTestCheck(text) {
  const passed = countLines(text, "PASS"), failed = countLines(text, "FAIL");
  need(failed === 0 && passed > 0 && !/\d+ failure\(s\)\s*$/m.test(text), `the self-test reported ${failed} FAIL line(s) and ${passed} PASS line(s); nothing was written`);
  return { command: CHECKS.self_test, verdict: "PASS", passed, failed };
}

function mcpCheck(text, date) {
  const passed = countLines(text, "PASS"), failed = countLines(text, "FAIL");
  const last = text.trim().split("\n").pop();
  need(failed === 0 && passed > 0 && last === `mcp --check: all passed against dist/corpus.json built ${date}`, `mcp --check reported ${failed} FAIL line(s) and ${passed} PASS line(s), last line ${JSON.stringify(last)}; nothing was written`);
  return { command: CHECKS.mcp, verdict: "PASS", passed, failed };
}

// The inline script bytes the downstream importer pins: the text between the script tags of the one attribute-free
// script on a page, hashed as UTF-8, taken from the rendered HTML and not from any template.
const SCRIPT = /<script\b([^>]*)>([\s\S]*?)<\/script>/gi;
function pageScripts(html, dataId, label) {
  const scripts = [...html.matchAll(SCRIPT)].map(m => ({ attrs: m[1], code: m[2] }));
  const data = scripts.filter(s => s.attrs.includes(`id="${dataId}"`)), code = scripts.filter(s => !s.attrs.trim());
  need(scripts.length === 2 && data.length === 1 && code.length === 1, `${label}: must hold exactly the ${dataId} JSON block and one attribute-free script`);
  return { data: data[0].code, code: code[0].code };
}

export function rendererDigests(distDir, corpus) {
  const readPage = rel => readRegular(join(distDir, rel), `dist/${rel}`).toString("utf8");
  const base = new Set(), reach = new Set();
  for (const rail of corpus.rails) {
    const rel = `${rail.rail}/index.html`;
    const { data, code } = pageScripts(readPage(rel), "orca-corpus", `dist/${rel}`);
    let block;
    try { block = JSON.parse(data); } catch { fail(`dist/${rel}: the orca-corpus block is not valid JSON`); }
    (Object.hasOwn(block, "more") ? reach : base).add(sha(Buffer.from(code, "utf8")));
  }
  need(base.size <= 1 && reach.size <= 1, "the rail pages carry more than one base renderer script or more than one reach renderer script; nothing was written");
  return {
    base: base.size ? [...base][0] : null,
    reach: reach.size ? [...reach][0] : null,
    search: sha(Buffer.from(pageScripts(readPage("index.html"), "orca-index", "dist/index.html").code, "utf8")),
    compare: sha(Buffer.from(pageScripts(readPage("compare.html"), "orca-compare", "dist/compare.html").code, "utf8")),
  };
}

// The reviewer verdict line of the merge commit that last changed a source file on main's own
// line of history, or nulls when that change was not a merge or its message holds no verdict.
// It is reported, never used: a verdict does not update a pin.
function reviewerVerdict(cwd, file) {
  const last = git(cwd, ["log", "--first-parent", "-1", "--format=%H", "HEAD", "--", file]).stdout.trim();
  if (!isCommit(last)) return { verdict: null, commit: null };
  const parents = git(cwd, ["show", "-s", "--format=%P", last]).stdout.trim().split(" ").filter(Boolean);
  if (parents.length < 2) return { verdict: null, commit: null };
  const message = git(cwd, ["show", "-s", "--format=%B", last]).stdout;
  const m = /\bReview:[^\n]*/.exec(message);
  if (!m) return { verdict: null, commit: null };
  let verdict = m[0].split(EM_DASH).join(";").replace(/[\u0000-\u001f\u007f]/g, " ").trim();
  if (Buffer.byteLength(verdict, "utf8") > 2048) verdict = `${Buffer.from(verdict, "utf8").subarray(0, 2000).toString("utf8").split(REPLACEMENT).join("")} [truncated]`;
  return { verdict, commit: last };
}

// The previous release in the output folder: the newest one, by its build date and then by when
// the directory was made, whose evidence.json can be read.
function previousRelease(out) {
  if (!existsSync(out)) return null;
  const ranked = readdirSync(out).filter(n => /^\d{4}-\d{2}-\d{2}-[0-9a-f]{12}$/.test(n)).map(n => {
    let born = 0;
    try { born = lstatSync(join(out, n)).birthtimeMs; } catch { /* unreadable: ranks last */ }
    return { id: n, born };
  }).sort((a, b) => (a.id.slice(0, 10) < b.id.slice(0, 10) ? 1 : a.id.slice(0, 10) > b.id.slice(0, 10) ? -1 : b.born - a.born));
  for (const { id } of ranked) {
    try {
      const ev = JSON.parse(readFileSync(join(out, id, "evidence.json"), "utf8"));
      if (ev && ev.renderers && typeof ev.renderers === "object") return { id, renderers: ev.renderers };
    } catch { /* not a release this version can read: try the next */ }
  }
  return null;
}

// The latest agent audit report in docs/, read for its own figures. Returns { audit, note }.
function readAudit(worktree) {
  const reports = readdirSync(join(worktree, "docs")).map(n => /^audit-(\d{4}-\d{2}-\d{2})-agent-report\.md$/.exec(n)).filter(Boolean).sort((a, b) => (a[1] < b[1] ? 1 : -1));
  if (!reports.length) return { audit: null, note: "no agent audit report in docs/; accuracy_audit is null, which means not yet audited" };
  const rel = `docs/${reports[0][0]}`;
  try {
    const raw = readFileSync(join(worktree, rel));
    const text = raw.toString("utf8");
    const title = /^# Accuracy audit, (\d{4}-\d{2}-\d{2}): (.+)$/m.exec(text);
    need(title && isDay(title[1]) && /not a person/i.test(title[2]), "the title does not give an audit date and say it was not a person");
    const written = /^Written (\d{4}-\d{2}-\d{2})\b/m.exec(text);
    need(written && isDay(written[1]), "no Written date");
    const row = label => {
      const line = text.split("\n").find(l => l.startsWith("|") && label.test(l.split("|")[1].trim()));
      need(line, `no table row for ${label}`);
      const c = line.split("|").slice(1, -1).map(x => x.trim());
      const rate = new RegExp(`^\\*{0,2}(\\d+(?:\\.\\d+)?)%\\s*${PLUS_MINUS}\\s*(\\d+(?:\\.\\d+)?)\\*{0,2}$`).exec(c[5] || "");
      need(rate && c.slice(1, 5).every(x => /^\d+$/.test(x)), `the table row ${JSON.stringify(c[0])} is not read as records, correct, unsupported, wrong and a rate`);
      const [n, ok, unsupported, wrong] = c.slice(1, 5).map(Number);
      need(ok + unsupported + wrong === n && Math.round(((unsupported + wrong) / n) * 1000) / 10 === Number(rate[1]), `the table row ${JSON.stringify(c[0])} does not add up to its own rate`);
      return { sample_size: n, correct: ok, unsupported, wrong, problem_rate_percent: Number(rate[1]), interval_percent: Number(rate[2]) };
    };
    const random = row(/^Random draw/), all = row(/^All$/);
    const { sample_size, correct, unsupported, wrong, problem_rate_percent, interval_percent } = random;
    return {
      audit: { kind: "agent audit", checked_by_person: false, date: title[1], written: written[1], report_path: rel, report_sha256: sha(raw), sample_size, correct, unsupported, wrong, problem_rate_percent, interval_percent, all_audited: all },
      note: `accuracy_audit read from ${rel}: ${sample_size} random records, ${problem_rate_percent.toFixed(1)}% problem rate (agent audit, not checked by a person); ${all.sample_size} audited in all, ${all.problem_rate_percent.toFixed(1)}%`,
    };
  } catch (e) {
    return { audit: null, note: `${rel} could not be parsed (${e.message}); accuracy_audit is null, which means not yet audited` };
  }
}

const tally = (list, pick) => {
  const out = Object.fromEntries(STATUSES.map(s => [s, 0]));
  for (const r of list) { need(Object.hasOwn(out, pick(r)), `unknown status ${JSON.stringify(pick(r))} on ${r.uid}`); out[pick(r)]++; }
  return out;
};

// ---------- the export ----------

function cleanup(tmpRoot, worktrees) {
  for (const w of worktrees) git(ROOT, ["worktree", "remove", "--force", w]);
  rmSync(tmpRoot, { recursive: true, force: true });
  git(ROOT, ["worktree", "prune"]);
  const left = git(ROOT, ["worktree", "list", "--porcelain"]).stdout.split("\n").filter(l => l.startsWith("worktree ") && l.includes(tmpRoot));
  if (left.length || existsSync(tmpRoot)) console.error(`warning: a temporary worktree is still registered or on disk under ${tmpRoot}; remove it with: git worktree remove --force <path>`);
}

async function exportRelease(out) {
  const started = Date.now();
  const { commit, date, id } = preflight(out);
  console.log(`export: HEAD ${commit.slice(0, 12)} is on main and on origin, the tree is clean; release ${id}`);

  // A signal stops the child a step is waiting on; the step then fails, nothing is written and
  // the finally block below removes the worktrees.
  let interrupted = false;
  const onSignal = () => { interrupted = true; if (running) stopChild(running, "SIGTERM"); };
  const signals = ["SIGINT", "SIGTERM"];
  for (const signal of signals) process.on(signal, onSignal);
  const alive = () => need(!interrupted, "interrupted; nothing was written");
  let tmpRoot = null;
  const worktrees = [];
  let partial = null;
  const run = async (cwd, args) => { alive(); const stdout = await runNode(cwd, args, date, join(tmpRoot, "tmp")); alive(); return stdout; };
  const step = async (label, fn) => {
    alive();
    const t = Date.now();
    process.stdout.write(`  ${label} ... `);
    try { const r = await fn(); console.log(`ok (${Math.round((Date.now() - t) / 1000)} s)`); alive(); return r; }
    catch (e) { console.log("FAILED"); throw e; }
  };
  const makeWorktree = name => {
    const path = join(tmpRoot, name);
    const r = git(ROOT, ["worktree", "add", "--detach", path, commit]);
    need(r.status === 0, `could not make a temporary worktree: ${(r.stderr || "").trim()}`);
    worktrees.push(path);
    return path;
  };

  try {
    tmpRoot = realpathSync(mkdtempSync(join(tmpdir(), "orca-export-")));
    mkdirSync(join(tmpRoot, "tmp"));
    const one = makeWorktree("first");
    const distOne = join(one, "dist");
    const buildOut = await step("1/6 build in a fresh worktree", () => run(one, ["scripts/build.mjs"]));
    const lines = buildOut.split("\n");
    const buildLines = lines.filter(l => l.startsWith("Built dist/index.html and dist/corpus.json:"));
    need(buildLines.length === 1, `expected one build line, found ${buildLines.length}; nothing was written`);
    const buildLine = buildLines[0];
    const bl = /^Built dist\/index\.html and dist\/corpus\.json: (\d+) records, (\d+) draft, (\d+) corroborated, (\d+) verified, (\d+) superseded, (\d+) rail facts, snapshot (\d{4}-\d{2}-\d{2})\.$/.exec(buildLine);
    need(bl, `the build line is not in the shape this exporter reads: ${buildLine}`);
    const staleLine = /^ {2}stale: (\d+) entr(?:y|ies) /m.exec(buildOut);
    need(staleLine, "the build printed no stale line");
    const built = await step("    record the first build's files", () => snapshotOf(distOne));
    const selfOut = await step("2/6 self-test", () => run(one, ["scripts/build.mjs", "--self-test"]));
    const mcpOut = await step("3/6 mcp --check", () => run(one, ["scripts/mcp.mjs", "--check"]));
    await step("    nothing the checks ran changed dist/ or the checkout", () => {
      const after = differences(built, snapshotOf(distOne), "the build", "after the checks");
      need(after.length === 0, `the checks changed dist/ (${after.slice(0, 3).join("; ")}); nothing was written`);
      const dirty = git(one, ["status", "--porcelain"]).stdout.split("\n").filter(Boolean);
      need(dirty.length === 0, `the build or a check changed the checkout (${dirty[0]}); nothing was written`);
    });
    const checks = {
      build: { command: CHECKS.build, verdict: "PASS", passed: 1, failed: 0 },
      self_test: selfTestCheck(selfOut),
      mcp: mcpCheck(mcpOut, date),
    };

    const two = makeWorktree("second");
    await step("4/6 build again in a second fresh worktree and compare every file", async () => {
      await run(two, ["scripts/build.mjs"]);
      const diff = differences(built, snapshotOf(join(two, "dist")), "the first build", "the second build");
      need(diff.length === 0, `the two builds differ in ${diff.length} file(s), first: ${diff.slice(0, 5).join("; ")}. A release must be reproducible from its commit and date, so nothing was written`);
    });
    checks.reproducibility = { command: CHECKS.reproducibility, verdict: "PASS", passed: built.size, failed: 0 };

    // Everything below reads only the verified first build and the committed files in its worktree.
    const read = rel => parseJson(readRegular(join(distOne, rel), `dist/${rel}`), `dist/${rel}`);
    const corpus = read("corpus.json"), core = read("core.json"), conflicts = read("conflicts.json");
    for (const [name, h] of [["corpus.json", corpus], ["core.json", core]]) {
      need(h.commit === commit && h.built === date && isDay(h.snapshot) && typeof h.format_version === "string", `dist/${name} does not carry commit ${commit}, build date ${date}, a snapshot and a format_version`);
    }
    need(typeof core.version === "string" && core.version, "dist/core.json carries no version");
    const stored = tally(corpus.entries, r => r.currency.status);
    need(corpus.entries.length === Number(bl[1]) && STATUSES.every((s, i) => stored[s] === Number(bl[2 + i])) && corpus.facts.length === Number(bl[6]) && bl[7] === corpus.snapshot,
      `corpus.json disagrees with the build line (${buildLine})`);
    const recordCounts = tally(corpus.entries, r => r.effective_status);
    const factCounts = tally(corpus.facts, r => r.effective_status);
    const staleCount = [...corpus.entries, ...corpus.facts].filter(r => r.effective_status !== r.currency.status).length;
    need(staleCount === Number(staleLine[1]), `the stale count read from corpus.json (${staleCount}) is not the build's (${staleLine[1]})`);
    need(conflicts.counts && Object.values(conflicts.counts).every(isCount), "dist/conflicts.json carries no usable counts");

    const digests = rendererDigests(distOne, corpus);
    const previous = previousRelease(out);
    const renderers = {};
    for (const [name, source] of Object.entries(RENDERERS)) {
      const before = previous ? previous.renderers[name]?.sha256 : undefined;
      const { verdict, commit: verdictCommit } = reviewerVerdict(one, source);
      renderers[name] = { sha256: digests[name], changed: before === undefined ? null : before !== digests[name], reviewer_verdict: verdict, source_file: source, verdict_commit: verdictCommit };
    }
    const { audit, note } = readAudit(one);
    console.log(`  ${previous ? `renderer changes read against the previous release ${previous.id}` : "no previous release in the output folder: renderer changed is null"}`);
    console.log(`  ${note}`);
    const schemaFiles = {};
    const schemaDir = join(one, "schema");
    for (const f of inventory(schemaDir, "schema")) schemaFiles[`schema/${f.path}`] = sha(readRegular(join(schemaDir, f.path), `schema/${f.path}`));
    const schema = { corpus_format_version: corpus.format_version, core_format_version: core.format_version, core_version: core.version, files_sha256: schemaFiles };
    const evidence = { source_commit: commit, build_date: date, node_version: process.version, schema, build_line: buildLine, checks, record_counts: recordCounts, fact_counts: factCounts, stale_count: staleCount, conflict_counts: { ...conflicts.counts }, accuracy_audit: audit, renderers };
    const evidenceText = jsonText(evidence);

    const files = [...built].map(([path, v]) => ({ path, bytes: v.bytes, sha256: v.sha256 })).sort((a, b) => byteCompare(a.path, b.path));
    const bundle = createHash("sha256");
    for (const f of files) bundle.update(`${f.sha256}  ${f.path}\n`, "utf8");
    const manifest = {
      manifest_version: MANIFEST_VERSION, release_id: id, source_repo: SOURCE_REPO, source_commit: commit, build_date: date, snapshot: corpus.snapshot, node_version: process.version,
      schema, files, bundle_sha256: bundle.digest("hex"), evidence_sha256: sha(Buffer.from(evidenceText, "utf8")),
    };

    await step("5/6 write the release, check it with --verify, make it read-only", () => {
      mkdirSync(out, { recursive: true });
      partial = join(out, `.${id}.partial-${process.pid}`);
      mkdirSync(partial);
      for (const f of files) {
        const buffer = readRegular(join(distOne, f.path), `dist/${f.path}`);
        need(sha(buffer) === f.sha256, `dist/${f.path} changed while the release was being written; nothing was written`);
        mkdirSync(dirname(join(partial, "dist", f.path)), { recursive: true });
        writeFileSync(join(partial, "dist", f.path), buffer, { flag: "wx" });
      }
      writeFileSync(join(partial, "evidence.json"), evidenceText, { flag: "wx" });
      writeFileSync(join(partial, "manifest.json"), jsonText(manifest), { flag: "wx" });
      verifyRelease(partial);
      lockTree(partial);
      need(!existsSync(join(out, id)), `release ${id} appeared in ${out} while this export ran; nothing was overwritten`);
      renameSync(partial, join(out, id));
      partial = null;
    });
    const finalDir = join(out, id);
    const summary = verifyRelease(finalDir);
    await step("6/6 tag the commit locally", () => {
      const tagged = git(ROOT, ["tag", `release/${id}`, commit]);
      need(tagged.status === 0, `the release was written to ${finalDir} but the tag failed (${(tagged.stderr || "").trim()}); run: git tag release/${id} ${commit}`);
    });
    console.log(`\nrelease ${id}`);
    console.log(`  path      ${finalDir}`);
    console.log(`  commit    ${commit}`);
    console.log(`  files     ${summary.files} (${mb(summary.bytes)})`);
    console.log(`  bundle    ${summary.bundle_sha256}`);
    console.log(`  manifest  ${summary.manifest_sha256}  (the pin to hand over)`);
    console.log(`  evidence  ${summary.evidence_sha256}`);
    console.log(`  checks    build PASS; self-test ${checks.self_test.passed} PASS ${checks.self_test.failed} FAIL; mcp --check ${checks.mcp.passed} PASS ${checks.mcp.failed} FAIL; two builds identical in ${built.size} files`);
    console.log(`  audit     ${audit ? `${audit.kind}, ${audit.sample_size} records, ${audit.problem_rate_percent.toFixed(1)}% problem rate, not checked by a person` : "null (not yet audited)"}`);
    console.log(`  tag       release/${id} (local; it goes to origin with the next approved push of main)`);
    console.log(`  verify    PASS   (${Math.round((Date.now() - started) / 1000)} s in all)`);
  } finally {
    if (partial) { try { unlockTree(partial); rmSync(partial, { recursive: true, force: true }); } catch { /* reported by the failure itself */ } }
    for (const signal of signals) process.off(signal, onSignal);
    if (tmpRoot) cleanup(tmpRoot, worktrees);
  }
}

// ---------- command line ----------

async function main(argv) {
  const usage = "usage: node scripts/export.mjs [--out <dir>]\n       node scripts/export.mjs --verify <release-dir> [--manifest-sha256 <pin>]";
  let out = null, verify = null, pin = null;
  for (let i = 0; i < argv.length; i++) {
    if (argv[i] === "--out" && argv[i + 1] && out === null) out = argv[++i];
    else if (argv[i] === "--verify" && argv[i + 1] && verify === null) verify = argv[++i];
    else if (argv[i] === "--manifest-sha256" && argv[i + 1] && pin === null) pin = argv[++i];
    else { console.error(usage); return 2; }
  }
  if ((verify !== null && out !== null) || (pin !== null && verify === null)) { console.error(usage); return 2; }
  try {
    if (verify !== null) {
      const s = verifyRelease(verify, pin);
      if (s.writable) console.log("note: this release is not read-only; a release is meant to be immutable");
      console.log(`PASS release ${s.release_id}`);
      console.log(`  commit    ${s.source_commit}`);
      console.log(`  files     ${s.files} (${mb(s.bytes)})`);
      console.log(`  bundle    ${s.bundle_sha256}`);
      console.log(`  manifest  ${s.manifest_sha256}  (${pin === null ? "no pin was given; compare it with the one you were handed" : "equals the pin you gave"})`);
      console.log(`  evidence  ${s.evidence_sha256}  (matches manifest.json)`);
      return 0;
    }
    out = resolve(out === null ? DEFAULT_OUT : out);
    await exportRelease(out);
    return 0;
  } catch (e) {
    const message = e instanceof ExportError ? e.message : `unexpected error: ${e && e.stack ? e.stack : e}`;
    if (verify !== null) console.error(`FAIL: ${message}`);
    else if (e instanceof Refusal) console.error(`export refused: ${message}\nNothing was built or written.`);
    else console.error(`export failed: ${message}`);
    return 1;
  }
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) process.exit(await main(process.argv.slice(2)));
