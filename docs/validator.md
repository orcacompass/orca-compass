# Validator sessions

A validator is a Claude Code session whose only job is to check draft records against public sources and record what it found. It never edits content. Its only write path is `scripts/corroborate.mjs`.

## Per record
1. Read the record. Identify the claims that matter most: retry rule, return window, which rate it counts toward, effective date, applicability.
2. Read the rail brief's source list. Prefer sources in this order: authoritative_primary, public_primary, secondary. Never consult a source the brief marks as paywalled or participant-only.
3. Fetch the source. Confirm the claims against it. Corroborate only if the source confirms the return window as well as the other key claims (decided 2026-09-16). A source that confirms only the rate category or only the definition is not enough: log it as an open check instead. If the source supports the claims, run `node scripts/corroborate.mjs <rail> <CODE> "<url>" <class> "<title>" "<who>" "<notes>"` with the rail, the code, the URL, the class, the title, your session name, and a note naming which claims it supports. If the source contradicts a claim, do not corroborate: append the contradiction to the open-checks log with the record, the field, the source URL, and what the source says. If no reachable source addresses the claim, append that too.
4. One commit per record.

## When the operator does not publish the spec (approved 2026-09-17)

Some operators publish no rulebook an agent may read. A claim about such a rail may still be drafted and corroborated, from independent published sources.

1. The record carries `currency.primary_not_public: true`. A drafter sets it; it says the governing authority does not publish this spec, and the label the record carries depends on its own source class (PS-2, 2026-09-19; reworded by the maintainer, 2026-10-19): where its checks include a `public_primary` or `authoritative_primary` source, the site, product views and MCP answers say "Corroborated by an agent, not from the operator's rulebook", and where every check is `secondary` they keep "not from operator's text". Neither claims the operator publishes nothing.
2. It needs at least 2 sources before it may be corroborated, and the build refuses fewer. Independence test: different organisations, each in its own wording, each dated. Two pages from one organisation, one page quoting another, or a copy of the same document on a second site are one source, not two. One exception (the maintainer, 2026-10-19): for `uk-bacs` and `uk-bacs-advice`, Pay.UK's own public sites on different hosts (www.bacs.co.uk, www.wearepay.uk, www.directdebit.co.uk) count as independent of one another. Two Pay.UK pages on the same host are still one source, and the record keeps `primary_not_public` and its medium cap. For sa-sarie, my-duitnow, ph-instapay and au-npp (the maintainer, 2026-10-24) the Pay.UK exception does not extend; instead the flag is applied as defined: it marks a claim about a spec the governing authority does not publish. Where a record's claim rests on a text the authority does publish (SAMA's published rulebook, BNM's policy documents, the NPP Regulations), the flag comes off and the record is checked like any other against that text. Where the claim really is about unpublished rules, the flag and this two-source test stay; the three single-host au-npp records held on 2026-10-06 stay held.
3. Never use a document marked confidential or participant-only, or an unofficial copy such as a Scribd upload, a mirror, or a leak. Merchant-facing documents a network posts publicly may be cited by link and paraphrased, never reproduced. A source that repeats the record's own wording is not corroboration, as above.
4. Every source must be `secondary` or better, and the build keeps the sources on different hosts.
5. If two sources disagree, find a third. If a third does not settle it, do not corroborate: append an open check naming the record, the field, both URLs, and what each says.
6. These records cap at `medium` confidence, and the build refuses `high` on them. They cannot be verified without a licensed feed or a human check.
7. The watch rechecks these sources and flags any last checked more than 12 months ago.

Each source is added by its own `corroborate.mjs` run: the script appends rather than replaces, refuses to list the same URL twice, and takes `--replace` when you are re-checking a source already recorded.

## uid, source_class, and a check that goes stale

- Every record carries `uid`, `<rail>:<id>`. It is what a link from another rail names, and the build refuses a duplicate or a related uid that resolves to nothing. `corroborate.mjs` takes the rail and the code as before.
- `source_class` on a published entry is the strongest class among the sources you recorded, computed by the build. Adding a stronger source is what moves it; nothing about it is hand-written.
- A corroboration that rests only on `secondary` sources goes stale 24 months after its newest `checked_on`. The build then publishes `effective_status: draft` for that entry, and the page and the MCP server say the check has gone stale. The stored status stays `corroborated`, so the history of what you checked is intact. Re-running `corroborate.mjs` with `--replace` on a source you have re-read, or adding a stronger one, clears it.
- Notes are required content. The build refuses a record whose required fields are blank, so every `corroborate.mjs` run needs a real note.

## Core rails (a rail with `corpus/<rail>/core/`, us-ach since 2026-09-19)
- The command is the same. A code is named by its code and a fact by its facet as before; a Rule or any other Core record by its id, for example `node scripts/corroborate.mjs us-ach rule.return-window-2-banking-days "<url>" <class> "<title>" "<who>" "<notes>"`.
- A Core corroboration names a RuleSource (`core/src.<slug>.json`, one per document) instead of repeating URL, class and title. The script finds the rail's RuleSource with that URL, or creates one as a draft from the title and class you give; commit the new file with the record. For a known URL the RuleSource keeps its own title, and the class you give must match its class: the script refuses a mismatch, and a wrong class on a RuleSource is an open check, not something the validator edits.
- Checking a record lights up every link on it whose evidence names that source (and every sourced_from link to it). The validator never adds or removes evidence on a link; a link a source confirms but that carries no evidence is an open check.
- A RuleSource describes a document; it is not corroborated or verified.
- Every refusal above holds (duplicate URL, --replace, banned phrases, quotation marks), and a note or a new title with an em dash is refused before anything is written.

## What a corroboration note contains
Which claims the source supports, in plain words. Never the source's text. The note must stand alone (FR-1): name any other document in full, and never write "this session", "earlier", "above", "see open-checks" or anything else that points outside the record. Example: "Confirms two banking day window and administrative rate inclusion; does not address retry limits." The build now enforces this: it fails on any record field, including a corroboration note, that contains "this session", "this run", "see open-checks", "see open checks", "as noted above" or "confirmed earlier", and `corroborate.mjs` refuses to write a note containing one. A note never quotes its source, not even a one-line code meaning: the build fails on any quotation mark in a corroboration note, and `corroborate.mjs` refuses one (added 2026-09-18 after a validator quoted SAMA's code meanings in 77 notes). Close paraphrase is reproduction too (rule 3): a note that walks through what the section says in its own clause order, with the source's verbs and phrases swapped in, is the source's text. Write the note about the record, not about the source: name the section read and list the record's claims it supports, in the record's order. Good: "2.6 supports all three claims: joining and the choice of role are voluntary, a member must process under the rules, universal reach is not a premise." Bad: "Section 2.6 says PSPs are free to participate as X or as X and Y, that those who participate must commit to ..., and that ... is not an assumption of this scheme." (Added 2026-10-07 after V21.)

A partial check is not a corroboration: if one sentence a record states as fact cannot be found in the source, leave the record draft and log that sentence, even when the rest is confirmed (added 2026-09-19 after an eps Rule was corroborated on its first sentence only).

## What the validator never does
- Edit `summary`, `triggers`, `actions`, `retry`, `facts`, `caveat`, or `basis`. If those are wrong, that is a finding for open-checks, not an edit.
- Set `verified`.
- Corroborate against a source that merely repeats the record's wording. A source that looks like it was written from the same training data is not corroboration.
- Treat two secondary sources as stronger than one. Class is what matters, not count. The one exception is a record marked `primary_not_public`, where no stronger class exists and two independent sources are the minimum, not an upgrade.

## Every material part needs a source (2026-10-04, from the 2026-10-03 agent audit)

A corroboration names a source for every material part of the claim, timing included. Before you run `corroborate.mjs`, list the claim's material parts: the meaning, its scope, every window or deadline, who does what, every date, and every statement that something is the only way, is not published, or applies to everyone. For each part, find the section of a source you actually read that supports it. A part no cited source supports is not corroborated. Cite a further source for it, correct the claim to what the source says (the edit returns the record to draft), or leave the record draft and log the part in the open-checks log.

- A reason code that states a return or response window cites the rulebook or operating-rules section that sets that window. A code list that gives the code's meaning supports the meaning, never the window.
- A scope word (every, only, all, any, never, general) is a material part. Check it against the source's exceptions and carve-outs before you accept it.
- A rule about who a protection applies to follows the source's own scope clause (for example individuals and small enterprises only). Never state it as general.
- A document named only in the record's basis supports nothing until it is cited and read. The basis is a pointer, not evidence.
- That a site refused a script, returned HTTP 403, or that Orca could not find a document is an observation about Orca's own access. No cited source supports it, so state it as a dated observation or leave it out; never state it as a fact about the source or the operator.
- A claim in the record's own words with no marker ([Inference], [Unverified], [Speculation]) is judged as fact. If it is your reading, mark it.

Why: the audit of 2026-10-03 (the 2026-10-03 agent audit report (not included)) found 26% of a random 150 corroborated records wrong or unsupported by their own cited sources, most often on a timing window or a scope word.

A session sent to fix audit failures may edit a claim (D2, the maintainer, 2026-10-03), which returns the record to draft. It does not corroborate its own edit: a corroboration is made by a session that did not write the claim.

Checks made before this rule are labelled (decision (b), the maintainer, 2026-10-19). A corroborated record whose every `checked_on` is before 2026-10-04 carries `pre_rules_check: true`, which the build derives and nobody writes, and every page and MCP answer says it was checked before Orca's 2026-10-04 source rules; the 2026-10-19 agent audit (the 2026-10-19 agent audit report (not included)) found such records failing about half the time. The label moves no status. A re-check under the rules above clears it with no other step: read every material part against the sources, then record it with `corroborate.mjs`, a new source appended or the same source re-read with `--replace`, and the fresh `checked_on` turns the label off at the next build. Run that only after the whole claim holds; a record that fails the re-check goes to a fixer and then to a separate validator, never to a fresh date on the old evidence.

## When an edit returns a record to draft

Set `currency.status` to `draft` and leave `currency.corroboration` as it is. The list is the history of what was checked, against what and when; the build reads the status, not the list's length, so a draft that keeps its old checks is honest and loses nothing. Never empty it (a 2026-09-23 redraft of pix:txn.pix-automatico did, and the entry had to be restored from git). A later corroboration appends to it with `corroborate.mjs`, or replaces an entry with `--replace` when the same source is re-read.

## Definitional records: describe what the thing does (2026-10-10, from RTR-V1 and RTR-V2)

A Role, TransactionType or defined term summary fails rule 3 when its first sentence restates the source's definition, even reworded, because it keeps the definition's clause order. Two fix rounds on the ca-rtr Roles failed the same way. Do not paraphrase a definition. Open with what the thing does in a payment (duties, flows, limits, who it deals with, how it differs from its neighbours), state the defined term only as a name, and cite the definition by section. A list of grounds, duties or conditions must follow Orca's own logic (group by kind, by who acts, or by consequence), never the source's order, and the basis must say only what is true of the final text. A fixer rereads its own result against the source clause order before committing.

## Never disguise a request (2026-10-11)

No worker or validator sends a browser User-Agent, a spoofed header or any other disguise to get a page that refuses a plain request, even for a public page. A connection reset, a challenge page or a refusal is a blocked source: log it as such, search for the issuer's own news or an archived copy, and carry on. On 2026-10-11 a fixer fetched SAMA's sarie page with a browser User-Agent; the source record and every claim resting on it were removed. `curl --compressed` is not a disguise (an unpublished project note); a changed User-Agent is.

## One-clause translated meanings (the maintainer, 2026-10-24)

Rule 3 does not reach a single-clause translated code meaning or suggested action that is the code's own definition (pix-reject code comments, nct-inst NPC020-01 actions, as with SAMA's one-line AFAQ meanings): keep it as a fact. Anything longer than one clause is covered by rule 3 and must be restated in Orca's own structure. This settles the open question logged against pix-reject, nct-inst and ca-acss; the one ca-acss row that runs ten words of Rule H1 s.23(b) is restated.
