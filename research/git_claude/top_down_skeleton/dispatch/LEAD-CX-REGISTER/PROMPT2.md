# LEAD-CX-REGISTER, continuation (lead: Claude, 2026-11-16): the true leaf count (read-only, no Lean builds)

Your register (262 entries; 191 open: 112 FROZEN-OPEN, 41 DESIGN-OPEN, 21 NOT STATED, 17 UNKNOWN) is accepted. The human now asks
"how many leaves are there exactly". The lead's schedule (`integration/coord/lead/SCHEDULE.md`) had to GUESS that each of the 79
undecomposed entries (DESIGN-OPEN, NOT STATED, UNKNOWN) splits into about 5 bottom leaves. Replace that guess by evidence.
Same scope, same rules: read-only outside your scope, no Git state changes, no Lean builds, no network. HARD OUTPUT CAP: no tool
output above 8 KB (`grep -n … | head -40`, `sed -n` ranges ≤ 60 lines; never `cat` a whole file).

## Deliverables (in your scope directory)
1. `LEAF_COUNT.md` + `leaf_count.json`: for EACH of the 79 undecomposed entries, the list of bottom-level sub-leaves that the source
   documents themselves name (PROOF_DAG, HANDOFF, VERDICT, frozen statement files, the book sections in `sources/` if cited), with
   path:line evidence. If the sources give no decomposition, write `NONE IN SOURCES` and give your own count as `ESTIMATE` with two
   lines of reasoning (what constructions the statement needs). Never merge the two kinds of number.
2. For ledger rows 2, 5, 6, 7 (entries R02.W, R05.RESIDUAL, R06.RESIDUAL, R07.RESIDUAL) and R11.CAPINPUT, R13.BARE_BINDING,
   R14.BUILD: locate what exactly is missing. For each: either the exact open Lean statement(s) with path:line, or evidence that the
   row is complete (theorem name, where it is consumed), or `NOT LOCATED` with the places you searched.
3. Theorem 5.1 rows 5–8 (entries R08.5, R08.6, R08.7.*, R08.8.*): list every step the source text of the proof requires for each row
   (cite the source document and line), and say which steps already have a frozen or proved Lean statement. Use row 4's fourteen
   leaves as the model of granularity.
4. A sizes table: for every open leaf (the 112 frozen ones plus the sub-leaves of item 1) the size class and line estimate copied
   from the source; where the source has none, `ESTIMATE` by comparison with a named finished leaf (give its measured line count from
   its `source/` directory, e.g. `wc -l`).
5. `LEAF_SUMMARY.md` (≤ 60 lines): totals per module in the same module rows as SCHEDULE.md §1 — sourced leaves, estimated leaves,
   XL blocks, total lines sourced/estimated — and every place where SCHEDULE.md's numbers are contradicted by evidence.
Do not design proofs and do not freeze statements; this is an inventory. An entry you cannot resolve is reported, not skipped.
Final message ≤ 15 lines with the totals.
