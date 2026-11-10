# Independent raw review — CL-ACTUAL-TYPE-II-RAMIFIED-FIRST-NORMAL-INVERSE

**Verdict: PASS_WITH_NOTES.** Core is authorized by the lead on this basis (2026-11-10).

- **Who.** A fresh-context reviewer agent commissioned by the lead (Claude, lead since 2026-11-10; integration
  `b22d0634e`). It did not see the author's proofs or conclusions. It ran no Lean and changed no repository file.
- **Why not root.** The task required root's raw review before Core. Codex (root at dispatch) never performed it and
  has been idle since 2026-11-07 11:05 +08. Root's separate specification review `1cf1d886c` had passed.
- **What was checked**, by script wherever possible:

| # | Check | Result |
|---|---|---|
| 1 | Integrity: sha256 of raw `5ec09a6a…cb62` and literal `3657235e…9b14` against `TARGET_FREEZE.sha256`, both `-001` receipts (exit 0, empty logs) and the git blobs at `fe3c9f02f` | PASS |
| 2 | Old part: raw L57–117 equals parent L63–123 byte for byte (4346 bytes), plus one trailing ` ∧`; same binders, 11 lets, eligibility, `∃ P`, six conjuncts | PASS |
| 3 | New block: raw L118–163 equals the SPEC block (TASK.md L22–63) except four added comment lines; scoping under the same `∃ P`, and `∃ N` over six groups, checked by bracket depth | PASS |
| 4 | No extra input: the text before `∃ P` is byte-identical to the parent (1217 bytes) | PASS |
| 5 | `B` is `closedBall (0 : ℂ) 2`, the parent's domain of `ξ` | PASS |
| 6 | Full literal: old part equals the parent literal byte for byte; the block is the raw block with only the listed helper expansions (1310 tokens, nothing dropped, added or reordered); the generator reproduces both files | PASS |
| 7 | Semantic sanity: `secondInputAngle + sigmaOf b (hatchAlpha h)` is a multiple of 2π in all four cases; the constants check exactly; guard (7) is the parent's guard (3) rewritten; no vacuous or mis-quantified clause. A floating-point model (360 configurations, 43,200 point pairs) found no violation | PASS |

## Notes (wording corrections to `ACK.md`)

1. "Root's block is appended VERBATIM": true for the code; four comment lines were added between its conjuncts.
2. "the generator asserts that it is a substring of the new file": `dev/gen_targets.py` has no such assertion. The
   property holds by construction, and the reviewer verified it by byte comparison.
3. "`Real.abs_arctan_le_abs`-style bounds": the proof uses the project lemma
   `Poincare4D.ActualTypeIIRamifiedHatch.abs_arctan_le`, as root's specification review said.

## Limits

- Lean was not run by the reviewer. The compile and the `Iff.rfl` check rest on the author's receipts and probe 003.
- Name resolution of the copied old part under the new namespace was checked by source scan only (Mathlib not
  scanned). The official `-001` compiles are the evidence for it.
- This is a review of the statement, not of any proof.
