# LEAD-CX-REVIEW-HANDLE (2026-11-11): independent pre-proof review of the standard-handle model and of the
# statements of Theorem 8.1 for the ideal design

You are Codex, working as an INDEPENDENT REVIEWER under the lead (Claude). Another session wrote the reviewed files.
Non-interactive run, NO sandbox; the boundaries are binding.

## Boundaries
- Write ONLY inside `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_review_handle_model` (scratch Lean under
  `dev/probe/`, your report `REVIEW.md`). Everything else is read-only. No Git state changes, no installs, no
  sub-agents. Lean: `python3 dev/probe/run.py dev/probe/X.lean [X.olean]` (the reviewed modules are on the path).
  Scratch is not evidence. Do NOT edit the reviewed files and do NOT prove the frozen targets (necessary conditions,
  counterexample attempts and small sanity lemmas are what is wanted).

## What to review
`/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_ideal_handle_model`: `SPEC.md`,
`source/IdealHandleModel.lean`, `IdealHandleDecomposition.lean`, `IdealHandleTargets.lean` and the two sanity modules
(check `TARGET_FREEZE.sha256` first and at the end; read `PROOF_DAG.md` only after forming your own view). Against
Freedman 1982 §§5, 6, 8 and Theorem 1.1 with Addendum A:
`/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/sources/freedman1982.txt`; the proved
Ambient statements `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_ideal_whole_model/` (targets) and
`…/lead_ideal_whole_model_proofs/REPORT.md`; the consumer
`/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_threading_contract/CONSUMER_OF_ROWS_8_10.md`.

## Questions (say for every claim whether it is COMPILED in your scratch or only ARGUED)
(a) The model: is the explicit open handle with attaching region and collars Freedman's standard open 2-handle?
    Is the annular chart (`t ↦ 1 + 3t` on `0 < t < 1`, the angle, the normal disk) the right placement of the design:
    what happens at `t → 0` and `t → 1`, which heights of `Ambient` carry the design, is the image exactly the
    annular region between the central cell and the collar? Compile the boundary cases.
(b) The type III element: Freedman's definition (sentence, page) against the explicit set; is it one element of the
    decomposition, closed, with the right frontier; is the collar disjoint from every nondegenerate element?
(c) The relation `D(α)` on the handle: exactly the transported Ambient relation plus the central class? Any
    identification missing (elements touching the central cell, hairs, gap endpoints at the inner seam) or
    unwanted? Test with necessary conditions.
(d) `idealTheorem81Target`: is it Theorem 8.1 (approximable by homeomorphisms, relative to the collar) for this
    model? Each of the eight named obligations (`annularSaturationTarget`, `typeIIIFlatTarget`,
    `handleQuotientTopologyTarget`, `ambientManifoldTarget`, `majorantOpenRestrictionTarget`,
    `majorantTransportTarget`, `annularCollarGluingTarget`, `singleFlatCellCompletionTarget`): TRUE as stated?
    provable with what exists? too strong? Give a verdict and a size estimate for each, and say which are
    Mathlib-level (suitable for a weak prover with a written plan) and which need the project's shrinking library.
(e) `idealTheorem81ReductionTarget`: do the obligations plus the Ambient statements really imply the target (sketch
    the proof; compile whatever part is formal)? Is any obligation the conclusion in disguise?
(f) Scope: what stands between `idealTheorem81Target` and the consumer `RelativeOpenStandard P`?
Report `REVIEW.md`: verdict per frozen statement (PASS / PASS_WITH_SCOPE / MAJOR / BLOCKER), findings by severity with
file and line and a concrete fix, the table of (d), scratch files with sha256 and exit codes. Final message: the
verdict table and the path of `REVIEW.md`.
