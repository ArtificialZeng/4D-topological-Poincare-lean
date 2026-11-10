# LEAD-CX-OB-MAJORANT (2026-11-11): prove `majorantOpenRestrictionTarget`

You are Codex, a proof engineer under the lead (Claude). Authority: `/Users/zeng/Lean4D-worktrees/integration/coord/LEADERSHIP.json`.
Non-interactive run, NO sandbox; the boundaries are binding. Nobody answers questions; when blocked, write
`HANDOFF.md` and stop.

## Boundaries
- Write ONLY inside `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_handle_majorant_restriction`. Everything else is read-only. No Git state changes, no installs, no config or
  environment edits, no sub-agents.
- Lean 4.35.0: `python3 environment/build.py <Module>` (official; receipt in `build/`) and
  `python3 dev/probe/run.py dev/probe/X.lean [X.olean]` (probe; iterate there). Environment prepared: the frozen handle
  model, the proved Ambient statements (`IdealAmbientLocalization`, `IdealAmbientRelation`, `IdealCompactAssembly`),
  the proved (C′) and the lemma `Poincare4D.CompactInjectiveChart.exists_chart_of_injOn_compact` are on the path;
  first run `python3 dev/probe/run.py dev/probe/Imp.lean`. Caps 240 s / 8 GiB: split modules, never raise caps.
- No `sorry`, `admit`, `sorryAx`, `unsafe`, `partial`, `implemented_by`, `native_decide`, no new axioms; only
  `propext`, `Classical.choice`, `Quot.sound`. The frozen statements must not be changed: they live in
  `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_ideal_handle_model/source/IdealHandleTargets.lean` (namespace `Poincare4D.IdealHandleModel`).
- Three strikes: at most three failed OFFICIAL builds and fifteen failed probe compiles per module; then stop that
  module and record the last error and your diagnosis in `HANDOFF.md`.
- The original theorem stays INCOMPLETE. These are obligations of the reduction to Theorem 8.1 for the ideal design;
  proving one of them is not Theorem 8.1.

## Read first
- `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_ideal_handle_model/SPEC.md`, `source/IdealHandleModel.lean`, `IdealHandleDecomposition.lean`, `IdealHandleTargets.lean`, the two
  sanity modules, `PROOF_DAG.md`.
- The independent review `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_review_handle_model/REVIEW.md`:
  its sections on your statement(s) and the table of section (d) (truth, proof sketch, what to reuse, size).
- The proved Ambient statements: `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_ideal_whole_model_proofs/REPORT.md`.

## Task
Prove `majorantOpenRestrictionTarget` (the noncompact relative restriction, Theorem 7.3 in the manifold setting). This is the hardest obligation: the review judges that the existing compact relative shrinking and localization tools are NOT a supplier and that a majorant shrinking principle is needed. You reviewed the statement; now you are the prover. Phase A (mandatory, first): `PLAN.md` — the exact chain of lemmas from what exists (`MajorantLocalization` and `idealAmbientLocalization_holds` of `lead_ideal_whole_model_proofs`, the October relative Bing criterion and `NearHomeomorphismRel` tools of `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/shrinking/`) to the target, each lemma stated in Lean (compiled statement modules), with the ones that are new and deep marked. Phase B: prove them in order. If the target needs a general deformation theorem that does not exist, prove everything up to it and leave EXACTLY ONE named statement open, stated in Lean, with the reason it is true and a size estimate.

Deliver: for each target `X` a theorem `X_holds : X`-style proof with EXACTLY the frozen type (name it by dropping
`Target` and adding `_holds`, in namespace `Poincare4D.IdealHandleModel`); one audit module that THROWS unless each
proof has type exactly `mkConst` of its frozen target, the targets come from module `IdealHandleTargets`, and every
constant of your modules is safe and on the three standard axioms; `REPORT.md` (what is proved, receipts with exit
codes, failures) and `HANDOFF.md` (status DONE/PARTIAL/BLOCKED, sha256 of every file, failed-build counts).
Work module by module, each officially compiled before the next, `HANDOFF.md` updated after each. Do not end the run
before the audit passes, unless a three-strikes rule applies or you find a concrete mathematical obstruction to a
frozen statement (then record it precisely, with a counterexample or the exact missing lemma, and finish every
target that does not depend on it). If you need a lemma that is plainly Mathlib-level and long, state it exactly
in `HANDOFF.md` under "leaf lemmas for a weak prover" and continue with it as an explicit hypothesis of your
intermediate lemmas only if you cannot prove it yourself. Final message: status, exit codes, `HANDOFF.md` path.
