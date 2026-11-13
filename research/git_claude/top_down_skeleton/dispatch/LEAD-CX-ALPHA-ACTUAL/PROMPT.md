# LEAD-CX-ALPHA-ACTUAL, phase 1 (lead: Claude, 2026-11-13): the α side for the ACTUAL tree of a Casson handle

You designed the standard-handle model (`lead_ideal_handle_model`) and proved its quotient topology. Since then the
whole ideal Theorem 8.1 is PROVED and accepted: `Poincare4D.IdealHandleModel.idealTheorem81_holds : idealTheorem81Target`
(`/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_theorem81_final`; reduction `lead_theorem81_assembly`; the replacement of the
eighth obligation `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_annular_majorant_proof`). This task is phase 1 of the next leaf:
statements and a plan, NO proofs of the frozen statements (small sanity lemmas and non-vacuity instances are welcome).

## Boundaries (no sandbox; binding)
- Write ONLY inside the scope named below. Everything else on this machine is read-only. No Git commands that change
  state (add, commit, push, reset, clean, checkout, switch, stash, rebase, merge, worktree). No installs, no
  toolchain, environment or configuration edits, no sub-agents, no network.
- Lean 4.35.0 only through `python3 environment/build.py <Module>` (official, receipt in `build/`) and
  `python3 dev/probe/run.py dev/probe/X.lean [X.olean]` (probe, no receipt; iterate there first). The environment of the
  scope is prepared and tested by the lead: `dev/probe/Imp.lean` passed (run 001 or later, exit 0). Do not edit
  `environment/`. Caps 240 s / 8 GiB per module: split modules, never raise caps.
- No `sorry`, `admit`, `sorryAx`, `unsafe`, `partial`, `implemented_by`, `native_decide`, no new axioms. Accepted axioms:
  `propext`, `Classical.choice`, `Quot.sound`. Never change a frozen file of another scope.
- Three strikes: at most three failed OFFICIAL builds and fifteen failed probes per module; then stop that module,
  write the last error and your diagnosis into `HANDOFF.md`, and finish whatever does not depend on it.
- The original theorem `poincare_4d_topological` is INCOMPLETE and stays so. Report exactly what is proved; a
  conditional statement is never reported as unconditional.
- Keep `HANDOFF.md` current after every finished item (status DONE / PARTIAL / BLOCKED, sha256 of every file you
  created, official receipts with exit codes, failed-build counts), so an interrupted run is usable.
Scope: `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_actual_alpha_design` (environment: the ideal-side suppliers; `dev/probe/Imp.lean`
imports `IdealTheorem81`, `ActualIdealRootComparison`, `DesignDecompositionRoot`, run 004 exit 0). The actual-design /
terminal side (`ThreadingChartTarget`, `CollarEndpoint`, `CandidateTargets`) lives in a DIFFERENT Mathlib overlay and
cannot be imported together with this environment: refer to those statements by name and quote them in `SPEC.md`; do
not try to import them.

## What is needed and why (the chain of the threading review)
`/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_review_threading/REVIEW.md` section (d) lists 13 links from the α/β statements to
`RelativeOpenStandard P` (the open Casson space is the standard open handle relative to the prescribed collar). Links
4 (Ambient annulus → literal handle) and the α part of 6 are now proved FOR IDEAL PATH DESIGNS. The adapter review
(`/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_review_adapter/REVIEW.md`, finding 1 and (e) 2) says what is missing on the α
side: the ideal design used so far (`treeDesign T` of the adapter) repeats ONE tree over Cantor cells of equal length,
while Freedman's design for a Casson handle with tree `T` is branch-dependent (different kink numbers at different
nodes). Your task owns the α half of this; another session designs the β half (D(β) in the compactified Casson handle)
in parallel, in `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_beta_design` (read-only for you; read its `SPEC.md` if it exists
when you finish item 1, and say in your SPEC where the two must meet).

## Deliverables (in order; stop after item 4)
1. `SPEC.md`: (i) Freedman 1982 §§5–6 and §8 (source `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/sources/freedman1982.txt`):
   how the design in the standard handle is chosen FROM the Casson handle's tree (which tree at which Cantor gap;
   quote page and line). (ii) Which existing hypotheses of `idealTheorem81Target` (`IsPathDesign`, the disk family,
   `IsDiskSep`, `AdmissibleDesign` or whatever it quantifies over: read its frozen text) a branch-dependent design must
   satisfy, and whether the existing proofs (`idealPathDesign_holds` and its uniform instance in
   `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/ideal_disk_heights/`, `idealDiskFamily_holds`) already cover
   branch-dependent designs or only the uniform one. (iii) The α-side description of the quotient `H / D(α)` in terms of
   combinatorial data of `T` alone (the "design quotient" both sides must reach), and the exact relative/collar data
   link 8 needs.
2. Frozen statement modules (officially compiled, sha256 in `TARGET_FREEZE.sha256`), at most three:
   (a) `treePathDesignOfTarget`: for every `LevelTree T` (use the type the adapter uses; `NoTerminalVertices` if needed)
   a branch-dependent path design `P_T` with a disk family satisfying every hypothesis of `idealTheorem81Target`;
   (b) `actualAlphaRecognitionTarget`: the conclusion of `idealTheorem81Target` for `P_T`, in the form link 8 consumes;
   (c) if needed, the α-side half of the design-quotient identification (link 5). No hypothesis may be a conclusion
   in disguise; for each hypothesis say which proved theorem supplies it.
3. `PROOF_DAG.md`: for (a)–(c), the lemmas to prove, the existing ones to consume (names, modules), honest sizes.
4. `HANDOFF.md`: status, hashes, the three points an independent reviewer should check first.
Final message: status, official exit codes, `HANDOFF.md` path.
