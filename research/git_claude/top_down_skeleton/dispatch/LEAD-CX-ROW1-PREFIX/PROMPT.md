# LEAD-CX-ROW1-PREFIX (lead: Claude, 2026-11-13): row 1 of Theorem 5.1 — the corrected finite-prefix comparison (size M)

You are Codex, a proof engineer under the lead (Claude) of the Lean 4.35.0 formalization of Freedman's proof of the 4-dimensional topological Poincaré conjecture. Authority: `/Users/zeng/Lean4D-worktrees/integration/coord/LEADERSHIP.json`. Non-interactive run, NO sandbox; the boundaries are binding. Nobody answers questions; when blocked, write `HANDOFF.md` and stop. Keep messages and tool outputs short.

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
Scope: `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/lead_corrected_prefix_comparison` (environment imports `PlacementSuppliersR3`, `CorrectedStageR3`,
`EdgeCalibrationCorrected`, `Poincare4D.Freedman.Casson.TreeRealization.ActualFiniteCaps`; run 001 exit 0).

## Context
The Theorem 5.1 placement contract, revision 3 (`/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_placement_contract_r3`: `SPEC.md`, `DECOMPOSITION_R3.md`,
`CorrectedStageR3.lean`) states the source contract on the CORRECTED carrier: a subspace, the finite union of the actual `nodeBlock`
images. The independent review (`/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_review_placement_r3/REVIEW.md`, section 5, row 1) gives the next bounded task: "Freeze/prove the corrected finite-prefix
adjunction-to-subspace comparison with exact block/root equations." That is: for every finite prefix of the tree, the corrected stage
built as an ADJUNCTION space (blocks glued along the corrected attaching maps, as in `ArbitraryFinite.finitePair` and the corrected
seams `ActualCorrectedInfiniteCasson.complete_corrected_seam`, `rootStageHomeomorph`, `stageRootMark`) is homeomorphic to the corrected
SUBSPACE of revision 3, by a homeomorphism that is the given block map on every block and the given root mark on the root.
Suppliers to consume (confirm with `#check`): `edgeCalibrationOneOneCorrected_holds`, `correctedHomeomorph`, `correctedHomeomorph_outer`
(`/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_edge_calibration`); `ArbitraryFinite.finitePair`, `finitePair_outer`; `ArbitraryTree.cap_trace`, `node_trace`;
`PlacementSuppliersR3` (the calibration record for all signs and counts); and the accepted topological adapters of
`/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_corrected_presentation` (`correctedUnionTarget_holds`, `rootMarkTarget_holds`). Geometric framing, terminal
coverage and the raw comparison are NOT part of this task.

## Deliverables
1. `PLAN.md` (the exact statement, the induction over prefixes, the gluing lemma used at each step).
2. `PrefixComparisonTarget.lean` frozen (official compile, sha256 in `TARGET_FREEZE.sha256`) BEFORE the proof; then the proof in modules each
   officially compiled before the next; `HANDOFF.md` after each.
3. Throwing audit (exact types; owned constants safe and std3; explicit constant-closure walk of every root, throwing on unknown
   constants), `REPORT.md`, `HANDOFF.md`. Do not end before the audit passes unless a strike rule applies or you state a concrete
   obstruction (a block or root equation that is false, with the reason).
Final message: status, official exit codes, `HANDOFF.md` path.
