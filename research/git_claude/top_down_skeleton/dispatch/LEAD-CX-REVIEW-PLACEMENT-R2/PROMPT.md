# LEAD-CX-REVIEW-PLACEMENT-R2 (lead: Claude, 2026-11-13): independent review of placement contract revision 2

You reviewed revision 1 of the Theorem 5.1 placement contract (your `REVIEW.md` in
`/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_review_placement_collar`: BLOCKER F1, MAJOR F2, F3, smaller F4–F6). Its author
wrote revision 2. You are the INDEPENDENT REVIEWER again. Do not edit the reviewed files; do not prove their targets.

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
Scope (scratch and report only): `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_review_placement_r2` (its environment imports
`PlacementProjectionR2`, `PlacementSanityR2`, `Theorem51DecompositionR2`, `BlockSpineInstances`).

## Reviewed package
`/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_placement_contract_r2`: `SPEC.md`, `DECOMPOSITION.md`, `HANDOFF.md`, `REPORT.md`,
`source/PlacementGeometryR2.lean`, `ControlledSBPlacementTargetR2.lean`, `Theorem51DecompositionR2.lean`,
`PlacementProjectionR2.lean`, `PlacementSanityR2.lean`. Check `TARGET_FREEZE.sha256` first and again at the end.
Since revision 2 was written, `blockSpine s : PlacementContract.BlockSpine s` was proved for every finite sign family
(`/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_block_spine`, accepted by the lead), and the edge calibration was settled on the
CORRECTED carrier only (`/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_edge_calibration/HANDOFF.md`; raw calibration open).

## Questions (mark every claim COMPILED in your scratch, or ARGUED)
1. For each of F1–F6 of your revision-1 review: FIXED / PARTLY / OPEN, with file and line. Re-run your revision-1
   counterexample of F1 (relatively open attaching collar in an ambient with boundary) against revision 2: it must
   now fail; compile the attempt.
2. New defects of revision 2: fields that are conclusions in disguise, too strong for Freedman's construction
   (smoothness, strict nesting, framing equalities), or too weak to feed `OpenCassonPlacement` and the collar endpoint.
   Try a trivial instance of the source record (empty or degenerate tower, identity maps); compile the attempt.
3. Does `blockSpine` supply exactly the `blockSpineTarget` field the package lists (compile the instantiation)?
   Does the corrected-carrier calibration fit the package, or does the package require the raw one?
4. `DECOMPOSITION.md`: for its eight rows give, in order, which can start NOW (inputs exist, statement can be frozen),
   with a size class and the existing declarations to consume. This becomes the plan of ledger row 8.
5. Verdict per frozen statement (PASS / PASS_WITH_SCOPE / MAJOR / BLOCKER) and per package.
Deliver `REVIEW.md` (verdicts, findings by severity with file and line and a concrete fix, the table of item 4, scratch
files with sha256 and exit codes). Final message: the verdict table and the path of `REVIEW.md`.
