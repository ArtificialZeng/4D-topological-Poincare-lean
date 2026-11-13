# LEAD-CX-FINITE-SPINES (lead: Claude, 2026-11-13): row 2 of Theorem 5.1 — topological finite and all-node spines

You proved `blockSpine s : PlacementContract.BlockSpine s` for every finite sign family (`lead_block_spine`, accepted by
the lead's gate). The independent review of placement revision 2 (`/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_review_placement_r2/REVIEW.md`,
section 4, row 2) says the next step can start NOW: "topological finite/all-node spine assembly: use the accepted
cylinder and turn each actual generator circle into the positive-boundary subtype, then use the existing
connecting/lowerSpine definitions". This is that task. Only the TOPOLOGICAL assembly; the smooth/rounded source
realization is a separate later task: do not attempt it.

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
Scope: `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_finite_spines` (environment imports `PlacementProjectionR2`,
`BlockSpineInstances`; run 001 exit 0).

## Inputs to consume (names from the review; confirm with `#check` first)
`BlockSpineInstances.blockSpine`; revision 2 `FiniteSpines`, `connecting`, `lowerSpine` (`/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_placement_contract_r2/source/PlacementGeometryR2.lean`);
revision 1 `generatorCircle`, `blockIn` (`…/lead_placement_contract/source/PlacementGeometry.lean`);
`FiniteKinkGeneratorTubes.tube_mem_boundary` and the protected tube's separation from the retained negative collar;
`BlockSpineConstruction.positive_eq_model`, `corner_eq` (your own modules).

## Deliverables (in order)
1. `PLAN.md`: which frozen field(s) of revision 2 this assembly supplies (exact names, e.g. a part of
   `FiniteSpines` / `compatibleStageTarget`), and if no frozen Prop states exactly the topological part, the precise
   statement you will freeze for it (it must be implied by, or a field of, the frozen revision-2 record; say which).
   Note: revision 3 of the contract is being written in parallel (`/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_placement_contract_r3`,
   read-only); state your result on revision 2 types and say in `PLAN.md` which of its fields you expect to carry over.
2. If you freeze a statement: `FiniteSpinesTarget.lean`, official compile, sha256 in `TARGET_FREEZE.sha256`, BEFORE its proof.
3. The proof, in modules each officially compiled before the next; for every finite sign family and for every node of an
   arbitrary finite stage (the all-node version), same witnesses as `blockSpine`.
4. Throwing audit (exact type of each delivered theorem against its frozen Prop, owned constants safe and std3,
   consumption of `blockSpine`), `REPORT.md`, `HANDOFF.md`.
Do not end the run before the audit passes unless a strike rule applies or you can state a concrete obstruction (a
field that is false for the actual blocks, with the reason). Final message: status, exit codes, `HANDOFF.md` path.
