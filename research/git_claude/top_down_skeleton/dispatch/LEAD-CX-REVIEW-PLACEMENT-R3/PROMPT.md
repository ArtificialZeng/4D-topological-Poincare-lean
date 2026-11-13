# LEAD-CX-REVIEW-PLACEMENT-R3 (lead: Claude, 2026-11-13): independent review of placement contract revision 3

You wrote the threading contract and the collar endpoint, which CONSUME this contract (`OpenCassonPlacement`,
`RelativeOpenStandard`, `CommonQuotientTarget`). You did not write revisions 1–3 of the placement contract. You are the
INDEPENDENT REVIEWER now. Do not edit the reviewed files and do not prove their targets.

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
Scope (scratch and report only): `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_review_placement_r3` (environment imports
`PlacementProjectionR3`, `PlacementSuppliersR3`, `RawComparisonTargetR3`, `FiniteSpinesInstances`; run 001 exit 0).

## Reviewed
`/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_placement_contract_r3` (`SPEC.md`, `DECOMPOSITION_R3.md`, `HANDOFF.md`, the four frozen statement
modules, `PlacementSuppliersR3`, `PlacementProjectionR3`, `PlacementSanityR3`; check `TARGET_FREEZE.sha256` first and at the end), against
the revision-2 review `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_review_placement_r2/REVIEW.md` (M1–M3, F4–F6), the lead's decision that the source
contract lives on the CORRECTED carrier (zero-framing calibration proved there), Freedman 1982 Theorem 5.1 (p. 393; source
`/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/sources/freedman1982.txt`) and your own consumers.

## Questions (mark every claim COMPILED or ARGUED)
1. M1–M3, F4–F6: FIXED / PARTLY / OPEN, with file and line; re-run the revision-2 review's witnesses against revision 3.
2. Is the corrected carrier a faithful model of the Casson handle for §10's use? Which consumers still need the raw carrier
   (`RawStageComparison`, `RawCassonComparison`), and is each of these comparison statements true and minimal?
3. The proved suppliers: does `PlacementSuppliersR3` really supply the corrected calibration record for all parent signs and
   child counts, and `blockSpine` at every visible block, without assumptions? Also check that the finite-spine theorems of
   `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_finite_spines` (frozen by their author on revision-2 types) carry over to revision 3:
   compile the instantiation or name the field that does not match.
4. Do your consumers still type-check against revision 3 (compile `OpenCassonPlacement` / collar endpoint instantiations)?
5. Verdicts (PASS / PASS_WITH_SCOPE / MAJOR / BLOCKER) per frozen statement and package; from `DECOMPOSITION_R3.md`, the rows
   that can start now, in order, with size classes.
Every gate you compile must also walk the constant closure of its roots and throw on unknown constants (`collectAxioms`
alone skips them). Deliver `REVIEW.md`. Final message: the verdict table and the path of `REVIEW.md`.
