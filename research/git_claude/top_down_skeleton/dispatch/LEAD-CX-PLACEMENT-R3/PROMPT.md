# LEAD-CX-PLACEMENT-R3 (lead: Claude, 2026-11-13): revision 3 of the Theorem 5.1 placement contract — you are the author now

You proved the edge calibration on the corrected carrier (`lead_edge_calibration`) and you reviewed placement revision
2 (`/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_review_placement_r2/REVIEW.md`: package MAJOR with M1 corrected-vs-raw, M2 retained
smooth structure not linked to the finite realization, M3 collar boundary admissibility). You now AUTHOR revision 3;
the author of revisions 1–2 will review it.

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
Scope: `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_placement_contract_r3` (environment imports `PlacementProjectionR2`,
`EdgeCalibrationCorrected`, `BlockSpineInstances`; run 001 exit 0). Revisions 1–2 stay byte-identical (read-only).

## Lead decisions (binding for this revision)
1. **Carrier: CORRECTED.** The source contract of Theorem 5.1 is stated on the corrected carrier, where the zero-framing
   calibration is proved in all four sign cases (`edgeCalibrationOneOneCorrected_holds`). The raw carrier is NOT used by the
   source contract. Wherever a consumer is stated on the raw carrier (find them: `CoreCassonTarget.CandidateCassonSpace`
   is built from the raw limit; `raw_attachment_on_corrected_mark` is the known discrepancy), freeze a separate, explicit
   comparison obligation (`RawCorrectedComparison` or a weaker statement that is exactly what that consumer needs) and list
   its consumers. Do not prove or assume the raw calibration.
2. **M2:** the retained smooth structure must be tied to the finite-stage realization by equations (the retained charts
   restrict to / agree with the certified finite-stage charts on overlaps). No independent choice of retained atlases.
3. **M3:** restrict the collar to an admissible class that includes the no-extra-boundary-contact condition your review
   compiled (`lift_boundary_condition`); the existence of an admissible collar is a separate frozen statement, not a field.

## Deliverables (in order; stop after 5)
1. `SPEC.md`: M1–M3 and F4–F6 dispositions with file/line; the old → new field ledger; the list of raw-side consumers.
2. Frozen statement modules (official compile, sha256 in `TARGET_FREEZE.sha256`): the revised geometry, source target,
   adapters and combined target; the raw/corrected comparison obligation(s).
3. Proved: the conditional projection to `OpenCassonPlacement` re-stated for revision 3; `blockSpine` and the corrected
   calibration instantiated into the revised record wherever they fit (compile it); a non-vacuity check that the
   repaired fields are not satisfied by your revision-2 counterexamples.
4. `DECOMPOSITION_R3.md`: the eight rows of Theorem 5.1 against revision 3 (what changed for each, what can start now).
5. Throwing audit, `REPORT.md`, `HANDOFF.md` (status, hashes, three points for the reviewer).
Final message: status, official exit codes, `HANDOFF.md` path.
