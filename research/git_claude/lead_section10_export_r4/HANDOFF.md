# HANDOFF — LEAD-CL-S10-EXPORT-R4

The original theorem `poincare_4d_topological` is INCOMPLETE. Statements, one conditional theorem, sanity.

## Status per deliverable
1. Old-export obstruction — DONE as a CONDITIONAL compiled transfer (`old_export_corner_germ_false`). The step from
   a bare old record to a `CornerGerm` is argued, not compiled; exact gap in `REPORT.md` §1.
2. `S10R4ExportTarget.lean` — DONE and frozen (`TARGET_FREEZE.sha256`). Sanity instance and one compiled refutation
   in `S10R4ExportSanity.lean`; expected-failure probe run 011.
3. `PLAN.md`, `REPORT.md` — DONE.
4. Throwing audit `S10R4Audit.lean` — DONE.

## Official receipts (all exit 0)
`build/S10R4OldExportObstruction-001.json`, `S10R4ExportTarget-001.json`, `S10R4Export-001.json`,
`S10R4ExportSanity-001.json`, `S10R4Audit-001.json`. Failed official builds: 0.

## Open, do not read as proved
`chunkExportTarget`, `chunkProvenanceTarget`, `emptySideTarget`, `classToTailTarget`,
`ExchangedBoundaryIdentificationTargetR4`, `H2ExportTargetR4`. `PresentationExportR4` and `BlueprintR4` have no instance.

## For a successor
- The new export types are in `Type 1`.
- `in_tail`, `slab_faces` and the subspace in `classToTailTarget` are unverified readings of the source.
- All §10 records indexed by `BlueprintR3` need re-indexing by `BlueprintR4`; list in `PLAN.md` §4.
- `FILES.sha256` lists every file of the scope except itself, `environment/` and `dev/probe/run.py`.
