# LEAD-R16-AGY-RETAINED-MIGRATE Handoff

Scope: `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/lead_retained_geometry_r4_canonical` (prefix `RGC`).
Canonical R4 freeze imported unchanged (not copied/edited): `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_retained_geometry_r4_cx/source/RGXStatements.lean` (`STATEMENT_FREEZE.sha256` `cd95fc536c316fd184e44848785ef523de903b6ce4d2218788b49231ea95ff2b`).
Canonical defining data: `ActualStableStage.definingData T hT` with unconditional `RGXActual.retainedGeometryR4_explicit`.
Frozen R4 consumer statements: `source/RGCConsumers.lean` (`CONSUMERS_FREEZE.sha256` `feb8155bc59a413b6d2fda9f696f599aa7ba8eccefbbf9930672d30a023ae66c`).

## Target Summary

- **T1 (Canonical R4 ports from RGA onto `RGXStatements`):** DONE.
  - `source/RGCPort.lean` (226 lines): `exists_actualSBDefiningData_with_retainedGeometryR4` (reusing `RGXActual.retainedGeometryR4_explicit`), `RetainedGeometryR4.nonempty_regular`, `RetainedGeometryR4.regular_subset_intrinsic`, lean R3→R1 pullback adapter (`RawTowerComparison`, `RawSBDataBridge`, `r3ToR1SBDefiningData`, `r3ToR1_K_eq`, `r3ToR1_retained_eq`, `r3ToR1_positiveFrontier_eq`, `r3ToR1_closedAttaching_eq`, `r3ToR1_openAttaching_eq`), and R1 beta client instantiations `beta_geometry_iff_interiorConditions_r3`, `beta_recognition_of_compact_core_r3`. No R2/intrinsic-equality adapter.
  - `source/RGCCertifiedCompat.lean` (260 lines): `StageMapOffLimitLocalDiffeo`, `ActualCertifiedStageCompat` (outside freeze), `certOffChart_compat` onto canonical `RGXActual.certifiedOffLimitChart`, converse `certifiedOffLimitCompatibility_to_stageCompat`, equivalence `actualCertifiedStageCompat_iff_certifiedOffLimitCompatibility`, and `retainedGeometryR4_actual_of_stageCompat`.
- **T2 (Row 10 consumer migration to canonical R4):** DONE.
  - `source/RGCConsumers.lean` (297 lines, frozen): migrates `ActualBetaDecomposition.lean` (l. 20) + `ActualBetaRecognitionTarget.lean` + `ActualBetaCommonQuotientTarget.lean` (`ActualBetaDesignR4.BetaPresentationR4`, all 19 derived defs, all 8 beta targets), `JointAssociationTarget.lean` (l. 62, 68–116: `JointAssociationR4.{finiteInKR4, GeometricAssociationR4, geometricAssociationProducerTargetR4}`), and `JointMeetingTarget.lean` (l. 22–120: `JointAssociationR4.{gapForR4, MeetingR4, BranchBindingR4, jointAssociationMeetingProducerTargetR4}`) directly to canonical R3/R4 types (`SBDefiningData`, `GeometricTower`, `SourcePlacementR4`, `PlacementContractR3.Stage`, `rootMark`).
  - `source/RGCConsumerTheorems.lean` (191 lines): re-proves all 6 theorems of `ActualBetaDecomposition.lean`, all 1 def + 7 theorems of `JointMeetingChecks.lean`, direct R4 `SourcePlacementR4.{retainedStageMap, retained_range_eq_interior, retainedStage_openEmbedding}` (zero intrinsic equality), and `controlledSBPlacementR4_beta_common_of_meeting`.
  - `source/RGCBetaDirect.lean` (188 lines): direct R4 ports `BetaInteriorGeometryR4`, `geometry_iff_interiorConditions_r4`, `beta_recognition_of_compact_core_r4`, and `actualBetaRecognition_of_layers_r4` (no R1 adapter needed).
  - Intrinsic-equality finding: **zero** declarations or theorems in `lead_beta_design` or `lead_joint_association` genuinely require `OffLimitIsIntrinsic` (only legacy R1/R2 `RetainedGeometry`/`SourcePlacement` and `RGXAdapters.SourcePlacementR4.toR2` do; those are stopped and not ported).
- **T3 (Compiled non-vacuity on explicit-atlas actual data):** DONE.
  - `source/RGCFlatDiskHelpers.lean` (166 lines) & `source/RGCActualBetaWitness.lean` (300 lines): constructs explicit non-degenerate `actualBetaPresentationR4 T hT : BetaPresentationR4 (ActualStableStage.definingData T hT)` for every nonterminal `T` with embedded open collar matching `D.openAttaching`, infinitely many pairwise disjoint flat 2-disks, and nonempty `Unexplored`, `support`, and `Interior` (`design ≠ Set.univ`).
  - `source/RGCNonVacuity.lean` (204 lines): instantiates every migrated consumer statement and theorem on `ActualStableStage.definingData T hT`, `RGXActual.retainedGeometryR4_explicit hT`, `actualGeometricTower5 Q hQ`, `actualBetaPresentationR4 T hT`, and concrete `JointAssociation.unary` + `JointAssociation.unaryOrdered` (`unary_explicit_data_nonempty`, `explicit_retained_and_beta`, `explicit_finiteInKR4_embedding`, `explicit_finiteInKR4_mem_regular`, `unary_meeting_design_instantiation`, `explicit_row10_beta_common_of_meeting`, `unary_retained_regular_sanity`).
- **T4 (`MIGRATION.md`):** DONE (40 lines ≤ 60 lines). Full old → new mapping, intrinsic-equality / R1-R2 status, and exact next Row 10 targets on R4 (`geometricAssociationProducerTargetR4`, `jointAssociationMeetingProducerTargetR4`, `PlacementContractR3.rawStageComparisonTarget`).

## Official Evidence & Audit

All 9 modules built officially in pinned Lean 4.35.0 on attempt `-001` with exit 0, zero watchdog kills, ≤ 300 lines each, and verified source/olean digests:
- `build/RGCPort-001.json` (226 lines, exit 0)
- `build/RGCCertifiedCompat-001.json` (260 lines, exit 0)
- `build/RGCConsumers-001.json` (297 lines, exit 0, frozen `CONSUMERS_FREEZE.sha256` `feb8155b…`)
- `build/RGCConsumerTheorems-001.json` (191 lines, exit 0)
- `build/RGCBetaDirect-001.json` (188 lines, exit 0)
- `build/RGCFlatDiskHelpers-001.json` (166 lines, exit 0)
- `build/RGCActualBetaWitness-001.json` (300 lines, exit 0)
- `build/RGCNonVacuity-001.json` (204 lines, exit 0)
- `build/RGCAudit-001.json` (206 lines, exit 0): verified Lean `4.35.0`, `CONSUMERS_FREEZE.sha256`, canonical `RGXStatements` freeze & declaration origins, 20 exact types, 8 owned modules (`owned=433`), and full closure (`closure=88397`, `axioms=[Quot.sound, Classical.choice, propext]`).

## Open Mathematical Targets & Lead Notes

- Open Row 10 targets on R4: `JointAssociationR4.geometricAssociationProducerTargetR4`, `JointAssociationR4.jointAssociationMeetingProducerTargetR4`, and `PlacementContractR3.rawStageComparisonTarget` (plus `FrameAgreement`) feeding `controlledSBPlacementR4_beta_common_of_meeting`.
- Optional cleanup for lead: port `lead_beta_capped_layers` (`CappedLayersTarget`, `BetaCutCappedLayersProof`) from R1 `BetaPresentation` onto `ActualBetaDesignR4.BetaPresentationR4` (zero intrinsic equality, same pattern as `RGCBetaDirect`), which retires the last R1 beta dependency.
- Full 4D topological Poincaré theorem `poincare_4d_topological` remains UNPROVED.
