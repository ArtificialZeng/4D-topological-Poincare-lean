# REVIEW_NOTE — Independent Review Checklist to Accept R4 Replacing R3

To accept Revision 4 (`Poincare4D.PlacementContractR4`, scope `lead_retained_geometry_r4_agy`) as the replacement for frozen Revision 3 (`PlacementContractR3`), check the following six items:

1. **Exact R3 → R4 contract diff (`source/RGAStatements.lean`, `STATEMENT_FREEZE.sha256`):**
   - Verify `shasum -a 256 -c STATEMENT_FREEZE.sha256` passes and no R3 file was edited.
   - Diff `RetainedGeometryR4` against `PlacementGeometryR3.lean:95-116`: ONLY `regular_eq` changed (intrinsic half-space locus → `(D.q '' D.limitSet)ᶜ`); all other 16 fields are verbatim.
   - Diff `SourcePlacementR4`, `sourceTheorem51TargetR4`, `CollarLiftR4`, `collarLiftTargetR4`, `ControlledSBPlacementR4`, `controlledSBPlacementTargetR4` against `ControlledSBPlacementTargetR3.lean:11-74`: verbatim modulo `RetainedGeometryR4`.

2. **Consumer invariance (`RGAConsumers.md`, `source/RGASanity.lean`):**
   - Independently grep `integration/research` to verify zero downstream consumers read `RetainedGeometry.regular*` or `SourcePlacement.smooth_regular`.
   - Verify `isOpen_offLimit_general` and `retained_subset_offLimit_general` hold for arbitrary `D : SBDefiningData T`, `RetainedGeometryR4.regular_subset_intrinsic` holds unconditionally, and all R3 projection/sanity theorems (`closedEmbedding`, `retained_not_compact`, `retained_interior`, `root_not_stage_frontier`, `toPlacement`, `projection_root`) survive verbatim.

3. **T2 closure and the `actualSBDefiningData` vs `ActualStableStage.definingData` distinction (`source/RGAActualRetained.lean`, `RGACertifiedCompat.lean`, `RGACertifiedReduction.lean`):**
   - Verify `retainedGeometryR4_explicit` proves `Nonempty (RetainedGeometryR4 (ActualStableStage.definingData T hT))` with NO hypotheses beyond `T` and `hT : NoTerminalVertices T`.
   - Confirm why literal `ActualSBDefining.actualSBDefiningData T hT` uses per-stage `Classical.choice` (`certifiedSmoothStage`) so cross-stage compatibility is not derivable from `Nonempty (SmoothStage T n)` alone, and verify `retainedGeometryR4_actual_of_stageCompat` reduces it cleanly to the frozen predicate `ActualCertifiedStageCompat T hT`.

4. **T3 adapters and the DEFECT #9 obstruction (`source/RGAAdapters.lean`, `source/RGAConsumerExamples.lean`):**
   - Verify `r3ToR1SBDefiningData` preserves `K`, `Retained`, `positiveFrontier`, `closedAttaching`, `openAttaching` by `rfl`, supplies `SpineData T` unconditionally via `FiniteSpinesAssembly.allNodeSpines`, and names every remaining R1 field (`RawSBDataBridge`).
   - Verify `r4ToR2SourcePlacement` exposes that mapping backward into frozen R2 `SourcePlacement` **re-introduces DEFECT #7** (`IntrinsicRegularMatchesOffLimit`) plus raw stage comparisons; confirm the four real consumer theorems (`beta_geometry_iff_interiorConditions_r3`, `beta_recognition_of_compact_core_r3`, `jointAssociation_beta_common_instantiation_r4`, `sourcePlacementR4_retainedStage_openEmbedding_r2`) elaborate cleanly through the adapters.
   - Lead decision check: adopt R4 directly in Row 10 consumers (`ActualBetaDecomposition`, `JointAssociationTarget`, `JointMeetingTarget`) rather than trying to inhabit the legacy R1/R2 bridge records.

5. **Soundness, axioms, and receipts (`source/RGAAudit.lean`, `build/*.json`):**
   - Confirm every module is ≤ 300 lines, has an official `exit_code = 0` receipt under the 240 s / 8 GiB / 8M heartbeat guard, and `RGAAudit` passes with zero warnings, exact types, zero forbidden declarations, and transitive closure axioms strictly `{propext, Classical.choice, Quot.sound}`.
   - Confirm `sourceTheorem51TargetR4`, `controlledSBPlacementTargetR4`, `ActualCertifiedStageCompat`, `IntrinsicRegularMatchesOffLimit`, and `poincare_4d_topological` remain explicitly OPEN.
