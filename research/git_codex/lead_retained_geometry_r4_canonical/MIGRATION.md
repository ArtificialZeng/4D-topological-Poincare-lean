# Retained-Geometry R4 & Row 10 Consumer Migration (`RGC`)

Canonical freeze: `RGXStatements.lean` (imported unchanged, `STATEMENT_FREEZE.sha256` `cd95fc53…`).
Canonical defining data: `ActualStableStage.definingData T hT` with unconditional `RGXActual.retainedGeometryR4_explicit`.
Frozen consumer migration: `source/RGCConsumers.lean` (`CONSUMERS_FREEZE.sha256` `feb8155b…`).

## 1. Old → New Declaration Table

| Old declaration (R1/R2/R3/RGA) | New canonical R4 declaration (`RGC*` / `RGX*`) | Module |
| --- | --- | --- |
| `PlacementContractR3.{RetainedGeometry,SourcePlacement,sourceTheorem51TargetR3,CollarLift,collarLiftTarget,ControlledSBPlacement,controlledSBPlacementTargetR3}` | `PlacementContractR4.{RetainedGeometryR4,SourcePlacementR4,sourceTheorem51TargetR4,CollarLiftR4,collarLiftTargetR4,ControlledSBPlacementR4,controlledSBPlacementTargetR4}` | `RGXStatements` |
| `RGAActualRetained.exists_actualSBDefiningData_with_retainedGeometryR4` | `PlacementContractR4.exists_actualSBDefiningData_with_retainedGeometryR4` | `RGCPort` |
| `RGASanity.RetainedGeometryR4.{nonempty_regular,regular_subset_intrinsic}` | `PlacementContractR4.RetainedGeometryR4.{nonempty_regular,regular_subset_intrinsic}` | `RGCPort` |
| `RGAAdapters.{RawTowerComparison,RawSBDataBridge,r3ToR1SBDefiningData,r3ToR1_K_eq,r3ToR1_retained_eq,r3ToR1_positiveFrontier_eq,r3ToR1_closedAttaching_eq,r3ToR1_openAttaching_eq}` | `PlacementContractR4.*` (lean pullback R3→R1 adapter; no R2/intrinsic detour) | `RGCPort` |
| `RGAConsumerExamples.{beta_geometry_iff_interiorConditions_r3,beta_recognition_of_compact_core_r3}` | `PlacementContractR4.{beta_geometry_iff_interiorConditions_r3,beta_recognition_of_compact_core_r3}` | `RGCPort` |
| `RGACertifiedCompat.certOffChart_compat` | `PlacementContractR4.certOffChart_compat` (+ converse `actualCertifiedStageCompat_iff_certifiedOffLimitCompatibility`, `retainedGeometryR4_actual_of_stageCompat`) | `RGCCertifiedCompat` |
| `ActualBetaDesign.BetaPresentation` (l. 20) + 19 derived defs (`openDesign`…`sphereQ`) | `ActualBetaDesignR4.BetaPresentationR4` + identical 19 derived defs | `RGCConsumers` |
| `ActualBetaDesign.{betaCollarSeparationTarget,realizedBetaMap,actualBetaRecognitionTarget,betaSphereMap,betaSphereControlTarget,actualBetaDesignIdentificationTarget,betaOnPlacement,actualBetaToCommonQuotientTarget}` | `ActualBetaDesignR4.*R4` | `RGCConsumers` |
| `ActualBetaDesign.BetaPresentation.{quotient_q,q_eq_iff,singleton_off_support,q_eq_iff_of_mem_support,compact_frontier_singleton,sphere_infty_singleton}` | `ActualBetaDesignR4.BetaPresentationR4.*` (all 6 re-proved) | `RGCConsumerTheorems` |
| `JointAssociation.{finiteInK,GeometricAssociation,geometricAssociationProducerTarget,gapFor,Meeting,BranchBinding,jointAssociationMeetingProducerTarget}` | `JointAssociationR4.{finiteInKR4,GeometricAssociationR4,geometricAssociationProducerTargetR4,gapForR4,MeetingR4,BranchBindingR4,jointAssociationMeetingProducerTargetR4}` | `RGCConsumers` |
| `JointAssociation.{Word,startDepth,OrderedAssociation,branchWord,eventuallyTrue,CantorLE,DiskIndex,HoleIndex,modelDisk,modelHole,designSubset,cantorHeight,frontierSlice}` & `JointAssociationSanity.*` | Reused directly (independent of R1/R2/R3/R4) | `JointAssociation*` |
| `JointAssociation.{alpha_instantiation,descent_unique,selected_descent,beta_design_instantiation}` & `Meeting.ConsumerBinding.{qAlpha,protected_consumer,collar_commutes,beta_common_instantiation}` | `JointAssociationR4.{alpha_instantiation_r4,descent_unique_r4,selected_descent_r4,beta_design_instantiation_r4}` & `MeetingR4.ConsumerBinding.*` (+ `controlledSBPlacementR4_beta_common_of_meeting`) | `RGCConsumerTheorems` |
| `PlacementContractR2.SourcePlacement.{retainedStageMap,retained_range_eq_interior,retainedStage_openEmbedding}` | `PlacementContractR4.SourcePlacementR4.*` (no intrinsic equality) | `RGCConsumerTheorems` |
| `BetaInterior.{BetaInteriorGeometry,geometry_iff_interiorConditions,…}`, `BetaSphereBridge.beta_recognition_of_compact_core`, `BetaLocalization.actualBetaRecognition_of_layers` | `ActualBetaDesignR4.{BetaInteriorGeometryR4,geometry_iff_interiorConditions_r4,beta_recognition_of_compact_core_r4,actualBetaRecognition_of_layers_r4}` (direct R4, no R1 adapter) | `RGCBetaDirect` |

## 2. What Remains on R1/R2 and Why (Intrinsic-Equality Audit)

- **Zero** declarations or theorems in `lead_beta_design` or `lead_joint_association` genuinely require the R2/R3 intrinsic equality (`OffLimitIsIntrinsic`).
- **Genuinely needs intrinsic equality (NOT ported; stopped detour):** `PlacementContract.SBRetainedGeometry`, `PlacementContractR2.{RetainedGeometry,SourcePlacement}`, `Theorem51DecompositionR2`, `ControlledSBPlacementTargetR2`, and `RGXAdapters.SourcePlacementR4.toR2` — solely because R2's frozen `regular_eq` equates `regular` with the intrinsic half-space locus of `D.K`.
- **Remains on R1 (no intrinsic equality; optional port):** `lead_beta_capped_layers` (`CappedLayersTarget`, `BetaCutCappedLayersProof.cappedLayers_holds`) still takes R1 `ActualBetaDesign.BetaPresentation`; it uses only quotient/sphere topology and can be ported directly onto `BetaPresentationR4` (as in `RGCBetaDirect`) or invoked via `RGCPort.r3ToR1SBDefiningData`.
- **Remains on raw `Stage Q 5` (top-level threading interface):** `ThreadingContract.{FramedTower,OpenCassonPlacement}` and `CollarEndpoint.CommonQuotientInput` take raw `FiniteBranchingPlumbingTower.Stage Q 5`; `RGXSanity.ControlledSBPlacementR4.toPlacement` bridges from corrected `PlacementContractR3.Stage Q 5` via `PlacementContractR3.RawStageComparison Q`.

## 3. Exact Next Statements for Row 10 on R4

1. **Actual β/α geometric association & meeting on R4 (no R2/intrinsic equality):**
   - `JointAssociationR4.geometricAssociationProducerTargetR4`: for canonical `P : SourcePlacementR4 G`, produce `O : OrderedAssociation P.tree` and `GeometricAssociationR4 O P.defining` (using `ActualStableStage.definingData` on branches and `SourcePlacementR4` siblings).
   - `JointAssociationR4.jointAssociationMeetingProducerTargetR4`: for `source : SourcePlacementR4 G`, `P : OpenCassonPlacement F X`, `model : X ≃ₜ source.defining.Retained`, produce `O`, `G : GeometricAssociationR4 O source.defining`, `Y`, `M : MeetingR4 O source.defining Y`, `BranchBindingR4 G M`, `M.ConsumerBinding P model`, `M.upperDiagonalControlTarget`, and `M.recognitionTarget`.
2. **Corrected-to-raw stage-5 bridge for `ControlledSBPlacementR4.toPlacement`:**
   - `PlacementContractR3.rawStageComparisonTarget`: `∀ Q : LevelTree, Nonempty (RawStageComparison Q)` (`Stage Q 5 ≃ₜ FiniteBranchingPlumbingTower.Stage Q 5` respecting `rootMark Q 5 ↦ Consumers.rootAttaching Q 5`), plus `FrameAgreement F B C`, feeding `P.toPlacement B hf` with `model = Homeomorph.refl _` into `controlledSBPlacementR4_beta_common_of_meeting` to discharge `actualBetaToCommonQuotientTargetR4`.
3. **Upstream Row 8 supplier feeding (1)–(2):** `PlacementContractR4.sourceTheorem51TargetR4` and `controlledSBPlacementTargetR4` built over `ActualStableStage.definingData` + `RGXActual.retainedGeometryR4_explicit`.
