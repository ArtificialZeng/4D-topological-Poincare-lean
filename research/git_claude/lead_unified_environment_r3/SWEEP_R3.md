# SWEEP_R3 — accepted roots under unified_r3

Source: every `ACCEPT` / `EXPECT_OK` / `ROOT_OK` line of `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/lead_accept/*/build/*.log`. One probe per log (its source snapshot imports + unchanged `walk.lean` + `checkRoots`), environment `environment/unified_r3.json`, runner `dev/probe/run.py`. A log is swept iff all its imports are modules of unified_r3. Raw data: `build/sweep_r3/results.json`; script `sweep_r3.py`; this file by `report_sweep_r3.py`.

**Totals:** 143 (log, root) entries (125 distinct roots). Swept 106 entries (91 distinct roots): **PASS 106 (91 distinct), FAIL 0**. Not resolvable in unified_r3: 37 entries (34 distinct roots). Unknown constants reached by any swept root: none.

## Swept roots

| Log | Tag | Root | Status | Constants | Unknown | Probe run |
|---|---|---|---|---|---|---|
| AcceptActualAlphaProofs-001 | ACCEPT | `Poincare4D.ActualAlphaDesign.treePathDesignOf_holds` | PASS | 24544 | — | 001-SweepR3_AcceptActualAlphaProofs_001 |
| AcceptActualAlphaProofs-001 | ACCEPT | `Poincare4D.ActualAlphaDesign.actualAlphaDesignQuotient_holds` | PASS | 39487 | — | 001-SweepR3_AcceptActualAlphaProofs_001 |
| AcceptActualAlphaProofs-001 | ACCEPT | `Poincare4D.ActualAlphaDesign.actualAlphaRecognition_holds` | PASS | 39427 | — | 001-SweepR3_AcceptActualAlphaProofs_001 |
| AcceptAmbientManifold-001 | ACCEPT | `Poincare4D.IdealHandleModel.ambientManifold_holds` | PASS | 18662 | — | 001-SweepR3_AcceptAmbientManifold_001 |
| AcceptAnnularMajorant-001 | ACCEPT | `Poincare4D.IdealHandleModel.annularMajorant_holds` | PASS | 36225 | — | 001-SweepR3_AcceptAnnularMajorant_001 |
| AcceptBetaCappedLayers-001 | ACCEPT | `Poincare4D.BetaCappedLayers.cappedLayers_holds` | PASS | 45673 | — | 001-SweepR3_AcceptBetaCappedLayers_001 |
| AcceptBetaCappedLayers-001 | ACCEPT | `Poincare4D.BetaCappedLayers.actualBetaRecognitionFromControl_holds` | PASS | 45706 | — | 001-SweepR3_AcceptBetaCappedLayers_001 |
| AcceptBetaCappedLayers-002 | ACCEPT | `Poincare4D.BetaCappedLayers.cappedLayers_holds` | PASS | 45673 | — | 001-SweepR3_AcceptBetaCappedLayers_002 |
| AcceptBetaCappedLayers-002 | ACCEPT | `Poincare4D.BetaCappedLayers.actualBetaRecognitionFromControl_holds` | PASS | 45706 | — | 001-SweepR3_AcceptBetaCappedLayers_002 |
| AcceptBetaInterior-001 | ROOT_OK | `Poincare4D.BetaInterior.interior_surjective` | PASS | 42625 | — | 001-SweepR3_AcceptBetaInterior_001 |
| AcceptBetaInterior-001 | ROOT_OK | `Poincare4D.BetaInterior.interior_open_source` | PASS | 42624 | — | 001-SweepR3_AcceptBetaInterior_001 |
| AcceptBetaInterior-001 | ROOT_OK | `Poincare4D.BetaInterior.interiorConditions_of_geometry` | PASS | 42661 | — | 001-SweepR3_AcceptBetaInterior_001 |
| AcceptBetaInterior-001 | ROOT_OK | `Poincare4D.BetaInterior.geometry_iff_interiorConditions` | PASS | 42665 | — | 001-SweepR3_AcceptBetaInterior_001 |
| AcceptBetaInterior-001 | ROOT_OK | `Poincare4D.BetaInterior.geometry_of_support_separation` | PASS | 42627 | — | 001-SweepR3_AcceptBetaInterior_001 |
| AcceptBetaLocalization-001 | ACCEPT | `Poincare4D.BetaLocalization.betaLocalization_holds` | PASS | 38840 | — | 001-SweepR3_AcceptBetaLocalization_001 |
| AcceptBetaSphereBridge-002 | ACCEPT | `Poincare4D.BetaSphereBridge.compactCoreBridge_holds` | PASS | 13310 | — | 001-SweepR3_AcceptBetaSphereBridge_002 |
| AcceptBetaSphereBridge-002 | ACCEPT | `Poincare4D.BetaSphereBridge.sphereUniform_holds` | PASS | 38545 | — | 001-SweepR3_AcceptBetaSphereBridge_002 |
| AcceptBlockSpine-003 | ACCEPT | `Poincare4D.BlockSpineInstances.blockSpine` | PASS | 39517 | — | 001-SweepR3_AcceptBlockSpine_003 |
| AcceptBlockSpine-003 | ACCEPT | `Poincare4D.BlockSpineInstances.blockSpineZero` | PASS | 39135 | — | 001-SweepR3_AcceptBlockSpine_003 |
| AcceptBlockSpine-003 | ACCEPT | `Poincare4D.BlockSpineInstances.blockSpineOne` | PASS | 39523 | — | 001-SweepR3_AcceptBlockSpine_003 |
| AcceptBlockSpine-004 | ACCEPT | `Poincare4D.BlockSpineInstances.blockSpine` | PASS | 39517 | — | 001-SweepR3_AcceptBlockSpine_004 |
| AcceptBlockSpine-004 | ACCEPT | `Poincare4D.BlockSpineInstances.blockSpineZero` | PASS | 39135 | — | 001-SweepR3_AcceptBlockSpine_004 |
| AcceptBlockSpine-004 | ACCEPT | `Poincare4D.BlockSpineInstances.blockSpineOne` | PASS | 39523 | — | 001-SweepR3_AcceptBlockSpine_004 |
| AcceptCapFingerInitialState-001 | ACCEPT | `Poincare4D.ActualOriginalCapFingerInitialState.initialEmptyTarget_holds` | PASS | 29135 | — | 001-SweepR3_AcceptCapFingerInitialState_001 |
| AcceptCapFingerInitialState-001 | ACCEPT | `Poincare4D.ActualOriginalCapFingerInitialState.initialLensTarget_holds` | PASS | 41284 | — | 001-SweepR3_AcceptCapFingerInitialState_001 |
| AcceptCapFingerInitialState-001 | ACCEPT | `Poincare4D.ActualOriginalCapFingerInitialState.initialExitTarget_holds` | PASS | 38354 | — | 001-SweepR3_AcceptCapFingerInitialState_001 |
| AcceptCapFingerInitialState-001 | ACCEPT | `Poincare4D.ActualOriginalCapFingerInitialState.initialStateAssemblyTarget_holds` | PASS | 95255 | — | 001-SweepR3_AcceptCapFingerInitialState_001 |
| AcceptCapFingerJointData-001 | ACCEPT | `Poincare4D.ActualOriginalCapFingerJointData.selectedCorrectionTarget_holds` | PASS | 61317 | — | 001-SweepR3_AcceptCapFingerJointData_001 |
| AcceptCapFingerJointData-001 | ACCEPT | `Poincare4D.ActualOriginalCapFingerJointData.thickenedPreparationTarget_holds` | PASS | 37703 | — | 001-SweepR3_AcceptCapFingerJointData_001 |
| AcceptCapFingerJointData-001 | ACCEPT | `Poincare4D.ActualOriginalCapFingerJointData.twoPlaneTranslationObstruction_holds` | PASS | 5912 | — | 001-SweepR3_AcceptCapFingerJointData_001 |
| AcceptCapFingerR12-001 | ROOT_OK | `Poincare4D.ActualOriginalCapFingerJointData.pairPreparation_of_label` | PASS | 84058 | — | 001-SweepR3_AcceptCapFingerR12_001 |
| AcceptCapFingerStep-001 | ACCEPT | `Poincare4D.ActualOriginalAccumulatedCapFingerStep.originalAccumulatedCapFingerStepTarget_holds` | PASS | 94999 | — | 001-SweepR3_AcceptCapFingerStep_001 |
| AcceptCapFingerStep-001 | ACCEPT | `Poincare4D.ActualOriginalAccumulatedCapFingerStep.originalAccumulatedCapFingerIterationTarget_holds` | PASS | 87412 | — | 001-SweepR3_AcceptCapFingerStep_001 |
| AcceptCompactCarrierStage-001 | ACCEPT | `Poincare4D.CompactCarrierStage.compactCarrierStageTarget_holds` | PASS | 56166 | — | 001-SweepR3_AcceptCompactCarrierStage_001 |
| AcceptCorrectedPresentation-001 | ACCEPT | `Poincare4D.CorrectedPresentation.correctedUnionTarget_holds` | PASS | 81149 | — | 001-SweepR3_AcceptCorrectedPresentation_001 |
| AcceptCorrectedPresentation-001 | ACCEPT | `Poincare4D.CorrectedPresentation.rootMarkTarget_holds` | PASS | 81093 | — | 001-SweepR3_AcceptCorrectedPresentation_001 |
| AcceptCorrectedPresentation-001 | ACCEPT | `Poincare4D.CorrectedPresentation.quotientEndsTarget_holds` | PASS | 81122 | — | 001-SweepR3_AcceptCorrectedPresentation_001 |
| AcceptCorrectedPresentation-001 | ACCEPT | `Poincare4D.CorrectedPresentation.topologicalDataTarget_holds` | PASS | 81034 | — | 001-SweepR3_AcceptCorrectedPresentation_001 |
| AcceptFiniteSpines-001 | ACCEPT | `Poincare4D.FiniteSpinesAssembly.generatorPositiveTarget_holds` | PASS | 42418 | — | 001-SweepR3_AcceptFiniteSpines_001 |
| AcceptFiniteSpines-001 | ACCEPT | `Poincare4D.FiniteSpinesAssembly.finiteSpinesTarget_holds` | PASS | 42851 | — | 001-SweepR3_AcceptFiniteSpines_001 |
| AcceptFiniteSpines-001 | ACCEPT | `Poincare4D.FiniteSpinesAssembly.allNodeSpinesTarget_holds` | PASS | 42843 | — | 001-SweepR3_AcceptFiniteSpines_001 |
| AcceptFiniteSpines-001 | ACCEPT | `Poincare4D.FiniteSpinesAssembly.coherentSpinesTarget_holds` | PASS | 42921 | — | 001-SweepR3_AcceptFiniteSpines_001 |
| AcceptH1Design-001 | ROOT_OK | `Poincare4D.H1.h1Target_of_leaves` | PASS | 59564 | — | 001-SweepR3_AcceptH1Design_001 |
| AcceptH1Design-001 | ROOT_OK | `Poincare4D.H1.h1TargetR3_of_h1Target` | PASS | 64409 | — | 001-SweepR3_AcceptH1Design_001 |
| AcceptH2ExportR5-001 | ROOT_OK | `Poincare4D.H2R5.h2TargetR3_of_h2TargetR5` | PASS | 64519 | — | 001-SweepR3_AcceptH2ExportR5_001 |
| AcceptH6OneChunk-001 | ACCEPT | `Poincare4D.Section10H6.chunkTrajectoryBridgeTarget_holds` | PASS | 13346 | — | 001-SweepR3_AcceptH6OneChunk_001 |
| AcceptH6OneChunk-001 | ROOT_OK | `Poincare4D.Section10H6.h6ToH7Target_holds` | PASS | 64594 | — | 001-SweepR3_AcceptH6OneChunk_001 |
| AcceptH6OneChunk-001 | ROOT_OK | `Poincare4D.Section10H6.oneChunkProduct_of_cancellation` | PASS | 64513 | — | 001-SweepR3_AcceptH6OneChunk_001 |
| AcceptH6OneChunk-001 | ROOT_OK | `Poincare4D.Section10H6.Sanity.inheritedCarrierVariant_false` | PASS | 35365 | — | 001-SweepR3_AcceptH6OneChunk_001 |
| AcceptH6Review-002 | ROOT_OK | `Poincare4D.Section10H6.revH6_lower_open_image` | PASS | 53555 | — | 001-SweepR3_AcceptH6Review_002 |
| AcceptH6Review-002 | ROOT_OK | `Poincare4D.Section10H6.revH6_unique_of_bridgeConclusion` | PASS | 8860 | — | 001-SweepR3_AcceptH6Review_002 |
| AcceptHandleCellCompletion-001 | ACCEPT | `Poincare4D.IdealHandleModel.singleFlatCellCompletion_holds` | PASS | 30242 | — | 001-SweepR3_AcceptHandleCellCompletion_001 |
| AcceptHandleFlatCell-001 | ACCEPT | `Poincare4D.IdealHandleModel.typeIIIFlat_holds` | PASS | 28810 | — | 001-SweepR3_AcceptHandleFlatCell_001 |
| AcceptHandleMajorantGluing-001 | ACCEPT | `Poincare4D.IdealHandleModel.majorantTransport_holds` | PASS | 12753 | — | 001-SweepR3_AcceptHandleMajorantGluing_001 |
| AcceptHandleMajorantGluing-001 | ACCEPT | `Poincare4D.IdealHandleModel.annularCollarGluing_holds` | PASS | 18656 | — | 001-SweepR3_AcceptHandleMajorantGluing_001 |
| AcceptHandleQuotientTopology-001 | ACCEPT | `Poincare4D.IdealHandleModel.handleQuotientTopology_holds` | PASS | 34470 | — | 001-SweepR3_AcceptHandleQuotientTopology_001 |
| AcceptHandleSaturation-001 | ACCEPT | `Poincare4D.IdealHandleModel.annularSaturation_holds` | PASS | 21506 | — | 001-SweepR3_AcceptHandleSaturation_001 |
| AcceptIdealAdapter-001 | ACCEPT | `Poincare4D.IdealAdapter.oneStepAdapter_holds` | PASS | 22571 | — | 001-SweepR3_AcceptIdealAdapter_001 |
| AcceptIdealAdapter-001 | ACCEPT | `Poincare4D.IdealAdapter.treePathDesign_holds` | PASS | 20100 | — | 001-SweepR3_AcceptIdealAdapter_001 |
| AcceptIdealAdapter-001 | ACCEPT | `Poincare4D.IdealAdapter.treeTubeAdapter_holds` | PASS | 87453 | — | 001-SweepR3_AcceptIdealAdapter_001 |
| AcceptIdealAdapter-001 | ACCEPT | `Poincare4D.IdealAdapter.decompositionAdapter_holds` | PASS | 87554 | — | 001-SweepR3_AcceptIdealAdapter_001 |
| AcceptIdealAdapter-001 | ACCEPT | `Poincare4D.IdealAdapter.actualIdealRootComparison_holds` | PASS | 87582 | — | 001-SweepR3_AcceptIdealAdapter_001 |
| AcceptIdealHoleM-001 | ACCEPT | `Poincare4D.IdealDesign.idealHoleM_holds` | PASS | 27336 | — | 001-SweepR3_AcceptIdealHoleM_001 |
| AcceptIdealTheorem81-001 | ACCEPT | `Poincare4D.IdealHandleModel.idealTheorem81_holds` | PASS | 39406 | — | 001-SweepR3_AcceptIdealTheorem81_001 |
| AcceptIdealWholeModel-001 | ACCEPT | `Poincare4D.IdealWholeModel.idealCompactAssembly_holds` | PASS | 35615 | — | 001-SweepR3_AcceptIdealWholeModel_001 |
| AcceptIdealWholeModel-001 | ACCEPT | `Poincare4D.IdealWholeModel.idealAmbientRelation_holds` | PASS | 21380 | — | 001-SweepR3_AcceptIdealWholeModel_001 |
| AcceptIdealWholeModel-001 | ACCEPT | `Poincare4D.IdealWholeModel.idealAmbientLocalization_holds` | PASS | 35781 | — | 001-SweepR3_AcceptIdealWholeModel_001 |
| AcceptPrefixComparison-001 | ACCEPT | `Poincare4D.CorrectedPrefixComparison.prefixComparisonTarget_holds` | PASS | 81192 | — | 001-SweepR3_AcceptPrefixComparison_001 |
| AcceptRow3Output-001 | ACCEPT | `Poincare4D.Thm51Rows34.row3OutputTarget_holds` | PASS | 82446 | — | 001-SweepR3_AcceptRow3Output_001 |
| AcceptRow3Output-001 | ACCEPT | `Poincare4D.Thm51Rows34.row3SecondMeridianNullTarget_holds` | PASS | 82347 | — | 001-SweepR3_AcceptRow3Output_001 |
| AcceptRow3Output-001 | ACCEPT | `Poincare4D.Thm51Rows34.row3LowSpinePi1Target_holds` | PASS | 83111 | — | 001-SweepR3_AcceptRow3Output_001 |
| AcceptRow8LocalCollar-001 | ACCEPT | `Poincare4D.LocalCollar.localCollarTarget_holds` | PASS | 81309 | — | 001-SweepR3_AcceptRow8LocalCollar_001 |
| AcceptRows34Leaves-001 | ROOT_OK | `Poincare4D.Thm51Rows34.lowSpinePi1_of_noTerminal` | PASS | 83115 | — | 001-SweepR3_AcceptRows34Leaves_001 |
| AcceptRows34Leaves-001 | EXPECT_OK | `Poincare4D.Thm51Rows34.spine_pushforward` | PASS | 81474 | — | 001-SweepR3_AcceptRows34Leaves_001 |
| AcceptRows34Leaves-001 | EXPECT_OK | `Poincare4D.Thm51Rows34.zeroInternal_negligible` | PASS | 81284 | — | 001-SweepR3_AcceptRows34Leaves_001 |
| AcceptRows34Leaves-002 | ROOT_OK | `Poincare4D.Thm51Rows34.lowSpinePi1_of_noTerminal` | PASS | 83115 | — | 001-SweepR3_AcceptRows34Leaves_002 |
| AcceptRows34Leaves-002 | EXPECT_OK | `Poincare4D.Thm51Rows34.spine_pushforward` | PASS | 81474 | — | 001-SweepR3_AcceptRows34Leaves_002 |
| AcceptRows34Leaves-002 | EXPECT_OK | `Poincare4D.Thm51Rows34.cylinderSphereHomeomorph` | PASS | 27009 | — | 001-SweepR3_AcceptRows34Leaves_002 |
| AcceptRows34Leaves-002 | EXPECT_OK | `Poincare4D.Thm51Rows34.zeroInternal_negligible` | PASS | 81284 | — | 001-SweepR3_AcceptRows34Leaves_002 |
| AcceptRows34Review-001 | ACCEPT | `Poincare4D.Thm51Rows34.torusOffTarget_holds` | PASS | 81517 | — | 001-SweepR3_AcceptRows34Review_001 |
| AcceptSmoothStageReduction-001 | ACCEPT | `Poincare4D.SmoothStageLead.smoothStage_of_seams` | PASS | 81457 | — | 001-SweepR3_AcceptSmoothStageReduction_001 |
| AcceptSmoothStageReduction-001 | ROOT_OK | `Poincare4D.SmoothStageLead.false_variant_refuted` | PASS | 81139 | — | 001-SweepR3_AcceptSmoothStageReduction_001 |
| AcceptSpinesR3-001 | ACCEPT | `Poincare4D.SpinesR3Assembly.spinesR3Target_holds` | PASS | 42928 | — | 001-SweepR3_AcceptSpinesR3_001 |
| AcceptTheorem81Assembly-001 | ACCEPT | `Poincare4D.IdealHandleModel.idealTheorem81ReductionR2_holds` | PASS | 21937 | — | 001-SweepR3_AcceptTheorem81Assembly_001 |
| AcceptThm51Rows34-001 | EXPECT_OK | `Poincare4D.Thm51Rows34.secondMeridianFilling` | PASS | 82345 | — | 001-SweepR3_AcceptThm51Rows34_001 |
| AcceptThm51Rows34-002 | EXPECT_OK | `Poincare4D.Thm51Rows34.secondMeridianFilling` | PASS | 82345 | — | 001-SweepR3_AcceptThm51Rows34_002 |
| AcceptTriadCornerObstruction-001 | ROOT_OK | `Poincare4D.TriadContractR3.OnePair.CornerObstruction.no_immersed_last_handle_corner` | PASS | 22809 | — | 001-SweepR3_AcceptTriadCornerObstruction_001 |
| AcceptTriadCornerObstruction-001 | ROOT_OK | `Poincare4D.TriadContractR3.OnePair.CornerObstruction.full_free_face_forced_boundary` | PASS | 34425 | — | 001-SweepR3_AcceptTriadCornerObstruction_001 |
| AcceptTriadR3-002 | EXPECT_OK | `Poincare4D.TriadContractR3.ProductInstance.noHandles_boundary_zero` | PASS | 44732 | — | 001-SweepR3_AcceptTriadR3_002 |
| AcceptTriadR3-002 | EXPECT_OK | `Poincare4D.TriadContractR3.OnePair.orientedIncidence_one` | PASS | 36503 | — | 001-SweepR3_AcceptTriadR3_002 |
| AcceptTriadR3-003 | EXPECT_OK | `Poincare4D.TriadContractR3.ProductInstance.noHandles_nonempty` | PASS | 44728 | — | 001-SweepR3_AcceptTriadR3_003 |
| AcceptTriadR3-003 | EXPECT_OK | `Poincare4D.TriadContractR3.ProductInstance.noHandles_boundary_zero` | PASS | 44732 | — | 001-SweepR3_AcceptTriadR3_003 |
| AcceptTriadR3-003 | EXPECT_OK | `Poincare4D.TriadContractR3.OnePair.orientedIncidence_one` | PASS | 36503 | — | 001-SweepR3_AcceptTriadR3_003 |
| AcceptTriadR3-004 | EXPECT_OK | `Poincare4D.TriadContractR3.ProductInstance.noHandles_nonempty` | PASS | 44728 | — | 001-SweepR3_AcceptTriadR3_004 |
| AcceptTriadR3-004 | EXPECT_OK | `Poincare4D.TriadContractR3.ProductInstance.noHandles_boundary_zero` | PASS | 44732 | — | 001-SweepR3_AcceptTriadR3_004 |
| AcceptTriadR3-004 | EXPECT_OK | `Poincare4D.TriadContractR3.OnePair.orientedIncidence_one` | PASS | 36503 | — | 001-SweepR3_AcceptTriadR3_004 |
| AcceptTriadR4-001 | ROOT_OK | `Poincare4D.TriadContractR4.Section10Adapter.old_export_requires_corner_tangent` | PASS | 34549 | — | 001-SweepR3_AcceptTriadR4_001 |
| AcceptTriadR4-001 | ROOT_OK | `Poincare4D.TriadContractR4.cornerMap_off_corner_tangent` | PASS | 17966 | — | 001-SweepR3_AcceptTriadR4_001 |
| AcceptTriadR4-001 | ROOT_OK | `Poincare4D.TriadContractR4.off_corner_does_not_force_corner_tangent` | PASS | 29589 | — | 001-SweepR3_AcceptTriadR4_001 |
| AcceptTriadR4-001 | EXPECT_OK | `Poincare4D.TriadContractR4.noHandles4_nonempty` | PASS | 44767 | — | 001-SweepR3_AcceptTriadR4_001 |
| AcceptTriadR4-001 | EXPECT_OK | `Poincare4D.TriadContractR4.noHandles4_boundary_zero` | PASS | 44773 | — | 001-SweepR3_AcceptTriadR4_001 |
| AcceptTriadR5-001 | ROOT_OK | `Poincare4D.TriadContractR5.Cylinder.noHandles5_nonempty` | PASS | 45946 | — | 001-SweepR3_AcceptTriadR5_001 |
| AcceptTriadR5-001 | ROOT_OK | `Poincare4D.TriadContractR5.Cylinder.noHandles5_boundary_zero` | PASS | 45952 | — | 001-SweepR3_AcceptTriadR5_001 |
| AcceptTriadR5-001 | ROOT_OK | `Poincare4D.TriadContractR5.Cylinder.noHandles5_side_nonempty` | PASS | 45949 | — | 001-SweepR3_AcceptTriadR5_001 |
| AcceptTriadR5-001 | ROOT_OK | `Poincare4D.TriadContractR5.emptySides_side` | PASS | 18226 | — | 001-SweepR3_AcceptTriadR5_001 |
| ProbeH2R5Closure-002 | ROOT_OK | `Poincare4D.H2R5.h2TargetR3_of_h2TargetR5` | PASS | 64519 | — | 001-SweepR3_ProbeH2R5Closure_002 |

## Not resolvable in unified_r3 (not swept)

| Log | Tag | Root | Reason |
|---|---|---|---|
| AcceptTriadR51-001 | ROOT_OK | `Poincare4D.TriadContractR51.Cylinder.noHandles51_nonempty` | batch exit 1: unknown module prefix 'RevT5Checks' |
| AcceptTriadR51-001 | ROOT_OK | `Poincare4D.TriadContractR51.Cylinder.noHandles51_boundary_zero` | batch exit 1: unknown module prefix 'RevT5Checks' |
| AcceptTriadR51-001 | ROOT_OK | `Poincare4D.TriadContractR51.Cylinder.noHandles51_side_nonempty` | batch exit 1: unknown module prefix 'RevT5Checks' |
| AcceptTriadR51-001 | ROOT_OK | `Poincare4D.TriadContractR51.OneTriad51.toOneTriad5_boundary` | batch exit 1: unknown module prefix 'RevT5Checks' |
| AcceptH1HandleModelHA2a-002 | ACCEPT | `Poincare4D.H1.Handle.HM.modelRetractTarget_holds` | imports absent from unified_r3: HMAudit, HMNeatClosed, HMNeatRegular, HMNeatTransfer, HMRetract, HMRetract2 … |
| AcceptH1Improvement1-001 | ROOT_OK | `Poincare4D.H1.improveTarget_zero_holds` | imports absent from unified_r3: H1I1Audit, H1I1Components, H1I1Defining, H1I1Target |
| AcceptH1NeatLevel-001 | ROOT_OK | `Poincare4D.H1.neatLevelTarget_holds` | imports absent from unified_r3: H1NeatAudit, H1NeatLevel |
| AcceptH6Cancellation-001 | EXPECT_OK | `Poincare4D.Section10H6.cancellationProduct_of_pairModel` | imports absent from unified_r3: H6CAssemble, H6CAudit, H6CLens, H6CModelCone, H6CModelNormalize, H6CModelTransport … |
| AcceptH6CancellationFull-001 | ACCEPT | `Poincare4D.Section10H6.cancellationProductTarget_holds` | imports absent from unified_r3: H6CAssemble, H6CAudit, H6CContinuationAudit, H6CLens, H6CModelCone, H6CModelFinish … |
| AcceptH6CancellationFull-001 | ACCEPT | `Poincare4D.Section10H6.pairModelStatement_holds` | imports absent from unified_r3: H6CAssemble, H6CAudit, H6CContinuationAudit, H6CLens, H6CModelCone, H6CModelFinish … |
| AcceptParentCollar-001 | ACCEPT | `Poincare4D.ParentCollarLead.pcollEstimate_holds` | imports absent from unified_r3: PCollAudit, PCollEstimate, PCollHomeo, PCollInj, PCollSanity, PCollStatements |
| AcceptParentCollar-001 | ACCEPT | `Poincare4D.ParentCollarLead.pcollInj_holds` | imports absent from unified_r3: PCollAudit, PCollEstimate, PCollHomeo, PCollInj, PCollSanity, PCollStatements |
| AcceptParentCollar-001 | ACCEPT | `Poincare4D.ParentCollarLead.pcollCornerHomeo_holds` | imports absent from unified_r3: PCollAudit, PCollEstimate, PCollHomeo, PCollInj, PCollSanity, PCollStatements |
| AcceptParentCollarR2-001 | ACCEPT | `Poincare4D.ParentCollarLead.pcollEstimate_holds` | imports absent from unified_r3: PCollAudit, PCollAuditR2, PCollConeModel, PCollEstimate, PCollHomeo, PCollInj … |
| AcceptParentCollarR2-001 | ACCEPT | `Poincare4D.ParentCollarLead.pcollInj_holds` | imports absent from unified_r3: PCollAudit, PCollAuditR2, PCollConeModel, PCollEstimate, PCollHomeo, PCollInj … |
| AcceptParentCollarR2-001 | ACCEPT | `Poincare4D.ParentCollarLead.pcollCornerHomeo_holds` | imports absent from unified_r3: PCollAudit, PCollAuditR2, PCollConeModel, PCollEstimate, PCollHomeo, PCollInj … |
| AcceptParentCollarR2-001 | ROOT_OK | `Poincare4D.ParentCollarLead.coneModel_strictAnti` | imports absent from unified_r3: PCollAudit, PCollAuditR2, PCollConeModel, PCollEstimate, PCollHomeo, PCollInj … |
| AcceptParentCollarR2-001 | ROOT_OK | `Poincare4D.ParentCollarLead.coneModel2_injective` | imports absent from unified_r3: PCollAudit, PCollAuditR2, PCollConeModel, PCollEstimate, PCollHomeo, PCollInj … |
| AcceptParentCollarR2-001 | ROOT_OK | `Poincare4D.ParentCollarLead.coneModel_separates_review_pair` | imports absent from unified_r3: PCollAudit, PCollAuditR2, PCollConeModel, PCollEstimate, PCollHomeo, PCollInj … |
| AcceptRow3R2Transfer-001 | ACCEPT | `Poincare4D.Thm51Rows34.R2.r2_secondMeridianNullTarget_holds` | imports absent from unified_r3: R3v2Audit, R3v2GeometryCharts, R3v2GeometryTopology, R3v2Transfer |
| AcceptRow3R2Transfer-001 | ACCEPT | `Poincare4D.Thm51Rows34.R2.r2_lowSpinePi1Target_holds` | imports absent from unified_r3: R3v2Audit, R3v2GeometryCharts, R3v2GeometryTopology, R3v2Transfer |
| AcceptRow3R2Transfer-001 | ACCEPT | `Poincare4D.Thm51Rows34.R2.r2_torusOffTarget_holds` | imports absent from unified_r3: R3v2Audit, R3v2GeometryCharts, R3v2GeometryTopology, R3v2Transfer |
| AcceptRow3R2Transfer-001 | ACCEPT | `Poincare4D.Thm51Rows34.R2.r2_row3OutputTarget_holds` | imports absent from unified_r3: R3v2Audit, R3v2GeometryCharts, R3v2GeometryTopology, R3v2Transfer |
| AcceptSingleSeamRounding-001 | ACCEPT | `Poincare4D.SSRimRounding.singleSeamRoundingTarget_holds` | imports absent from unified_r3: SSRimAudit, SSRimBase, SSRimCharts, SSRimCompat, SSRimRounding |
| AcceptSmoothStageLeaves-001 | ROOT_OK | `Poincare4D.SSLeafPow.sectorHomeomorph` | imports absent from unified_r3: SSLeafAudit, SSLeafCarrier, SSLeafCrossing, SSLeafFields, SSLeafPow |
| AcceptSmoothStageLeaves-001 | ROOT_OK | `Poincare4D.SSLeafPow.contDiffOn_pow23` | imports absent from unified_r3: SSLeafAudit, SSLeafCarrier, SSLeafCrossing, SSLeafFields, SSLeafPow |
| AcceptSmoothStageLeaves-001 | ROOT_OK | `Poincare4D.SSLeafPow.contDiffOn_pow32` | imports absent from unified_r3: SSLeafAudit, SSLeafCarrier, SSLeafCrossing, SSLeafFields, SSLeafPow |
| AcceptSmoothStageLeaves-001 | ROOT_OK | `Poincare4D.SSLeafCrossing.crossing_compat` | imports absent from unified_r3: SSLeafAudit, SSLeafCarrier, SSLeafCrossing, SSLeafFields, SSLeafPow |
| AcceptSmoothStageLeaves-001 | ROOT_OK | `Poincare4D.SSLeafCarrier.disjoint_closedSeam` | imports absent from unified_r3: SSLeafAudit, SSLeafCarrier, SSLeafCrossing, SSLeafFields, SSLeafPow |
| AcceptSmoothStageLeaves-001 | ROOT_OK | `Poincare4D.SSLeafCarrier.isOpenEmbedding_offSeamMap` | imports absent from unified_r3: SSLeafAudit, SSLeafCarrier, SSLeafCrossing, SSLeafFields, SSLeafPow |
| AcceptSmoothStageLeaves-001 | ROOT_OK | `Poincare4D.SSLeafFields.roundedSeam_of_charts` | imports absent from unified_r3: SSLeafAudit, SSLeafCarrier, SSLeafCrossing, SSLeafFields, SSLeafPow |
| AcceptStageBaseA1A4-001 | ACCEPT | `Poincare4D.SBase.a1_holds` | imports absent from unified_r3: SBaseAudit, SBaseBlockChartsCross, SBaseBlockChartsFamily, SBaseBlockChartsNormal, SBaseBlockChartsOuter, SBaseBlockChartsPlumbing … |
| AcceptStageBaseA1A4-001 | ACCEPT | `Poincare4D.SBase.a4_holds` | imports absent from unified_r3: SBaseAudit, SBaseBlockChartsCross, SBaseBlockChartsFamily, SBaseBlockChartsNormal, SBaseBlockChartsOuter, SBaseBlockChartsPlumbing … |
| AcceptStageBasePartial-001 | ROOT_OK | `Poincare4D.SBase.a4_closed_geometry` | imports absent from unified_r3: SBaseAudit, SBaseBlockChartsPlumbing, SBaseChild, SBaseChildOpen, SBaseStatements |
| AcceptStageBasePartial-001 | ROOT_OK | `Poincare4D.SBase.a4_closed_coordinates` | imports absent from unified_r3: SBaseAudit, SBaseBlockChartsPlumbing, SBaseChild, SBaseChildOpen, SBaseStatements |
| AcceptStageBasePartial-001 | ROOT_OK | `Poincare4D.SBase.a4_child_topology` | imports absent from unified_r3: SBaseAudit, SBaseBlockChartsPlumbing, SBaseChild, SBaseChildOpen, SBaseStatements |
| AcceptWeakOpenAway-001 | ACCEPT | `Poincare4D.WeakOpenAway.weakOpenAway_holds` | imports absent from unified_r3: WeakOpenAway |
