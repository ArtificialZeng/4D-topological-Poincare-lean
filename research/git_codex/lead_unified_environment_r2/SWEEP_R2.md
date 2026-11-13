# Unified R2 accepted-root closure sweep

51 PASS / 0 FAIL / 0 PENDING; 51 roots from 22 updated gates. Rebuilds: 0.

Every result uses the exact predecessor walk. It recursively inspects each constant type and theorem/definition/opaque value, including generated private auxiliaries. Unknown constants cause failure. collectAxioms is checked independently against propext, Classical.choice, and Quot.sound. Import success alone is not a closure result.

| Root | Status | Constants | Unknown names | Gate / receipt |
|---|---|---:|---|---|
| `Poincare4D.ActualAlphaDesign.treePathDesignOf_holds` | PASS | 24544 | none | AcceptActualAlphaProofs; `dev/probe/runs/002-SweepAcceptActualAlphaProofs/receipt.json` |
| `Poincare4D.ActualAlphaDesign.actualAlphaDesignQuotient_holds` | PASS | 39487 | none | AcceptActualAlphaProofs; `dev/probe/runs/002-SweepAcceptActualAlphaProofs/receipt.json` |
| `Poincare4D.ActualAlphaDesign.actualAlphaRecognition_holds` | PASS | 39427 | none | AcceptActualAlphaProofs; `dev/probe/runs/002-SweepAcceptActualAlphaProofs/receipt.json` |
| `Poincare4D.BetaCappedLayers.cappedLayers_holds` | PASS | 45669 | none | AcceptBetaCappedLayers; `dev/probe/runs/002-SweepAcceptBetaCappedLayers/receipt.json` |
| `Poincare4D.BetaCappedLayers.actualBetaRecognitionFromControl_holds` | PASS | 45702 | none | AcceptBetaCappedLayers; `dev/probe/runs/002-SweepAcceptBetaCappedLayers/receipt.json` |
| `Poincare4D.BetaInterior.interior_surjective` | PASS | 42621 | none | AcceptBetaInterior; `dev/probe/runs/002-SweepAcceptBetaInterior/receipt.json` |
| `Poincare4D.BetaInterior.interior_open_source` | PASS | 42620 | none | AcceptBetaInterior; `dev/probe/runs/002-SweepAcceptBetaInterior/receipt.json` |
| `Poincare4D.BetaInterior.interiorConditions_of_geometry` | PASS | 42657 | none | AcceptBetaInterior; `dev/probe/runs/002-SweepAcceptBetaInterior/receipt.json` |
| `Poincare4D.BetaInterior.geometry_iff_interiorConditions` | PASS | 42661 | none | AcceptBetaInterior; `dev/probe/runs/002-SweepAcceptBetaInterior/receipt.json` |
| `Poincare4D.BetaInterior.geometry_of_support_separation` | PASS | 42623 | none | AcceptBetaInterior; `dev/probe/runs/002-SweepAcceptBetaInterior/receipt.json` |
| `Poincare4D.BetaLocalization.betaLocalization_holds` | PASS | 38840 | none | AcceptBetaLocalization; `dev/probe/runs/002-SweepAcceptBetaLocalization/receipt.json` |
| `Poincare4D.BetaSphereBridge.compactCoreBridge_holds` | PASS | 13310 | none | AcceptBetaSphereBridge; `dev/probe/runs/002-SweepAcceptBetaSphereBridge/receipt.json` |
| `Poincare4D.BetaSphereBridge.sphereUniform_holds` | PASS | 38545 | none | AcceptBetaSphereBridge; `dev/probe/runs/002-SweepAcceptBetaSphereBridge/receipt.json` |
| `Poincare4D.BlockSpineInstances.blockSpine` | PASS | 39517 | none | AcceptBlockSpine; `dev/probe/runs/002-SweepAcceptBlockSpine/receipt.json` |
| `Poincare4D.BlockSpineInstances.blockSpineZero` | PASS | 39135 | none | AcceptBlockSpine; `dev/probe/runs/002-SweepAcceptBlockSpine/receipt.json` |
| `Poincare4D.BlockSpineInstances.blockSpineOne` | PASS | 39523 | none | AcceptBlockSpine; `dev/probe/runs/002-SweepAcceptBlockSpine/receipt.json` |
| `Poincare4D.ActualOriginalCapFingerJointData.selectedCorrectionTarget_holds` | PASS | 61317 | none | AcceptCapFingerJointData; `dev/probe/runs/002-SweepAcceptCapFingerJointData/receipt.json` |
| `Poincare4D.ActualOriginalCapFingerJointData.thickenedPreparationTarget_holds` | PASS | 37703 | none | AcceptCapFingerJointData; `dev/probe/runs/002-SweepAcceptCapFingerJointData/receipt.json` |
| `Poincare4D.ActualOriginalCapFingerJointData.twoPlaneTranslationObstruction_holds` | PASS | 5912 | none | AcceptCapFingerJointData; `dev/probe/runs/002-SweepAcceptCapFingerJointData/receipt.json` |
| `Poincare4D.ActualOriginalCapFingerJointData.pairPreparation_of_label` | PASS | 84058 | none | AcceptCapFingerR12; `dev/probe/runs/002-SweepAcceptCapFingerR12/receipt.json` |
| `Poincare4D.CompactCarrierStage.compactCarrierStageTarget_holds` | PASS | 56166 | none | AcceptCompactCarrierStage; `dev/probe/runs/002-SweepAcceptCompactCarrierStage/receipt.json` |
| `Poincare4D.Section10H6.chunkTrajectoryBridgeTarget_holds` | PASS | 13346 | none | AcceptH6OneChunk; `dev/probe/runs/002-SweepAcceptH6OneChunk/receipt.json` |
| `Poincare4D.Section10H6.h6ToH7Target_holds` | PASS | 64594 | none | AcceptH6OneChunk; `dev/probe/runs/002-SweepAcceptH6OneChunk/receipt.json` |
| `Poincare4D.Section10H6.oneChunkProduct_of_cancellation` | PASS | 64513 | none | AcceptH6OneChunk; `dev/probe/runs/002-SweepAcceptH6OneChunk/receipt.json` |
| `Poincare4D.Section10H6.Sanity.inheritedCarrierVariant_false` | PASS | 35365 | none | AcceptH6OneChunk; `dev/probe/runs/002-SweepAcceptH6OneChunk/receipt.json` |
| `Poincare4D.Section10H6.revH6_lower_open_image` | PASS | 53555 | none | AcceptH6Review; `dev/probe/runs/001-SweepAcceptH6Review/receipt.json` |
| `Poincare4D.Section10H6.revH6_unique_of_bridgeConclusion` | PASS | 8860 | none | AcceptH6Review; `dev/probe/runs/001-SweepAcceptH6Review/receipt.json` |
| `Poincare4D.CorrectedPrefixComparison.prefixComparisonTarget_holds` | PASS | 81192 | none | AcceptPrefixComparison; `dev/probe/runs/002-SweepAcceptPrefixComparison/receipt.json` |
| `Poincare4D.Thm51Rows34.row3OutputTarget_holds` | PASS | 82446 | none | AcceptRow3Output; `dev/probe/runs/002-SweepAcceptRow3Output/receipt.json` |
| `Poincare4D.Thm51Rows34.row3SecondMeridianNullTarget_holds` | PASS | 82347 | none | AcceptRow3Output; `dev/probe/runs/002-SweepAcceptRow3Output/receipt.json` |
| `Poincare4D.Thm51Rows34.row3LowSpinePi1Target_holds` | PASS | 83111 | none | AcceptRow3Output; `dev/probe/runs/002-SweepAcceptRow3Output/receipt.json` |
| `Poincare4D.LocalCollar.localCollarTarget_holds` | PASS | 81309 | none | AcceptRow8LocalCollar; `dev/probe/runs/002-SweepAcceptRow8LocalCollar/receipt.json` |
| `Poincare4D.Thm51Rows34.lowSpinePi1_of_noTerminal` | PASS | 83115 | none | AcceptRows34Leaves; `dev/probe/runs/002-SweepAcceptRows34Leaves/receipt.json` |
| `Poincare4D.Thm51Rows34.spine_pushforward` | PASS | 81474 | none | AcceptRows34Leaves; `dev/probe/runs/002-SweepAcceptRows34Leaves/receipt.json` |
| `Poincare4D.Thm51Rows34.zeroInternal_negligible` | PASS | 81284 | none | AcceptRows34Leaves; `dev/probe/runs/002-SweepAcceptRows34Leaves/receipt.json` |
| `Poincare4D.Thm51Rows34.cylinderSphereHomeomorph` | PASS | 27009 | none | AcceptRows34Leaves; `dev/probe/runs/002-SweepAcceptRows34Leaves/receipt.json` |
| `Poincare4D.Thm51Rows34.torusOffTarget_holds` | PASS | 81517 | none | AcceptRows34Review; `dev/probe/runs/002-SweepAcceptRows34Review/receipt.json` |
| `Poincare4D.SmoothStageLead.smoothStage_of_seams` | PASS | 81457 | none | AcceptSmoothStageReduction; `dev/probe/runs/002-SweepAcceptSmoothStageReduction/receipt.json` |
| `Poincare4D.SmoothStageLead.false_variant_refuted` | PASS | 81139 | none | AcceptSmoothStageReduction; `dev/probe/runs/002-SweepAcceptSmoothStageReduction/receipt.json` |
| `Poincare4D.SpinesR3Assembly.spinesR3Target_holds` | PASS | 42928 | none | AcceptSpinesR3; `dev/probe/runs/002-SweepAcceptSpinesR3/receipt.json` |
| `Poincare4D.Thm51Rows34.secondMeridianFilling` | PASS | 82345 | none | AcceptThm51Rows34; `dev/probe/runs/002-SweepAcceptThm51Rows34/receipt.json` |
| `Poincare4D.TriadContractR3.OnePair.CornerObstruction.no_immersed_last_handle_corner` | PASS | 22809 | none | AcceptTriadCornerObstruction; `dev/probe/runs/002-SweepAcceptTriadCornerObstruction/receipt.json` |
| `Poincare4D.TriadContractR3.OnePair.CornerObstruction.full_free_face_forced_boundary` | PASS | 34425 | none | AcceptTriadCornerObstruction; `dev/probe/runs/002-SweepAcceptTriadCornerObstruction/receipt.json` |
| `Poincare4D.TriadContractR3.ProductInstance.noHandles_boundary_zero` | PASS | 44732 | none | AcceptTriadR3; `dev/probe/runs/002-SweepAcceptTriadR3/receipt.json` |
| `Poincare4D.TriadContractR3.OnePair.orientedIncidence_one` | PASS | 36503 | none | AcceptTriadR3; `dev/probe/runs/002-SweepAcceptTriadR3/receipt.json` |
| `Poincare4D.TriadContractR3.ProductInstance.noHandles_nonempty` | PASS | 44728 | none | AcceptTriadR3; `dev/probe/runs/002-SweepAcceptTriadR3/receipt.json` |
| `Poincare4D.TriadContractR4.Section10Adapter.old_export_requires_corner_tangent` | PASS | 34549 | none | AcceptTriadR4; `dev/probe/runs/002-SweepAcceptTriadR4/receipt.json` |
| `Poincare4D.TriadContractR4.cornerMap_off_corner_tangent` | PASS | 17966 | none | AcceptTriadR4; `dev/probe/runs/002-SweepAcceptTriadR4/receipt.json` |
| `Poincare4D.TriadContractR4.off_corner_does_not_force_corner_tangent` | PASS | 29589 | none | AcceptTriadR4; `dev/probe/runs/002-SweepAcceptTriadR4/receipt.json` |
| `Poincare4D.TriadContractR4.noHandles4_nonempty` | PASS | 44767 | none | AcceptTriadR4; `dev/probe/runs/002-SweepAcceptTriadR4/receipt.json` |
| `Poincare4D.TriadContractR4.noHandles4_boundary_zero` | PASS | 44773 | none | AcceptTriadR4; `dev/probe/runs/002-SweepAcceptTriadR4/receipt.json` |

Maximum measured sweep process: 10.708 s; 5248160 KiB RSS. Watchdog kills: 0.

All roots were tested in unified_r2.json. Author-only passing roots: none.

Structured results: build/sweep/results.json. Per-gate records include full diagnostics, explicit roots, and archived receipts. Each receipt preserves the exact source/configuration snapshot and log SHA256.
