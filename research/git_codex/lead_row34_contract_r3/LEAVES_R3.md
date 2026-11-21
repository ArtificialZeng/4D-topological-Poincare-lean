# R3 leaf ledger

Names are in `Poincare4D.Row34R3` unless qualified. OPEN sizes are local, finite-family, or deep geometric. A reduction leaves its named hypotheses open.

| Leaf | Status and reuse |
|---|---|
| `secondMeridianNullTarget` | PROVED, `R2.r2_secondMeridianNullTarget_holds`, `R3v2Transfer.lean` |
| `lowSpinePi1Target` | PROVED, `R2.r2_lowSpinePi1Target_holds`, `R3v2Transfer.lean` |
| `torusOffTarget` | PROVED, `R2.r2_torusOffTarget_holds`, `R3v2Transfer.lean` |
| `row3OutputTarget` | PROVED, `R2.r2_row3OutputTarget_holds`, `R3v2Transfer.lean` |
| `torusTransverseOnceTarget` | OPEN, finite-family native extended-core incidences. `inwardTorus_in_nativeChart` and `actual_inwardTorus_homotopic` check the torus part. ACTUAL ROW3GEOMETRY WITNESS MISSING. |
| `torusCompressionBridgeTarget` | REFUTED at the universal R3 chart scope by independent review. The selected compatible-geometry bridge needs the scoped cap and pairing inputs. |
| `row3AlgebraicDualTarget` | OPEN, finite-family. `row3AlgebraicDualTarget_of` requires `torusTransverseOnceTarget` and `torusCompressionBridgeTarget`. |
| `CompatibleInwardGeometryTarget` | REFUTED, `A9X.not_compatibleInwardGeometryTarget`, gate AcceptRow4A9NegativeCorner. The actual positive pinned geometry still needs a global compatible immersion. |
| `CapInteriorSmoothingTarget` | REFUTED at the universal R3 chart scope by independent review. Scoped smoothing is OPEN. Reuse `A9A.nativeChart_unfolded_smooth_and_rank_two`, `A9A.row3UnfoldedRounded_from_compression`, and `A9X.collarWindow_native_regular`. |
| `ParallelCapWhitneyPairingTarget` | OPEN, deep geometric. Reuse `A9A.a9_transverse_step_from_unfolded` and `Row3WhitneyDualInward.toOutput`. ROW3GEOMETRY AND FULL REGULAR CAP FAMILY MISSING. |
| A9 `a9Target` | REFUTED, `A9X.not_r3_a9Target`, gate AcceptRow4A9NegativeCorner. The lead assigned canonical R3.2 geometry to A9. ROW3WHITNEYDUAL AND ROW3ALGEBRAICDUALOUTPUT ACTUAL WITNESSES MISSING. |
| B4a `B4InitialConfigurationTarget` | PROVED, `b4InitialConfigurationTarget_holds`, `R3CB4Initial`. NON-VACUOUS carrier reads. VACUOUS PENDING ACTUAL A9 INPUT for the initializer. |
| B4a `B4WeakWhitneyStepTarget` | OPEN, deep geometric. `R3CB4ClearedStep` runs the prepared passage and compact gluing. The protected disk, actual clearing and global regular endpoint are missing. |
| B4a `lemma31MovesTarget` | OPEN, deep geometric. `lemma31MovesTarget_of_weakStep`, `R3CB4PositiveDescent`, reduces to the weak step. ACTUAL ROW3GEOMETRY AND ALGEBRAIC DUALS MISSING. |
| B4b `geometricDualNegligibleTarget` | PROVED, `geometricDualNegligibleTarget_holds`, `R3CB4b`. VACUOUS PENDING ACTUAL POSITIVE-PORT MOVEDCORES, PRODUCER `lemma31MovesTarget`. |
| B4b support `SimplePointChartsTarget`, `DualPointChartsTarget`, `DoublePointChartsTarget` | PROVED, `simplePointChartsTarget_holds`, `dualPointChartsTarget_holds`, `doublePointChartsTarget_holds`, `R3CB4b`. ACTUAL POSITIVE-PORT MOVEDCORES INPUT MISSING. |
| B5 `B5MarkedNeighbourhoodTarget` | OPEN, deep geometric. `R3CB5LowerGerm`, `R3CB5SimultaneousPatches`, and `R3CB5StagePaste` supply the retained germ, signed patch family, and conditional exact paste. |
| B5 `towerNeighbourhoodTarget` | OPEN, deep geometric. `towerNeighbourhoodTarget_of_collar` requires placement, smoothness and exterior collar. MOVEDCORES ACTUAL INPUT MISSING. |
| B7a `subTowerTarget` | PROVED, `subTowerTarget_holds`, `R3CGraftInhabit.lean`, from `B7A.topologicalSubTower`. |
| B7b `graftTarget` | OPEN, deep geometric. `actualUpper` is exact and spine-protected on `B7Theorem42Actual.actualPlacement`. ACTUAL CHILD REEMBEDDINGS NEED `theorem41Strong`, FULL GRAFT NEEDS `actualPlacementSmooth`. |
| B7c `graftPi1Target` | OPEN, deep geometric. Reuse `B7ExteriorComparison.compressedChild_localNegligible` and `B7WholeExteriorRoof` on the actual root. GRAFT ACTUAL INPUT MISSING. Universal root-thinning compatibility needs review. |
| B8a `restrictTowerTarget` | PROVED, `restrictTowerTarget_holds`, `R3CInhabit.lean`, using `smoothStageTarget_holds_nov18`. |
| B8s `embeddedShadowStrong` | OPEN, deep geometric. Reuse actual placement and the unchanged `CleanAnnulus` and `CleanCollar` read. EMBEDDED SHADOW ACTUAL INPUT MISSING FOR B8c. |
| B8c `collarCorrectionTarget` | OPEN, deep geometric. `actualCollarTorusPush` supplies the torus in every such collar. CORRECTEDANNULUS AND IMMERSEDCLEANCOLLAR ACTUAL WITNESSES MISSING. |
| B8 step `collarChainStepTarget` | OPEN, finite-family. `PortCollar.ofFirst` and `collarChain_zero` use the first corrected collar. ACTUAL COLLARCHAIN NEEDS B8s/B8c AND A MATCHED SUCCESSOR FOR EACH STEP. |
| B9 `triangularStageTarget` | OPEN, deep geometric. Reuse the actual restriction and `collarChainTarget_of`. ACTUAL COLLARCHAIN INPUT MISSING. |
| B10 `addendumFiveTarget` | OPEN, deep geometric. Reuse `theorem43Strong_of`'s literal carrier and nullity route. TRIANGULARSTAGE ACTUAL INPUT MISSING, PRODUCER `triangularStageTarget`. |
| B10′ `addendumSevenTarget` | OPEN, deep geometric. Reuse the protected upper image and old Addendum interface. ACTUAL DEPTH-FIVE GRAFT INPUT MISSING, PRODUCER `graftTarget`. |
| `visibleInfiniteBridgeTarget` | OPEN, finite-family. Reuse `R3v2Transfer` on the pinned finite spine. |
| `terminalReductionTarget`, `terminalRow4Reduction` | OPEN, deep geometric. Reuse the verified visible-positive results and `Row4Design.toTerminal` on pinned towers. TERMINAL REEMBEDDING AND INWARD DUAL OUTPUTS MISSING. |
| `rootNormalizationTarget`, `connectedExteriorNormalizationTarget` | OPEN, finite-family. Reuse the marked `B7Theorem42Actual.actualPlacement` for the selected 4.2 topological model. General candidate case remains open. |
| `basedContainmentNoLinkingTarget` | OPEN, finite-family. Reuse `R34Row4R2.CommonWordSystem` and the B7 actual based presentation. ACTUAL COMMON WORD SYSTEM WITH THE REQUIRED MARKS MISSING. |

The positive-port geometry, moved cores, smooth graft and corrected collar remain open. Theorem 4.1–4.4 strong forms, `lemma31Target`, `cleanCollarStrong`, `cleanCollarTarget` and `collarChainTarget` are compiled reductions with the producer hypotheses listed here.
