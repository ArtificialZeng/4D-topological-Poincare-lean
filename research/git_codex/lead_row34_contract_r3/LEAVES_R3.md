# R3.1 leaf ledger

Original names are in `Poincare4D.Row34R3`. Revised names are in `Poincare4D.Row34R31`. OPEN sizes are local, finite-family, or deep geometric. Exact R3.1 types are linked in `CHANGES_R31.md`.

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
| B7a `Row34R31.subTowerTarget` | PROVED, `subTowerTarget_holds`, `R3CStatementsR31`. NON-VACUOUS, `unarySubTower` in `R3CB7R31Witness`. |
| B7b `Row34R31.graftTarget` | OPEN, deep geometric. Uses `actualPlacement` and the exact certified thinned root. ACTUAL CHILD REEMBEDDINGS NEED `theorem41Strong`. SMOOTH GRAFT NEEDS `actualPlacementSmooth`. |
| B7c `Row34R31.graftPi1Target` | OPEN, deep geometric. `graftPi1Target_of_actual` in `R3CB7ActualPi1` uses `actualRoofComparisonTarget` and `Nonempty ActualRootWords` on the same paste. ACTUAL WHOLE GRAFT NEEDS THEOREM 4.1. |
| B8a `restrictTowerTarget` | PROVED, `restrictTowerTarget_holds`, `R3CInhabit.lean`, using `smoothStageTarget_holds_nov18`. |
| B8s `embeddedShadowStrong` | OPEN, deep geometric. `embeddedShadowStrong_of_actual` uses `actualShadowTarget` and the smooth and π₁ reads. `actualShadowCutsTarget_of_rayAccess` isolates `actualShadowRayAccessTarget`. NON-VACUOUS upper contact and ray separation. ACTUAL INNER CUT AND FULL EMBEDDED SHADOW MISSING. |
| B8c `collarCorrectionTarget` | OPEN, deep geometric. `collarCorrectionTarget_of_actual_tori` uses `actualTorusCorrectionTarget`. The selected chain uses `actualSelectedCollarTarget`. NON-VACUOUS signed right-face flow, actual-stage incidence and complementary local jets. Finite deletion composition is proved in `R3CB8AnnulusPi1`. ACTUAL SHADOW INPUT, CORRECTED ANNULI AND DUAL-SPHERE FAMILY MISSING. |
| B8 step `collarChainStepTarget` | OPEN, finite-family. `matchedSuccessorTarget_of_actual` uses `actualMatchedPortTarget` on the next selected graft. `lastBottom` and `MatchedSuccessor.append` check the exact boundary match and retain earlier entries. ACTUAL PORTCOLLAR AND COLLARCHAIN WITNESSES MISSING. |
| B9 `triangularStageTarget` | OPEN, deep geometric. `triangularStageTarget_of_neighbourhood` uses `triangularNeighbourhoodTarget` in `R3CB9LastTower`. The three spine agreements and carried spine inclusions are proved. ACTUAL COLLARCHAIN INPUT MISSING. |
| B10 `addendumFiveTarget` | OPEN, deep geometric. Reuse `theorem43Strong_of`'s literal carrier and nullity route. TRIANGULARSTAGE ACTUAL INPUT MISSING, PRODUCER `triangularStageTarget`. |
| B7b higher `graftSevenTarget` | OPEN, deep geometric. Fixed canonical branches and agreement through spine depth three. ACTUAL HIGHER WHOLE GRAFT MISSING. |
| B10′ `Row34R31.addendumSevenTarget` | OPEN, deep geometric. Reuses `sevenBranches`, exact compressed upper image and preserved spines. ACTUAL DEPTH-FIVE GRAFT INPUT MISSING, PRODUCER `graftSevenTarget`. |
| `visibleInfiniteBridgeTarget` | OPEN, finite-family. Reuse `R3v2Transfer` on the pinned finite spine. |
| `terminalReductionTarget`, `terminalRow4Reduction` | OPEN, deep geometric. Reuse the verified visible-positive results and `Row4Design.toTerminal` on pinned towers. TERMINAL REEMBEDDING AND INWARD DUAL OUTPUTS MISSING. |
| `rootNormalizationTarget`, `connectedExteriorNormalizationTarget` | OPEN, finite-family. Reuse the marked `B7Theorem42Actual.actualPlacement` for the selected 4.2 topological model. General candidate case remains open. |
| `basedContainmentNoLinkingTarget` | OPEN, finite-family. Reuse `R34Row4R2.CommonWordSystem` and the B7 actual based presentation. ACTUAL COMMON WORD SYSTEM WITH THE REQUIRED MARKS MISSING. |

OPEN rows before R3.1 **19**. OPEN rows after R3.1 **20**. The higher graft now has its own row. Reduction hypotheses within a row do not count again. R3.2 retains its separate A9/B4/B5 ownership.

The R3.1 assembly of Theorems 4.2–4.4 remains conditional. The B8 and B9 reductions whose input is a clean, corrected or matched collar are VACUOUS PENDING ACTUAL INPUT. The pinned branch and top-mark calculations are exercised on a positive port.
