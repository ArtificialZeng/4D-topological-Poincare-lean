# Row 4 Leaves After Revision R2 Repair (`LEAVES_AFTER.md`)

All 14 leaves of `Poincare4D.Row4Design.R2.row4_of_leaves` (plus `terminalRow4Reduction`), verified against
`integration` (`32ca0c1273`) and this scope (`source/R4AStatements.lean`, `source/R4AInhabit.lean`):

| Node | Exact leaf name (`Poincare4D.Row4Design.R2.*`) | Status | Proof / remaining blockers |
|---|---|---|---|
| B7a | `subTowerTarget` | **PROVED** | `R4AInhabit.lean:subTowerTarget_holds` (via `B7A.topologicalSubTower`, `lead_b7_topological_subtower/source/B7TopologicalSubTower.lean`); block-interior smoothness in `actualSubTower_block_interior_smooth` (`B7A.into_block_interior_smooth`). |
| A9 | `a9Target` | OPEN | Unchanged (`= Row4Design.a9Target`). Algebraic pairing done (`R4DAssembly.Row3WhitneyDual.toOutput`); GPL windows done (`GPLRow4CompressionWindows.compressionCoreWindows_holds`); two-sided compression tube refuted (`GPLRow3OutwardTube.lean`, DEFECT #6). |
| B4a | `lemma31MovesTarget` | OPEN | Unchanged. Casson/Whitney moves in `Complement Q` not yet assembled. |
| B4b | `geometricDualNegligibleTarget` | OPEN | Unchanged. Loop avoidance (`GPLSupported.loopAvoidanceTarget_holds`) and global disk transversality (`GPLGlobalResult.globalDiskTransversality_holds`) proved; tubing into geometric duals open. |
| B5 | `towerNeighbourhoodTarget` | OPEN | Unchanged. Smooth plumbed tubular neighbourhood of moved cores open. |
| B7b | `graftTarget` | OPEN | Repaired (D1+D2). Topological `m = 2` graft + `AgreesUpTo 2` inhabited on actual `P, J, C` (`R4AInhabit.actualGraft` from `B7Theorem42Actual.actualPlacement`); open: `actualPlacementSmoothHypothesis` (`I.IsSmooth`), general `m` (`m = 4`), arbitrary `P, J`. |
| B7c | `graftPi1Target` | OPEN | Repaired type (D1+D2). Actual upper access (`B7Theorem42ActualAccess.sourceBasedUpperImage_le`), child `LocalNegligible` (`B7ExteriorComparison.theorem42_child_localNegligible`), and roof retraction (`B7WholeExteriorRoof.actualRestrictedDeformation`) proved; global amalgamated `π₁` (DEFECT #8a) and full `CommonWordSystem` open. |
| B8a | `restrictTowerTarget` | OPEN | Unchanged. `SmoothStage` exists (`Nov18SmoothStageClosed.smoothStageTarget_holds_nov18`); `SmoothEmbedding4 (stageMap ...)` open. |
| B8s | `embeddedShadowStrong` | OPEN | Unchanged. |
| B8c | `collarCorrectionTarget` | OPEN | Unchanged. |
| B8 | `collarChainStepTarget` | OPEN | Unchanged (`collarChainTarget` reduces to `cleanCollarStrong` + step via `R4DAssembly.collarChainTarget_of`). |
| B9 | `triangularStageTarget` | OPEN | Unchanged. |
| B10 | `addendumFiveTarget` | OPEN | Unchanged. |
| B10′ | `addendumSevenTarget` | OPEN | Repaired type (D1+D2); conclusion unchanged (`∃ R : Reembedding G 6, ...`). |
| Term | `terminalRow4Reduction` | OPEN | Unchanged (separate from `row4_of_leaves`). |

Proved internal assembly reductions: `R4AAssembly.theorem42Strong_of`, `theorem44Strong_of`, `row4_of_leaves`
(and `R4AInhabit.row4_of_remaining_leaves` discharging B7a, leaving 13 open leaves for the six `Thm51Rows34.R2` Row 4 targets).
Row 3 prerequisites already proved in `integration`: `R2.r2_lowSpinePi1Target_holds`, `R2.r2_secondMeridianNullTarget_holds`,
`R2.r2_row3OutputTarget_holds` (`lead_rows34_row3_r2/source/R3v2Transfer.lean`).
