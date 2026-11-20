# LEAD-R16-H1-I2-CLOSE lane status

Integration HEAD checked: `32ca0c1273`. All target proofs are already integrated. Paths in the table are relative to integration's `research/git_codex/`.

| Statement | Accepted theorem | Source | Integration commit |
| --- | --- | --- | --- |
| `SeedTarget U` | `seedTarget_holds` | `lead_h1_arc_site/source/ARCSeedTarget.lean:49` | `c96b5f73a7` |
| `NeatMoveTarget U` | `neatMoveTarget_holds` | `lead_h1_arc_neat_moves/source/ARCNeatMoves.lean:79` | `f5c2eff7d0` |
| `JoinedTipsTarget U` | `joinedTipsTarget_holds` | `lead_h1_arc_joined_tips/source/ARCJoinedTips.lean:51` | `653a1ed6af` |
| `EndTarget U` | `endTarget_holds` | `lead_h1_arc_endpoint_preparation/source/ARCEndpointPreparation.lean:99` | `af2242a4d2` |
| `ConnectorTarget U` (T1) | `connectorTarget_holds` | `lead_h1_arc_actual_connector/source/ARCActualConnector.lean:156` | `d94879318b` |
| `AssemblyTarget U` (T1) | `assemblyTarget_holds` | `lead_h1_arc_final_assembly/source/ARCAssembly.lean:180` | `a2a979ed8e` |
| `ArcSiteLeaf U` (T2) | `arcSiteLeaf_holds` | `lead_h1_unconditional_arc_i2/source/H1ArcI2Unconditional.lean:19` | `86c450a654` |
| `∀ R : OriginalRealization U, i2GeometryW R` (T3) | `i2GeometryW_holds` | `lead_h1_unconditional_arc_i2/source/H1ArcI2Unconditional.lean:23` | `86c450a654` |

The first six producers are in `Poincare4D.H1.Handle.H1I2.ARCTransport`.
The two closure theorems are in `Poincare4D.H1.Handle.H1I2`. No residual hypotheses remain.

- The accepted arc proof applies `arcSiteLeaf_of_connector_assembly` to the connector and assembly suppliers. Its endpoint and joined-tip consumers apply `arcSiteLeaf_of_neat_transport` with the seed, neat move, joined-tip and endpoint suppliers. The older `ReachTarget` follows from `reachTarget_of_joinedTips` in `lead_h1_arc_site/source/ARCTransportReach.lean:88`, with the `MoveTarget U` premise built into that older frozen statement. The accepted neat-frontier route uses `NeatMoveTarget U`.
- The geometry proof applies `i2GeometryW_of_arc` to the original realization and the closed arc leaf. It supplies `disjointPaths_holds`. The routing reduction uses `networkLeaf_of_injectiveRouting` with `netInjectiveRouting_of_disjointPaths`, the composition packaged as `networkLeaf_holds'`. The graph reduction uses `graphReplacementLeaf_holds` and `componentTransferLeaf_of_graphReplacement`, the composition packaged as `componentTransferLeaf_holds_unconditional`.
- The November 18 connector and assembly task records in `coord/resumptions/20261118-return` both report exit 0. The connector producer in the codex worktree and the assembly producer in codex-arc-assembly have counterparts in the accepted integration commits. The November 18 `CURRENT.md` separately records integration of both downstream closures and the original successful audit.
- The older `lead_h1_i2_geometry/source/H1I2Arc.lean` contains a draft with the same leaf declaration name. The accepted owner of T2 is `H1ArcI2Unconditional`.
