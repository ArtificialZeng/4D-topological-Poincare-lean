# `RGAConsumers.md` — Audit of `RetainedGeometry` fields and `smooth_regular` across `integration/research`

Method: exhaustive Python/git scan of all non-`dev/`, non-`build/`, non-snapshot `.lean` files under
`/Users/zeng/Lean4D-worktrees/integration/research` (re-verified independently on 2026-11-21; unrelated
occurrences of `smooth_regular` in `lead_h1_i3_*` / `actual_regular_level_smooth_transport` and
`.geometry` in `lead_gpl_*` / `actual_inserted_prescribed_integer` / `actual_supported_outer_clip_zero_family`
belong to other structures and are excluded).

## Summary Verdict

**Confirmed independently:** ZERO downstream consumers anywhere under `integration/research` read
`RetainedGeometry.regular`, `regular_eq`, `regularCharts`, `regularManifold`, `regular_chart_eq`,
`retained_regular`, `retained_smooth`, or `SourcePlacement.smooth_regular`. Every downstream consumer
use of `RetainedGeometry` / `SourcePlacement` survives the R3 → R4 change
(`regular_eq : regular = (D.q '' D.limitSet)ᶜ`) **unchanged**.

## 1. Contract Definition, Projection, Sanity, and Audit Files (R1 / R2 / R3)

| File : Line | Symbol / Field Used | Role | Survives R3 → R4 unchanged? |
|---|---|---|---|
| `research/git_codex/lead_placement_contract_r3/source/PlacementGeometryR3.lean:95-116` | `structure RetainedGeometry` (all 17 fields, incl. `regular_eq` at L108) | Frozen R3 definition (unmodified; superseded by `RetainedGeometryR4`) | Replaced by `RGAStatements.RetainedGeometryR4` (only L108 changes) |
| `research/git_codex/lead_placement_contract_r3/source/ControlledSBPlacementTargetR3.lean:14,25-26` | `SourcePlacement.geometry : RetainedGeometry`, `smooth_regular` | Frozen R3 definition | Replaced by `RGAStatements.SourcePlacementR4` (same `smooth_regular` type on `regular`) |
| `research/git_codex/lead_placement_contract_r3/source/PlacementProjectionR3.lean:18,21,22,25` | `S.geometry.hausdorff`, `S.geometry.dense`, `S.geometry.endPoint` | Proves `SourcePlacement.retained_not_compact` | **YES — verbatim** (ported to `RGASanity.SourcePlacementR4.retained_not_compact`) |
| `research/git_codex/lead_placement_contract_r3/source/PlacementSanityR3.lean:26,34-36` | `S.geometry.attaching_mem`, `S.geometry.endPoint` | Proves `root_not_stage_frontier`, `no_surjective_K_map` | **YES — verbatim** (ported to `RGASanity`) |
| `research/git_codex/lead_placement_contract_r3/source/PlacementSanityR3.lean:65-76` | `R.charts`, `R.atlas_eq`, `R.finiteCharts`, `R.source_eq`, `R.value_eq` | Proves `chart_has_finite_origin`, `finite_chart_agrees` | **YES — verbatim** (ported to `RGASanity`) |
| `research/git_codex/lead_placement_contract_r3/source/AuditPlacementContractR3.lean:65,81-82,86` | `RetainedGeometry.mk`, `.source_eq`, `.value_eq`, `.atlas_eq`, `.regular_chart_eq` | R3 self-audit (checks frozen R3 bytes/types) | Frozen R3 audit; R4 audited by `RGAAudit.lean` |
| `research/git_codex/lead_placement_contract_r2/source/PlacementGeometryR2.lean:101-114` | `structure PlacementContractR2.RetainedGeometry` (`regular_eq` at L109) | Legacy R2 definition | Legacy R2 frozen; see DEFECT #9 note below |
| `research/git_codex/lead_placement_contract_r2/source/ControlledSBPlacementTargetR2.lean:15,25-28` | `retainedGeometry`, `smooth_retained`, `smooth_regular` | Legacy R2 definition | Legacy R2 frozen; see DEFECT #9 note below |
| `research/git_codex/lead_placement_contract_r2/source/Theorem51DecompositionR2.lean:26` | `Nonempty (RetainedGeometry D)` | Legacy R2 target definition | Legacy R2 frozen |
| `research/git_codex/lead_placement_contract_r2/source/PlacementProjectionR2.lean:42,46,47,50-51` | `.hausdorff`, `.retained_dense`, `.endPoint` | Proves R2 `retained_not_compact` | **YES — unchanged** (reads only non-`regular` fields) |
| `research/git_codex/lead_placement_contract_r2/source/PlacementSanityR2.lean:27` | `.openAttaching_mem` | Proves R2 `openAttaching_interior` | **YES — unchanged** |
| `research/git_codex/lead_placement_contract/source/PlacementGeometry.lean:189-208` | `structure SBRetainedGeometry` (`regular_eq` at L202) | Legacy R1 definition | Legacy R1 frozen |
| `research/git_codex/lead_placement_contract/source/ControlledSBPlacementTarget.lean:52,67,70-72` | `retainedGeometry`, `smooth_retained`, `smooth_regular` | Legacy R1 definition | Legacy R1 frozen |
| `research/git_codex/lead_placement_contract/source/PlacementProjection.lean:66,70,78,82,85,88-89` | `.model`, `.model_root`, `.hausdorff`, `.retained_dense`, `.endPoint` | Proves R1 projection/non-compactness | **YES — unchanged** |
| `research/git_codex/lead_placement_contract/source/AuditPlacementContract.lean:45,51,64-66` | `SBRetainedGeometry.mk`, `.model_root`, `.retained_dense`, `.endPoint` | R1 self-audit | Frozen R1 audit |

## 2. Downstream Consumers of `SourcePlacement` / `SBDefiningData`

| File : Line | Contract Version Imported | `RetainedGeometry` / `smooth_regular` fields read | Survives R3 → R4 unchanged? |
|---|---|---|---|
| `research/git_codex/lead_row8_local_collar/source/LocalCollarTarget.lean:23,30` | R3 `SourcePlacement G` | **NONE** (reads `S.defining.{K, positiveFrontier}`, `S.intoTower`) | **YES — unchanged** (modulo R3 → R4 type name) |
| `research/git_codex/lead_row8_local_collar/source/LocalAdmissibleCollar.lean:20` | R3 `SourcePlacement G` | **NONE** (reads `S.defining.{K, positiveFrontier, Retained}`, `S.intoTower`, `S.embedding`, `S.boundary_meet`) | **YES — unchanged** |
| `research/git_claude/lead_joint_association/source/JointAssociationTarget.lean:70,115` | R2 `SourcePlacement` | **NONE** (reads `P.tree`, `P.defining`, `P.intoTower`) | **YES** once retargeted to R4; adapting into frozen R2 re-exposes R2 `regular_eq` (see `RGAAdapters.lean`) |
| `research/git_claude/lead_joint_association/source/JointMeetingTarget.lean:113` | R2 `SourcePlacement` | **NONE** (reads `source.tree`, `source.defining`, `source.defining.Retained`) | **YES** once retargeted to R4; same DEFECT #9 remark |
| `research/git_claude/lead_beta_design/source/ActualBetaDecomposition.lean:20` | R1 `SBDefiningData` | **NONE** (`RetainedGeometry` is not even referenced; reads only `D.K`, `D.positiveFrontier`, `D.closedAttaching`, `D.Retained`, `D.openAttaching`) | **YES — unchanged** |
| `research/git_codex/lead_beta_interior_conditions/source/BetaIntFromFields.lean:8,11,22,51` | R1 `SBDefiningData` | **NONE** (reads `D.region`, `D.nested`, `D.finiteModel 0`, `D.finite_root 0`, `D.q`, `D.closedAttaching`) | **YES — unchanged** |
| `research/git_codex/lead_beta_sphere_bridge/source/BetaRecognitionAdapter.lean:13` | R1 `SBDefiningData` | **NONE** (reads `D.Retained` only) | **YES — unchanged** |
| `research/git_codex/lead_section10_request_bridge/source/PlacementAliasR2.lean:6` & `RequestBridgeTarget.lean:119` & `PlacementRequestDiagram.lean:19-71` | R2 `SourcePlacement` (via `PlacementAliasR2`) | **NONE** (reads `I.source.tree`, `I.source.defining.Retained`, `I.source.intoTower`) | **YES** once retargeted to R4 |
| `research/git_claude/lead_h2_export_r5/source/H2R5PortBridgeTarget.lean:121` & `lead_h45_design/source/H45Target.lean:48-70` | R2 `SourcePlacement` (via `PlacementAlias`) | **NONE** (reads `I.source.defining.Retained` via `placementOf`) | **YES** once retargeted to R4 |

## 3. Producer / Whitehead-End-Regularity Packets (Non-Consumers)

These packets were built solely to prove the old R3 intrinsic `regular_eq` (`actualRegularLocus = offLimit`)
and are not downstream consumers of `RetainedGeometry`:

- `lead_casson_actual_retained_chart_family/source/ActualRetainedRegularInclusion.lean:16-17,20,63` (defines `actualRegularLocus`, proves `Retained ⊆ actualRegularLocus`) — **retained as sanity/comparison only**; `RetainedGeometryR4` no longer requires the reverse inclusion.
- `lead_casson_actual_stable_stage_compat/source/ActualStableChartTransport.lean:91` (comment only; builds `finiteChart`, `retainedCharts`, `retainedManifold`) — **survives unchanged** and feeds T2 directly.
- `lead_casson_actual_off_limit_smooth_atlas/source/ActualOffLimitRegular.lean:60,74` (proves `offLimit ⊆ actualRegularLocus` and off-limit smooth atlas) — **survives unchanged** and closes T2 directly.
- `lead_casson_actual_end_punctured_neighborhoods`, `lead_casson_actual_frontier_charts_at_regular_ends`, `lead_casson_actual_unary_end_intrinsic_obstruction`, `lead_casson_actual_unary_shell_group_persistence`, `lead_casson_actual_whitehead_outer_reflection` (all reference `actualRegularLocus`, trying to exclude collapsed ends from `actualRegularLocus`) — **no longer on the critical path** under R4.
