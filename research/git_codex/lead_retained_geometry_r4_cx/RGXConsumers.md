# Retained geometry consumer audit

Paths below are relative to `integration/research`. I searched all Lean source
under that tree, including checked-in probes and evidence snapshots, with
`rg --hidden --no-ignore -n -g '*.lean' -g '!**/.lake/**'`. I searched the
exact tokens `RetainedGeometry` and `smooth_regular`, the individual
distinctive field names, chained `.geometry` and `.retainedGeometry`
projections, and R3 placement type names. I resolved generic field names such
as `charts`, `dense`, and `source_eq` against their receiver declarations.

**Result.** No Lean proof projects R3 `regular_eq` or any revision's
`smooth_regular`. R3's declaration of `smooth_regular` is a use of
`geometry.regularCharts` and `geometry.regular`. Its expression is
unchanged in R4, and its domain now means the off-limit set. R2's unconsumed
intrinsic equality still has to be supplied to *construct* its frozen bundle.

## R3 field uses and their R4 status

| File and line | Use | Survives |
| --- | --- | --- |
| `git_codex/lead_placement_contract_r3/source/PlacementGeometryR3.lean:100,101,103,104,106,108,109,110,111,112,113,114,115,116` | Internal field dependencies in the retained structure. `regular_eq` uses `regular` at 108. | Every field expression survives except the right-hand side at 108. |
| `git_codex/lead_placement_contract_r3/source/ControlledSBPlacementTargetR3.lean:14,23,25,26` | Geometry bundle, retained atlas, and declaration of `smooth_regular`. | Yes after the type rename, with the new meaning of the domain at 26. |
| `git_codex/lead_placement_contract_r3/source/PlacementProjectionR3.lean:18,21,22,25` | `hausdorff`, `dense`, and `endPoint` in `retained_not_compact`. | Yes. |
| `git_codex/lead_placement_contract_r3/source/PlacementSanityR3.lean:26,34,35,36` | `attaching_mem` and `endPoint` in the root and non-surjectivity lemmas. | Yes. |
| `git_codex/lead_placement_contract_r3/source/PlacementSanityR3.lean:67,68,75,76` | `charts`, `finiteCharts`, `atlas_eq`, `value_eq`, `source_eq`. | Yes. |
| `git_codex/lead_placement_contract_r3/source/AuditPlacementContractR3.lean:65,81,82,86` | Constructor and named projection audits. | The same checks hold after the name substitution. The old constructor type freeze remains specific to R3. |
| `git_codex/lead_review_placement_r3/dev/probe/ReviewWitnesses.lean:50,58,99,100,104` | `attaching_mem`, `charts`, `finiteCharts`, and the provenance/value lemmas. | Yes after the type rename. |
| `git_codex/lead_casson_actual_retained_chart_family/source/ActualRetainedRegularInclusion.lean:16,17` | Documentation and the standalone intrinsic locus. | The standalone locus and its inclusions survive. Its former description as the R3 field specification is revision-specific. |
| `git_codex/lead_casson_actual_stable_stage_compat/source/ActualStableChartTransport.lean:91,92` | Documentation of the orientation of `finiteCharts`. | Yes. The inputs use the explicit stage atlas. |

The R3 `dev/probe/{PlacementGeometryR3,ControlledSBPlacementTargetR3,PlacementProjectionR3,PlacementSanityR3,AuditPlacementContractR3}.lean`
copies have the corresponding lines and status above. The R3
`lead_obligation_register/{evidence_snapshots,leaf_evidence_snapshots}/codex-3/research/git_codex/lead_placement_contract_r3/source/`
copies of `PlacementGeometryR3.lean:100–116` and
`ControlledSBPlacementTargetR3.lean:14,23,25,26` are historical evidence.
The actual retained-chart-family and stable-stage-compatibility `dev`
copies also have the listed documentation uses.

## Earlier revision declarations and uses

These references use distinct R1 and R2 types. They survive as historical
consumers. Calling them on R4 values requires the exhibited interface bridges.

| File and line | Use | Survives |
| --- | --- | --- |
| `git_codex/lead_placement_contract_r2/source/PlacementGeometryR2.lean:101–114` | Legacy retained geometry, including its intrinsic equality at 109. | The old equality still must hold at its constructor. |
| `git_codex/lead_placement_contract_r2/source/ControlledSBPlacementTargetR2.lean:15,25–28` | The geometry bundle and both smooth fields, with `smooth_regular` at 27. | Yes for R2 values. |
| `git_codex/lead_placement_contract_r2/source/PlacementProjectionR2.lean:42,46,47,50,51` | `hausdorff`, `retained_dense`, `endPoint`. | Same proof after translating the field names and input type. |
| `git_codex/lead_placement_contract_r2/source/PlacementSanityR2.lean:27` | `openAttaching_mem`. | Same proof after translating the field name and input type. |
| `git_codex/lead_placement_contract_r2/source/Theorem51DecompositionR2.lean:26` | Open legacy geometry producer. | The R2 target retains its intrinsic equality. |
| `git_codex/lead_placement_contract/source/PlacementGeometry.lean:189–208` | Separate `SBRetainedGeometry`, including its intrinsic equality at 202. | Legacy declaration. |
| `git_codex/lead_placement_contract/source/ControlledSBPlacementTarget.lean:52,68–71` | Legacy geometry bundle and both smooth fields, with `smooth_regular` at 70. | Yes for R1 values. |
| `git_codex/lead_placement_contract/source/PlacementProjection.lean:66,70,78,82,85,88,89` | Legacy `model`, `model_root`, `hausdorff`, `retained_dense`, and `endPoint`. | Model comparison remains separate in R3/R4. The topological fields have direct R4 counterparts. |
| `git_codex/lead_placement_contract/source/AuditPlacementContract.lean:45,51,64,65,66` | Legacy structure/constructor audit and the projection names above. | Yes for R1 values. |
| `git_codex/lead_review_placement_collar/dev/probe/ReplayPlacement.lean:66,70,78,82,85,88,89` and `ReplayPlacementSafety.lean:45,51,64,65,66` | Historical replays of the R1 field uses and audit. | Same findings as the R1 source. |

The R1 and R2 `dev/probe` copies contain the corresponding lines and status
above. The R2 `lead_obligation_register/leaf_evidence_snapshots/codex-3/research/git_codex/lead_placement_contract_r2/source/`
copy of `PlacementGeometryR2.lean:101–114` and
`ControlledSBPlacementTargetR2.lean:15,25–28` is historical evidence.

## Consumer interface drift

- `git_claude/lead_joint_association/source/JointAssociationTarget.lean:70,73,75–79,89,93,115,116`
  selects raw R2 sibling placements and reads their defining data and tower
  maps. Its producer input still has the full R2 placement type.
- `git_claude/lead_joint_association/source/JointMeetingTarget.lean:113,116–120`
  uses the raw R2 source and its defining quotient. `RGXAdapters` gives a
  typed re-entry point using the same R4 quotient, conditional on the raw
  comparison and the legacy intrinsic equality.
- `git_claude/lead_beta_design/source/ActualBetaDecomposition.lean:20–25,117–122`
  takes R1 defining data. The adapted singleton-fiber theorem keeps the
  original R4 carrier, positive frontier, and beta quotient map.
- `git_codex/lead_row8_local_collar/source/LocalCollarTarget.lean:23,30–32`
  and `LocalAdmissibleCollar.lean:20,88,105` depend on the placement and
  lift types. Their constructions use the chosen local root chart, tower
  map, and frontier. They make no use of the geometry's regular locus.

  The conditional local collar construction is ported to
  `SourceRootChartR4` and `localCollarTargetR4_holds` in
  `source/RGXLocalCollar.lean`.
