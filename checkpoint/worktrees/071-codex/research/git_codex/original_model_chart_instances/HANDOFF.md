# CX-ORIGINAL-MODEL-CHART-INSTANCES handoff

Proof SHA: `0160b5d249e385d55ff75dce3e797c0a63335c5b`.
Author: Codex / actual_boundary_rlp. Status: AUTHOR_VERIFIED.

## Ready API

Prepend
`/Users/zeng/Lean4D-worktrees/codex/research/git_codex/original_model_chart_instances/objects`.
Import `OriginalModelChartInstances`; namespace `LashofOriginalModelChartInstances`.

- `twoToEuclidean4`, `threeToEuclidean4`: actual continuous linear equivs
  from the original model product spaces, preserving their existing norms.
  `.toHomeomorph` supplies the target transport consumer.
- `twoChartedSpace M`, `threeChartedSpace M`: explicit legitimate charted
  structures from original `[ChartedSpace Poincare4D.Euclidean4 M]`.
- `euclideanChartedSpaceOnTwo`, `euclideanChartedSpaceOnThree`: reverse
  model structures on the original product type for source/model transport.

No global instances or replacement TopologicalSpace were introduced. The
standard E4 is the original `Poincare4D.Euclidean4` abbreviation in
BasicTopology.lean:26. One-handle source already equals this type.

## Validation and provenance

Official Lean 4.35.0, exact successful receipts OriginalModelChartInstances-002
and ConsumerSmoke-002, exit 0 / zero warnings. Seven public definitions:
propext, Classical.choice, Quot.sound only. Seven concrete smoke examples
verify original M/Q model isos and actual differential squares plus both
model-source atlas combinations. Exact source hashes are in author-verification.json.
Warnings in earlier runs were removed using existing instance_reducible and
ordinary proof-local let conventions; the warning-only runs are retained.

These are concrete adapters of EXISTING mathlib ofFinrankEq,
Homeomorph.chartedSpace and ChartedSpace.comp, not new geometric theorems.
Root consumes them in chart_handle_comparison. No claim of general-source B,
smoothing, DET or full Poincare closure. No old source or shared bank edited.
