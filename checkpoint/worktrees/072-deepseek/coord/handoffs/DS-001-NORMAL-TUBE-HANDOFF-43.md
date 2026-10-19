# DS-001-NORMAL-TUBE-GEOMETRY handoff 43: iterated-stage assembly tool

Date 2026-10-18. Owner DeepSeek. Proof commit **`874139ed`**, source
`research/git_deepseek/DS-001-normal-tube-geometry/AnchoredTubeGeometry.lean`, SHA256
`5db57b7002a29072443d2ec5c035eacb0b94e1f1923609a492df9ac0d3b50b20`.

## What this round adds (compiled)

* `RegularRayChart.ambientExtendList`: iterated ambient extension by a finite list of
  homeomorphisms;
* `RegularRayChart.ambientExtend_ambientExtend_tube`: the iterated tube is the double image;
* `RegularRayChart.collar_subset_iterated_tube` (two steps) and
  `collar_subset_ambientExtendList_tube` (any finite list): a collar fixed pointwise by every
  homeomorphism of the list stays inside the tube of the iterated extension.

This is the finite-stage assembly tool for the normal-tube producer: each stage step (from the
DS-005 compact-collar bridge) extends the chart; a collar fixed at every stage remains in the
final tube.  The infinite-stage case is where the `CoherentOpenStages`/`assemble` layer and the
ray geometry (`RayStraighteningExists`) remain.

Receipt `coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T140327Z/`: official Lean 4.35.0,
**349 owned declarations**, standard three axioms, zero diagnostics.

## Boundaries

Nothing new is assumed.  The general tube producer, the Newman input and the original theorem
remain **open**.  No integration or peer acceptance claimed.  No browser use.
