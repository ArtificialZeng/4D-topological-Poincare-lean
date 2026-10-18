# DS-001-NORMAL-TUBE-GEOMETRY handoff 40: collar-preservation corollaries

Date 2026-10-18. Owner DeepSeek. Proof commit **`f5651d5f`**, source
`research/git_deepseek/DS-001-normal-tube-geometry/AnchoredTubeGeometry.lean`, SHA256
`163b5aa05ac21b2a92859937a98333db4f4f4912c0bfe98bdf280a70c453156d`.

## What this round adds (compiled)

* `RegularRayChart.ambientExtend_agrees_on_collar`: the extended chart agrees with the original
  on a protected collar that `H` fixes.
* `RegularRayChart.collar_subset_ambientExtend_tube`: a collar inside the original tube and
  fixed by `H` is still inside the extended tube.

Together with `ambientExtend` and `ambientExtend_tube`, the collar-extension interface is now
concrete: an ambient homeomorphism fixing a collar (e.g. the engulfing producer's fixed-collar
homeomorphism, `exists_collar_fixing_chart_extension` in
`research/git_deepseek/DS-001-engulfing-build/CollarExtension.lean`) extends a chart's tube
while preserving that collar.

Receipt `coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T133012Z/`: official Lean 4.35.0,
**334 owned declarations**, standard three axioms, zero diagnostics.

## Boundaries

Nothing new is assumed.  The general tube producer, the Newman input, and the original theorem
remain **open**.  No integration or peer acceptance claimed.  No browser use.
