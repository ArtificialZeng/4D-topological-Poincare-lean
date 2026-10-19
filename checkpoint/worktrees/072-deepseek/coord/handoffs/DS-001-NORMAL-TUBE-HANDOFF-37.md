# DS-001-NORMAL-TUBE-GEOMETRY handoff 37: family-to-anchored bridge

Date 2026-10-18. Owner DeepSeek. Proof commit **`3c4ed779`**, source
`research/git_deepseek/DS-001-normal-tube-geometry/AnchoredTubeGeometry.lean`, SHA256
`cb3492792e0545c405b200a8b9c2565ab5440715178dc927485864c20796d13f`.

## What this round adds (compiled)

`RayTubeChartFamily.toAnchoredFlatChartFamily` (with the local finiteness of the chart domains
as an explicit hypothesis) and the family center lemmas
(`RayTubeChartFamily.center_mem_tube`, `center_mem_D`, `center_mem_interior_D`): every
`RayTubeChart` carries the center data, so a tube family is also an `AnchoredFlatChartFamily`
and the anchored center/disc lemmas are available for any family.

Receipt `coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T125617Z/`: official Lean 4.35.0,
**324 owned declarations**, standard three axioms, zero diagnostics.

## Boundaries

The chart-domain local finiteness is an explicit hypothesis of the bridge (the family's own
local finiteness is about the tubes).  Nothing new is assumed.  The general tube producer, the
engulfing build, and the original theorem remain **open**.  No integration or peer acceptance
claimed.  No browser use.
