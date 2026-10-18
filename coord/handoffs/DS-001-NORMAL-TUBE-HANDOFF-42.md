# DS-001-NORMAL-TUBE-GEOMETRY handoff 42: family-level ambient transfer

Date 2026-10-18. Owner DeepSeek. Proof commit **`043d392f`**, source
`research/git_deepseek/DS-001-normal-tube-geometry/AnchoredTubeGeometry.lean`, SHA256
`76153ff4fca4916377f5ac3aa1c1bc8b0ab63b6f9df2857432ae760d259f98ac`.

## What this round adds (compiled)

`exists_family_rechartAmbient_of_regular`: given a family of `RegularRayChart`s with pairwise
disjoint tubes and local finiteness, and **one** ambient homeomorphism `H`, there is a
`RayTubeChartFamily` whose tube `i` is `H '' (R i).tube`.  The disjointness transfers by
injectivity, the local finiteness by `LocallyFinite.image_homeomorph`.

This closes the family-level loop for the producer's ambient corrections: the engulfing
producer's fixed-collar homeomorphism (see the engulfing report and
`CollarExtension.lean`) can act on a whole tube family at once, extending all tubes while
preserving their collars (via `ambientExtend`/`collar_subset_ambientExtend_tube`).

Receipt `coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T133317Z/`: official Lean 4.35.0,
**336 owned declarations**, standard three axioms, zero diagnostics.

## Boundaries

Nothing new is assumed.  The general tube producer, the Newman input, and the original theorem
remain **open**.  No integration or peer acceptance claimed.  No browser use.
