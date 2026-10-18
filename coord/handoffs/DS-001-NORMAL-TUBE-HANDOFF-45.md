# DS-001-NORMAL-TUBE-GEOMETRY handoff 45: general straightening non-vacuity

Date 2026-10-18. Owner DeepSeek. Proof commit **`1f1cc671`**, source
`research/git_deepseek/DS-001-normal-tube-geometry/AnchoredTubeGeometry.lean`, SHA256
`d14e663190bbd8806f51db0084d62218e8121c5f16bff2d68320315698e0db3a`.

## What this round adds (compiled)

* `rayStraighteningExists_of_chart`: **any** `RegularRayChart` witnesses the straightening
  hypothesis for its own ray, with its range as the corridor;
* `modelBentProduce_range`: the bent-ray producer instantiated with the chart's **non-universal**
  range as corridor (not just the universal corridor).

So the producer's hypothesis and conclusions are non-vacuous for *any* chart-shaped ray, both
for the straight and bent model instances, with the corridor taken as the chart's range.

Receipt `coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T140624Z/`: official Lean 4.35.0,
**352 owned declarations**, standard three axioms, zero diagnostics.

## Boundaries

The general case — an arbitrary locally flat ray with a prescribed corridor — remains the
unproved frontier (`RayStraighteningExists` for non-chart-shaped rays).  No integration or peer
acceptance claimed.  No browser use.
