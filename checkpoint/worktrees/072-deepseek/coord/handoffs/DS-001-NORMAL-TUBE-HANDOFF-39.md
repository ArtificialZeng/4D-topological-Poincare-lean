# DS-001-NORMAL-TUBE-GEOMETRY handoff 39: ambient chart extension

Date 2026-10-18. Owner DeepSeek. Proof commit **`d2cfbe32`**, source
`research/git_deepseek/DS-001-normal-tube-geometry/AnchoredTubeGeometry.lean`, SHA256
`5eef96b842d1bc69f127fe5336fe512355f4717f6de4bde9a76b955a92a9a003`.

## What this round adds (compiled)

* `RegularRayChart.ambientExtend`: composing a regular ray chart with **any** ambient
  homeomorphism `H` of `M` is again a regular ray chart (`F = H ∘ r.F`, `ray = H ∘ r.ray`).
* `RegularRayChart.ambientExtend_tube`: the new tube is `H '' r.tube`.
* `RegularRayChart.ambientExtend_apply_of_fixed`: where `H` is the identity the extended chart
  agrees with the original.

This is the outside-in dual of `compHom` (model-side) and `targetHom` (tube-fixing): together
the three cover model reparametrization, tube-preserving ambient gauge, and **arbitrary ambient
extension** of the tube.  In particular, the engulfing producer's fixed-collar homeomorphism
(compiled corollary `exists_collar_fixing_chart_extension` in
`research/git_deepseek/DS-001-engulfing-build/CollarExtension.lean`, receipt
`DS-001-ENGULFING/20261018T132409Z`) composes with `ambientExtend` to extend a chart's tube
while preserving the protected collar — the relative-extension interface is now available on
both sides (producer and consumer) modulo the Newman input, which the pinned environment cannot
supply (see the engulfing report; `hnewman` remains an explicit hypothesis, no axiom).

Receipt `coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T132922Z/`: official Lean 4.35.0,
**332 owned declarations**, standard three axioms, zero diagnostics.

## Boundaries

Nothing new is assumed.  The general tube producer, the Newman input, and the original theorem
remain **open**.  No integration or peer acceptance claimed.  No browser use.
