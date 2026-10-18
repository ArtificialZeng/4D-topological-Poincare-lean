# DS-001-NORMAL-TUBE-GEOMETRY handoff 35: family re-charting interface

Date 2026-10-18. Owner DeepSeek. Proof commit **`1e3c0c49`**, source
`research/git_deepseek/DS-001-normal-tube-geometry/AnchoredTubeGeometry.lean`, SHA256
`ac9e300e0126f4c6ae8e500e835ba62be0a61d380efa24ed119de91a781cb631`.

## What this round adds (compiled)

* `RayTubeChart.rechart`: composing the chart with a model homeomorphism that preserves the
  closed half-space and fixes the center `(1,0)` gives another `RayTubeChart` with the **same
  tube and center** (the half-space conditions and the coverage condition transfer).
* `RayTubeChartFamily.rechart`: doing this per chart preserves the family structure (the tubes
  are unchanged, so disjointness and local finiteness transfer).

This is the interface for the producer's per-chart model-side corrections (collar/transition
adjustments) while keeping the `RayTubeChartFamily` and hence both consumers.

Receipt `coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T125427Z/`: official Lean 4.35.0,
**300 owned declarations**, standard three axioms, zero diagnostics.

## Boundaries

Nothing new is assumed.  The general tube producer, the engulfing build, and the original
theorem remain **open**.  No integration or peer acceptance claimed.  No browser use.
