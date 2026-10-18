# DS-001-NORMAL-TUBE-GEOMETRY handoff 32: two-tube model family

Date 2026-10-18. Owner DeepSeek. Proof commit **`12894159`**, source
`research/git_deepseek/DS-001-normal-tube-geometry/AnchoredTubeGeometry.lean`, SHA256
`79dd6a74a8ab4cb64c949dc1e1e3500ba650fcb8e2cba26db79155a497bdf05d`.
Scoped proof commit only; no acceptance, no global tube producer, no original theorem.

## What this round adds (compiled)

* `modelMirrorFun` / `modelMirrorHomeomorph`: the self-inverse reflection
  `(x₁, x₂) ↦ (-x₁ - 1, x₂)` of the ambient model.
* `modelMirrorRayTubeChart`: the reflected `RayTubeChart` with U = univ, the reflection as chart,
  tube `{x₁ ≤ -1}` (closed), and center `(-2, 0)` normalized to `(1,0)`.
* `modelRegularRayChart_tube`: the straight model chart's tube is the closed half-space.
* `modelTwoTubeFamily`: a genuine `RayTubeChartFamily` over `Fin 2` with **two disjoint closed
  tubes** (`{x₁ ≥ 0}` and `{x₁ ≤ -1}`) and finite local finiteness.  So the family-level path
  (and both p. 309 conclusions via the existing consumers) is non-vacuous with more than one
  tube, not only the single-tube `Unit` instance.

Receipt `coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T125134Z/`: official Lean 4.35.0,
**287 owned declarations**, standard three axioms, zero diagnostics.

## Boundaries

Nothing new is assumed.  These 287 declarations are author-checked only.  The general tube
producer, the engulfing build, and the original theorem remain **open**.  No integration or peer
acceptance claimed.  No browser use.
