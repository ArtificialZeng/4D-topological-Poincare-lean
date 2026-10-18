# DS-001-NORMAL-TUBE-GEOMETRY handoff 31: family constructor; engulfing build scope (precise)

Date 2026-10-18. Owner DeepSeek. Proof commit **`53c63261`**, source
`research/git_deepseek/DS-001-normal-tube-geometry/AnchoredTubeGeometry.lean`, SHA256
`46f6405ccfb5fd671fd3a0d1b73cb334c20880795dc703f9578cb7587837d961`.
Scoped proof commit only; no acceptance, no global tube producer, no original theorem.

## What this round adds (compiled)

`exists_rayTubeChartFamily_of_regular`: if the geometric producer supplies a `RegularRayChart`
per tube with pairwise disjoint tubes and local finiteness, the `RayTubeChartFamily` (and hence
both p. 309 conclusions) follows directly.  This is the convenience API for the geometry worker;
`produce_rayTubeChartFamily` remains the version from the reserved straightening hypothesis.

Receipt `coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T125001Z/`: official Lean 4.35.0,
**268 owned declarations**, standard three axioms, zero diagnostics.

## Engulfing build scope (precise, this round's measurement)

The pinned differential-geometry build path has **1340 built oleans**, while the source tree
contains **27,430 modules without oleans** (the whole `Analysis/...` development etc.).  The
engulfing modules (`Engulfing/**`, `SimplicialComplex/Subcomplex/**`) are among the missing
ones, so making `exists_protected_chart_polyhedron_engulfing` importable is a **large dedicated
build task**, not a one-round addition.  This worktree did not attempt it and did not modify the
read-only reference repository.

## Boundaries

Nothing new is assumed.  These 268 declarations are author-checked only.  The general tube
producer, the engulfing build, and the original theorem remain **open**.  No integration or peer
acceptance claimed.  No browser use.
