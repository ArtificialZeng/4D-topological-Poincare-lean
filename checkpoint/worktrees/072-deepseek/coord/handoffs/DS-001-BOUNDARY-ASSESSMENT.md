# DS-001 boundary assessment (round 190)

Read-only review of the current DS-001 state (`TARGET.md`, `GAP.md`,
`DS-001-DS002-PRODUCER-PROPOSAL.md`) to state exactly where the bounded work ends.

## What is compiled and consumable

* `TubeAssembly.lean` — the consumer chain (202 owned declarations), including the chart-level
  interface `ChartFamilyData`, the bridge `halfspaceCoordinateOfChart`, `TubeChart.ofChart` and the
  end-to-end `TubeChartProducer.toGlobalIsotopy`;
* L1 (Euclidean compact-obstacle tube) is **complete**: `exists_separating_functional`,
  `halfspace_contains_ball`, `halfspace_disjoint_obstacle`, `exists_halfspace_tube_avoiding`,
  `orthonormalSplitHomeomorph`, `orthComplementHomeomorph`, `halfspaceCoordinateAmbient`,
  `halfspaceCoordinate`, `singleTubeData`, `exists_singleTubeData_avoiding`;
* L2 (axis-aligned Voronoi step) and the topological expansion
  `exists_locallyFinite_open_superset` are compiled;
* the thin output structure `FlatChartFamily M 3 ι` and the bridge
  `FlatChartFamily.toChartFamilyData` / `toGlobalIsotopy` are compiled (`6128717f`);
* non-vacuity: `euclideanChartFamilyData` and `twoSlabChartFamilyData` with their end-to-end
  instances.

## What remains, and why it is research-level

The proposal's steps 3–4 — inhabiting `FlatChartFamily M 3 ι` — require

1. **general position**: from the CX109 proper rays, produce embedded, locally flat, pairwise
   disjoint rays in a 4-manifold (pushing 1-dimensional rays off the 3-dimensional tubes), with
   disjoint normal tubes;
2. **locally flat product charts**: a tubular-neighbourhood theorem for a locally flat proper ray,
   giving `φ i : ↥(U i) ≃ₜ ℝ × ℝ³` on an open `U i` mapping the tube exactly onto a closed
   half-space.

Both are genuine global 4-manifold geometry.  The proposal itself states it "makes no claim that
steps 3–4 are achievable with the current project resources".  I concur: no bounded Lean step in
my scope advances these beyond what the compiled interfaces and L1/L2 already provide, and the
honest statement is that this producer remains **open**, not that it is unreachable.

## What would be a bounded next step if the root wants one

A **conditional** producer is the correct next artifact: a structure carrying exactly the
step-3/4 data (embedded locally flat disjoint rays + product charts + the tube images) with a
theorem `FlatChartFamily`-from-that-structure.  That is bookkeeping over the compiled interfaces
and would not claim the geometry.  Whether to add it is the root's decision; I have not written it
because the registry already records the producer as open and a conditional restatement risks being
read as the geometry itself.
