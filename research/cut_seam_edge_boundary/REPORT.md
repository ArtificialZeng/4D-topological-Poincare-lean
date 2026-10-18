# Actual marked boundary charts at attaching circles

Author FINAL PASS for `CutSeamEdgeBoundary.lean`, SHA256 `33ade7616f8a1d5320a40a481272f51ba15501e1a478bdec48067faba15058df`. The complete source compiles with official Lean 4.35.0 and empty diagnostics. Both public declarations were queried against the fresh object; only `propext`, `Classical.choice`, and `Quot.sound` occur. The 5748 actual import-header sources and 5784 tracked source/configuration records were stable, with no forbidden tokens or unresolved imports. Independent review is separate.

The endpoint is exactly the original sphere co-core applied to the original tube-cut disk at a parameter on the circle of the chosen radius. The terminal theorem `exists_edge_boundary_chart` takes only this parameter and the arbitrary sign and endpoint side. It obtains the actual open partial homeomorphism from canonical `CutSeamEdgeChart.exists_edge_halfSpace_chart`; it does not assume a chart or a desired set-membership equivalence.

The entire chart source carries the actual joined three-ball to the nonnegative half-space, the actual marked sphere boundary to the zero-coordinate plane, and the ambient interior to the positive half-space. The final set equality identifies the whole boundary image inside the chart target, including both source and target restrictions. The proof consumes `CutDumbbell.range_sphereBoundary`, an actual ambient frontier identity, and the independently verified generic `HalfSpaceChartBoundary` transport lemmas.

This establishes local boundary flattening at every original attaching-circle point, for both plumbing signs and both ends. It does not cover the other boundary points, construct a global bicollar, prove a Kirby framing comparison, or complete the original four-dimensional theorem.

Reproduce with `python3 research/cut_seam_edge_boundary/verify.py` from the workspace root. Canonical dependencies are the unified 483-module baseline; no research replacement overlay is used.
