# Remaining actual paired-collar construction

The composed theorem proves the original complement inclusion's fundamental-group bijectivity from actual paired collars and actual interior normal charts plus a geometric dual. It does **not** construct a collar adapted to every proper immersion.

The ordinary smooth ambient collar is already a proved local-library result, not a missing general existence principle:

* `DifferentialGeometry/Topology/Manifold/BoundaryCollar/InwardField.lean:31`, `exists_smooth_inwardField`, constructs a compactly supported inward field for a compact smooth boundary.
* `BoundaryCollar/UniformInwardFlow.lean:44`, `exists_uniform_boundary_flow_of_inward`, constructs its actual uniform boundary flow.
* `BoundaryCollar/ClosedStripDiffeomorph.lean:10`, `exists_closed_boundary_collar_diffeomorph`, supplies a genuine closed collar and an open initial strip.

The precise extra obligation is **pair compatibility**, not the existence of an unmarked collar. For a neat normal immersion whose double points are away from the boundary, a useful smooth construction would establish a boundary inward field on the source and an ambient inward field whose value along the boundary surface collar is the pushed-forward source field. Flow uniqueness would then give the whole parameter equation `f (d(c,t)) = e(j(c),t)`. Properness/compactness must also exclude all remote source pieces from a sufficiently thin ambient collar; one cannot infer the complete image product equation just from that parameter equation.

The actual missing local lemma is a compatible ambient extension of the prescribed tangent field along the embedded boundary collar, preserving inwardness. An arbitrary inward field from the cited library does not preserve the immersed surface. A differential proof additionally needs genuine neatness/transversality at the boundary; the bare equality `f⁻¹(∂M)=∂N` alone does not supply a transverse inward tangent vector.

A topological paired-collar construction from actual half-space normal charts is an alternative. It must preserve the marked surface through the gluing, rather than applying an unmarked collar theorem and assuming compatibility afterward. Neither alternative is asserted as completed in this batch.
