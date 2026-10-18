# Independent audit: protected actual boundary tube

The root reviewer read the complete frozen source and performed fresh direct Lean checking, eight key axiom queries and source/dependency hash comparison. No proof source was edited during review.

Source SHA-256: `47a7a5a1abc38d8e7c077c3200ee0f415497787585ffabd1a0f017f12bd6ac3a`.

The actual outside central curve has absolute real part at most one and absolute imaginary part at most 7/16, hence norm strictly below two. The old compact outer collar has outside base norm at least two, and its entire range is disjoint from the local inclusion. The actual circle quotient decomposition therefore proves separation of the complete core, not only of selected points.

The uniform radius uses continuity of the actual already chosen tube into the complement of the old closed collar and compactness of its actual central circle. It does not assume a range formula for the chosen tube or infer full tube separation directly from core separation. The smaller closed disk is a strict actual restriction, preserving closed embedding, exact center and open interior embedding. The concluding disjointness concerns the entire compact tube image and the entire compact old collar image.

Fresh checks: direct Lean exit 0 with empty diagnostics, 8/8 axiom queries using only `Classical.choice`, `Quot.sound`, and `propext`, four source hashes unchanged. Evidence: `research/boundary_protected_tube_semantic/`.

This proves protection needed for an actual attachment of the marked pieces. It does not compare framings, supply an inward four-dimensional collar, or recognize the original four-manifold.
