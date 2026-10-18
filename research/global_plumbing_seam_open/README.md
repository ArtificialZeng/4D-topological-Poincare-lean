# Actual seam open embedding

`Poincare4D.GlobalPlumbingSeamOpen` constructs the openness proof for the actual `GlobalPlumbingSeam.seamMap` across either inner gluing seam of `GlobalSelfPlumbing.Space`.

For every subset of the strict ambient annulus × normal ball, the proof identifies the full image preimage in each of the two defining quotient pieces. The local coordinate is the actual physical plumbing realization followed by the marked signed swap inverse; the outside coordinate translates by the actual marked hole center. The two different ports are excluded by their proved radius and center-distance bounds. Openness follows from continuity of those coordinates and the actual adjunction quotient topology.

The final `isOpenEmbedding_seamMap negative b` combines that open-map proof with the constructed map's continuity and injectivity. There is no open-image hypothesis. This is a chart across the inner seams; it does not assert a rounded compact boundary or identify a global attaching framing.

Build: Lean 4.35.0-rc3, 2518 jobs, exit 0, zero warnings. Both public declarations were audited and use only `propext`, `Classical.choice`, `Quot.sound`. See `verification.json`, `build.log`, and `axioms.log`.
