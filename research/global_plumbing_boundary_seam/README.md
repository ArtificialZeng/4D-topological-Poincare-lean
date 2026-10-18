# Actual boundary seam open embeddings

`GlobalPlumbingBoundarySeam` constructs a new map with normal coordinate of norm exactly `normalRadius`. Its source is homeomorphic to the actual open planar annulus times the actual normal boundary circle. This source is not contained in the old intrinsic-interior seam source.

The lower branch enters the actual marked local plumbing tube; the upper branch enters the actual translated outside tube. Equality at the central radius is the proved actual quotient coherence. Closed-piece pasting and the actual quotient collision criterion prove continuity and injectivity. The map is proved to land in the actual shared boundary complement.

For an arbitrary relatively open source subset, the full preimages of its image in both compact boundary pieces are identified with continuous coordinate preimages of an ambient open set intersected with the base annulus. Boundary membership near either marked port forces the normal norm to equal the normal radius. Different marked ports are excluded by the actual normal-radius and center-distance bounds. The proved boundary quotient topology therefore gives genuine relative openness. Both the original source map and its product annulus-circle reparametrization are actual open embeddings.

The module also proves exact lower/upper coordinate formulas and coverage of every actual port point with boundary normal norm. It does not assume or assert a full boundary-manifold atlas, smooth rounding, global framing, or an infinite tower manifold.

Frozen source SHA256: `594f1d9e6768d2f03d346fb80d706636f9a5117aaf3c9e2035b342ab54a11afa`.

Lean 4.35.0-rc3 build: 3421 jobs, exit 0, zero warnings. All 55 public declarations were audited and use only `propext`, `Classical.choice`, `Quot.sound`. See `verification.json` and `axioms.log`.
