# Actual adjustable-width flat-cell collar

`formal435/Poincare4D/FlatCellNarrowCollar.lean` constructs a narrower product
collar from an entire-space open embedding φ:E→Z and a width 0<w≤1/2. Here E
is a proper real normed vector space and Z is Hausdorff, so the construction
applies to Euclidean four-space.

The actual global height is `flatCellHeight hφ / (2*w)`. It remains continuous.
Its nonpositive side is exactly the original φ(closedBall(0,1)); its zero level
is exactly the original φ(sphere(0,1)). Its entire closed [-1,1] band is exactly
`φ '' {x | norm x ∈ [1-w,1+w]}`.

The actual product homeomorphism uses radius `1+w*s` for the interval coordinate
s∈[-1,1], with the reference library's radial annulus homeomorphism. The global
height of this point is proved to be exactly s. Both forward and inverse
continuity are established, not supplied as collar assumptions.

The principal bundled API is
`exists_narrow_flatCell_height_collar hφ hw hwHalf`; direct named definitions
and level-set identities are also exported. It can be joined to a genuine
small-width regular-band selection and `RegularCollarPreimage.lean` without
assuming the existence of an actual base height collar.

All fourteen declarations pass transitive `#print axioms` checks on Lean
4.35.0-rc3, using only `propext`, `Classical.choice`, and `Quot.sound`. The actual
build exits 0 with no warnings. See `build.log`, `axioms.log`, `AxiomAudit.lean`,
and `verification.json`. No previously verified module was edited.

This module alone does not select w to avoid a specified singular set, does
not assume or assert that a whole fixed-width band is regular merely because
the central sphere is regular, and does not prove complete Lemma 9.2 or the
Poincare benchmark. The separate regular-band selection must use avoidance of
the **closure** of the singular values by the boundary sphere, yielding a
positive compact margin for a sufficiently small w.
