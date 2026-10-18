# A genuine outer product collar in the global raw plumbing quotient

Source: `formal435/Poincare4D/GlobalPlumbingCollar.lean`, namespace
`Poincare4D.GlobalPlumbingCollar`. Neither the frozen global self-plumbing
module nor its local primitive is modified.

For `OuterTorus = sphere(0,3) × closedBall(0,1/8)` and `t ∈ [0,1]`, the
actual map is

```text
collar σ ((z,w),t) = outsideInclusion σ ((1−t/3) • z,w).
```

`norm_collarBase` proves its base norm is exactly `3−t ∈ [2,3]`.
Triangle inequalities place every value in the literal two-hole outside
base. `isClosedEmbedding_collar` proves the actual product map is a
closed embedding, and `collarHomeomorph` identifies its image with the
product. `collar_zero` is exact agreement with the previously constructed
outer marking. `disjoint_collar_localInclusion` proves the whole collar
misses the entire local crossing-piece image, using the actual quotient
collision criterion.

The neighborhood property is proved, rather than included in a collar
structure as input. Define `outerOpen` in the outside piece by
`2 < norm(base)`. Its image `outerNeighborhood σ` in the quotient is open:
`preimage_outerNeighborhood` calculates its full quotient-map preimage
as `Sum.inr '' outerOpen`. The child component has empty preimage because
the gluing ports have base norm at most `1+1/4 < 2`. Thus quotient
coinduction and openness of the disjoint-sum inclusion prove
`isOpen_outerNeighborhood`.

For a point with base norm `n ∈ (2,3]`, the actual inverse radial
coordinates are `z=(3/n) • base` and `t=3−n ∈ [0,1]`. These are checked in
`outerOpen_subset_range_collarOutside`, which yields
`outerNeighborhood_subset_range_collar`. Every outer-marking point is in
this open set. The final theorem
`outerMark_subset_interior_range_collar` therefore proves that the collar
image contains an open neighborhood of the entire marking.

This constructs the product collar relative to the original outer
marking inside the actual compact Hausdorff raw plumbing quotient. It
does not assert a global four-manifold structure, a rounded seam atlas,
the `S¹ × D³` normal form, or a zero-framing comparison with the source's
marked kinky-handle pair. It adds none of those statements as fields.

Verification: independent `lake build Poincare4D.GlobalPlumbingCollar`,
2517 jobs, exit 0, zero warnings. All 23 public declarations are audited
in `AxiomAudit.lean`; `axioms.log` contains only the standard
`propext`, `Classical.choice`, and `Quot.sound`, without `sorryAx`.
`verification.json` records the source hash and check metadata.
