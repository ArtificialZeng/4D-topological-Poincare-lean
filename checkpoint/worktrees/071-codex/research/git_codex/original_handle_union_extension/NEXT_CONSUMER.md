# Actual-family consumers after the original closed-union comparison

This is a bounded source/API inspection followed by the now-completed point
consumer. It does not claim a global immersion or smoothing theorem.

## Original-goal-first point parameter

For a nonparametric immersion, the comparison is used with `P = Δ[0]`.
Its simplicial homotopy has an actual degree-one formal germ. The existing
`coordinateHomeomorphI` identifies the original one-simplex parameter with the
original unit interval, including its endpoints. Therefore the nonparametric
consumer does not require a general prism triangulation theorem.

This bridge is now proved in
`research/git_codex/point_relative_representatives/`, proof
`46ae55feec2342b08bd1d54b0c9c8308b7d2c497`.
`exists_two_union_representatives` and `exists_three_union_representatives`
produce original regular/formal representatives, a common old spatial
neighborhood, and a common open whole-zero-section source preserving all of
the old interval homotopy. Their compatibility uses the actual constant maps
from the original zero-simplex parameter to `0` and `1`.

This removes the point-family extraction issue. It does not itself establish
that the original open topological manifold possesses the globally compatible
attachment/exhaustion data needed for the induction. Such a producer must not
silently assume a global PL, smooth, or handle structure absent from the
original theorem. Root owns that original-manifold consumer.

## Separate positive-dimensional parameter obligation

The existing abstract finite/prism APIs do not, by themselves, realize a
simplicial family as a continuous family on the original parameter product.
For general `m`, a first precise geometry obligation is the affine map

```text
prismParameter m i : Parameter[m+1] → Parameter[m] × I
  z ↦ (parameterMap (σ i) z, simplexTime (the i-th top prism simplex) z).
```

It needs its actual closed-range homeomorphism, a finite closed cover of the
whole product, and pairwise overlap face factorizations on the original
physical points, including all nonadjacent pairs. With simplex coordinates
`x`, the i-th range is

```text
sum(j > i, x[j]) ≤ t ≤ sum(j ≥ i, x[j]),
```

and the inverse splits the i-th coordinate into
`sum(j ≥ i, x[j]) - t` and `t - sum(j > i, x[j])`.
The `m = 0` case must be included rather than inferred from an empty index
range. Mathlib's `SSet.prodStdSimplex₁` enumeration, `nonDegenerateEquiv`, and
filtration APIs supply abstract simplices and adjacent face equations; the
original topological parameter geometry is a different statement.

`BoundaryCylinder` provides the already-used direction from physical family
data to the abstract cylinder. `MappingParameters` supplies an abstract
internal-hom comparison. Neither is a free inverse realization theorem.

## Reuse actual pasting, do not duplicate it

The actual formal finite closed-cover representative gluing already exists:
`research/git_codex/formal_closed_pasting/ClosedRepresentativePasting.lean`,
`PunctureSmoothing.Microbundle.HornSpatial.glue_finite_closed_representatives`.
It takes original pullback bundle-map representatives and open whole-section
compatibility data on pairwise overlaps. `FormalHornGermRepresentatives`
shows the corresponding germ-to-representative pattern for horns.

`FormalParameterDescent.eq_of_finite_closed_cover` instead compares two
already-global germs; it is not itself the representative existence theorem.
Actual regular finite family pasting exists in
`finite_parameter_family_pasting/FiniteParameterFamilyPasting.lean`.
DeepSeek's separately assigned DS052 handles the regular finite-parameter
common-germ descent; no part of that task was duplicated here.

Source mapping: `comparison_lifting/SourceContract.md` and
`FiniteHandleConsumer.md`; Lashof Aarhus notes pp. 292, 294–296, 305–306.
The local PDF is
`research/parallel_codex/open_smoothing_source/sources/lashof_aarhus1970_pp282_355.pdf`.
