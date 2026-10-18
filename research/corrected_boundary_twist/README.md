# Actual corrected boundary twist

This is an author-verified research module; independent review is recorded separately when completed. It does not change canonical sources or any previously frozen proof.

`CorrectedBoundaryTwist.lean` works with the actual radius-3 source disk, its entire outer circle, the actual source normal section from `NormalSectionConstruction`, and the actual variable-section push-off from `VariablePlumbingPushOff`.

The explicit normalization is `outerPhase z = z / 3`, and `outerAngle z = phaseCoordinate.symm (outerPhase z)`. These are proved equal to the existing actual `BoundaryTubeMarking.circleCoordinate` formulas. Set

```
exponent negative = if negative then (2 : ℤ) else -2.
```

`normalSection_outer_productTwist` proves the complete normal-disk value, for every outer-circle point and every normal parameter, equals the second coordinate of the existing actual `productTwist` with that exponent. `markingTwist` is a genuine homeomorphism of the whole actual outer solid torus, obtained by conjugating this product twist with the actual outer-circle coordinates.

`whole_outer_marking` is an equality of the entire actual parameter maps:

```
(fun p => sectionPush negative (normalSection negative p.2) (outerSource p.1))
  = outerMark negative ∘ markingTwist negative.
```

In particular, this is not limited to the central longitude or a numerical winding assertion. The left side is definitionally the corresponding boundary value of `CorrectedPlumbingPushOff.correctedPush`; that later alias is not imported, avoiding unnecessary zero-set dependencies.

For nonzero normal parameters, the actual boundary section defines `boundaryNormalPunctured`. Its map is proved equal to the existing `rotatedNormal`, and its actual based normal loop is equal to `normalRotationLoop`. For every positive real starting parameter `0 < a ≤ normalRadius`, `normalWinding_boundaryNormalLoop` computes its winding as the same integer.

This winding is relative to the already fixed product coordinate and its positive `2π` circle orientation. No preferred longitude, relative-intersection invariant, linking invariant, zero-framing result, old/new tube equivalence, or Casson-handle standardness is asserted.

## Frozen dependencies and verification

The frozen source hashes are in `source-freeze.json`. The only raw research dependencies, freshly recompiled in this order by `verify.py`, are:

1. `research/variable_plumbing_push_off/VariablePlumbingPushOff.lean`;
2. `research/normal_section_construction/NormalSectionConstruction.lean`.

The main source then imports only those fresh research objects and the canonical official Lean 4.35 environment, including `Poincare4D.PuncturedNormalWinding` and `Poincare4D.SolidTorusCoordinates`. No author dependency object is used in the final gate.

Run from the workspace root:

```
python3 research/corrected_boundary_twist/verify.py
```

The gate checks the full dependency/source compilation, every one of the 29 named public declarations, forbidden tokens, actual recursively parsed import headers, installed package/configuration files, frozen source hashes, and before/after hashes. Detailed results are in `evidence/verification.json`, with full logs, query list, environment, and before/after hash records in the same directory.
