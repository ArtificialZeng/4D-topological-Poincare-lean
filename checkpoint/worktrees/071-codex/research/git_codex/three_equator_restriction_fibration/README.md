# Original three-equator restriction fibrations

The two exact actual restrictions from `threeSecondNegative` and `threeSecondPositive` to `threeSubEquator` now have unconditional Kan fibration proofs, preserving the original `LashofThreeHandleGeometry.Space`, original spatial-germ quotient and exact carrier definitions from `ThreeEquatorTargets`. The only endpoint parameters are `Q : Type`, `[TopologicalSpace Q]`, `[T2Space Q]`.

Import `ThreeEquatorRestrictionFibration`. Endpoints:

- `LashofThreeEquatorRestrictionFibration.negative_restriction_fibration`
- `LashofThreeEquatorRestrictionFibration.positive_restriction_fibration`

No extra normal-space framework was required: the previously proved compact-product cofinality accepts arbitrary compact angular sets. The proof uses actual semicircles and their two-point equators as these angular sets, consumes the completed original two-half lifting theorem, and thins one of its free coordinates to zero. The other ambient angular normal coordinate remains present.

`ThreeEquatorCoordinates` constructs the whole-space homeomorphism `(x,y) ↦ (tail x,(x₀,y))`, proves the original Euclidean tail norm agrees precisely on `x₀=0`, and proves exact images of the two literal second-coordinate cuts and subequator. Those image results are reusable for their differential comparisons.

Official Lean 4.35.0: two modules, zero final warnings, 17 terminal/private-helper axiom queries, only propext/Classical.choice/Quot.sound. No original previous source was modified. Exact receipts and source hashes are in author-verification.json; development errors are retained, not counted as successful evidence.

Next consumer: original threeEquator differential comparison via the second-coordinate closed cover. The two half differential comparisons and subequator differential comparison remain separately owned work. These fibrations alone do not establish that comparison, S2 or the final Poincare theorem.
