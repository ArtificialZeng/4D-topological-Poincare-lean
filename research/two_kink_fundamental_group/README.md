# Actual two-kink fundamental group and its two geometric generators

The seven proof sources construct, without additional geometric hypotheses,

```lean
freeGroupEquivActual (sign : Bool → Bool) :
  FreeGroup Bool ≃*
    FundamentalGroup (TwoKinkPlumbing.Space sign) (actualBasepoint sign)
```

The basepoint is the actual core image of zero on the real source interval. The terminal theorem `freeGroupEquivActual_generator_loop sign k` sends `FreeGroup.of k` to the class of the explicitly constructed `actualBasedLoop sign k`. Its middle arc is exactly the previously constructed `TwoKinkCoreCircles.loopPath sign k`, as proved by `actual_middle_arc`. The complete free-group isomorphism establishes generation and absence of additional relations; disjointness of the two circles alone is not used as a substitute for this proof.

## Actual cover and topology

`PinchedIntervalCover` works on the canonical `TwoKinkCoreGraph.PinchedInterval`, with its existing quotient topology and exact two-pair relation. The real bridge coordinate is the quotient descent of `max (-1/2) (min (1/2) s)`. It is constant on both identified pairs. Its inverse images of `(-∞,1/4)` and `(-1/4,∞)` are the actual two open subsets. The full quotient preimages are proved to be exactly `s<1/4` and `s>−1/4`; both quotient-image formulas and their complete cover are established.

The overlap has an actual homeomorphism from `Ioo (-1/4) (1/4)`. The inverse reads the descended bridge coordinate. The right inverse is verified on every quotient representative, where overlap membership excludes all identified endpoints and forces the original source point into the bridge. Actual contractibility and simple connectivity follow from this real interval.

## Actual circle equivalences

`PinchedIntervalSides` restricts the genuine quotient map to the preimage of each proved open subset. The restricted map is proved to be quotient by Mathlib's open-restriction theorem. The left endpoint motion is linear interpolation from `s` to `min (-1/2) s`; the right motion interpolates to `max (1/2) s`. All intermediate points stay in the source interval and the selected open subset. The exact fiber relation is checked at every time: the other double pair is excluded by side membership, and both points of the relevant double pair are fixed.

The descended motion uses representatives only to define the function. Its representative independence is proved, and joint time/space continuity follows from `IsQuotientMap.continuous_lift_prod_right`. It is not inferred from separate continuity at fixed times.

`PinchedIntervalCircleSides` maps a unit interval to each actual unit-length source segment, descends its identified endpoints to `loopCircle`, and defines the inverse circle coordinate by the explicit clamp and reduction modulo one. The two composite equations are verified; the descended motion provides the other inverse homotopy. Thus `circleSideEquiv k` is a derived actual homotopy equivalence. No circle-equivalence or deformation-retraction field is supplied as a hypothesis.

## Basepoint and geometric correspondence

`PinchedIntervalConnectors` proves side path connectivity from the constructed homotopy and circle paths. The common basepoint is the quotient of real zero. The connector is the real segment from zero to the nearest identified endpoint, valued in its actual open subset. It is not an unspecified path-connectedness choice.

`actual_circle_factorization` proves, at every circle parameter, that the inverse of the canonical whole-space homotopy equivalence composed with the new pinched-interval circle is exactly the canonical actual core-circle map. This uses the earlier inverse formula `coreDisk (axisInclusion a)` and the exact source segment coordinates.

## Fundamental group and actual loops

`TwoKinkFundamentalGroup` uses the already compiled reference `VanKampen.FreeProduct` on the proved open cover, actual side path-connected instances, and proved simply connected overlap. Each actual circle homotopy equivalence and bridge connector induces the appropriate factor group isomorphism. The canonical reference circle fundamental-group isomorphism identifies these two factors with multiplicative integers. The canonical `Poincare4D.CyclicFreeProduct.equivFreeGroup` then identifies their coproduct with `FreeGroup Bool`. Every factor formula is checked, and the entire-space equivalence is transported through the earlier canonical actual homotopy equivalence.

`TwoKinkGeneratorLoops` expands the factor elements into actual connector–circle–reverse-connector loops. The class equalities are checked with the actual wrapped fundamental-group maps. The middle-arc equality is the previous concrete core loop at every unit-interval parameter.

## Source provenance and license

`CircleGeneratorIndex.lean` adapts the explicit real-cover monodromy argument in the Apache-2.0 reference sources below. It retains the upstream contributors' copyright and license notice. The isolated reference git snapshot is `fd2f07fba4c6c102ba626c59153ad98da8f0d442`.

| Reference source under `stable435/differential-geometry/` | SHA256 |
| --- | --- |
| `DifferentialGeometry/Topology/FundamentalGroup/CircleLoopGenerator.lean` | `5d8ea5ea8da67faa9504e632a0be2a9ab5a7da14cda5a92e2dc0240a042eb029` |
| `DifferentialGeometry/Topology/FundamentalGroup/CircleDegree.lean` | `454bea19c1b40c41dabea0b72e3c85af02cab94ca6398b73384854cef339ab1a` |

The small consumer proves index one for the displayed unit-speed circle loop directly from the actual real covering. It does not import the separate loop-power theorem chain. No reference source, frozen canonical module, aggregate, or axiom-audit entry was modified.

## Verification and exact scope

All seven source hashes are frozen in `source-freeze.json`. Run `python3 research/two_kink_fundamental_group/verify.py` from the project root to rebuild every source with official Lean 4.35.0, query all 118 public declarations, check forbidden proof tokens, resolve the actual import-header dependency closure, and compare source/configuration/provenance hashes before and after. Evidence is in `evidence/verification.json`, the complete logs, and the fresh objects.

This establishes the actual two-kink compact plumbing fundamental group, with its two actual geometric core loops forming the displayed free basis after the explicit basepoint connectors. It does not construct boundary lifts or disjoint boundary tubes for these generators, prove the required zero-framing comparison, establish a general multi-kink Casson-handle standardness theorem, or complete the original four-dimensional Poincaré submission.
