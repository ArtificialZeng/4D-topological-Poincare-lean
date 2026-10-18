# Independent audit: actual half-space boundary restrictions and Q/corner consumers

Result: **PASS within the exported scope**, with no source edits. Both complete
sources passed fresh direct checks on official stable Lean 4.35.0, exit 0 and
empty diagnostics. All **43** public declarations were independently queried
for axioms; only `propext`, `Classical.choice`, and `Quot.sound` occur. Nine
selected source/dependency hashes were unchanged. Evidence is preserved in
`research/compact_boundary_identification_semantic/`.

Frozen sources:

* `HalfSpaceBoundaryRestriction.lean`:
  `33fdbde8686da1509019e9040a8fd14ffec5b2d38f99311e2b98a4792bb7ef9e`.
* `CompactBoundaryIdentification.lean`:
  `7fd6136d4f13d068ba380e957e12f15d7129134521b625ee80f19bb3c258c61e`.

## Generic restriction is an actual construction

`zeroPlaneHomeomorph` identifies the actual zero-normal subtype of H4 with E3
by dropping coordinate zero. The inverse inserts an actual zero before the
three unchanged tangential coordinates. The inverse identities include every
zero-plane point and use the given zero-normal equation precisely where needed.
Both maps are continuous.

The `Compatible e B` input is exactly the pointwise physical boundary equation
on **all of `e.source`**. It does not assume a boundary chart, manifold, desired
homeomorphism, or global equation outside the source. The actual boundary source
is `Subtype.val ⁻¹' e.source`, open in the existing topology on B. The actual
target is `zeroInsert ⁻¹' e.target`, open in E3 by continuity of zero insertion.
In particular, the proof does not incorrectly claim that zero insertion has an
open image in H4.

`restrictionHomeomorph` uses the original chart and its original inverse.
Forward membership in the target uses compatibility and the original
`map_source` equation; inverse membership in B uses compatibility at
`e.symm (zeroInsert u)` and `e.right_inv` on the genuine target. Both inverse
identities use `e.left_inv`/`e.right_inv` only at proved source/target points.
Continuity is obtained from the original maps' `ContinuousOn` proofs on those
same actual sets. No quotient or continuity premise is omitted.

The nonempty source witness is used for Mathlib's total-function
`OpenPartialHomeomorph` convention. Both consumers construct such a witness
geometrically. `boundaryChart_source`, `_target`, and `_apply` retain the exact
source, target, and original tangential coordinate formulas. No existing
`ChartedSpace E3 B` instance is needed.

## Q compatibility uses its correct region

`collarChart_normal_zero_iff` first derives Q membership from actual chart
source membership. The actual normal coordinate is `1−height`. Zero normal
therefore implies height one and actual physical boundary membership. In the
reverse direction, Q excludes the **entire old collar**, so a boundary point
in Q lies on the actual Side and has height one.

This region restriction matters: the old outer base face can be a physical
boundary point with normal height less than one. The proof does not apply the
Side height criterion to such a point. It excludes that possibility through
the proved Q source condition rather than quietly identifying all physical
boundary points with height one.

Every Q chart's boundary-source witness is an actual nonempty Side chart point
at literal inward time zero. The real collar's zero-time identity places it
on the physical boundary. The actual E3 restrictions cover Side points; the
union of their sources is exactly the physical boundary preimage of Q. They
are not claimed to cover the retained outer collar.

## Retained corner compatibility and scope

The existing exact corner parameter equation is extended to every point of
the ambient corner chart's actual source by the proved range formula. The
nonempty boundary-source witness is the actual half-corner center, whose
standard normal coordinate is proved zero. Every physical outside
representative with base norm 3 and normal norm r is covered after choosing
the two actual phase centers. The E3 chart value remains exactly the
tangential projection of the original H4 coordinate.

The pair supplies actual E3 chart families on the existing physical boundary
for Q and the retained corners. Its scope does not include a whole-boundary
atlas, outer single-face coverage, a smooth structure or smooth transition
claim, a framing comparison, a new attached manifold, or an infinite Casson
handle. Those remain separate consumers. No mathematical or kernel blocker
was found within the actual exported contracts.
