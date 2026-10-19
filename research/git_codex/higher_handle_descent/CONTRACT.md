# CX-STEREOGRAPHIC-HEMISPHERE

Exclusive owner: Codex. Status: AUTHOR_COMPILED_CANDIDATE.

Actual next leaf for original higher-index attaching comparison: use Mathlib's
existing stereographic projection from a unit pole v, not a replacement chart.
Prove its inverse carries the radius-2 closed ball exactly into the closed
hemisphere inner(v,x) ≤ 0 and the radius-2 sphere exactly into the equator
inner(v,x)=0. Prove the strict set/image equalities and the original forward
source membership needed to use these as actual pair coordinates.

The radius is 2 because Mathlib projects to the affine plane through -v with
its chosen scale. Unit radius would be a specification error.

Mathematical source: the explicit classical stereographic formulas already
proved in Mathlib Geometry/Manifold/Instances/Sphere.lean, stereoInvFunAux,
stereographic, stereo_left_inv/stereo_right_inv. This task extracts exact
carrier identities; it does not reprove stereographic homeomorphism.

Consumer: actual ambient radial-stereographic chart for original index-two
and index-three hemisphere times free disk, then existing original source
transport and compact-convex comparisons. Thin carriers stay thin; no full
ambient closed ball is substituted.

No assumed pair equivalence, desired fibration, desired comparison, sorry, or
new mathematical axiom. Official Lean 4.35 scoped compilation and public
axiom audit; subsequent ambient chart work continues in this scope.

## Delivered extension to the actual consumer

The authorized ambient-chart continuation is also closed: the original
angular-radial chart, exact equator/hemisphere images, original self-chart after
orthogonal linear coordinates, and unchanged free-factor pair geometry.
The flat image is compact convex with an explicit member. Consuming the new
original NormedSpace comparison gives the actual differential equivalence on
each curved hemisphere times original free disk. All four literal original
index2/index3 half statements are proved in `OriginalHigherHalves.lean`.
No conclusion about the entire attaching set is asserted.
