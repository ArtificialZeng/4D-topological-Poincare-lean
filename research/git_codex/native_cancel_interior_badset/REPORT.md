# Actual native interior bad set — end-neighborhood producer3

This proves the exact frozen `nativeCancelInteriorBadSetTarget` on the SAME
original capped W for an arbitrary ACTUAL
`k : NativeCancelFieldAssembly.Parameters D F hp hq`. No flow, Phi, orbit
avoidance, compact-slab certificate, successful trajectory or new clearance
hypothesis is supplied. It is stronger than the canonical C/K/G application;
that actual application simply instantiates k with the existing parameters.

## API and actual witness

Namespace: `Poincare4D.NativeRelativeCriticalSwap.NativeCancelInteriorBadSet`.

- `nativeCancelInteriorBadSetTarget_holds D F hp hq k` returns an actual A with
  compactness, closedness, literal native interiority, carrier inclusion,
  EVERY old closed-small ball inclusion, literal-end disjointness, and the
  exact original-field g-rate −1 on the closed original strip outside A.
- The explicit set is `badSet k = (k.carrier ∪ D.closedSmallBall p hp)
  ∪ D.closedSmallBall q hq`.
- `dfV_eq_neg_one_of_notMem_badSet k hxStrip hxNotA` exposes the rate directly.
- `badSet_disjoint_ends k`, `isCompact_badSet k`, `isClosed_badSet k`,
  `badSet_interior k`, `carrier_subset_badSet k`,
  `closedSmallBall_subset_badSet k r hr`, and `smallBall_subset_badSet k r hr`
  expose the actual geometric constituents.
- `NativeCancelInteriorBadSetConsumer.exact_raw_interior_bad_set` spells out
  the complete raw k-based existential consumer.

There is no assumption that the original carrier already contains the normal
balls: they are explicitly included as two additional closed sets.

## Compactness and exact original radii

The original old small ball is D.chart.χ applied to morseNorm<r₀; its closed
version uses morseNorm≤r₀. Existing reference StripFlow proves r₀<R from the
normal-chart hr₀R/hr₀ conditions, then r₀<R′ by hRR′. Its
`D.isCompact_closedSmallBall` is the actual continuous partial-chart image of
a compact closed morseNorm ball, with this strict radius/source containment.
`D.closedSmallBall_subset_image_ball` uses the same r₀<R′ comparison. These
existing proven results are reused, not postulated or changed to an uncontrolled
closed R′ ball.

For arbitrary k.middle, every point in the displayed closed height slab
[c₁−eta/2,c₂+eta/2] lies in the slightly larger open slab because eta>0.
The original `k.middle.hreg` sends that open slab into the real F.regularFlowDomain;
its first condition puts the height in (a,b). Thus the actual closed height
slab is a closed subset of the original compact [a,b] strip. Compactness follows
from the proved `NativeCompactGradientSlab.isCompact_heightSlab`, and then
`k.isCompact_carrier`. No extra numerical endpoint inequalities or compactness
assumption is introduced. The finite union defining badSet is therefore compact
and, using the existing T2 structure, closed.

## Native interior and original rate

Carrier interiority is already proved for the same k. Every old closed-small
ball is in its actual chart's R′ open ball, whose whole target lies in the
literal native interior by existing invariance-of-domain interiority. Hence the
whole A lies in nativeModel.IsInteriorPoint. Literal bottom/top ranges are the
actual native boundary; no point of A can lie on either end.

Outside A, a point is outside the real carrier, so k.field equals the original
D.V. It is also outside ALL D.smallBall r hr (finite critical set {p,q}). Thus
a point in the closed original height strip lies in D.unitRegion, and the
original D unit-rate theorem yields exactly dfV fiveModel g k.field x = −1.
No boundaryless assumption or replacement manifold is used.

## Verification and scope

Official Lean4.35.0; Target001 frozen/compiled before the producer proof.
Main001 initially compiled with three unused-T2 section warnings; Main002 was
a doc-comment/omit syntax repair attempt. These logs and snapshots remain.
Main003 is the final actual passing mathematical source with an empty log.
Consumer and ALL-owned safety/standard-three-axiom gate are separately recorded
in build/ and RECEIPT.json. No old libraries are rebuilt; all source/environment
archives, commands, hashes and failures are preserved.

This packet closes ONLY the actual bad-set producer. It proves no compact-time
flow tube, no open end-neighborhood, no chosen Transit, no relative cancellation
Final or proper handle/Poincare result. Other authors own those consumers.
Only this scope is written; no Git commands, models or other-author edits.
