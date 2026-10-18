# Independent audit: BoundaryPeriodicLocal

Result: pass. No source edits or repair requests.

Frozen source: `formal435/Poincare4D/BoundaryPeriodicLocal.lean`.
SHA-256: `bf7e4bbfb8f2210d6fc01ee01c042d1ee06f63de48f915bac455e338fc3b9206`.

## Actual global real coordinate changes

The positive base coordinate change sends `(s,u)` to
`(-s,pi/2+u/2)` and has the displayed genuine inverse. The negative
change uses the actual previously constructed graph evaluated at
`s+u/2`. If its outputs are `(sigma,alpha)`, then
`alpha-sigma=s+u/2` and
`sigma+alpha-graph(alpha-sigma)=u`. These exact identities recover both
original real parameters. The implemented forward and inverse maps are
continuous on the whole real plane.

The lifted base homeomorphism preserves the third real coordinate. The
subsequent angle transformation, writing epsilon as `+1` or `-1`, is

```
theta1 = alpha + epsilon*w(sigma)*v
theta2 = -epsilon*alpha + C + (1-w(sigma))*v.
```

The original third coordinate is exactly
`theta2+epsilon*theta1-C`, since epsilon squared equals 1. The displayed
inverse then recovers alpha. The weight depends only on the unchanged
sigma coordinate, so there is no circular dependence in that inverse.
This proves a genuine global homeomorphism of real three-space for
either sign. It does not rely on injectivity of complex exponentials.

The clipped weight is continuous, equals 0 at `sigma=gap` and 1 at
`sigma=-gap`, and has constant end regions. The source proves topological
homeomorphisms; it does not claim that this piecewise graph and weight
produce a global smooth diffeomorphism.

## Complete endpoint phases and actual signed plumbing

For every `abs u < gap` and every real `v`, the left and right parameter
faces have sigma equal to `gap` and `-gap`. `coordinates_left` and
`coordinates_right` calculate all three real coordinates exactly.

The left physical face has base angle `pi/2+u/2` and normal angle
`pi/2-epsilon*u/2+v`. The right canonical port has base angle
`pi/2-u/2` and normal angle `pi/2+epsilon*u/2+v`.
`physical_right` applies the actual `KinkyPlumbing.signedSwap`, including
complex conjugation in the negative case. Its `3pi/2` phases are proved
to be the conjugates of the stated canonical port phases using the
actual circle exponential periodicity. Thus the right sign is not a
label added after constructing the map.

`closedArcPoint_zero` and `closedArcPoint_one` identify the entire faces
with the actual marked ports. Their outside variants then use actual
inner-port quotient coherence. These endpoint results retain every real
`v`; they are not restricted to the central curve.

## Closed radial bounds and joint actual map

`sigma_mem_of_between` proves the closed sigma bound for the whole
longitudinal interval and every `abs u < gap`, independently of `v`.
In the negative graph's middle segment sigma is `u/2`; the two outer
segments are checked using the genuine end inequalities. There is no
substitution of an open bound at the closed port faces.

`closed_radii` gives radii in `[r,R]`, with at least one equal to `r`.
`polarMap_mem` consequently proves actual membership in the physical
closed-cross boundary, including the end ports. `closedArcPoint` uses
the actual physical-to-local quotient map. `continuous_closedArcPoint`
proves joint continuity on the whole `I × (Ioo(-gap,gap) × R)` domain.

## Strict chart bridge and range of injectivity claims

`chartDomain` is the actual preimage of the strict sigma interval and two
short angular windows under the constructed global real homeomorphism.
It is open. `chartCoordinates` is an actual homeomorphism to the strict
coordinate box. Composing the actual short phase-window embeddings and
the actual lateral boundary chart gives the stated
`isOpenEmbedding_boundaryChart`.

`boundaryChart_physical` reconstructs the same full polar physical point
as `closedBoundaryPoint`. `boundaryChart_eq_closedBoundaryPoint` then
proves equality in the actual quotient boundary. This is the required
bridge from each strict injective chart to the jointly continuous closed
family, retaining both transverse variables.

The full closed family permits unbounded real `v`. At an endpoint,
replacing `v` by `v+2pi` already gives the same physical point. Therefore
that family cannot be globally injective as stated. The source correctly
claims only continuity for the full family, and reserves open-embedding
claims for the strict angular-window chart domains. The global real
coordinate homeomorphism does not remove this exponential periodicity.

## Independent verification

- Fresh direct Lean 4.35.0-rc3 source elaboration: exit 0, empty diagnostic
  log, hence no warnings.
- Eight meaningful endpoint `#print axioms` queries: exit 0; only
  `propext`, `Classical.choice`, and `Quot.sound`.
- Frozen target and four actual coordinate/plumbing dependencies were
  hashed before and after; all five hashes are unchanged.
- The audit edited no Lean source and added no theory.

Evidence: `research/boundary_periodic_local_semantic/`, containing
the direct-source log, independent axiom source and output, query list,
both hash snapshots, and verification metadata.

Queried endpoints: `localCoordinates`, `isOpenEmbedding_boundaryChart`,
`boundaryChart_eq_closedBoundaryPoint`, `sigma_mem_of_between`,
`continuous_closedArcPoint`, `physical_right`,
`closedArcPoint_zero_outside`, and `closedArcPoint_one_outside`.

## Scope

The module proves genuine global real coordinate homeomorphisms, an
actual jointly continuous closed physical boundary family, exact full
port-face agreement, and strict local open charts. It does not prove
global injectivity of the unbounded-angle family, a periodic solid torus,
uniform disk bundle radius, return transport, or an attaching framing.
