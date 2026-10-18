# Independent audit: BoundaryPeriodicLocalInverse

Result: pass. No source edits or repair requests.

Frozen source: `formal435/Poincare4D/BoundaryPeriodicLocalInverse.lean`.
SHA-256: `134c12169b37b116c10cd0a4fb128c0a3056f3eb89042eb038269148e45303af`.

## Actual three-dimensional coordinate construction

`longitudinalHomeomorph` is the genuine affine homeomorphism from normalized
real time to the two actual local endpoint parameters. Its slope is
strictly positive by `left_lt_right`; the explicit inverse divides only
by this proved nonzero slope. `affineCoordinates` applies this change to
time and preserves both transverse real coordinates. Its interval formula
equals the actual `longitudinal` parametrization consumed by the family.

`localDomain` is the preimage of the actual strict local chart domain,
with both angular windows centered at pi, under this global real
homeomorphism. It is an explicit open subset of real three-space.
`domainCoordinates` is an actual homeomorphism onto that chart domain,
using the image/preimage identities of the affine homeomorphism.

`localMap` composes this actual homeomorphism with the independently
constructed actual physical boundary chart. Consequently
`isOpenEmbedding_localMap` follows by composition of established open
embeddings. No local injectivity, local inverse, or tubular neighborhood
is supplied as a constructor field or additional hypothesis.

`localRangeHomeomorph` is derived from the actual open embedding, and its
image is proved open. It therefore supplies a genuine continuous inverse
on the actual image. `localMap_physical` retains the exact full polar
physical formula after the affine coordinate change.

## Coverage of the actual central local arc

For every normalized time strictly between 0 and 1, the affine time lies
strictly between the actual local endpoint parameters. The positive case
has sigma equal to minus that longitudinal coordinate. In the negative
case the three actual graph pieces give the strict sigma bounds; the
middle zero curve has sigma zero. Thus `core_sigma_strict` does not replace
a closed endpoint bound by an unjustified strict inequality.

The first zero-curve angle lies in `[pi/2,3pi/2]` by the actual graph
calculation. The second is `-epsilon*alpha+C`: it is pi/2 in the positive
case and equals the first angle in the negative case. Centering both
windows at pi therefore places them strictly inside `(-pi,pi)` after
subtracting the centers, with an actual margin of at least pi/2.

`core_mem_localDomain` combines these strict radial and angular tests.
It covers every interior central local-arc point, including the two
negative graph joins. The theorem correctly excludes the two port
endpoint times, whose sigma equals a closed radial endpoint.

## Agreement with the actual full transverse family

`localMap_eq_closedArcPoint` uses the prior equality between the actual
strict chart and the actual closed physical boundary map. Its physical
points are then identified by the proved affine interval formula.
The result retains both transverse coordinates for every family
parameter lying in the explicit open chart domain; it is not only a
zero-section equality.

`localMap_eq_localFamily` consumes the actual restricted transverse
parameters used by `BoundaryPeriodicFamily`. Their underlying u and v
values agree, so no rescaling or phase substitution is hidden in the
bridge. `localFamily_core_mem_range` then applies this exact bridge to
the proved central-domain membership.

The membership condition in the full-family equality is essential and is
retained. It prevents promoting the entire family with unrestricted real
v to an injective map; only its actual strict angular-window restriction
is openly embedded.

## Independent verification

- Fresh direct Lean 4.35.0-rc3 source elaboration: exit 0, empty diagnostic
  log, hence no warnings.
- Eight public endpoint axiom queries: exit 0; only `propext`,
  `Classical.choice`, and `Quot.sound`.
- Target and four frozen coordinate/family dependencies have matching
  before/after hashes.
- No Lean source or aggregate was edited, and no theory was added.

Evidence: `research/boundary_periodic_local_inverse_semantic/`.

Queried endpoints: `longitudinalHomeomorph`, `isOpenEmbedding_localMap`,
`localRangeHomeomorph`, `localMap_physical`, `core_mem_localDomain`,
`localMap_eq_closedArcPoint`, `localMap_eq_localFamily`, and
`localFamily_core_mem_range`.

## Scope

This constructs an actual three-dimensional open boundary chart containing
all central points of the interior local arc, with full transverse
agreement wherever the actual family lies in its domain. It does not
cover the port endpoints, prove a uniform global strip embedding, assemble
a periodic solid torus, or determine a framing.
