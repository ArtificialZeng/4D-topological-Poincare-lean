# Independent audit: BoundaryPeriodicCore

Result: pass. No source edits or repair requests.

Frozen source: `formal435/Poincare4D/BoundaryPeriodicCore.lean`.
SHA-256: `fa54d13029df68b8f5094be01d65f24357ff83432074b8aad37be4f9aaacc927`.

## The actual physical local zero curve

`polarMap_norm_difference` proves that the difference of the two actual
physical norms is exactly sigma. Both polar radii are positive even for
unrestricted real sigma, so their norms are their actual positive radii.
The circle phases have norm one. The proof therefore reads sigma from
actual physical points rather than assuming it is preserved.

On the zero curve, the first actual real angle is the second output of
the actual base homeomorphism. It lies in `[pi/2,3pi/2]` for all real
longitudinal inputs: in negative plumbing it is constant on the two
outer graph pieces and follows the input on the middle piece; in positive
plumbing it is constant. This window has length pi, strictly less than a
full turn, so the actual circle exponential is injective on it.

`injective_zero_polar` first recovers sigma from physical norms, cancels
the positive first radius, and then recovers the first real angle from
this genuine short-window exponential injectivity. These are precisely
the two real outputs of the already constructed base homeomorphism, whose
injectivity recovers the original longitudinal input. The argument does
not claim that arbitrary real angle exponentiation is injective.

`injective_longitudinal` uses the two distinct actual endpoint parameters.
Composing it with the physical zero-curve injection and the actual
physical-to-local boundary injection proves `injective_local_core` for
the local half of the actual family.

## The actual outside arc and actual quotient collisions

The outside half is injective because equality in the actual outside
inclusion gives equality of the actual outside points, hence equality of
their actual complex base values. The previously proved cubic center
arc injection then recovers the interval parameter. No normal-phase
injectivity is needed here.

`outside_core_eq_port` treats equality with any actual marked solid port,
including either port label and arbitrary allowed normal coordinate.
Every port's base center has imaginary part zero and its base circle
has norm R, so its imaginary part is at most R. The actual outside core
has imaginary part `R+3Rt(1-t)`. For a closed interval time this is at most
R only at t=0 or t=1. Thus an outside-core point can lie on an attaching
port only at one of its actual two endpoints.

The audit also read the actual upstream
`adjunction_cell_eq_lower_iff`. With the proved injection of the complete
outside-port map, equality of a local inclusion and an outside inclusion
implies that both come from one actual attaching port. This is the
quotient collision classification used by `local_outside_intersection`.
The endpoint characterization above then applies. Finally the already
proved complete face equalities identify the intersection point with
the actual local arc's corresponding endpoint.

Consequently the two actual arcs intersect only at their two common
endpoints. This is proved from the actual quotient relation; it is not an
intersection or endpoint-fiber hypothesis supplied to the construction.

## Descent to the actual embedded circle

`injective_coreCircle` uses the actual `pathToCircle_trans_injective`
theorem, whose implementation was read during this audit. That theorem
splits the two concatenated intervals and proves that any mixed repeated
value is either the common midpoint or the two global endpoints, which
are actually identified in the quotient circle. Within either arc it
uses the proved interval injections. Reversing the outside path retains
injectivity because interval reversal is injective.

The map being descended is definitionally the actual family's zero
section, not a separate replacement loop. Thus the conclusion is
injectivity of `BoundaryPeriodicFamily.coreCircle negative` itself.
Its already proved continuity and the compact actual circle source in
the actual Hausdorff boundary give `isClosedEmbedding_coreCircle`.

## Independent verification

- Fresh direct Lean 4.35.0-rc3 source elaboration: exit 0, empty diagnostic
  log, hence no warnings.
- Eight meaningful endpoint axiom queries: exit 0; only `propext`,
  `Classical.choice`, and `Quot.sound`.
- Frozen target, four physical/family dependencies, and the actual
  upstream adjunction and injective-circle implementations were hashed
  before and after; all seven hashes are unchanged.
- No Lean source or aggregate was edited and no theory was added.

Evidence: `research/boundary_periodic_core_semantic/`, containing the
direct-source log, independent axiom source and output, query list,
hash snapshots, and verification metadata.

Queried endpoints: `polarMap_norm_difference`, `injective_zero_polar`,
`injective_local_core`, `injective_outside_core`, `outside_core_eq_port`,
`local_outside_intersection`, `injective_coreCircle`, and
`isClosedEmbedding_coreCircle`.

## Scope

This proves that the actual central circle of the constructed periodic
family is closedly embedded in the actual boundary. Together with the
separate generator module it is an embedded circle whose inclusion in
the whole compact plumbing space has the proved homotopy-equivalence
property. The present contracts do not promote the full unbounded-angle
family to an embedding, construct a uniform solid torus, identify return
transport, or determine an attaching framing.
