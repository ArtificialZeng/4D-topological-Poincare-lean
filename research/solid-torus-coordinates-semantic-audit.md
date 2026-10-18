# Independent audit: SolidTorusCoordinates

Result: pass. No source edits or repair requests.

Frozen source: `formal435/Poincare4D/SolidTorusCoordinates.lean`.
SHA-256: `51b9910812d1079db06a5d10340a2ea1c8c30a8b7e37387d7fa8d5ee50c449fe`.
The public declarations belong to namespace `BoundaryTubeMarking`.

## Actual circle normalization and the factor 2pi

`circleCoordinate` is a composition of genuine homeomorphisms: normalize
the actual radius-three complex sphere to the unit phase sphere, identify
it with the actual complex unit circle, and apply the inverse of the
actual period-one AddCircle-to-circle homeomorphism. This constructs a
global circle coordinate without claiming that a real principal argument
is continuous everywhere.

The inverse formula is actual radius-three scaling of the actual circle
homeomorphism. On a real quotient-circle representative t it is proved
to be exactly `3 * Circle.exp(2*pi*t)`. The factor 2pi therefore agrees
with a period-one quotient-circle parameter; a radian phase is not
mistaken for that quotient parameter.

## Whole positive-radius disk homeomorphism

`diskScale r s hr hs` acts on every point of the actual closed normal
disk, not only its zero or its boundary. Its forward formula is scaling
by s/r and its inverse by r/s. Both positive-radius hypotheses are
retained and justify all divisions, norm equalities, and cancellation
identities. The proved norm bounds put the images in the corresponding
actual closed balls. Both directions are continuous and inverse pointwise.

`torusCoordinates` is the product of this actual disk homeomorphism with
the actual circle homeomorphism. It maps the child's complete
`sphere(0,3) × closedBall(0,r)` outer solid torus homeomorphically onto
the actual period-one circle times a positive-radius complex closed disk.
`torusCoordinates_core` identifies the entire central circle exactly,
using the actual normal-zero point.

## Exact actual closed-cell boundary parameter

`boundaryCircleHomeomorph` is the existing genuine homeomorphism from
the actual two-cell boundary to the quotient circle. The final theorem
does not infer its relation to the radius-three boundary from degree or
homotopy. It proves the exact pointwise identity with
`circleCoordinate(GlobalPlumbingFilling.boundaryParameter s)` by applying
the actual inverse circle coordinate and cancelling the actual
AddCircle/complex-circle homeomorphism.

The remaining identity is the actual orthonormal real/complex boundary
parametrization scaled by 3. Consequently the child core-disk boundary
and the parent's normalized central-circle parameter agree exactly.

## Independent verification

- Fresh direct Lean 4.35.0-rc3 source elaboration: exit 0, empty diagnostic
  log, hence no warnings.
- Eight meaningful public axiom queries: exit 0; only `propext`,
  `Classical.choice`, and `Quot.sound`.
- Target and three actual phase/filling/circle dependencies have matching
  before/after hashes. No Lean source was modified.

Evidence: `research/solid_torus_coordinates_semantic/`.

Queried endpoints: `circleCoordinate`, `circleCoordinate_symm_coe_real`,
`diskScale`, `diskScale_symm_coe`, `torusCoordinates`,
`torusCoordinates_core`, `boundaryCircleHomeomorph`, and
`boundaryCircleHomeomorph_apply`.

## Scope

The result is a genuine whole-solid-torus change of parameters with the
exact central and boundary-circle identities. It does not compare a
longitudinal normal trivialization with a prescribed zero framing or
classify an attaching handle pair. No such condition is hidden in its
homeomorphism definitions.

