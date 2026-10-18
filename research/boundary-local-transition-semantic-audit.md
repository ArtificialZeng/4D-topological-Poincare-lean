# Independent semantic and kernel audit: BoundaryLocalTransition

Result: pass. No source edits or repair requests.

Frozen source: `formal435/Poincare4D/BoundaryLocalTransition.lean`.
SHA-256: `d100f096e01296cff861f65864b73ea3d17b3c71d7d5a7919d1377dada042c03`.

The reviewer read the full frozen source and the actual lateral radius/phase
model, the signed plumbing interchange, the port flowbox, and the centered
argument API. The checks below concern all transverse parameters in the
stated strict local overlap, rather than only the central path.

## Domain and radial reconstruction

`LowSource b` is the open strict-low part of the actual port product source.
The source already contains the complete port annulus inequalities. Since
`R=1/4`, width `1/32`, and `r=1/8`, its base norm lies above `7/32>r` and
below `R`. Thus normalizing the base never uses a zero vector.

For the left port, sigma is `norm(base)-r`; for the right port, sigma is
`r-norm(base)`. These are respectively strictly positive and strictly
negative and lie in the actual lateral interval `(-(R-r),R-r)`. The actual
lateral first/second radii become `(norm(base),r)` on the left and
`(r,norm(base))` on the right. `transition_radii` proves these identities;
there is no unsupported identification of a radial difference with an
independent coordinate.

## Actual signed phase reconstruction

`basePhase` normalizes the actual complex base. `normalPhase` is the actual
normal angular window centered at pi/2, retaining the entire input angle.
`phaseTwist` is the restriction of the actual real-linear `planeTwist`:
identity in positive plumbing and complex conjugation in negative plumbing.
It preserves the unit circle, is continuous, and is its own inverse.

The right transition swaps the two phases and applies this twist to both.
Consequently `transition_physical` reconstructs precisely the actual
`signedSwap(base,r*normalPhase)`, including real scalar compatibility of
conjugation. The left transition reconstructs `(base,r*normalPhase)`.
Neither phase is decorative, and the physical sign convention matches the
one used in `KinkyPlumbing.signedSwap`.

`boundaryChart_transition` passes this full physical equality through the
actual closed-plumbing homeomorphism and local inclusion. It then uses the
existing low-side port quotient formula. This establishes equality in the
actual boundary space, with both transverse coordinates arbitrary.

## Openness, range, and actual inverse reads

`isOpenEmbedding_transition` follows from the actual chart equality and
the two established actual open embeddings. `range_transition` proves that
the image is exactly the actual lateral chart's inverse image of the port
low-side chart image; injectivity of the actual lateral chart supplies the
reverse implication. Thus the range homeomorphism is derived from an
actual open embedding rather than assumed.

`canonicalBase_transition` reads back the actual complex base. On the right
it undoes the second phase twist and uses `r-sigma`, which is exactly the
base norm. `canonicalNormal_transition` undoes the first right phase twist
and reads the unchanged normal phase. The involution is used twice exactly
where required.

`inverseCoordinates_transition` applies the actual port base homeomorphism
inverse and the centered argument to these recovered values. The argument
identity is invoked on the proved phase window; continuity of an arbitrary
global argument is never claimed. `transitionHomeomorph_symm_coordinates`
then identifies these explicit readings with the genuine inverse of the
range homeomorphism for every point of its image. This is full transverse
inverse information, not just existence of an abstract inverse.

## Independent verification

- Direct source elaboration with Lean 4.35.0-rc3: exit 0, empty diagnostic
  log, hence no warnings.
- Eight meaningful endpoint `#print axioms` queries: exit 0; only
  `propext`, `Classical.choice`, and `Quot.sound`.
- Frozen source and four relevant frozen dependencies were hashed before
  and after; all five hashes are unchanged.
- The audit edited no Lean source and performed no theory extension.

Evidence directory: `research/boundary_local_transition_semantic/`, containing
the direct-source log, independent axiom query source and output, query
list, both source-hash snapshots, and verification metadata.

The eight endpoints are `transition_physical`, `boundaryChart_transition`,
`isOpenEmbedding_transition`, `range_transition`,
`canonicalBase_transition`, `canonicalNormal_transition`,
`inverseCoordinates_transition`, and
`transitionHomeomorph_symm_coordinates`.

## Scope retained

The result is an actual full transverse local transition to the lateral
circle-product coordinate model. A homeomorphism onto this open image is
not a periodic bundle around the complete generator. No uniform disk
radius, periodic return transport, global tube assembly, or attaching
framing follows from this module alone, and none is asserted by its
contracts.
