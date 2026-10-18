# Independent audit: BoundaryPeriodicGenerator

Result: pass. No source edits or repair requests.

Frozen source: `formal435/Poincare4D/BoundaryPeriodicGenerator.lean`.
SHA-256: `c43b3a3b5acdcd383f9b0513febb34ce53242c0e9db5f2f4d8c895928a78c4a2`.

## The actual loop and its actual global coordinate

`spaceCircle` is precisely the actual periodic family's central circle,
followed by the actual inclusion of `BoundarySpace` into the whole compact
`GlobalSelfPlumbing.Space`. The theorem does not introduce another loop
through an assumed generator property.

The continuous interval map `parameter` applies the existing clamped
global-circle base coordinate to the actual outside core's real
coordinate `1-2*smoothstep(t)`. Its endpoints are proved to be 0 and 1.
The clamping creates endpoint stutters, which are retained rather than
silently identifying the parameter with the identity interval map.

`coordinate_localFamily` uses the already proved fact that the actual
global circle coordinate vanishes on the whole actual local block. This
holds for all transverse parameters. `coordinate_outsideFamily` is
restricted to actual transverse zero and uses the exact outside base
formula. It does not ignore an outside transverse dependence at nonzero u.

`coordinate_spaceCircle_eq` follows the actual circle-pasting orientation:
the local piece is traversed forward and maps constantly to zero; the
outside piece is traversed backward. Its exact result is a constant path
concatenated with the reverse of the stuttered standard loop.

The subsequent homotopy first removes the constant initial path and then
uses the actual endpoint-preserving interval reparameterization homotopy.
The reverse standard loop descends to the negation homeomorphism of the
actual quotient circle. Hence the composite of the actual global circle
coordinate with the actual space circle is homotopic to that actual
circle homotopy equivalence. The negative traversal sign is correct.

## Generation is derived, not assumed

The actual global coordinate already belongs to a homotopy equivalence
`Space ≃ₕ loopCircle`, derived in earlier modules from actual deformation
retractions of this compact plumbing model. The private
`equivOfHomotopic` construction changes the forward map of a homotopy
equivalence along an actual homotopy and transports the two inverse
homotopies explicitly.

First this gives a homotopy equivalence whose forward map is the actual
coordinate composite. Composing with the inverse of the actual global
coordinate equivalence gives a map homotopic to `spaceCircle`. A second
transport makes its forward map exactly `spaceCircle`.
`coreCircleHomotopyEquiv_apply` records this equality pointwise. No
generator, surjectivity on fundamental groups, or nullity field is input.

`nullhomotopic_of_coreCircle_comp` concerns actual maps out of the whole
`Space`, with an arbitrary topological target. It composes the assumed
nullhomotopy on the actual circle with the constructed inverse and uses
the genuine right inverse homotopy to obtain nullity of the whole map.
Its source is not silently replaced by the plumbing boundary.

## Independent verification

- Fresh direct Lean 4.35.0-rc3 elaboration: exit 0, empty diagnostic log,
  hence no warnings.
- Eight public endpoint axiom queries: exit 0; only `propext`,
  `Classical.choice`, and `Quot.sound`.
- Frozen target and three relevant frozen consumer/coordinate dependencies
  have matching before/after hashes.
- No Lean source or aggregate was modified.

Evidence: `research/boundary_periodic_generator_semantic/`.

Queried endpoints: `spaceCircle`, `coordinate_localFamily`,
`coordinate_outsideFamily`, `coordinate_spaceCircle_eq`,
`coordinate_spaceCircle_homotopic`, `coreCircleHomotopyEquiv`,
`coreCircleHomotopyEquiv_apply`, and `nullhomotopic_of_coreCircle_comp`.

## Scope

This proves that the actual central circle, included in the whole actual
compact plumbing space, is a homotopy equivalence. It does not prove that
the boundary itself has circle homotopy type, that the circle map is an
embedding, or that its periodic transverse family is a solid torus. It
also supplies no attaching framing or handle-pair classification.

