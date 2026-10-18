# Independent audit: actual phase-window coordinates

Result: pass within the stated scope. Root reviewed the actual constructions
in `BoundaryPhaseCoordinates.lean`, frozen SHA-256
`67396955a33bf81c3b449b1b413c1c473f6de5292cdc5da2521efa0eef1c537b`.
The reviewer made no edits to that source or its dependencies.

The phase-to-Circle homeomorphism uses the same actual complex values and
their actual unit-sphere membership proofs. The positive-radius sphere
homeomorphism multiplies by the actual positive radius and has the explicit
inverse multiplication by its reciprocal. Positivity justifies the inverse
and all norm identities; no radius-zero case is hidden.

The real angle source is the actual open interval `(-pi,pi)`. Its translated
exponential map lands in the actual unit phase circle. The proof of injectivity
cancels the fixed rotation, then evaluates the actual complex argument only
on the interval where the exponential/argument identity is valid. Openness
comes from the genuine exponential local-homeomorphism theorem and the
actual translation/subtype open embedding. It is not inferred merely from
continuity and injectivity.

The centered argument is used as an inverse only on the proved image arc.
The image-arc homeomorphism is constructed from the proved embedding;
its inverse argument formula and continuity follow from that homeomorphism.
The code does not claim a global continuous principal argument on the full
circle. Radius-window maps are the actual composition with sphere scaling,
and the center at pi/2 has the exact complex value `I*r`. The phase-product
interface is the product of actual open embeddings.

Independent direct-source Lean 4.35.0-rc3 check exited zero with empty
diagnostics. Eight key declarations were independently queried for axioms;
only `propext`, `Classical.choice`, `Quot.sound` occur. A separate kernel
example verifies that this Phase and the earlier actual lateral-boundary
Phase are definitionally equal. Three recorded source/dependency hashes
remained unchanged. Evidence: `boundary_phase_coordinates_semantic/`.

These are actual angular charts and sphere scalings, not an already
constructed periodic solid torus, global framing, or boundary-manifold
recognition theorem.
