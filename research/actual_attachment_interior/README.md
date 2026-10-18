# Actual interior attaching-seam neighborhoods

This batch proves genuine open Euclidean neighborhoods of every interior
point of the attaching solid torus in `ActualPlumbingAttachment.Next`.
Its normal disk coordinate is Cartesian and includes zero. No frozen source
in the main formalization, the seven-source edge batch, or the abstract
models is modified.

The final namespace is `Poincare4D.ActualAttachmentInterior`. The main result
is `exists_interiorChart_at_mark pn cn a ha`, where
`ha : ‖(a.normal : ℂ)‖ < normalRadius`. It constructs a phase center `c`
and a point of the actual open `euclideanDomain ⊂ EuclideanSpace ℝ (Fin 4)`
whose `interiorChart pn cn c` value is the actual glued marking point.
`isOpenEmbedding_interiorChart` proves that map is an actual open embedding
into the ordinary attachment. `exists_interiorChart_at_normal_zero` gives
the normal-disk center explicitly, without a nonzero-normal hypothesis.

`InteriorCollarCoordinates.lean` uses

```
TangentialSource = short base angle × open complex disk of radius r,
CollarSource = TangentialSource × Ico 0 1.
```

The child map is its actual outer collar on this open solid-torus part.
The parent map sends the same complex disk through the actual positive
scaling `δ/r`, original larger tube, and whole Side inward collar. Its
boundary parameters are in Side because the protected tube avoids the old
collar. Both actual maps are proved open embeddings. Their time-zero
restrictions are exactly the original two attaching maps with the same
explicit marker. The two complete trace-lifting lemmas follow from actual
collar injectivity and force the time coordinate to be zero.

`InteriorModelCoordinates.lean` constructs an actual homeomorphism
`ℝ × ℂ ≃ₜ EuclideanSpace ℝ (Fin 3)` using the angle and complex real/imaginary
coordinates. The same collar source embeds openly into either model
half-space by `(a,t) ↦ (t,tangentialCoordinates a)`. Its complete model trace
is the zero-time face, including Cartesian normal zero.

`ActualInteriorNeighborhood.lean` applies the proved restricted-adjunction
localization theorem twice. All seam equations and complete trace liftings
are discharged by the preceding actual proofs. One induced map embeds the
coordinate adjunction openly into the actual attachment; the other embeds
it openly into the genuine two-half-space adjunction `InteriorFour`.
The independently proved `interiorModel : InteriorFour ≃ₜ E4` converts the
latter to Euclidean coordinates. The actual inverse is obtained by composing
these range homeomorphisms. The normal coordinate is exactly `t` on the child
and `-t` on the parent; the other three coordinates agree on the entire seam.

`preimage_actual_image` gives the full quotient preimage in both original
summands for every coordinate subset, so openness does not merely check
one branch. Coverage of every interior marking point is derived by choosing
an actual short base-angle window; the given complex normal coordinate is
retained, even when zero.

Together with the separately proved actual edge neighborhoods, this covers
the entire attaching solid torus, since its closed normal disk satisfies
either `‖normal‖ < r` or `‖normal‖ = r`. It does not yet assemble the whole
attachment atlas, transport charts at all points away from the attaching
locus, or prove the finite actual tower manifold induction. No smooth
structure, required zero framing, infinite-stage Casson-handle result, or
Poincaré conclusion is asserted here.

`python3 verify.py` compiles all three sources under official Lean 4.35.0,
queries every explicit public declaration's axioms, and compares recursively
resolved source dependency hashes before and after checking. Exact commands,
logs, declarations, hashes, and results are in `evidence/verification.json`.
The gate requires zero diagnostics and only `propext`, `Classical.choice`,
and `Quot.sound`, with no `sorryAx`.
