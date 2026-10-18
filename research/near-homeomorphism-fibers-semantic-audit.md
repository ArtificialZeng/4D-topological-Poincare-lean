# Fresh semantic review: NearHomeomorphismFibers

Reviewed source SHA256:
`12bd351a89492d7728d2670a6f17a59a0797eba885099d34f1f9546bd47fe224`.

No semantic defect found in the reviewed source.

- Dimension `n` is the target Euclidean-manifold dimension. The pulled-back
  actual homeomorphism cell retains that same dimension; no sphere premise on
  an unknown source manifold is introduced.
- For every requested open source neighborhood `U` of the entire fiber,
  `V = complement (f '' complement U)` is open because compactness of the source
  makes the continuous map closed. It contains the target point and satisfies
  `f ⁻¹' V ⊆ U`.
- Uniform approximation sends **every** original fiber point into the target
  cell interior. Its inverse pulls this whole interior back over the complete
  original fiber.
- The compact target-cell carrier has a positive thickening contained in `V`.
  The same approximation estimate puts the image under `f` of **every** point
  in the pulled-back closed carrier in that thickening. The whole pulled cell
  is consequently contained in `U`.
- A new actual cell and approximation are chosen for each arbitrary open `U`,
  proving the required arbitrarily fine cellular neighborhoods.
- The final sphere corollary uses the already proved sphere shrinking theorem
  and the standard sphere's four-dimensional manifold model. Its conclusion is
  `isCellular 4` of the fiber. It does not claim intrinsic contractibility of a
  cellular compactum.

## Nearest remaining relative input in the original proof

Freedman 1982, printed pp. 411–413 (§6 end), uses Corollary 7.1 immediately
after sphere shrinking gives near-homeomorphy of the compactified actual gap
quotient. The approximating homeomorphism must agree exactly with the quotient
on a closed collar-image set containing the compactification point. Deleting
that point and splicing to the attaching collar then gives the homeomorphism
of Casson-handle pairs.

A sufficient next theorem is the relative version specialized to the sphere:
a continuous sphere surjection with the proved flat/nowhere-dense singular
hypotheses, and a closed target set over which it is already a homeomorphism,
has arbitrarily close actual homeomorphism approximants agreeing exactly over
that closed set. The printed footnote 13 explains that relative Theorem 9.1
would replace Corollary 7.1 in this application. No such relative result is
assumed or added as a conditional oracle in this review.

Separately, applying any sphere theorem to a real Casson handle still requires
the actual design/gap quotient, its properness and collar regularity, the
independent Euclidean-interior identifications used for compactification, and
the verified singular-set hypotheses. The new cellular-fiber corollary does
not construct any of these geometric data.
