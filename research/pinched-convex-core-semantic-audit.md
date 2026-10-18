# Independent pinched convex-core review

Verdict: pass for the stated compact convex source and arbitrary Hausdorff
target scope. Reviewed SHA256:
`c841cdea583cc32e17cc37883de549c31ec31028fbb40134f4d5cb3718ededda`.

The raw `Data` contains an actual convex source set, an actual continuous
surjection, two distinct source points, and the exact two-point fiber
identification formula. It contains no retraction, nullhomotopy, circle
equivalence, or future gluing conclusion. Compactness of the source subtype
and Hausdorffness of the target are explicit theorem-context assumptions for
the quotient-descent and strong-retraction results; they are not inferred
merely from convexity or from the fiber formula.

The connecting path is the actual affine segment inside the convex source.
The actual target loop is its image under the supplied map, with the two
endpoints identified by the exact fiber formula. Injectivity of the segment
and that fiber formula prove that the descended quotient-circle map has no
extra identifications. Its closed embedding follows from compactness of the
parameter circle and Hausdorffness of the actual target.

The interval coordinate is the actual orthogonal affine coordinate along the
nonzero displacement between the two source points, clamped to `[0,1]`.
The inner-product denominator is nonzero, and the coordinate is verified
exactly on the complete segment, including both endpoints. Thus the source
retraction fixes the segment and fixes the two identified points individually.

The supplied continuous surjection from the compact source to the Hausdorff
target is an actual quotient map. The clamped circle coordinate is constant
on every actual fiber, so its representative-based formula descends
continuously. The straight-line homotopy remains in the convex source and
fixes the two identified points at all times. The exact fiber formula then
shows that it respects every fiber at every time. Joint continuity of the
descended homotopy follows from the actual product quotient-map theorem.
The endpoint identities and pointwise fixing of the entire marked circle
are proved from these actual formulas.

The resulting circle homotopy equivalence has inverse precisely the marked
circle map. The final nullhomotopy transfer receives nullity of a map's
composition with that actual circle and deduces nullity of the entire map
using the constructed equivalence. This is a proved consequence of the
actual quotient geometry, not an assumed generation or extension field.

The target need not be a Euclidean subset; an independently constructed core
in a Hausdorff plumbing quotient can instantiate the theorem once its actual
surjection and exact fibers have been established. This module alone does
not establish those geometric inputs, a framed normal neighborhood, a
four-manifold tower, or Casson-handle standardness.

The frozen source passed an independent direct Lean 4.35.0-rc3 check with
exit code zero and an empty diagnostic log. Independent checks of `Data.mk`,
`exists_circle_strong_retraction`, `homotopyEquivCircle`, and
`nullhomotopic_of_circle_comp` reported only `propext`, `Classical.choice`,
and `Quot.sound`. All three recorded source/dependency hashes remained
unchanged. No source was edited. Evidence:
`research/pinched_convex_core_semantic/`.
