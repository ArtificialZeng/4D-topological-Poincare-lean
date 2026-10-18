# Proposed next E–K cylinder geometry producer — not a Lean theorem

Root mathematical derivation following the published §8 formula. This is a work plan, not a completed proof or independently accepted result. All constants below refer to the actual cylinder coordinate.

## First actual geometric output

For a continuous embedding h:[−4,5]×X→ℝ×X, with X Hausdorff, compact, connected and nonempty, suppose its restriction to (−4,5)×X is open in the ambient cylinder and |height(h(t,x))−t|<δ with 0<δ≤1/12. Prove that the whole strip (−4+δ,5−δ)×X belongs to range h.

This is not to be assumed as a range-containment field. A proposed proof is: the whole image is closed by compactness/Hausdorffness. Every image point in the strip has its preimage in the source interior, since a source endpoint maps outside the strip by the height estimate. Openness of the actual interior restriction then shows image intersect strip is open in the strip, as well as closed. The strip is connected and contains h(0,x0), hence the intersection is the entire strip. The interior-open premise must later come from the actual manifold invariance-of-domain application to h1; it is not an assumption about the desired pasted map.

The uniform strip inclusion for each parameter gives the inclusion of parameter×strip in the total family image, even when the parameter is not compact or a manifold. This is enough for the specific total-frontier control below; it avoids silently replacing total frontier by fibrewise frontier.

## Use for the actual pasted-map premise

Let Q=λh(C) and D=ωbar h(C), with the unchanged maps from §8, and B=ωbar λ⁻¹. Thus D=B(Q), and B is identity on W={height<−35/3}. Hence D∩W=Q∩W, not merely one inclusion. Consequently every D-point in W is interior relative to D of Q.

The preceding strip estimate gives V={−12+δ<height<−3−δ} inside Q, uniformly in the parameter. It is ambient open, so D∩V is also interior relative to D of Q. For δ≤1/12, W and V overlap. If a point of Q has source coordinate t<14/3 (where ω may be nonidentity), its height is <14/3+δ−8≤−13/4, which is strictly below −3−δ. Therefore such a point lies in W∪V and cannot belong to the relative frontier of Q in D. On all remaining frontier points the original ω is identity. This is the exact fixed-point premise consumed by continuous_pastedConjugation.

Still to formalize: the strip proof, the actual PL ω/homeomorphism and its restricted self-map, the relative-image/interior calculation above, actual cylinder alpha/containment, collar formulas, full period-eight translated-fibre control and torus surjectivity. None is discharged just by this note. The already proved pasted-family theorem may be used only after its actual inputs have been constructed.

## Bounded nonauthor mathematical check

supported_avoidance checked the proposed argument on 2026-10-18 and found no circularity, while correctly requiring the explicit Hausdorff assumption on X above. It also checked that D∩W=Q∩W uses B as an actual global homeomorphism, not merely an identity formula in one direction. This is a mathematical plan review only; the Lean strip producer is still in progress.
