# Independent audit: actual mapping-cylinder homotopies

Frozen source: `formal435/Poincare4D/MappingCylinderHomotopy.lean`, SHA-256 `223de03e0b85bd10dfe4ec81e7bd8d8f1efee17554f763895e7720e7aa7d7403`. No source edits.

Result: **pass for the stated contraction, equivalence and strict-retraction scope**. No repair recommendation.

The contraction is the actual quotient map obtained by replacing cylinder position t by (1-s)t and fixing every original-X point. At the actual seam t=0 the two representatives agree with the original image of f(a), for every contraction time s. Its joint continuity is proved through the actual quotient-product interface and the actual product/sum homeomorphism, rather than inferred from pointwise-in-s continuity. The start is the actual identity, the end is the actual original inclusion composed with the actual cylinder retraction, and the original component is fixed throughout.

`originalEquiv` has exactly that actual retraction and original inclusion as its two maps. The inverse homotopies have the correct directions, and retract-after-original is an exact identity. The source's claim about deformation onto the original target is supported by the all-time original-point equation.

For `e : A ≃ₕ X`, `freeEndHomotopy` runs the actual free cylinder end at position 1 down to the seam at position 0. Composing e with the inverse of `originalEquiv` and transporting its forward map along this actual homotopy gives `freeEndEquiv`, whose forward map is pointwise the actual free end. No free-end equivalence is supplied as an input. For any concrete application, e's forward map must be the actual attaching map being used; merely knowing the ambient spaces have the same homotopy type is not this marked input.

`freeRetraction` is an actual continuous quotient-descended map, built from the chosen left-inverse homotopy of e. At cylinder position 0 that homotopy equals e.invFun(f(a)), exactly matching the original-X branch, while at position 1 it equals a. Consequently retraction-after-free-end is the strict identity, not just a homotopic identity. The source then derives an ordinary homotopy from this retraction to the earlier homotopy inverse and an ordinary free-end-after-retraction homotopy to the identity. The homotopy compositions and directions are correct.

The last homotopy is not proved fixed on the free end at intermediate times, even though its two endpoint maps agree there. The module correctly retains that distinction and does not assert a strong deformation onto the free end, a relative-endpoint correction, or ordinary-pushout homotopy invariance. A separate relative construction is needed for those uses.

Independent verification: fresh direct-source Lean check and eight key public axiom queries succeeded with zero warnings, using only `propext`, `Classical.choice`, and `Quot.sound`. The target and five relevant dependency-source hashes were unchanged. Evidence: `research/mapping_cylinder_homotopy_semantic/{Axioms.lean,kernel.log,axioms.log,verification.json}`. These checks use the preserved rc3 environment; the official stable project gate is separate.
