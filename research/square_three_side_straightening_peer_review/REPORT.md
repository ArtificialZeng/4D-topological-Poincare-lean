# Independent review: entire three-side square straightening

**FINAL PASS — 1 frozen source / all 15 public declarations.** The complete source body and the relevant canonical `CutSeamCornerFlat.flatten` definition, its actual homeomorphism construction, and its point formula were read. The fresh source was compiled to a newly created independent peer object; no author object or research overlay was used. No author, canonical, reference, or configuration source was edited. No repair is requested.

`evidence/verification.json` records official Lean 4.35.0, an empty whole-source diagnostic log, all 15 public `#print axioms` queries using only `propext`, `Classical.choice`, and `Quot.sound`, and zero forbidden/unresolved tokens. The actual recursive import-header closure contains 4,956 source files; all 4,996 tracked source/configuration/checker/provenance hashes were unchanged. The proof SHA exactly matches the author freeze: `d7d513714ddbb886afb3ed097ba3949f734a59d44dbe0d12cde53a54edabd86e`.

## Actual ambient construction

`secondCorner` is a genuine global planar homeomorphism. Its explicit inverse undoes the continuous vertical max shear and the linear shear; both inverse identities and both continuity directions are proved. `straighten` composes a translation, the already proved global corner-flattening homeomorphism, this second shear, and a final translation. The complete point formula is derived from that actual composition; invertibility is not assumed from the desired side equations.

The three marked sides are transported point by point, for every closed-unit-interval parameter:

- left `(0,s)` goes to `(s,0)`;
- top `(s,1)` goes to `(1+s,0)`;
- right `(1,s)` goes to `(3-s,0)`.

Thus the common corners agree exactly and the right side has the same reversed length-coordinate convention as the existing standard joining cylinder. The formulas retain the whole length parameters, including endpoints.

## Entire region, not just marked arcs

`straighten_mem_triangle_iff` is a global iff for every point of the plane, not a statement restricted to the square. The proof checks both branches of the first maximum and both branches of the second maximum, then derives the square inequalities in one direction and all triangle inequalities in the other. The triangle is the literal set

`y ≤ 0 ∧ 0 ≤ x+3y ∧ 2x-3y ≤ 6`.

Its horizontal face is `[0,3]×{0}`. The remaining square edge maps to the two oblique edges (meeting at `(2,-2/3)`); the four original square vertices lying on the marked horizontal face do not imply a collapse of the square. The genuine global inverse plus the full membership iff proves exact equality of the entire square image with this triangle.

`normalExtension` is the product of that same planar ambient homeomorphism with the identity of the **entire complex plane**. Its side formulas retain every complex normal parameter `w`, with no zero-section restriction and no rotation or rescaling. The final membership iff and image equality hold for the full four-dimensional product with every closed complex normal disk, including its edge. They are valid set identities for all real radii; no unproved ball-recognition assertion is inferred for a zero or negative radius.

## Exact scope

The source proves an explicit C0 ambient homeomorphism of `(ℝ×ℝ)×ℂ`, the whole closed-product image, and complete side/normal formulas. It does not claim differentiability at the max seams, an orientation/framing theorem, a completed actual-parent marked comparison, or a four-dimensional Poincaré endpoint. Those downstream consumers must still instantiate their actual domain and markings; no such conclusion is supplied as an input here.
