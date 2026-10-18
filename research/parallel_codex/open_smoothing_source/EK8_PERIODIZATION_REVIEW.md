# E–K §8: bounded source and consumer review

Read-only review, 2026-10-18. No Lean theorem, periodization producer, or S2 existence theorem is proved here.

**Primary source.** Edwards–Kirby, *Deformations of spaces of imbeddings*, §8, printed pp.84–87; §2, pp.64–65, fixes notation. Local Powell scan: `sources/edwards_kirby_1971_powell.pdf`, SHA256 `d6bf7ed3c7303e838cb7e1f0872290b3be65fdb17d66cfc064755dc881dca003`, [original scan](https://www.maths.gla.ac.uk/~mpowell/Edwards%20Kirby.pdf). Printed pp.84–86 were also checked against the rendered page images, not OCR alone. Here B^n is the cube [-1,1]^n; the circle identifies -4 with 4, with period-eight covering e. The paper's “proper imbedding” means boundary-preimage compatibility, not Mathlib `IsProperMap`.

## Exact construction and domains

Lemma 8.1 replaces both the punctured-torus immersion and canonical Schoenflies used in the first half of Lemma 4.1. It still constructs a genuine cylinder embedding α:(-6,6)×Y→R^n, Y=T^(n-1), whose image lies in int(4B^n), which is identity on 2B^n and respects the listed coordinate subspaces. For h sufficiently close to inclusion, hα(C) lies in image α, where C=[-4,5]×Y, and h₁=α⁻¹hα:C→(-6,6)×Y. This containment requires a compact-neighborhood estimate; it is not an automatic consequence of the existence of α.

Set a₀=-11/3, b₀=-10/3, a₁=13/3, b₁=14/3. The increasing PL homeomorphism ω₀ is t↦t+8 below a₀, identity above b₁, and linear [a₀,b₁]→[a₁,b₁]. Write λ(t,y)=(t-8,y), ω=ω₀×id, and

    ω̄ = λ ∘ ω⁻¹ ∘ λ⁻¹,
    D = ω̄(h₁(C)),       Q = λ(h₁(C)).

The formula on printed p.86 is precisely

    ρ̄(z) = (λh₁) ω (λh₁)⁻¹(z)   for z∈D∩Q,
            z                     elsewhere in D;
    h₂ = ρ̄ ∘ ω̄ ∘ h₁ restricted to [-4,4]×Y.

The inverse is the inverse onto the **actual compact image Q**. There is no global inverse of h₁ on the ambient cylinder. The conjugate is well typed because ω(C)⊆C. The assertion about ρ̄ is an embedding on D, not an ambient homeomorphism. On the identified faces the formula yields h₂(4,y)=h₁(4,y) and h₂(-4,y)=λh₁(4,y); equivalently h₂λ=λh₂ on {4}×Y. This is the actual intersection/seam relation used by the paper.

## Minimal outstanding producers, not certificates to assume

1. For a jointly continuous family h₁ over an arbitrary parameter space P, with each h₁,p an embedding of compact C into the Hausdorff cylinder, obtain a jointly continuous inverse on the genuine family image. P need not be compact. This alone supplies neither a piecewise map nor its injectivity.
2. Turn one explicit uniform closeness bound into the image containment above, a genuine closed-cover/overlap proof for ρ̄, continuity in P, and injectivity across its conjugated and identity pieces. “Sufficiently close” must be discharged by these estimates. Useful margins are the positive gaps between a₀,b₀,4,a₁,b₁,5; the paper does not supply a numerical constant. A compact image being closed does not by itself justify extension by identity at its boundary.
3. Prove the face relation, preferably the stronger actual collar formulas h₂=h₁ near 4 and h₂(t,y)=λh₁(t+8,y) near -4. Descent is through the period-eight quotient; the notation (e×id)⁻¹ in h₃ is not an inverse function.
4. Prove the full orbit-fibre statement: equality of the two projected h₂-values forces equality of the source quotient classes. Injectivity of h₂ only excludes the zero-translate collision; it does not exclude other period-eight translates. Face equality alone gives a well-defined continuous map, not a torus embedding. Once this is established, compactness + invariance of domain + connectedness gives a homeomorphism. Coordinate-subspace/parameter-boundary relative identities must additionally be tracked through the actual formulas.

## Existing, checked interfaces

- `DifferentialGeometry/External/CanonicalTopology/Topology/LoopSpace/BasedCircle.lean:37`, `unitInterval_to_loopCircle_prod_quotient (K : Type*) [TopologicalSpace K]`: the closed-interval circle quotient remains quotient after multiplication by **any** parameter K. Apply after the affine rescaling t=(x+4)/8. `Poincare4D/ParametricCirclePasting.lean:49`, `continuous_circle_family`, is an existing canonical consumer. Its two-path-specific wrapper need not be copied to descend a single seam-closed cylinder family.
- `Mathlib/Topology/Maps/Proper/Basic.lean:162`, `IsProperMap.prodMap`, and `:344`, `IsProperMap.universally_closed`, justify the preceding arbitrary-parameter product via compact interval properness. No compactness of P is inserted.
- `Mathlib/Topology/ContinuousOn.lean:879`, `ContinuousOn.union_of_isClosed`, supplies pasting only after the actual continuous pieces, covering sets, and agreement have been proved; it does not provide those geometric facts.
- `DifferentialGeometry/Topology/InvarianceOfDomainManifold.lean:78`, `isOpenMap_of_continuous_injective`, and `:86`, `surjective_of_continuous_injective`, supply the final boundaryless equal-dimensional manifold open-map/compact connected surjectivity step. They do not prove the missing orbit-fibre condition.

**Conclusion.** §8 is a valid published alternative to the earlier two devices, but the remaining actual Lean producer is the quantitative, parameter-continuous cylinder pasting with its full translated-fibre control. Joint inverse on compact family image is one genuine prerequisite. Ordinary circle quotient APIs already cover the arbitrary-parameter descent; they do not make cylinder pasting or injectivity free. No claim about completion of Lees/open-immersion existence follows from this review.
