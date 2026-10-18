# Actual compact-image conjugation and its E–K §8 consumer

This batch implements two genuine prerequisites of the original cylinder formula, not the full periodization theorem. The original formulas were independently verified in `../open_smoothing_source/EK8_PERIODIZATION_REVIEW.md` against printed pp.84–87. Its circle has period eight; the symbol inverse on the compact cylinder means inverse on the actual image.

## Proved constructions

`CompactEmbeddingFamily.lean` constructs the jointly continuous inverse on the actual total image of a compact-source family of injective maps. The Hausdorff parameter space need not be compact. Its complete source has independent fresh/all-declaration PASS.

`ParametricConjugation.lean` takes that actual family f, a continuous self-map w of its compact source, and an actual subspace D of parameter × ambient target. It defines rho to be f w f⁻¹ on D intersect the actual family image, and identity elsewhere on D. No extension of f⁻¹ outside its actual domain occurs.

The continuity theorem proves the actual two-piece pasting with an explicit fixed-point condition on the relative frontier of the image in D. The inside branch is jointly continuous by the produced inverse. The two closed sets are the image preimage and the closure of its complement; their union is all D. On their overlap the fixed-point condition and the actual inverse identity prove agreement.

If w is injective, the total output retaining the parameter is injective. The cross-piece cases use that conjugation stays in the same actual family image and that outside points stay outside. This is a proved separation argument, not an injectivity assumption on the pasted output. Applying this to any given compact-source embedding family g into D gives a closedly embedded pasted family, by the actual joint continuity, fibre injectivity and compact-source total-embedding theorem.

## Exact specialization still to construct

For the paper take K=[-4,5]×T^(n−1), f=λh₁ and w=ω restricted to K; let D be the actual total image of ω̄h₁, where ω̄=λω⁻¹λ⁻¹. Then the piecewise formula above is exactly rho-bar. The compact-domain h₂ family uses g=ω̄h₁ on [-4,4]×T^(n−1). The generic theorem accepts only this given unmodified family, not an embedding assertion about h₂.

The following are **not** supplied as proven facts by this batch:

1. The actual cylinder α in Euclidean space, or the quantitative containment needed to form h₁.
2. The explicit PL homeomorphism ω and its self-map restriction on K.
3. Derivation of the *total-family relative frontier* fixed-point condition from a numerical near-identity estimate. A fibrewise frontier argument alone must not be substituted for the joint parameter assertion. The lower cylinder boundary is handled by coincidence of D and the conjugating image in a neighbourhood; the upper boundary must lie in the region fixed by ω. These are geometric obligations to prove, not hidden in the definition of D or w.
4. The actual two collar/face identities, period-eight orbit-fibre control, torus surjectivity, or the relative identities required by the published deformation theorem.

In particular, full E–K Lemma8.1, embedding-space deformation, Lees realization and open smoothing S2 remain unproved. The source SHA and exact author/independent check scopes are recorded in their own evidence directories; no canonical promotion of this batch has been claimed.
