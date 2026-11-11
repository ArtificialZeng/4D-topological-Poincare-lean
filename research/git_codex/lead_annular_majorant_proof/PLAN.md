**LEAD-CX-ANNULAR-PROOF — layer-pasting plan, 2026-11-11**

Write scope is this directory only. Target unchanged; no general MSP or deformation theorem is used. All intermediate statements below are proposed for proof, not assumptions of a claimed endpoint. Modules will be officially compiled in order with the supplied caps and failure counters.

Standing Lean notation: `M : AlphaCoreModel P θ`, `r₁ := restrictPiece M.π coreK`, `K := {x : ↥coreK | (x : Ambient) ∈ annularDomain}`, `A := {x : ↥coreK | (x : Ambient) ∉ coreU}`, `U₁ := r₁ '' K`, `U₂ := M.α₂ '' U₁`. Metric instances on M's spaces are its existing instance fields. The exact three step statements are:

```lean
stepOne_annular (hA : AdmissibleDesign P θ) :
  MajorantNearHomeomorphismRel (imageRestriction r₁ K) (Subtype.val ⁻¹' A)
stepTwo_annular (hA : AdmissibleDesign P θ) :
  MajorantNearHomeomorphismRel (imageRestriction M.α₂ U₁)
    (Subtype.val ⁻¹' (r₁ '' A))
stepThree_annular (hs : idealStepThreeTarget) (hA : AdmissibleDesign P θ) :
  MajorantNearHomeomorphismRel (imageRestriction M.α₃ U₂)
    (Subtype.val ⁻¹' (M.α₂ '' (r₁ '' A)))
```

G1, for topological X,Y and arbitrary index type ι, has this precise shape:

```lean
paste_closed (R : ι → Set X) (S : ι → Set Y)
  (hR : ∀ i, IsClosed (R i)) (hS : ∀ i, IsClosed (S i))
  (cR : ⋃ i, R i = univ) (cS : ⋃ i, S i = univ)
  (lR : LocallyFinite R) (lS : LocallyFinite S)
  (e : ∀ i, ↥(R i) ≃ₜ ↥(S i))
  (agree : ∀ i j x (hi : x ∈ R i) (hj : x ∈ R j),
    (e i ⟨x,hi⟩ : Y) = (e j ⟨x,hj⟩ : Y))
  (reflect : ∀ i j (x : ↥(R i)), (e i x : Y) ∈ S j → (x : X) ∈ R j) :
  ∃ H : X ≃ₜ Y, ∀ i (x : ↥(R i)), H x = (e i x : Y)
```

G2, for compact metric X,Y, π continuous/surjective, `hnull : ∀ δ>0, (LargeFiberValues π δ).Finite` and `hstar : ∀ y, (π ⁻¹' {y}).Nontrivial → Nonempty (StarLikeChart (π ⁻¹' {y}))`:

```lean
countableNull_open (V : Set Y) (hV : IsOpen V) (A : Set X)
  (hA : IsClosed A)
  (avoid : ∀ y, (π ⁻¹' {y}).Nontrivial → Disjoint (π ⁻¹' {y}) A) :
  MajorantNearHomeomorphismRel (V.restrictPreimage π) (Subtype.val ⁻¹' A)
```

G3, for metric X,Y and arbitrary ι (properness is used to transfer local finiteness):

```lean
paste_compact_pieces (π : X → Y) (hp : IsProperMap π) (hs : Function.Surjective π)
  (T : ι → Set X) (hc : ∀ i, IsCompact (T i)) (lf : LocallyFinite T)
  (disj : Pairwise (Disjoint on T)) (sat : ∀ i, π ⁻¹' (π '' T i) = T i)
  (inj : Set.InjOn π (⋃ i, interior (T i))ᶜ)
  (approx : ∀ i ε, 0 < ε → ∃ e : ↥(T i) ≃ₜ ↥(π '' T i),
    (∀ x, dist (π x) (e x : Y) < ε) ∧
    ∀ x : ↥(T i), (x : X) ∈ frontier (T i) → (e x : Y) = π x) :
  MajorantNearHomeomorphismRel π (⋃ i, interior (T i))ᶜ
```

G4, for metric X,Y,Z (local compactness is unnecessary with the supplied graph-distance control lemma):

```lean
majorant_comp (r₁ : X → Y) (r₂ : Y → Z) (hc₁ : Continuous r₁) (hc₂ : Continuous r₂)
  (A : Set X) (h₁ : MajorantNearHomeomorphismRel r₁ A)
  (h₂ : MajorantNearHomeomorphismRel r₂ (r₁ '' A)) :
  MajorantNearHomeomorphismRel (r₂ ∘ r₁) A
```

Proof order: G1; G4; scalar countability/level-band cover; compact restriction of star-like fibres; G2; G3; Step-1 frontier/piece preservation and first-change-piece geometry; three step lemmas; core composite comparison and closed two-piece collar pasting; `AnnularMajorant.annularMajorant_holds`; exact target/origin/all-owned standard-axiom audit. Empty layers use the unique empty homeomorphism, or a vacuous compact theorem call with ε=1. Constants for nonempty layers come from the majorant's positive minimum. G2 normalizes its wall function to `min (1/2) G`; choose `a k` outside the countable exceptional image in `(2^(-(k+1)), 2^(-k))`, so `a 0 > sup G` and `a k → 0`. This repairs the brief's unscaled reciprocal example at its first term. Step 2/3 use the correct open target image of the restricted factor (and its exact preimage), rather than treating an image as a subset of the wrong intermediate type. Other repairs will be recorded with compiled diagnostics in HANDOFF.

Final implementation adjustment (all proved): Step 1 uses `wordPiece P e`, the finite union over the paths of one word, indexed by the first-change word `(b,n)`. This avoids a dependent-sum index while retaining exactly the stated compact support, saturation, frontier and exterior-injectivity properties. The actual step statements above compile as `stepOne_annular`, `stepTwo_annular`, `stepThree_annular`. The endpoint compiles in `AnnularMajorant`; the exact-type/origin/all-owned audit passes.
