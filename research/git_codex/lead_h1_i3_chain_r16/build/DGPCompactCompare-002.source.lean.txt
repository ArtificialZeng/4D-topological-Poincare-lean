import DGPMotion

noncomputable section
set_option autoImplicit false
open Set Filter Topology Function

namespace Poincare4D.H1.Handle.DGP

variable {A Z Z' M : Type} [TopologicalSpace A] [TopologicalSpace Z]
  [TopologicalSpace Z'] [TopologicalSpace M] [T2Space M]

/-- The product condition on a compact set of pairs stays true for nearby
parameters. The sheets may be different and need only be continuous on
their actual source sets. -/
theorem compact_pairs_stay_disjoint
    {V : Set A} (hV : IsOpen V) {p : A} (hp : p ∈ V)
    {D : Set Z} {D' : Set Z'} {K : Set (Z × Z')} (hK : IsCompact K)
    (hKD : K ⊆ D ×ˢ D') {F : A × Z → M} {G : A × Z' → M}
    (hF : ContinuousOn F (V ×ˢ D)) (hG : ContinuousOn G (V ×ˢ D'))
    (h : ∀ q ∈ K, F (p,q.1) ≠ G (p,q.2)) :
    ∀ᶠ a in 𝓝 p, a ∈ V ∧ ∀ q ∈ K, F (a,q.1) ≠ G (a,q.2) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let D₀ := V ×ˢ (univ : Set K)
  have hD₀ : IsOpen D₀ := hV.prod isOpen_univ
  let F₀ (q : A × K) := F (q.1,q.2.val.1)
  let G₀ (q : A × K) := G (q.1,q.2.val.2)
  have hF₀ : ContinuousOn F₀ D₀ :=
    hF.comp (continuous_fst.prodMk (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))).continuousOn
      (fun q hq => ⟨hq.1,(hKD q.2.property).1⟩)
  have hG₀ : ContinuousOn G₀ D₀ :=
    hG.comp (continuous_fst.prodMk (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))).continuousOn
      (fun q hq => ⟨hq.1,(hKD q.2.property).2⟩)
  let R := D₀ ∩ (fun q => (F₀ q,G₀ q)) ⁻¹' (diagonal M)ᶜ
  have hR : IsOpen R :=
    (hF₀.prodMk hG₀).isOpen_inter_preimage hD₀ isClosed_diagonal.isOpen_compl
  have hRef : ({p} : Set A) ×ˢ (univ : Set K) ⊆ R := by
    rintro ⟨a,q⟩ ⟨ha,_⟩
    have he : a = p := mem_singleton_iff.mp ha
    subst a
    exact ⟨⟨hp,mem_univ _⟩,h q.val q.property⟩
  obtain ⟨L,S,hL,_,hLp,hS,hLS⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_univ : IsCompact (univ : Set K)) hR hRef
  filter_upwards [(hL.inter hV).mem_nhds ⟨hLp (mem_singleton p),hp⟩] with a ha
  refine ⟨ha.2,?_⟩
  intro q hq
  have hm : (a,(⟨q,hq⟩ : K)) ∈ R := hLS ⟨ha.1,hS (mem_univ _)⟩
  exact hm.2

end Poincare4D.H1.Handle.DGP
