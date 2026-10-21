import NativeCancelCollarExact
noncomputable section
set_option autoImplicit false
open Set Filter Topology
namespace Poincare4D.NativeCancelTopTools
variable {X : Type*} [TopologicalSpace X] [T2Space X]

omit [T2Space X] in
theorem first_hit {C : Set X} (hC : IsClosed C) {γ : ℝ→X}
    (hc : Continuous γ) {T : ℝ}
    (hne : ∃ t∈Icc 0 T, γ t∈C) :
    ∃ t∈Icc 0 T, γ t∈C ∧ ∀ s∈Ico 0 t, γ s∉C := by
  have hk : IsCompact (Icc 0 T ∩ γ ⁻¹' C) :=
    isCompact_Icc.inter_right (hC.preimage hc)
  obtain ⟨t,⟨ht,htC⟩,hmin⟩ := hk.exists_isLeast hne
  refine ⟨t,ht,htC,?_⟩
  intro s hs hsC
  have H := hmin ⟨⟨hs.1,hs.2.le.trans ht.2⟩,hsC⟩
  linarith [hs.2]

theorem alphaLimit (Φ : Flow ℝ X) {C : Set X} (hC : IsCompact C) {x : X}
    (hcon : ∀ t, 0≤ t → Φ (-t) x∈C) :
    ∃ Ω : Set X, Ω.Nonempty ∧ IsCompact Ω ∧ Ω⊆C ∧
      ∀ t, MapsTo (Φ t) Ω Ω := by
  let ψ := Φ.reverse
  let Ω := omegaLimit atTop (⇑ψ) {x}
  have hψ : ∀ t y, ψ t y=Φ (-t) y := fun _ _=>rfl
  have himage : closure (image2 (⇑ψ) (Ici 0) {x})⊆C := by
    apply closure_minimal _ hC.isClosed
    rintro _ ⟨t,ht,y,hy,rfl⟩
    rw [mem_singleton_iff] at hy
    subst y
    exact hcon t ht
  have hsub : Ω⊆C :=
    (omegaLimit_subset_closure_image2 atTop (⇑ψ) {x} (Ici_mem_atTop (0:ℝ))).trans himage
  have hne : Ω.Nonempty := nonempty_omegaLimit_of_isCompact_absorbing atTop (⇑ψ) {x}
    hC ⟨Ici 0,Ici_mem_atTop 0,himage⟩ (singleton_nonempty x)
  have hinv : ∀ t, MapsTo (ψ t) Ω Ω :=
    Flow.isInvariant_omegaLimit atTop ψ {x} fun t=>NativeRelativeCriticalSwap.FlowCompactLyapunov.tendsto_add_atTop t
  refine ⟨Ω,hne,hC.of_isClosed_subset (isClosed_omegaLimit _ _ _) hsub,hsub,?_⟩
  intro t z hz
  have H := hinv (-t) hz
  change Φ (-(-t)) z∈Ω at H
  simpa only [neg_neg] using H
end Poincare4D.NativeCancelTopTools
