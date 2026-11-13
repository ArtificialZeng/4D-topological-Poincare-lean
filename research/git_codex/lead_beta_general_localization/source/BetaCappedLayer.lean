import BetaLocalizationTarget
noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.BetaLocalization

/-- Exact regular caps force a sphere approximant to preserve the layer. -/
theorem preserves_layer {S T : Type} [TopologicalSpace S] [TopologicalSpace T]
    (f : S → T) (hs : Function.Surjective f) (F : Set S) (L C : Set T)
    (sat : f ⁻¹' L = F) (caps : Lᶜ ⊆ C) (h : S ≃ₜ T)
    (fixes : ∀ x, f x ∈ C → h x = f x) : ∀ x, x ∈ F ↔ h x ∈ L := by
  have out : ∀ x, x ∉ F → h x ∉ L := by
    intro x hx
    have hn : f x ∉ L := fun he => hx (by rw [← sat]; exact he)
    rwa [fixes x (caps hn)]
  intro x
  constructor
  · intro hx
    by_contra hn
    obtain ⟨z,hz⟩ := hs (h x)
    have hc : f z ∈ C := caps (hz ▸ hn)
    have he : z = x := h.injective ((fixes z hc).trans hz)
    subst z
    have hfL : f x ∈ L := by change x ∈ f ⁻¹' L; rw [sat]; exact hx
    exact hn (hz ▸ hfL)
  · intro hx
    by_contra hn
    exact out x hn hx

/-- Compact relative sphere shrinking supplies one layer for an arbitrary
positive source majorant, retaining the collar AND all layer walls. -/
theorem capped_layer_majorant {X Y : Type} [MetricSpace X] [MetricSpace Y]
    (q : C(X,Y)) (B W : Set Y) (A : Set X)
    (hcompact : IsCompact (q ⁻¹' B)) (d : CappedLayer q B W A)
    (η : ↥(q ⁻¹' B) → ℝ) (hη : Continuous η) (hp : ∀ x, 0 < η x) :
    ∃ e : ↥(q ⁻¹' B) ≃ₜ ↥B,
      (∀ x : ↥(q ⁻¹' B), dist (q x) (e x : Y) < η x) ∧
      ∀ x : ↥(q ⁻¹' B), (x : X) ∈ A ∨ q x ∈ W → (e x : Y) = q x := by
  let g : ↥(q ⁻¹' B) → ↥d.L := fun x => d.target (B.restrictPreimage q x)
  have hg : Continuous g := d.target.continuous.comp q.continuous.restrictPreimage
  let out : ↥d.L → Y := fun y => (d.target.symm y : Y)
  have hout : Continuous out := continuous_subtype_val.comp d.target.symm.continuous
  obtain ⟨δ,hδ,hpδ,hctrl⟩ := BetaSphereBridge.continuous_error_control g hg out hout η hη hp
  have small : ∃ ε : ℝ, 0 < ε ∧ ∀ x, ε ≤ δ x := by
    cases isEmpty_or_nonempty ↥(q ⁻¹' B) with
    | inl hE => letI := hE; exact ⟨1,by norm_num,fun x => isEmptyElim x⟩
    | inr hN =>
      letI := hN
      letI : CompactSpace ↥(q ⁻¹' B) := isCompact_iff_compactSpace.1 hcompact
      obtain ⟨x,_,hm⟩ := isCompact_univ.exists_isMinOn univ_nonempty hδ.continuousOn
      exact ⟨δ x,hpδ x,fun z => hm (mem_univ z)⟩
  obtain ⟨ε,hε,hmin⟩ := small
  obtain ⟨H,hclose,hfix⟩ := BetaSphereBridge.sphereUniform_holds d.f d.surjective
    (BetaSphereBridge.beta_flat_of_countable
      (BetaSphereBridge.beta_countable_of_finite_large _ d.finite_large))
    d.nowhere_dense d.C d.closed d.regular ε hε
  let E := H.subtype (preserves_layer d.f d.surjective d.F d.L d.C d.saturated d.caps H hfix)
  let e := (d.source.trans E).trans d.target.symm
  have he (x : ↥(q ⁻¹' B)) : (d.target (e x) : DiagramSphere) = H (d.source x) := by
    simp [e,E]
  refine ⟨e,fun x => ?_,fun x hx => ?_⟩
  · have hh : dist (g x) (d.target (e x)) < δ x := by
      change dist (d.target (B.restrictPreimage q x) : DiagramSphere)
        (d.target (e x) : DiagramSphere) < δ x
      rw [d.commute,he]
      exact (hclose (d.source x)).trans_le (hmin x)
    simpa [g,out] using hctrl x (d.target (e x)) hh
  · have hh : e x = B.restrictPreimage q x := by
      apply d.target.injective
      apply Subtype.ext
      rw [he,hfix _ (d.protects x hx),d.commute]
    exact congrArg Subtype.val hh
end Poincare4D.BetaLocalization
