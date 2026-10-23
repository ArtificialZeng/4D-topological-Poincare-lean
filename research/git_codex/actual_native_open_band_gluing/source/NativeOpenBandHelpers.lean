import NativeOpenBandTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology Function
open scoped ContDiff Manifold
namespace Poincare4D.ActualNativeOpenBandGluing
open CleanArcRealization WhitneyBoundaryRealization

/-! Only the two codomain-specialized helpers are generalized; the original
compact zero-section geometry is reused unchanged. -/

theorem native_band_germs_from_corners {X : Type*}
    {Fm Fs : FourSpace → X}
    (hm : Fm=ᶠ[𝓝 (boundaryAxis (-1))] Fs)
    (hp : Fm=ᶠ[𝓝 (boundaryAxis 1)] Fs) :
    ∀ p∈movingZero∩stationaryZero,Fm=ᶠ[𝓝 p] Fs := by
  intro p hp'
  rw [movingZero_inter_stationaryZero] at hp'
  rcases hp' with rfl|rfl
  · exact hm
  · exact hp

theorem exists_native_exact_open_band_glue
    {X : Type*} [TopologicalSpace X]
    (K₁ K₂ O₁ O₂ : Set FourSpace)
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂) (hKO₁ : K₁⊆O₁) (hKO₂ : K₂⊆O₂)
    (F₁ F₂ : FourSpace → X)
    (hF₁ : ContinuousOn F₁ O₁) (hF₂ : ContinuousOn F₂ O₂)
    (hgerm : ∀ x∈K₁∩K₂,F₁=ᶠ[𝓝 x] F₂) :
    ∃ U V : Set FourSpace,IsOpen U ∧ IsOpen V ∧ K₁⊆U ∧ K₂⊆V ∧
      U⊆O₁ ∧ V⊆O₂ ∧
      (∀ x∈U∩V,F₁ x=F₂ x) ∧
    ∃ F : C(↥(U∪V),X),
      (∀ p : ↥(U∪V),p.val∈U → F p=F₁ p.val) ∧
      (∀ p : ↥(U∪V),p.val∈V → F p=F₂ p.val) := by
  classical
  let W : Set FourSpace := interior {x | F₁ x=F₂ x}
  have hW : IsOpen W := isOpen_interior
  have hKW : K₁∩K₂⊆W := by
    intro x hx
    exact mem_interior_iff_mem_nhds.mpr (hgerm x hx)
  have hdisj : Disjoint (K₁\W) K₂ := by
    apply Set.disjoint_left.mpr
    intro x hx hx₂
    exact hx.2 (hKW ⟨hx.1,hx₂⟩)
  obtain ⟨A,B,hA,hB,hKA,hKB,hAB⟩ := normal_separation (hK₁.isClosed.sdiff hW) hK₂.isClosed hdisj
  let U := (A∪W)∩O₁
  let V := B∩O₂
  have hU : IsOpen U := (hA.union hW).inter hO₁
  have hV : IsOpen V := hB.inter hO₂
  have hK₁U : K₁⊆U := by
    intro x hx
    refine ⟨?_,hKO₁ hx⟩
    by_cases hxW : x∈W
    · exact Or.inr hxW
    · exact Or.inl (hKA ⟨hx,hxW⟩)
  have hK₂V : K₂⊆V := fun x hx => ⟨hKB hx,hKO₂ hx⟩
  have hEq : ∀ x∈U∩V,F₁ x=F₂ x := by
    rintro x ⟨hxU,hxV⟩
    have hxW : x∈W := by
      rcases hxU.1 with hxA|hxW
      · exact False.elim ((Set.disjoint_left.mp hAB) hxA hxV.1)
      · exact hxW
    exact (interior_subset (s:={x : FourSpace | F₁ x=F₂ x})) hxW
  let G : ↥(U∪V) → X := fun p => if p.val∈U then F₁ p.val else F₂ p.val
  have hGU (p : ↥(U∪V)) (hp : p.val∈U) : G p=F₁ p.val := by
    simp only [G,ite_eq_left hp]
  have hGV (p : ↥(U∪V)) (hp : p.val∈V) : G p=F₂ p.val := by
    dsimp only [G]
    split_ifs with h
    · exact hEq p.val ⟨h,hp⟩
    · rfl
  have hG : Continuous G := by
    rw [continuous_iff_continuousAt]
    intro p
    rcases p.property with hp|hp
    · have hc := (hF₁.continuousAt (hO₁.mem_nhds hp.2)).comp continuous_subtype_val.continuousAt
      apply hc.congr_of_eventuallyEq
      filter_upwards [(hU.preimage continuous_subtype_val).mem_nhds hp] with q hq
      exact hGU q hq
    · have hc := (hF₂.continuousAt (hO₂.mem_nhds hp.2)).comp continuous_subtype_val.continuousAt
      apply hc.congr_of_eventuallyEq
      filter_upwards [(hV.preimage continuous_subtype_val).mem_nhds hp] with q hq
      exact hGV q hq
  exact ⟨U,V,hU,hV,hK₁U,hK₂V,inter_subset_right,inter_subset_right,hEq,⟨G,hG⟩,hGU,hGV⟩

end Poincare4D.ActualNativeOpenBandGluing
