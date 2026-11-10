import CompletionEndControl

noncomputable section
set_option autoImplicit false
namespace Poincare4D.IdealHandleModel
open Set Metric Topology Function
open Poincare4D.IdealWholeModel
open Poincare4D.BingShrinking
variable {X Y : Type} [MetricSpace X] [MetricSpace Y]

/-- The inverse radial bound turns closedness of q into closedness at the new point.
Away from it, closedness follows from the punctured homeomorphism. -/
theorem isClosedMap_completePunctured (q : X → Y) (hq : IsClosedMap q) (C : Set X)
    (y₀ : Y) (hf : q ⁻¹' {y₀} = C) (h : ↥Cᶜ ≃ₜ ↥(({y₀} : Set Y)ᶜ))
    (hb : ∀ x : ↥Cᶜ, dist (q x) (h x) ≤ dist (q x) y₀ / 2) :
    IsClosedMap (completePunctured C y₀ h) := by
  classical
  let F := completePunctured C y₀ h
  have hrad := completePunctured_radial_bound q C y₀ hf h hb
  intro S hS
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro y hy
  by_cases hey : y = y₀
  · subst y
    have hnot : y₀ ∉ q '' S := by
      rintro ⟨x,hxS,hxq⟩
      have hxC : x ∈ C := hf ▸ hxq
      exact hy ⟨x,hxS,completePunctured_on C y₀ h hxC⟩
    obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.1 ((hq S hS).isOpen_compl.mem_nhds hnot)
    apply Metric.mem_nhds_iff.2
    refine ⟨δ/2,by linarith,?_⟩
    intro z hz hzin
    obtain ⟨x,hxS,rfl⟩ := hzin
    have hqx : q x ∈ ball y₀ δ := by
      have := (hrad x).2
      have hz' : dist (F x) y₀ < δ/2 := hz
      change dist (q x) y₀ < δ
      change dist (q x) y₀ ≤ 2 * dist (F x) y₀ at this
      linarith
    exact hd hqx ⟨x,hxS,rfl⟩
  · let T : Set ↥(({y₀} : Set Y)ᶜ) := h '' (Subtype.val ⁻¹' S)
    have hT : IsClosed T := h.isClosedMap _ (hS.preimage continuous_subtype_val)
    obtain ⟨V,hV,heV⟩ := isOpen_induced_iff.1 hT.isOpen_compl
    have hyT : (⟨y,hey⟩ : ↥(({y₀} : Set Y)ᶜ)) ∉ T := by
      rintro ⟨x,hxS,hxy⟩
      exact hy ⟨x,hxS,(completePunctured_off C y₀ h x.2).trans (congrArg Subtype.val hxy)⟩
    have hyV : y ∈ V := by
      have := hyT
      change (⟨y,hey⟩ : ↥(({y₀} : Set Y)ᶜ)) ∈ Tᶜ at this
      rw [← heV] at this
      exact this
    apply Filter.mem_of_superset ((hV.inter isClosed_singleton.isOpen_compl).mem_nhds ⟨hyV,hey⟩)
    rintro z ⟨hzV,hzy⟩ ⟨x,hxS,hxz⟩
    have hxC : x ∉ C := by
      intro hxC
      exact hzy (hxz.symm.trans (completePunctured_on C y₀ h hxC))
    have hzT : (⟨z,hzy⟩ : ↥(({y₀} : Set Y)ᶜ)) ∈ T :=
      ⟨⟨x,hxC⟩,hxS,Subtype.ext ((completePunctured_off C y₀ h hxC).symm.trans hxz)⟩
    have hzTc : (⟨z,hzy⟩ : ↥(({y₀} : Set Y)ᶜ)) ∈ Tᶜ := by
      rw [← heV]
      exact hzV
    exact hzTc hzT

theorem isProperMap_completePunctured (q : X → Y) (hq : IsProperMap q) (C : Set X)
    (y₀ : Y) (hf : q ⁻¹' {y₀} = C) (h : ↥Cᶜ ≃ₜ ↥(({y₀} : Set Y)ᶜ))
    (hb : ∀ x : ↥Cᶜ, dist (q x) (h x) ≤ dist (q x) y₀ / 2) :
    IsProperMap (completePunctured C y₀ h) := by
  have hC : IsCompact C := hf ▸ hq.isCompact_preimage isCompact_singleton
  refine isProperMap_iff_isClosedMap_and_compact_fibers.2 ⟨
    continuous_completePunctured q hq.continuous C hC.isClosed y₀ hf h hb,
    isClosedMap_completePunctured q hq.isClosedMap C y₀ hf h hb,?_⟩
  intro y
  by_cases hy : y = y₀
  · subst y
    rw [completePunctured_fibre]
    exact hC
  · exact (completePunctured_singleton C y₀ h y hy).isCompact

/-- All noncompact end control is discharged before the local shrinking step. -/
theorem exists_controlled_completion (q : X → Y) (hq : IsProperMap q) (hs : Surjective q)
    (C A : Set X) (y₀ : Y) (hf : q ⁻¹' {y₀} = C) (hC : C.Nonempty)
    (hCA : Disjoint C A)
    (ha : MajorantNearHomeomorphismRel (imageRestriction q Cᶜ) (Subtype.val ⁻¹' A))
    (η : X → ℝ) (hη : Continuous η) (hp : ∀ x, 0 < η x) :
    ∃ F : X → Y, IsProperMap F ∧ IsQuotientMap F ∧ F ⁻¹' {y₀} = C ∧
      (∀ y, y ≠ y₀ → (F ⁻¹' {y}).Subsingleton) ∧
      (∀ x, dist (q x) (F x) < η x / 2) ∧ ∀ x ∈ A, F x = q x := by
  classical
  let ε : ↥Cᶜ → ℝ := fun x => min (η x / 2) (dist (q x) y₀ / 2)
  have hc : Continuous ε := (hη.comp continuous_subtype_val |>.div_const 2).min
    (((hq.continuous.comp continuous_subtype_val).dist continuous_const).div_const 2)
  have hpos : ∀ x : ↥Cᶜ, 0 < ε x := by
    intro x
    apply lt_min (by exact div_pos (hp x) (by norm_num))
    apply div_pos _ (by norm_num)
    apply dist_pos.2
    intro hx
    exact x.2 (hf ▸ hx)
  obtain ⟨e,he,heA⟩ := ha ε hc hpos
  let h : ↥Cᶜ ≃ₜ ↥(({y₀} : Set Y)ᶜ) := e.trans (Homeomorph.setCongr (punctured_image q hs C y₀ hf))
  have hb : ∀ x : ↥Cᶜ, dist (q x) (h x) ≤ dist (q x) y₀ / 2 := by
    intro x
    exact le_of_lt ((he x).trans_le (min_le_right _ _))
  let F := completePunctured C y₀ h
  have hF := isProperMap_completePunctured q hq C y₀ hf h hb
  refine ⟨F,hF,hF.isClosedMap.isQuotientMap hF.continuous
    (completePunctured_surjective C hC y₀ h),completePunctured_fibre C y₀ h,
    completePunctured_singleton C y₀ h,?_,?_⟩
  · intro x
    by_cases hx : x ∈ C
    · have hqx : q x = y₀ := by simpa only [← hf,mem_preimage,mem_singleton_iff] using hx
      change dist (q x) (completePunctured C y₀ h x) < η x / 2
      rw [completePunctured_on C y₀ h hx,hqx,dist_self]
      exact div_pos (hp x) (by norm_num)
    · change dist (q x) (completePunctured C y₀ h x) < η x / 2
      rw [completePunctured_off C y₀ h hx]
      exact (he ⟨x,hx⟩).trans_le (min_le_left _ _)
  · intro x hxA
    have hx : x ∉ C := fun hxC => Set.disjoint_left.1 hCA hxC hxA
    change completePunctured C y₀ h x = q x
    rw [completePunctured_off C y₀ h hx]
    exact congrArg Subtype.val (heA ⟨x,hx⟩ hxA)

end Poincare4D.IdealHandleModel
