import OriginalNormalCollapseTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
namespace Poincare4D.ActualOriginalNormalTubeCollapse

variable {X Y K : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace K]

/-- Exact collapse value on the actual open product embedding. -/
theorem openProductCollapse_apply (Q : Opens X) (e : Y×K ≃ₜ Q) (w : Y×K) :
    openProductCollapse Q e (e w).val=(w.1 : OnePoint Y) := by
  unfold openProductCollapse
  rw [dite_eq_left (e w).property]
  change ((e.symm (e w)).1 : OnePoint Y)=_
  rw [e.symm_apply_apply]

/-- No finite point is collapsed to infinity. -/
theorem openProductCollapse_infty_iff (Q : Opens X) (e : Y×K ≃ₜ Q) (x : X) :
    openProductCollapse Q e x=OnePoint.infty ↔ x∉Q := by
  by_cases hx : x∈Q <;> simp [openProductCollapse,hx]

/-- COMPLETE preimage of any set of finite normal values, not merely isolated points. -/
theorem openProductCollapse_preimage_finite (Q : Opens X) (e : Y×K ≃ₜ Q) (A : Set Y) :
    openProductCollapse Q e ⁻¹' (OnePoint.some '' A)=
      (fun w : Y×K => (e w).val) '' (A ×ˢ (univ : Set K)) := by
  ext x
  constructor
  · intro hm
    by_cases hx : x∈Q
    · change openProductCollapse Q e x∈OnePoint.some '' A at hm
      rw [openProductCollapse,dite_eq_left hx] at hm
      rcases hm with ⟨y,hy,he⟩
      have hy' : (e.symm ⟨x,hx⟩).1∈A := (OnePoint.coe_injective he) ▸ hy
      exact ⟨e.symm ⟨x,hx⟩,⟨hy',mem_univ _⟩,congrArg Subtype.val (e.apply_symm_apply ⟨x,hx⟩)⟩
    · change openProductCollapse Q e x∈OnePoint.some '' A at hm
      rw [openProductCollapse,dite_eq_right hx] at hm
      exact (OnePoint.infty_notMem_image_coe hm).elim
  · rintro ⟨w,hw,rfl⟩
    change openProductCollapse Q e (e w).val∈OnePoint.some '' A
    rw [openProductCollapse_apply]
    exact ⟨w.1,hw.1,rfl⟩

/-- Compact normal sets have compact full physical preimages through the compact fibre. -/
theorem openProductCollapse_preimage_compact [CompactSpace K]
    (Q : Opens X) (e : Y×K ≃ₜ Q) {A : Set Y} (hA : IsCompact A) :
    IsCompact (openProductCollapse Q e ⁻¹' (OnePoint.some '' A)) := by
  rw [openProductCollapse_preimage_finite]
  exact (hA.prod (isCompact_univ : IsCompact (univ : Set K))).image
    (continuous_subtype_val.comp e.continuous)

omit [TopologicalSpace Y] in
/-- A set avoiding infinity consists exactly of its finite points. -/
theorem onePoint_finite_set (V : Set (OnePoint Y)) (hV : OnePoint.infty∉V) :
    V=OnePoint.some '' (OnePoint.some ⁻¹' V) := by
  ext y
  cases y using OnePoint.rec with
  | infty => simp [hV]
  | coe y => simp

/-- The collapse is genuinely continuous across the physical tube boundary.
Compactness of the entire fibre and Hausdorff X supply the missing outside-neighborhood control. -/
theorem openProductCollapse_continuous [T2Space X] [CompactSpace K]
    (Q : Opens X) (e : Y×K ≃ₜ Q) : Continuous (openProductCollapse Q e) := by
  apply continuous_def.mpr
  intro V hV
  by_cases hi : OnePoint.infty∈V
  · have hC : IsCompact ((OnePoint.some ⁻¹' V : Set Y)ᶜ) := (OnePoint.isOpen_def.mp hV).1 hi
    have hCV : Vᶜ=OnePoint.some '' ((OnePoint.some ⁻¹' V : Set Y)ᶜ) := by
      rw [onePoint_finite_set Vᶜ (by simpa using hi),preimage_compl]
    rw [←isClosed_compl_iff,←preimage_compl,hCV]
    exact (openProductCollapse_preimage_compact Q e hC).isClosed
  · have hA : IsOpen (OnePoint.some ⁻¹' V : Set Y) :=
      OnePoint.continuous_coe.isOpen_preimage _ hV
    rw [onePoint_finite_set V hi,openProductCollapse_preimage_finite]
    change IsOpen ((Subtype.val ∘ e) '' ((OnePoint.some ⁻¹' V) ×ˢ (univ : Set K)))
    rw [image_comp]
    exact Q.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ (e.isOpenMap _ (hA.prod isOpen_univ))

end Poincare4D.ActualOriginalNormalTubeCollapse
#print axioms Poincare4D.ActualOriginalNormalTubeCollapse.openProductCollapse_continuous
