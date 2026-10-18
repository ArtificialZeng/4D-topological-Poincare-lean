import TimeMaps

/-! The actual middle-time seam of the two closed half cylinders. -/
noncomputable section
set_option autoImplicit false
open Set
open scoped ContinuousMap

namespace LashofFormalPathConcat

variable {P : Type*} [TopologicalSpace P]

omit [TopologicalSpace P] in
theorem seam_time (s : ↥(DS028.leftHalf (P := P) ∩ DS028.rightHalf)) :
    (s.val.2 : ℝ) = 1 / 2 :=
  le_antisymm s.property.1 s.property.2

/-- The intersection of the two closed halves is the original parameter
space at literal time one half. -/
def seamHomeomorph (P : Type*) [TopologicalSpace P] :
    P ≃ₜ ↥(DS028.leftHalf (P := P) ∩ DS028.rightHalf) where
  toFun p := ⟨(p, ⟨(1 / 2 : ℝ), by norm_num⟩), by
    constructor <;> change (1 / 2 : ℝ) ≤ 1 / 2 <;> exact le_rfl⟩
  invFun s := s.val.1
  left_inv _ := rfl
  right_inv s := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    apply Subtype.ext
    exact (seam_time s).symm
  continuous_toFun := (continuous_id.prodMk continuous_const).subtype_mk _
  continuous_invFun := continuous_fst.comp continuous_subtype_val

@[simp] theorem seamHomeomorph_apply_fst (p : P) :
    ((seamHomeomorph P) p).val.1 = p := rfl

@[simp] theorem seamHomeomorph_symm_apply
    (s : ↥(DS028.leftHalf (P := P) ∩ DS028.rightHalf)) :
    (seamHomeomorph P).symm s = s.val.1 := rfl

/-- The left time rescaling takes the whole seam to original time one. -/
theorem doubleLeft_seam
    (s : ↥(DS028.leftHalf (P := P) ∩ DS028.rightHalf)) :
    DS028.doubleLeft ⟨s.val, s.property.1⟩ =
      DS028.atTime 1 ((seamHomeomorph P).symm s) := by
  refine Prod.ext rfl ?_
  apply Subtype.ext
  change 2 * (s.val.2 : ℝ) = 1
  rw [seam_time]
  norm_num

/-- The right time rescaling takes the whole seam to original time zero. -/
theorem doubleRight_seam
    (s : ↥(DS028.leftHalf (P := P) ∩ DS028.rightHalf)) :
    DS028.doubleRight ⟨s.val, s.property.2⟩ =
      DS028.atTime 0 ((seamHomeomorph P).symm s) := by
  refine Prod.ext rfl ?_
  apply Subtype.ext
  change 2 * (s.val.2 : ℝ) - 1 = 0
  rw [seam_time]
  norm_num

end LashofFormalPathConcat

#print axioms LashofFormalPathConcat.seamHomeomorph
#print axioms LashofFormalPathConcat.doubleLeft_seam
#print axioms LashofFormalPathConcat.doubleRight_seam
