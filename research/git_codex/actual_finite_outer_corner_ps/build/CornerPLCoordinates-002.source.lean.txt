import FiniteOuterCornerTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualFiniteOuterCornerPS
open Set Metric Topology GlobalSelfPlumbing PlumbingCorner

def fold (p : ℝ × ℝ) : ℝ × ℝ := (p.1-p.2,min p.1 p.2)

theorem deficits_fold (p : ℝ × ℝ) : deficits (fold p) = p := by
  by_cases h : p.1 ≤ p.2
  · simp only [deficits,fold,min_eq_left h,max_eq_right (sub_nonpos.mpr h),
      max_eq_left (by linarith : 0 ≤ -(p.1-p.2)),add_zero]
    apply Prod.ext
    · rfl
    · dsimp; ring
  · have h' := le_of_not_ge h
    simp only [deficits,fold,min_eq_right h',max_eq_left (sub_nonneg.mpr h'),
      max_eq_right (by linarith : -(p.1-p.2) ≤ 0),add_zero]
    apply Prod.ext
    · dsimp; ring
    · rfl

theorem fold_deficits (p : ℝ × ℝ) : fold (deficits p) = p := by
  by_cases h : 0 ≤ p.1
  · have h' : -p.1 ≤ 0 := neg_nonpos.mpr h
    simp only [deficits,fold,max_eq_left h,max_eq_right h',add_zero]
    rw [min_eq_right (by linarith : p.2 ≤ p.2+p.1)]
    apply Prod.ext
    · dsimp; ring
    · rfl
  · have h' : p.1 ≤ 0 := le_of_not_ge h
    simp only [deficits,fold,max_eq_right h',max_eq_left (neg_nonneg.mpr h'),add_zero]
    rw [min_eq_left (by linarith : p.2 ≤ p.2 + -p.1)]
    apply Prod.ext
    · dsimp; ring
    · rfl

theorem deficits_nonneg (p : HalfPlane) :
    0 ≤ (deficits p.val).1 ∧ 0 ≤ (deficits p.val).2 := by
  exact ⟨add_nonneg p.property (le_max_right _ _),add_nonneg p.property (le_max_right _ _)⟩

theorem isOpen_domain : IsOpen domain := by
  change IsOpen ({p : H | p.1.val.2 + max p.1.val.1 0 < 1} ∩
    ({p : H | p.1.val.2 + max (-p.1.val.1) 0 < normalRadius/2} ∩
    ({p : H | p.2.1 ∈ Ioo (-Real.pi) Real.pi} ∩
     {p : H | p.2.2 ∈ Ioo (-Real.pi) Real.pi})))
  exact (isOpen_lt (by fun_prop) continuous_const).inter
    ((isOpen_lt (by fun_prop) continuous_const).inter
    ((isOpen_Ioo.preimage (by fun_prop)).inter (isOpen_Ioo.preimage (by fun_prop))))

def sourceEquiv : domain ≃ₜ OuterCornerSource where
  toFun p :=
    ((⟨(deficits p.val.1.val).1,(deficits_nonneg p.val.1).1,p.property.1⟩,
      ⟨p.val.2.1,p.property.2.2.1⟩),
     (⟨(deficits p.val.1.val).2,(deficits_nonneg p.val.1).2,p.property.2.1⟩,
      ⟨p.val.2.2,p.property.2.2.2⟩))
  invFun q := ⟨(⟨fold (q.1.1.val,q.2.1.val),le_min q.1.1.property.1 q.2.1.property.1⟩,
      (q.1.2.val,q.2.2.val)),by
        change (deficits (fold (q.1.1.val,q.2.1.val))).1 < 1 ∧
          (deficits (fold (q.1.1.val,q.2.1.val))).2 < normalRadius/2 ∧ _
        rw [deficits_fold]
        exact ⟨q.1.1.property.2,q.2.1.property.2,q.1.2.property,q.2.2.property⟩⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      exact fold_deficits p.val.1.val
    · rfl
  right_inv q := by
    have h := deficits_fold (q.1.1.val,q.2.1.val)
    apply Prod.ext
    · apply Prod.ext
      · apply Subtype.ext
        exact congrArg Prod.fst h
      · rfl
    · apply Prod.ext
      · apply Subtype.ext
        exact congrArg Prod.snd h
      · rfl
  continuous_toFun := by unfold deficits; fun_prop
  continuous_invFun := by unfold fold; fun_prop

def center : domain := sourceEquiv.symm outerCornerSourceCenter

theorem center_raw : raw center.val = ((0,0),(0,0)) := by
  simp [center,sourceEquiv,outerCornerSourceCenter,fold,raw,BoundaryPhaseCoordinates.zeroAngle]

theorem height_zero_iff (p : domain) :
    (deficits p.val.1.val).1 = 0 ∨ (deficits p.val.1.val).2 = 0 ↔ p.val.1.val.2 = 0 := by
  have hp := p.val.1.property
  by_cases h : 0 ≤ p.val.1.val.1
  · simp only [deficits,max_eq_left h,max_eq_right (neg_nonpos.mpr h),add_zero]
    constructor
    · rintro (hh | hh)
      · linarith
      · exact hh
    · exact Or.inr
  · have hn : p.val.1.val.1 ≤ 0 := le_of_not_ge h
    simp only [deficits,max_eq_right hn,max_eq_left (neg_nonneg.mpr hn),add_zero]
    constructor
    · rintro (hh | hh)
      · exact hh
      · linarith
    · exact Or.inl

end Poincare4D.ActualFiniteOuterCornerPS
