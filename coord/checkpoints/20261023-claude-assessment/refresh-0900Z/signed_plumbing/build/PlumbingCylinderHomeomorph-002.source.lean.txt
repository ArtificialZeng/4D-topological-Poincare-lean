import PlumbingCylinderModel

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualPlumbingMappingCylinder
open Set Metric Topology unitInterval
open GlobalSelfPlumbing

lemma continuous_modelRay :
    Continuous (fun p : CrossBoundary × ℝ => modelRay p.1 p.2) := by
  unfold modelRay radiusForward
  apply Continuous.prodMk
  · apply Continuous.smul (M := ℝ)
    · apply Continuous.div
      · fun_prop
      · fun_prop
      · intro p; exact (boundary_norm_pos p.1).1.ne'
    · fun_prop
  · apply Continuous.smul (M := ℝ)
    · apply Continuous.div
      · fun_prop
      · fun_prop
      · intro p; exact (boundary_norm_pos p.1).2.ne'
    · fun_prop

lemma continuous_modelForward : Continuous modelForward :=
  ((continuous_modelRay.comp (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd))).subtype_mk _).subtype_mk _

lemma continuous_inverseTimeValue : Continuous inverseTimeValue := by
  unfold inverseTimeValue
  fun_prop

lemma continuous_inverseAmbient : Continuous inverseAmbient := by
  have ht := continuous_inverseTimeValue
  have hden : ∀ p : CrossAway, (2 : ℝ) - inverseTimeValue p ≠ 0 := by
    intro p
    have h := inverseTime_le_one p
    linarith
  unfold inverseAmbient radiusRecover
  apply Continuous.prodMk
  · apply Continuous.smul (M := ℝ)
    · apply Continuous.div
      · apply Continuous.div
        · fun_prop
        · fun_prop
        · exact hden
      · fun_prop
      · intro p; exact (norm_pos_iff.mpr p.property.1).ne'
    · fun_prop
  · apply Continuous.smul (M := ℝ)
    · apply Continuous.div
      · apply Continuous.div
        · fun_prop
        · fun_prop
        · exact hden
      · fun_prop
      · intro p; exact (norm_pos_iff.mpr p.property.2).ne'
    · fun_prop

lemma continuous_modelInverse : Continuous modelInverse :=
  ((continuous_inverseAmbient.subtype_mk _).subtype_mk _).prodMk
    (continuous_inverseTimeValue.subtype_mk _)

/-- The original cross, retaining both complex phases, is foliated by the
reverse original plumbing trajectories away from its two axes. -/
def modelHomeomorph : (CrossBoundary × PositiveTime) ≃ₜ CrossAway where
  toFun := modelForward
  invFun := modelInverse
  left_inv := fun p => modelInverse_forward p.1 p.2
  right_inv := modelForward_inverse
  continuous_toFun := continuous_modelForward
  continuous_invFun := continuous_modelInverse

end Poincare4D.ActualPlumbingMappingCylinder
