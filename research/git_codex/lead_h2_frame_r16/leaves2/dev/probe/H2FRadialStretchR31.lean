import H2FStatementsR31

noncomputable section
set_option autoImplicit false
open Set Function Topology

namespace Poincare4D.H2F

section Norm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An invertible angular change on each norm sphere, with unchanged radius. -/
def radialLinearR31 (e : E ≃L[ℝ] E) (x : E) : E := (‖x‖ / ‖e x‖) • e x

theorem radialLinear_norm_R31 (e : E ≃L[ℝ] E) (x : E) : ‖radialLinearR31 e x‖ = ‖x‖ := by
  by_cases h : x = 0
  · simp [radialLinearR31,h]
  · have he : e x ≠ 0 := fun h0 => h (e.injective (h0.trans (map_zero e).symm))
    rw [radialLinearR31,norm_smul,Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr he)]

theorem radialLinear_continuous_R31 (e : E ≃L[ℝ] E) : Continuous (radialLinearR31 e) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases h : x = 0
  · subst x
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε,hε,fun y hy => ?_⟩
    have hz : radialLinearR31 e 0 = 0 := by simp [radialLinearR31]
    rw [hz,dist_zero_right,radialLinear_norm_R31]
    simpa only [dist_zero_right] using hy
  · have he : e x ≠ 0 := fun h0 => h (e.injective (h0.trans (map_zero e).symm))
    exact (continuous_norm.continuousAt.div (continuous_norm.continuousAt.comp e.continuous.continuousAt)
      (norm_ne_zero_iff.mpr he)).smul e.continuous.continuousAt

theorem radialLinear_left_inv_R31 (e : E ≃L[ℝ] E) (x : E) :
    radialLinearR31 e.symm (radialLinearR31 e x) = x := by
  by_cases h : x = 0
  · simp [h,radialLinearR31]
  · have he : e x ≠ 0 := fun h0 => h (e.injective (h0.trans (map_zero e).symm))
    have hcoef : 0 ≤ ‖x‖ / ‖e x‖ := div_nonneg (norm_nonneg _) (norm_nonneg _)
    have hs : e.symm (radialLinearR31 e x) = (‖x‖ / ‖e x‖) • x := by
      rw [radialLinearR31,map_smul,e.symm_apply_apply]
    have hn : ‖e.symm (radialLinearR31 e x)‖ = (‖x‖ / ‖e x‖) * ‖x‖ := by
      rw [hs,norm_smul,Real.norm_of_nonneg hcoef]
    have hc : ‖x‖ / ((‖x‖ / ‖e x‖) * ‖x‖) * (‖x‖ / ‖e x‖) = 1 := by
      field_simp [norm_ne_zero_iff.mpr h,norm_ne_zero_iff.mpr he]
    change (‖radialLinearR31 e x‖ / ‖e.symm (radialLinearR31 e x)‖) •
      e.symm (radialLinearR31 e x) = x
    rw [radialLinear_norm_R31,hn,hs,smul_smul,hc,one_smul]

def radialLinearHomeomorphR31 (e : E ≃L[ℝ] E) : E ≃ₜ E where
  toFun := radialLinearR31 e
  invFun := radialLinearR31 e.symm
  left_inv := radialLinear_left_inv_R31 e
  right_inv := radialLinear_left_inv_R31 e.symm
  continuous_toFun := radialLinear_continuous_R31 e
  continuous_invFun := radialLinear_continuous_R31 e.symm

theorem radialLinear_eq_of_norm_eq_R31 (e : E ≃L[ℝ] E) {x : E}
    (hn : ‖e x‖ = ‖x‖) : radialLinearR31 e x = e x := by
  by_cases h : x = 0
  · simp [radialLinearR31,h]
  · rw [radialLinearR31,hn,div_self (norm_ne_zero_iff.mpr h),one_smul]

end Norm
end Poincare4D.H2F
