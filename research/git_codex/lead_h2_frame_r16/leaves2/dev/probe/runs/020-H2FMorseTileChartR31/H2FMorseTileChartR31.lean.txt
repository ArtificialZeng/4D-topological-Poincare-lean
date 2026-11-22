import H2FMorseTileGaugeR31

noncomputable section
set_option autoImplicit false
open Set Function Topology Metric

namespace Poincare4D.H2F

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private def toTile (x : E × F) : E × F := (‖x‖ / tileRadiusR31 x) • x
private def fromTile (y : E × F) : E × F := (tileRadiusR31 y / ‖y‖) • y

private theorem radius_toTile (x : E × F) : tileRadiusR31 (toTile x) = ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx,toTile,tileRadiusR31,tileGaugeR31]
  · unfold toTile
    rw [tileRadius_smul_R31 (div_nonneg (norm_nonneg x) (tileRadius_nonneg_R31 x)),
      div_mul_cancel₀ _ (tileRadius_pos_R31 hx).ne']

private theorem norm_fromTile (x : E × F) : ‖fromTile x‖ = tileRadiusR31 x := by
  by_cases hx : x = 0
  · simp [hx,fromTile,tileRadiusR31,tileGaugeR31]
  · unfold fromTile
    rw [norm_smul,Real.norm_of_nonneg (div_nonneg (tileRadius_nonneg_R31 x) (norm_nonneg x)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx)]

private theorem continuous_of_norm_bound {G : Type*} [NormedAddCommGroup G]
    {H : Type*} [NormedAddCommGroup H] (f : G → H) (hf : f 0 = 0)
    (hbound : ∀ x, ‖f x‖ ≤ 2 * ‖x‖) : ContinuousAt f 0 := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨ε/3,by linarith,?_⟩
  intro y hy
  rw [hf,dist_zero_right]
  rw [dist_zero_right] at hy
  exact (hbound y).trans_lt (by linarith)

private theorem toTile_continuous : Continuous (toTile : E × F → E × F) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst x
    apply continuous_of_norm_bound toTile (by simp [toTile])
    intro y
    exact (tileRadius_bounds_R31 (toTile y)).1.trans (by rw [radius_toTile])
  · exact (continuous_norm.continuousAt.div tileRadius_continuous_R31.continuousAt
      (tileRadius_pos_R31 hx).ne').smul continuousAt_id

private theorem fromTile_continuous : Continuous (fromTile : E × F → E × F) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst x
    apply continuous_of_norm_bound fromTile (by simp [fromTile])
    intro y
    rw [norm_fromTile]
    exact (tileRadius_bounds_R31 y).2
  · exact (tileRadius_continuous_R31.continuousAt.div continuous_norm.continuousAt
      (norm_ne_zero_iff.mpr hx)).smul continuousAt_id

/-- The origin-preserving homeomorphism between the product max ball and
the actual two-constraint quadratic tile. Its angular directions are fixed. -/
def tileRadialHomeomorphR31 : (E × F) ≃ₜ (E × F) where
  toFun := toTile
  invFun := fromTile
  left_inv x := by
    by_cases hx : x = 0
    · simp [hx,toTile,fromTile]
    · have hn := (norm_pos_iff.mpr hx).ne'
      have hr := (tileRadius_pos_R31 hx).ne'
      have q := div_nonneg (norm_nonneg x) (tileRadius_nonneg_R31 x)
      have hh : ‖toTile x‖ = (‖x‖ / tileRadiusR31 x) * ‖x‖ := by
        rw [toTile,norm_smul,Real.norm_of_nonneg q]
      change (tileRadiusR31 (toTile x) / ‖toTile x‖) • toTile x = x
      rw [radius_toTile,hh]
      unfold toTile
      rw [smul_smul,show ‖x‖ / ((‖x‖ / tileRadiusR31 x) * ‖x‖) * (‖x‖ / tileRadiusR31 x) = 1 by
        field_simp [hn,hr],one_smul]
  right_inv x := by
    by_cases hx : x = 0
    · simp [hx,toTile,fromTile]
    · have hn := (norm_pos_iff.mpr hx).ne'
      have hr := (tileRadius_pos_R31 hx).ne'
      have q := div_nonneg (tileRadius_nonneg_R31 x) (norm_nonneg x)
      have hh : tileRadiusR31 (fromTile x) = (tileRadiusR31 x / ‖x‖) * tileRadiusR31 x :=
        tileRadius_smul_R31 q x
      change (‖fromTile x‖ / tileRadiusR31 (fromTile x)) • fromTile x = x
      rw [norm_fromTile,hh]
      unfold fromTile
      rw [smul_smul,show tileRadiusR31 x / ((tileRadiusR31 x / ‖x‖) * tileRadiusR31 x) *
        (tileRadiusR31 x / ‖x‖) = 1 by field_simp [hn,hr],one_smul]
  continuous_toFun := toTile_continuous
  continuous_invFun := fromTile_continuous

theorem tileRadial_apply_R31 (x : E×F) :
    tileRadialHomeomorphR31 x = (‖x‖ / tileRadiusR31 x) • x := rfl

theorem tileRadial_gauge_R31 (x : E×F) : tileGaugeR31 (tileRadialHomeomorphR31 x) = ‖x‖^2 := by
  rw [← tileRadius_sq_R31]
  exact congrArg (· ^ 2) (radius_toTile x)

end Poincare4D.H2F
