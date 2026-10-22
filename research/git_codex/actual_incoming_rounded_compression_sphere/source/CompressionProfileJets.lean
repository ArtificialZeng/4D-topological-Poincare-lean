import CompressionMiddleRank

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualRoundedCompressionProfiles
open Set Metric Filter Topology Function
open scoped Manifold ContDiff
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts

/-- A one-sided constant restriction genuinely determines the full derivative
at its endpoint, because the full function is differentiable there. -/
theorem deriv_zero_of_right_constant {f:ℝ→ℝ} {h:ℝ} (hf:DifferentiableAt ℝ f h)
    (hc:∀ x∈Ici h,f x=f h) : deriv f h=0 := by
  have hz:HasDerivWithinAt f 0 (Ici h) h :=
    (hasDerivWithinAt_const h (Ici h) (f h)).congr_of_mem hc (by simp)
  exact (uniqueDiffWithinAt_Ici h).eq_deriv _ hf.hasDerivAt.hasDerivWithinAt hz

theorem deriv_zero_of_left_constant {f:ℝ→ℝ} {h:ℝ} (hf:DifferentiableAt ℝ f h)
    (hc:∀ x∈Iic h,f x=f h) : deriv f h=0 := by
  have hz:HasDerivWithinAt f 0 (Iic h) h :=
    (hasDerivWithinAt_const h (Iic h) (f h)).congr_of_mem hc (by simp)
  exact (uniqueDiffWithinAt_Iic h).eq_deriv _ hf.hasDerivAt.hasDerivWithinAt hz

theorem phaseClock_deriv_flat (δ:ℝ) {b h:ℝ} (hb:0<b) (hh:b≤|h|) :
    deriv (phaseClock δ b) h=0 := by
  rcases le_abs.mp hh with hr|hl
  · apply deriv_zero_of_right_constant ((phaseClock_smooth δ b).contDiffAt.differentiableAt (by simp))
    intro x hx
    rw [phaseClock_high δ hb (hr.trans hx),phaseClock_high δ hb hr]
  · apply deriv_zero_of_left_constant ((phaseClock_smooth δ b).contDiffAt.differentiableAt (by simp))
    intro x hx
    change x≤h at hx
    rw [phaseClock_low δ hb (by linarith),phaseClock_low δ hb (by linarith)]

theorem radialProfile_deriv_flat {a b h:ℝ} (hab:a<b) (hb:b<1/2) (hh:b≤|h|) :
    deriv (radialProfile a b) h=0 := by
  rcases le_abs.mp hh with hr|hl
  · apply deriv_zero_of_right_constant ((radialProfile_smooth hab hb).contDiffAt.differentiableAt (by simp))
    intro x hx
    rw [radialProfile_outer hab (le_trans (hr.trans hx) (le_abs_self x)),radialProfile_outer hab (le_trans hr (le_abs_self h))]
  · apply deriv_zero_of_left_constant ((radialProfile_smooth hab hb).contDiffAt.differentiableAt (by simp))
    intro x hx
    change x≤h at hx
    rw [radialProfile_outer hab (by linarith [neg_le_abs x]),radialProfile_outer hab (by linarith [neg_le_abs h])]

theorem sphere_horizontal_radius (p:CellBoundary 3) :
    ‖CompressionSphere.sxy p‖=Real.sqrt (1-(CompressionSphere.sh p)^2) := by
  rw [←CompressionSphere.norm_sxy_sq p,Real.sqrt_sq (norm_nonneg _)]

theorem profile_sphere_margin {ε a b:ℝ} (hab:a<b) (hb:b<1/2)
    (hm:∀ h,|h|≤b → |radialProfile a b h*Real.sqrt (1-h^2)-1|<ε/4)
    (p:CellBoundary 3) (hp:|CompressionSphere.sh p|≤b) :
    |‖radialProfile a b (CompressionSphere.sh p) • CompressionSphere.sxy p‖-1|<ε/4 := by
  rw [norm_smul,Real.norm_of_nonneg (radialProfile_pos hab hb _).le,sphere_horizontal_radius]
  exact hm _ hp
end Poincare4D.ActualRoundedCompressionProfiles
