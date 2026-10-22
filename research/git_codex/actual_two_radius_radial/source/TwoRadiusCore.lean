import TwoRadiusArithmetic
import RadialThresholdTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.TwoRadiusRadial

private def scaleHomeomorph (s : ℝ) (hs : 0 < s) : ℂ ≃ₜ ℂ where
  toFun := fun z => s • z
  invFun := fun z => s⁻¹ • z
  left_inv := by intro z; simp [ne_of_gt hs]
  right_inv := by intro z; simp [ne_of_gt hs]
  continuous_toFun := (continuous_const : Continuous (fun _ : ℂ => s)).smul continuous_id
  continuous_invFun := (continuous_const : Continuous (fun _ : ℂ => s⁻¹)).smul continuous_id

private theorem norm_scaleHomeomorph (s : ℝ) (hs : 0 < s) (z : ℂ) :
    ‖scaleHomeomorph s hs z‖ = s * ‖z‖ := by
  change ‖s • z‖ = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]

private theorem image_closedBall_of_norm_iff (ψ : ℂ ≃ₜ ℂ) (r R : ℝ)
    (h : ∀ z, ‖ψ z‖ ≤ R ↔ ‖z‖ ≤ r) :
    ψ '' Metric.closedBall 0 r = Metric.closedBall 0 R := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (Metric.mem_closedBall.mpr (by simpa using (h z).mpr (by simpa using hz)))
  · intro hy
    refine ⟨ψ.symm y, ?_, ψ.apply_symm_apply y⟩
    have hn : ‖ψ (ψ.symm y)‖ ≤ R := by simpa using hy
    simpa using (h (ψ.symm y)).mp hn

/-- Transparent assembly; its only producer parameter is discharged by DS206 in the final theorem. -/
theorem twoRadiusRadial_of_threshold
    (hT : Poincare4D.RadialThreshold.radialThresholdTarget) : twoRadiusRadialTarget := by
  intro b a B A hb hba hB hBA
  have hs := scale_pos hb hB
  have hk := slope_pos hb hba hB hBA
  obtain ⟨T, hTmap, hTinv, hfix, hout, hzero, hconj⟩ := hT B (slope b a B A) hB hk
  let L := scaleHomeomorph (scale b B) hs
  let ψ := L.trans T
  have hnorm (z : ℂ) : ‖ψ z‖ = outputRadius b a B A ‖z‖ := by
    change ‖T (L z)‖ = _
    have hL : ‖L z‖ = scale b B * ‖z‖ := norm_scaleHomeomorph _ hs z
    unfold outputRadius
    split_ifs with h
    · rw [hfix (L z) (by rw [hL]; exact h), hL]
    · rw [hout (L z) (by rw [hL]; exact (lt_of_not_ge h).le), hL]
  refine ⟨ψ, ?_, ?_, ?_, ?_, ?_⟩
  · change T ((scale b B) • (0 : ℂ)) = 0
    simpa using hzero
  · apply image_closedBall_of_norm_iff
    intro z
    rw [hnorm]
    exact outputRadius_le_inner_iff hb hba hB hBA ‖z‖
  · apply image_closedBall_of_norm_iff
    intro z
    rw [hnorm]
    exact outputRadius_le_outer_iff hb hba hB hBA ‖z‖
  · intro z
    change T ((scale b B) • star z) = star (T ((scale b B) • z))
    simpa only [star_smul, star_trivial] using hconj ((scale b B) • z)
  · intro z hz
    change T (L z) = (scale b B) • z
    rw [hfix (L z) ?_]
    · rfl
    · rw [norm_scaleHomeomorph]
      exact (scaled_le_base_iff hb hB ‖z‖).mpr hz

end Poincare4D.TwoRadiusRadial
