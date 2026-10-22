import TwoRadiusBoundaryTarget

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
theorem twoRadiusBoundary_of_threshold
    (hT : Poincare4D.RadialThreshold.radialThresholdTarget) : twoRadiusBoundaryTarget := by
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
  refine ⟨ψ, ?_, ?_, ?_, ?_, ?_, ?_⟩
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

  · intro z hz
    change T (L z) = (A / a) • z
    rw [hTmap]
    change Poincare4D.RadialThreshold.thresholdMap B (slope b a B A)
      ((scale b B) • z) = _
    have hn : ‖(scale b B) • z‖ = scale b B * a := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs, hz]
    have hBa : B < scale b B * a := by
      have hm := mul_lt_mul_of_pos_left hba hs
      rwa [scale_mul_base hb] at hm
    have ha : 0 < a := lt_trans hb hba
    have hsa : scale b B * a ≠ 0 := ne_of_gt (mul_pos hs ha)
    have he := slope_mul_denom (A := A) hb hba hB
    have hcoef :
        (slope b a B A + (1 - slope b a B A) * B / (scale b B * a)) *
          scale b B = A / a := by
      apply (eq_div_iff (ne_of_gt ha)).mpr
      field_simp
      nlinarith [he]
    simp only [Poincare4D.RadialThreshold.thresholdMap, hn, max_eq_right hBa.le,
      smul_smul, hcoef]

/-- The actual same radial map also has the full prescribed outer-sphere parametrization. -/
theorem twoRadiusBoundaryTarget_holds : twoRadiusBoundaryTarget :=
  twoRadiusBoundary_of_threshold Poincare4D.RadialThreshold.radialThresholdTarget_holds

/-- Exact same radii and literal boundary law needed for original plumbing/exterior gluing. -/
theorem exists_original_plumbing_radial_with_boundary
    (r a : ℝ) (hr : 0 < r) (hra : r / 2 < a) :
    ∃ ψ : ℂ ≃ₜ ℂ,
      ψ 0 = 0 ∧
      ψ '' Metric.closedBall 0 a = Metric.closedBall 0 (1 / 4 : ℝ) ∧
      ψ '' Metric.closedBall 0 (r / 2) = Metric.closedBall 0 (1 / 8 : ℝ) ∧
      (∀ z : ℂ, ψ (star z) = star (ψ z)) ∧
      (∀ z : ℂ, ‖z‖ ≤ r / 2 → ψ z = ((1 / 8 : ℝ) / (r / 2)) • z) ∧
      (∀ z : ℂ, ‖z‖ = a → ψ z = ((1 / 4 : ℝ) / a) • z) := by
  obtain ⟨ψ,h0,hb,ha,hc,hl,ho⟩ :=
    twoRadiusBoundaryTarget_holds (r/2) a (1/8) (1/4)
      (by linarith) hra (by norm_num) (by norm_num)
  exact ⟨ψ,h0,ha,hb,hc,hl,ho⟩

end Poincare4D.TwoRadiusRadial
