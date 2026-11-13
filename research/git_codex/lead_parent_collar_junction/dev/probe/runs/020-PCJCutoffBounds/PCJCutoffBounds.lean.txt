import PCJLowerBounds

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContDiff
namespace Poincare4D.ParentCollarLead
open ThreeStageSmoothAtlas

/-- A profile-independent cutoff derivative constant, including the flat cusp. -/
theorem pcj_cutoff_bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ (η : ℝ), 0 < η → ∀ (j : Bool) (q : ℂ × ℂ),
    ‖fderiv ℝ (fun p : ℂ × ℂ => jCut η (p.1.re - jTau j)) q‖ ≤ 2 * B / η := by
  obtain ⟨B, hB, hbound⟩ := exists_stD_bound
  have hlip : LipschitzWith ⟨B, hB⟩ Real.smoothTransition := by
    apply lipschitzWith_of_nnnorm_deriv_le ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero)
    intro x
    change |stD x| ≤ B
    rw [abs_of_nonneg (stD_nonneg x)]
    exact hbound x
  refine ⟨B, hB, ?_⟩
  intro η hη j q
  apply norm_fderiv_le_of_lip' ℝ (by positivity)
  apply Filter.Eventually.of_forall
  intro p
  have harg : |(2 - 2 * |p.1.re - jTau j| / η) - (2 - 2 * |q.1.re - jTau j| / η)| ≤
      (2 / η) * ‖p - q‖ := by
    have he : (2 - 2 * |p.1.re - jTau j| / η) - (2 - 2 * |q.1.re - jTau j| / η) =
        (2 / η) * (|q.1.re - jTau j| - |p.1.re - jTau j|) := by ring
    rw [he, abs_mul, abs_of_pos (div_pos (by norm_num) hη)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      _ ≤ |(q.1.re - jTau j) - (p.1.re - jTau j)| := abs_abs_sub_abs_le_abs_sub _ _
      _ = |(q - p).1.re| := by congr 1; simp
      _ ≤ ‖q - p‖ := abs_re_le_prod _
      _ = ‖p - q‖ := norm_sub_rev _ _
  change |jCut η (p.1.re - jTau j) - jCut η (q.1.re - jTau j)| ≤ _
  calc
    _ ≤ B * |(2 - 2 * |p.1.re - jTau j| / η) - (2 - 2 * |q.1.re - jTau j| / η)| := by
      have ht := hlip.dist_le_mul (2 - 2 * |p.1.re - jTau j| / η) (2 - 2 * |q.1.re - jTau j| / η)
      change |jCut η (p.1.re - jTau j) - jCut η (q.1.re - jTau j)| ≤
        B * |(2 - 2 * |p.1.re - jTau j| / η) - (2 - 2 * |q.1.re - jTau j| / η)| at ht
      exact ht
    _ ≤ B * ((2 / η) * ‖p - q‖) := mul_le_mul_of_nonneg_left harg hB
    _ = (2 * B / η) * ‖p - q‖ := by ring

/-- Explicit cutoff cost. Its smallness uses the frozen kappa<=c*eta condition. -/
theorem pcj_cutoff_cost {lam : ℝ → ℝ} {δ L κ η c B : ℝ}
    (hp : IsProfile lam δ L κ) (hη : 0 < η) (hB : 0 ≤ B)
    (hκ : κ ≤ c * η) (j : Bool) (q v : ℂ × ℂ) (hi : q.1.im ≤ 0)
    (hcut : ‖fderiv ℝ (fun p : ℂ × ℂ => jCut η (p.1.re - jTau j)) q‖ ≤ 2 * B / η) :
    |(regDepth lam (-q.1.im) q.2 - -q.1.im) *
      fderiv ℝ (fun p : ℂ × ℂ => jCut η (p.1.re - jTau j)) q v| ≤ 2 * B * c * ‖v‖ := by
  have hD := pcj_depth_le lam (-q.1.im) q.2
  rw [abs_of_nonneg (neg_nonneg.mpr hi)] at hD
  have hU := pcj_regDepth_le hp (-q.1.im) q.2
  rw [abs_of_nonneg (neg_nonneg.mpr hi)] at hU
  have hkn := pcj_kappa_nonneg hp
  have hcost : κ * (2 * B / η) ≤ 2 * B * c := by
    calc
      _ ≤ (c * η) * (2 * B / η) := mul_le_mul_of_nonneg_right hκ (by positivity)
      _ = 2 * B * c := by field_simp [hη.ne']
  have hop : |fderiv ℝ (fun p : ℂ × ℂ => jCut η (p.1.re - jTau j)) q v| ≤
      ‖fderiv ℝ (fun p : ℂ × ℂ => jCut η (p.1.re - jTau j)) q‖ * ‖v‖ := by
    simpa only [Real.norm_eq_abs] using
      (fderiv ℝ (fun p : ℂ × ℂ => jCut η (p.1.re - jTau j)) q).le_opNorm v
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hD)]
  calc
    _ ≤ κ * (‖fderiv ℝ (fun p : ℂ × ℂ => jCut η (p.1.re - jTau j)) q‖ * ‖v‖) := by
      exact mul_le_mul (by linarith) hop (abs_nonneg _) hkn
    _ ≤ κ * ((2 * B / η) * ‖v‖) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hcut (norm_nonneg _)) hkn
    _ = (κ * (2 * B / η)) * ‖v‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcost (norm_nonneg _)

end Poincare4D.ParentCollarLead
