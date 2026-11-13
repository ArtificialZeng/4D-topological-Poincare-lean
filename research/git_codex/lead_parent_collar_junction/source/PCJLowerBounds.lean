import PCJLowerDisk

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContDiff
namespace Poincare4D.ParentCollarLead
open ThreeStageSmoothAtlas

theorem pcj_L_nonneg {lam : ℝ → ℝ} {δ L κ : ℝ} (hp : IsProfile lam δ L κ) : 0 ≤ L := by
  have h := hp.2.2.2.1 1 0
  norm_num at h
  exact (abs_nonneg _).trans h

theorem pcj_norm_fderiv_profile {lam : ℝ → ℝ} {δ L κ : ℝ}
    (hp : IsProfile lam δ L κ) (q : ℂ × ℂ) :
    ‖fderiv ℝ (fun p : ℂ × ℂ => lam ‖p.2‖) q‖ ≤ L := by
  apply norm_fderiv_le_of_lip' ℝ (pcj_L_nonneg hp)
  apply Filter.Eventually.of_forall
  intro p
  change |lam ‖p.2‖ - lam ‖q.2‖| ≤ L * ‖p - q‖
  calc
    _ ≤ L * |‖p.2‖ - ‖q.2‖| := hp.2.2.2.1 _ _
    _ ≤ L * ‖p.2 - q.2‖ := mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (pcj_L_nonneg hp)
    _ ≤ L * ‖p - q‖ := mul_le_mul_of_nonneg_left (norm_snd_le (p - q)) (pcj_L_nonneg hp)

theorem pcj_lam_ratio {lam : ℝ → ℝ} {δ L κ : ℝ} (hp : IsProfile lam δ L κ)
    {q : ℂ × ℂ} (hW : 0 < regDepth lam (-q.1.im) q.2) :
    0 ≤ lam ‖q.2‖ / regDepth lam (-q.1.im) q.2 ∧
      lam ‖q.2‖ / regDepth lam (-q.1.im) q.2 ≤ 1 := by
  constructor
  · exact div_nonneg (pcj_profile_nonneg hp _) hW.le
  · apply (div_le_one hW).2
    have h : |lam ‖q.2‖| ≤ regDepth lam (-q.1.im) q.2 := by
      unfold regDepth
      exact Real.abs_le_sqrt (by nlinarith [sq_nonneg (-q.1.im)])
    exact (le_abs_self _).trans h

/-- The lowering term costs at most L in every normal-disk direction. -/
theorem pcj_lowering_zeta_bound {j : Bool} {lam : ℝ → ℝ} {δ L κ η : ℝ}
    (hη : 0 < η) (hδ : 0 < δ) (hp : IsProfile lam δ L κ) {q : ℂ × ℂ}
    (hW : 0 < regDepth lam (-q.1.im) q.2) (v : ℂ) :
    |fderiv ℝ (pcjLowering j lam η) q (0, v)| ≤ L * ‖v‖ := by
  have hφ0 : 0 ≤ jCut η (q.1.re - jTau j) := Real.smoothTransition.nonneg _
  have hφ1 : jCut η (q.1.re - jTau j) ≤ 1 := Real.smoothTransition.le_one _
  have ht := pcj_lam_ratio hp hW
  have hf0 := mul_nonneg hφ0 ht.1
  have hf1 : jCut η (q.1.re - jTau j) *
      (lam ‖q.2‖ / regDepth lam (-q.1.im) q.2) ≤ 1 := by nlinarith
  rw [pcj_lowering_zeta hη hδ hp hW]
  rw [show jCut η (q.1.re - jTau j) * (lam ‖q.2‖ *
      fderiv ℝ (fun p : ℂ × ℂ => lam ‖p.2‖) q (0, v) / regDepth lam (-q.1.im) q.2) =
      (jCut η (q.1.re - jTau j) * (lam ‖q.2‖ / regDepth lam (-q.1.im) q.2)) *
        fderiv ℝ (fun p : ℂ × ℂ => lam ‖p.2‖) q (0, v) by ring]
  rw [abs_mul, abs_of_nonneg hf0]
  calc
    _ ≤ |fderiv ℝ (fun p : ℂ × ℂ => lam ‖p.2‖) q (0, v)| :=
      mul_le_of_le_one_left (abs_nonneg _) hf1
    _ = ‖fderiv ℝ (fun p : ℂ × ℂ => lam ‖p.2‖) q (0, v)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖fderiv ℝ (fun p : ℂ × ℂ => lam ‖p.2‖) q‖ * ‖((0, v) : ℂ × ℂ)‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ ≤ L * ‖v‖ := by
      simpa using mul_le_mul_of_nonneg_right (pcj_norm_fderiv_profile hp q)
        (norm_nonneg ((0, v) : ℂ × ℂ))

/-- The cutoff-strip leading normal coefficient remains in the model's compact parameter interval. -/
theorem pcj_effective_ratio {j : Bool} {lam : ℝ → ℝ} {δ L κ ρ η : ℝ}
    (hp : IsProfile lam δ L κ) {q : ℂ × ℂ} (hq : q ∈ jBoxR2 j δ ρ η) (hi : q.1.im ≤ 0) :
    0 ≤ 1 - jCut η (q.1.re - jTau j) * (1 - (-q.1.im) / regDepth lam (-q.1.im) q.2) ∧
    1 - jCut η (q.1.re - jTau j) * (1 - (-q.1.im) / regDepth lam (-q.1.im) q.2) ≤ 1 := by
  have ht := pcj_depth_ratio hp hq hi
  have hφ0 : 0 ≤ jCut η (q.1.re - jTau j) := Real.smoothTransition.nonneg _
  have hφ1 : jCut η (q.1.re - jTau j) ≤ 1 := Real.smoothTransition.le_one _
  have h0 := mul_nonneg hφ0 (sub_nonneg.mpr ht.2)
  have h1 := mul_nonneg (sub_nonneg.mpr hφ1) (sub_nonneg.mpr ht.2)
  constructor <;> nlinarith

end Poincare4D.ParentCollarLead
