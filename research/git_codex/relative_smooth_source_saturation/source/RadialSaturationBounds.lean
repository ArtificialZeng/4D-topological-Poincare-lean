import SmoothRadialPrimitive

noncomputable section
set_option autoImplicit false
open Set Function Metric
open scoped ContDiff
namespace Poincare4D.NativeInteriorWorkingRegion

/-- No global injectivity is used: the squared norm is a controlled convex
combination, constant at a outside the cutoff transition. -/
theorem radialSaturation_norm_lt (R a b : ℝ) (hR : 1<R)
    (ha : 1<a) (hab : a<b) (hb : b<R^2) (z : ℂ) :
    ‖radialSaturation a b z‖<R := by
  let s := squaredRadius z
  have hsq := radialSaturation_norm_sq a b (by linarith) hab z
  have hmix : (1-radialCutoff a b s)*s+radialCutoff a b s*a<R^2 := by
    by_cases hs : s<b
    · by_cases hsa : s ≤ a
      · rw [radialCutoff_zero a b s hab hsa]
        simp only [sub_zero,one_mul,zero_mul,add_zero]
        linarith
      · have hc := radialCutoff_bounds a b s
        have hm := mul_nonneg hc.1 (show 0 ≤ s-a by linarith)
        nlinarith
    · rw [radialCutoff_one a b s hab (le_of_not_gt hs)]
      simp only [sub_self,zero_mul,one_mul,zero_add]
      linarith
  have hnorm : ‖radialSaturation a b z‖^2<R^2 := hsq.trans_lt hmix
  nlinarith [norm_nonneg (radialSaturation a b z)]

/-- Outside the original unit disk, the new radius remains strictly greater
than one even in the transition and the constant-radius tail. -/
theorem radialSaturation_norm_gt_one (a b : ℝ) (ha : 1<a) (hab : a<b)
    (z : ℂ) (hz : 1<‖z‖) : 1<‖radialSaturation a b z‖ := by
  let s := squaredRadius z
  have hs : 1<s := by
    dsimp [s]
    rw [←norm_sq_squaredRadius]
    nlinarith [norm_nonneg z]
  have hsq := radialSaturation_norm_sq a b (by linarith) hab z
  have hmix : 1<(1-radialCutoff a b s)*s+radialCutoff a b s*a := by
    by_cases hsa : s ≤ a
    · rw [radialCutoff_zero a b s hab hsa]
      simpa only [sub_zero,one_mul,zero_mul,add_zero] using hs
    · have hc := radialCutoff_bounds a b s
      have hm := mul_nonneg (sub_nonneg.mpr hc.2) (show 0 ≤ s-a by linarith)
      nlinarith
  have hnorm : 1<‖radialSaturation a b z‖^2 := by simpa only [hsq] using hmix
  nlinarith [norm_nonneg (radialSaturation a b z)]

/-- The radius sqrt(a) is strictly larger than one and the whole open disk
of that radius is fixed, including an open germ of every original disk point. -/
theorem radialSaturation_open_disk_fixed (a b : ℝ) (ha : 1<a) (hab : a<b) :
    ∃ ε : ℝ, 0<ε ∧ EqOn (radialSaturation a b) id (ball (0:ℂ) (1+ε)) := by
  have hs0 := Real.sqrt_nonneg a
  have hsq := Real.sq_sqrt (show 0 ≤ a by linarith)
  have hs : 1<Real.sqrt a := by nlinarith
  refine ⟨Real.sqrt a-1,by linarith,?_⟩
  intro z hz
  apply radialSaturation_eq_id a b hab
  rw [←norm_sq_squaredRadius]
  simp only [mem_ball,dist_zero_right] at hz
  nlinarith [norm_nonneg z]

end Poincare4D.NativeInteriorWorkingRegion
