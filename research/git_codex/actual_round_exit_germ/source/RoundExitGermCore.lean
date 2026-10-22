import RoundExitGermTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped ContDiff Classical unitInterval
namespace Poincare4D.ActualRoundExitGerm
open WholeWhitneyCollar ActualCollarImmersionBridge ActualRoundLensSource
open CoreReembedding.CleanDiskExitArc

theorem lower_exit_sphere : (-Complex.I) ∈ sphere (0 : ℂ) 1 := by
  simp

theorem lower_exit_not_corner : (-Complex.I) ∉ roundCorners := by
  simp only [roundCorners, mem_insert_iff, mem_singleton_iff, not_or]
  constructor <;> intro h <;> have hi := congrArg Complex.im h <;> norm_num at hi

theorem lower_boundary_re (u : ℝ) : (boundaryCurve (-Complex.I) u).re = Real.sin u := by
  simp [boundaryCurve, Complex.exp_mul_I, Complex.mul_re, Complex.mul_im, Complex.sin_ofReal_re, Complex.cos_ofReal_re]

theorem lower_boundary_im (u : ℝ) : (boundaryCurve (-Complex.I) u).im = -Real.cos u := by
  simp [boundaryCurve, Complex.exp_mul_I, Complex.mul_re, Complex.mul_im, Complex.sin_ofReal_re, Complex.cos_ofReal_re]

theorem lower_exit_cos_pos {u : ℝ} (hu : |u| < Real.pi/4) : 0 < Real.cos u := by
  apply Real.cos_pos_of_mem_Ioo
  obtain ⟨hlo,hhi⟩ := abs_lt.mp hu
  constructor <;> linarith [Real.pi_pos]

theorem lower_exit_time_mem {u : ℝ} (hu : |u| < Real.pi/4) :
    lowerExitTime u ∈ Ioo (0 : ℝ) 1 := by
  have hc := lower_exit_cos_pos hu
  have hsq := Real.sin_sq_add_cos_sq u
  have hc2 : 0 < Real.cos u ^ 2 := sq_pos_of_pos hc
  have hs : -1 < Real.sin u ∧ Real.sin u < 1 := by
    constructor
    · nlinarith [Real.neg_one_le_sin u]
    · nlinarith [Real.sin_le_one u]
  constructor <;> dsimp [lowerExitTime] <;> linarith [hs.1, hs.2]

theorem lower_boundary_sphere (u : ℝ) :
    boundaryCurve (-Complex.I) u ∈ sphere (0 : ℂ) 1 := by
  simpa only [mem_sphere, dist_zero_right] using
    norm_boundaryCurve (q := -Complex.I) (by simp) u

theorem lower_boundary_not_corner {u : ℝ} (hu : |u| < Real.pi/4) :
    boundaryCurve (-Complex.I) u ∉ roundCorners := by
  have hc := lower_exit_cos_pos hu
  simp only [roundCorners, mem_insert_iff, mem_singleton_iff, not_or]
  constructor <;> intro h <;>
    have hi := congrArg Complex.im h <;>
    rw [lower_boundary_im] at hi <;> norm_num at hi <;> linarith

/-- The square-root branch is the positive cosine on this actual boundary arc. -/
theorem round_formula_lower_boundary {u : ℝ} (hu : |u| < Real.pi/4) :
    roundLensFormula (boundaryCurve (-Complex.I) u) = diam (lowerExitTime u) := by
  have hc := lower_exit_cos_pos hu
  have hsqrt : Real.sqrt (1 - Real.sin u ^ 2) = Real.cos u := by
    rw [←Real.cos_sq', Real.sqrt_sq_eq_abs, abs_of_pos hc]
  apply Prod.ext
  · simp only [roundLensFormula, WholeWhitneyCollar.diam, lowerExitTime, lower_boundary_re]
  · simp only [roundLensFormula, WholeWhitneyCollar.diam, lower_boundary_re, lower_boundary_im, hsqrt]
    nlinarith [Real.sin_sq_add_cos_sq u]

theorem lower_exit_time_smooth : ContDiff ℝ ∞ lowerExitTime :=
  (contDiff_const.add Real.contDiff_sin).div_const 2

theorem lower_exit_time_zero : lowerExitTime 0 = 1/2 := by
  simp [lowerExitTime]

theorem lower_exit_time_hasDerivAt (u : ℝ) :
    HasDerivAt lowerExitTime (Real.cos u / 2) u := by
  exact ((Real.hasDerivAt_sin u).const_add 1).div_const 2

theorem lower_exit_time_speed : HasDerivAt lowerExitTime (1/2) 0 := by
  simpa only [Real.cos_zero] using lower_exit_time_hasDerivAt 0

theorem roundExitSourceTarget_holds : roundExitSourceTarget := by
  refine ⟨lower_exit_sphere, lower_exit_not_corner, lower_exit_time_smooth,
    lower_exit_time_zero, lower_exit_time_speed, ?_⟩
  intro u hu
  exact ⟨lower_exit_time_mem hu, lower_boundary_sphere u,
    lower_boundary_not_corner hu, round_formula_lower_boundary hu⟩

end Poincare4D.ActualRoundExitGerm
#print axioms Poincare4D.ActualRoundExitGerm.roundExitSourceTarget_holds
