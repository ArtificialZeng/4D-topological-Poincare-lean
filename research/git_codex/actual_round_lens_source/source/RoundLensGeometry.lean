import RoundLensSourceTarget
import Mathlib.Topology.Homeomorph.Lemmas

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped ContDiff Classical
namespace Poincare4D.ActualRoundLensSource
open WholeWhitneyCollar

theorem roundLensFormula_continuous : Continuous roundLensFormula := by
  unfold roundLensFormula
  fun_prop

theorem disk_iff_squares (z : ℂ) :
    z ∈ closedBall (0:ℂ) 1 ↔ z.re^2 + z.im^2 ≤ 1 := by
  have he : ‖z‖^2 = z.re^2 + z.im^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  simp only [mem_closedBall, dist_zero_right]
  constructor
  · intro h
    nlinarith [norm_nonneg z]
  · intro h
    nlinarith [norm_nonneg z]

theorem openDisk_iff_squares (z : ℂ) :
    z ∈ ball (0:ℂ) 1 ↔ z.re^2 + z.im^2 < 1 := by
  have he : ‖z‖^2 = z.re^2 + z.im^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  simp only [mem_ball, dist_zero_right]
  constructor <;> intro h <;> nlinarith [norm_nonneg z]

theorem roundLensFormula_mem_lens (z : ℂ) (hz : z∈closedBall (0:ℂ) 1) :
    roundLensFormula z ∈ lens := by
  have hb := (disk_iff_squares z).mp hz
  have ht : 0 ≤ 1-z.re^2 := by nlinarith [sq_nonneg z.im]
  have hs := Real.sq_sqrt ht
  have hs0 := Real.sqrt_nonneg (1-z.re^2)
  have hy1 : -Real.sqrt (1-z.re^2) ≤ z.im := by nlinarith [sq_nonneg (z.im + Real.sqrt (1-z.re^2))]
  have hy2 : z.im ≤ Real.sqrt (1-z.re^2) := by nlinarith [sq_nonneg (z.im - Real.sqrt (1-z.re^2))]
  change (1+z.re)/2 ∈ Icc (0:ℝ) 1 ∧
    (1-z.re^2+z.im*Real.sqrt (1-z.re^2))/8 ∈
      Icc 0 (((1+z.re)/2)*(1-(1+z.re)/2))
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · nlinarith [sq_nonneg (z.re+1)]
  · nlinarith [sq_nonneg (z.re-1)]
  · nlinarith [mul_nonneg (by linarith : 0≤z.im+Real.sqrt (1-z.re^2)) hs0]
  · nlinarith [mul_nonneg (by linarith : 0≤Real.sqrt (1-z.re^2)-z.im) hs0]

theorem roundLensFormula_injOn : InjOn roundLensFormula (closedBall (0:ℂ) 1) := by
  intro z hz w hw heq
  have hx : z.re=w.re := by
    have h := congrArg Prod.fst heq
    change (1+z.re)/2=(1+w.re)/2 at h
    linarith
  have hbz := (disk_iff_squares z).mp hz
  have hbw := (disk_iff_squares w).mp hw
  have ht : 0≤1-z.re^2 := by nlinarith [sq_nonneg z.im]
  have hs := Real.sq_sqrt ht
  apply Complex.ext hx
  by_cases hzero : 1-z.re^2=0
  · rw [←hx] at hbw
    have hz0 : z.im=0 := by nlinarith [sq_nonneg z.im]
    have hw0 : w.im=0 := by nlinarith [sq_nonneg w.im]
    rw [hz0,hw0]
  · have hspos : 0<Real.sqrt (1-z.re^2) := Real.sqrt_pos.mpr (lt_of_le_of_ne ht (Ne.symm hzero))
    have h := congrArg Prod.snd heq
    change (1-z.re^2+z.im*Real.sqrt (1-z.re^2))/8 =
      (1-w.re^2+w.im*Real.sqrt (1-w.re^2))/8 at h
    rw [←hx] at h
    apply mul_right_cancel₀ hspos.ne'
    linarith

end Poincare4D.ActualRoundLensSource
