import PipingSmoothFrameGermsLiteral
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

noncomputable section
set_option autoImplicit false
open Set Metric
open scoped ContDiff Matrix.Norms.Elementwise

namespace Poincare4D.ActualPipingSmoothFrameGerms

/-- A smooth actual source clamp retains the original endpoint on an open
interval and is constant before reaching the opposite endpoint. -/
theorem smooth_center_clamp (c ε : ℝ) (hε : 0 < ε) :
    ∃ (σ : ℝ → ℝ) (δ : ℝ),
      0 < δ ∧ δ < ε ∧ δ < 1/8 ∧
      ContDiff ℝ ∞ σ ∧ (∀ t, σ t ∈ ball c ε) ∧
      EqOn σ id (ball c δ) ∧
      ∀ t, 2*δ ≤ dist t c → σ t = c := by
  let δ := min (ε/4) (1/32 : ℝ)
  have hd : 0 < δ := lt_min (by positivity) (by norm_num)
  have hdε : 2*δ < ε := by
    have := min_le_left (ε/4) (1/32 : ℝ)
    dsimp [δ] at *
    linarith
  have hd8 : δ < 1/8 := by
    have := min_le_right (ε/4) (1/32 : ℝ)
    dsimp [δ] at *
    linarith
  let b : ContDiffBump c := ⟨δ,2*δ,hd,by linarith⟩
  let σ : ℝ → ℝ := fun t => c + b t * (t-c)
  have hs : ContDiff ℝ ∞ σ :=
    contDiff_const.add (b.contDiff.mul (contDiff_id.sub contDiff_const))
  have hz (t : ℝ) (ht : 2*δ ≤ dist t c) : σ t = c := by
    have hb : b t = 0 := b.zero_of_le_dist ht
    simp [σ,hb]
  refine ⟨σ,δ,hd,by linarith,hd8,hs,?_,?_,hz⟩
  · intro t
    by_cases ht : t ∈ ball c (2*δ)
    · rw [mem_ball,Real.dist_eq] at ht ⊢
      change |(c + b t * (t-c))-c| < ε
      rw [show (c + b t * (t-c))-c = b t * (t-c) by ring,
        abs_mul,abs_of_nonneg b.nonneg]
      exact lt_trans
        (lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) b.le_one) ht) hdε
    · rw [hz t (le_of_not_gt ht),mem_ball,dist_self]
      exact hε
  · intro t ht
    have hb : b t = 1 := b.one_of_mem_closedBall (ball_subset_closedBall ht)
    simp [σ,hb]

/-- Smooth multiplication in the fixed original real normal coordinates. -/
theorem contDiff_normalMatrix_mul {F G : ℝ → NormalMatrix}
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (fun t => F t * G t) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  simp only [Matrix.mul_apply]
  apply ContDiff.sum
  intro k _
  exact (contDiff_pi.mp (contDiff_pi.mp hF i) k).mul
    (contDiff_pi.mp (contDiff_pi.mp hG k) j)

end Poincare4D.ActualPipingSmoothFrameGerms

#print axioms Poincare4D.ActualPipingSmoothFrameGerms.smooth_center_clamp
#print axioms Poincare4D.ActualPipingSmoothFrameGerms.contDiff_normalMatrix_mul
