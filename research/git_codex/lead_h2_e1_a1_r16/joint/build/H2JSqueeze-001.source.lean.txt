import H2JStatements
import Mathlib.Analysis.Calculus.Deriv.Basic

noncomputable section
set_option autoImplicit false
open Set Function
open scoped ContDiff

namespace Poincare4D.H2J
open A2X H2L

theorem squeeze_middle_branch {b u : ℝ} (hl : b ≤ u) (hh : u ≤ 1-b) :
    squeeze b (1-b) u = u := by
  unfold squeeze
  rw [max_eq_left (by linarith : (u+b)/2 ≤ u),min_eq_left (by linarith)]

theorem squeeze_top_branch {b u : ℝ} (hb : b ≤ 1/4) (hu : 1-b ≤ u) :
    squeeze b (1-b) u = (u+1-b)/2 := by
  have hl : b ≤ u := by linarith
  unfold squeeze
  rw [max_eq_left (by linarith : (u+b)/2 ≤ u),min_eq_right (by linarith)]
  ring

/-- The global inverse of the time-one level formula. Its bottom and top
branches are exactly the affine reads used to construct the ridge depths. -/
def squeezeInverse (b t : ℝ) : ℝ :=
  if t ≤ b then 2*t-b else if t ≤ 1-b then t else 2*t-1+b

theorem squeezeInverse_leftInverse {b : ℝ} (hb : b ≤ 1/4) :
    LeftInverse (squeezeInverse b) (squeeze b (1-b)) := by
  intro t
  by_cases ht : t ≤ b
  · rw [squeeze_bottom_branch hb ht]
    have h' : (t+b)/2 ≤ b := by linarith
    simp only [squeezeInverse,ite_eq_left h']
    ring
  · by_cases hu : t ≤ 1-b
    · rw [squeeze_middle_branch (le_of_not_ge ht) hu]
      simp [squeezeInverse,ht,hu]
    · rw [squeeze_top_branch hb (le_of_not_ge hu)]
      have hl : ¬ (t+1-b)/2 ≤ b := by linarith [lt_of_not_ge hu]
      have hh : ¬ (t+1-b)/2 ≤ 1-b := by linarith [lt_of_not_ge hu]
      simp only [squeezeInverse,ite_eq_right hl,ite_eq_right hh]
      ring

private theorem affineHalf_deriv (c u : ℝ) : HasDerivAt (fun t : ℝ => (t+c)/2) (1/2) u := by
  simpa using ((hasDerivAt_id u).add_const c).div_const 2

/-- The accepted squeeze itself has different one-sided derivatives at
its lower interior break, even though it is affine around the bottom. -/
theorem squeeze_not_differentiableAt_bottom_break {b : ℝ} (hb : b ≤ 1/4) :
    ¬ DifferentiableAt ℝ (squeeze b (1-b)) b := by
  intro h
  have hL : HasDerivWithinAt (squeeze b (1-b)) (1/2) (Iic b) b :=
    (affineHalf_deriv b b).hasDerivWithinAt.congr_of_mem
      (fun u hu => squeeze_bottom_branch hb hu) self_mem_Iic
  have hR : HasDerivWithinAt (squeeze b (1-b)) 1 (Icc b (1-b)) b :=
    (hasDerivAt_id b).hasDerivWithinAt.congr_of_mem
      (fun u hu => squeeze_middle_branch hu.1 hu.2) ⟨le_rfl,by linarith⟩
  have h₁ := (uniqueDiffOn_Iic _ _ self_mem_Iic).eq_deriv _ h.hasDerivAt.hasDerivWithinAt hL
  have h₂ := (uniqueDiffOn_Icc (show b < 1-b by linarith) _ ⟨le_rfl,by linarith⟩).eq_deriv _
    h.hasDerivAt.hasDerivWithinAt hR
  linarith

end Poincare4D.H2J
