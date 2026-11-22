import H2JSqueeze
import Mathlib.Analysis.Calculus.Deriv.Comp

noncomputable section
set_option autoImplicit false
open Set Function
open scoped ContDiff

namespace Poincare4D.H2J

theorem inverse_read_middle {b t : ℝ} (h₁ : b ≤ t) (h₂ : t ≤ 1-b) : squeezeInverse b t = t := by
  rcases eq_or_lt_of_le h₁ with rfl | h
  · unfold squeezeInverse
    rw [ite_eq_left le_rfl]
    ring
  · simp [squeezeInverse,not_le_of_gt h,h₂]

private theorem inverse_read_upper {b t : ℝ} (hb : b ≤ 1/4) (h : 1-b ≤ t) :
    squeezeInverse b t = 2*t-1+b := by
  have hn : ¬ t ≤ b := by linarith
  rcases eq_or_lt_of_le h with he | hl
  · rw [squeezeInverse,ite_eq_right hn,ite_eq_left he.ge,← he]
    ring
  · simp [squeezeInverse,hn,not_le_of_gt hl]

/-- A raw cut read with nonzero level derivative cannot be pulled back
smoothly through the lower break of the exact accepted push. -/
theorem cut_read_not_differentiable_at_lower_break {b k : ℝ} (hb : b ≤ 1/4)
    {f : ℝ → ℝ} (hf : HasDerivAt f k b) (hk : k ≠ 0) :
    ¬ DifferentiableAt ℝ (f ∘ squeezeInverse b) b := by
  intro h
  have ht : HasDerivAt (fun t : ℝ => 2*t-b) 2 b := by
    simpa using ((hasDerivAt_id b).const_mul 2).sub_const b
  have he : 2*b-b = b := by ring
  have hL : HasDerivWithinAt (f ∘ squeezeInverse b) (k*2) (Iic b) b := by
    have hd := hf.comp_of_eq (h := fun t : ℝ => 2*t-b) b ht he.symm
    refine hd.hasDerivWithinAt.congr_of_mem (fun t ht => ?_) self_mem_Iic
    change f (squeezeInverse b t) = f (2*t-b)
    rw [squeezeInverse,ite_eq_left (show t ≤ b from ht)]
  have hR : HasDerivWithinAt (f ∘ squeezeInverse b) k (Icc b (1-b)) b :=
    hf.hasDerivWithinAt.congr_of_mem (fun t ht => by change f (squeezeInverse b t) = f t; rw [inverse_read_middle ht.1 ht.2])
      ⟨le_rfl,by linarith⟩
  have hc := (uniqueDiffOn_Iic _ _ self_mem_Iic).eq_deriv _ h.hasDerivAt.hasDerivWithinAt hL
  have hC := (uniqueDiffOn_Icc (show b < 1-b by linarith) _ ⟨le_rfl,by linarith⟩).eq_deriv _
    h.hasDerivAt.hasDerivWithinAt hR
  exact hk (by linarith)

/-- The upper break has the same obstruction with the one-sided slopes
interchanged. The hypothesis concerns the raw cut along a vertical line. -/
theorem cut_read_not_differentiable_at_upper_break {b k : ℝ} (hb : b ≤ 1/4)
    {f : ℝ → ℝ} (hf : HasDerivAt f k (1-b)) (hk : k ≠ 0) :
    ¬ DifferentiableAt ℝ (f ∘ squeezeInverse b) (1-b) := by
  intro h
  have ht : HasDerivAt (fun t : ℝ => 2*t-1+b) 2 (1-b) := by
    simpa using (((hasDerivAt_id (1-b)).const_mul 2).sub_const 1).add_const b
  have he : 2*(1-b)-1+b = 1-b := by ring
  have hR : HasDerivWithinAt (f ∘ squeezeInverse b) (k*2) (Ici (1-b)) (1-b) := by
    have hd := hf.comp_of_eq (h := fun t : ℝ => 2*t-1+b) (1-b) ht he.symm
    refine hd.hasDerivWithinAt.congr_of_mem (fun t ht => ?_) self_mem_Ici
    change f (squeezeInverse b t) = f (2*t-1+b)
    rw [inverse_read_upper hb ht]
  have hL : HasDerivWithinAt (f ∘ squeezeInverse b) k (Icc b (1-b)) (1-b) :=
    hf.hasDerivWithinAt.congr_of_mem (fun t ht => by change f (squeezeInverse b t) = f t; rw [inverse_read_middle ht.1 ht.2])
      ⟨by linarith,le_rfl⟩
  have hc := (uniqueDiffOn_Ici _ _ self_mem_Ici).eq_deriv _ h.hasDerivAt.hasDerivWithinAt hR
  have hC := (uniqueDiffOn_Icc (show b < 1-b by linarith) _ ⟨by linarith,le_rfl⟩).eq_deriv _
    h.hasDerivAt.hasDerivWithinAt hL
  exact hk (by linarith)

/-- Both break obstructions have the same genuine unit-slope input. -/
theorem exact_level_read_at_both_breaks {b : ℝ} (hb : b ≤ 1/4) :
    ¬ DifferentiableAt ℝ (squeezeInverse b) b ∧
      ¬ DifferentiableAt ℝ (squeezeInverse b) (1-b) := by
  constructor
  · simpa only [id_comp] using
      cut_read_not_differentiable_at_lower_break hb (hasDerivAt_id b) one_ne_zero
  · simpa only [id_comp] using
      cut_read_not_differentiable_at_upper_break hb (hasDerivAt_id (1-b)) one_ne_zero

end Poincare4D.H2J
