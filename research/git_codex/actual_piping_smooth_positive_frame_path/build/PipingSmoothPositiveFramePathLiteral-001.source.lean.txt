import PipingSmoothPositiveFramePathTarget

noncomputable section
set_option autoImplicit false
open scoped ContDiff Matrix.Norms.Elementwise

namespace Poincare4D.ActualPipingSmoothPositiveFramePath

theorem pipingSmoothPositiveFramePathTarget_literal : pipingSmoothPositiveFramePathTarget ↔ (
  ∀ B : Matrix (Fin 3) (Fin 3) ℝ, 0 < B.det →
    ∃ H : ℝ → Matrix (Fin 3) (Fin 3) ℝ,
      ContDiff ℝ ∞ H ∧ (∀ t : ℝ, 0 < (H t).det) ∧
      (∀ t : ℝ, t ≤ 0 → H t = 1) ∧ (∀ t : ℝ, 1 ≤ t → H t = B)) := Iff.rfl

end Poincare4D.ActualPipingSmoothPositiveFramePath

#print axioms Poincare4D.ActualPipingSmoothPositiveFramePath.pipingSmoothPositiveFramePathTarget_literal
