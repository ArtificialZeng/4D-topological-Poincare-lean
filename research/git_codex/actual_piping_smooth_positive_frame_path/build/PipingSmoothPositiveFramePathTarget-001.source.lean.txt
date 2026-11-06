import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff Matrix.Norms.Elementwise

namespace Poincare4D.ActualPipingSmoothPositiveFramePath

/-- A smooth path from the identity to the actual fixed positive normal block,
constant on both exterior time half-lines. -/
def pipingSmoothPositiveFramePathTarget : Prop :=
  ∀ B : Matrix (Fin 3) (Fin 3) ℝ, 0 < B.det →
    ∃ H : ℝ → Matrix (Fin 3) (Fin 3) ℝ,
      ContDiff ℝ ∞ H ∧ (∀ t : ℝ, 0 < (H t).det) ∧
      EqOn H (fun _ => 1) (Iic 0) ∧ EqOn H (fun _ => B) (Ici 1)

end Poincare4D.ActualPipingSmoothPositiveFramePath

#print axioms Poincare4D.ActualPipingSmoothPositiveFramePath.pipingSmoothPositiveFramePathTarget
