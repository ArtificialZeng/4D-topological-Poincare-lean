import TriangularPath
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.LinearAlgebra.Determinant

noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false
open Set Function
open scoped ContDiff
namespace Poincare4D.ActualTriangularPlumbingIsotopy
open ActualGlobalPlumbingCompatibility

theorem rawTriangularNormalizationConsumer :
∀ C : TriangularChange, normalDet C ≠ 0 ∧ (reflection C).symm = reflection C ∧
    ∃ L : ℝ → (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ),
      ContDiff ℝ ∞ (fun p : ℝ × (ℂ × ℂ) => L p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ × (ℂ × ℂ) => (L p.1).symm p.2) ∧
      (∀ t, t ≤ 0 → L t = C.Lambda) ∧
      (∀ t, 1 ≤ t → L t = L 1) ∧
      (∀ t u, L t (u,0) = (u,0)) ∧
      (∀ u w, L 1 (u,w) = (u,reflection C w)) ∧
      ∃ N : ℝ → ℂ ≃L[ℝ] ℂ,
        ContDiff ℝ ∞ (fun p : ℝ × ℂ => N p.1 p.2) ∧
        ContDiff ℝ ∞ (fun p : ℝ × ℂ => (N p.1).symm p.2) ∧
        (∀ t u w, L t (u,w) =
          (u + (1 - Real.smoothTransition t) • C.A w,N t w)) ∧
        (∀ t, t ≤ 0 → N t = C.B) ∧
        (∀ t, 1 ≤ t → N t = reflection C) := triangularNormalizationTarget_holds

end Poincare4D.ActualTriangularPlumbingIsotopy
#print axioms Poincare4D.ActualTriangularPlumbingIsotopy.rawTriangularNormalizationConsumer
