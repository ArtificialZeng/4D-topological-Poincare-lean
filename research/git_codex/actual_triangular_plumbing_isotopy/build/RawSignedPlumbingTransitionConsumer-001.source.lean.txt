import SignedPlumbingTransition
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

theorem rawSignedPlumbingTransitionConsumer :
∀ left right : TriangularChange,
    ∃ L R : ℝ → (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ),
      (ContDiff ℝ ∞ (fun p : ℝ × (ℂ × ℂ) => L p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ × (ℂ × ℂ) => (L p.1).symm p.2) ∧
      (∀ t, t ≤ 0 → L t = left.Lambda) ∧
      (∀ t, 1 ≤ t → L t = L 1) ∧
      (∀ t u, L t (u,0) = (u,0)) ∧
      (∀ u w, L 1 (u,w) = (u,reflection left w)) ∧
      ∃ N : ℝ → ℂ ≃L[ℝ] ℂ,
        ContDiff ℝ ∞ (fun p : ℝ × ℂ => N p.1 p.2) ∧
        ContDiff ℝ ∞ (fun p : ℝ × ℂ => (N p.1).symm p.2) ∧
        (∀ t u w, L t (u,w) =
          (u + (1 - Real.smoothTransition t) • left.A w,N t w)) ∧
        (∀ t, t ≤ 0 → N t = left.B) ∧
        (∀ t, 1 ≤ t → N t = reflection left)) ∧
      (ContDiff ℝ ∞ (fun p : ℝ × (ℂ × ℂ) => R p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ × (ℂ × ℂ) => (R p.1).symm p.2) ∧
      (∀ t, t ≤ 0 → R t = right.Lambda) ∧
      (∀ t, 1 ≤ t → R t = R 1) ∧
      (∀ t u, R t (u,0) = (u,0)) ∧
      (∀ u w, R 1 (u,w) = (u,reflection right w)) ∧
      ∃ N : ℝ → ℂ ≃L[ℝ] ℂ,
        ContDiff ℝ ∞ (fun p : ℝ × ℂ => N p.1 p.2) ∧
        ContDiff ℝ ∞ (fun p : ℝ × ℂ => (N p.1).symm p.2) ∧
        (∀ t u w, R t (u,w) =
          (u + (1 - Real.smoothTransition t) • right.A w,N t w)) ∧
        (∀ t, t ≤ 0 → N t = right.B) ∧
        (∀ t, 1 ≤ t → N t = reflection right)) ∧
      ∃ T : ℝ → (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ),
        ContDiff ℝ ∞ (fun p : ℝ × (ℂ × ℂ) => T p.1 p.2) ∧
        ContDiff ℝ ∞ (fun p : ℝ × (ℂ × ℂ) => (T p.1).symm p.2) ∧
        (∀ t p, T t p = (R t).symm ((L t p).swap)) ∧
        (∀ t, t ≤ 0 → T t = plumbingTransition left right) ∧
        (∀ t, 1 ≤ t → T t = T 1) ∧
        (∀ u w, T 1 (u,w) = (reflection left w,reflection right u)) := signedPlumbingTransitionTarget_holds

end Poincare4D.ActualTriangularPlumbingIsotopy
#print axioms Poincare4D.ActualTriangularPlumbingIsotopy.rawSignedPlumbingTransitionConsumer
