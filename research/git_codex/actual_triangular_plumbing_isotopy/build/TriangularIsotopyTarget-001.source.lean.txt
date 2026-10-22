import GlobalPlumbingLinear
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

def normalDet (C : TriangularChange) : ℝ := LinearMap.det C.B.toLinearEquiv.toLinearMap

def reflection (C : TriangularChange) : ℂ ≃L[ℝ] ℂ :=
  if 0 < normalDet C then ContinuousLinearEquiv.refl ℝ ℂ else Complex.conjCLE

/-- Every ORIGINAL triangular change, with its actual determinant sign. -/
def triangularNormalizationTarget : Prop :=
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
        (∀ t, 1 ≤ t → N t = reflection C)

/-- Exact real plumbing transition, without a collar/support assertion. -/
def signedPlumbingTransitionTarget : Prop :=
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
        (∀ u w, T 1 (u,w) = (reflection left w,reflection right u))

end Poincare4D.ActualTriangularPlumbingIsotopy
