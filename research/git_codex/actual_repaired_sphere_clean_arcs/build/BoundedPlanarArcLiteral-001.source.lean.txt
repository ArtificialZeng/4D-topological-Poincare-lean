import BoundedPlanarArcTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualRepairedSphereCleanArcs
open Set Function Metric
open scoped ContDiff

theorem boundedPlanarArc_exact : boundedPlanarArcTarget ↔
    (∀ (R : ℝ), 0 < R → ∀ (p q : ℂ),
      p ∈ ball (0:ℂ) R → q ∈ ball (0:ℂ) R → p ≠ q →
      ∀ (B : Set ℂ), B.Finite → p ∉ B → q ∉ B →
      ∃ γ : ℝ → ℂ, γ 0 = p ∧ γ 1 = q ∧ Injective γ ∧
        ContDiff ℝ ∞ γ ∧ (∀ t : ℝ, deriv γ t ≠ 0) ∧
        ∀ t ∈ Icc (0:ℝ) 1, γ t ∈ ball (0:ℂ) R ∧ γ t ∉ B) := Iff.rfl

end Poincare4D.ActualRepairedSphereCleanArcs
#print axioms Poincare4D.ActualRepairedSphereCleanArcs.boundedPlanarArc_exact
