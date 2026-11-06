import RegularPlanarArcs

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualRepairedSphereCleanArcs
open Set Function Metric
open scoped ContDiff

/-- Actual opposing-disk source arcs must remain in the ORIGINAL disk while
avoiding all finite self/mixed feet. Arbitrary finite avoidance is insufficient. -/
def boundedPlanarArcTarget : Prop :=
  ∀ (R : ℝ), 0 < R → ∀ (p q : ℂ),
    p ∈ ball (0:ℂ) R → q ∈ ball (0:ℂ) R → p ≠ q →
    ∀ (B : Set ℂ), B.Finite → p ∉ B → q ∉ B →
    ∃ γ : ℝ → ℂ, γ 0 = p ∧ γ 1 = q ∧ Injective γ ∧
      ContDiff ℝ ∞ γ ∧ (∀ t : ℝ, deriv γ t ≠ 0) ∧
      ∀ t ∈ Icc (0:ℝ) 1, γ t ∈ ball (0:ℂ) R ∧ γ t ∉ B

end Poincare4D.ActualRepairedSphereCleanArcs
#print axioms Poincare4D.ActualRepairedSphereCleanArcs.boundedPlanarArcTarget
