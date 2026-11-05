import ComplexTwoOpenInverseCore

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualComplexTwoOpenInverse
open ManifoldRelativeImmersion

/-- The actual real-two complex-plane inverse theorem on arbitrary open V,
at arbitrary x, with whole-source/target smooth inverse and source bound. -/
theorem actual_complex_two_open_inverse : complexTwoOpenInverseTarget :=
  complexTwoOpenInverseTarget_holds

/-- Complete exact frozen raw interface, with the entire original output. -/
theorem actual_complex_two_open_inverse_literal :
  ∀ (F : ℂ → ℂ) (V : Set ℂ) (x : ℂ),
    IsOpen V → x∈V → ContDiffOn ℝ ∞ F V → (fderiv ℝ F x).IsInvertible →
    ∃ P : PartialDiffeomorph IPlane IPlane ℂ ℂ ∞,
      x∈P.source ∧ P.source⊆V ∧ (∀ z,P z=F z) :=
  actual_complex_two_open_inverse

#print axioms actual_complex_two_open_inverse
#print axioms actual_complex_two_open_inverse_literal
end Poincare4D.ActualComplexTwoOpenInverse
