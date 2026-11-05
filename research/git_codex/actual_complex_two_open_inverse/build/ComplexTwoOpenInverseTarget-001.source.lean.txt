import SmoothInverse

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualComplexTwoOpenInverse
open ManifoldRelativeImmersion

/-- The actual REAL two-dimensional complex-plane inverse theorem at an
arbitrary point of an open smooth domain. The PartialDiffeomorph contains both
inverse identities and smoothness throughout its open source AND open target;
its source is contained in the original V and its full forward function is F. -/
def complexTwoOpenInverseTarget : Prop :=
  ∀ (F : ℂ → ℂ) (V : Set ℂ) (x : ℂ),
    IsOpen V → x∈V → ContDiffOn ℝ ∞ F V → (fderiv ℝ F x).IsInvertible →
    ∃ P : PartialDiffeomorph IPlane IPlane ℂ ℂ ∞,
      x∈P.source ∧ P.source⊆V ∧ (∀ z,P z=F z)

#print axioms complexTwoOpenInverseTarget
end Poincare4D.ActualComplexTwoOpenInverse
