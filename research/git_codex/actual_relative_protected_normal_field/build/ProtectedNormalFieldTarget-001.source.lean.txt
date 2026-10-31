import RelativeNormalMain
import Mathlib.Geometry.Manifold.PartitionOfUnity

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualRelativeProtectedNormalField
open Set Function Metric Topology
open scoped ContDiff Manifold
open ActualRelativeFiniteNormalRegularization

def protectedNormalMaskTarget : Prop :=
  ∀ (h0 : ℂ → ℂ),ContDiff ℝ ∞ h0 → ∀ A : Set ℂ,
    IsClosed A → (∀ z∈A,h0 z≠0) →
    ∃ beta : ℂ → ℝ,ContDiff ℝ ∞ beta ∧ (∀ z,0≤beta z ∧ beta z≤1) ∧
      EqOn beta 0 A ∧ (∀ z,h0 z=0 → beta z=1)

/-- No successful mask, finite or regular-zero input. h0 and its protected
nonzero trace remain actual primitive data for the original gluing consumer. -/
def protectedFiniteNormalFieldTarget : Prop :=
  ∀ (h0 : ℂ → ℂ),ContDiff ℝ ∞ h0 → ∀ A : Set ℂ,
    IsClosed A → (∀ z∈A,h0 z≠0) → ∀ K : Set ℂ,IsCompact K →
    ∀ epsilon : ℝ,0<epsilon →
    ∃ h : ℂ → ℂ,ContDiff ℝ ∞ h ∧ EqOn h h0 A ∧
      (∀ z,dist (h z) (h0 z)<epsilon) ∧
      (∀ z∈K,h z=0 → (fderiv ℝ h z).toLinearMap.det≠0) ∧
      ({z | z∈K ∧ h z=0} : Set ℂ).Finite

end Poincare4D.ActualRelativeProtectedNormalField
#print axioms Poincare4D.ActualRelativeProtectedNormalField.protectedNormalMaskTarget
#print axioms Poincare4D.ActualRelativeProtectedNormalField.protectedFiniteNormalFieldTarget
