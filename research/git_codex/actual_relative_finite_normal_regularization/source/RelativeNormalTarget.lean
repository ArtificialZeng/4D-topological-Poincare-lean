import DifferentialGeometry.Topology.Manifold.TransversePerturbation
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.DiscreteSubset

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualRelativeFiniteNormalRegularization
open Set Function Filter Metric Topology
open scoped ContDiff Manifold

def fieldPerturbation (h0 : ℂ → ℂ) (beta : ℂ → ℝ) (v : ℂ) (z : ℂ) : ℂ :=
  h0 z - beta z • v

def fieldZeroSet (K : Set ℂ) (h0 : ℂ → ℂ) (beta : ℂ → ℝ) (v : ℂ) : Set ℂ :=
  {z | z ∈ K ∧ fieldPerturbation h0 beta v z = 0}

/-- A real small Sard perturbation of the literal original field. The source
compact set, all beta-zero protection and actual regular finite zeros are
retained; regularity/finiteness/successful determinant data are not inputs. -/
def relativeFiniteNormalRegularizationTarget : Prop :=
  ∀ (h0 : ℂ → ℂ) (beta : ℂ → ℝ),
    ContDiff ℝ ∞ h0 → ContDiff ℝ ∞ beta →
    (∀ z, 0 ≤ beta z ∧ beta z ≤ 1) →
    ∀ K : Set ℂ, IsCompact K →
    (∀ z ∈ K, beta z = 0 → h0 z ≠ 0) →
    ∀ epsilon : ℝ, 0 < epsilon →
    ∃ v : ℂ, ‖v‖ < epsilon ∧
      ContDiff ℝ ∞ (fieldPerturbation h0 beta v) ∧
      (∀ z, beta z = 0 → fieldPerturbation h0 beta v z = h0 z) ∧
      (∀ z, dist (fieldPerturbation h0 beta v z) (h0 z) ≤ ‖v‖ ∧
        dist (fieldPerturbation h0 beta v z) (h0 z) < epsilon) ∧
      (∀ z ∈ K, fieldPerturbation h0 beta v z = 0 →
        (fderiv ℝ (fieldPerturbation h0 beta v) z).toLinearMap.det ≠ 0) ∧
      (fieldZeroSet K h0 beta v).Finite

end Poincare4D.ActualRelativeFiniteNormalRegularization
#print axioms Poincare4D.ActualRelativeFiniteNormalRegularization.relativeFiniteNormalRegularizationTarget
