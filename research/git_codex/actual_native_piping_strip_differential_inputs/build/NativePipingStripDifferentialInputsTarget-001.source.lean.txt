import WholeBoundaryTarget
import ActualSelfPairsTarget

noncomputable section
set_option autoImplicit false
open Set Function Manifold
open scoped ContDiff Manifold Topology

namespace Poincare4D.ActualNativePipingStripDifferentialInputs
open ManifoldRelativeImmersion (IPlane JFour)
open ActualImmersionSelfPairs (tangentTransport)
open ActualWholeWhitneyBoundarySection (complexLens)

/-- Differential inputs for matching the same normalized strip with the original cap at its start. -/
def nativePipingStripDifferentialInputsTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (β g : ℂ → X) (σ : PartialDiffeomorph IPlane IPlane ℂ ℂ ∞) (p y : ℂ),
    ContMDiff IPlane JFour ∞ β →
    ContMDiff IPlane JFour ∞ g →
    ContDiff ℝ ∞ (σ : ℂ → ℂ) →
    Complex.ofReal '' Icc (0 : ℝ) 1 ⊆ σ.source →
    (∀ t ∈ Icc (0 : ℝ) 1, σ (t : ℂ) ∈ complexLens) →
    (∀ z ∈ complexLens, Injective (mfderiv IPlane JFour β z)) →
    σ 0 = p →
    ∀ h : g y = β p,
      Injective (mfderiv IPlane JFour g y) →
      IsCompl (mfderiv IPlane JFour β p).range
        (((tangentTransport h).toContinuousLinearMap.comp (mfderiv IPlane JFour g y)).range) →
      let βs := β ∘ (σ : ℂ → ℂ)
      let f₀ := fun z : ℂ => g (y + z)
      ContMDiff IPlane JFour ∞ βs ∧
      ContMDiff IPlane JFour ∞ f₀ ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Injective (mfderiv IPlane JFour βs (t : ℂ))) ∧
      f₀ 0 = βs 0 ∧
      Injective (mfderiv IPlane JFour f₀ 0) ∧
      Disjoint (LinearMap.range (mfderiv IPlane JFour βs 0).toLinearMap)
        (LinearMap.range (mfderiv IPlane JFour f₀ 0).toLinearMap)

end Poincare4D.ActualNativePipingStripDifferentialInputs

#print axioms Poincare4D.ActualNativePipingStripDifferentialInputs.nativePipingStripDifferentialInputsTarget
