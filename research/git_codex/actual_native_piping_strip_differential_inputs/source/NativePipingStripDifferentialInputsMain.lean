import NativePipingStripDifferentialInputsCore
import NativePipingStripDifferentialInputsLiteral

noncomputable section
set_option autoImplicit false
open Set Function Manifold
open scoped ContDiff Manifold Topology

namespace Poincare4D.ActualNativePipingStripDifferentialInputs
open ManifoldRelativeImmersion (JFour)
open ActualImmersionSelfPairs (tangentTransport)
open ActualWholeWhitneyBoundarySection (complexLens)

theorem exact_raw_strip_differential_inputs :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (β g : ℂ → X) (σ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞) (p y : ℂ),
    ContMDiff 𝓘(ℝ, ℂ) JFour ∞ β →
    ContMDiff 𝓘(ℝ, ℂ) JFour ∞ g →
    ContDiff ℝ ∞ (σ : ℂ → ℂ) →
    Complex.ofReal '' Icc (0 : ℝ) 1 ⊆ σ.source →
    (∀ t ∈ Icc (0 : ℝ) 1, σ (t : ℂ) ∈ complexLens) →
    (∀ z ∈ complexLens, Injective (mfderiv 𝓘(ℝ, ℂ) JFour β z)) →
    σ 0 = p →
    ∀ h : g y = β p,
      Injective (mfderiv 𝓘(ℝ, ℂ) JFour g y) →
      IsCompl (mfderiv 𝓘(ℝ, ℂ) JFour β p).range
        (((tangentTransport h).toContinuousLinearMap.comp (mfderiv 𝓘(ℝ, ℂ) JFour g y)).range) →
      ContMDiff 𝓘(ℝ, ℂ) JFour ∞ (β ∘ (σ : ℂ → ℂ)) ∧
      ContMDiff 𝓘(ℝ, ℂ) JFour ∞ (fun z : ℂ => g (y + z)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        Injective (mfderiv 𝓘(ℝ, ℂ) JFour (β ∘ (σ : ℂ → ℂ)) (t : ℂ))) ∧
      g (y + (0 : ℂ)) = β (σ 0) ∧
      Injective (mfderiv 𝓘(ℝ, ℂ) JFour (fun z : ℂ => g (y + z)) 0) ∧
      Disjoint (LinearMap.range (mfderiv 𝓘(ℝ, ℂ) JFour (β ∘ (σ : ℂ → ℂ)) 0).toLinearMap)
        (LinearMap.range (mfderiv 𝓘(ℝ, ℂ) JFour (fun z : ℂ => g (y + z)) 0).toLinearMap) :=
  nativePipingStripDifferentialInputsTarget_literal.mp nativePipingStripDifferentialInputsTarget_holds

end Poincare4D.ActualNativePipingStripDifferentialInputs

#print axioms Poincare4D.ActualNativePipingStripDifferentialInputs.exact_raw_strip_differential_inputs
