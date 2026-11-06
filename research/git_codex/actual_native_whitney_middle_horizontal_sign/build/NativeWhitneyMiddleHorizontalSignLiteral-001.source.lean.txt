import NativeWhitneyMiddleHorizontalSignTarget

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyMiddleHorizontalSign
open ManifoldRelativeImmersion (IPlane JFour)
open ActualNativeWhitneyCornerTubeInwardJet (TubeModel)
open ActualNativeWhitneyMiddleArcData (nativeMiddleArcChartProperty)

theorem nativeWhitneyMiddleHorizontalSign_literal : nativeWhitneyMiddleHorizontalSignTarget ↔
  (∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (Φ : PartialDiffeomorph TubeModel JFour (ℂ × ℂ) X ∞)
    (W : Set ℂ) (U sheet : Set X) (ρ l u : ℝ)
    (d : ℂ → X) (γ : ℝ → ℂ) (A : ℝ → X),
    ContMDiff IPlane JFour ∞ d →
    nativeMiddleArcChartProperty Φ W U sheet ρ l u d γ A →
    (∀ t ∈ Ioo l u, Injective (mfderiv IPlane JFour d (γ t))) →
    let D : ℝ → (ℂ →L[ℝ] ℂ) := fun t => middleHorizontalDerivative Φ d (γ t)
    let det : ℝ → ℝ := fun t => LinearMap.det (D t).toLinearMap
    ContinuousOn D (Ioo l u) ∧
    (∀ t ∈ Ioo l u,
      D t = fderiv ℝ (fun z : ℂ => (Φ.symm (d z)).1) (γ t) ∧
      Bijective (D t) ∧ det t ≠ 0) ∧
    ∀ s ∈ Ioo l u, ∀ t ∈ Ioo l u,
      SignType.sign (det s) = SignType.sign (det t) ∧ 0 < det s * det t) := Iff.rfl

end Poincare4D.ActualNativeWhitneyMiddleHorizontalSign
#print axioms Poincare4D.ActualNativeWhitneyMiddleHorizontalSign.nativeWhitneyMiddleHorizontalSign_literal
