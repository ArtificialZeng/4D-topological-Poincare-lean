import NativeWhitneyMiddleArcDataTarget
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyMiddleHorizontalSign
open ManifoldRelativeImmersion (IPlane JFour)
open ActualNativeWhitneyCornerTubeInwardJet (TubeModel)
open ActualNativeWhitneyMiddleArcData (nativeMiddleArcChartProperty)

/-- The actual derivative along the sheet, read in the first factor of
the same native inverse tube chart. -/
def middleHorizontalDerivative {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X]
    (Φ : PartialDiffeomorph TubeModel JFour (ℂ × ℂ) X ∞)
    (d : ℂ → X) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.fst ℝ ℂ ℂ).comp
    ((mfderiv JFour TubeModel Φ.symm (d z)).comp (mfderiv IPlane JFour d z))

def nativeWhitneyMiddleHorizontalSignTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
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
      SignType.sign (det s) = SignType.sign (det t) ∧ 0 < det s * det t
end Poincare4D.ActualNativeWhitneyMiddleHorizontalSign
#print axioms Poincare4D.ActualNativeWhitneyMiddleHorizontalSign.nativeWhitneyMiddleHorizontalSignTarget
