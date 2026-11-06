import NativeWhitneyMiddleHorizontalSignTarget
import NativeWhitneySphereChartSignTarget
import NativeWhitneyUpperGaugeBlockTarget

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyCommonMiddleSigns
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualNativeWhitneyCornerTubeInwardJet (TubeModel)
open ActualNativeWhitneyMiddleArcData (nativeMiddleArcChartProperty)
open ActualNativeWhitneyMiddleHorizontalSign (middleHorizontalDerivative)
open ActualNativeWhitneySphereChartSign (NativeSphereChart sphereChartOutwardSign)
open ActualNativeWhitneyUpperGaugeBlock (realDetSign)

/-- The literal middle signs of the two original tubes and the retained sphere chart
are constant and nonzero on their common original parameter interval. -/
def nativeWhitneyCommonMiddleSignsTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (Γ : ℝ → CellBoundary 3) (Δ : ℝ → ℂ) (eS : NativeSphereChart)
    (ΦS ΦD : PartialDiffeomorph TubeModel JFour (ℂ × ℂ) X ∞)
    (WS WD : Set ℂ) (U V : Set X) (ρS ρD l u : ℝ),
    eS.source = {Γ 0}ᶜ → eS.target = univ → Injective Γ →
    Ioo l u ⊆ Ioo (0 : ℝ) 1 →
    ContMDiff SphereModel JFour ∞ S → ContMDiff IPlane JFour ∞ g →
    (∀ x, Injective (mfderiv SphereModel JFour S x)) →
    (∀ z ∈ closedBall (0 : ℂ) R, Injective (mfderiv IPlane JFour g z)) →
    (∀ t ∈ Ioo l u, Δ t ∈ closedBall (0 : ℂ) R) →
    nativeMiddleArcChartProperty ΦS WS U (range S) ρS l u
      (S ∘ eS.symm) (eS ∘ Γ) (S ∘ Γ) →
    nativeMiddleArcChartProperty ΦD WD V (g '' closedBall (0 : ℂ) R) ρD l u
      g Δ (g ∘ Δ) →
    let σS : ℝ → ℤ := fun t => realDetSign (middleHorizontalDerivative ΦS (S ∘ eS.symm) (eS (Γ t)))
    let σD : ℝ → ℤ := fun t => realDetSign (middleHorizontalDerivative ΦD g (Δ t))
    let σE : ℝ → ℤ := fun t => sphereChartOutwardSign eS (Γ t)
    (∀ t ∈ Ioo l u, σS t ≠ 0 ∧ σD t ≠ 0 ∧ σE t ≠ 0) ∧
    ∀ s ∈ Ioo l u, ∀ t ∈ Ioo l u,
      σS s = σS t ∧ σD s = σD t ∧ σE s = σE t

end Poincare4D.ActualNativeWhitneyCommonMiddleSigns
#print axioms Poincare4D.ActualNativeWhitneyCommonMiddleSigns.nativeWhitneyCommonMiddleSignsTarget
