import NativeWhitneyMixedChartTarget
import SphereMixedUniqueFiberTarget

noncomputable section
set_option autoImplicit false
open Set Metric
open scoped Manifold ContDiff

namespace Poincare4D.ActualIsolatedNativeWhitneyChart
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel MixedSpace NativeMixedSurjectiveOn)
open ActualSmoothMorseNormalProducts (E2)
open ActualNativeStartData (sphereComplexCoordinates)
open ActualExpandedSphereResidualLedger (expandedSphereHits)

/-- Same native chart, restricted to isolate the full sphere and the full
original closed disk, with unchanged forward and inverse coordinate maps. -/
def isolatedNativeWhitneyChartTarget : Prop :=
  ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i : ι),
    Function.Injective (fun j => S (E j).val.1) →
    ContMDiff SphereModel JFour ∞ S → ContMDiff IPlane JFour ∞ g →
    let p := (E i).val.1
    let y : ℂ := (E i).val.2
    JFour.IsInteriorPoint (S p) →
    NativeMixedSurjectiveOn g S ({(y,p)} : Set MixedSpace) →
    y ∈ ball (0 : ℂ) R →
    let κ := DifferentialGeometry.PartialDiffeomorph.extChartAt SphereModel ∞ p
    ∃ (c₀ c : PartialDiffeomorph JFour 𝓘(ℝ,E2 × E2) X (E2 × E2) ∞) (r : ℝ),
      S p ∈ c.source ∧ c (S p) = 0 ∧
      c.source ⊆ c₀.source ∧ c.target ⊆ c₀.target ∧
      (c : X → E2 × E2) = c₀ ∧ (c.symm : E2 × E2 → X) = c₀.symm ∧
      0 < r ∧ c.target = ball (0 : E2) r ×ˢ ball (0 : E2) r ∧
      (∀ u ∈ ball (0 : E2) r,
        y + sphereComplexCoordinates u ∈ closedBall (0 : ℂ) R ∧
        g (y + sphereComplexCoordinates u) ∈ c.source ∧
        c (g (y + sphereComplexCoordinates u)) = (u,0) ∧
        (u,0) ∈ c.target ∧ c.symm (u,0) = g (y + sphereComplexCoordinates u)) ∧
      (∀ v ∈ ball (0 : E2) r,
        κ p + v ∈ κ.target ∧ S (κ.symm (κ p + v)) ∈ c.source ∧
        c (S (κ.symm (κ p + v))) = (0,v) ∧
        (0,v) ∈ c.target ∧ c.symm (0,v) = S (κ.symm (κ p + v))) ∧
      (∀ x ∈ c.source, (x ∈ range S ↔ (c x).1 = 0) ∧
        (x ∈ g '' closedBall (0 : ℂ) R ↔ (c x).2 = 0))

end Poincare4D.ActualIsolatedNativeWhitneyChart
#print axioms Poincare4D.ActualIsolatedNativeWhitneyChart.isolatedNativeWhitneyChartTarget
