import FixedSheetTarget
import NativeStartTarget

noncomputable section
set_option autoImplicit false
open Set Metric
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyMixedChart
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel MixedSpace NativeMixedSurjectiveOn)
open ActualSmoothMorseNormalProducts (E2)
open ActualNativeStartData (sphereComplexCoordinates)

/-- Simultaneous coordinates at the actual mixed hit. The source chart and
linear disk identification are fixed, and the disk axis is the first axis. -/
def nativeWhitneyMixedChartTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (p : CellBoundary 3) (y : ℂ),
    ContMDiff SphereModel JFour ∞ S → ContMDiff IPlane JFour ∞ g →
    S p = g y → JFour.IsInteriorPoint (S p) →
    NativeMixedSurjectiveOn g S ({(y,p)} : Set MixedSpace) →
    let κ := DifferentialGeometry.PartialDiffeomorph.extChartAt SphereModel ∞ p
    ∃ c : PartialDiffeomorph JFour 𝓘(ℝ,E2 × E2) X (E2 × E2) ∞,
      S p ∈ c.source ∧ c (S p) = 0 ∧
      ∃ r : ℝ, 0 < r ∧
        (∀ u ∈ ball (0 : E2) r,
          g (y + sphereComplexCoordinates u) ∈ c.source ∧
          c (g (y + sphereComplexCoordinates u)) = (u,0) ∧
          (u,0) ∈ c.target ∧ c.symm (u,0) = g (y + sphereComplexCoordinates u)) ∧
        (∀ v ∈ ball (0 : E2) r,
          κ p + v ∈ κ.target ∧ S (κ.symm (κ p + v)) ∈ c.source ∧
          c (S (κ.symm (κ p + v))) = (0,v) ∧
          (0,v) ∈ c.target ∧ c.symm (0,v) = S (κ.symm (κ p + v)))

end Poincare4D.ActualNativeWhitneyMixedChart
#print axioms Poincare4D.ActualNativeWhitneyMixedChart.nativeWhitneyMixedChartTarget
