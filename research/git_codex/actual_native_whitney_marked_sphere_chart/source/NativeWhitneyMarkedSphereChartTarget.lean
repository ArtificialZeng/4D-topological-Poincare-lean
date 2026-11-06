import NativeWhitneyAnchoredEndpointSignTarget
import NativeWhitneyAnchoredArcAxesTarget
import NativeWhitneySphereChartSignTarget

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyMarkedSphereChart
open ManifoldRelativeImmersion (JFour)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualSmoothMorseNormalProducts (E2)
open ActualNativeStartData (sphereComplexCoordinates)
open ActualCompressionCapSign (positiveFrame)
open ActualNativeWhitneySphereChartSign (NativeSphereChart sphereChartOutwardSign)
open ActualNativeWhitneyAnchoredEndpointSign (anchoredSphereFrameDet)
open ActualNativeWhitneyAnchoredArcAxes (AnchoredOriginalArcAxes)
open ActualNativeWhitneyOriginalPairCollar (OriginalPairCornerData)
open ActualNativeWhitneyLensSeamCoordinates (seamTime)
open ActualExpandedSphereResidualLedger (expandedSphereHits)

/-- The native chart at the same marked sphere point, in the fixed complex coordinates. -/
def markedSphereComplexChart (x : CellBoundary 3) : NativeSphereChart :=
  (DifferentialGeometry.PartialDiffeomorph.extChartAt SphereModel ∞ x).trans
    sphereComplexCoordinates.toDiffeomorph.toPartialDiffeomorph

def nativeWhitneyMarkedSphereChartSignTarget : Prop :=
  ∀ x : CellBoundary 3,
    let κ := DifferentialGeometry.PartialDiffeomorph.extChartAt SphereModel ∞ x
    let c := markedSphereComplexChart x
    c.source = κ.source ∧
    ∀ (K : E2 ≃L[ℝ] E2) (u w : E2),
      K.toContinuousLinearMap = mfderiv 𝓘(ℝ,E2) SphereModel κ.symm (κ x) →
      positiveFrame x u w →
      ((SignType.sign (anchoredSphereFrameDet K u w) : SignType) : ℤ) = sphereChartOutwardSign c x

def nativeWhitneyMarkedSphereChartArcSignTarget : Prop :=
  ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i : ι)
    (Γ : ℝ → CellBoundary 3) (Δ : ℝ → ℂ) (rev : Bool)
    (G : OriginalPairCornerData S g R Γ Δ rev) (t : ℝ),
    AnchoredOriginalArcAxes S g R E i G →
    Γ (seamTime rev 0) = (E i).val.1 →
    t ∈ Icc (0 : ℝ) 1 → seamTime rev t ∈ ball (0 : ℝ) G.radius →
    let J := uIcc (seamTime rev 0) t
    let c := markedSphereComplexChart (E i).val.1
    MapsTo Γ J c.source ∧ ContinuousOn Γ J ∧
    ∀ z ∈ J, sphereChartOutwardSign c (Γ z) = sphereChartOutwardSign c (E i).val.1

end Poincare4D.ActualNativeWhitneyMarkedSphereChart
#print axioms Poincare4D.ActualNativeWhitneyMarkedSphereChart.nativeWhitneyMarkedSphereChartSignTarget
#print axioms Poincare4D.ActualNativeWhitneyMarkedSphereChart.nativeWhitneyMarkedSphereChartArcSignTarget
