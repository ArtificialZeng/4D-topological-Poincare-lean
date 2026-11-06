import NativeWhitneyCornerAxisAnchorTarget
import NativeChartGlobalSignBridgeTarget

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyAnchoredEndpointSign
open ManifoldRelativeImmersion (JFour ICoord)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualSmoothMorseNormalProducts (E2)
open ActualNativeStartData (sphereComplexCoordinates)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualNativeWhitneyCornerTubeInwardJet (CornerModel)
open ActualNativeWhitneyCornerAxisAnchor (OriginalCornerAxisAnchor)
open ActualNativeChartGlobalSignBridge (actualChartOrientationGauge orientedSpherePlaneCoefficient)

/-- The same physical corner chart, expressed in the fixed ordered complex
coordinates used by the original global intersection coefficient. -/
def anchoredCornerComplexChart {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X]
    (c : PartialDiffeomorph JFour CornerModel X (E2 × E2) ∞) :
    PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞ :=
  c.trans (sphereComplexCoordinates.prodCongr sphereComplexCoordinates).toDiffeomorph.toPartialDiffeomorph

/-- Determinant of the actual sphere-frame columns read back in the
anchoring native sphere coordinates. -/
def anchoredSphereFrameDet (K : E2 ≃L[ℝ] E2) (u w : E2) : ℝ :=
  let a := sphereComplexCoordinates (K.symm u)
  let b := sphereComplexCoordinates (K.symm w)
  a.re * b.im - b.re * a.im

def nativeWhitneyAnchoredEndpointSignTarget : Prop :=
  ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i : ι)
    (c : PartialDiffeomorph JFour CornerModel X (E2 × E2) ∞),
    OriginalCornerAxisAnchor S g R E i c →
    let p := (E i).val.1
    let y : ℂ := (E i).val.2
    let κ := DifferentialGeometry.PartialDiffeomorph.extChartAt SphereModel ∞ p
    let C := anchoredCornerComplexChart c
    C.source = c.source ∧
    IsLocallyConstant (fun x : C.source => actualChartOrientationGauge oX C x.val) ∧
    ∃ K : E2 ≃L[ℝ] E2,
      K.toContinuousLinearMap = mfderiv 𝓘(ℝ,E2) SphereModel κ.symm (κ p) ∧
      ∀ u w : E2,
        orientedSpherePlaneCoefficient oX S g p y (E i).property u w =
          actualChartOrientationGauge oX C (S p) *
            ((SignType.sign (anchoredSphereFrameDet K u w) : SignType) : ℤ)
end Poincare4D.ActualNativeWhitneyAnchoredEndpointSign
#print axioms Poincare4D.ActualNativeWhitneyAnchoredEndpointSign.nativeWhitneyAnchoredEndpointSignTarget
