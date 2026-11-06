import NativeWhitneyUpperCornerTransitionTarget
import NativeWhitneyAnchoredEndpointSignTarget
import NativeChartGlobalSignBridgeGauge

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyUpperGaugeBlock
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualSmoothMorseNormalProducts (E2)
open ActualNativeWhitneyCornerTubeInwardJet (CornerModel TubeModel middleTubeOverlap)
open ActualNativeWhitneyLensSeamCoordinates (seamTime)
open ActualNativeWhitneyOriginalPairCollar (OriginalPairCornerData originalPairCornerMap)
open ActualNativeWhitneyAnchoredEndpointSign (anchoredCornerComplexChart)
open ActualNativeStartData (sphereComplexCoordinates)
open ActualNativeChartGlobalSignBridge (actualChartOrientationGauge)

def realDetSign (L : ℂ →L[ℝ] ℂ) : ℤ :=
  ((SignType.sign (LinearMap.det L.toLinearMap) : SignType) : ℤ)

/-- The genuine physical corner-to-tube transition on one original upper axis.
The diagonal normal block has the sign determined by the two ambient chart
gauges and the actual disk block. -/
def nativeWhitneyUpperGaugeBlockTarget : Prop :=
  ∃ b : (ℂ × ℂ) ≃ₘ⟮TubeModel,ICoord⟯ (ℂ × ℂ),
    (∀ z, b z = z ∧ mfderiv TubeModel ICoord b z = ContinuousLinearMap.id ℝ (ℂ × ℂ)) ∧
    ∀ (X : Type) [TopologicalSpace X] [T2Space X]
      [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
      (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
      (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
      (Γ : ℝ → CellBoundary 3) (Δ : ℝ → ℂ) (rev : Bool)
      (G : OriginalPairCornerData S g R Γ Δ rev)
      (Φ : PartialDiffeomorph TubeModel JFour (ℂ × ℂ) X ∞)
      (U : Set ℂ) (s : ℝ),
      let H := originalPairCornerMap S g Γ Δ rev G.chart
      let y := Δ (seamTime rev s)
      let p := H (0,s)
      s ∈ ball (0 : ℝ) G.radius → y ∈ ball (0 : ℂ) R →
      middleTubeOverlap (g '' closedBall (0 : ℂ) R) g U y Φ →
      Injective (mfderiv IPlane JFour g y) →
      let c := anchoredCornerComplexChart G.chart
      let d := Φ.symm.trans b.toPartialDiffeomorph
      let W := (mfderiv JFour ICoord d p).comp (mfderiv ICoord JFour c.symm (c p))
      let h := (ContinuousLinearMap.fst ℝ ℂ ℂ).comp
        (W.comp ((ContinuousLinearMap.id ℝ ℂ).prod (0 : ℂ →L[ℝ] ℂ)))
      let T := (ContinuousLinearMap.snd ℝ ℂ ℂ).comp
        (W.comp ((0 : ℂ →L[ℝ] ℂ).prod (ContinuousLinearMap.id ℝ ℂ)))
      p ∈ c.source ∧ p ∈ d.source ∧
      (∀ z : ℂ, (W (z,0)).2 = 0) ∧ Bijective h ∧ Bijective T ∧
      (∀ z : E2, T (sphereComplexCoordinates z) =
        (mfderiv JFour TubeModel Φ.symm p
          (mfderiv CornerModel JFour G.chart.symm (G.chart p) (0,z))).2) ∧
      realDetSign T =
        actualChartOrientationGauge oX c p * actualChartOrientationGauge oX d p * realDetSign h

end Poincare4D.ActualNativeWhitneyUpperGaugeBlock
#print axioms Poincare4D.ActualNativeWhitneyUpperGaugeBlock.nativeWhitneyUpperGaugeBlockTarget
