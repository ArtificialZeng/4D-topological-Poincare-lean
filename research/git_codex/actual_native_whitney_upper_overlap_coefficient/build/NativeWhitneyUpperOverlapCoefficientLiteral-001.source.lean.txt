import NativeWhitneyUpperOverlapCoefficientTarget


noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyUpperOverlapCoefficient
open WholeWhitneyCollar (Plane)
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualNativeWhitneyCornerTubeInwardJet (TubeModel)
open ActualNativeWhitneyOriginalPairCollar (OriginalPairCornerData originalPairCornerMap)
open ActualNativeWhitneyLensSeamCoordinates (seamTime)
open ActualNativeWhitneyOriginalCornerColumn (originalNativeCornerColumn)
open ActualNativeWhitneyPureCornerDiskGerm (PureCornerDiskGerm originalPureCornerOverlap)
open ActualNativeWhitneyOriginalPairCollarJets (OriginalPairEdgeJetRead originalJetLower originalJetUpper)
open ActualNativeWhitneyCornerAxisAnchor (OriginalCornerAxisAnchor)
open ActualNativeWhitneyAnchoredArcAxes (AnchoredOriginalArcAxes)
open ActualNativeWhitneyMiddleArcData (nativeMiddleArcChartProperty)
open ActualNativeWhitneyAnchoredEndpointSign (anchoredCornerComplexChart)
open ActualNativeWhitneyMiddleHorizontalSign (middleHorizontalDerivative)
open ActualNativeChartGlobalSignBridge (actualChartOrientationGauge)
open ActualNativeWhitneyUpperGaugeBlock (realDetSign)
open ActualNativeWhitneyCornerFrameDet (nativeWhitneyCornerFrameDetTarget)

theorem nativeWhitneyUpperOverlapCoefficient_exact :
    nativeWhitneyUpperOverlapCoefficientTarget ↔ (
    nativeWhitneyCornerFrameDetTarget →
  ∃ b : (ℂ × ℂ) ≃ₘ⟮TubeModel,ICoord⟯ (ℂ × ℂ),
    (∀ z, b z = z ∧ mfderiv TubeModel ICoord b z = ContinuousLinearMap.id ℝ (ℂ × ℂ)) ∧
    ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
      [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
      (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
      (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
      (E : ι ≃ expandedSphereHits S g R) (i j : ι)
      (Γ : ℝ → CellBoundary 3) (Δ : ℝ → ℂ)
      (G₀ : OriginalPairCornerData S g R Γ Δ false)
      (G₁ : OriginalPairCornerData S g R Γ Δ true)
      (β : ℂ → X) (P : Plane → X) (η δ : ℝ)
      (Φ : PartialDiffeomorph TubeModel JFour (ℂ × ℂ) X ∞)
      (W : Set ℂ) (U : Set X) (ρ l u : ℝ) (ν : ℝ → ℂ),
      0 < η →
      (∀ t ∈ Icc (0 : ℝ) 1, Δ t ∈ ball (0 : ℂ) R) →
      (∀ y ∈ closedBall (0 : ℂ) R, Injective (mfderiv IPlane JFour g y)) →
      OriginalCornerAxisAnchor S g R E i G₀.chart →
      OriginalCornerAxisAnchor S g R E j G₁.chart →
      AnchoredOriginalArcAxes S g R E i G₀ → AnchoredOriginalArcAxes S g R E j G₁ →
      PureCornerDiskGerm G₀ β P true η → PureCornerDiskGerm G₁ β P true η →
      Ioo (originalJetLower η) (originalJetUpper η) ⊆ Ioo l u →
      Ioo l u ⊆ Ioo (0 : ℝ) 1 →
      nativeMiddleArcChartProperty Φ W U (g '' closedBall (0 : ℂ) R) ρ l u g Δ (g ∘ Δ) →
      OriginalPairEdgeJetRead Φ (g '' closedBall (0 : ℂ) R) true
        (originalPairCornerMap S g Γ Δ false G₀.chart)
        (originalPairCornerMap S g Γ Δ true G₁.chart) P Δ ν η δ →
      OriginalUpperOverlapCoefficient oX E i G₀ Φ b ν η ∧
      OriginalUpperOverlapCoefficient oX E j G₁ Φ b ν η
    ) := Iff.rfl

end Poincare4D.ActualNativeWhitneyUpperOverlapCoefficient
#print axioms Poincare4D.ActualNativeWhitneyUpperOverlapCoefficient.nativeWhitneyUpperOverlapCoefficient_exact
