import NativeWhitneyUpperGaugeBlockTarget
import NativeWhitneyUpperSignTransportTarget
import NativeWhitneyCornerFrameDetTarget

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

/-- The signed coefficient on the original physical upper overlap with the
actual retained tube, inward jet and marked corner. -/
def OriginalUpperOverlapCoefficient {X ι : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    {S : CellBoundary 3 → X} {g : ℂ → X} {R : ℝ}
    (E : ι ≃ expandedSphereHits S g R) (i : ι)
    {Γ : ℝ → CellBoundary 3} {Δ : ℝ → ℂ} {rev : Bool}
    (G : OriginalPairCornerData S g R Γ Δ rev)
    (Φ : PartialDiffeomorph TubeModel JFour (ℂ × ℂ) X ∞)
    (b : (ℂ × ℂ) ≃ₘ⟮TubeModel,ICoord⟯ (ℂ × ℂ)) (ν : ℝ → ℂ) (η : ℝ) : Prop :=
  ∀ t ∈ originalPureCornerOverlap rev η,
    let s := seamTime rev t
    let p := originalPairCornerMap S g Γ Δ rev G.chart (0,s)
    let v := originalNativeCornerColumn G (0,s)
    let N := (ContinuousLinearMap.snd ℝ ℂ ℂ).comp (mfderiv JFour TubeModel Φ.symm p)
    let c := anchoredCornerComplexChart G.chart
    let d := Φ.symm.trans b.toPartialDiffeomorph
    p = g (Δ t) ∧ ν t ≠ 0 ∧
    ((SignType.sign (N v / ν t).im : SignType) : ℤ) =
      actualChartOrientationGauge oX c (S (E i).val.1) *
        actualChartOrientationGauge oX d (g (Δ t)) *
        realDetSign (middleHorizontalDerivative Φ g (Δ t))

/-- This exact composition accepts the named corner-frame determinant theorem.
All geometric inputs are from the unchanged paired collar and disk jet. -/
def nativeWhitneyUpperOverlapCoefficientTarget : Prop :=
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

end Poincare4D.ActualNativeWhitneyUpperOverlapCoefficient
#print axioms Poincare4D.ActualNativeWhitneyUpperOverlapCoefficient.nativeWhitneyUpperOverlapCoefficientTarget
