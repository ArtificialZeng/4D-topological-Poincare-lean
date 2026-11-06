import NativeWhitneyUpperSignTransportTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyUpperSignTransport
open WholeWhitneyCollar (Plane)
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualSmoothMorseNormalProducts (E2)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualNativeWhitneyCornerTubeInwardJet (CornerModel TubeModel)
open ActualNativeWhitneyOriginalPairCollar (OriginalPairCornerData originalPairCornerMap)
open ActualNativeWhitneyLensSeamCoordinates (seamTime)
open ActualNativeWhitneyPureCornerDiskGerm (PureCornerDiskGerm originalPureCornerOverlap)
open ActualNativeWhitneyOriginalPairCollarJets (originalJetLower originalJetUpper)
open ActualNativeWhitneyCornerAxisAnchor (OriginalCornerAxisAnchor)
open ActualNativeWhitneyAnchoredArcAxes (AnchoredOriginalArcAxes)
open ActualNativeWhitneyAnchoredEndpointSign (anchoredCornerComplexChart)
open ActualNativeWhitneyMiddleArcData (nativeMiddleArcChartProperty)
open ActualNativeWhitneyMiddleHorizontalSign (middleHorizontalDerivative)
open ActualNativeChartGlobalSignBridge (actualChartOrientationGauge)

theorem nativeWhitneyUpperHorizontalColumnTarget_literal :
    nativeWhitneyUpperHorizontalColumnTarget ↔
      ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
        [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
        (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
        (E : ι ≃ expandedSphereHits S g R) (i : ι)
        (Γ : ℝ → CellBoundary 3) (Δ : ℝ → ℂ) (rev : Bool)
        (G : OriginalPairCornerData S g R Γ Δ rev)
        (β : ℂ → X) (Q : Plane → X) (η : ℝ)
        (Φ : PartialDiffeomorph TubeModel JFour (ℂ × ℂ) X ∞)
        (b : (ℂ × ℂ) ≃ₘ⟮TubeModel,ICoord⟯ (ℂ × ℂ))
        (W : Set ℂ) (U : Set X) (ρ l u : ℝ),
        (∀ z, b z = z ∧ mfderiv TubeModel ICoord b z = ContinuousLinearMap.id ℝ (ℂ × ℂ)) →
        PureCornerDiskGerm G β Q true η → AnchoredOriginalArcAxes S g R E i G →
        Ioo (originalJetLower η) (originalJetUpper η) ⊆ Ioo l u →
        Ioo l u ⊆ Ioo (0 : ℝ) 1 →
        nativeMiddleArcChartProperty Φ W U (g '' closedBall (0 : ℂ) R) ρ l u g Δ (g ∘ Δ) →
        ∀ t ∈ originalPureCornerOverlap rev η,
          let H := originalPairCornerMap S g Γ Δ rev G.chart
          let p := H (0,seamTime rev t)
          let c := anchoredCornerComplexChart G.chart
          let d := Φ.symm.trans b.toPartialDiffeomorph
          let L := (mfderiv JFour ICoord d p).comp (mfderiv ICoord JFour c.symm (c p))
          let h := (ContinuousLinearMap.fst ℝ ℂ ℂ).comp
            (L.comp ((ContinuousLinearMap.id ℝ ℂ).prod (0 : ℂ →L[ℝ] ℂ)))
          p = g (Δ t) ∧ p ∈ c.source ∧ p ∈ d.source ∧
          (∀ z : ℂ, L (z,0) = mfderiv JFour TubeModel Φ.symm (g (Δ t))
            (mfderiv IPlane JFour g (Δ t) z)) ∧
          h = middleHorizontalDerivative Φ g (Δ t) := Iff.rfl

theorem nativeWhitneyUpperCornerGaugeTransportTarget_literal :
    nativeWhitneyUpperCornerGaugeTransportTarget ↔
      ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
        [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
        (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
        (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
        (E : ι ≃ expandedSphereHits S g R) (i : ι)
        (Γ : ℝ → CellBoundary 3) (Δ : ℝ → ℂ) (rev : Bool)
        (G : OriginalPairCornerData S g R Γ Δ rev),
        OriginalCornerAxisAnchor S g R E i G.chart →
        let c := anchoredCornerComplexChart G.chart
        c.source = G.chart.source ∧ IsPreconnected c.source ∧
        ∀ x ∈ c.source,
          actualChartOrientationGauge oX c x =
            actualChartOrientationGauge oX c (S (E i).val.1) := Iff.rfl

theorem nativeWhitneyUpperMiddleGaugeTransportTarget_literal :
    nativeWhitneyUpperMiddleGaugeTransportTarget ↔
      ∀ (X : Type) [TopologicalSpace X] [T2Space X]
        [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
        (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
        (g : ℂ → X) (R : ℝ) (Δ : ℝ → ℂ)
        (Φ : PartialDiffeomorph TubeModel JFour (ℂ × ℂ) X ∞)
        (b : (ℂ × ℂ) ≃ₘ⟮TubeModel,ICoord⟯ (ℂ × ℂ))
        (W : Set ℂ) (U : Set X) (ρ l u : ℝ),
        ContMDiff IPlane JFour ∞ g →
        nativeMiddleArcChartProperty Φ W U (g '' closedBall (0 : ℂ) R) ρ l u g Δ (g ∘ Δ) →
        let d := Φ.symm.trans b.toPartialDiffeomorph
        d.source = Φ.target ∧
        (∀ t ∈ Ioo l u, g (Δ t) ∈ d.source) ∧
        ∀ s ∈ Ioo l u, ∀ t ∈ Ioo l u,
          actualChartOrientationGauge oX d (g (Δ s)) =
            actualChartOrientationGauge oX d (g (Δ t)) := Iff.rfl

end Poincare4D.ActualNativeWhitneyUpperSignTransport
#print axioms Poincare4D.ActualNativeWhitneyUpperSignTransport.nativeWhitneyUpperHorizontalColumnTarget_literal
#print axioms Poincare4D.ActualNativeWhitneyUpperSignTransport.nativeWhitneyUpperCornerGaugeTransportTarget_literal
#print axioms Poincare4D.ActualNativeWhitneyUpperSignTransport.nativeWhitneyUpperMiddleGaugeTransportTarget_literal
