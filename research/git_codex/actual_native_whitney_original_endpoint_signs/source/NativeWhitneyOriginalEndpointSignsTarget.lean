import NativeWhitneyLowerOverlapCoefficientTarget
import NativeWhitneyUpperOverlapCoefficientTarget
import NativeWhitneyMarkedSphereChartTarget
import NativeWhitneyCommonMiddleSignsTarget

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyOriginalEndpointSigns
open ManifoldRelativeImmersion (IPlane JFour)
open WholeWhitneyCollar (Plane)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualCompressionCapSign (positiveFrame)
open ActualNativeChartGlobalSignBridge (orientedSpherePlaneCoefficient)
open ActualNativeWhitneyCornerTubeInwardJet (TubeModel)
open ActualNativeWhitneyLensSeamCoordinates (seamTime)
open ActualNativeWhitneyOriginalPairCollar (OriginalPairCornerData originalPairCornerMap)
open ActualNativeWhitneyCornerAxisAnchor (OriginalCornerAxisAnchor)
open ActualNativeWhitneyAnchoredArcAxes (AnchoredOriginalArcAxes)
open ActualNativeWhitneyMiddleArcData (nativeMiddleArcChartProperty)
open ActualNativeWhitneyOriginalPairCollarJets
  (OriginalPairEdgeJetRead originalJetLower originalJetUpper)
open ActualNativeWhitneyOriginalCornerColumn (originalNativeCornerColumn)
open ActualNativeWhitneyPureCornerDiskGerm (PureCornerDiskGerm originalPureCornerOverlap)

def nativeLowerEndpointCoefficient {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X]
    {S : CellBoundary 3 → X} {g : ℂ → X} {R : ℝ}
    {Γ : ℝ → CellBoundary 3} {Δ : ℝ → ℂ} {rev : Bool}
    (G : OriginalPairCornerData S g R Γ Δ rev)
    (e : PartialDiffeomorph SphereModel IPlane (CellBoundary 3) ℂ ∞)
    (Φ : PartialDiffeomorph TubeModel JFour (ℂ × ℂ) X ∞) (t : ℝ) : ℝ :=
  let s := seamTime rev t
  let p := originalPairCornerMap S g Γ Δ rev G.chart (s,0)
  let v := originalNativeCornerColumn G (s,0)
  let V := fderiv ℝ (e ∘ Γ) t (1 : ℝ)
  (((mfderiv JFour TubeModel Φ.symm p v).1) / V).im

def nativeUpperEndpointCoefficient {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X]
    {S : CellBoundary 3 → X} {g : ℂ → X} {R : ℝ}
    {Γ : ℝ → CellBoundary 3} {Δ : ℝ → ℂ} {rev : Bool}
    (G : OriginalPairCornerData S g R Γ Δ rev)
    (Φ : PartialDiffeomorph TubeModel JFour (ℂ × ℂ) X ∞) (ν : ℝ → ℂ) (t : ℝ) : ℝ :=
  let s := seamTime rev t
  let p := originalPairCornerMap S g Γ Δ rev G.chart (0,s)
  let v := originalNativeCornerColumn G (0,s)
  (((mfderiv JFour TubeModel Φ.symm p v).2) / ν t).im

/-- Choose one sign for each actual corner vector and one common sign for the
upper middle representative. Both original overlap intervals obey positivity
of the exact signed coefficients for the same pair. -/
def nativeWhitneyOriginalEndpointSignsTarget : Prop :=
  ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι) (μ : ℤ)
    (Γ : ℝ → CellBoundary 3) (Δ : ℝ → ℂ)
    (G₀ : OriginalPairCornerData S g R Γ Δ false)
    (G₁ : OriginalPairCornerData S g R Γ Δ true)
    (β : ℂ → X) (P : Plane → X) (η δ : ℝ)
    (e : PartialDiffeomorph SphereModel IPlane (CellBoundary 3) ℂ ∞)
    (ΦS ΦD : PartialDiffeomorph TubeModel JFour (ℂ × ℂ) X ∞)
    (WS WD : Set ℂ) (US UD : Set X) (ρS ρD l u : ℝ) (ν : ℝ → ℂ),
    (μ = 1 ∨ μ = -1) →
    (∀ v w, positiveFrame (E i).val.1 v w →
      orientedSpherePlaneCoefficient oX S g (E i).val.1 (E i).val.2
        (E i).property v w = -μ) →
    (∀ v w, positiveFrame (E j).val.1 v w →
      orientedSpherePlaneCoefficient oX S g (E j).val.1 (E j).val.2
        (E j).property v w = μ) →
    Γ 0 = (E i).val.1 → Γ 1 = (E j).val.1 → Injective Γ →
    (∀ t ∈ Icc (0 : ℝ) 1, Δ t ∈ ball (0 : ℂ) R) →
    ContMDiff SphereModel JFour ∞ S → ContMDiff IPlane JFour ∞ g →
    (∀ q, Injective (mfderiv SphereModel JFour S q)) →
    (∀ z ∈ closedBall (0 : ℂ) R, Injective (mfderiv IPlane JFour g z)) →
    0 < η → Ioo (originalJetLower η) (originalJetUpper η) ⊆ Ioo l u →
    Ioo l u ⊆ Ioo (0 : ℝ) 1 →
    e.source = {Γ 0}ᶜ → e.target = univ →
    OriginalCornerAxisAnchor S g R E i G₀.chart →
    OriginalCornerAxisAnchor S g R E j G₁.chart →
    AnchoredOriginalArcAxes S g R E i G₀ → AnchoredOriginalArcAxes S g R E j G₁ →
    PureCornerDiskGerm G₀ β P true η → PureCornerDiskGerm G₁ β P true η →
    nativeMiddleArcChartProperty ΦS WS US (range S) ρS l u
      (S ∘ e.symm) (e ∘ Γ) (S ∘ Γ) →
    nativeMiddleArcChartProperty ΦD WD UD (g '' closedBall (0 : ℂ) R) ρD l u
      g Δ (g ∘ Δ) →
    OriginalPairEdgeJetRead ΦD (g '' closedBall (0 : ℂ) R) true
      (originalPairCornerMap S g Γ Δ false G₀.chart)
      (originalPairCornerMap S g Γ Δ true G₁.chart) P Δ ν η δ →
    ∃ (s₀ s₁ ε : ℝ), (s₀ = 1 ∨ s₀ = -1) ∧ (s₁ = 1 ∨ s₁ = -1) ∧ (ε = 1 ∨ ε = -1) ∧
      (∀ t ∈ originalPureCornerOverlap false η,
        0 < s₀ * nativeLowerEndpointCoefficient G₀ e ΦS t ∧
        0 < ε * (s₀ * nativeUpperEndpointCoefficient G₀ ΦD ν t)) ∧
      (∀ t ∈ originalPureCornerOverlap true η,
        0 < s₁ * nativeLowerEndpointCoefficient G₁ e ΦS t ∧
        0 < ε * (s₁ * nativeUpperEndpointCoefficient G₁ ΦD ν t))

end Poincare4D.ActualNativeWhitneyOriginalEndpointSigns
#print axioms Poincare4D.ActualNativeWhitneyOriginalEndpointSigns.nativeWhitneyOriginalEndpointSignsTarget
