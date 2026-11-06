import NativeWhitneyLowerOverlapQuotientTarget

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyLowerOverlapQuotient
open ManifoldRelativeImmersion (IPlane JFour)
open WholeWhitneyCollar (Plane planeModel)
open ActualOpenEdgeWhitney (VFour)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualCollarImmersionBridge (planeCoordinates)
open ActualNativeWhitneyCornerTubeInwardJet (TubeModel)
open ActualNativeWhitneyLensSeamCoordinates (seamTime seamEdgeChart)
open ActualNativeWhitneyOriginalPairCollar (OriginalPairCornerData originalPairCornerMap)
open ActualNativeWhitneyOriginalPairEdgeClasses (CleanOriginalEdgeClasses)
open ActualNativeWhitneyPureCornerDiskGerm (PureCornerDiskGerm originalPureCornerOverlap)
open ActualNativeWhitneyMiddleArcData (nativeMiddleArcChartProperty)
open ActualNativeWhitneyCompleteEdgeStrip (EdgeRegularOn)
open ActualNativeWhitneyOriginalPairCollarJets
  (OriginalPairEdgeJetRead originalJetLower originalJetUpper)
open ActualNativeWhitneyOriginalCornerColumn (originalNativeCornerColumn)

theorem nativeWhitneyLowerOverlapQuotient_literal :
  nativeWhitneyLowerOverlapQuotientTarget ↔ (
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (Γ : ℝ → CellBoundary 3) (Δ : ℝ → ℂ)
    (G₀ : OriginalPairCornerData S g R Γ Δ false)
    (G₁ : OriginalPairCornerData S g R Γ Δ true)
    (β : ℂ → X) (P : Plane → X) (η δ : ℝ)
    (e : PartialDiffeomorph SphereModel IPlane (CellBoundary 3) ℂ ∞)
    (Φ : PartialDiffeomorph TubeModel JFour (ℂ × ℂ) X ∞)
    (W : Set ℂ) (U : Set X) (ρ l u : ℝ) (ν : ℝ → ℂ),
    ContMDiff SphereModel JFour ∞ S → ContMDiff IPlane JFour ∞ g →
    (∀ q, Injective (mfderiv SphereModel JFour S q)) →
    e.source = {Γ 0}ᶜ → Injective Γ → Ioo l u ⊆ Ioo (0 : ℝ) 1 →
    0 < δ → Ioo (originalJetLower η) (originalJetUpper η) ⊆ Ioo (η/2) (1-η/2) →
    Ioo (originalJetLower η) (originalJetUpper η) ⊆ Ioo l u →
    let γ := e ∘ Γ
    let H₀ := originalPairCornerMap S g Γ Δ false G₀.chart
    let H₁ := originalPairCornerMap S g Γ Δ true G₁.chart
    nativeMiddleArcChartProperty Φ W U (range S) ρ l u (S ∘ e.symm) γ (S ∘ Γ) →
    EdgeRegularOn P (S ∘ Γ) (η/2) (1-η/2) δ →
    OriginalPairEdgeJetRead Φ (range S) false H₀ H₁ P γ ν η δ →
    CleanOriginalEdgeClasses β P false η Φ (range S) (S ∘ e.symm) γ ν →
    ∀ (rev : Bool) (G : OriginalPairCornerData S g R Γ Δ rev),
    PureCornerDiskGerm G β P false η →
    ∀ t ∈ originalPureCornerOverlap rev η,
      let z : Plane := (t,0)
      let B : Submodule ℝ VFour := (mfderiv IPlane JFour β (planeCoordinates.symm (seamEdgeChart false z))).range
      let L : Submodule ℝ VFour := (mfderiv SphereModel JFour S (Γ t)).range
      let p := originalPairCornerMap S g Γ Δ rev G.chart (seamTime rev t,0)
      let v : VFour := originalNativeCornerColumn G (seamTime rev t,0)
      let V := fderiv ℝ γ t (1 : ℝ)
      let m : VFour := mfderiv TubeModel JFour Φ (γ t,0) (Complex.I * V,0)
      let a := (((mfderiv JFour TubeModel Φ.symm p v).1) / V).im
      a ≠ 0 ∧ B.mkQ m ≠ 0 ∧ B.mkQ v = a • B.mkQ m ∧ B.mkQ m ∈ L.map B.mkQ) := Iff.rfl

end Poincare4D.ActualNativeWhitneyLowerOverlapQuotient
#print axioms Poincare4D.ActualNativeWhitneyLowerOverlapQuotient.nativeWhitneyLowerOverlapQuotient_literal
