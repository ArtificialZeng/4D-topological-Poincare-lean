import NativeWhitneyAnchoredArcAxesTarget
import NativeWhitneyMiddleHorizontalSignTarget
import NativeWhitneyLowerCornerTransitionTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyLowerSignTransport
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualSmoothMorseNormalProducts (E2)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualNativeStartData (sphereComplexCoordinates)
open ActualNativeWhitneyCornerTubeInwardJet (CornerModel TubeModel)
open ActualNativeWhitneyLensSeamCoordinates (seamTime)
open ActualNativeWhitneyOriginalPairCollar (OriginalPairCornerData originalPairCornerMap)
open ActualNativeWhitneyAnchoredArcAxes (AnchoredOriginalArcAxes)
open ActualNativeWhitneyMiddleArcData (nativeMiddleArcChartProperty)
open ActualNativeWhitneyMiddleHorizontalSign (middleHorizontalDerivative)

/-- Factor the actual lower overlap derivative into the same middle horizontal block
and the actual original sphere transition, in the normalized corner coordinates. -/
def nativeWhitneyLowerSignTransportTarget : Prop :=
  ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i : ι)
    (Γ : ℝ → CellBoundary 3) (Δ : ℝ → ℂ) (rev : Bool)
    (G : OriginalPairCornerData S g R Γ Δ rev)
    (e : PartialDiffeomorph SphereModel IPlane (CellBoundary 3) ℂ ∞)
    (Φ : PartialDiffeomorph TubeModel JFour (ℂ × ℂ) X ∞)
    (W : Set ℂ) (U : Set X) (ρ l u t : ℝ),
    ContMDiff SphereModel JFour ∞ S →
    e.source = {Γ 0}ᶜ → Injective Γ →
    Ioo l u ⊆ Ioo (0 : ℝ) 1 → t ∈ Ioo l u →
    AnchoredOriginalArcAxes S g R E i G →
    nativeMiddleArcChartProperty Φ W U (range S) ρ l u (S ∘ e.symm) (e ∘ Γ) (S ∘ Γ) →
    let s := seamTime rev t
    s ∈ ball (0 : ℝ) G.radius →
    let p := originalPairCornerMap S g Γ Δ rev G.chart (s,0)
    let q := Γ t
    let x := (E i).val.1
    let κ := DifferentialGeometry.PartialDiffeomorph.extChartAt SphereModel ∞ x
    let B := mfderiv JFour TubeModel Φ.symm p
    let Q := mfderiv CornerModel JFour G.chart.symm (G.chart p)
    let D := middleHorizontalDerivative Φ (S ∘ e.symm) (e q)
    let T : ℂ →L[ℝ] ℂ :=
      ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp
        (B.comp (Q.comp ((0 : E2 →L[ℝ] E2).prod (ContinuousLinearMap.id ℝ E2))))).comp
        sphereComplexCoordinates.symm.toContinuousLinearMap
    p = S q ∧ p ∈ G.chart.source ∧ p ∈ Φ.target ∧ q ∈ κ.source ∧ q ∈ e.source ∧
    ∃ K : E2 ≃L[ℝ] E2,
      K.toContinuousLinearMap = mfderiv 𝓘(ℝ,E2) SphereModel κ.symm (κ q) ∧
      let L : ℂ →L[ℝ] ℂ := (mfderiv SphereModel IPlane e q).comp
        (K.toContinuousLinearMap.comp sphereComplexCoordinates.symm.toContinuousLinearMap)
      (∀ w : E2, B (Q (0,w)) = (D (mfderiv SphereModel IPlane e q (K w)),0)) ∧
      T = D.comp L ∧
      LinearMap.det T.toLinearMap = LinearMap.det D.toLinearMap * LinearMap.det L.toLinearMap

end Poincare4D.ActualNativeWhitneyLowerSignTransport
#print axioms Poincare4D.ActualNativeWhitneyLowerSignTransport.nativeWhitneyLowerSignTransportTarget
