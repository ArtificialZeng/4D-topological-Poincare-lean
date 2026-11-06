import NativeWhitneyLowerSignTransportTarget
import NativeWhitneySphereChartSignTarget

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyLowerOverlapCoefficient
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
open ActualNativeWhitneyOriginalCornerColumn (originalNativeCornerColumn)
open ActualNativeWhitneySphereChartSign (sphereChartOutwardSign)

/-- The lower prescribed normal coefficient on the very same physical overlap.
Its sign includes the actual endpoint reversal and both actual sphere chart signs. -/
def nativeWhitneyLowerOverlapCoefficientTarget : Prop :=
  ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i : ι)
    (Γ : ℝ → CellBoundary 3) (Δ : ℝ → ℂ) (rev : Bool)
    (G : OriginalPairCornerData S g R Γ Δ rev)
    (e : PartialDiffeomorph SphereModel IPlane (CellBoundary 3) ℂ ∞)
    (Φ : PartialDiffeomorph TubeModel JFour (ℂ × ℂ) X ∞)
    (W : Set ℂ) (U : Set X) (ρ l u t : ℝ),
    ContMDiff SphereModel JFour ∞ S → (∀ q, Injective (mfderiv SphereModel JFour S q)) →
    e.source = {Γ 0}ᶜ → Injective Γ → Ioo l u ⊆ Ioo (0 : ℝ) 1 → t ∈ Ioo l u →
    AnchoredOriginalArcAxes S g R E i G →
    nativeMiddleArcChartProperty Φ W U (range S) ρ l u (S ∘ e.symm) (e ∘ Γ) (S ∘ Γ) →
    let s := seamTime rev t
    s ∈ ball (0 : ℝ) G.radius →
    let p := originalPairCornerMap S g Γ Δ rev G.chart (s,0)
    let q := Γ t
    let κ := (DifferentialGeometry.PartialDiffeomorph.extChartAt SphereModel ∞ (E i).val.1).trans
      sphereComplexCoordinates.toDiffeomorph.toPartialDiffeomorph
    let B := mfderiv JFour TubeModel Φ.symm p
    let D := middleHorizontalDerivative Φ (S ∘ e.symm) (e q)
    let v := originalNativeCornerColumn G (s,0)
    let V := fderiv ℝ (e ∘ Γ) t (1 : ℝ)
    let ε : ℤ := if rev then -1 else 1
    let a := ((B v).1 / V).im
    p = S q ∧ a ≠ 0 ∧
    ((SignType.sign a : SignType) : ℤ) =
      ε * ((SignType.sign (LinearMap.det D.toLinearMap) : SignType) : ℤ) *
        sphereChartOutwardSign e q * sphereChartOutwardSign κ q

end Poincare4D.ActualNativeWhitneyLowerOverlapCoefficient
#print axioms Poincare4D.ActualNativeWhitneyLowerOverlapCoefficient.nativeWhitneyLowerOverlapCoefficientTarget
