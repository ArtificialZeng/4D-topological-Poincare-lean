import NativeWhitneyOriginalCornerColumnTarget
import NativeWhitneyMiddleArcDataTarget
import RealLinearNormalForm

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyLowerCornerTransition
open WholeWhitneyCollar (Plane planeModel)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualSmoothMorseNormalProducts (E2)
open ActualNativeWhitneyCornerTubeInwardJet (CornerModel TubeModel)
open ActualNativeWhitneyLensSeamCoordinates (seamTime)
open ActualNativeWhitneyMiddleArcData (nativeMiddleArcChartProperty)
open ActualNativeWhitneyOriginalPairCollar
  (OriginalPairCornerData originalPairCornerAlpha originalPairCornerMap)
open ActualNativeWhitneyOriginalCornerColumn (originalNativeCornerColumn)
open MixedCornerFrame (quarterTurn)

/-- Actual lower corner-to-middle coordinate comparison on the same
original sphere arc, with the literal corner parameter sign retained. -/
def nativeWhitneyLowerCornerTransitionTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (Γ : ℝ → CellBoundary 3) (Δ : ℝ → ℂ) (rev : Bool)
    (G : OriginalPairCornerData S g R Γ Δ rev)
    (e : PartialDiffeomorph SphereModel IPlane (CellBoundary 3) ℂ ∞)
    (Φ : PartialDiffeomorph TubeModel JFour (ℂ × ℂ) X ∞)
    (W : Set ℂ) (U : Set X) (ρ l u t : ℝ),
    ContMDiff SphereModel JFour ∞ S → (∀ x, Injective (mfderiv SphereModel JFour S x)) →
    e.source = {Γ 0}ᶜ → Injective Γ → Ioo l u ⊆ Ioo (0 : ℝ) 1 → t ∈ Ioo l u →
    let γ := e ∘ Γ
    nativeMiddleArcChartProperty Φ W U (range S) ρ l u (S ∘ e.symm) γ (S ∘ Γ) →
    let s := seamTime rev t
    s ∈ ball (0 : ℝ) G.radius →
    let H := originalPairCornerMap S g Γ Δ rev G.chart
    let p := H (s,0)
    let L := (mfderiv SphereModel JFour S (Γ t)).range
    let C := mfderiv JFour CornerModel G.chart p
    let Q := mfderiv CornerModel JFour G.chart.symm (G.chart p)
    let B := mfderiv JFour TubeModel Φ.symm p
    let N := (ContinuousLinearMap.fst ℝ ℂ ℂ).comp B
    let j := (0 : E2 →L[ℝ] E2).prod (ContinuousLinearMap.id ℝ E2)
    let T := N.comp (Q.comp j)
    let a := fderiv ℝ (originalPairCornerAlpha S Γ rev G.chart) s (1 : ℝ)
    let V := fderiv ℝ γ t (1 : ℝ)
    let ε : ℝ := if rev then -1 else 1
    let v := originalNativeCornerColumn G (s,0)
    let m := mfderiv TubeModel JFour Φ (γ t,0) (Complex.I * V,0)
    p = S (Γ t) ∧ p = Φ (γ t,0) ∧ p ∈ G.chart.source ∧ p ∈ Φ.target ∧
    (∀ w : TangentSpace JFour p, (C w).1 = 0 ↔ w ∈ L) ∧
    (∀ w : TangentSpace JFour p, (B w).2 = 0 ↔ w ∈ L) ∧
    (∀ w : E2, Q (0,w) ∈ L) ∧
    Bijective T ∧ T a = ε • V ∧ N v = T (quarterTurn a) ∧ B m = (Complex.I * V,0) ∧
    ∃ A : ℂ ≃L[ℝ] ℂ,
      A 1 = T a ∧ A Complex.I = T (quarterTurn a) ∧
      (N v / V).im = ε * (LinearMap.det (A : ℂ →ₗ[ℝ] ℂ) / Complex.normSq (A 1)) ∧
      (0 < (N v / V).im ↔ 0 < ε * LinearMap.det (A : ℂ →ₗ[ℝ] ℂ)) ∧
      ((N v / V).im < 0 ↔ ε * LinearMap.det (A : ℂ →ₗ[ℝ] ℂ) < 0)

end Poincare4D.ActualNativeWhitneyLowerCornerTransition
#print axioms Poincare4D.ActualNativeWhitneyLowerCornerTransition.nativeWhitneyLowerCornerTransitionTarget
