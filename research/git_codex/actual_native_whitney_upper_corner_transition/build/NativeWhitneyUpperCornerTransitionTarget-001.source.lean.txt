import NativeWhitneyOriginalCornerColumnTarget
import NativeWhitneySmoothInwardGermTarget
import RealLinearNormalForm

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyUpperCornerTransition
open WholeWhitneyCollar (Plane planeModel)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualSmoothMorseNormalProducts (E2)
open ActualNativeWhitneyCornerTubeInwardJet (CornerModel TubeModel middleTubeOverlap)
open ActualNativeWhitneyLensSeamCoordinates (seamTime seamScale)
open ActualNativeWhitneySmoothInwardGerm (nativeStripInwardField)
open ActualNativeWhitneyOriginalPairCollar
  (OriginalPairCornerData originalPairCornerAlpha originalPairCornerMap)
open ActualNativeWhitneyOriginalCornerColumn (originalNativeCornerColumn)
open MixedCornerFrame (quarterTurn)

/-- Signed normal comparison of the literal old upper-corner column in the
same disk tube and at the same physical point as the retained inward germ. -/
def nativeWhitneyUpperCornerTransitionTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (Γ : ℝ → CellBoundary 3) (Δ : ℝ → ℂ) (rev : Bool)
    (C : OriginalPairCornerData S g R Γ Δ rev)
    (Φ : PartialDiffeomorph TubeModel JFour (ℂ × ℂ) X ∞)
    (W : Set ℂ) (s : ℝ),
    let H := originalPairCornerMap S g Γ Δ rev C.chart
    let y := Δ (seamTime rev s)
    let p := H (0,s)
    let a := fderiv ℝ (originalPairCornerAlpha S Γ rev C.chart) 0 (1 : ℝ)
    s ∈ ball (0 : ℝ) C.radius → y ∈ ball (0 : ℂ) R →
    middleTubeOverlap (g '' closedBall (0 : ℂ) R) g W y Φ →
    Injective (mfderiv IPlane JFour g y) →
    let N := (ContinuousLinearMap.snd ℝ ℂ ℂ).comp (mfderiv JFour TubeModel Φ.symm p)
    let Q := mfderiv CornerModel JFour C.chart.symm (C.chart p)
    let j := (0 : E2 →L[ℝ] E2).prod (ContinuousLinearMap.id ℝ E2)
    let T := N.comp (Q.comp j)
    let v := originalNativeCornerColumn C (0,s)
    Bijective T ∧
    nativeStripInwardField Φ H true s = T a ∧
    N v = T (quarterTurn a) ∧
    ∃ A : ℂ ≃L[ℝ] ℂ,
      A 1 = T a ∧ A Complex.I = T (quarterTurn a) ∧
      ∀ (t : ℝ) (ν : ℂ), seamTime rev t = s → 0 < seamScale rev t →
        ν = (seamScale rev t)⁻¹ • nativeStripInwardField Φ H true s →
        ν ≠ 0 ∧
        (N v / ν).im =
          seamScale rev t * (LinearMap.det (A : ℂ →ₗ[ℝ] ℂ) / Complex.normSq (A 1)) ∧
        (0 < (N v / ν).im ↔ 0 < LinearMap.det (A : ℂ →ₗ[ℝ] ℂ)) ∧
        ((N v / ν).im < 0 ↔ LinearMap.det (A : ℂ →ₗ[ℝ] ℂ) < 0)

end Poincare4D.ActualNativeWhitneyUpperCornerTransition
#print axioms Poincare4D.ActualNativeWhitneyUpperCornerTransition.nativeWhitneyUpperCornerTransitionTarget
