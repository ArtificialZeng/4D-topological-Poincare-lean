import NativeWhitneyCompleteEdgeStripTarget
import NativeWhitneyMiddleArcDataTarget
import NativeWhitneyMiddleQuotientLineTarget

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyEdgeNormalColumns
open WholeWhitneyCollar (Plane planeModel)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualNativeWhitneyCornerTubeInwardJet (TubeModel)
open ActualNativeWhitneyCompleteEdgeStrip (edgeBand EdgeRegularOn)
open ActualNativeWhitneyMiddleArcData (nativeMiddleArcChartProperty)

/-- Convert the central band's exact real read into the native normal columns
and quotient geometry of the very same physical chart and edge. -/
def nativeWhitneyEdgeNormalColumnsTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (Φ : PartialDiffeomorph TubeModel JFour (ℂ × ℂ) X ∞)
    (W : Set ℂ) (U sheet : Set X) (ρ l u : ℝ)
    (d : ℂ → X) (γ : ℝ → ℂ) (A : ℝ → X)
    (F : Plane → X) (ν : ℝ → ℂ) (s t a b r : ℝ),
    0 < r → Ioo a b ⊆ Ioo s t → Ioo a b ⊆ Ioo l u →
    nativeMiddleArcChartProperty Φ W U sheet ρ l u d γ A →
    EdgeRegularOn F A s t r →
    (∀ p ∈ edgeBand a b r, F p ∈ Φ.target) →
    (∀ k ∈ Ioo a b, Injective (mfderiv IPlane JFour d (γ k))) →
    (∀ k ∈ Ioo a b, ν k ≠ 0) →
    (∀ k ∈ Ioo a b, Φ.symm (F (k,0)) = (γ k,0) ∧
      (fderiv ℝ (fun p : Plane => Φ.symm (F p)) (k,0) (0,1)).2 = ν k) →
    ∀ k ∈ Ioo a b,
      let D := mfderiv planeModel JFour F (k,0)
      let N := (ContinuousLinearMap.snd ℝ ℂ ℂ).comp (mfderiv JFour TubeModel Φ.symm (F (k,0)))
      let L := (mfderiv IPlane JFour d (γ k)).range
      let v := mfderiv TubeModel JFour Φ (γ k,0) (0,Complex.I * ν k)
      N (D (1,0)) = 0 ∧ N (D (0,1)) = ν k ∧
      D.range ⊓ L = ℝ ∙ (D (1,0)) ∧ Module.finrank ℝ (L.map D.range.mkQ) = 1 ∧
      N v = Complex.I * ν k ∧
      (Submodule.Quotient.mk v : TangentSpace JFour (F (k,0)) ⧸ D.range) ≠ 0

end Poincare4D.ActualNativeWhitneyEdgeNormalColumns
#print axioms Poincare4D.ActualNativeWhitneyEdgeNormalColumns.nativeWhitneyEdgeNormalColumnsTarget
