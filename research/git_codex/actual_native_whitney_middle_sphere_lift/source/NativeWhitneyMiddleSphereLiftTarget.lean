import NativeWhitneyEdgeNormalColumnsTarget
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyMiddleSphereLift
open WholeWhitneyCollar (Plane planeModel)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualNativeWhitneyCornerTubeInwardJet (TubeModel)
open ActualNativeWhitneyCompleteEdgeStrip (edgeBand EdgeRegularOn)
open ActualNativeWhitneyMiddleArcData (nativeMiddleArcChartProperty)

/-- The actual sphere-side lower vector is tangent to the sphere, and its
class is nonzero in the normal quotient of the same central Whitney strip. -/
def nativeWhitneyMiddleSphereLiftTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (Γ : ℝ → CellBoundary 3)
    (e : PartialDiffeomorph SphereModel IPlane (CellBoundary 3) ℂ ∞)
    (Φ : PartialDiffeomorph TubeModel JFour (ℂ × ℂ) X ∞)
    (W : Set ℂ) (U : Set X) (ρ l u : ℝ)
    (P : Plane → X) (ν : ℝ → ℂ) (s t a b r : ℝ),
    ContMDiff SphereModel JFour ∞ S → (∀ z, Injective (mfderiv SphereModel JFour S z)) →
    e.source = {Γ 0}ᶜ → Injective Γ → Ioo l u ⊆ Ioo (0 : ℝ) 1 →
    0 < r → Ioo a b ⊆ Ioo s t → Ioo a b ⊆ Ioo l u →
    let d := S ∘ e.symm
    let γ := e ∘ Γ
    let A := S ∘ Γ
    nativeMiddleArcChartProperty Φ W U (range S) ρ l u d γ A →
    EdgeRegularOn P A s t r →
    (∀ p ∈ edgeBand a b r, P p ∈ Φ.target) →
    (∀ k ∈ Ioo a b, ν k ≠ 0) →
    (∀ k ∈ Ioo a b, Φ.symm (P (k,0)) = (γ k,0) ∧
      (fderiv ℝ (fun p : Plane => Φ.symm (P p)) (k,0) (0,1)).2 = ν k) →
    let w : ∀ k : ℝ, TangentSpace JFour (P (k,0)) := fun k =>
      mfderiv TubeModel JFour Φ (γ k,0) (Complex.I * fderiv ℝ γ k (1 : ℝ),0)
    ContinuousOn (fun k : ℝ => (⟨P (k,0),w k⟩ : TangentBundle JFour X)) (Ioo a b) ∧
    ∀ k ∈ Ioo a b,
      let D := mfderiv planeModel JFour P (k,0)
      let L := (mfderiv SphereModel JFour S (Γ k)).range
      let V := fderiv ℝ γ k (1 : ℝ)
      D (1,0) = mfderiv TubeModel JFour Φ (γ k,0) (V,0) ∧
      mfderiv JFour TubeModel Φ.symm (P (k,0)) (w k) = (Complex.I * V,0) ∧
      w k ∈ L ∧ D.range ⊓ L = ℝ ∙ (D (1,0)) ∧
      Module.finrank ℝ (L.map D.range.mkQ) = 1 ∧
      (Submodule.Quotient.mk (w k) : TangentSpace JFour (P (k,0)) ⧸ D.range) ≠ 0

end Poincare4D.ActualNativeWhitneyMiddleSphereLift
#print axioms Poincare4D.ActualNativeWhitneyMiddleSphereLift.nativeWhitneyMiddleSphereLiftTarget
