import FullDiskFreeFamilyCore
import NativeSpherePunctureCore
import Mathlib.Topology.LocalAtTarget

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneySphereMiddleTube
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualOriginalResidualNormalTubes (FullDiskNormalFamily SubcoreTube)

/-- An actual embedded tube in the selected sphere room, with incidence against the whole original sphere. -/
def nativeWhitneySphereMiddleTubeTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (Γ : ℝ → CellBoundary 3) (δ : ℝ) (U : Set X),
    0 < δ → δ < 1/2 →
    ContMDiff SphereModel JFour ∞ S → Continuous Γ → Injective Γ →
    (∀ z, Injective (mfderiv SphereModel JFour S z)) →
    (∀ z, JFour.IsInteriorPoint (S z)) →
    IsOpen U → (S ∘ Γ) '' Icc δ (1-δ) ⊆ U →
    IsClosedEmbedding (U.restrictPreimage S) →
    ∃ e : PartialDiffeomorph SphereModel IPlane (CellBoundary 3) ℂ ∞,
      e.source = {Γ 0}ᶜ ∧ e.target = univ ∧
      ContMDiff IPlane SphereModel ∞ e.symm ∧
      (∀ z : ℂ, Injective (mfderiv IPlane SphereModel e.symm z)) ∧
      let d := S ∘ e.symm
      let K := (e ∘ Γ) '' Icc δ (1-δ)
      ContMDiff IPlane JFour ∞ d ∧ IsCompact K ∧
      (∀ t ∈ Icc δ (1-δ), Γ t ∈ e.source ∧ e.symm (e (Γ t)) = Γ t ∧
        d (e (Γ t)) = S (Γ t)) ∧ d '' K ⊆ U ∧ InjOn d K ∧
      ∃ (M : ℝ) (F : FullDiskNormalFamily d (closedBall (0:ℂ) M)) (D : SubcoreTube F K U)
        (W : Set ℂ) (ρ : ℝ),
        0 < M ∧ IsOpen W ∧ K ⊆ W ∧ W ⊆ D.base ∩ ball (0:ℂ) M ∧
        0 < ρ ∧ ρ < D.radius ∧
        ContMDiffOn (IPlane.prod IPlane) JFour ∞ F.H (W ×ˢ ball (0:ℂ) ρ) ∧
        IsOpenEmbedding (fun p : W ×ˢ ball (0:ℂ) ρ => F.H p.val) ∧
        MapsTo F.H (W ×ˢ ball (0:ℂ) ρ) U ∧
        (∀ z ∈ W, F.H (z,0) = S (e.symm z)) ∧
        (∀ t ∈ Icc δ (1-δ),
          (e (Γ t),0) ∈ W ×ˢ ball (0:ℂ) ρ ∧ F.H (e (Γ t),0) = S (Γ t)) ∧
        ∀ p ∈ W ×ˢ ball (0:ℂ) ρ, F.H p ∈ range S ↔ p.2 = 0

end Poincare4D.ActualNativeWhitneySphereMiddleTube
#print axioms Poincare4D.ActualNativeWhitneySphereMiddleTube.nativeWhitneySphereMiddleTubeTarget
