import SphereProtectedWindowsTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSelectedSphereRelativeSelfCleaning
open Set Function Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (IPlane)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualExpandedSphereResidualLedger (expandedSphereHits)

/-- Actual planar working disk and compact avoidance window from the same
finite mixed ledger, with both directions of the pole localization. -/
def spherePlaneControlWindowsTarget : Prop :=
  ∀ (X ι : Type) [TopologicalSpace X] [T2Space X] [Finite ι]
    (S : CellBoundary 3 → X), Continuous S →
    ∀ (g : ℂ → X), Continuous g → ∀ (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R),
    Injective (fun i => S (E i).val.1) → ∀ (iUnit : ι)
    (N : Set X), IsOpen N → InjOn S (S ⁻¹' N) →
    (∀ i, S (E i).val.1 ∈ N) →
    ∀ e : PartialDiffeomorph SphereModel IPlane (CellBoundary 3) ℂ ∞,
    e.source = {(E iUnit).val.1}ᶜ → e.target = univ →
    let d : ℂ → X := S ∘ e.symm
    ∃ V K P : Set (CellBoundary 3), IsOpen V ∧ IsCompact K ∧ IsCompact P ∧
      (∀ i, (E i).val.1 ∈ V) ∧ closure V = K ∧ V ⊆ K ∧ K ⊆ S ⁻¹' N ∧
      (E iUnit).val.1 ∈ interior P ∧ P ⊆ V ∧
      (∀ x ∈ K, ∀ y, S x = S y → x = y) ∧ Disjoint (S '' Vᶜ) (S '' P) ∧
    ∃ (rho : ℝ) (U B : Set ℂ), 0 < rho ∧ IsOpen U ∧
      U = ball 0 rho \ (e.symm ⁻¹' K) ∧ U ⊆ ball 0 rho ∧
      Disjoint U (e.symm ⁻¹' K) ∧ InjOn d (closedBall 0 rho \ U) ∧
      B = e '' Vᶜ ∧ IsCompact B ∧ U ⊆ B ∧ B ⊆ ball 0 rho ∧
      Disjoint (d '' B) (g '' closedBall 0 R) ∧ Disjoint (d '' B) (S '' P) ∧
      IsOpen ((g '' closedBall 0 R) ∪ (S '' P))ᶜ ∧
      MapsTo d B (((g '' closedBall 0 R) ∪ (S '' P))ᶜ) ∧
      (∀ z : ℂ, z ∉ ball 0 rho → e.symm z ∈ P) ∧
      (∀ p : CellBoundary 3, p ∉ P → p ∈ e.source ∧ e p ∈ closedBall 0 rho)

end Poincare4D.ActualSelectedSphereRelativeSelfCleaning
#print axioms Poincare4D.ActualSelectedSphereRelativeSelfCleaning.spherePlaneControlWindowsTarget
