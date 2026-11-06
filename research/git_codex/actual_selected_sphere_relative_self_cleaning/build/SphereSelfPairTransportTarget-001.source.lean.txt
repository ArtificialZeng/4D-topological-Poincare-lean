import SelectedSphereSelfTarget

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualSelectedSphereRelativeSelfCleaning
open Set Function
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualImmersionSelfPairs (NativeSelfTransverse selfPairs)

/-- The spherical derivative condition and the full spherical self-pair set
are transported from the planar result once every actual pair is localized. -/
def sphereSelfPairTransportTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (Snew : CellBoundary 3 → X), ContMDiff SphereModel JFour ∞ Snew →
    ∀ (pole : CellBoundary 3) (e : PartialDiffeomorph SphereModel IPlane (CellBoundary 3) ℂ ∞),
    e.source = {pole}ᶜ → e.target = univ →
    ∀ (β : ℂ → X), Snew ∘ e.symm = β →
    ∀ (K : Set ℂ), NativeSelfTransverse β K → (selfPairs β K).Finite →
    (∀ p q : CellBoundary 3, p ≠ q → Snew p = Snew q →
      p ∈ e.source ∧ q ∈ e.source ∧ e p ∈ K ∧ e q ∈ K) →
    NativeSphereSelfTransverse Snew ∧
    ({pq : CellBoundary 3 × CellBoundary 3 |
      pq.1 ≠ pq.2 ∧ Snew pq.1 = Snew pq.2}).Finite

end Poincare4D.ActualSelectedSphereRelativeSelfCleaning
#print axioms Poincare4D.ActualSelectedSphereRelativeSelfCleaning.sphereSelfPairTransportTarget
