import SphereLocalInjectionTarget
import SphereMixedUniqueFiberTarget
import CompactFiniteProtectedTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSphereMixedProtectedNeighborhoods
open Set Function Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualExpandedSphereResidualLedger (expandedSphereHits)

/-- SAME actual selected sphere and expanded opposing disk. Native immersion,
complete mixed incidence and true physical separation supply protective rooms
for BOTH full sources, with no global sphere embedding assumption. -/
def sphereMixedProtectedTarget : Prop :=
  ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X] [Finite ι]
    (S : CellBoundary 3 → X), ContMDiff SphereModel JFour ∞ S →
    (∀ p, Injective (mfderiv SphereModel JFour S p)) →
    ∀ (g : ℂ → X), ContMDiff IPlane JFour ∞ g →
    ∀ (R : ℝ),
    (∀ y ∈ closedBall (0:ℂ) R, Injective (mfderiv IPlane JFour g y)) →
    (∀ y ∈ closedBall (0:ℂ) R, JFour.IsInteriorPoint (g y)) →
    ∀ (E : ι ≃ expandedSphereHits S g R),
    Injective (fun i => S (E i).val.1) →
    ∀ (O : ι → Set X), (∀ i, IsOpen (O i)) →
    (∀ i, S (E i).val.1 ∈ O i) →
    ∃ N : ι → Set X, (∀ i, IsOpen (N i)) ∧
      (∀ i, S (E i).val.1 ∈ N i) ∧ (∀ i, N i ⊆ O i) ∧
      Pairwise (fun i j => Disjoint (N i) (N j)) ∧
      InjOn S (S ⁻¹' (⋃ i, N i)) ∧
      InjOn g (closedBall (0:ℂ) R ∩ g ⁻¹' (⋃ i, N i))

end Poincare4D.ActualSphereMixedProtectedNeighborhoods
#print axioms Poincare4D.ActualSphereMixedProtectedNeighborhoods.sphereMixedProtectedTarget
