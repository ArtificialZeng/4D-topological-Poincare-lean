import SphereMixedProtectedTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSphereMixedProtectedNeighborhoods
open Set Function Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualExpandedSphereResidualLedger (expandedSphereHits)

def sphereMixedProtectedLiteralTarget : Prop :=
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

theorem sphereMixedProtected_exact : sphereMixedProtectedTarget ↔ sphereMixedProtectedLiteralTarget := Iff.rfl

end Poincare4D.ActualSphereMixedProtectedNeighborhoods
#print axioms Poincare4D.ActualSphereMixedProtectedNeighborhoods.sphereMixedProtected_exact
