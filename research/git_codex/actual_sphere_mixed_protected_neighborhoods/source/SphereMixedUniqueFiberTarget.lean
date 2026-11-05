import OriginalGroupLabelMain

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSphereMixedProtectedNeighborhoods
open Set Function Metric
open DifferentialGeometry.Topology (CellBoundary)
open ActualExpandedSphereResidualLedger (expandedSphereHits)

/-- The already-proved complete physical incidence ledger forces unique
fibres on BOTH FULL sources. This does not assert global sheet injectivity. -/
def sphereMixedUniqueFiberTarget : Prop :=
  ∀ (X ι : Type) (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R),
    Injective (fun i => S (E i).val.1) →
    ∀ i,
      (∀ p : CellBoundary 3, S p = S (E i).val.1 → p = (E i).val.1) ∧
      (∀ y : closedBall (0:ℂ) R,
        g (y:ℂ) = g ((E i).val.2:ℂ) → y = (E i).val.2)

end Poincare4D.ActualSphereMixedProtectedNeighborhoods
#print axioms Poincare4D.ActualSphereMixedProtectedNeighborhoods.sphereMixedUniqueFiberTarget
