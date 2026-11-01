import UnitGClearMixed

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualUnitCapGClearMixedTransfer
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualUnitBoundaryPolarRoom ActualUnitCapIntegerInsertion
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

theorem actual_unit_g_clear_room : unitGClearRoomTarget (X := X) :=
  unitGClearRoomTarget_holds

theorem actual_unit_g_clear_mixed_transfer : unitGClearMixedTransferTarget (X := X) :=
  unitGClearMixedTransferTarget_holds

/-- Literal expanded SAME-L consumer, with both original source parameters. -/
theorem unit_g_clear_mixed_literal :
    ∀ (cap g : ℂ → X) (C : Set ℂ)
      (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
      (theta0 : Circle) (beta : ℂ) (a : ℝ) (O : Set X)
      (E : PolarRoom cap c theta0 beta a O) (m : ℤ) (caller : ℝ)
      (L : UnitCapIntegerInsertionData E m caller),
      Disjoint O (g '' C) →
        (∀ x∈closedBall (0 : ℂ) 1,∀ y∈C,
          L.capNew x=g y ↔ cap x=g y) ∧
        (∀ x∈closedBall (0 : ℂ) 1,
          (cap x∈g '' C ∨ L.capNew x∈g '' C) → L.capNew=ᶠ[𝓝 x] cap) :=
  actual_unit_g_clear_mixed_transfer
end Poincare4D.ActualUnitCapGClearMixedTransfer
#print axioms Poincare4D.ActualUnitCapGClearMixedTransfer.actual_unit_g_clear_room
#print axioms Poincare4D.ActualUnitCapGClearMixedTransfer.actual_unit_g_clear_mixed_transfer
