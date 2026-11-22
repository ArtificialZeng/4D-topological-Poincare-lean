import R3CB4b
import R3CB4SupportedMove
import R3CB5Neighbourhood
import R3CB5CrossingTree

noncomputable section
set_option autoImplicit false
namespace Poincare4D.Row34R3
open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3 Thm51Rows34

/-- Use the proved Row 3 output on the literal pinned finite spine. -/
def suppliedRow3Output (Q : LevelTree) (hQ : LowNonterminal Q 2) :
    Row3Output (SpinesR3Assembly.finiteSpines Q 2) :=
  (R2.r2_row3OutputTarget_holds Q hQ).some

/-- The chosen A9 family uses the same output for its compression homotopy
and the subsequent algebraic pairing. -/
theorem movedCores_of_supplied_row3_and_whitney (hi : B4InitialConfigurationTarget)
    (hs : B4WeakWhitneyStepTarget) (Q : LevelTree) (hQ : LowNonterminal Q 2)
    (E : Row3Geometry Q) (hc : ∀ a, Nonempty (NormalCrossings (E.core_immersion a)))
    (W : Row3WhitneyDual (suppliedRow3Output Q hQ) E) :
    Nonempty (MovedCores E) :=
  lemma31MovesTarget_of_descent hi hs Q hQ _ E hc W.toOutput

theorem lemma31Target_of_descent (hi : B4InitialConfigurationTarget)
    (hs : B4WeakWhitneyStepTarget) : lemma31Target :=
  lemma31_of_parts (lemma31MovesTarget_of_descent hi hs) geometricDualNegligibleTarget_holds

/-- The B4 and B5 reductions are independent of the A9 cap target domains
and of every grafting hypothesis. -/
theorem theorem41Strong_of_B4B5 (hA9 : a9Target) (hi : B4InitialConfigurationTarget)
    (hs : B4WeakWhitneyStepTarget) (F : B5NeighbourhoodFamily)
    (hsm : B5NeighbourhoodSmoothTarget F) (hext : B5ExteriorCollarTarget F) :
    theorem41Strong :=
  theorem41Strong_of hA9 (lemma31Target_of_descent hi hs)
    (towerNeighbourhoodTarget_of_collar geometricDualNegligibleTarget_holds F hsm hext)

theorem B5.movedCrossingTree_low_iff {Q : LevelTree} {E : Row3Geometry Q}
    (M : MovedCores E) (hQ : LowNonterminal Q 2) :
    LowNonterminal (B5.movedCrossingTree M) 2 ↔ ∀ a : PortIndex Q 1, 0 < (M.crossings a).count := by
  constructor
  · intro h a
    have hp := h 2 le_rfl ((Q.children 1).symm a)
    rwa [B5.movedCrossingTree_count M a] at hp
  · intro h
    exact B5.crossingTree_low hQ (fun v => h (Q.children 1 v))

theorem B5.movedCrossingTree_pinned {Q : LevelTree} {E : Row3Geometry Q}
    (M : MovedCores E) (hQ : LowNonterminal Q 2) (hn : ∀ a : PortIndex Q 1, 0 < (M.crossings a).count) :
    Nonempty {G : GeometricTower (B5.movedCrossingTree M) 2 // BlockPin G} :=
  pinnedTower_nonempty _ _ ((B5.movedCrossingTree_low_iff M hQ).mpr hn)

end Poincare4D.Row34R3
