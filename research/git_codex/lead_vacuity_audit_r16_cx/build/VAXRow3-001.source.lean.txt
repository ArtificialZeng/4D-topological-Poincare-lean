import VAXPinned
import B4XNative

noncomputable section
set_option autoImplicit false

namespace Poincare4D.VAX
open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3
open Thm51Rows34 Thm51Rows34.R2
open Row4Design

/-- The frozen torus supplier already fails at the original positive unary stage. -/
theorem not_torusTransverseOnceTarget : ¬ torusTransverseOnceTarget := by
  intro h
  obtain ⟨E⟩ := h SmoothStageLead.unaryTree
  exact (B4X.row3Geometry_isEmpty_of_lowNonterminal _ (unary_low 2)).false E

/-- The Row 3 algebraic-dual supplier cannot supply its geometric input. -/
theorem not_row3AlgebraicDualTarget : ¬ row3AlgebraicDualTarget := by
  intro h
  obtain ⟨_,E,_⟩ := h SmoothStageLead.unaryTree (unary_low 2)
  exact (B4X.row3Geometry_isEmpty_of_lowNonterminal _ (unary_low 2)).false E

/-- A9 requires geometry on this same certified, pinned tower. -/
theorem not_a9Target : ¬ a9Target := by
  intro h
  let Q := SmoothStageLead.unaryTree
  obtain ⟨_,E,_,_,_⟩ := h Q (pinnedTower Q 2 (unary_low 2)) (pinnedTower_pin Q 2 (unary_low 2))
  exact (B4X.row3Geometry_isEmpty_of_lowNonterminal Q (unary_low 2)).false E

theorem movedCoresInput_isEmpty (Q : LevelTree) (hQ : LowNonterminal Q 2) :
    IsEmpty (Σ E : Row3Geometry Q, MovedCores E) :=
  ⟨fun x => (B4X.row3Geometry_isEmpty_of_lowNonterminal Q hQ).false x.1⟩

theorem whitneyDualInput_isEmpty (Q : LevelTree) (hQ : LowNonterminal Q 2)
    (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)) :
    IsEmpty (Σ E : Row3Geometry Q, Row3WhitneyDual R E) :=
  ⟨fun x => (B4X.row3Geometry_isEmpty_of_lowNonterminal Q hQ).false x.1⟩

theorem algebraicDualInput_isEmpty (Q : LevelTree) (hQ : LowNonterminal Q 2)
    (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)) :
    IsEmpty (Σ E : Row3Geometry Q, Row3AlgebraicDualOutput R E) :=
  ⟨fun x => (B4X.row3Geometry_isEmpty_of_lowNonterminal Q hQ).false x.1⟩

theorem vacuous_moves : lemma31MovesTarget := by
  intro Q hQ _ E
  exact (B4X.row3Geometry_isEmpty_of_lowNonterminal Q hQ).false E |>.elim

theorem vacuous_neighbourhood : towerNeighbourhoodTarget := by
  intro Q G _ E
  exact (B4X.row3Geometry_isEmpty_of_lowNonterminal Q (lowNonterminal G)).false E |>.elim

theorem vacuous_lemma31 : lemma31Target :=
  lemma31_of_parts vacuous_moves B4X.geometricDualNegligibleTarget_holds

theorem vacuous_terminalReduction : terminalReductionTarget := by
  intro h
  exact (not_torusTransverseOnceTarget h.2.2.2.1).elim

end Poincare4D.VAX
