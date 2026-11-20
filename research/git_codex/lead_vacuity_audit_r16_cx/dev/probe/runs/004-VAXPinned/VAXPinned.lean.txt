import SmoothStageSanity
import PlacementSuppliersR3
import Nov18SmoothStageClosed
import R4DAssembly

noncomputable section
set_option autoImplicit false

namespace Poincare4D.VAX
open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3
open Thm51Rows34 Thm51Rows34.R2
open Row4Design

/-- The literal corrected finite stage with its verified rounded atlas and official block spines. -/
def pinnedTower (Q : LevelTree) (m : ℕ) (h : LowNonterminal Q m) : GeometricTower Q m where
  nonterminal d v := h d (Nat.lt_succ_iff.mp d.isLt) v
  calibration := correctedCalibration
  spines := SpinesR3Assembly.finiteSpines Q m
  smoothStage := (ParentCollarLead.smoothStageTarget_holds_nov18 Q m).some

theorem pinnedTower_pin (Q : LevelTree) (m : ℕ) (h : LowNonterminal Q m) :
    BlockPin (pinnedTower Q m h) := by
  intro d v
  exact SpinesR3Assembly.finiteSpines_block Q m d v

theorem pinnedTower_nonempty (Q : LevelTree) (m : ℕ) (h : LowNonterminal Q m) :
    Nonempty {G : GeometricTower Q m // BlockPin G} :=
  ⟨⟨pinnedTower Q m h, pinnedTower_pin Q m h⟩⟩

theorem unary_low (m : ℕ) : LowNonterminal SmoothStageLead.unaryTree m := by
  intro d _ v
  exact Nat.zero_lt_one

end Poincare4D.VAX
