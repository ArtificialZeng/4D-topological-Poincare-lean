import R3CB4PositiveDescent

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
open Set
namespace Poincare4D.Row34R3.B4Model
open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open Thm51Rows34

private abbrev twoKinkTop : LevelTree :=
  B5.crossingTree SmoothStageLead.unaryTree (fun _ => 2) (fun _ i => decide (i = 1))

/-- Start at the single two-kink block of the signed model. Its two children
give two actual ports in the next depth. -/
def twoPortTree : LevelTree where
  width d := twoKinkTop.width (d+2)
  width_zero := rfl
  kinkCount d := twoKinkTop.kinkCount (d+2)
  sign d := twoKinkTop.sign (d+2)
  children d := twoKinkTop.children (d+2)

def leftPort : PortIndex twoPortTree 1 := ⟨(0 : Fin 2),(0 : Fin 1)⟩
def rightPort : PortIndex twoPortTree 1 := ⟨(1 : Fin 2),(0 : Fin 1)⟩

theorem twoPort_low : LowNonterminal twoPortTree 2 := by
  intro d hd v
  interval_cases d
  · exact Nat.zero_lt_succ 1
  · exact Nat.zero_lt_one
  · exact Nat.zero_lt_one

/-- Exercise the exact inter-port separation with both images occupied. -/
theorem occupied_two_port_separation :
    (extendedCoreSet twoPortTree leftPort).Nonempty ∧
      (extendedCoreSet twoPortTree rightPort).Nonempty ∧
      Disjoint (extendedCoreSet twoPortTree leftPort) (extendedCoreSet twoPortTree rightPort) := by
  have h : leftPort ≠ rightPort := by
    intro h
    have he := congrArg (fun a : PortIndex twoPortTree 1 => a.1.val) h
    change 0 = 1 at he
    omega
  exact ⟨extendedCoreSet_nonempty _ _,extendedCoreSet_nonempty _ _,extendedCoreSet_pairwiseDisjoint _ h⟩

end Poincare4D.Row34R3.B4Model
