import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Topology.Connected.PathConnected

/-!
# (d2) Path-connectedness transfers along a homotopy equivalence (Mathlib level)

Row 4 design (`claude-q/research/git_claude/lead_row4_design/PROOF_DAG.md` §3, item d2).
-/

set_option autoImplicit false
open scoped ContinuousMap

namespace Poincare4D.HomotopyEquivTools

theorem pathConnectedSpace_of_homotopyEquiv {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace X] (e : X ≃ₕ Y) : PathConnectedSpace Y := by
  obtain ⟨x0⟩ : Nonempty X := inferInstance
  have back : ∀ y : Y, Joined (e.toFun (e.invFun y)) y := by
    intro y
    exact ⟨{ toFun := fun t => e.right_inv.some (t, y)
             continuous_toFun := e.right_inv.some.continuous.comp (by fun_prop)
             source' := e.right_inv.some.apply_zero y
             target' := e.right_inv.some.apply_one y }⟩
  refine PathConnectedSpace.mk ⟨e.toFun x0⟩ (fun y y' => ?_)
  have hx : Joined (e.invFun y) (e.invFun y') := PathConnectedSpace.joined _ _
  exact ((back y).symm.trans (hx.map e.toFun.continuous)).trans (back y')

#print axioms pathConnectedSpace_of_homotopyEquiv

end Poincare4D.HomotopyEquivTools
