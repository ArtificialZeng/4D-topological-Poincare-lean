import A9XObstruction
import A9XRepair
import A9XRootRim

noncomputable section
set_option autoImplicit false
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (PortIndex)

theorem linear_markedOneSided_nonempty :
    ∃ (R : Row3Output (SpinesR3Assembly.finiteSpines linearTree 2))
      (a : PortIndex linearTree 1),
      Nonempty (MarkedOneSidedCompression linearPinnedTower.smoothStage R a) := by
  obtain ⟨R,hR⟩ := pinnedOneSidedCompressionTarget_holds
    linearTree linearPinnedTower linearPinnedTower_pin
  obtain ⟨a⟩ := depthOnePort_nonempty linearTree (linearTree_lowNonterminal 2)
  exact ⟨R,a,hR a⟩

end Poincare4D.A9X
