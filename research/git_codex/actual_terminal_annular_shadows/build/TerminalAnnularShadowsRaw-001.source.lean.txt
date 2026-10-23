import TerminalAnnularShadowsTarget
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualTerminalAnnularShadows
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree
theorem exactRaw (h : terminalAnnularShadowsTarget) (T : LevelTree) (N : ℕ) :
    Nonempty (TerminalShadowFamily T N) := h T N
end Poincare4D.ActualTerminalAnnularShadows
