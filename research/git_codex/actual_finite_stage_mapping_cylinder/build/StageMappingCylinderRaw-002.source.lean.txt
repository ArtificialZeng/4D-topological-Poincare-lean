import StageMappingCylinderTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualFiniteStageMappingCylinder
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree

/-- Exact original quantified consumer. This has an explicit open proof input. -/
theorem exactRaw (h : finiteStageMappingCylinderTarget) (T : LevelTree) (N : ℕ) :
    Nonempty (StageMappingCylinderPresentation T N) := h T N

end Poincare4D.ActualFiniteStageMappingCylinder
