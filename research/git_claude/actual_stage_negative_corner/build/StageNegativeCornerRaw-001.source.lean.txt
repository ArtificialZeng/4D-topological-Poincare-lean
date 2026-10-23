import StageNegativeCornerTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualStageNegativeCornerNext
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree

/-- Literal complete specification, conditional on a future producer. This is NOT a proof. -/
theorem exactRaw (h : stageNegativeCornerTarget) :
  ∀ (T : LevelTree) (N : ℕ),
    ActualFiniteStageMappingCylinder.positiveBoundary T N ∩
        ActualFiniteStageMappingCylinder.negativeFace T N =
      ActualCorrectedInfiniteCasson.stageRootMark T N ''
        FiniteCorrectedOuterMark.torusBoundary (T.kinkCount 0 (rootVertex T)) ∧
    ∀ a : FiniteKinkPorts.OuterTorus (T.kinkCount 0 (rootVertex T)),
      ActualCorrectedInfiniteCasson.stageRootMark T N a ∈ ActualFiniteStageMappingCylinder.positiveBoundary T N ↔
        ‖(a.2 : GlobalSelfPlumbing.Plane)‖ = GlobalSelfPlumbing.normalRadius := h

end Poincare4D.ActualStageNegativeCornerNext

#print axioms Poincare4D.ActualStageNegativeCornerNext.exactRaw
