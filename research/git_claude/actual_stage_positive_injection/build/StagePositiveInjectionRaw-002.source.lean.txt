import StagePositiveInjectionTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualStagePositiveInjectionNext
open Set Topology
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree

/-- Literal complete specification, conditional on a future producer. This is NOT a proof. -/
theorem exactRaw (h : stagePositiveInjectionTarget) :
  ∀ (T : LevelTree) (N : ℕ),
    Set.InjOn (Poincare4D.ActualFiniteStageRays.actualRay T N)
      {p : Poincare4D.ActualFiniteStageMappingCylinder.PositiveBoundary T N × unitInterval | p.2 ≠ 0} := h

end Poincare4D.ActualStagePositiveInjectionNext

#print axioms Poincare4D.ActualStagePositiveInjectionNext.exactRaw
