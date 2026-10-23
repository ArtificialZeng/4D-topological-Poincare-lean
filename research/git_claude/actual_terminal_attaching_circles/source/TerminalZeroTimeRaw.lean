import TerminalZeroTimeTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualTerminalZeroTimeNext
open Set Topology Function
open DifferentialGeometry.Topology (loopCircle)
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree
open ActualCorrectedInfiniteCasson ActualFiniteStageMappingCylinder

/-- Literal complete specification, conditional on a future producer. This is NOT a proof. -/
theorem exactRaw (h : terminalZeroTimeCollisionTarget) :
  ∀ (T : LevelTree) (N : ℕ) (v : Vertex T N) (k : Fin (T.kinkCount N v)),
    T.sign N v k = true →
    ∀ γ : C(loopCircle, PositiveBoundary T N),
      (∀ z, (γ z).val = stageBlock T N N le_rfl v (ExplicitFiniteGeneratorTubes.coreCircle (T.sign N v) k z)) →
      ((1/8 : ℝ) : loopCircle) ≠ ((1/4 : ℝ) : loopCircle) ∧
      ActualFiniteStageRays.actualProjection T N (γ ((1/8 : ℝ) : loopCircle)) =
        ActualFiniteStageRays.actualProjection T N (γ ((1/4 : ℝ) : loopCircle)) ∧
      ¬ Injective (fun z => ActualFiniteStageRays.actualProjection T N (γ z)) := h

end Poincare4D.ActualTerminalZeroTimeNext

#print axioms Poincare4D.ActualTerminalZeroTimeNext.exactRaw
