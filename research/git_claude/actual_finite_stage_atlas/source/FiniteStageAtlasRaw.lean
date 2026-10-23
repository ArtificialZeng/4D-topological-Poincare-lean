import FiniteStageAtlasTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualFiniteStageAtlasNext
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree

/-- Literal complete FINAL specification, conditional on a future producer. This is NOT a proof. -/
theorem exactRaw (h : finiteStageAtlasTarget) :
  ∀ (T : LevelTree) (N : ℕ) (x : ActualCorrectedInfiniteCasson.Stage T N),
    ∃ e : OpenPartialHomeomorph (ActualCorrectedInfiniteCasson.Stage T N) (EuclideanHalfSpace 4),
      x ∈ e.source ∧
      HalfSpaceBoundaryRestriction.Compatible e (ActualStageRetainedBoundary.retainedStageBoundary T N) := h

/-- Literal interim CONDITIONAL specification: root's exact frozen star target in, the final atlas out. -/
theorem exactConditionalRaw (h : finiteStageAssemblyTarget) :
    ActualStageStarNeighborhood.starNeighborhoodTarget →
    ∀ (T : LevelTree) (N : ℕ) (x : ActualCorrectedInfiniteCasson.Stage T N),
      ∃ e : OpenPartialHomeomorph (ActualCorrectedInfiniteCasson.Stage T N) (EuclideanHalfSpace 4),
        x ∈ e.source ∧
        HalfSpaceBoundaryRestriction.Compatible e (ActualStageRetainedBoundary.retainedStageBoundary T N) := h

end Poincare4D.ActualFiniteStageAtlasNext

#print axioms Poincare4D.ActualFiniteStageAtlasNext.exactRaw
#print axioms Poincare4D.ActualFiniteStageAtlasNext.exactConditionalRaw
