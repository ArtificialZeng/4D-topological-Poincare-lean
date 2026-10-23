import TerminalAttachingCirclesTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualTerminalAttachingCirclesNext
open Set Topology
open DifferentialGeometry.Topology (loopCircle)
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree
open ActualCorrectedInfiniteCasson ActualFiniteStageMappingCylinder

/-- Literal complete specification, conditional on a future producer. This is NOT a proof. -/
theorem exactRaw (h : terminalAttachingCirclesTarget) :
  ∀ (T : LevelTree) (N : ℕ),
    -- the literal top-stage generator circle of every terminal port, lifted into the Stage positive boundary
    (∀ (v : Vertex T N) (k : Fin (T.kinkCount N v)),
      ∃ γ : C(loopCircle, PositiveBoundary T N),
        (∀ z, (γ z).val = stageBlock T N N le_rfl v (ExplicitFiniteGeneratorTubes.coreCircle (T.sign N v) k z)) ∧
        IsClosedEmbedding γ ∧
        ∀ z, (γ z).val ∉ negativeFace T N) ∧
    -- different ports of the same terminal vertex: disjoint
    (∀ (v : Vertex T N) (k k' : Fin (T.kinkCount N v)), k ≠ k' →
      Disjoint (range fun z => stageBlock T N N le_rfl v (ExplicitFiniteGeneratorTubes.coreCircle (T.sign N v) k z))
        (range fun z => stageBlock T N N le_rfl v (ExplicitFiniteGeneratorTubes.coreCircle (T.sign N v) k' z))) ∧
    -- ports of different terminal vertices: disjoint
    (∀ (v v' : Vertex T N) (k : Fin (T.kinkCount N v)) (k' : Fin (T.kinkCount N v')), v ≠ v' →
      Disjoint (range fun z => stageBlock T N N le_rfl v (ExplicitFiniteGeneratorTubes.coreCircle (T.sign N v) k z))
        (range fun z => stageBlock T N N le_rfl v' (ExplicitFiniteGeneratorTubes.coreCircle (T.sign N v') k' z))) := h

end Poincare4D.ActualTerminalAttachingCirclesNext

#print axioms Poincare4D.ActualTerminalAttachingCirclesNext.exactRaw
