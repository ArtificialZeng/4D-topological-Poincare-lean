import TerminalOpenTubesTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualTerminalOpenTubesNext
open Set Metric Topology
open DifferentialGeometry.Topology (loopCircle)
open GlobalSelfPlumbing (Plane)
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree
open ActualCorrectedInfiniteCasson ActualFiniteStageMappingCylinder

/-- Literal complete specification, conditional on a future producer. This is NOT a proof. -/
theorem exactRaw (h : terminalOpenTubesTarget) :
  ∀ (T : LevelTree) (N : ℕ),
    -- the literal open normal tube of every terminal port
    (∀ (v : Vertex T N) (k : Fin (T.kinkCount N v)),
      ∃ E : C(loopCircle × ball (0:Plane) (ExplicitFiniteGeneratorTubes.radius (T.sign N v) k), PositiveBoundary T N),
        (∀ p, (E p).val = stageBlock T N N le_rfl v (ExplicitFiniteGeneratorTubes.tube (T.sign N v) k
          (p.1, ⟨p.2.val, ball_subset_closedBall p.2.property⟩))) ∧
        IsOpenEmbedding E ∧
        (∀ p, (E p).val ∉ negativeFace T N) ∧
        ∀ z, E (z, ⟨0, mem_ball_self (ExplicitFiniteGeneratorTubes.radius_pos (T.sign N v) k)⟩) =
          ActualTerminalAttachingCirclesProof.terminalCircle T N v k z) ∧
    -- distinct dependent terminal ports have disjoint open tubes
    (∀ (i j : Σ v : Vertex T N, Fin (T.kinkCount N v)), i ≠ j →
      Disjoint
        (range fun p : loopCircle × ball (0:Plane) (ExplicitFiniteGeneratorTubes.radius (T.sign N i.1) i.2) =>
          stageBlock T N N le_rfl i.1 (ExplicitFiniteGeneratorTubes.tube (T.sign N i.1) i.2
            (p.1, ⟨p.2.val, ball_subset_closedBall p.2.property⟩)))
        (range fun p : loopCircle × ball (0:Plane) (ExplicitFiniteGeneratorTubes.radius (T.sign N j.1) j.2) =>
          stageBlock T N N le_rfl j.1 (ExplicitFiniteGeneratorTubes.tube (T.sign N j.1) j.2
            (p.1, ⟨p.2.val, ball_subset_closedBall p.2.property⟩)))) := h

end Poincare4D.ActualTerminalOpenTubesNext

#print axioms Poincare4D.ActualTerminalOpenTubesNext.exactRaw
