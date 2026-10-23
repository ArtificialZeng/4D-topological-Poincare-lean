import StageConnectingMain
import DifferentialGeometry.Topology.Attachment.AdjunctionHomeomorph

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualStageSuccessorAdjunction
open Set Topology Function ContinuousMap
open DifferentialGeometry.Topology
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree
open ActualCorrectedInfiniteCasson CoreFramedTubeBridge

abbrev NewBlocks (T : LevelTree) (n : ℕ) :=
  (w : Vertex T (n+1)) × FiniteKinkPlumbing.Space (T.sign (n+1) w)
abbrev NewMarks (T : LevelTree) (n : ℕ) :=
  (w : Vertex T (n+1)) × FiniteKinkPorts.OuterTorus (T.kinkCount (n+1) w)

def nextMark (T : LevelTree) (n : ℕ) : C(NewMarks T n,NewBlocks T n) :=
  ⟨fun a => ⟨a.1,FiniteCorrectedOuterMark.correctedMark (T.sign (n+1) a.1) a.2⟩,
    continuous_sigma (fun w => continuous_sigmaMk.comp
      (FiniteCorrectedOuterMark.isClosedEmbedding_correctedMark (T.sign (n+1) w)).continuous)⟩

def nextAttach (T : LevelTree) (n : ℕ) : C(NewMarks T n,Stage T n) :=
  ⟨fun a => stageBlock T n n le_rfl (T.children n a.1).1
    (explicitAttachMap (T.sign n (T.children n a.1).1)
      (fun _ => T.kinkCount (n+1) a.1) (T.children n a.1).2 a.2),
    continuous_sigma (fun w => (stageBlock T n n le_rfl (T.children n w).1).continuous.comp
      (explicitAttachMap (T.sign n (T.children n w).1)
        (fun _ => T.kinkCount (n+1) w) (T.children n w).2).continuous)⟩

abbrev SuccessorAttachment (T : LevelTree) (n : ℕ) :=
  AdjunctionSpace (nextMark T n) (nextAttach T n)

/-- Same original finite Stage, all whole marked tori; no caps or recognition inputs. -/
def actualStageSuccessorAdjunctionTarget : Prop :=
  ∀ (T : LevelTree) (n : ℕ),
    Injective (nextAttach T n) ∧
    ∃ e : SuccessorAttachment T n ≃ₜ Stage T (n+1),
      (∀ (w : Vertex T (n+1)) p,
        e (adjunctionCell (nextMark T n) (nextAttach T n) ⟨w,p⟩) =
          stageBlock T (n+1) (n+1) le_rfl w p) ∧
      (∀ x : Stage T n,
        e (adjunctionLower (i := nextMark T n) (nextAttach T n) x) =
          stageMap T (Nat.le_succ n) x)

end Poincare4D.ActualStageSuccessorAdjunction
