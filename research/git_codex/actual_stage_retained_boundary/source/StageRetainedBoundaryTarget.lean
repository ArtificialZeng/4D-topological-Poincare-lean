import CorrectedBoundaryCore
import CorrectedFiniteStagesCore

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualStageRetainedBoundary
open Set Metric Topology Function GlobalSelfPlumbing
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree
open ActualCorrectedInfiniteCasson CoreFramedTubeBridge

def incomingKept {m : ℕ} (sign : Fin m → Bool) : Set (FiniteKinkPlumbing.Space sign) :=
  FiniteKinkBoundary.boundarySet sign \
    FiniteCorrectedOuterMark.correctedMark sign ''
      {a : FiniteKinkPorts.OuterTorus m | ‖(a.2 : Plane)‖ < normalRadius}

def childCounts (T : LevelTree) (d : ℕ) (v : Vertex T d) (k : Fin (T.kinkCount d v)) : ℕ :=
  T.kinkCount (d+1) ((T.children d).symm ⟨v,k⟩)

/-- Literal faces of an original block remaining after precisely the seams
present at this finite height. The terminal outgoing faces are not removed. -/
def keptBlock (T : LevelTree) (N d : ℕ) (v : Vertex T d) :
    Set (FiniteKinkPlumbing.Space (T.sign d v)) :=
  {p | p ∈ FiniteKinkBoundary.boundarySet (T.sign d v) ∧
    (d ≠ 0 → p ∈ incomingKept (T.sign d v)) ∧
    (d < N → p ∈ ActualCorrectedAttachmentBoundary.keptParent (T.sign d v) (childCounts T d v))}

def keptPrefix (T : LevelTree) (N : ℕ) : Set (PrefixBlocks T N) :=
  {x | x.val.2 ∈ keptBlock T N x.val.1.1 x.val.1.2}

/-- This definition does not assert a manifold structure or boundary theorem. -/
def retainedStageBoundary (T : LevelTree) (N : ℕ) : Set (Stage T N) :=
  stageQuotient T N '' keptPrefix T N

def stageRetainedBoundaryTarget : Prop :=
  ∀ (T : LevelTree) (N : ℕ),
    IsClosed (retainedStageBoundary T N) ∧
    (stageQuotient T N ⁻¹' retainedStageBoundary T N = keptPrefix T N) ∧
    (∀ (d : ℕ) (hd : d ≤ N) (v : Vertex T d) p,
      stageBlock T N d hd v p ∈ retainedStageBoundary T N ↔ p ∈ keptBlock T N d v) ∧
    (∀ (d : ℕ) (hd : d+1 ≤ N) (w : Vertex T (d+1))
      (a : FiniteKinkPorts.OuterTorus (T.kinkCount (d+1) w)),
      stageBlock T N (d+1) hd w (FiniteCorrectedOuterMark.correctedMark (T.sign (d+1) w) a)
        ∈ retainedStageBoundary T N ↔ ‖(a.2 : Plane)‖ = normalRadius) ∧
    (∀ (v : Vertex T 0) p,
      stageBlock T 0 0 le_rfl v p ∈ retainedStageBoundary T 0 ↔
        p ∈ FiniteKinkBoundary.boundarySet (T.sign 0 v))

#print axioms stageRetainedBoundaryTarget
end Poincare4D.ActualStageRetainedBoundary
