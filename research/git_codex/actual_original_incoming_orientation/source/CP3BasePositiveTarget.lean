import CrossParentPhysicalTarget
import BlockPositivePhysicalCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalIncomingOrientation
open ThreeStageSmoothAtlas
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (blockIn)

/-- Only the literal original CP3 block map composed with the original block injection. -/
def physicalBlockMap (T : FiniteBranchingPlumbingTower.LevelTree) (l : ℕ)
    (v : FiniteBranchingPlumbingTower.Vertex T l)
    (b : Option (FiniteKinkPorts.Label (T.kinkCount l v))) : blockSrc b → CassonDesignRealization.ArbitraryTree.InfiniteCorrected.BlockUnion T :=
  fun p => blockIn T l v (blockMap (T.sign l v) b p).val

/-- The five actual incoming CP3/new-chart compatibility families not covered by root/cross. -/
def incomingCP3BasePositiveCompatibilityTarget : Prop :=
  ∀ (T : FiniteBranchingPlumbingTower.LevelTree) (v : FiniteBranchingPlumbingTower.Vertex T 1),
    (∀ b, positiveCompatOn (physicalBlockMap T 0 (T.children 0 v).1 b) (Incoming.seamChart T v) ∧
      positiveCompatOn (Incoming.seamChart T v) (physicalBlockMap T 0 (T.children 0 v).1 b)) ∧
    (∀ b, positiveCompatOn (physicalBlockMap T 1 v b) (Incoming.seamChart T v) ∧
      positiveCompatOn (Incoming.seamChart T v) (physicalBlockMap T 1 v b)) ∧
    (∀ b (D : Incoming.HalfCollarData T v), positiveCompatOn (physicalBlockMap T 1 v b) (Incoming.crossChart D) ∧
      positiveCompatOn (Incoming.crossChart D) (physicalBlockMap T 1 v b)) ∧
    (∀ b j, positiveCompatOn (physicalBlockMap T 1 v b) (Incoming.jChart T v j) ∧
      positiveCompatOn (Incoming.jChart T v j) (physicalBlockMap T 1 v b)) ∧
    ∀ b j, positiveCompatOn (physicalBlockMap T 0 (T.children 0 v).1 b) (Incoming.jChart T v j) ∧
      positiveCompatOn (Incoming.jChart T v j) (physicalBlockMap T 0 (T.children 0 v).1 b)

/-- The SAME five families for literal unchanged old charts in saFamily. -/
def oldCP3BasePositiveCompatibilityTarget : Prop :=
  ∀ (T : FiniteBranchingPlumbingTower.LevelTree) (v : FiniteBranchingPlumbingTower.Vertex T 2),
    (∀ b, positiveCompatOn (physicalBlockMap T 1 (T.children 1 v).1 b) (ThreeStageSmoothAtlas.seamChart T v) ∧
      positiveCompatOn (ThreeStageSmoothAtlas.seamChart T v) (physicalBlockMap T 1 (T.children 1 v).1 b)) ∧
    (∀ b, positiveCompatOn (physicalBlockMap T 2 v b) (ThreeStageSmoothAtlas.seamChart T v) ∧
      positiveCompatOn (ThreeStageSmoothAtlas.seamChart T v) (physicalBlockMap T 2 v b)) ∧
    (∀ b (D : HalfCollarData T v), positiveCompatOn (physicalBlockMap T 2 v b) (ThreeStageSmoothAtlas.crossChart D) ∧
      positiveCompatOn (ThreeStageSmoothAtlas.crossChart D) (physicalBlockMap T 2 v b)) ∧
    (∀ b j, positiveCompatOn (physicalBlockMap T 2 v b) (ThreeStageSmoothAtlas.jChart T v j) ∧
      positiveCompatOn (ThreeStageSmoothAtlas.jChart T v j) (physicalBlockMap T 2 v b)) ∧
    ∀ b j, positiveCompatOn (physicalBlockMap T 1 (T.children 1 v).1 b) (ThreeStageSmoothAtlas.jChart T v j) ∧
      positiveCompatOn (ThreeStageSmoothAtlas.jChart T v j) (physicalBlockMap T 1 (T.children 1 v).1 b)

end Poincare4D.ActualOriginalIncomingOrientation
#print axioms Poincare4D.ActualOriginalIncomingOrientation.incomingCP3BasePositiveCompatibilityTarget
#print axioms Poincare4D.ActualOriginalIncomingOrientation.oldCP3BasePositiveCompatibilityTarget
