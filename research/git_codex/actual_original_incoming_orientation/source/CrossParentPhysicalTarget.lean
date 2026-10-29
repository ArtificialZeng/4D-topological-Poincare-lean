import IncomingPositiveCompatibilityTarget
import CrossParentPositiveMain
import BlockSignedSwapDerivativeCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalIncomingOrientation
open Set
open ThreeStageSmoothAtlas
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (blockIn)

/-- The SAME actual incoming crossing parent map and inverse are positive on the true negative source. -/
def incomingCrossParentInverseOrientationTarget : Prop :=
  ∀ (T : FiniteBranchingPlumbingTower.LevelTree) (v : FiniteBranchingPlumbingTower.Vertex T 1)
    (D : Incoming.HalfCollarData T v) (q : ℂ × ℂ),
    q ∈ crossSrc D.V (Incoming.crossEps D) → q.1.im<0 →
    0 < LinearMap.det (fderiv ℝ (crossParentInv (T.sign 0 (T.children 0 v).1 (T.children 0 v).2) D.c₁ D.c₂)
      (crossParent (T.sign 0 (T.children 0 v).1 (T.children 0 v).2) q)).toLinearMap ∧
    0 < LinearMap.det (fderiv ℝ (crossParent (T.sign 0 (T.children 0 v).1 (T.children 0 v).2)) q).toLinearMap

/-- The unchanged old crossing family has the same genuine parent and inverse signs. -/
def oldCrossParentInverseOrientationTarget : Prop :=
  ∀ (T : FiniteBranchingPlumbingTower.LevelTree) (v : FiniteBranchingPlumbingTower.Vertex T 2)
    (D : HalfCollarData T v) (q : ℂ × ℂ),
    q ∈ crossSrc D.V (crossEps D) → q.1.im<0 →
    0 < LinearMap.det (fderiv ℝ (crossParentInv (T.sign 1 (T.children 1 v).1 (T.children 1 v).2) D.c₁ D.c₂)
      (crossParent (T.sign 1 (T.children 1 v).1 (T.children 1 v).2) q)).toLinearMap ∧
    0 < LinearMap.det (fderiv ℝ (crossParent (T.sign 1 (T.children 1 v).1 (T.children 1 v).2)) q).toLinearMap

/-- All actual root-block/crossing intersections, with literal physical maps in BOTH directions. -/
def incomingRootCrossPositiveCompatibilityTarget : Prop :=
  ∀ (T : FiniteBranchingPlumbingTower.LevelTree) (v : FiniteBranchingPlumbingTower.Vertex T 1)
    (D : Incoming.HalfCollarData T v) (b : Option (FiniteKinkPorts.Label (T.kinkCount 0 (T.children 0 v).1))),
    let F := fun p : blockSrc b => blockIn T 0 (T.children 0 v).1
      (blockMap (T.sign 0 (T.children 0 v).1) b p).val
    positiveCompatOn F (Incoming.crossChart D) ∧ positiveCompatOn (Incoming.crossChart D) F

/-- Exact unchanged old parent-block/crossing physical compatibility. -/
def oldRootCrossPositiveCompatibilityTarget : Prop :=
  ∀ (T : FiniteBranchingPlumbingTower.LevelTree) (v : FiniteBranchingPlumbingTower.Vertex T 2)
    (D : HalfCollarData T v) (b : Option (FiniteKinkPorts.Label (T.kinkCount 1 (T.children 1 v).1))),
    let F := fun p : blockSrc b => blockIn T 1 (T.children 1 v).1
      (blockMap (T.sign 1 (T.children 1 v).1) b p).val
    positiveCompatOn F (ThreeStageSmoothAtlas.crossChart D) ∧ positiveCompatOn (ThreeStageSmoothAtlas.crossChart D) F

end Poincare4D.ActualOriginalIncomingOrientation
#print axioms Poincare4D.ActualOriginalIncomingOrientation.incomingCrossParentInverseOrientationTarget
#print axioms Poincare4D.ActualOriginalIncomingOrientation.oldCrossParentInverseOrientationTarget
#print axioms Poincare4D.ActualOriginalIncomingOrientation.incomingRootCrossPositiveCompatibilityTarget
#print axioms Poincare4D.ActualOriginalIncomingOrientation.oldRootCrossPositiveCompatibilityTarget
