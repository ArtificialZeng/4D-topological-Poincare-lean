import Poincare4D.BranchingTower
import Poincare4D.FiniteKinkAttachmentPaths

/-! Whole-stage path connectivity follows by genuine quotient recursion.
The canonical family path theorem joins each individual child through its
actual outer marking, without assuming the entire child Sigma connected. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.BranchingTowerConnectivity
open Set Metric Topology Function ContinuousMap DifferentialGeometry.Topology GlobalSelfPlumbing
open FiniteBranchingPlumbingTower (LevelTree)

instance stagePathConnected (T:LevelTree) (d:ℕ) : PathConnectedSpace (FiniteBranchingPlumbingTower.Stage T d) := by
  induction d with
  | zero=>exact (FiniteBranchingPlumbingTower.rootFrontierHomeomorph T).pathConnectedSpace
  | succ d ih=>
    let : PathConnectedSpace (FiniteBranchingPlumbingTower.Stage T d):=ih
    exact FiniteKinkAttachmentPaths.familyPathConnected
      (FiniteBranchingPlumbingTower.childSign T d) (FiniteBranchingPlumbingTower.attachingMap T d)

def stagePath (T:LevelTree) (d:ℕ) (x y:FiniteBranchingPlumbingTower.Stage T d) : Path x y :=
  PathConnectedSpace.somePath x y
end Poincare4D.BranchingTowerConnectivity
