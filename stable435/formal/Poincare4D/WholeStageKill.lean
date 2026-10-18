import Poincare4D.FrontierBlockNullity
import Poincare4D.FiniteAdjunctionGroupGeneration
import Poincare4D.LimitLoopControl

/-! Actual branching whole-stage loop control. The individual-child
calculation uses the exact successor inclusion, not an identification
of the disconnected frontier with the complete stage. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.BranchingWholeStageKill
open Set Topology ContinuousMap
open DifferentialGeometry.Topology
open FiniteBranchingPlumbingTower
open BranchingTowerConnectivity
open AdjunctionGroupGeneration
variable (T:LevelTree)

theorem step_zero_killsPi1 : KillsPi1 (step T 0) :=
  killsPi1_of_nullhomotopic (step_zero_nullhomotopic T)

/-- The entire individual child in the real successor becomes a frontier
block, and the next real attachment kills all its based loop classes. -/
theorem successor_child_killsPi1 (d:ℕ) (a:PortIndex T d) :
    KillsPi1 ((step T (d+1)).comp
      (FiniteKinkMarkedAttachment.childInclusion (childSign T d) (attachingMap T d) a)) := by
  rw [successor_child_map]
  exact killsPi1_of_nullhomotopic
    (frontierNode_successor_nullhomotopic T (d+1) ((T.children d).symm a))

/-- All loops in every complete stage are killed by the actual next
attachment. The induction uses the proved finite-family Van Kampen result,
not an identification of a disconnected frontier with the whole stage. -/
theorem step_killsPi1 (d:ℕ) : KillsPi1 (step T d) := by
  induction d with
  | zero=>exact step_zero_killsPi1 T
  | succ d ih=>
    exact killsPi1_finiteMarkedAttachment (childSign T d) (attachingMap T d)
      (step T (d+1)) (ih.postcomp (step T (d+1)))
      (successor_child_killsPi1 T d)

theorem step_loop_nullhomotopic (d:ℕ) (x:Stage T d) (p:Path x x) :
    (p.map (step T d).continuous).Homotopic (Path.refl (step T d x)) :=
  loop_null_of_killsPi1 (step_killsPi1 T d) p

/-- The genuine complete-stage inclusion induces the zero map on pi1. -/
theorem wholeInclusion_killsPi1 (d:ℕ) :
    KillsPi1 (InfiniteBranchingPlumbingTower.wholeInclusion T d) :=
  wholeInclusion_killsPi1_of_step T d (step_killsPi1 T d)

/-- Every based loop in the actual limit has an actual endpoint-fixed
nullhomotopy obtained from its compact finite-stage factorization. -/
theorem loop_nullhomotopic_limit (x:InfiniteBranchingPlumbingTower.Limit T) (p:Path x x) :
    p.Homotopic (Path.refl x) :=
  loop_nullhomotopic_of_step_killsPi1 T (step_killsPi1 T) x p

/-- Simple connectivity of the actual arbitrary finite-level branching
limit, with no extra loop-killing, connected-frontier or framing input. -/
theorem simplyConnectedSpace_limit : SimplyConnectedSpace (InfiniteBranchingPlumbingTower.Limit T) :=
  simplyConnectedSpace_limit_of_step_killsPi1 T (step_killsPi1 T)
end Poincare4D.BranchingWholeStageKill
