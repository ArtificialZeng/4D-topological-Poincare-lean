import R10FHalfspaceBoundaryR43
import R10FPortFrontierR42
import R10FSmoothBallR43

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContinuousMap

namespace Poincare4D.R10F.R43

open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 JointAssociationR4
open CoreCassonTarget (NoTerminalVertices rootKinks)
open GlobalSelfPlumbing (normalRadius)
open FiniteKinkPorts (outerRadius)
open R41 R42

def actualRootCenter (T : LevelTree) : RootTorus T :=
  (⟨(outerRadius (rootKinks T) : ℂ), by
    rw [mem_sphere_zero_iff_norm,Complex.norm_real,Real.norm_of_nonneg]
    exact (FiniteKinkPorts.outerRadius_pos _).le⟩,GlobalPlumbingCore.normalZero)

theorem actual_negative_away_from_positive (T : LevelTree) (hT : NoTerminalVertices T) :
    ((range (ActualStableStage.definingData T hT).closedAttaching) \
      (ActualStableStage.definingData T hT).positiveFrontier).Nonempty := by
  let D := ActualStableStage.definingData T hT
  let a := actualRootCenter T
  have h : finiteInKR4 D 5 (rootMark T 5 a) = D.closedAttaching a :=
    congrArg D.q (D.finite_root 5 a)
  refine ⟨D.closedAttaching a,mem_range_self a,?_⟩
  intro hp
  have hn := (finite_positive_iff_norm hT 5 (rootMark T 5 a)).mp (h.symm ▸ hp)
  have hr : (rootMark T 5 a).val = standardMark (rootKinks T) a := D.finite_root 5 a
  rw [hr] at hn
  change ‖(0 : ℂ)‖ = normalRadius at hn
  norm_num [normalRadius] at hn

/-- The relative boundary reflection hypothesis has a concrete native chart
instance at an actual point on the marked root, for every nonterminal tree. -/
theorem native_root_relative_boundary_model (T : LevelTree) (hT : NoTerminalVertices T) :
    ∃ y ∈ range (rootMark T 5), y ∈ physicalBoundary T 5 ∧
      y ∈ interior (range (ContinuousMap.id (Stage T 5))) := by
  let n : closedBall (0 : ℂ) normalRadius := ⟨(normalRadius : ℂ), by
    rw [mem_closedBall_zero_iff,Complex.norm_real,Real.norm_of_nonneg]
    norm_num [normalRadius]⟩
  let a : RootTorus T := ((actualRootCenter T).1,n)
  let y := rootMark T 5 a
  let G := (ActualStableStage.definingData T hT).smoothStage 5
  have hy : y ∈ physicalBoundary T 5 := by
    by_contra h
    have hn := stage_interior_normal_lt G h
    have hr : y.val = standardMark (rootKinks T) a :=
      (ActualStableStage.definingData T hT).finite_root 5 a
    rw [hr] at hn
    apply hn.ne
    change ‖(normalRadius : ℂ)‖ = normalRadius
    rw [Complex.norm_real,Real.norm_of_nonneg]
    norm_num [normalRadius]
  refine ⟨y,mem_range_self a,hy,?_⟩
  exact interior_range_of_local_boundary_reflection G G (ContinuousMap.id (Stage T 5))
    IsEmbedding.id isOpen_univ (mem_univ y) (fun _ _ => Iff.rfl)

end Poincare4D.R10F.R43
