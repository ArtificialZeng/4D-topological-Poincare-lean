import ActualCorrectedFrontierNullity
import ActualCorrectedStageAdjunction

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualCorrectedFrontier
open Set Topology ContinuousMap
open DifferentialGeometry.Topology
open FiniteBranchingPlumbingTower (LevelTree Vertex rootVertex)
open PlacementContractR3 (Stage stageMap blockIn)
open FiniteKinkMarkedAttachment (parentInclusion childInclusion)
open AdjunctionGroupGeneration
open CoreCassonTarget (NoTerminalVertices)
open ActualStableStage (definingData)

variable (T : LevelTree)

theorem stagePathConnected (d : ℕ) : PathConnectedSpace (Stage T d) := by
  induction d with
  | zero => exact (rootStageHomeomorph T).pathConnectedSpace
  | succ d ih =>
    let : PathConnectedSpace (Stage T d) := ih
    exact (successorHomeomorph T d).pathConnectedSpace

theorem stageMap_zero_nullhomotopic : (stageMap T (Nat.le_succ 0)).Nullhomotopic := by
  let e := rootStageHomeomorph T
  let F := stageMap T (Nat.le_succ 0)
  have h := (frontierBlock_nullhomotopic T 0 (rootVertex T)).comp_left
    (e.symm : C(Stage T 0,FiniteKinkPlumbing.Space (T.sign 0 (rootVertex T))))
  have he : (F.comp (blockIn T 0 0 le_rfl (rootVertex T))).comp
      (e.symm : C(Stage T 0,FiniteKinkPlumbing.Space (T.sign 0 (rootVertex T)))) = F :=
    ContinuousMap.ext fun x => congrArg F (e.apply_symm_apply x)
  rwa [he] at h

/-- The literal corrected whole-stage inclusion kills every based loop class. -/
theorem stageMap_killsPi1 (d : ℕ) : KillsPi1 (stageMap T (Nat.le_succ d)) := by
  induction d with
  | zero => exact killsPi1_of_nullhomotopic (stageMap_zero_nullhomotopic T)
  | succ d ih =>
    let : PathConnectedSpace (Stage T d) := stagePathConnected T d
    let e := successorHomeomorph T d
    let g := stageMap T (Nat.le_succ (d+1))
    let F := g.comp (e : C(SuccessorAdjunction T d,Stage T (d+1)))
    have hP : KillsPi1 (F.comp (parentInclusion (T.sign (d+1)) (reparamAttach T d))) := by
      have he : F.comp (parentInclusion (T.sign (d+1)) (reparamAttach T d)) =
          g.comp (stageMap T (Nat.le_succ d)) :=
        ContinuousMap.ext fun x => congrArg g (successorHomeomorph_parent T d x)
      rw [he]
      exact ih.postcomp g
    have hC (w : Vertex T (d+1)) :
        KillsPi1 (F.comp (childInclusion (T.sign (d+1)) (reparamAttach T d) w)) := by
      have he : F.comp (childInclusion (T.sign (d+1)) (reparamAttach T d) w) =
          g.comp (blockIn T (d+1) (d+1) le_rfl w) :=
        ContinuousMap.ext fun p => congrArg g (successorHomeomorph_child T d w p)
      rw [he]
      exact frontierBlock_killsPi1 T (d+1) w
    exact killsPi1_of_precomp_homeomorph e g
      (killsPi1_finiteMarkedAttachment (T.sign (d+1)) (reparamAttach T d) F hP hC)

theorem mappedLoop_nullhomotopic (d : ℕ) (x : Stage T d) (p : Path x x) :
    (p.map (stageMap T (Nat.le_succ d)).continuous).Homotopic
      (Path.refl (stageMap T (Nat.le_succ d) x)) :=
  loop_null_of_killsPi1 (stageMap_killsPi1 T d) p

open ActualSBDefining (Exterior)

private def finiteRead (hT : NoTerminalVertices T) (d : ℕ) : C(Stage T d,Exterior T d) :=
  ⟨(definingData T hT).finiteModel d, ((definingData T hT).finiteModel d).continuous⟩

private def finiteReadInv (hT : NoTerminalVertices T) (d : ℕ) : C(Exterior T d,Stage T d) :=
  ⟨((definingData T hT).finiteModel d).symm, ((definingData T hT).finiteModel d).symm.continuous⟩

/-- The successor map transported by the original marked finite homeomorphisms. -/
def exteriorStep (hT : NoTerminalVertices T) (d : ℕ) : C(Exterior T d,Exterior T (d+1)) :=
  (finiteRead T hT (d+1)).comp ((stageMap T (Nat.le_succ d)).comp (finiteReadInv T hT d))

/-- The same whole-stage loop calculation in the original finite exteriors. -/
theorem finiteModel_step_killsPi1 (hT : NoTerminalVertices T) (d : ℕ) :
    KillsPi1 (exteriorStep T hT d) :=
  KillsPi1.postcomp ((stageMap_killsPi1 T d).precomp (finiteReadInv T hT d))
    (finiteRead T hT (d+1))

theorem finiteModel_step_val (hT : NoTerminalVertices T) (d : ℕ) (x : Exterior T d) :
    (exteriorStep T hT d x).val = x.val := by
  let e := (definingData T hT).finiteModel d
  change ((definingData T hT).finiteModel (d+1) (stageMap T (Nat.le_succ d) (e.symm x))).val = x.val
  exact ((ActualStableStage.finiteModel_val hT (d+1) _).trans
    (ActualStableStage.finiteModel_val hT d _).symm).trans
      (congrArg (fun p : Exterior T d => p.val) (e.apply_symm_apply x))

theorem exteriorStep_root (hT : NoTerminalVertices T) (d : ℕ) (a : PlacementContractR3.RootTorus T) :
    exteriorStep T hT d ((definingData T hT).finiteModel d (PlacementContractR3.rootMark T d a)) =
      (definingData T hT).finiteModel (d+1) (PlacementContractR3.rootMark T (d+1) a) := by
  apply Subtype.ext
  rw [finiteModel_step_val, (definingData T hT).finite_root, (definingData T hT).finite_root]

end Poincare4D.ActualCorrectedFrontier
