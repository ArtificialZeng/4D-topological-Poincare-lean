import ActualOffLimitCompactLift
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualOffLimitStage
open Set Topology TopologicalSpace
open FiniteBranchingPlumbingTower (LevelTree)
open CoreCassonTarget (NoTerminalVertices)
open PlacementContractR3 (Stage stageMap)
open ActualCorrectedFrontier (stagePathConnected mappedLoop_nullhomotopic)

variable {T : LevelTree} (hT : NoTerminalVertices T)

/-- An original compact stage containing any two given off-limit points
supplies a path between those very points. -/
theorem offLimit_pathConnectedSpace : PathConnectedSpace (offLimit hT) := by
  let : PathConnectedSpace (Stage T 0) := stagePathConnected T 0
  refine ⟨⟨wholeStageOffLimit hT 0 (Classical.choice inferInstance)⟩, ?_⟩
  intro x y
  have hK : IsCompact ({x, y} : Set (offLimit hT)) := isCompact_singleton.insert x
  obtain ⟨n, hs⟩ := exists_offLimitWindow_of_isCompact hT hK
  obtain ⟨a, ha⟩ := hs (mem_insert x _)
  obtain ⟨b, hb⟩ := hs (mem_insert_of_mem x (mem_singleton y))
  let : PathConnectedSpace (Stage T n) := stagePathConnected T n
  let p := PathConnectedSpace.somePath a.val b.val
  exact ⟨(p.map (wholeStageOffLimit hT n).continuous).cast ha.symm hb.symm⟩

/-- Every loop of the literal quotient with the collapsed ends removed
bounds via its stable finite lift and the actual next-stage contraction. -/
theorem offLimit_loop_nullhomotopic (x : offLimit hT) (p : Path x x) :
    p.Homotopic (Path.refl x) := by
  obtain ⟨n, g, hg⟩ := exists_compact_offLimit_lift hT p.toContinuousMap
  have hend : g 1 = g 0 := by
    apply (offLimitPoint_openEmbedding hT n).isEmbedding.injective
    rw [hg, hg]
    exact p.target.trans p.source.symm
  let z := (g 0).val
  let q : Path z z := ⟨⟨fun t => (g t).val, continuous_subtype_val.comp g.continuous⟩,
    rfl, congrArg Subtype.val hend⟩
  let i := stageMap T (Nat.le_succ n)
  let F := wholeStageOffLimit hT (n+1)
  have hnull : Path.Homotopic ((q.map i.continuous).map F.continuous)
      ((Path.refl (i z)).map F.continuous) := (mappedLoop_nullhomotopic T n z q).map F
  have hx : x = F (i z) := by
    change x = wholeStageOffLimit hT (n+1) (stageMap T (Nat.le_succ n) (g 0).val)
    rw [wholeStageOffLimit_stageMap]
    exact p.source.symm.trans (hg 0).symm
  have hloop : (((q.map i.continuous).map F.continuous).cast hx hx) = p := by
    apply Path.ext
    funext t
    change wholeStageOffLimit hT (n+1) (stageMap T (Nat.le_succ n) (g t).val) = p t
    rw [wholeStageOffLimit_stageMap]
    exact hg t
  have hrefl : (((Path.refl (i z)).map F.continuous).cast hx hx) = Path.refl x := by
    apply Path.ext
    funext t
    exact hx.symm
  simpa only [hloop, hrefl] using hnull.pathCast hx hx

theorem offLimit_simplyConnectedSpace : SimplyConnectedSpace (offLimit hT) :=
  simply_connected_iff_loops_nullhomotopic.mpr
    ⟨offLimit_pathConnectedSpace hT, offLimit_loop_nullhomotopic hT⟩

end Poincare4D.ActualOffLimitStage

