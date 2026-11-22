import A9XBallCharts6

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 85000
set_option linter.style.haveILetI false
open Set Topology
open scoped Manifold ContDiff
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree)

def StageCoordinateAt {Q : LevelTree} (S : SmoothStage Q 2)
    (f : Stage Q 2 → FourSpace) (x : Stage Q 2) : Prop :=
  letI := S.charts
  ContMDiffAt (𝓡∂ 4) 𝓘(ℝ,FourSpace) ∞ f x ∧
    Function.Bijective (mfderiv (𝓡∂ 4) 𝓘(ℝ,FourSpace) f x)

theorem interiorBallChart_stage_compatible {Q : LevelTree} (S : SmoothStage Q 2)
    (x : Stage Q 2) (hx : x ∉ physicalBoundary Q 2) (h : x.val ∈ stageInteriorInHandle Q) :
    StageCoordinateAt S (fun y : Stage Q 2 => interiorBallChart S x.val h y.val) x := by
  letI := S.charts
  letI := S.manifold
  unfold StageCoordinateAt
  dsimp only
  simp only [interiorBallChart_coe]
  rw [interiorHandleChart_at_stage S (fun _ => false) x hx]
  exact extended_chart_stage_compatible (adjustedStageDiffeo S (fun _ => false) x)
    (adjustedStageTargetWitness S (fun _ => false) x hx) x (adjustedStageChart_mem S (fun _ => false) x hx)

end Poincare4D.A9X
