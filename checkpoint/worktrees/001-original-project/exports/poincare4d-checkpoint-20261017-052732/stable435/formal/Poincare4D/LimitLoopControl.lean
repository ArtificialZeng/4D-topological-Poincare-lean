import Poincare4D.WholeStageFactor
import Poincare4D.LoopMapTriviality

/-! The explicit finite-stage-to-limit loop calculation used by the actual
branching consumer. The compositional inputs are explicit here; WholeStageKill supplies
them by the actual proved branching step maps, with no extra kill hypothesis. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.BranchingWholeStageKill
open Set Topology ContinuousMap
open FiniteBranchingPlumbingTower (LevelTree)
open InfiniteBranchingPlumbingTower
open InfiniteBranchingConnectivity
open AdjunctionGroupGeneration
variable (T:LevelTree)

theorem wholeInclusion_killsPi1_of_step (n:ℕ)
    (h:KillsPi1 (FiniteBranchingPlumbingTower.step T n)) : KillsPi1 (wholeInclusion T n) := by
  have hn:=h.postcomp (wholeInclusion T (n+1))
  have he:(wholeInclusion T (n+1)).comp (FiniteBranchingPlumbingTower.step T n)=wholeInclusion T n := by
    ext x
    exact wholeInclusion_step T n x
  rw [he] at hn
  exact hn

theorem loop_nullhomotopic_of_step_killsPi1
    (h:∀n,KillsPi1 (FiniteBranchingPlumbingTower.step T n))
    (x:Limit T) (p:Path x x) : p.Homotopic (Path.refl x) := by
  obtain ⟨n,a,q,hx,hp⟩:=exists_wholeStage_loop_factor T x p
  have H:=loop_null_of_killsPi1 (wholeInclusion_killsPi1_of_step T n (h n)) q
  have hr:((Path.refl (wholeInclusion T n a)).cast hx hx)=Path.refl x := by
    ext t
    exact hx.symm
  have Hc:=H.pathCast hx hx
  rw [hp,hr] at Hc
  exact Hc

theorem simplyConnectedSpace_limit_of_step_killsPi1
    (h:∀n,KillsPi1 (FiniteBranchingPlumbingTower.step T n)) : SimplyConnectedSpace (Limit T) :=
  simply_connected_iff_loops_nullhomotopic.mpr
    ⟨inferInstance,loop_nullhomotopic_of_step_killsPi1 T h⟩
end Poincare4D.BranchingWholeStageKill
