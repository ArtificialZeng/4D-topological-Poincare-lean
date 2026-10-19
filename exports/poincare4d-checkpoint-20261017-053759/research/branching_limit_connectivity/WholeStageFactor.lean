import Poincare4D.InfiniteBranchingTower
import Poincare4D.StagePathConnected
import Poincare4D.TowerLimitConnectivity

/-! Compact maps and actual paths in the genuine infinite branching quotient.
The complete finite stages, rather than disconnected frontier Sigma spaces
or unproved connected trace complements, supply the paths. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.InfiniteBranchingConnectivity
open Set Topology
open FiniteBranchingPlumbingTower (LevelTree)
open InfiniteBranchingPlumbingTower
open BranchingTowerConnectivity
universe u

/-- Compact-source maps factor continuously and pointwise through a genuine
complete compact stage, retaining its original inclusion into the limit. -/
theorem exists_wholeStage_factor (T:LevelTree)
    {K:Type u} [TopologicalSpace K] [CompactSpace K] (f:C(K,Limit T)) :
    ∃ n, ∃ g:C(K,FiniteBranchingPlumbingTower.Stage T n),
      ∀ x, wholeInclusion T n (g x)=f x := by
  obtain ⟨n,g,hg⟩:=TowerLimitConnectivity.exists_continuousMap_stage_factor (system T) f
  refine ⟨n,(⟨Subtype.val,continuous_subtype_val⟩:
    C(OpenStage T n,FiniteBranchingPlumbingTower.Stage T n)).comp g,?_⟩
  intro x
  exact (wholeInclusion_restrict T n (g x)).trans (hg x)

/-- Every two actual limit points are joined through one complete stage.
No connectedness of the open trace complements is assumed. -/
instance limitPathConnected (T:LevelTree) : PathConnectedSpace (Limit T) := by
  refine ⟨⟨wholeInclusion T 0 (Classical.choice (PathConnectedSpace.nonempty
    (X:=FiniteBranchingPlumbingTower.Stage T 0)))⟩,?_⟩
  intro x y
  let f:C(Bool,Limit T):=⟨fun b=>if b then x else y,continuous_of_discreteTopology⟩
  obtain ⟨n,g,hg⟩:=exists_wholeStage_factor T f
  exact ⟨((stagePath T n (g true) (g false)).map (wholeInclusion T n).continuous).cast
    (hg true).symm (hg false).symm⟩

/-- A based loop in the limit is the included image of an actual based
loop in a complete finite stage, with its endpoints checked by injectivity. -/
theorem exists_wholeStage_loop_factor (T:LevelTree) (x:Limit T) (p:Path x x) :
    ∃ n, ∃ a:FiniteBranchingPlumbingTower.Stage T n, ∃ q:Path a a,
      ∃ h:x=wholeInclusion T n a,
        (q.map (wholeInclusion T n).continuous).cast h h=p := by
  obtain ⟨n,g,hg⟩:=exists_wholeStage_factor T p.toContinuousMap
  have hend:g 1=g 0:=by
    apply injective_wholeInclusion T n
    rw [hg,hg]
    exact p.target.trans p.source.symm
  let q:Path (g 0) (g 0):=⟨g,rfl,hend⟩
  have hx:x=wholeInclusion T n (g 0):=(hg 0).trans p.source |>.symm
  refine ⟨n,g 0,q,hx,?_⟩
  ext t
  exact hg t
end Poincare4D.InfiniteBranchingConnectivity
