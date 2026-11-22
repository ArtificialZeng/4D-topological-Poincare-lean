import R3CB8ShadowRays
import SpineFaithful

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 280000
set_option maxRecDepth 1024
open Set Metric Topology
open scoped ContinuousMap

namespace Poincare4D.Row34R31
open Thm51Rows34
open Thm51Rows34.R2 (AnnulusCircle)
open PlacementContractR3 SmoothStageLead
open FiniteBranchingPlumbingTower (LevelTree PortIndex childCount rootVertex)
open CassonDesignRealization.ArbitraryTree (nodeBlock)
open Row34R3 (nodeBlock_distant_ne nodeBlock_same_depth_vertex
  blockIn_off_physical_of_off_block last_generator_physicalBoundary)

private theorem ray_read_same_block {Q : LevelTree} {v : FiniteBranchingPlumbingTower.Vertex Q 3}
    {k l : Fin (Q.kinkCount 3 v)} {p : AnnulusCircle Q ⟨v,k⟩ × unitInterval}
    {q : AnnulusCircle Q ⟨v,l⟩ × unitInterval} (hp : 0 < (p.2 : ℝ))
    (h : shadowRay Q ⟨v,k⟩ p = shadowRay Q ⟨v,l⟩ q) :
    p.2 = q.2 ∧ generatorCircle Q 3 ⟨v,k⟩ p.1 = generatorCircle Q 3 ⟨v,l⟩ q.1 := by
  change blockIn Q 3 3 le_rfl v (shadowBlockRay Q ⟨v,k⟩ p) =
    blockIn Q 3 3 le_rfl v (shadowBlockRay Q ⟨v,l⟩ q) at h
  have he := SmoothStageLead.blockIn_injective Q 3 3 le_rfl v h
  let t := unitInterval.symm p.2
  let u := unitInterval.symm q.2
  let x := generatorCircle Q 3 ⟨v,k⟩ p.1
  let y := generatorCircle Q 3 ⟨v,l⟩ q.1
  change FiniteKinkRetraction.homotopyFun (Q.sign 3 v) (t,x) =
    FiniteKinkRetraction.homotopyFun (Q.sign 3 v) (u,y) at he
  have ht : (t : ℝ) < 1 := by
    change 1 - (p.2 : ℝ) < 1
    linarith
  have hu : (u : ℝ) < 1 := by
    apply lt_of_le_of_ne u.property.2
    intro hu
    have heq : u = (1 : unitInterval) := Subtype.ext hu
    have hcore := FiniteKinkRetraction.homotopyFun_one_mem_core (Q.sign 3 v) y
    rw [← heq,← he] at hcore
    exact (ThreeStageMeridian.track_props (Q.sign 3 v) x
      (shadowCenter_on_block_boundary ⟨v,k⟩ p.1) (shadowCenter_not_outer ⟨v,k⟩ p.1) t).1 ht hcore
  obtain ⟨htime,hxy⟩ := ThreeStageMeridian.track_injective (Q.sign 3 v) x y
    (shadowCenter_on_block_boundary ⟨v,k⟩ p.1) (shadowCenter_on_block_boundary ⟨v,l⟩ q.1)
    (shadowCenter_not_outer ⟨v,k⟩ p.1) (shadowCenter_not_outer ⟨v,l⟩ q.1) t u ht hu he
  exact ⟨unitInterval.symmHomeomorph.injective htime,hxy⟩

theorem shadowRay_injective_positive {Q : LevelTree} {a : PortIndex Q 3}
    {p q : AnnulusCircle Q a × unitInterval} (hp : 0 < (p.2 : ℝ))
    (h : shadowRay Q a p = shadowRay Q a q) : p = q := by
  rcases a with ⟨v,k⟩
  obtain ⟨ht,hz⟩ := ray_read_same_block (Q := Q) (v := v) hp h
  have he := (CoreFramedTubeBridge.isClosedEmbedding_explicitAttachMap (Q.sign 3 v)
    (fun j => childCount Q 3 ⟨v,j⟩) k).injective hz
  have hz' : p.1 = q.1 := congrArg
    (fun x : FiniteKinkPorts.OuterTorus (childCount Q 3 ⟨v,k⟩) => x.1) he
  exact Prod.ext hz' ht

theorem shadowRay_distinct_ports {Q : LevelTree} {a b : PortIndex Q 3}
    {p : AnnulusCircle Q a × unitInterval} {q : AnnulusCircle Q b × unitInterval}
    (hp : 0 < (p.2 : ℝ)) (h : shadowRay Q a p = shadowRay Q b q) : a = b := by
  have H : nodeBlock Q 3 a.1 (shadowBlockRay Q a p) =
      nodeBlock Q 3 b.1 (shadowBlockRay Q b q) := congrArg (fun x : Stage Q 3 => x.val) h
  have hv : a.1 = b.1 := nodeBlock_same_depth_vertex (Q := Q) (d := 3) H
  rcases a with ⟨v,k⟩
  rcases b with ⟨w,l⟩
  change v = w at hv
  subst w
  obtain ⟨_,hg⟩ := ray_read_same_block (Q := Q) (v := v) hp h
  by_contra hne
  have hkl : k ≠ l := fun e => hne (by cases e; rfl)
  exact disjoint_left.mp (CoreFramedTubeBridge.disjoint_explicitAttachMaps (Q.sign 3 v)
    (fun j => childCount Q 3 ⟨v,j⟩) hkl)
    ⟨(p.1,GlobalPlumbingCore.normalZero),rfl⟩
    ⟨(q.1,GlobalPlumbingCore.normalZero),hg.symm⟩

end Poincare4D.Row34R31
