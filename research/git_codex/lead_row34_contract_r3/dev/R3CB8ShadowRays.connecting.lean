import R3CB4CoreBoundary
import SBA5OpenSeamsR2
import R3CCollarPushWitness
import R3v2Transfer

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 280000
set_option profiler true
set_option maxRecDepth 4096
open Set Metric Topology
open scoped ContinuousMap

namespace Poincare4D.Row34R31
open Thm51Rows34
open Thm51Rows34.R2 (AnnulusCircle r2_spines_eq)
open PlacementContractR3 SmoothStageLead
open FiniteBranchingPlumbingTower (LevelTree PortIndex childCount rootVertex)
open CassonDesignRealization.ArbitraryTree (nodeBlock)
open Row34R3 (nodeBlock_distant_ne nodeBlock_same_depth_vertex
  blockIn_off_physical_of_off_block last_generator_physicalBoundary)

private abbrev d3 : Fin 4 := 3

/-- The actual mapping cylinder in the last old block, with no choice of a
parametrization of the outer generator. Height one is the physical boundary. -/
def shadowRay (Q : LevelTree) (a : PortIndex Q 3) :
    C(AnnulusCircle Q a × unitInterval, Stage Q 3) :=
  (blockIn Q 3 3 le_rfl a.1).comp (connecting (SpinesR3Assembly.finiteSpines Q 4) d3 a)

theorem shadowRay_top (Q : LevelTree) (a : PortIndex Q 3) (z : AnnulusCircle Q a) :
    shadowRay Q a (z,1) = blockIn Q 3 3 le_rfl a.1 (generatorCircle Q 3 a z) :=
  by
    change blockIn Q 3 3 le_rfl a.1
      (connecting (SpinesR3Assembly.finiteSpines Q 4) d3 a (z,(1 : unitInterval))) = _
    exact congrArg (fun y : Block (Q.sign 3 a.1) => blockIn Q 3 3 le_rfl a.1 y)
      (SpinesR3Assembly.connecting_one Q 4 d3 a z)

theorem shadowRay_top_outside {Q T : LevelTree} (I : InternalTower Q 3 T 3)
    (a : PortIndex Q 3) (z : AnnulusCircle Q a) : shadowRay Q a (z,1) ∉ range I.into := by
  rw [shadowRay_top]
  intro hi
  have hb := last_generator_physicalBoundary Q 3 a z
  obtain ⟨w,hw⟩ := I.boundary_meet ▸ (show
    blockIn Q 3 3 le_rfl a.1 (generatorCircle Q 3 a z) ∈
      range I.into ∩ physicalBoundary Q 3 from ⟨hi,hb⟩)
  exact nodeBlock_distant_ne (d := 0) (e := 3) (by decide) (rootVertex Q) _ a.1 _
    (congrArg Subtype.val hw)

theorem shadowRay_off_boundary (Q : LevelTree) (a : PortIndex Q 3)
    (p : AnnulusCircle Q a × unitInterval) (ht : (p.2 : ℝ) < 1) :
    shadowRay Q a p ∉ physicalBoundary Q 3 := by
  apply blockIn_off_physical_of_off_block le_rfl a.1
  let s := Q.sign 3 a.1
  let c := childCount Q 3 a
  let mark : FiniteKinkPorts.OuterTorus c := (p.1,GlobalPlumbingCore.normalZero)
  let x := CoreFramedTubeBridge.explicitAttachMap s (fun _ => c) a.2 mark
  have hb : x ∈ FiniteKinkBoundary.boundarySet s :=
    CoreFramedTubeBridge.explicitAttachMap_mem_boundary s (fun _ => c) a.2 mark
  have hn (b : FiniteKinkPorts.OuterTorus (Q.kinkCount 3 a.1)) :
      x ≠ FiniteKinkPlumbing.outerMark s b :=
    ThreeStageMeridian.explicitAttach_ne_outerMark s c a.2 mark b
  have htrack : connecting (carriedSpines Q 4) d3 a p =
      FiniteKinkRetraction.homotopyFun s (unitInterval.symm p.2,x) :=
    connecting_track Q 4 d3 a p.1 p.2
  rw [← r2_spines_eq]
  change connecting (carriedSpines Q 4) d3 a p ∉ FiniteKinkBoundary.boundarySet s
  intro h
  have h₀ : (0 : ℝ) < ((unitInterval.symm p.2) : ℝ) := by
    change 0 < 1 - (p.2 : ℝ)
    linarith
  exact (ThreeStageMeridian.track_props s x hb hn (unitInterval.symm p.2)).2 h₀ (htrack ▸ h)

private theorem ray_product (Q : LevelTree) (a : PortIndex Q 3)
    (p : AnnulusCircle Q a × unitInterval) :
    connecting (SpinesR3Assembly.finiteSpines Q 4) d3 a p =
      BlockSpineConstruction.cylinderProductCandidate (Q.sign 3 a.1)
        ((SpinesR3Assembly.finiteSpines Q 4).edge d3 a p.1,p.2) := rfl

private theorem ray_read_same_block {Q : LevelTree} {v : FiniteBranchingPlumbingTower.Vertex Q 3}
    {k l : Fin (Q.kinkCount 3 v)} {p : AnnulusCircle Q ⟨v,k⟩ × unitInterval}
    {q : AnnulusCircle Q ⟨v,l⟩ × unitInterval} (hp : 0 < (p.2 : ℝ))
    (h : shadowRay Q ⟨v,k⟩ p = shadowRay Q ⟨v,l⟩ q) :
    p.2 = q.2 ∧ generatorCircle Q 3 ⟨v,k⟩ p.1 = generatorCircle Q 3 ⟨v,l⟩ q.1 := by
  change blockIn Q 3 3 le_rfl v (connecting (SpinesR3Assembly.finiteSpines Q 4) d3 ⟨v,k⟩ p) =
    blockIn Q 3 3 le_rfl v (connecting (SpinesR3Assembly.finiteSpines Q 4) d3 ⟨v,l⟩ q) at h
  have he := SmoothStageLead.blockIn_injective Q 3 3 le_rfl v h
  rw [ray_product,ray_product] at he
  have htime := congrArg (BlockSpineConstruction.height (Q.sign 3 v)) he
  rw [BlockSpineConstruction.height_product,BlockSpineConstruction.height_product] at htime
  rcases p with ⟨z,t⟩
  rcases q with ⟨y,u⟩
  have htu : t = u := Subtype.ext htime
  subst u
  let D := SpinesR3Assembly.finiteSpines Q 4
  let ep := D.edge d3 ⟨v,k⟩ z
  let eq := D.edge d3 ⟨v,l⟩ y
  have hg := BlockSpineConstruction.run_injective_positive (Q.sign 3 v) t hp
    ep.val eq.val ep.property eq.property he
  exact ⟨rfl,(D.edge_eq _ _ _).symm.trans (hg.trans (D.edge_eq _ _ _))⟩

theorem shadowRay_injective_positive {Q : LevelTree} {a : PortIndex Q 3}
    {p q : AnnulusCircle Q a × unitInterval} (hp : 0 < (p.2 : ℝ))
    (h : shadowRay Q a p = shadowRay Q a q) : p = q := by
  rcases a with ⟨v,k⟩
  obtain ⟨ht,hz⟩ := ray_read_same_block hp h
  have he := (CoreFramedTubeBridge.isClosedEmbedding_explicitAttachMap (Q.sign 3 v)
    (fun j => childCount Q 3 ⟨v,j⟩) k).injective hz
  have hz' : p.1 = q.1 := congrArg
    (fun x : FiniteKinkPorts.OuterTorus (childCount Q 3 ⟨v,k⟩) => x.1) he
  exact Prod.ext hz' ht

theorem shadowRay_distinct_ports {Q : LevelTree} {a b : PortIndex Q 3}
    {p : AnnulusCircle Q a × unitInterval} {q : AnnulusCircle Q b × unitInterval}
    (hp : 0 < (p.2 : ℝ)) (h : shadowRay Q a p = shadowRay Q b q) : a = b := by
  have hv : a.1 = b.1 := nodeBlock_same_depth_vertex (congrArg Subtype.val h)
  rcases a with ⟨v,k⟩
  rcases b with ⟨w,l⟩
  change v = w at hv
  subst w
  obtain ⟨_,hg⟩ := ray_read_same_block hp h
  by_contra hne
  have hkl : k ≠ l := fun e => hne (by cases e; rfl)
  exact disjoint_left.mp (CoreFramedTubeBridge.disjoint_explicitAttachMaps (Q.sign 3 v)
    (fun j => childCount Q 3 ⟨v,j⟩) hkl)
    ⟨(p.1,GlobalPlumbingCore.normalZero),rfl⟩
    ⟨(q.1,GlobalPlumbingCore.normalZero),hg.symm⟩

/-- The shell exists in every actual collar, even before the lower cut is chosen. -/
theorem shadowRay_outside_shell {Q T : LevelTree} (I : InternalTower Q 3 T 3)
    (a : PortIndex Q 3) :
    ∃ U : Set unitInterval, IsOpen U ∧ 1 ∈ U ∧
      ∀ z (t : unitInterval), t ∈ U → shadowRay Q a (z,t) ∉ range I.into := by
  let V := shadowRay Q a ⁻¹' (range I.into)ᶜ
  have hV : IsOpen V := (isCompact_range I.into.continuous).isClosed.isOpen_compl.preimage
    (shadowRay Q a).continuous
  have htop : (univ : Set (AnnulusCircle Q a)) ×ˢ ({1} : Set unitInterval) ⊆ V := by
    rintro ⟨z,t⟩ ⟨_,ht⟩
    have e : t = 1 := ht
    subst t
    exact shadowRay_top_outside I a z
  obtain ⟨W,U,_,hU,hW,hOne,hWU⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hV htop
  exact ⟨U,hU,hOne (mem_singleton 1),fun z t ht => hWU ⟨hW (mem_univ z),ht⟩⟩

end Poincare4D.Row34R31
