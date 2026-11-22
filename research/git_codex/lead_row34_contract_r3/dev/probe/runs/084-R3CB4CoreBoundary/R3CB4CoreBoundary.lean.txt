import R3CB4StageInterior
import R3CInhabit

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContinuousMap
namespace Poincare4D.Row34R3
open GlobalSelfPlumbing (Plane normalRadius portRadius)
open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex childCount)
open PlacementContractR3
open CassonDesignRealization.ArbitraryTree
  (nodeBlock region region_nested disjoint_regions block isClosedEmbedding_nodeBlock)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected
  (levelSet antitone_levelSet block_not_mem_two_levels adjacent_block_equal_iff)

/-- The actual core disk contacts its own block boundary only in the
center circle of the corrected attaching solid torus. -/
theorem coreDisk_boundary_center {n : ℕ} (s : Fin n → Bool) {x : Block s}
    (hx : x ∈ range (FiniteKinkCore.coreDisk s)) (hb : x ∈ FiniteKinkBoundary.boundarySet s) :
    ∃ z : sphere (0 : Plane) (FiniteKinkPorts.outerRadius n),
      x = FiniteCorrectedOuterMark.correctedMark s (z,GlobalPlumbingCore.normalZero) := by
  rw [FiniteKinkRetraction.range_coreDisk] at hx
  rcases hx with ⟨p, hp, rfl⟩ | ⟨⟨k,p⟩, hp, rfl⟩
  · have h0 : (p.2 : Plane) = 0 := hp
    have hbd := (FiniteKinkBoundary.outsideInclusion_mem_iff s p).mp hb
    have hlt : ‖(p.2 : Plane)‖ < normalRadius := by rw [h0,norm_zero]; norm_num [normalRadius]
    have hrad : ‖(p.1 : Plane)‖ = FiniteKinkPorts.outerRadius n :=
      le_antisymm (mem_closedBall_zero_iff.mp p.1.property.1) (le_of_not_gt (fun h => hbd ⟨h,hlt⟩))
    let z : sphere (0 : Plane) (FiniteKinkPorts.outerRadius n) := ⟨p.1.val,mem_sphere_zero_iff_norm.mpr hrad⟩
    refine ⟨z,?_⟩
    rw [FiniteCorrectedOuterMark.correctedMark_center]
    change FiniteKinkPlumbing.outsideInclusion s p =
      FiniteKinkPlumbing.outsideInclusion s (FiniteKinkPorts.outerMark (z,GlobalPlumbingCore.normalZero))
    apply congrArg (FiniteKinkPlumbing.outsideInclusion s)
    exact Prod.ext (Subtype.ext rfl) (Subtype.ext h0)
  · have hbd := (FiniteKinkBoundary.localBoundary_iff s ⟨k,p⟩).mp
      ((FiniteKinkBoundary.localsInclusion_mem_iff s ⟨k,p⟩).mp hb)
    have hax : p ∈ GlobalPlumbingCore.localAxes (s k) := hp
    rcases hax with h | h
    · rw [h, norm_zero] at hbd
      exfalso
      exact (by norm_num [normalRadius] : ¬ normalRadius ≤ 0) hbd.1
    · rw [h,norm_zero] at hbd
      exfalso
      exact (by norm_num [normalRadius] : ¬ normalRadius ≤ 0) hbd.2

theorem nodeBlock_same_depth_vertex {Q : LevelTree} {d : ℕ}
    {v w : Vertex Q d} {p : Block (Q.sign d v)} {q : Block (Q.sign d w)}
    (h : nodeBlock Q d v p = nodeBlock Q d w q) : v = w := by
  by_contra hv
  exact disjoint_left.mp (disjoint_regions Q d hv)
    ⟨block _ p,rfl⟩ ⟨block _ q,h.symm⟩

theorem nodeBlock_distant_ne {Q : LevelTree} {d e : ℕ} (hde : d+2 ≤ e)
    (v : Vertex Q d) (p : Block (Q.sign d v)) (w : Vertex Q e) (q : Block (Q.sign e w)) :
    nodeBlock Q d v p ≠ nodeBlock Q e w q := by
  intro h
  have he : nodeBlock Q e w q ∈ levelSet Q e :=
    mem_iUnion.mpr ⟨w,⟨block _ q,rfl⟩⟩
  exact block_not_mem_two_levels Q d v p (antitone_levelSet Q hde (h.symm ▸ he))

theorem nodeBlock_adjacent_parent {Q : LevelTree} {d : ℕ}
    {v : Vertex Q d} {w : Vertex Q (d+1)} {p : Block (Q.sign d v)}
    {q : Block (Q.sign (d+1) w)} (h : nodeBlock Q d v p = nodeBlock Q (d+1) w q) :
    v = (Q.children d w).1 := by
  by_contra hv
  exact disjoint_left.mp (disjoint_regions Q d hv) ⟨block _ p,rfl⟩
    (region_nested Q d w ⟨block _ q,h.symm⟩)

theorem nodeBlock_adjacent_boundary {Q : LevelTree} {d : ℕ}
    {v : Vertex Q d} {w : Vertex Q (d+1)} {p : Block (Q.sign d v)}
    {q : Block (Q.sign (d+1) w)} (h : nodeBlock Q d v p = nodeBlock Q (d+1) w q) :
    p ∈ FiniteKinkBoundary.boundarySet (Q.sign d v) ∧
      q ∈ FiniteKinkBoundary.boundarySet (Q.sign (d+1) w) := by
  have hv := nodeBlock_adjacent_parent h
  subst v
  obtain ⟨z,hp,hq⟩ := (adjacent_block_equal_iff Q d w p q).mp h
  constructor
  · rw [hp]
    exact CoreFramedTubeBridge.explicitAttachMap_mem_boundary (Q.sign d (Q.children d w).1)
      (fun _ => Q.kinkCount (d+1) w) (Q.children d w).2 z
  · rw [hq]
    rw [show FiniteCorrectedOuterMark.correctedMark (Q.sign (d+1) w) z =
      FiniteKinkPlumbing.outerMark (Q.sign (d+1) w) (FiniteCorrectedOuterMark.markingTwist _ z) from rfl]
    apply (FiniteKinkBoundary.outsideInclusion_mem_iff _ _).mpr
    intro hn
    exact (not_lt_of_ge (le_of_eq (mem_sphere_zero_iff_norm.mp
      (FiniteCorrectedOuterMark.markingTwist (Q.sign (d+1) w) z).1.property).symm)) hn.1

/-- A point in the interior of its block cannot acquire a physical boundary
from another block of the same corrected finite stage. -/
theorem blockIn_off_physical_of_off_block {Q : LevelTree} {m d : ℕ} (hd : d ≤ m) (v : Vertex Q d)
    (p : Block (Q.sign d v)) (hp : p ∉ FiniteKinkBoundary.boundarySet (Q.sign d v)) :
    blockIn Q m d hd v p ∉ physicalBoundary Q m := by
  intro h
  obtain ⟨i,hb⟩ := mem_iUnion.mp h.1
  obtain ⟨w,q,hq,heqStage⟩ := mem_iUnion.mp hb
  rcases i with ⟨e,he⟩
  have heq : nodeBlock Q e w q = nodeBlock Q d v p := congrArg Subtype.val heqStage
  by_cases h₀ : e = d
  · subst e
    have hv := nodeBlock_same_depth_vertex heq
    subst w
    exact hp ((isClosedEmbedding_nodeBlock Q d v).injective heq ▸ hq)
  by_cases h₁ : e = d+1
  · subst e
    exact hp (nodeBlock_adjacent_boundary heq.symm).1
  by_cases h₂ : d = e+1
  · subst d
    exact hp (nodeBlock_adjacent_boundary heq).2
  by_cases h₃ : e < d
  · exact nodeBlock_distant_ne (d := e) (e := d) (by omega) w q v p heq
  · exact nodeBlock_distant_ne (d := d) (e := e) (by omega) v p w q heq.symm

end Poincare4D.Row34R3
