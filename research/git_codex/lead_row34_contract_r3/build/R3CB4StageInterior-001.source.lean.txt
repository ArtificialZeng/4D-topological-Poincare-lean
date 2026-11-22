import CorrectedStageR3
import Poincare4D.Freedman.Casson.TreeRealization.InfiniteCorrectedBlockCover


noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
open Set Metric Topology
open scoped ContinuousMap
namespace Poincare4D.Row34R3
open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex childCount rootVertex)
open PlacementContractR3
open CassonDesignRealization.ArbitraryTree
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected
  (levelSet isClosed_levelSet antitone_levelSet block_not_mem_two_levels exists_block_of_not_mem_level)

/-- Points of `Handle Q` outside `levelSet Q (m+1)` lie in `stageSet Q m`. -/
theorem mem_stageSet_of_not_mem_levelSet (Q : LevelTree) (m : ℕ) {y : Handle Q}
    (h : y ∉ levelSet Q (m+1)) : y ∈ stageSet Q m := by
  obtain ⟨d, v, p, hp⟩ := exists_block_of_not_mem_level Q (m+1) h
  have hv : nodeBlock Q d v p ∈ region Q d v := ⟨block _ p, rfl⟩
  have hd : d ≤ m := by
    by_contra h'
    apply h
    exact antitone_levelSet Q (by omega : m+1 ≤ d) (mem_iUnion.mpr ⟨v, hp ▸ hv⟩)
  exact mem_iUnion.mpr ⟨⟨d, Nat.lt_succ_of_le hd⟩, mem_iUnion.mpr ⟨v, ⟨p, hp⟩⟩⟩

private theorem not_mem_levelSet_succ (Q : LevelTree) (m : ℕ) (x : Stage Q m)
    (hx : x ∉ physicalBoundary Q m) : x.val ∉ levelSet Q (m + 1) := by
  intro h3
  apply hx
  refine ⟨?_, ?_⟩
  · obtain ⟨w, hw⟩ := mem_iUnion.mp h3
    obtain ⟨⟨d, hd_lt⟩, hd⟩ := mem_iUnion.mp x.property
    obtain ⟨v, p, hp⟩ := mem_iUnion.mp hd
    by_cases hdm : d = m
    · subst hdm
      have hvp : (Q.children d w).1 = v := by
        by_contra hne
        have h1 : x.val ∈ region Q d (Q.children d w).1 := region_nested Q d w hw
        have h2 : x.val ∈ region Q d v := by rw [region_layer_cover Q d v]; exact Or.inl ⟨p, hp⟩
        exact disjoint_left.mp (disjoint_regions Q d hne) h1 h2
      subst hvp
      have hmem : nodeBlock Q d (Q.children d w).1 p ∈ region Q (d + 1) w := by rw [hp]; exact hw
      obtain ⟨a, ha⟩ := (node_overlap Q d w p).mp hmem
      have hbd : p ∈ FiniteKinkBoundary.boundarySet (Q.sign d (Q.children d w).1) := by
        rw [← ha]
        exact CoreFramedTubeBridge.explicitAttachMap_mem_boundary
          (Q.sign d (Q.children d w).1) (fun _ => Q.kinkCount (d+1) w) (Q.children d w).2 a
      rw [blockBoundary, mem_iUnion]; refine ⟨⟨d, hd_lt⟩, ?_⟩
      rw [mem_iUnion]; exact ⟨(Q.children d w).1, p, hbd, Subtype.ext hp⟩
    · have hle : d + 2 ≤ m + 1 := by omega
      have hmem : nodeBlock Q d v p ∈ levelSet Q (d + 2) :=
        antitone_levelSet Q hle (by rw [hp]; exact h3)
      exact False.elim (block_not_mem_two_levels Q d v p hmem)
  · intro hos
    obtain ⟨d, hd⟩ := mem_iUnion.mp hos
    obtain ⟨a, q, hq⟩ := mem_iUnion.mp hd
    let pt := CoreFramedTubeBridge.explicitAttachMap (Q.sign d.val a.1)
      (fun k => childCount Q d.val ⟨a.1, k⟩) a.2 (fullParameter (childCount Q d.val a) q)
    have hval : nodeBlock Q d.val a.1 pt = x.val := congrArg Subtype.val hq
    have hle : d.val + 2 ≤ m + 1 := by omega
    exact block_not_mem_two_levels Q d.val a.1 pt
      (antitone_levelSet Q hle (by rw [hval]; exact h3))

/-- Every point of `Stage Q 2` off `physicalBoundary Q 2` avoids `levelSet Q 3`. -/
theorem not_mem_levelSet_three_of_not_mem_physicalBoundary (Q : LevelTree) (x : Stage Q 2)
    (hx : x ∉ physicalBoundary Q 2) : x.val ∉ levelSet Q 3 :=
  not_mem_levelSet_succ Q 2 x hx

theorem isOpen_compl_levelSet_three (Q : LevelTree) : IsOpen (levelSet Q 3)ᶜ :=
  (isClosed_levelSet Q 3).isOpen_compl

theorem compl_levelSet_three_subset_stageSet (Q : LevelTree) : (levelSet Q 3)ᶜ ⊆ stageSet Q 2 :=
  fun _ hy => mem_stageSet_of_not_mem_levelSet Q 2 hy

end Poincare4D.Row34R3
