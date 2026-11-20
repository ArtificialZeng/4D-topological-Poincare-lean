import CorrectedStageR3
import Poincare4D.Freedman.Casson.TreeRealization.InfiniteCorrectedBlockCover

/-!
# LEAD-R16-AGY-B4B, module 2a: stage interior off `physicalBoundary`

Proves:
* `mem_stageSet_of_not_mem_levelSet`: every point of `Handle Q \ levelSet Q (m+1)` lies in `stageSet Q m`;
* `not_mem_levelSet_three_of_not_mem_physicalBoundary`: off `physicalBoundary Q 2`, a point of `Stage Q 2`
  avoids `InfiniteCorrected.levelSet Q 3`;
* `isOpen_compl_levelSet_three`, `compl_levelSet_three_subset_stageSet`.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
open Set Metric Topology
open scoped ContinuousMap
namespace Poincare4D.Row4Design.B4A
open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex childCount rootVertex)
open PlacementContractR3
open CassonDesignRealization.ArbitraryTree
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected
  (levelSet isClosed_levelSet antitone_levelSet block_not_mem_two_levels)

/-- Points of `Handle Q` outside `levelSet Q (m+1)` lie in `stageSet Q m`. -/
theorem mem_stageSet_of_not_mem_levelSet (Q : LevelTree) :
    ∀ (m : ℕ) {y : Handle Q}, y ∉ levelSet Q (m + 1) → y ∈ stageSet Q m
  | 0, y, hy => by
    have h0 : y ∈ region Q 0 (rootVertex Q) := ⟨y, rfl⟩
    rw [region_layer_cover Q 0 (rootVertex Q)] at h0
    rcases h0 with ⟨p, hp⟩ | h1
    · rw [stageSet, mem_iUnion]; refine ⟨0, ?_⟩
      rw [mem_iUnion]; exact ⟨rootVertex Q, p, hp⟩
    · exfalso
      obtain ⟨k, hk⟩ := mem_iUnion.mp h1
      apply hy; rw [levelSet, mem_iUnion]; exact ⟨(Q.children 0).symm ⟨rootVertex Q, k⟩, hk⟩
  | m + 1, y, hy => by
    by_cases hm : y ∈ levelSet Q (m + 1)
    · obtain ⟨v, hv⟩ := mem_iUnion.mp hm
      rw [region_layer_cover Q (m + 1) v] at hv
      rcases hv with ⟨p, hp⟩ | h2
      · rw [stageSet, mem_iUnion]; refine ⟨⟨m + 1, Nat.lt_succ_self _⟩, ?_⟩
        rw [mem_iUnion]; exact ⟨v, p, hp⟩
      · exfalso
        obtain ⟨k, hk⟩ := mem_iUnion.mp h2
        apply hy; rw [levelSet, mem_iUnion]; exact ⟨(Q.children (m + 1)).symm ⟨v, k⟩, hk⟩
    · exact stageSet_mono Q (Nat.le_succ m) (mem_stageSet_of_not_mem_levelSet Q m hm)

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
        exact CoreFramedTubeBridge.explicitAttachMap_mem_boundary _ _ _ a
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

end Poincare4D.Row4Design.B4A
