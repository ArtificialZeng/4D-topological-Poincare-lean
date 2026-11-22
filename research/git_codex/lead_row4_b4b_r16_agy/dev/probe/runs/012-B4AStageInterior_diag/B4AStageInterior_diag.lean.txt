import B4AStatements
import Mathlib.Topology.Maps.Proper.Basic

/-!
# LEAD-R16-AGY-B4B, module 2a: stage interior off `physicalBoundary` and closedness of moved cores

Proves:
* `mem_stageSet_of_not_mem_levelSet`: every point of `Handle Q \ levelSet Q (m+1)` lies in `stageSet Q m`;
* `not_mem_levelSet_three_of_not_mem_physicalBoundary`: off `physicalBoundary Q 2`, a point of `Stage Q 2`
  avoids `InfiniteCorrected.levelSet Q 3`;
* `isOpen_compl_levelSet_three`, `compl_levelSet_three_subset_stageSet`;
* `isClosed_movedUnion`: `⋃ a, range (M.core a)` is closed in `Complement Q`.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option trace.profiler true
set_option synthInstance.maxSize 4096
open Set Metric Topology
open scoped ContinuousMap
namespace Poincare4D.Row4Design.B4A
open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex childCount rootVertex)
open PlacementContractR3
open CassonDesignRealization.ArbitraryTree
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected
  (levelSet isClosed_levelSet antitone_levelSet block_not_mem_two_levels)
open Poincare4D.Thm51Rows34 Poincare4D.Thm51Rows34.R2 Poincare4D.Row4Design

/-- The union of the moved cores inside `Complement Q`. -/
def movedUnion {Q : LevelTree} {E : Row3Geometry Q} (M : MovedCores E) : Set (Complement Q) :=
  ⋃ a : PortIndex Q 1, range (M.core a)

/-- Points of `Handle Q` outside `levelSet Q (m+1)` lie in `stageSet Q m`. -/
theorem mem_stageSet_of_not_mem_levelSet (Q : LevelTree) :
    ∀ (m : ℕ) {y : Handle Q}, y ∉ levelSet Q (m + 1) → y ∈ stageSet Q m
  | 0, y, hy => by
    have h0 : y ∈ region Q 0 (rootVertex Q) := ⟨y, rfl⟩
    rw [region_layer_cover Q 0 (rootVertex Q)] at h0
    rcases h0 with ⟨p, rfl⟩ | h1
    · exact mem_iUnion.mpr ⟨0, mem_iUnion.mpr ⟨rootVertex Q, p, rfl⟩⟩
    · exfalso
      obtain ⟨k, hk⟩ := mem_iUnion.mp h1
      exact hy (mem_iUnion.mpr ⟨(Q.children 0).symm ⟨rootVertex Q, k⟩, hk⟩)
  | m + 1, y, hy => by
    by_cases hm : y ∈ levelSet Q (m + 1)
    · obtain ⟨v, hv⟩ := mem_iUnion.mp hm
      rw [region_layer_cover Q (m + 1) v] at hv
      rcases hv with ⟨p, rfl⟩ | h2
      · exact mem_iUnion.mpr ⟨⟨m + 1, Nat.lt_succ_self _⟩, mem_iUnion.mpr ⟨v, p, rfl⟩⟩
      · exfalso
        obtain ⟨k, hk⟩ := mem_iUnion.mp h2
        exact hy (mem_iUnion.mpr ⟨(Q.children (m + 1)).symm ⟨v, k⟩, hk⟩)
    · exact stageSet_mono Q (Nat.le_succ m) (mem_stageSet_of_not_mem_levelSet Q m hm)

/-- Every point of `Stage Q 2` off `physicalBoundary Q 2` avoids `levelSet Q 3`. -/
theorem not_mem_levelSet_three_of_not_mem_physicalBoundary (Q : LevelTree) (x : Stage Q 2)
    (hx : x ∉ physicalBoundary Q 2) : x.val ∉ levelSet Q 3 := by
  intro h3
  apply hx
  refine ⟨?_, ?_⟩
  · obtain ⟨w, hw⟩ := mem_iUnion.mp h3
    obtain ⟨d, hd⟩ := mem_iUnion.mp x.property
    obtain ⟨v, p, hp⟩ := mem_iUnion.mp hd
    rcases d with ⟨_ | _ | _ | k, hk⟩
    · exact False.elim (block_not_mem_two_levels Q 0 v p
        (antitone_levelSet Q (by omega : 2 ≤ 3) (hp ▸ h3)))
    · exact False.elim (block_not_mem_two_levels Q 1 v p (hp ▸ h3))
    · have hvp : (Q.children 2 w).1 = v := by
        by_contra hne
        have h1 : x.val ∈ region Q 2 (Q.children 2 w).1 := region_nested Q 2 w hw
        have h2 : x.val ∈ region Q 2 v := ⟨CassonDesignRealization.ArbitraryFinite.block (Q.sign 2 v) p, hp⟩
        exact disjoint_left.mp (disjoint_regions Q 2 hne) h1 h2
      subst hvp
      have hmem : nodeBlock Q 2 (Q.children 2 w).1 p ∈ region Q 3 w := hp ▸ hw
      obtain ⟨a, ha⟩ := (node_overlap Q 2 w p).mp hmem
      have hbd : p ∈ FiniteKinkBoundary.boundarySet (Q.sign 2 (Q.children 2 w).1) := by
        rw [← ha]
        exact CoreFramedTubeBridge.explicitAttachMap_mem_boundary _ _ _ a
      exact mem_iUnion.mpr ⟨⟨2, by decide⟩, mem_iUnion.mpr ⟨(Q.children 2 w).1, p, hbd, Subtype.ext hp⟩⟩
    · omega
  · intro hos
    obtain ⟨d, hd⟩ := mem_iUnion.mp hos
    obtain ⟨a, q, hq⟩ := mem_iUnion.mp hd
    let pt := CoreFramedTubeBridge.explicitAttachMap (Q.sign d.val a.1)
      (fun k => childCount Q d.val ⟨a.1, k⟩) a.2 (fullParameter (childCount Q d.val a) q)
    have hval : nodeBlock Q d.val a.1 pt = x.val := congrArg Subtype.val hq
    rcases d with ⟨_ | _ | k, hk⟩
    · exact block_not_mem_two_levels Q 0 a.1 pt (antitone_levelSet Q (by omega : 2 ≤ 3) (hval ▸ h3))
    · exact block_not_mem_two_levels Q 1 a.1 pt (hval ▸ h3)
    · omega

theorem isOpen_compl_levelSet_three (Q : LevelTree) : IsOpen (levelSet Q 3)ᶜ :=
  (isClosed_levelSet Q 3).isOpen_compl

theorem compl_levelSet_three_subset_stageSet (Q : LevelTree) : (levelSet Q 3)ᶜ ⊆ stageSet Q 2 :=
  fun _ hy => mem_stageSet_of_not_mem_levelSet Q 2 hy

/-- The union of the moved cores is closed in `Complement Q`. -/
theorem isClosed_movedUnion {Q : LevelTree} {E : Row3Geometry Q} (M : MovedCores E) :
    IsClosed (movedUnion M) :=
  isClosed_iUnion_of_finite fun a => (M.core_proper a).isClosedMap.isClosed_range

end Poincare4D.Row4Design.B4A
