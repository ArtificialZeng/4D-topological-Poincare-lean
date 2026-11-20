import B4XNative

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.VAX
open Set Topology
open PlacementContractR3
open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex)
open CassonDesignRealization.ArbitraryTree
  (nodeBlock isClosedEmbedding_nodeBlock disjoint_regions region_nested block actualRegions)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected
  (adjacent_block_equal_iff levelSet block_not_mem_two_levels antitone_levelSet
   locallyFinite_blocks Index blockMap blocks_cover block_not_mem_limit)

private theorem no_parent_eq {Q : LevelTree} (d : ℕ) (v : Vertex Q (d+1))
    (p : Block (Q.sign (d+1) v)) (w : Vertex Q d) (q : Block (Q.sign d w))
    (hin : p ∉ range (FiniteCorrectedOuterMark.correctedMark (Q.sign (d+1) v))) :
    nodeBlock Q d w q ≠ nodeBlock Q (d+1) v p := by
  intro he
  by_cases hw : w = (Q.children d v).1
  · subst w
    obtain ⟨a,_,ha⟩ := (adjacent_block_equal_iff Q d v q p).mp he
    exact hin ⟨a,ha.symm⟩
  · exact disjoint_left.mp (disjoint_regions Q d hw)
      ⟨block (Q.sign d w) q,rfl⟩ (region_nested Q d v ⟨block (Q.sign (d+1) v) p,he.symm⟩)

private theorem no_child_eq {Q : LevelTree} (d : ℕ) (v : Vertex Q d)
    (p : Block (Q.sign d v)) (w : Vertex Q (d+1)) (q : Block (Q.sign (d+1) w))
    (hout : ∀ count j, p ∉ range (CoreFramedTubeBridge.explicitAttachMap (Q.sign d v) count j)) :
    nodeBlock Q d v p ≠ nodeBlock Q (d+1) w q := by
  intro he
  by_cases hv : v = (Q.children d w).1
  · subst v
    obtain ⟨a,ha,_⟩ := (adjacent_block_equal_iff Q d w p q).mp he
    exact hout (fun _ => Q.kinkCount (d+1) w) (Q.children d w).2 ⟨a,ha.symm⟩
  · exact disjoint_left.mp (disjoint_regions Q d hv)
      ⟨block (Q.sign d v) p,rfl⟩ (region_nested Q d w ⟨block (Q.sign (d+1) w) q,he.symm⟩)

private theorem no_distant_eq {Q : LevelTree} {d e : ℕ} (hde : d+2 ≤ e)
    (v : Vertex Q d) (p : Block (Q.sign d v)) (w : Vertex Q e) (q : Block (Q.sign e w)) :
    nodeBlock Q d v p ≠ nodeBlock Q e w q := by
  intro he
  have hm := antitone_levelSet Q hde
    (mem_iUnion.mpr ⟨w,⟨block (Q.sign e w) q,rfl⟩⟩ : nodeBlock Q e w q ∈ levelSet Q e)
  exact block_not_mem_two_levels Q d v p (he ▸ hm)

private theorem otherBlock_misses {Q : LevelTree} {d : ℕ} {v : Vertex Q d}
    (p : Block (Q.sign d v))
    (hin : p ∉ range (FiniteCorrectedOuterMark.correctedMark (Q.sign d v)))
    (hout : ∀ count j, p ∉ range (CoreFramedTubeBridge.explicitAttachMap (Q.sign d v) count j))
    (a : Index Q) (ha : a ≠ ⟨d,v⟩) (q : Block (Q.sign a.1 a.2)) :
    nodeBlock Q a.1 a.2 q ≠ nodeBlock Q d v p := by
  rcases a with ⟨e,w⟩
  by_cases he : e = d
  · subst e
    have hw : w ≠ v := fun h => ha (by cases h; rfl)
    intro h
    exact disjoint_left.mp (disjoint_regions Q d hw)
      ⟨block (Q.sign d w) q,rfl⟩ ⟨block (Q.sign d v) p,h.symm⟩
  by_cases hp : d = e+1
  · subst d
    exact no_parent_eq e v p w q hin
  by_cases hc : e = d+1
  · subst e
    exact (no_child_eq d v p w q hout).symm
  by_cases hlt : d < e
  · exact (no_distant_eq (by omega : d+2 ≤ e) v p w q).symm
  · exact no_distant_eq (by omega : e+2 ≤ d) w q v p

/-- Away from the actual incoming and outgoing seam marks, the selected block
contains a neighborhood of its point in the full original handle. -/
theorem resident_nodeBlock {Q : LevelTree} {d : ℕ} {v : Vertex Q d}
    (p : Block (Q.sign d v))
    (hin : p ∉ range (FiniteCorrectedOuterMark.correctedMark (Q.sign d v)))
    (hout : ∀ count j, p ∉ range (CoreFramedTubeBridge.explicitAttachMap (Q.sign d v) count j)) :
    nodeBlock Q d v p ∈ interior (range (nodeBlock Q d v)) := by
  classical
  let a : Index Q := ⟨d,v⟩
  let U := CassonDesignRealization.ArbitraryTree.InfiniteCorrected.Complement Q
  let F (b : Index Q) : Set U := if b = a then ∅ else range (blockMap Q b)
  let C : Set U := ⋃ b : Index Q, F b
  have hFC (b : Index Q) : F b ⊆ range (blockMap Q b) := by
    by_cases hb : b = a <;> simp [F,hb]
  have hC : IsClosed C := by
    refine ((locallyFinite_blocks Q).subset hFC).isClosed_iUnion ?_
    intro b
    by_cases hb : b = a
    · simp [F,hb]
    · simpa [F,hb] using
        (CassonDesignRealization.ArbitraryTree.InfiniteCorrected.isClosedEmbedding_blockMap Q b).isClosed_range
  let x : U := blockMap Q a p
  have hx : x ∉ C := by
    intro h
    obtain ⟨b,hb⟩ := mem_iUnion.mp h
    by_cases hba : b = a
    · simpa [F,hba] using hb
    · obtain ⟨q,hq⟩ : x ∈ range (blockMap Q b) := by simpa [F,hba] using hb
      exact otherBlock_misses p hin hout b hba q (congrArg Subtype.val hq)
  have hsub : Cᶜ ⊆ range (blockMap Q a) := by
    intro y hy
    have hall : y ∈ ⋃ b : Index Q, range (blockMap Q b) := by rw [blocks_cover]; trivial
    obtain ⟨b,hb⟩ := mem_iUnion.mp hall
    by_cases hba : b = a
    · rwa [hba] at hb
    · exact (hy (mem_iUnion.mpr ⟨b,by simpa [F,hba] using hb⟩)).elim
  have hU : IsOpen (U : Set (Handle Q)) :=
    (CassonDecompositionEnds.Regions.isClosed_limitSet (actualRegions Q)).isOpen_compl
  let f : U → Handle Q := Subtype.val
  have hf : IsOpenMap f := hU.isOpenMap_subtype_val
  refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
    ((hf Cᶜ hC.isOpen_compl).mem_nhds ⟨x,hx,rfl⟩) ?_)
  rintro _ ⟨y,hy,rfl⟩
  obtain ⟨q,hq⟩ := hsub hy
  exact ⟨q,congrArg Subtype.val hq⟩

end Poincare4D.VAX
