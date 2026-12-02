import GPLOriginalInwardTorusStrip

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.Thm51Rows34
open Set Topology
open PlacementContractR3
open FiniteBranchingPlumbingTower (LevelTree Vertex rootVertex_unique)
open CassonDesignRealization.ArbitraryTree
  (nodeBlock isClosedEmbedding_nodeBlock disjoint_regions region_nested block)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (adjacent_block_equal_iff)

private theorem row3_misses_root (Q : LevelTree) (v : Vertex Q 1) (p : Block (Q.sign 1 v))
    (hin : p ∉ range (FiniteCorrectedOuterMark.correctedMark (Q.sign 1 v)))
    (w : Vertex Q 0) (q : Block (Q.sign 0 w)) :
    nodeBlock Q 0 w q ≠ nodeBlock Q 1 v p := by
  intro he
  have hw : w = (Q.children 0 v).1 :=
    (rootVertex_unique Q w).trans (rootVertex_unique Q _).symm
  subst w
  obtain ⟨x,_,hx⟩ := (adjacent_block_equal_iff Q 0 v q p).mp he
  exact hin ⟨x,hx.symm⟩

private theorem row3_misses_other_child (Q : LevelTree) (v w : Vertex Q 1) (h : w ≠ v)
    (p : Block (Q.sign 1 v)) (q : Block (Q.sign 1 w)) :
    nodeBlock Q 1 w q ≠ nodeBlock Q 1 v p := by
  intro he
  exact disjoint_left.mp (disjoint_regions Q 1 h)
    ⟨block (Q.sign 1 w) q,he⟩ ⟨block (Q.sign 1 v) p,rfl⟩

private theorem row3_misses_grandchild (Q : LevelTree) (v : Vertex Q 1) (p : Block (Q.sign 1 v))
    (hout : ∀ (count : Fin (Q.kinkCount 1 v) → ℕ) (j : Fin (Q.kinkCount 1 v)),
      p ∉ range (CoreFramedTubeBridge.explicitAttachMap (Q.sign 1 v) count j))
    (w : Vertex Q 2) (q : Block (Q.sign 2 w)) :
    nodeBlock Q 2 w q ≠ nodeBlock Q 1 v p := by
  intro he
  by_cases hv : v = (Q.children 1 w).1
  · subst v
    obtain ⟨x,hx,_⟩ := (adjacent_block_equal_iff Q 1 w p q).mp he.symm
    exact hout (fun _ => Q.kinkCount 2 w) (Q.children 1 w).2 ⟨x,hx.symm⟩
  · exact disjoint_left.mp (disjoint_regions Q 1 hv)
      ⟨block (Q.sign 1 v) p,rfl⟩ (region_nested Q 1 w ⟨block (Q.sign 2 w) q,he⟩)

theorem row3Block_resident {Q : LevelTree} {v : Vertex Q 1} (p : Block (Q.sign 1 v))
    (hin : p ∉ range (FiniteCorrectedOuterMark.correctedMark (Q.sign 1 v)))
    (hout : ∀ (count : Fin (Q.kinkCount 1 v) → ℕ) (j : Fin (Q.kinkCount 1 v)),
      p ∉ range (CoreFramedTubeBridge.explicitAttachMap (Q.sign 1 v) count j)) :
    blockIn Q 2 1 one_le_two v p ∈ interior (range (blockIn Q 2 1 one_le_two v)) := by
  let C₀ : Set (Handle Q) := ⋃ w : Vertex Q 0, range (nodeBlock Q 0 w)
  let C₁ : Set (Handle Q) := ⋃ w : Vertex Q 1, ⋃ _ : w ≠ v, range (nodeBlock Q 1 w)
  let C₂ : Set (Handle Q) := ⋃ w : Vertex Q 2, range (nodeBlock Q 2 w)
  let C := C₀ ∪ C₁ ∪ C₂
  have hclosed₀ : IsClosed C₀ := isClosed_iUnion_of_finite
    (fun w => (isClosedEmbedding_nodeBlock Q 0 w).isClosed_range)
  have hclosed₁ : IsClosed C₁ := isClosed_iUnion_of_finite
    (fun w => isClosed_iUnion_of_finite fun _ => (isClosedEmbedding_nodeBlock Q 1 w).isClosed_range)
  have hclosed₂ : IsClosed C₂ := isClosed_iUnion_of_finite
    (fun w => (isClosedEmbedding_nodeBlock Q 2 w).isClosed_range)
  have hC : IsClosed C := (hclosed₀.union hclosed₁).union hclosed₂
  let U : Set (Stage Q 2) := (Subtype.val ⁻¹' C)ᶜ
  have hU : IsOpen U := (hC.preimage continuous_subtype_val).isOpen_compl
  have hpoint : blockIn Q 2 1 one_le_two v p ∈ U := by
    intro hx
    change nodeBlock Q 1 v p ∈ C at hx
    rcases hx with (hx | hx) | hx
    · obtain ⟨w,q,hq⟩ := mem_iUnion.mp hx
      exact row3_misses_root Q v p hin w q hq
    · obtain ⟨w,hw⟩ := mem_iUnion.mp hx
      obtain ⟨hn,q,hq⟩ := mem_iUnion.mp hw
      exact row3_misses_other_child Q v w hn p q hq
    · obtain ⟨w,q,hq⟩ := mem_iUnion.mp hx
      exact row3_misses_grandchild Q v p hout w q hq
  refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (hU.mem_nhds hpoint) ?_)
  rintro ⟨x,hx⟩ hxU
  obtain ⟨⟨d,hd⟩,hx⟩ := mem_iUnion.mp hx
  have hd' : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rcases hd' with h | h | h <;> subst d
  · obtain ⟨w,q,he⟩ := mem_iUnion.mp hx
    exact (hxU (Or.inl (Or.inl (mem_iUnion.mpr ⟨w,q,he⟩)))).elim
  · obtain ⟨w,q,he⟩ := mem_iUnion.mp hx
    by_cases hw : w = v
    · subst w
      exact ⟨q,Subtype.ext he⟩
    · exact (hxU (Or.inl (Or.inr (mem_iUnion.mpr ⟨w,mem_iUnion.mpr ⟨hw,q,he⟩⟩)))).elim
  · obtain ⟨w,q,he⟩ := mem_iUnion.mp hx
    exact (hxU (Or.inr (mem_iUnion.mpr ⟨w,q,he⟩))).elim

end Poincare4D.Thm51Rows34
