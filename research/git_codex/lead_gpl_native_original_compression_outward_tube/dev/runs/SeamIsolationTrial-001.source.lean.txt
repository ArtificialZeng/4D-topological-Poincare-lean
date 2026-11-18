import GPLOriginalInwardTorusStrip

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.Thm51Rows34
open Set Metric Topology
open R2 PlacementContractR3
open FiniteBranchingPlumbingTower (LevelTree PortIndex Vertex)
open GlobalSelfPlumbing (normalRadius portRadius)
open ThreeStageMeridian (faceRadius)
open CassonDesignRealization.ArbitraryTree
  (nodeBlock isClosedEmbedding_nodeBlock disjoint_regions region_nested block)
open FiniteBranchingPlumbingTower (rootVertex_unique)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (Index adjacent_block_equal_iff)

private theorem resident_mono {A B : Type*} [TopologicalSpace B] {f : A → B}
    {x : B} (C : Set B) (hC : IsClosed C) (hx : x ∉ C) (hcover : Cᶜ ⊆ range f) :
    x ∈ interior (range f) :=
  mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (hC.isOpen_compl.mem_nhds hx) hcover)

private theorem nodeBlock_index_of_no_seam {Q : LevelTree} {v : Vertex Q 1}
    (p : Block (Q.sign 1 v))
    (hin : p ∉ range (FiniteCorrectedOuterMark.correctedMark (Q.sign 1 v)))
    (hout : ∀ (count : Fin (Q.kinkCount 1 v) → ℕ) (j : Fin (Q.kinkCount 1 v)),
      p ∉ range (CoreFramedTubeBridge.explicitAttachMap (Q.sign 1 v) count j))
    {e : ℕ} (hd : e ≤ 2) (w : Vertex Q e) (q : Block (Q.sign e w))
    (he : nodeBlock Q 1 v p = nodeBlock Q e w q) :
    (⟨e,w⟩ : Index Q) = ⟨1,v⟩ := by
  have heCases : e = 0 ∨ e = 1 ∨ e = 2 := by omega
  rcases heCases with h | h | h <;> subst e
  · have hw : w = (Q.children 0 v).1 :=
      (rootVertex_unique Q w).trans (rootVertex_unique Q _).symm
    subst w
    obtain ⟨x,_,hx⟩ := (adjacent_block_equal_iff Q 0 v q p).mp he.symm
    exact (hin ⟨x,hx.symm⟩).elim
  · have hw : v = w := by
      by_contra hn
      exact disjoint_left.mp (disjoint_regions Q 1 hn)
        ⟨block (Q.sign 1 v) p,rfl⟩ ⟨block (Q.sign 1 w) q,he.symm⟩
    subst w
    rfl
  · have hv : v = (Q.children 1 w).1 := by
      by_contra hn
      exact disjoint_left.mp (disjoint_regions Q 1 hn)
        ⟨block (Q.sign 1 v) p,rfl⟩ (region_nested Q 1 w ⟨block (Q.sign 2 w) q,he.symm⟩)
    subst v
    obtain ⟨x,hx,_⟩ := (adjacent_block_equal_iff Q 1 w p q).mp he
    exact (hout (fun _ => Q.kinkCount 2 w) (Q.children 1 w).2 ⟨x,hx.symm⟩).elim

theorem row3Block_resident {Q : LevelTree} {v : Vertex Q 1} (p : Block (Q.sign 1 v))
    (hin : p ∉ range (FiniteCorrectedOuterMark.correctedMark (Q.sign 1 v)))
    (hout : ∀ (count : Fin (Q.kinkCount 1 v) → ℕ) (j : Fin (Q.kinkCount 1 v)),
      p ∉ range (CoreFramedTubeBridge.explicitAttachMap (Q.sign 1 v) count j)) :
    blockIn Q 2 1 one_le_two v p ∈ interior (range (blockIn Q 2 1 one_le_two v)) := by
  let C : Set (Handle Q) := ⋃ e : Fin 3, ⋃ w : Vertex Q e.val,
    ⋃ _ : (⟨e.val,w⟩ : Index Q) ≠ ⟨1,v⟩, range (nodeBlock Q e.val w)
  refine resident_mono (f := blockIn Q 2 1 one_le_two v) (Subtype.val ⁻¹' C) ((isClosed_iUnion_of_finite fun e =>
    isClosed_iUnion_of_finite fun w => isClosed_iUnion_of_finite fun _ =>
      (isClosedEmbedding_nodeBlock Q e.val w).isClosed_range).preimage continuous_subtype_val) ?_ ?_
  · intro h
    change nodeBlock Q 1 v p ∈ C at h
    obtain ⟨d,hd⟩ := mem_iUnion.mp h
    obtain ⟨w,hw⟩ := mem_iUnion.mp hd
    obtain ⟨hn,q,hq⟩ := mem_iUnion.mp hw
    exact hn (nodeBlock_index_of_no_seam p hin hout (by omega : d.val ≤ 2) w q hq.symm)
  · rintro ⟨x,hx⟩ hxC
    obtain ⟨d,hd⟩ := mem_iUnion.mp hx
    obtain ⟨w,q,hq⟩ := mem_iUnion.mp hd
    by_cases hidx : (⟨d.val,w⟩ : Index Q) = ⟨1,v⟩
    · have hd := congrArg (fun i : Index Q => i.1) hidx
      rcases d with ⟨d,hd'⟩
      change d = 1 at hd
      subst d
      have hv : w = v := eq_of_heq (Sigma.mk.inj hidx).2
      subst w
      exact ⟨q,Subtype.ext hq⟩
    · exact (hxC (mem_iUnion.mpr ⟨d, mem_iUnion.mpr ⟨w, mem_iUnion.mpr ⟨hidx,q,hq⟩⟩⟩)).elim

end Poincare4D.Thm51Rows34
