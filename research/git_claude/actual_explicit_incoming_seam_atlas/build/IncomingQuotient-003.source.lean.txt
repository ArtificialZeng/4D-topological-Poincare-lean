import ExplicitIncomingAtlasTarget

/-!
# CL-ACTUAL-EXPLICIT-INCOMING-SEAM-ATLAS: openness across the ORIGINAL depth-0↔1 corrected seam

The depth-1↔2 openness criterion (`ThreeStageSmoothAtlas.isOpen_seam_blockUnion`) is re-derived for the edge from the
root to a depth-one vertex `w`, in the ORIGINAL design and quotient. The structure is the same:
- the complement is a finite union of closed sets, read through `region_root_univ`, `region_layer_cover`,
  `disjoint_regions`, `node_overlap` and `adjacent_block_equal_iff`;
- there is one layer fewer, since the parent is the root.

The declarations live in the sub-namespace `ThreeStageSmoothAtlas.Incoming`. Their names repeat the depth-1↔2 names
(`eamW`, `cmW`, `seam_nodeBlock`, `isOpen_seam_design`, `isOpen_seam_blockUnion`, `child_ne_parent`) for the
depth-0↔1 edge. Inside `Incoming` they resolve first; every generic old lemma still resolves to the parent namespace.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ThreeStageSmoothAtlas.Incoming

open Set Metric Function Topology
open GlobalSelfPlumbing (Plane Ambient normalRadius portRadius)
open FiniteKinkPorts (Label center outerRadius)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree (nodeBlock nodeEmbedding region RootHandle)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion blockIn)
open ThreeStageMeridian (threeStagePrefix lowSpine ThreeStageLowSpineComplement)

section design

variable (T : LevelTree) (w : Vertex T 1)

/-- The corrected seam maps of the edge from the root to `w`. -/
abbrev eamW (a : FiniteKinkPorts.OuterTorus (T.kinkCount 1 w)) : FiniteKinkPlumbing.Space (T.sign 0 (T.children 0 w).1) :=
  CoreFramedTubeBridge.explicitAttachMap (T.sign 0 (T.children 0 w).1) (fun _ => T.kinkCount 1 w) (T.children 0 w).2 a

abbrev cmW (a : FiniteKinkPorts.OuterTorus (T.kinkCount 1 w)) : FiniteKinkPlumbing.Space (T.sign 1 w) :=
  FiniteCorrectedOuterMark.correctedMark (T.sign 1 w) a

theorem seam_nodeBlock (a : FiniteKinkPorts.OuterTorus (T.kinkCount 1 w)) :
    nodeBlock T 0 (T.children 0 w).1 (eamW T w a) = nodeBlock T 1 w (cmW T w a) :=
  (CassonDesignRealization.ArbitraryTree.InfiniteCorrected.adjacent_block_equal_iff T 0 w _ _).mpr ⟨a, rfl, rfl⟩

/-- **Openness across the depth-0↔1 corrected seam in the design.** -/
theorem isOpen_seam_design (A : Set (FiniteKinkPlumbing.Space (T.sign 0 (T.children 0 w).1)))
    (B : Set (FiniteKinkPlumbing.Space (T.sign 1 w))) (hA : IsOpen A) (hB : IsOpen B)
    (hAb : ∀ x ∈ A, x ∉ FiniteKinkBoundary.boundarySet _ ∨ ∃ a, x = eamW T w a ∧ cmW T w a ∈ B)
    (hBb : ∀ y ∈ B, y ∉ FiniteKinkBoundary.boundarySet _ ∨ ∃ a, y = cmW T w a ∧ eamW T w a ∈ A) :
    IsOpen (nodeBlock T 0 (T.children 0 w).1 '' A ∪ nodeBlock T 1 w '' B) := by
  have hBtube : ∀ y ∈ B, ∀ (k2 : Fin (T.kinkCount 1 w)) (count : Fin (T.kinkCount 1 w) → ℕ) a,
      y ≠ CoreFramedTubeBridge.explicitAttachMap (T.sign 1 w) count k2 a := by
    intro y hy k2 count a hya
    rcases hBb y hy with hn | ⟨b, rfl, -⟩
    · exact hn (hya ▸ CoreFramedTubeBridge.explicitAttachMap_mem_boundary _ _ _ a)
    · exact explicitAttachMap_ne_correctedMark (T.sign 1 w) count k2 a b hya.symm
  let C : Set (RootHandle T) :=
    nodeBlock T 0 (T.children 0 w).1 '' Aᶜ ∪
      (⋃ k1 : Fin (T.kinkCount 0 (T.children 0 w).1), ⋃ (_ : (T.children 0).symm ⟨(T.children 0 w).1, k1⟩ ≠ w),
        region T 1 ((T.children 0).symm ⟨(T.children 0 w).1, k1⟩)) ∪
      nodeBlock T 1 w '' Bᶜ ∪
      ⋃ k2 : Fin (T.kinkCount 1 w), region T 2 ((T.children 1).symm ⟨w, k2⟩)
  have hC : IsClosed C := by
    refine (((IsClosed.union ?_ ?_).union ?_).union ?_)
    · exact (CassonDesignRealization.ArbitraryTree.isClosedEmbedding_nodeBlock T 0 (T.children 0 w).1).isClosedMap _
        hA.isClosed_compl
    · exact isClosed_iUnion_of_finite fun _ => isClosed_iUnion_of_finite fun _ => TorusNeighborhood.isClosed_region T 1 _
    · exact (CassonDesignRealization.ArbitraryTree.isClosedEmbedding_nodeBlock T 1 w).isClosedMap _ hB.isClosed_compl
    · exact isClosed_iUnion_of_finite fun _ => TorusNeighborhood.isClosed_region T 2 _
  have hcompl : (nodeBlock T 0 (T.children 0 w).1 '' A ∪ nodeBlock T 1 w '' B)ᶜ = C := by
    ext x
    constructor
    · intro hx
      have hxr : x ∈ region T 0 (T.children 0 w).1 := by rw [TorusNeighborhood.region_root_univ]; trivial
      rw [CassonDesignRealization.ArbitraryTree.region_layer_cover] at hxr
      rcases hxr with ⟨p, rfl⟩ | hreg
      · exact Or.inl (Or.inl (Or.inl ⟨p, fun hp => hx (Or.inl ⟨p, hp, rfl⟩), rfl⟩))
      obtain ⟨k1, hk1⟩ := mem_iUnion.mp hreg
      by_cases hv1 : (T.children 0).symm ⟨(T.children 0 w).1, k1⟩ = w
      swap
      · exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨k1, mem_iUnion.mpr ⟨hv1, hk1⟩⟩)))
      rw [hv1, CassonDesignRealization.ArbitraryTree.region_layer_cover] at hk1
      rcases hk1 with ⟨p, rfl⟩ | hreg2
      · exact Or.inl (Or.inr ⟨p, fun hp => hx (Or.inr ⟨p, hp, rfl⟩), rfl⟩)
      · exact Or.inr hreg2
    · intro hxC hxI
      rcases hxC with (((hAc | hreg) | hBc) | hreg2)
      · -- the complement of A in the root block
        obtain ⟨p, hp, rfl⟩ := hAc
        rcases hxI with ⟨a, ha, he⟩ | ⟨b, hb, he⟩
        · exact hp ((CassonDesignRealization.ArbitraryTree.isClosedEmbedding_nodeBlock T 0 _).injective he ▸ ha)
        · obtain ⟨a', h1, h2⟩ :=
            (CassonDesignRealization.ArbitraryTree.InfiniteCorrected.adjacent_block_equal_iff T 0 w p b).mp he.symm
          rcases hBb b hb with hn | ⟨a3, hb3, hA3⟩
          · exact hn (h2 ▸ TorusNeighborhood.correctedMark_mem_boundary _ a')
          · have : a3 = a' := (FiniteCorrectedOuterMark.isClosedEmbedding_correctedMark _).injective (hb3.symm.trans h2)
            subst this
            exact hp (h1 ▸ hA3)
      · -- other depth-1 regions
        obtain ⟨k1, hk1⟩ := mem_iUnion.mp hreg
        obtain ⟨hne, hk1⟩ := mem_iUnion.mp hk1
        have hxw : x ∈ region T 1 w := by
          rcases hxI with ⟨a, ha, rfl⟩ | ⟨b, -, rfl⟩
          · rcases hAb a ha with hn | ⟨a', rfl, -⟩
            · obtain ⟨count, a', ha'⟩ := mem_child_region T 0 (T.children 0 w).1 k1 a hk1
              apply absurd _ hn
              rw [ha']
              exact CoreFramedTubeBridge.explicitAttachMap_mem_boundary (T.sign 0 (T.children 0 w).1) count k1 a'
            · rw [seam_nodeBlock]; exact nodeBlock_mem_region T 1 w _
          · exact nodeBlock_mem_region T 1 w b
        exact disjoint_left.mp (CassonDesignRealization.ArbitraryTree.disjoint_regions T 1 hne) hk1 hxw
      · -- the complement of B in block w
        obtain ⟨y, hy, rfl⟩ := hBc
        rcases hxI with ⟨a, ha, he⟩ | ⟨b, hb, he⟩
        · obtain ⟨a', h1, h2⟩ :=
            (CassonDesignRealization.ArbitraryTree.InfiniteCorrected.adjacent_block_equal_iff T 0 w a y).mp he
          rcases hAb a ha with hn | ⟨a3, ha3, hB3⟩
          · apply hn
            rw [h1]
            exact CoreFramedTubeBridge.explicitAttachMap_mem_boundary (T.sign 0 (T.children 0 w).1)
              (fun _ => T.kinkCount 1 w) (T.children 0 w).2 a'
          · have : a3 = a' := (CoreFramedTubeBridge.isClosedEmbedding_explicitAttachMap (T.sign 0 (T.children 0 w).1)
              (fun _ => T.kinkCount 1 w) (T.children 0 w).2).injective (ha3.symm.trans h1)
            subst this
            exact hy (h2 ▸ hB3)
        · exact hy ((CassonDesignRealization.ArbitraryTree.isClosedEmbedding_nodeBlock T 1 w).injective he ▸ hb)
      · -- the children of w
        obtain ⟨k2, hk2⟩ := mem_iUnion.mp hreg2
        rcases hxI with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
        · have hw' : nodeBlock T 0 (T.children 0 w).1 a ∈ region T 1 w := region_child_subset T 1 w k2 hk2
          obtain ⟨a', ha'⟩ := (CassonDesignRealization.ArbitraryTree.node_overlap T 0 w a).mp hw'
          rw [← ha', seam_nodeBlock] at hk2
          obtain ⟨count, a'', h⟩ := mem_child_region T 1 w k2 _ hk2
          exact explicitAttachMap_ne_correctedMark (T.sign 1 w) count k2 a'' a' h.symm
        · obtain ⟨count, a'', h⟩ := mem_child_region T 1 w k2 b hk2
          exact hBtube b hb k2 count a'' h
  rw [← isClosed_compl_iff, hcompl]
  exact hC

end design

section union

/-- **Openness across the depth-0↔1 corrected seam in the original quotient.** -/
theorem isOpen_seam_blockUnion (T : LevelTree) (w : Vertex T 1)
    (A : Set (FiniteKinkPlumbing.Space (T.sign 0 (T.children 0 w).1)))
    (B : Set (FiniteKinkPlumbing.Space (T.sign 1 w))) (hA : IsOpen A) (hB : IsOpen B)
    (hAb : ∀ x ∈ A, x ∉ FiniteKinkBoundary.boundarySet _ ∨ ∃ a, x = eamW T w a ∧ cmW T w a ∈ B)
    (hBb : ∀ y ∈ B, y ∉ FiniteKinkBoundary.boundarySet _ ∨ ∃ a, y = cmW T w a ∧ eamW T w a ∈ A) :
    IsOpen (blockIn T 0 (T.children 0 w).1 '' A ∪ blockIn T 1 w '' B) := by
  let h := CassonDesignRealization.ArbitraryTree.InfiniteCorrected.homeomorph T
  have he : blockIn T 0 (T.children 0 w).1 '' A ∪ blockIn T 1 w '' B =
      h ⁻¹' ((Subtype.val : CassonDesignRealization.ArbitraryTree.InfiniteCorrected.Complement T → RootHandle T) ⁻¹'
        (nodeBlock T 0 (T.children 0 w).1 '' A ∪ nodeBlock T 1 w '' B)) := by
    ext y
    constructor
    · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      · exact Or.inl ⟨p, hp, (CassonDesignRealization.ArbitraryTree.InfiniteCorrected.homeomorph_block T 0 _ p).symm⟩
      · exact Or.inr ⟨p, hp, (CassonDesignRealization.ArbitraryTree.InfiniteCorrected.homeomorph_block T 1 w p).symm⟩
    · rintro (⟨p, hp, hyp⟩ | ⟨p, hp, hyp⟩)
      · refine Or.inl ⟨p, hp, h.injective (Subtype.ext ?_)⟩
        rw [CassonDesignRealization.ArbitraryTree.InfiniteCorrected.homeomorph_block]; exact hyp
      · refine Or.inr ⟨p, hp, h.injective (Subtype.ext ?_)⟩
        rw [CassonDesignRealization.ArbitraryTree.InfiniteCorrected.homeomorph_block]; exact hyp
  rw [he]
  exact (continuous_subtype_val.isOpen_preimage _ (isOpen_seam_design T w A B hA hB hAb hBb)).preimage h.continuous

/-- The image of an open set of non-boundary root points is open in the original quotient (`B = ∅`). -/
theorem isOpen_blockIn_zero_image (T : LevelTree) (w : Vertex T 1)
    (A : Set (FiniteKinkPlumbing.Space (T.sign 0 (T.children 0 w).1))) (hA : IsOpen A)
    (hAi : A ⊆ blockInterior (T.sign 0 (T.children 0 w).1)) :
    IsOpen (blockIn T 0 (T.children 0 w).1 '' A) := by
  have h := isOpen_seam_blockUnion T w A ∅ hA isOpen_empty (fun x hx => Or.inl (hAi hx))
    (fun y hy => absurd hy (notMem_empty y))
  rwa [image_empty, union_empty] at h

/-- The image of an open set of non-boundary points of a depth-one block is open (`A = ∅`). -/
theorem isOpen_blockIn_one_image (T : LevelTree) (w : Vertex T 1) (B : Set (FiniteKinkPlumbing.Space (T.sign 1 w)))
    (hB : IsOpen B) (hBi : B ⊆ blockInterior (T.sign 1 w)) : IsOpen (blockIn T 1 w '' B) := by
  have h := isOpen_seam_blockUnion T w ∅ B isOpen_empty hB (fun x hx => absurd hx (notMem_empty x))
    (fun y hy => Or.inl (hBi hy))
  rwa [image_empty, empty_union] at h

end union

section separation

variable (T : LevelTree)

/-- A depth-one point is never a non-boundary point of the root block. -/
theorem child_ne_parent (w : Vertex T 1) {u : Vertex T 0} (hu : (T.children 0 w).1 = u)
    (y : FiniteKinkPlumbing.Space (T.sign 1 w)) (x : FiniteKinkPlumbing.Space (T.sign 0 u))
    (hx : x ∈ blockInterior (T.sign 0 u)) : blockIn T 1 w y ≠ blockIn T 0 u x := by
  subst hu
  intro h
  have h2 := (blockIn_eq_iff T w (T.children 0 w).1 y x).mp h
  obtain ⟨a, rfl, -⟩ :=
    (CassonDesignRealization.ArbitraryTree.InfiniteCorrected.adjacent_block_equal_iff T 0 w x y).mp h2.symm
  exact hx (CoreFramedTubeBridge.explicitAttachMap_mem_boundary (T.sign 0 (T.children 0 w).1)
    (fun _ => T.kinkCount 1 w) (T.children 0 w).2 a)

/-- A depth-two point is never a non-boundary point of the root block. -/
theorem depth2_ne_root (u : Vertex T 2) (r : Vertex T 0) (y : FiniteKinkPlumbing.Space (T.sign 2 u))
    (x : FiniteKinkPlumbing.Space (T.sign 0 r)) : blockIn T 2 u y ≠ blockIn T 0 r x := fun h =>
  ThreeStageMeridian.root_ne_depth2 T r x u y ((blockIn_eq_iff T r u x y).mp h.symm)

theorem blockIn_zero_mem_prefix (r : Vertex T 0) (x : FiniteKinkPlumbing.Space (T.sign 0 r)) :
    blockIn T 0 r x ∈ threeStagePrefix T :=
  mem_iUnion.mpr ⟨0, mem_iUnion.mpr ⟨r, _, rfl⟩⟩

theorem blockIn_one_mem_prefix (w : Vertex T 1) (y : FiniteKinkPlumbing.Space (T.sign 1 w)) :
    blockIn T 1 w y ∈ threeStagePrefix T :=
  mem_iUnion.mpr ⟨1, mem_iUnion.mpr ⟨w, _, rfl⟩⟩

end separation

end Poincare4D.ThreeStageSmoothAtlas.Incoming
