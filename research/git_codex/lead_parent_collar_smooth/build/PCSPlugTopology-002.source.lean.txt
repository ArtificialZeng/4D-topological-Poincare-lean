import RevPCPlugR2
import SBaseBlockChartsFamily

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
open Set Metric Topology
namespace Poincare4D.ParentCollarLead
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree (RootHandle nodeBlock isClosedEmbedding_nodeBlock)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected
  (BlockSum Index Edge Generated evaluation evaluation_eq_iff_generated)
open PlacementContractR3 (Stage blockIn Block)

/-- A point avoiding all attaching tori and the outer mark of its block. -/
def FreeBlockPoint (T : LevelTree) (x : BlockSum T) : Prop :=
  (∀ (count : Fin (T.kinkCount x.1.1 x.1.2) → ℕ) (k : Fin (T.kinkCount x.1.1 x.1.2))
    (a : FiniteKinkPorts.OuterTorus (count k)),
    x.2 ≠ CoreFramedTubeBridge.explicitAttachMap (T.sign x.1.1 x.1.2) count k a) ∧
  ∀ a : FiniteKinkPorts.OuterTorus (T.kinkCount x.1.1 x.1.2),
    x.2 ≠ FiniteCorrectedOuterMark.correctedMark (T.sign x.1.1 x.1.2) a

 theorem edge_not_free {T : LevelTree} {x y : BlockSum T} (h : Edge T x y) :
    ¬ FreeBlockPoint T x ∧ ¬ FreeBlockPoint T y := by
  cases h with
  | seam d w a =>
    exact ⟨fun hx => hx.1 (fun _ => T.kinkCount (d+1) w) (T.children d w).2 a rfl,
      fun hy => hy.2 a rfl⟩

 theorem generated_eq_of_free {T : LevelTree} {x y : BlockSum T} (h : Generated T x y) :
    (FreeBlockPoint T x ∨ FreeBlockPoint T y) → x = y := by
  induction h with
  | rel x y h =>
    intro hh
    rcases hh with hx | hy
    · exact False.elim ((edge_not_free h).1 hx)
    · exact False.elim ((edge_not_free h).2 hy)
  | refl x => intro _; rfl
  | symm x y _ ih => intro hh; exact (ih hh.symm).symm
  | trans x y z _ _ ih1 ih2 =>
    intro hh
    rcases hh with hx | hz
    · have he := ih1 (Or.inl hx)
      subst he
      exact ih2 (Or.inl hx)
    · have he := ih2 (Or.inr hz)
      subst he
      exact ih1 (Or.inr hz)

 theorem nodeBlock_eq_of_free (T : LevelTree) {d e : ℕ} {v : Vertex T d} {w : Vertex T e}
    {p : Block (T.sign d v)} {q : Block (T.sign e w)}
    (hp : FreeBlockPoint T ⟨⟨d,v⟩,p⟩) (h : nodeBlock T d v p = nodeBlock T e w q) :
    (⟨⟨d,v⟩,p⟩ : BlockSum T) = ⟨⟨e,w⟩,q⟩ :=
  generated_eq_of_free ((evaluation_eq_iff_generated T ⟨⟨d,v⟩,p⟩ ⟨⟨e,w⟩,q⟩).mp (Subtype.ext h)) (Or.inl hp)

/-- An open block patch avoiding all attaching marks stays open in the finite stage. -/
theorem isOpen_block_patch (T : LevelTree) (m d : ℕ) (hd : d ≤ m) (v : Vertex T d)
    (U : Set (Block (T.sign d v))) (hU : IsOpen U)
    (hfree : ∀ p ∈ U, FreeBlockPoint T ⟨⟨d,v⟩,p⟩) :
    IsOpen (blockIn T m d hd v '' U) := by
  classical
  let C : Set (RootHandle T) := nodeBlock T d v '' Uᶜ ∪
    ⋃ e : Fin (m+1), ⋃ w : Vertex T e.val,
      ⋃ _ : (⟨e.val,w⟩ : Index T) ≠ ⟨d,v⟩, range (nodeBlock T e.val w)
  have hC : IsClosed C := by
    apply IsClosed.union
    · exact (isClosedEmbedding_nodeBlock T d v).isClosedMap _ hU.isClosed_compl
    · exact isClosed_iUnion_of_finite fun e => isClosed_iUnion_of_finite fun w =>
        isClosed_iUnion_of_finite fun _ => (isClosedEmbedding_nodeBlock T e.val w).isClosed_range
  have he : blockIn T m d hd v '' U = (Subtype.val ⁻¹' C)ᶜ := by
    ext x
    constructor
    · rintro ⟨p,hp,rfl⟩ hx
      rcases hx with ⟨p',hp',he⟩ | hx
      · have he' : p' = p := (isClosedEmbedding_nodeBlock T d v).injective he
        exact hp' (he' ▸ hp)
      · obtain ⟨e,hx⟩ := mem_iUnion.mp hx
        obtain ⟨w,hx⟩ := mem_iUnion.mp hx
        obtain ⟨hne,q,hq⟩ := mem_iUnion.mp hx
        have hs := nodeBlock_eq_of_free T (hfree p hp) hq.symm
        exact hne (congrArg Sigma.fst hs).symm
    · intro hx
      obtain ⟨y,hy⟩ := x
      obtain ⟨⟨e,he⟩,hy'⟩ := mem_iUnion.mp hy
      obtain ⟨w,q,rfl⟩ := mem_iUnion.mp hy'
      by_cases hi : (⟨e,w⟩ : Index T) = ⟨d,v⟩
      · cases hi
        refine ⟨q,?_,rfl⟩
        by_contra hq
        exact hx (Or.inl (mem_image_of_mem _ hq))
      · apply False.elim
        apply hx
        change nodeBlock T e w q ∈ C
        exact Or.inr (mem_iUnion.mpr ⟨⟨e,he⟩,mem_iUnion.mpr ⟨w,mem_iUnion.mpr ⟨hi,⟨q,rfl⟩⟩⟩⟩)
  rw [he]
  exact (hC.preimage continuous_subtype_val).isOpen_compl

 theorem isOpenEmbedding_block_patch (T : LevelTree) (m d : ℕ) (hd : d ≤ m) (v : Vertex T d)
    (U : Set (Block (T.sign d v))) (hU : IsOpen U)
    (hfree : ∀ p ∈ U, FreeBlockPoint T ⟨⟨d,v⟩,p⟩) :
    IsOpenEmbedding (fun p : U => blockIn T m d hd v p.val) := by
  refine ⟨(SmoothStageLead.isEmbedding_blockIn T m d hd v).comp IsEmbedding.subtypeVal,?_⟩
  have he : range (fun p : U => blockIn T m d hd v p.val) = blockIn T m d hd v '' U := by
    ext x
    constructor
    · rintro ⟨p,rfl⟩; exact ⟨p.val,p.property,rfl⟩
    · rintro ⟨p,hp,rfl⟩; exact ⟨⟨p,hp⟩,rfl⟩
  rw [he]
  exact isOpen_block_patch T m d hd v U hU hfree

end Poincare4D.ParentCollarLead
