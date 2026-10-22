import Poincare4D.Freedman.Casson.TreeRealization.InfiniteCorrectedBlockRelation

/-! The native quotient by the original corrected edge relation is exactly
the actual compact handle minus the entire cap limit. No final topology or
infinite comparison homeomorphism is supplied as an input. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected
open Set Metric Topology Function
open FiniteBranchingPlumbingTower

def edgeSetoid (T : LevelTree) : Setoid (BlockSum T) where
  r := Generated T
  iseqv := Relation.EqvGen.is_equivalence (Edge T)

/-- The quotient of the literal countable block sum by its original edge seams. -/
abbrev BlockUnion (T : LevelTree) := Quotient (edgeSetoid T)

def quotientMap (T : LevelTree) : C(BlockSum T,BlockUnion T) :=
  ⟨Quotient.mk (edgeSetoid T),continuous_quotient_mk'⟩

def blockIn (T : LevelTree) (d : ℕ) (v : Vertex T d) :
    C(FiniteKinkPlumbing.Space (T.sign d v),BlockUnion T) :=
  ⟨fun p => quotientMap T (blockPoint T d v p),
    by
    change Continuous (fun p => quotientMap T (⟨⟨d,v⟩,p⟩ : BlockSum T))
    exact (quotientMap T).continuous.comp continuous_sigmaMk⟩

/-- The whole sigma evaluation is closed because the actual block images
are locally finite, with each original block compact. -/
theorem isClosedMap_evaluation (T : LevelTree) : IsClosedMap (evaluation T) := by
  intro F hF
  have he : evaluation T '' F =
      ⋃ a : Index T,blockMap T a '' {p | (⟨a,p⟩ : BlockSum T) ∈ F} := by
    ext x
    constructor
    · rintro ⟨⟨a,p⟩,hp,rfl⟩
      exact mem_iUnion.mpr ⟨a,p,hp,rfl⟩
    · intro h
      obtain ⟨a,p,hp,he⟩ := mem_iUnion.mp h
      exact ⟨⟨a,p⟩,hp,he⟩
  rw [he]
  have hf : LocallyFinite (fun a : Index T =>
      blockMap T a '' {p | (⟨a,p⟩ : BlockSum T) ∈ F}) :=
    (locallyFinite_blocks T).subset (fun _ => image_subset_range _ _)
  exact hf.isClosed_iUnion (fun a =>
    (((hF.preimage continuous_sigmaMk).isCompact).image (blockMap T a).continuous).isClosed)

theorem isQuotientMap_evaluation (T : LevelTree) : Topology.IsQuotientMap (evaluation T) :=
  (isClosedMap_evaluation T).isQuotientMap (evaluation T).continuous (surjective_evaluation T)

/-- The factor is forced by the original relation, not chosen by recognition. -/
def comparison (T : LevelTree) : BlockUnion T → Complement T :=
  Quotient.lift (evaluation T) (fun _ _ h => generated_evaluation h)

theorem comparison_quotient (T : LevelTree) (x : BlockSum T) :
    comparison T (quotientMap T x)=evaluation T x := rfl

theorem injective_comparison (T : LevelTree) : Injective (comparison T) := by
  intro x y h
  induction x using Quotient.inductionOn with
  | h x =>
    induction y using Quotient.inductionOn with
    | h y => exact Quotient.sound ((evaluation_eq_iff_generated T x y).mp h)

theorem surjective_comparison (T : LevelTree) : Surjective (comparison T) := by
  intro x
  obtain ⟨p,hp⟩ := surjective_evaluation T x
  exact ⟨quotientMap T p,hp⟩

theorem isQuotientMap_comparison (T : LevelTree) : Topology.IsQuotientMap (comparison T) :=
  isQuotientMap_quotient_mk'.of_comp_isQuotientMap (isQuotientMap_evaluation T)

/-- Actual infinite union comparison, with the tree as its only input. -/
def homeomorph (T : LevelTree) : BlockUnion T ≃ₜ Complement T :=
  IsHomeomorph.homeomorph (comparison T)
    (isHomeomorph_iff_isQuotientMap_injective.mpr
      ⟨isQuotientMap_comparison T,injective_comparison T⟩)

/-- Every original point of every original block is retained exactly. -/
theorem homeomorph_block (T : LevelTree) (d : ℕ) (v : Vertex T d)
    (p : FiniteKinkPlumbing.Space (T.sign d v)) :
    (homeomorph T (blockIn T d v p) : RootHandle T)=nodeBlock T d v p := rfl

/-- In particular every root longitude and whole closed normal parameter is fixed. -/
theorem homeomorph_root_outer (T : LevelTree)
    (a : FiniteKinkPorts.OuterTorus (T.kinkCount 0 (rootVertex T))) :
    (homeomorph T (blockIn T 0 (rootVertex T)
      (FiniteCorrectedOuterMark.correctedMark (T.sign 0 (rootVertex T)) a)) : RootHandle T) =
      rootOuter T a := by
  rw [homeomorph_block]
  change nodeEmbedding T 0 (rootVertex T) (block (T.sign 0 (rootVertex T)) _) = _
  rw [block_outer]
  rfl


/-- The placements already constructed for finite windows are exactly the
actual global tree embeddings, with the original node index retained. -/
theorem nodeEmbedding_occurrence {T : LevelTree} {height d e : ℕ}
    {v : Vertex T d} {w : Vertex T e}
    (a : Windows.Occurrence T height d v e w)
    (x : ArbitraryFinite.CompactHandle (T.kinkCount e w)) :
    nodeEmbedding T d v (Windows.occurrencePlacement a x)=nodeEmbedding T e w x := by
  induction a with
  | root => rfl
  | @child height d v e w k a ih =>
    have he : T.children d (Windows.childVertex T d v k) = ⟨v,k⟩ :=
      (T.children d).apply_symm_apply ⟨v,k⟩
    have hs : nodeEmbedding T (d+1) (Windows.childVertex T d v k)
        (Windows.occurrencePlacement a x) =
        nodeEmbedding T d v (cap (T.sign d v) k
          (T.kinkCount (d+1) (Windows.childVertex T d v k)) (Windows.occurrencePlacement a x)) := by
      change nodeEmbedding T d (T.children d (Windows.childVertex T d v k)).1
        (cap (T.sign d (T.children d (Windows.childVertex T d v k)).1)
          (T.children d (Windows.childVertex T d v k)).2 _ _) = _
      rw [he]
    exact hs.symm.trans (ih x)

/-- The infinite comparison really agrees with the already proved finite
window coordinates on every earlier original block point. -/
theorem homeomorph_window_occurrence {T : LevelTree} {height d e : ℕ}
    {v : Vertex T d} {w : Vertex T e}
    (a : Windows.Occurrence T height d v e w)
    (p : FiniteKinkPlumbing.Space (T.sign e w)) :
    (homeomorph T (blockIn T e w p) : RootHandle T) =
      nodeEmbedding T d v (Windows.coordinates T height d v (Windows.occurrenceIn a p)) := by
  rw [homeomorph_block,Windows.coordinates_occurrence]
  exact (nodeEmbedding_occurrence a (block (T.sign e w) p)).symm

end Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected
