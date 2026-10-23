import CorrectedFiniteStagesTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Topology Function
namespace Poincare4D.ActualCorrectedInfiniteCasson
open FiniteBranchingPlumbingTower
open CassonDesignRealization.ArbitraryTree

/-- Finite reflection uses the canonical exact adjacency theorem: equal block
points are in the same block or one real adjacent seam, never two levels apart. -/
theorem prefix_generated_of_ordered_equal (T : LevelTree) (n d e : ℕ)
    (hd : d ≤ n) (he : e ≤ n) (hde : d ≤ e) (v : Vertex T d) (w : Vertex T e)
    (p : FiniteKinkPlumbing.Space (T.sign d v))
    (q : FiniteKinkPlumbing.Space (T.sign e w))
    (h : nodeBlock T d v p = nodeBlock T e w q) :
    PrefixGenerated T n (prefixPoint T n d hd v p) (prefixPoint T n e he w q) := by
  by_cases hsame : d=e
  · subst e
    have hv : v=w := by
      by_contra hv
      exact disjoint_left.mp (disjoint_regions T d hv)
        ⟨block (T.sign d v) p,rfl⟩ ⟨block (T.sign d w) q,h.symm⟩
    subst w
    have hp := (isClosedEmbedding_nodeBlock T d v).injective h
    subst q
    exact .refl _
  · have hlt : d<e := lt_of_le_of_ne hde hsame
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with hsucc|hfar
    · subst e
      have hv : v=(T.children d w).1 := by
        by_contra hv
        exact disjoint_left.mp (disjoint_regions T d hv)
          ⟨block (T.sign d v) p,rfl⟩
          (region_nested T d w ⟨block (T.sign (d+1) w) q,h.symm⟩)
      subst v
      obtain ⟨a,rfl,rfl⟩ := (InfiniteCorrected.adjacent_block_equal_iff T d w _ _).mp h
      exact .rel _ _ (.seam d w a)
    · have hm : nodeBlock T e w q ∈ InfiniteCorrected.levelSet T (d+2) :=
        InfiniteCorrected.antitone_levelSet T (Nat.succ_le_of_lt hfar)
          (mem_iUnion.mpr ⟨w,⟨block (T.sign e w) q,rfl⟩⟩)
      rw [←h] at hm
      exact False.elim (InfiniteCorrected.block_not_mem_two_levels T d v p hm)

theorem correctedFiniteRelationTarget_holds : correctedFiniteRelationTarget := by
  intro T n x y
  constructor
  · exact prefix_generated_global
  · intro h
    have hh := congrArg Subtype.val (InfiniteCorrected.generated_evaluation h)
    rcases x with ⟨⟨⟨d,v⟩,p⟩,hd⟩
    rcases y with ⟨⟨⟨e,w⟩,q⟩,he⟩
    change nodeBlock T d v p = nodeBlock T e w q at hh
    rcases le_total d e with hde|hed
    · exact prefix_generated_of_ordered_equal T n d e hd he hde v w p q hh
    · exact .symm _ _ (prefix_generated_of_ordered_equal T n e d he hd hed w v q p hh.symm)

theorem injective_inclusion (T : LevelTree) (n : ℕ) : Injective (inclusion T n) := by
  intro x y h
  induction x using Quotient.inductionOn with
  | h x =>
    induction y using Quotient.inductionOn with
    | h y =>
      exact Quotient.sound ((correctedFiniteRelationTarget_holds T n x y).mpr
        (Quotient.exact h))

theorem continuous_inclusion (T : LevelTree) (n : ℕ) : Continuous (inclusion T n) :=
  continuous_quot_lift _ ((InfiniteCorrected.quotientMap T).continuous.comp continuous_subtype_val)

theorem isCompact_prefixBlocks (T : LevelTree) (n : ℕ) :
    IsCompact {x : InfiniteCorrected.BlockSum T | x.1.1 ≤ n} := by
  have hs : {x : InfiniteCorrected.BlockSum T | x.1.1 ≤ n} =
      ⋃ d : Fin (n+1), ⋃ v : Vertex T d,
        range (fun p : FiniteKinkPlumbing.Space (T.sign d v) =>
          (⟨⟨d.val,v⟩,p⟩ : InfiniteCorrected.BlockSum T)) := by
    ext x
    constructor
    · rintro hx
      rcases x with ⟨⟨d,v⟩,p⟩
      exact mem_iUnion.mpr ⟨⟨d,Nat.lt_succ_of_le hx⟩,mem_iUnion.mpr ⟨v,p,rfl⟩⟩
    · rintro hx
      obtain ⟨d,hv⟩ := mem_iUnion.mp hx
      obtain ⟨v,p,rfl⟩ := mem_iUnion.mp hv
      exact Nat.le_of_lt_succ d.isLt
  rw [hs]
  exact isCompact_iUnion (fun d => isCompact_iUnion (fun v =>
    isCompact_range (show Continuous (fun p : FiniteKinkPlumbing.Space (T.sign d v) =>
      (⟨⟨d.val,v⟩,p⟩ : InfiniteCorrected.BlockSum T)) from continuous_sigmaMk (σ := fun a : InfiniteCorrected.Index T =>
      FiniteKinkPlumbing.Space (T.sign a.1 a.2)) (i := ⟨d.val,v⟩))))

instance compactPrefix (T : LevelTree) (n : ℕ) : CompactSpace (PrefixBlocks T n) :=
  isCompact_iff_compactSpace.mp (isCompact_prefixBlocks T n)

instance compactStage (T : LevelTree) (n : ℕ) : CompactSpace (Stage T n) := inferInstance

instance t2BlockUnion (T : LevelTree) : T2Space (InfiniteCorrected.BlockUnion T) :=
  (InfiniteCorrected.homeomorph T).symm.t2Space

theorem correctedFiniteEmbeddingTarget_holds : correctedFiniteEmbeddingTarget := by
  intro T n
  exact ⟨(continuous_inclusion T n).isClosedEmbedding (injective_inclusion T n),
    fun _ _ _ _ => rfl⟩

instance t2Stage (T : LevelTree) (n : ℕ) : T2Space (Stage T n) :=
  (correctedFiniteEmbeddingTarget_holds T n).1.isEmbedding.t2Space

theorem correctedFiniteFinalTopologyTarget_holds : correctedFiniteFinalTopologyTarget := by
  intro T Y _ f
  constructor
  · intro hf n
    exact hf.comp (continuous_inclusion T n)
  · intro hf
    apply isQuotientMap_quotient_mk'.continuous_iff.mpr
    apply continuous_sigma
    rintro ⟨d,v⟩
    exact (hf d).comp (stageBlock T d d le_rfl v).continuous

end Poincare4D.ActualCorrectedInfiniteCasson
#print axioms Poincare4D.ActualCorrectedInfiniteCasson.correctedFiniteRelationTarget_holds
#print axioms Poincare4D.ActualCorrectedInfiniteCasson.correctedFiniteEmbeddingTarget_holds
#print axioms Poincare4D.ActualCorrectedInfiniteCasson.correctedFiniteFinalTopologyTarget_holds
