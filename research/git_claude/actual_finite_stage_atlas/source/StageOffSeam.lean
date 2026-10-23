import StageStarTarget

/-!
# CL-ACTUAL-FINITE-STAGE-ATLAS: off-seam single-block patches and the cover classification

This module is my own part of the contract. It does not touch root's `starMap`/`starOpenSet` proofs; it uses only the
frozen definitions of `StageStarTarget` (`starOpenSet`, `childVertex`).
- Block classification in `Stage T N`, from the canonical region lemmas (`disjoint_regions`, `region_nested`,
  `block_not_mem_two_levels`). Two original blocks that share a point are the same block, or a parent and one of its
  children; never two levels apart.
- `offSeamSet T N d v`, the complement of the (finite, closed) union of all OTHER blocks: open, inside block `(d,v)`.
  The block restricted over it is an open embedding, and there root's `retainedStageBoundary` is EXACTLY the block's
  physical boundary, because every removed incoming or outgoing piece lies in another block.
- `offSeam_chart`: the block's own `FiniteKinkBoundary.exists_chart`, transported.
- `seam_mem_starOpenSet`: a point on a parent/child seam lies in the parent's `starOpenSet`.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualFiniteStageOffSeam
open Set Metric Topology Function GlobalSelfPlumbing DifferentialGeometry.Topology
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree
open ActualCorrectedInfiniteCasson ActualStageRetainedBoundary CoreFramedTubeBridge

variable (T : LevelTree) (N : ℕ)

/-! ## Which original blocks can share a point of `Stage T N` -/

theorem nodeBlock_eq_of_stage {d e : ℕ} {hd : d ≤ N} {he : e ≤ N} {v : Vertex T d} {w : Vertex T e}
    {p : FiniteKinkPlumbing.Space (T.sign d v)} {q : FiniteKinkPlumbing.Space (T.sign e w)}
    (h : stageBlock T N d hd v p = stageBlock T N e he w q) :
    CassonDesignRealization.ArbitraryTree.nodeBlock T d v p = CassonDesignRealization.ArbitraryTree.nodeBlock T e w q :=
  congrArg (fun x => (InfiniteCorrected.homeomorph T (inclusion T N x)).val) h

theorem same_level {d : ℕ} {hd hd' : d ≤ N} {v w : Vertex T d}
    {p : FiniteKinkPlumbing.Space (T.sign d v)} {q : FiniteKinkPlumbing.Space (T.sign d w)}
    (h : stageBlock T N d hd v p = stageBlock T N d hd' w q) : v = w := by
  by_contra hv
  have h' := nodeBlock_eq_of_stage T N h
  exact disjoint_left.mp (CassonDesignRealization.ArbitraryTree.disjoint_regions T d hv)
    ⟨CassonDesignRealization.ArbitraryTree.block (T.sign d v) p,rfl⟩ ⟨CassonDesignRealization.ArbitraryTree.block (T.sign d w) q,h'.symm⟩

theorem adjacent_level {d : ℕ} {hd : d ≤ N} {hd' : d+1 ≤ N} {v : Vertex T d} {w : Vertex T (d+1)}
    {p : FiniteKinkPlumbing.Space (T.sign d v)} {q : FiniteKinkPlumbing.Space (T.sign (d+1) w)}
    (h : stageBlock T N d hd v p = stageBlock T N (d+1) hd' w q) : (T.children d w).1 = v := by
  by_contra hv
  have h' := nodeBlock_eq_of_stage T N h
  exact disjoint_left.mp (CassonDesignRealization.ArbitraryTree.disjoint_regions T d (Ne.symm hv))
    ⟨CassonDesignRealization.ArbitraryTree.block (T.sign d v) p,rfl⟩
    (CassonDesignRealization.ArbitraryTree.region_nested T d w ⟨CassonDesignRealization.ArbitraryTree.block (T.sign (d+1) w) q,h'.symm⟩)

theorem far_levels {d e : ℕ} (hde : d+2 ≤ e) {hd : d ≤ N} {he : e ≤ N} {v : Vertex T d} {w : Vertex T e}
    (p : FiniteKinkPlumbing.Space (T.sign d v)) (q : FiniteKinkPlumbing.Space (T.sign e w)) :
    stageBlock T N d hd v p ≠ stageBlock T N e he w q := by
  intro h
  have h' := nodeBlock_eq_of_stage T N h
  have hm : CassonDesignRealization.ArbitraryTree.nodeBlock T e w q ∈ InfiniteCorrected.levelSet T (d+2) :=
    InfiniteCorrected.antitone_levelSet T hde (mem_iUnion.mpr ⟨w,⟨CassonDesignRealization.ArbitraryTree.block (T.sign e w) q,rfl⟩⟩)
  rw [← h'] at hm
  exact InfiniteCorrected.block_not_mem_two_levels T d v p hm

/-- Every point of `Stage T N` is a point of some original block (levels `0..N`). -/
theorem exists_block (x : Stage T N) :
    ∃ (d : ℕ) (hd : d ≤ N) (v : Vertex T d) (p : FiniteKinkPlumbing.Space (T.sign d v)),
      stageBlock T N d hd v p = x := by
  induction x using Quotient.inductionOn with
  | h x =>
    rcases x with ⟨⟨⟨d,v⟩,p⟩,hd⟩
    exact ⟨d,hd,v,p,rfl⟩

theorem child_of_parent {d : ℕ} {v : Vertex T d} {w : Vertex T (d+1)} (h : (T.children d w).1 = v) :
    ∃ k, w = ActualStageStarNeighborhood.childVertex T d v k := by
  generalize hc : T.children d w = c at h
  rcases c with ⟨v',k⟩
  change v' = v at h
  subst h
  exact ⟨k,((T.children d).symm_apply_apply w).symm.trans (congrArg (T.children d).symm hc)⟩

theorem index_ne_of_level_ne {d e : ℕ} {v : Vertex T d} {w : Vertex T e} (h : e ≠ d) :
    (⟨e,w⟩ : InfiniteCorrected.Index T) ≠ ⟨d,v⟩ :=
  fun he => h (congrArg Sigma.fst he)

/-- The whole explicit outgoing torus of port `k` lies in the child block of that port (all normal parameters). -/
theorem explicit_mem_child_range {d : ℕ} (hd : d+1 ≤ N) (v : Vertex T d) (k : Fin (T.kinkCount d v))
    (a : FiniteKinkPorts.OuterTorus (childCounts T d v k)) :
    stageBlock T N d (le_trans (Nat.le_succ d) hd) v (explicitAttachMap (T.sign d v) (childCounts T d v) k a) ∈
      range (stageBlock T N (d+1) hd (ActualStageStarNeighborhood.childVertex T d v k)) := by
  have key : ∀ (w : Vertex T (d+1)) (c : Σ u : Vertex T d,Fin (T.kinkCount d u)) (_ : T.children d w = c)
      (a : FiniteKinkPorts.OuterTorus (T.kinkCount (d+1) w)),
      stageBlock T N d (le_trans (Nat.le_succ d) hd) c.1
        (explicitAttachMap (T.sign d c.1) (fun _ => T.kinkCount (d+1) w) c.2 a) ∈
          range (stageBlock T N (d+1) hd w) := by
    intro w c hc a
    subst hc
    exact ⟨_,(complete_corrected_seam T N d hd w a).symm⟩
  exact key (ActualStageStarNeighborhood.childVertex T d v k) ⟨v,k⟩ ((T.children d).apply_symm_apply _) a

/-! ## Off every seam: the complement of all OTHER original blocks -/

def otherBlocks (d : ℕ) (v : Vertex T d) : Set (Stage T N) :=
  ⋃ e : Fin (N+1),⋃ w : Vertex T e,
    {x | (⟨e,w⟩ : InfiniteCorrected.Index T) ≠ ⟨d,v⟩ ∧ x ∈ range (stageBlock T N e (Nat.le_of_lt_succ e.isLt) w)}

def offSeamSet (d : ℕ) (v : Vertex T d) : Set (Stage T N) := (otherBlocks T N d v)ᶜ

theorem isClosed_otherBlocks (d : ℕ) (v : Vertex T d) : IsClosed (otherBlocks T N d v) := by
  apply isClosed_iUnion_of_finite
  intro e
  apply isClosed_iUnion_of_finite
  intro w
  exact isClosed_const.inter (isClosedEmbedding_stageBlock T N e _ w).isClosed_range

theorem isOpen_offSeamSet (d : ℕ) (v : Vertex T d) : IsOpen (offSeamSet T N d v) :=
  (isClosed_otherBlocks T N d v).isOpen_compl

theorem mem_otherBlocks {d e : ℕ} (he : e ≤ N) {v : Vertex T d} {w : Vertex T e}
    (hne : (⟨e,w⟩ : InfiniteCorrected.Index T) ≠ ⟨d,v⟩) (q : FiniteKinkPlumbing.Space (T.sign e w)) :
    stageBlock T N e he w q ∈ otherBlocks T N d v :=
  mem_iUnion.mpr ⟨⟨e,Nat.lt_succ_of_le he⟩,mem_iUnion.mpr ⟨w,hne,q,rfl⟩⟩

theorem offSeam_subset_range (d : ℕ) (hd : d ≤ N) (v : Vertex T d) :
    offSeamSet T N d v ⊆ range (stageBlock T N d hd v) := by
  intro x hx
  obtain ⟨e,he,w,q,rfl⟩ := exists_block T N x
  by_cases hne : (⟨e,w⟩ : InfiniteCorrected.Index T) = ⟨d,v⟩
  · obtain ⟨rfl,hw⟩ := Sigma.mk.inj hne
    obtain rfl := eq_of_heq hw
    exact ⟨q,rfl⟩
  · exact absurd (mem_otherBlocks T N he hne q) hx

/-- An embedding restricted over an open subset of its range is an open embedding. -/
theorem isOpenEmbedding_restrict {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {E : X → Y}
    (hE : IsEmbedding E) {S : Set Y} (hS : IsOpen S) (hsub : S ⊆ range E) :
    IsOpenEmbedding (fun x : E ⁻¹' S => E x.val) := by
  refine ⟨hE.comp IsEmbedding.subtypeVal,?_⟩
  have he : range (fun x : E ⁻¹' S => E x.val) = S := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact x.2
    · intro hy
      obtain ⟨x,rfl⟩ := hsub hy
      exact ⟨⟨x,hy⟩,rfl⟩
  rw [he]
  exact hS

/-- **Exact boundary agreement off every seam.** There every removed incoming/outgoing piece would lie in another
block, so root's retained boundary is the block's own physical boundary. -/
theorem offSeam_boundary_iff (d : ℕ) (hd : d ≤ N) (v : Vertex T d) (p : FiniteKinkPlumbing.Space (T.sign d v))
    (hp : stageBlock T N d hd v p ∈ offSeamSet T N d v) :
    stageBlock T N d hd v p ∈ retainedStageBoundary T N ↔ p ∈ FiniteKinkBoundary.boundarySet (T.sign d v) := by
  rw [stageBlock_mem_iff]
  change p ∈ FiniteKinkBoundary.boundarySet (T.sign d v) ∧ (d ≠ 0 → p ∈ incomingKept (T.sign d v)) ∧
    (d < N → p ∈ ActualCorrectedAttachmentBoundary.keptParent (T.sign d v) (childCounts T d v)) ↔ _
  refine ⟨fun h => h.1,fun hb => ⟨hb,?_,?_⟩⟩
  · intro hd0
    refine ⟨hb,?_⟩
    rintro ⟨a,_,rfl⟩
    obtain ⟨d',rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd0
    apply hp
    have hm := mem_otherBlocks T N (le_trans (Nat.le_succ d') hd)
      (index_ne_of_level_ne T (v := v) (w := (T.children d' v).1) (Nat.ne_of_lt (Nat.lt_succ_self d')))
      (explicitAttachMap (T.sign d' (T.children d' v).1) (fun _ => T.kinkCount (d'+1) v) (T.children d' v).2 a)
    rwa [complete_corrected_seam T N d' hd v a] at hm
  · intro hdN
    refine ⟨hb,?_⟩
    rintro ⟨⟨k,a⟩,_,rfl⟩
    apply hp
    obtain ⟨q,hq⟩ := explicit_mem_child_range T N hdN v k a
    have hm := mem_otherBlocks T N hdN
      (index_ne_of_level_ne T (v := v) (w := ActualStageStarNeighborhood.childVertex T d v k)
        (Nat.ne_of_gt (Nat.lt_succ_self d))) q
    rw [hq] at hm
    exact hm

/-- **Off-seam chart**: the block's own boundary atlas, transported through the open restriction. -/
theorem offSeam_chart (d : ℕ) (hd : d ≤ N) (v : Vertex T d) (p : FiniteKinkPlumbing.Space (T.sign d v))
    (hp : stageBlock T N d hd v p ∈ offSeamSet T N d v) :
    ∃ e : OpenPartialHomeomorph (Stage T N) (EuclideanHalfSpace 4),
      stageBlock T N d hd v p ∈ e.source ∧
        HalfSpaceBoundaryRestriction.Compatible e (retainedStageBoundary T N) := by
  let E := stageBlock T N d hd v
  let : Nonempty (E ⁻¹' offSeamSet T N d v) := ⟨⟨p,hp⟩⟩
  have hs := ((isOpen_offSeamSet T N d v).preimage E.continuous).isOpenEmbedding_subtypeVal
  have ht := isOpenEmbedding_restrict (isClosedEmbedding_stageBlock T N d hd v).isEmbedding
    (isOpen_offSeamSet T N d v) (offSeam_subset_range T N d hd v)
  obtain ⟨e,he,hcomp⟩ := FiniteKinkBoundary.exists_chart (T.sign d v) p
  refine ⟨ActualAttachmentAtlas.transportChart Subtype.val hs _ ht e,
    ActualAttachmentAtlas.transportChart_mem Subtype.val hs _ ht e ⟨p,hp⟩ he,?_⟩
  apply ActualAttachmentBoundary.transportChart_compatible
  exact fun y hy => (hcomp y.val hy).trans (offSeam_boundary_iff T N d hd v y.val y.2).symm

/-! ## The cover: a point on two blocks is on a parent/child seam and lies in that parent's star open set -/

theorem seam_mem_starOpenSet {d : ℕ} (hd : d ≤ N) (hd' : d+1 ≤ N) {v : Vertex T d} {w : Vertex T (d+1)}
    (hw : (T.children d w).1 = v) (p : FiniteKinkPlumbing.Space (T.sign d v))
    (q : FiniteKinkPlumbing.Space (T.sign (d+1) w)) (h : stageBlock T N d hd v p = stageBlock T N (d+1) hd' w q) :
    stageBlock T N d hd v p ∈ ActualStageStarNeighborhood.starOpenSet T N d v := by
  intro hx
  obtain ⟨f,hf⟩ := mem_iUnion.mp hx
  rcases f with ⟨f,hfN⟩
  obtain ⟨u,hu⟩ := mem_iUnion.mp hf
  obtain ⟨hns,r,hr⟩ := hu
  change stageBlock T N f (Nat.le_of_lt_succ hfN) u r = stageBlock T N d hd v p at hr
  rcases lt_trichotomy f d with hlt|heq|hgt
  · exact far_levels T N (by dsimp only; omega) r q (hr.trans h)
  · subst heq
    have huv := same_level T N hr
    subst huv
    exact hns (Or.inl rfl)
  · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with he|he
    · subst he
      have huw := same_level T N (hr.trans h)
      subst huw
      obtain ⟨k,hk⟩ := child_of_parent T hw
      exact hns (Or.inr ⟨k,congrArg (fun z => (⟨d+1,z⟩ : InfiniteCorrected.Index T)) hk⟩)
    · exact far_levels T N (by dsimp only; omega) p r hr.symm

end Poincare4D.ActualFiniteStageOffSeam
