import StageStarMap

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualStageStarNeighborhood
open Set Metric Topology Function GlobalSelfPlumbing DifferentialGeometry.Topology
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree
open ActualCorrectedInfiniteCasson ActualStageRetainedBoundary CoreFramedTubeBridge

theorem isClosed_externalBlocks (T : LevelTree) (N d : ℕ) (v : Vertex T d) :
    IsClosed (externalBlocks T N d v) := by
  apply isClosed_iUnion_of_finite fun e => isClosed_iUnion_of_finite fun w => ?_
  by_cases h : selectedIndex T d v ⟨e,w⟩
  · simpa only [h,not_true_eq_false,false_and,ofPred_false] using (isClosed_empty : IsClosed (∅ : Set (Stage T N)))
  · simpa only [h,not_false_eq_true,true_and,ofPred_mem_eq] using
      (isClosedEmbedding_stageBlock T N e (Nat.le_of_lt_succ e.isLt) w).isClosed_range

theorem isOpen_starOpenSet (T : LevelTree) (N d : ℕ) (v : Vertex T d) :
    IsOpen (starOpenSet T N d v) := (isClosed_externalBlocks T N d v).isOpen_compl

theorem mem_external_of_not_selected (T : LevelTree) (N d e : ℕ) (he : e ≤ N)
    (v : Vertex T d) (w : Vertex T e)
    (h : ¬ selectedIndex T d v ⟨e,w⟩) (p : FiniteKinkPlumbing.Space (T.sign e w)) :
    stageBlock T N e he w p ∈ externalBlocks T N d v :=
  mem_iUnion.mpr ⟨⟨e,Nat.lt_succ_of_le he⟩,mem_iUnion.mpr ⟨w,h,p,rfl⟩⟩

theorem index_selected_of_open (T : LevelTree) (N d e : ℕ) (he : e ≤ N)
    (v : Vertex T d) (w : Vertex T e) (p : FiniteKinkPlumbing.Space (T.sign e w))
    (hp : stageBlock T N e he w p ∈ starOpenSet T N d v) : selectedIndex T d v ⟨e,w⟩ := by
  by_contra h
  exact hp (mem_external_of_not_selected T N d e he v w h p)

theorem open_subset_range (T : LevelTree) (N d : ℕ) (hd : d+1 ≤ N) (v : Vertex T d) :
    starOpenSet T N d v ⊆ range (starMap T N d hd v) := by
  intro x hx
  induction x using Quotient.inductionOn with
  | h x =>
    rcases x with ⟨⟨⟨e,w⟩,p⟩,he⟩
    rcases index_selected_of_open T N d e he v w p hx with hs | ⟨k,hs⟩
    · have hed : e=d := congrArg Sigma.fst hs
      subst e
      have hw : w=v := eq_of_heq (Sigma.mk.inj hs).2
      subst w
      exact ⟨adjunctionLower (i := starMark T d v) (starAttach T d v) p,rfl⟩
    · have hed : e=d+1 := congrArg Sigma.fst hs
      subst e
      have hw : w=childVertex T d v k := eq_of_heq (Sigma.mk.inj hs).2
      subst w
      exact ⟨adjunctionCell (starMark T d v) (starAttach T d v) ⟨k,p⟩,rfl⟩

theorem restrictedMap_openEmbedding (T : LevelTree) (N d : ℕ) (hd : d+1 ≤ N) (v : Vertex T d) :
    IsOpenEmbedding (fun x : starMap T N d hd v ⁻¹' starOpenSet T N d v =>
      starMap T N d hd v x.val) := by
  refine ⟨(isClosedEmbedding_starMap T N d hd v).isEmbedding.comp IsEmbedding.subtypeVal,?_⟩
  have hr : range (fun x : starMap T N d hd v ⁻¹' starOpenSet T N d v =>
      starMap T N d hd v x.val) = starOpenSet T N d v := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      exact x.2
    · intro hz
      obtain ⟨x,hx⟩ := open_subset_range T N d hd v hz
      exact ⟨⟨x,by change starMap T N d hd v x ∈ starOpenSet T N d v; rw [hx]; exact hz⟩,hx⟩
  rw [hr]
  exact isOpen_starOpenSet T N d v

/-- Equality to a point of a later original block forces membership in its
level region. An original block misses all regions two levels below it. -/
theorem unequal_far_blocks (T : LevelTree) (e f : ℕ) (hef : e+2 ≤ f)
    (v : Vertex T e) (w : Vertex T f)
    (p : FiniteKinkPlumbing.Space (T.sign e v)) (q : FiniteKinkPlumbing.Space (T.sign f w)) :
    nodeBlock T e v p ≠ nodeBlock T f w q := by
  intro h
  have hm : nodeBlock T f w q ∈ InfiniteCorrected.levelSet T (e+2) :=
    InfiniteCorrected.antitone_levelSet T hef
      (mem_iUnion.mpr ⟨w,⟨block (T.sign f w) q,rfl⟩⟩)
  rw [←h] at hm
  exact InfiniteCorrected.block_not_mem_two_levels T e v p hm

theorem same_level_index_of_equal (T : LevelTree) (e : ℕ) (v w : Vertex T e)
    (p : FiniteKinkPlumbing.Space (T.sign e v)) (q : FiniteKinkPlumbing.Space (T.sign e w))
    (h : nodeBlock T e v p = nodeBlock T e w q) : v = w := by
  by_contra hne
  exact disjoint_left.mp (disjoint_regions T e hne)
    ⟨block (T.sign e v) p,rfl⟩ ⟨block (T.sign e w) q,h.symm⟩

/-- A point on the complete original parent/child seam cannot acquire a third
block representative. This includes all normal interiors AND the full rim. -/
theorem seam_representative_selected (T : LevelTree) (N d : ℕ) (hd : d+1 ≤ N) (v : Vertex T d)
    (a : FiniteKinkMarkedAttachment.Trace (childCounts T d v)) (e : ℕ) (he : e ≤ N)
    (w : Vertex T e) (p : FiniteKinkPlumbing.Space (T.sign e w))
    (h : stageBlock T N (d+1) hd (childVertex T d v a.1)
      (FiniteCorrectedOuterMark.correctedMark (childSigns T d v a.1) a.2) = stageBlock T N e he w p) :
    selectedIndex T d v ⟨e,w⟩ := by
  have hc := congrArg (fun z => (InfiniteCorrected.homeomorph T (inclusion T N z)).val) h
  have hp : nodeBlock T d v (starAttach T d v a) = nodeBlock T e w p := by
    have h0 := (seam_coherence T N d hd v a).symm.trans h
    exact congrArg (fun z => (InfiniteCorrected.homeomorph T (inclusion T N z)).val) h0
  have hlo : d ≤ e := by
    by_contra hh
    have he' : e+2 ≤ d+1 := by omega
    exact unequal_far_blocks T e (d+1) he' w (childVertex T d v a.1) p
      (FiniteCorrectedOuterMark.correctedMark (childSigns T d v a.1) a.2) hc.symm
  have hhi : e ≤ d+1 := by
    by_contra hh
    exact unequal_far_blocks T d e (by omega) v w (starAttach T d v a) p hp
  by_cases heq : e = d
  · subst e
    have hw := same_level_index_of_equal T d v w _ p hp
    subst w
    exact Or.inl rfl
  · have heq : e = d+1 := by omega
    subst e
    have hw := same_level_index_of_equal T (d+1) (childVertex T d v a.1) w _ p hc
    subst w
    exact Or.inr ⟨a.1,rfl⟩

theorem whole_seam_mem_open (T : LevelTree) (N d : ℕ) (hd : d+1 ≤ N) (v : Vertex T d)
    (a : FiniteKinkMarkedAttachment.Trace (childCounts T d v)) :
    stageBlock T N (d+1) hd (childVertex T d v a.1)
      (FiniteCorrectedOuterMark.correctedMark (childSigns T d v a.1) a.2) ∈ starOpenSet T N d v := by
  intro h
  obtain ⟨e,hw⟩ := mem_iUnion.mp h
  obtain ⟨w,hns,p,hp⟩ := mem_iUnion.mp hw
  exact hns (seam_representative_selected T N d hd v a e (Nat.le_of_lt_succ e.isLt) w p hp.symm)

end Poincare4D.ActualStageStarNeighborhood
