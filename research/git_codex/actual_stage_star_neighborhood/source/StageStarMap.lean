import StageStarTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualStageStarNeighborhood
open Set Metric Topology Function GlobalSelfPlumbing DifferentialGeometry.Topology
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree
open ActualCorrectedInfiniteCasson ActualStageRetainedBoundary CoreFramedTubeBridge

variable (T : LevelTree) (N d : ℕ) (hd : d+1 ≤ N) (v : Vertex T d)

abbrev starMark := correctedChildMark (childSigns T d v)
abbrev starAttach := FiniteKinkMarkedAttachment.parentMark
  (explicitAttachMap (T.sign d v) (childCounts T d v))

def childrenIn : C(FiniteKinkMarkedAttachment.Children (childSigns T d v),Stage T N) :=
  ⟨fun p => stageBlock T N (d+1) hd (childVertex T d v p.1) p.2,
    continuous_sigma fun k => (stageBlock T N (d+1) hd (childVertex T d v k)).continuous⟩

def parentIn : C(FiniteKinkPlumbing.Space (T.sign d v),Stage T N) :=
  stageBlock T N d (le_trans (Nat.le_succ d) hd) v

theorem seam_coherence (a : FiniteKinkMarkedAttachment.Trace (childCounts T d v)) :
    childrenIn T N d hd v (starMark T d v a) = parentIn T N d hd v (starAttach T d v a) := by
  rcases a with ⟨k,a⟩
  have h := complete_corrected_seam T N d hd (childVertex T d v k)
  have hk : T.children d (childVertex T d v k) = ⟨v,k⟩ :=
    (T.children d).apply_symm_apply ⟨v,k⟩
  rw [hk] at h
  exact (h a).symm

theorem childVertex_injective : Injective (childVertex T d v) := by
  intro k l h
  exact eq_of_heq (Sigma.mk.inj ((T.children d).symm.injective h)).2

theorem childrenIn_injective : Injective (childrenIn T N d hd v) := by
  rintro ⟨k,p⟩ ⟨l,q⟩ h
  have he := congrArg (fun z => (InfiniteCorrected.homeomorph T (inclusion T N z)).val) h
  change nodeBlock T (d+1) (childVertex T d v k) p = nodeBlock T (d+1) (childVertex T d v l) q at he
  have hk : k = l := by
    apply childVertex_injective T d v
    by_contra hne
    exact disjoint_left.mp (disjoint_regions T (d+1) hne)
      ⟨block (childSigns T d v k) p,rfl⟩ ⟨block (childSigns T d v l) q,he.symm⟩
  subst l
  have hp := (isClosedEmbedding_nodeBlock T (d+1) (childVertex T d v k)).injective he
  subst q
  rfl

theorem cross_iff (b : FiniteKinkMarkedAttachment.Children (childSigns T d v))
    (p : FiniteKinkPlumbing.Space (T.sign d v)) :
    childrenIn T N d hd v b = parentIn T N d hd v p ↔
      ∃ a, starMark T d v a = b ∧ starAttach T d v a = p := by
  constructor
  · intro h
    rcases b with ⟨k,q⟩
    have he := congrArg (fun z => (InfiniteCorrected.homeomorph T (inclusion T N z)).val) h.symm
    change nodeBlock T d v p = nodeBlock T (d+1) (childVertex T d v k) q at he
    have ha := InfiniteCorrected.adjacent_block_equal_iff T d (childVertex T d v k)
    have hk : T.children d (childVertex T d v k) = ⟨v,k⟩ :=
      (T.children d).apply_symm_apply ⟨v,k⟩
    rw [hk] at ha
    obtain ⟨a,hp,hq⟩ := (ha p q).mp he
    exact ⟨⟨k,a⟩,congrArg (Sigma.mk k) hq.symm,hp.symm⟩
  · rintro ⟨a,rfl,rfl⟩
    exact seam_coherence T N d hd v a

def starFold : C(FiniteKinkMarkedAttachment.Children (childSigns T d v) ⊕
    FiniteKinkPlumbing.Space (T.sign d v),Stage T N) :=
  ⟨Sum.elim (childrenIn T N d hd v) (parentIn T N d hd v),
    (childrenIn T N d hd v).continuous.sumElim (parentIn T N d hd v).continuous⟩

theorem fold_respects : ∀ x y, adjunctionRel (starMark T d v) (starAttach T d v) x y →
    starFold T N d hd v x = starFold T N d hd v y := by
  rintro x y ⟨a,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact seam_coherence T N d hd v a
  · exact (seam_coherence T N d hd v a).symm

def starMap : C(Star T d v,Stage T N) :=
  ⟨Quot.lift (starFold T N d hd v) (fold_respects T N d hd v),
    continuous_quot_lift _ (starFold T N d hd v).continuous⟩

@[simp] theorem starMap_child (k : Fin (T.kinkCount d v))
    (p : FiniteKinkPlumbing.Space (childSigns T d v k)) :
    starMap T N d hd v (adjunctionCell (starMark T d v) (starAttach T d v) ⟨k,p⟩) =
      stageBlock T N (d+1) hd (childVertex T d v k) p := rfl

@[simp] theorem starMap_parent (p : FiniteKinkPlumbing.Space (T.sign d v)) :
    starMap T N d hd v (adjunctionLower (i := starMark T d v) (starAttach T d v) p) =
      stageBlock T N d (le_trans (Nat.le_succ d) hd) v p := rfl

theorem starMap_injective : Injective (starMap T N d hd v) := by
  intro x y h
  obtain ⟨x,rfl⟩ := Quot.exists_rep x
  obtain ⟨y,rfl⟩ := Quot.exists_rep y
  change starFold T N d hd v x = starFold T N d hd v y at h
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      exact congrArg (adjunctionCell (starMark T d v) (starAttach T d v))
        (childrenIn_injective T N d hd v h)
    | inr y =>
      obtain ⟨a,ha,hb⟩ := (cross_iff T N d hd v x y).mp h
      exact Quot.sound ⟨a,Or.inl ⟨congrArg Sum.inl ha.symm,congrArg Sum.inr hb.symm⟩⟩
  | inr x =>
    cases y with
    | inl y =>
      obtain ⟨a,ha,hb⟩ := (cross_iff T N d hd v y x).mp h.symm
      exact Quot.sound ⟨a,Or.inr ⟨congrArg Sum.inl ha.symm,congrArg Sum.inr hb.symm⟩⟩
    | inr y =>
      exact congrArg (adjunctionLower (i := starMark T d v) (starAttach T d v))
        (injective_stageBlock T N d (le_trans (Nat.le_succ d) hd) v h)

theorem isClosedEmbedding_starMap : IsClosedEmbedding (starMap T N d hd v) :=
  (starMap T N d hd v).continuous.isClosedEmbedding (starMap_injective T N d hd v)

end Poincare4D.ActualStageStarNeighborhood
