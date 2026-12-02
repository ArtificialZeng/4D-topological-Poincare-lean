import ActualUpperParentConnector

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualMitosis
open Set Function Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open PlacementContractR3 (Stage stageMap blockIn rootMark RootTorus)
open CassonDesignRealization.ArbitraryTree (region isClosedEmbedding_nodeBlock)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (levelSet antitone_levelSet)
open SmoothStageLead

section Gluing

variable {A B X Y : Type} [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace Y]
  (i : A → B) (f : A → X) (g : C(B,Y)) (h : C(X,Y))

private def glueMap (hg : ∀ a, g (i a) = h (f a)) : C(AdjunctionSpace i f,Y) :=
  ⟨Quot.lift (Sum.elim g h) (by
    rintro _ _ ⟨a,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact hg a
    · exact (hg a).symm),
    continuous_adjunction_lift _ _ _ (g.continuous.sumElim h.continuous)⟩

private theorem glueMap_injective (hg : ∀ a, g (i a) = h (f a)) (hi : Injective g)
    (hf : Injective h) (hc : ∀ b x, g b = h x → ∃ a, b = i a ∧ x = f a) :
    Injective (glueMap i f g h hg) := by
  have cross (b : B) (x : X) (he : g b = h x) :
      adjunctionCell i f b = adjunctionLower (i := i) f x := by
    obtain ⟨a,rfl,rfl⟩ := hc b x he
    exact adjunction_coherence i f a
  intro p q he
  induction p using Quot.ind with
  | mk p =>
    induction q using Quot.ind with
    | mk q =>
      rcases p with p | p <;> rcases q with q | q
      · exact congrArg (adjunctionCell i f) (hi he)
      · exact cross p q he
      · exact (cross q p he.symm).symm
      · exact congrArg (adjunctionLower (i := i) f) (hf he)

private theorem compact_glue [CompactSpace B] [CompactSpace X] : CompactSpace (AdjunctionSpace i f) :=
  (isQuotientMap_adjunctionMk i f).surjective.compactSpace (continuous_adjunctionMk _ _)

end Gluing

variable (T : LevelTree) (v : Vertex T 6)

def firstLegTip (w : BranchVertex T v 1) : BranchVertex T v 1 × I := (w,1)

abbrev FirstParentComb :=
  AdjunctionSpace (firstLegTip T v) (firstBranchFoot T v)

def firstCombExit (w : BranchVertex T v 1) : FirstParentComb T v :=
  adjunctionCell (firstLegTip T v) (firstBranchFoot T v) (w,0)

private theorem comb_coherence (w : BranchVertex T v 1) :
    firstParentConnectorLegFamily T v (firstLegTip T v w) =
      firstParentBackbone T v (firstBranchFoot T v w) :=
  firstParentConnectorLeg_one T v w

def firstParentCombMap : C(FirstParentComb T v, ParentBlock T v) :=
  glueMap _ _ _ _ (comb_coherence T v)

theorem firstParentCombMap_injective : Injective (firstParentCombMap T v) := by
  apply glueMap_injective _ _ _ _ _ (firstParentConnectorLegFamily_injective T v)
    (firstParentBackbone_injective T v)
  rintro ⟨w,t⟩ x h
  obtain ⟨rfl,rfl⟩ := (firstParentConnectorLeg_eq_backbone_iff T v w t x).mp h
  exact ⟨w,rfl,rfl⟩

theorem firstParentCombMap_off_boundary (p : FirstParentComb T v) :
    firstParentCombMap T v p ∉ FiniteKinkBoundary.boundarySet (T.sign 6 v) := by
  induction p using Quot.ind with
  | mk p =>
    rcases p with ⟨w,t⟩ | x
    · exact firstParentConnectorLeg_off_boundary T v w t
    · exact firstParentBackbone_off_boundary T v x

theorem firstParentCombMap_eq_arc_iff (z : FirstParentComb T v) (w : BranchVertex T v 1)
    (t : I) :
    firstParentCombMap T v z = firstParentArc T v w t ↔
      z = firstCombExit T v w ∧ t = 1 := by
  constructor
  · intro h
    induction z using Quot.ind with
    | mk p =>
      rcases p with ⟨u,r⟩ | x
      · obtain ⟨rfl,rfl,rfl⟩ := (firstParentConnectorLeg_eq_arc_iff T v u w r t).mp h
        exact ⟨rfl,rfl⟩
      · exact (firstParentBackbone_ne_arc T v x w t h).elim
  · rintro ⟨rfl,rfl⟩
    exact firstParentConnectorLeg_zero T v w

def firstParentEntryFamily : C(BranchVertex T v 1 × I,ParentBlock T v) :=
  ⟨fun p => firstParentArc T v p.1 p.2, by
    rw [continuous_prod_of_discrete_left]
    exact fun w => (firstParentArc T v w).continuous⟩

theorem firstParentEntryFamily_injective : Injective (firstParentEntryFamily T v) := by
  intro p q he
  apply (isClosedEmbedding_firstParentArcFamily T v).injective
  exact congrArg (fun p => branchStep T v 0 (branchRootHomeomorph T v p)) he

/-- A finite parent tree: an interval with one leg per port, each extended by its marked entry edge. -/
abbrev FirstParentTree :=
  AdjunctionSpace (firstLegTip T v) (firstCombExit T v)

instance : CompactSpace (FirstParentComb T v) :=
  compact_glue (firstLegTip T v) (firstBranchFoot T v)

instance : CompactSpace (FirstParentTree T v) :=
  compact_glue (firstLegTip T v) (firstCombExit T v)

def firstParentTreeLeaf (w : BranchVertex T v 1) : FirstParentTree T v :=
  adjunctionCell (firstLegTip T v) (firstCombExit T v) (w,0)

def firstParentTreeMap : C(FirstParentTree T v,ParentBlock T v) :=
  glueMap _ _ (firstParentEntryFamily T v) (firstParentCombMap T v)
    (fun w => (firstParentConnectorLeg_zero T v w).symm)

theorem isClosedEmbedding_firstParentTreeMap : IsClosedEmbedding (firstParentTreeMap T v) := by
  apply (firstParentTreeMap T v).continuous.isClosedEmbedding
  apply glueMap_injective _ _ _ _ _ (firstParentEntryFamily_injective T v)
    (firstParentCombMap_injective T v)
  rintro ⟨w,t⟩ z h
  obtain ⟨rfl,rfl⟩ := (firstParentCombMap_eq_arc_iff T v z w t).mp h.symm
  exact ⟨w,rfl,rfl⟩

theorem firstParentTreeMap_entry (w : BranchVertex T v 1) (t : I) :
    firstParentTreeMap T v (adjunctionCell (firstLegTip T v) (firstCombExit T v) (w,t)) =
      firstParentArc T v w t := rfl

theorem firstParentTreeMap_leg (w : BranchVertex T v 1) (t : I) :
    firstParentTreeMap T v (adjunctionLower (i := firstLegTip T v) (firstCombExit T v)
      (adjunctionCell (firstLegTip T v) (firstBranchFoot T v) (w,t))) =
      firstParentConnectorLeg T v w t := rfl

theorem firstParentTreeMap_backbone (t : ParentBackbone T v) :
    firstParentTreeMap T v (adjunctionLower (i := firstLegTip T v) (firstCombExit T v)
      (adjunctionLower (i := firstLegTip T v) (firstBranchFoot T v) t)) =
      firstParentBackbone T v t := rfl

theorem firstParentTreeMap_leaf (w : BranchVertex T v 1) :
    firstParentTreeMap T v (firstParentTreeLeaf T v w) =
      firstParentMark T v ⟨w,axisMark (FirstCount T v w)⟩ :=
  firstParentArc_zero T v w

theorem firstParentTreeMap_boundary_iff (p : FirstParentTree T v) :
    firstParentTreeMap T v p ∈ FiniteKinkBoundary.boundarySet (T.sign 6 v) ↔
      ∃ w, p = firstParentTreeLeaf T v w := by
  constructor
  · intro hp
    induction p using Quot.ind with
    | mk p =>
      rcases p with ⟨w,t⟩ | z
      · by_cases ht : t = 0
        · subst t
          exact ⟨w,rfl⟩
        · exact (firstParentArc_off_parent_boundary T v w ht hp).elim
      · exact (firstParentCombMap_off_boundary T v z hp).elim
  · rintro ⟨w,rfl⟩
    change firstParentArc T v w 0 ∈ _
    rw [firstParentArc_explicit_zero]
    exact CoreFramedTubeBridge.explicitAttachMap_mem_boundary _ _ _ _

theorem firstParentTreeMap_avoids_full_marks (p : FirstParentTree T v)
    (hp : ∀ w, p ≠ firstParentTreeLeaf T v w) :
    firstParentTreeMap T v p ∉ range (firstParentMark T v) := by
  rintro ⟨⟨w,a⟩,he⟩
  have h : firstParentMark T v ⟨w,a⟩ ∈ FiniteKinkBoundary.boundarySet (T.sign 6 v) := by
    rw [firstParentMark_apply]
    exact CoreFramedTubeBridge.explicitAttachMap_mem_boundary _ _ _ _
  obtain ⟨u,hu⟩ := (firstParentTreeMap_boundary_iff T v p).mp (he ▸ h)
  exact hp u hu

def firstParentTreeInBranch : C(FirstParentTree T v, Branch T v 1) :=
  (branchStep T v 0).comp
    (((branchRootHomeomorph T v) : C(_, _)).comp (firstParentTreeMap T v))

theorem firstParentTreeInBranch_leaf (w : BranchVertex T v 1) :
    firstParentTreeInBranch T v (firstParentTreeLeaf T v w) = firstCollarArc T v w 1 :=
  firstParentArcInBranch_zero T v w

theorem firstParentTreeInBranch_interior (p : FirstParentTree T v)
    (hp : ∀ w, p ≠ firstParentTreeLeaf T v w) :
    (firstParentTreeInBranch T v p).val ∈ interiorImage T 7 6 (by decide) v := by
  refine ⟨firstParentTreeMap T v p, ?_, rfl⟩
  intro h
  obtain ⟨w,hw⟩ := (firstParentTreeMap_boundary_iff T v p).mp h
  exact hp w hw

theorem firstParentTreeInBranch_injective : Injective (firstParentTreeInBranch T v) := by
  intro p q he
  apply (isClosedEmbedding_firstParentTreeMap T v).injective
  exact (isClosedEmbedding_nodeBlock T 6 v).injective
    (congrArg (fun x : Branch T v 1 => x.val.val) he)

/-- The full tree and accepted child complex meet only at the prescribed seam points. -/
theorem firstParentTree_eq_child_iff (p : FirstParentTree T v) (x : FirstChildComplex T v) :
    firstParentTreeInBranch T v p = firstChildComplexMap T v x ↔
      ∃ w, p = firstParentTreeLeaf T v w ∧ x = firstChildComplexTip T v w := by
  constructor
  · intro he
    have hb : firstParentTreeMap T v p ∈ FiniteKinkBoundary.boundarySet (T.sign 6 v) := by
      by_contra hn
      have hi : (firstParentTreeInBranch T v p).val ∈ interiorImage T 7 6 (by decide) v :=
        ⟨firstParentTreeMap T v p,hn,rfl⟩
      obtain ⟨w,q,hq⟩ := firstChildComplexMap_mem_child T v x
      have hs := (congrArg (fun r : Branch T v 1 => r.val) he).trans hq
      let y := blockIn T 6 6 le_rfl v (firstParentTreeMap T v p)
      change stageMap T (Nat.le_succ 6) y = blockIn T 7 7 le_rfl w.val q at hs
      obtain ⟨a,_,hc⟩ := (ActualCorrectedFrontier.old_eq_child_iff T 6 y w.val q).mp hs
      have hseam : (firstParentTreeInBranch T v p).val ∈ seamLocus T 7 := by
        change stageMap T (Nat.le_succ 6) y ∈ seamLocus T 7
        rw [hs]
        exact mem_iUnion.mpr ⟨firstSeam T v w,a,congrArg (blockIn T 7 7 le_rfl w.val) hc.symm⟩
      exact interiorImage_not_blockBoundary T 7 6 _ v hi
        (SBA5.BaseR2.seam_subset_boundary T 7 hseam)
    obtain ⟨w,rfl⟩ := (firstParentTreeMap_boundary_iff T v p).mp hb
    exact ⟨w,rfl,(isClosedEmbedding_firstChildComplexMap T v).injective
      (he.symm.trans ((firstParentTreeInBranch_leaf T v w).trans (firstChildComplexMap_arc T v w 1).symm))⟩
  · rintro ⟨w,rfl,rfl⟩
    exact (firstParentTreeInBranch_leaf T v w).trans (firstChildComplexMap_arc T v w 1).symm

/-- The full physical first-successor complex, with a parent tree and the original child graphs. -/
abbrev FirstSuccessorComplex :=
  AdjunctionSpace (firstParentTreeLeaf T v) (firstChildComplexTip T v)

instance : CompactSpace (FirstSuccessorComplex T v) :=
  compact_glue (firstParentTreeLeaf T v) (firstChildComplexTip T v)

def firstSuccessorComplexMap : C(FirstSuccessorComplex T v,Branch T v 1) :=
  glueMap _ _ (firstParentTreeInBranch T v) (firstChildComplexMap T v)
    (fun w => (firstParentTree_eq_child_iff T v _ _).mpr ⟨w,rfl,rfl⟩)

theorem isClosedEmbedding_firstSuccessorComplexMap :
    IsClosedEmbedding (firstSuccessorComplexMap T v) := by
  apply (firstSuccessorComplexMap T v).continuous.isClosedEmbedding
  exact glueMap_injective _ _ _ _ _ (firstParentTreeInBranch_injective T v)
    (isClosedEmbedding_firstChildComplexMap T v).injective
    (fun p x => (firstParentTree_eq_child_iff T v p x).mp)

theorem firstSuccessorComplexMap_parent (p : FirstParentTree T v) :
    firstSuccessorComplexMap T v
      (adjunctionCell (firstParentTreeLeaf T v) (firstChildComplexTip T v) p) =
      firstParentTreeInBranch T v p := rfl

theorem firstSuccessorComplexMap_child (x : FirstChildComplex T v) :
    firstSuccessorComplexMap T v
      (adjunctionLower (i := firstParentTreeLeaf T v) (firstChildComplexTip T v) x) =
      firstChildComplexMap T v x := rfl

theorem firstSuccessorComplexMap_avoids_rootMark (p : FirstSuccessorComplex T v)
    (a : RootTorus T) :
    (firstSuccessorComplexMap T v p).val ≠ rootMark T 7 a := by
  intro h
  have hx := branch_subset_region T v 1 (firstSuccessorComplexMap T v p)
  have hv := (congrArg (fun x : Stage T 7 => x.val) h).trans (rootMark_val T 7 a)
  exact rootOuter_not_mem_firstLevel T a
    (hv ▸ antitone_levelSet T (by decide : 1 ≤ 6) (mem_iUnion.mpr ⟨v,hx⟩))

end Poincare4D.ActualMitosis
