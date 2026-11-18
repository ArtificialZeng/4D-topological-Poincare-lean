import ActualUpperParentArcs

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualMitosis
open Set Function Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology MappingCylinderHomotopy DoubleCylinderHomotopyEquiv
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open PlacementContractR3 (Stage stageMap blockIn)
open FiniteKinkParentReplacement (inclusion)
open FiniteChildrenCollarAbsorption (outerMap absorption)
open SmoothStageLead

variable (T : LevelTree) (v : Vertex T 6)

/-- The full closed attaching mark at an arbitrary point, with the original correction. -/
theorem firstParentMark_stage (w : BranchVertex T v 1)
    (a : FiniteKinkPorts.OuterTorus (FirstCount T v w)) :
    blockIn T 7 6 (by decide) v (firstParentMark T v ⟨w,a⟩) =
      (firstSeam T v w).childMark
        ((FiniteCorrectedOuterMark.markingTwist (T.sign 7 w.val)).symm a) := by
  let b := (FiniteCorrectedOuterMark.markingTwist (T.sign 7 w.val)).symm a
  have hp : blockIn T 6 6 le_rfl v (firstParentMark T v ⟨w,a⟩) =
      ActualCorrectedFrontier.attaching T 6 w.val b := by
    change ((branchRootHomeomorph T v) ((branchRootHomeomorph T v).symm
      (branchReparamAttach T v 0 w a))).val = _
    rw [Homeomorph.apply_symm_apply]
    rfl
  change stageMap T (Nat.le_succ 6)
    (blockIn T 6 6 le_rfl v (firstParentMark T v ⟨w,a⟩)) = _
  rw [hp]
  exact (ActualCorrectedFrontier.corrected_trace T 6 w.val b).symm

/-- The inward segment, including its free endpoint, avoids every full parent-side attaching torus. -/
theorem firstParentArc_avoids_full_marks (w : BranchVertex T v 1) {t : I} (ht : t ≠ 0) :
    firstParentArc T v w t ∉ range (firstParentMark T v) := by
  rintro ⟨⟨u,a⟩,ha⟩
  apply firstParentArc_avoids_seams T v w ht
  change blockIn T 7 6 (by decide) v (firstParentArc T v w t) ∈ seamLocus T 7
  rw [← ha, firstParentMark_stage]
  exact mem_iUnion.mpr ⟨firstSeam T v u, mem_range_self _⟩

/-- All points of the accepted child complex are in original depth-seven blocks. -/
theorem firstChildComplexMap_mem_child (x : FirstChildComplex T v) :
    ∃ w : BranchVertex T v 1, ∃ p : FiniteKinkPlumbing.Space (T.sign 7 w.val),
      (firstChildComplexMap T v x).val = blockIn T 7 7 le_rfl w.val p := by
  induction x using Quot.ind with
  | mk x =>
    rcases x with ⟨w,t⟩ | ⟨w,z⟩
    · let b := mappingCylinderProduct (outerMap (FirstSign T v)) (⟨w,axisMark (FirstCount T v w)⟩,t)
      let p := absorption (FirstSign T v) b
      refine ⟨p.1,p.2,?_⟩
      change (firstSpanHomeomorph T v (cell (outerMap (FirstSign T v)) (firstParentMark T v) b)).val = _
      rw [firstSpanHomeomorph_cell]
      rfl
    · let b : FirstChildren T v := ⟨w,inclusion (FirstSign T v w) z⟩
      let p := absorption (FirstSign T v) (mappingCylinderOriginal (outerMap (FirstSign T v)) b)
      refine ⟨p.1,p.2,?_⟩
      change (firstInnerChild T v b).val = _
      rw [firstInnerChild_read]
      rfl

def firstParentArcFoot (w : BranchVertex T v 1) : BranchVertex T v 1 × I := (w,0)

def firstChildComplexTip (w : BranchVertex T v 1) : FirstChildComplex T v :=
  adjunctionCell (collarArcFoot T v) (innerGraphTip T v) (w,1)

/-- Exact intersection between an original parent edge and the accepted child complex. -/
theorem firstParentArc_eq_child_iff (w : BranchVertex T v 1) (t : I)
    (x : FirstChildComplex T v) :
    firstParentArcInBranch T v w t = firstChildComplexMap T v x ↔
      t = 0 ∧ x = firstChildComplexTip T v w := by
  have hzero : firstParentArcInBranch T v w 0 =
      firstChildComplexMap T v (firstChildComplexTip T v w) :=
    (firstParentArcInBranch_zero T v w).trans (firstChildComplexMap_arc T v w 1).symm
  constructor
  · intro he
    have ht : t = 0 := by
      by_contra hn
      obtain ⟨u,p,hp⟩ := firstChildComplexMap_mem_child T v x
      have hs := (congrArg (fun x : Branch T v 1 => x.val) he).trans hp
      let y := blockIn T 6 6 le_rfl v (firstParentArc T v w t)
      change stageMap T (Nat.le_succ 6) y = blockIn T 7 7 le_rfl u.val p at hs
      obtain ⟨a,_,hq⟩ := (ActualCorrectedFrontier.old_eq_child_iff T 6 y u.val p).mp hs
      apply firstParentArc_avoids_seams T v w hn
      change stageMap T (Nat.le_succ 6) y ∈ seamLocus T 7
      rw [hs]
      exact mem_iUnion.mpr ⟨firstSeam T v u,a,congrArg (blockIn T 7 7 le_rfl u.val) hq.symm⟩
    subst t
    exact ⟨rfl,(isClosedEmbedding_firstChildComplexMap T v).injective (he.symm.trans hzero)⟩
  · rintro ⟨rfl,rfl⟩
    exact hzero

/-- The accepted child complex with its actual inward parent entry edges attached. -/
abbrev FirstExtendedChildComplex :=
  AdjunctionSpace (firstParentArcFoot T v) (firstChildComplexTip T v)

private def extendedRep :
    (BranchVertex T v 1 × I) ⊕ FirstChildComplex T v → Branch T v 1 :=
  Sum.elim (firstParentArcFamily T v) (firstChildComplexMap T v)

private theorem extendedRep_rel (x y : (BranchVertex T v 1 × I) ⊕ FirstChildComplex T v)
    (h : adjunctionRel (firstParentArcFoot T v) (firstChildComplexTip T v) x y) :
    extendedRep T v x = extendedRep T v y := by
  rcases h with ⟨w,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact (firstParentArc_eq_child_iff T v w 0 _).mpr ⟨rfl,rfl⟩
  · exact ((firstParentArc_eq_child_iff T v w 0 _).mpr ⟨rfl,rfl⟩).symm

instance : CompactSpace (FirstExtendedChildComplex T v) :=
  (isQuotientMap_adjunctionMk (firstParentArcFoot T v) (firstChildComplexTip T v)).surjective.compactSpace
    (continuous_adjunctionMk _ _)

def firstExtendedChildComplexMap : C(FirstExtendedChildComplex T v,Branch T v 1) :=
  ⟨Quot.lift (extendedRep T v) (extendedRep_rel T v),
    continuous_adjunction_lift _ _ _ ((firstParentArcFamily T v).continuous.sumElim
      (firstChildComplexMap T v).continuous)⟩

private theorem extended_cross (a : BranchVertex T v 1 × I) (x : FirstChildComplex T v)
    (h : firstParentArcFamily T v a = firstChildComplexMap T v x) :
    adjunctionCell (firstParentArcFoot T v) (firstChildComplexTip T v) a =
      adjunctionLower (i := firstParentArcFoot T v) (firstChildComplexTip T v) x := by
  rcases a with ⟨w,t⟩
  obtain ⟨rfl,rfl⟩ := (firstParentArc_eq_child_iff T v w t x).mp h
  exact adjunction_coherence (firstParentArcFoot T v) (firstChildComplexTip T v) w

theorem isClosedEmbedding_firstExtendedChildComplexMap :
    IsClosedEmbedding (firstExtendedChildComplexMap T v) := by
  apply (firstExtendedChildComplexMap T v).continuous.isClosedEmbedding
  intro a b h
  induction a using Quot.ind with
  | mk a =>
    induction b using Quot.ind with
    | mk b =>
      rcases a with a | a <;> rcases b with b | b
      · exact congrArg (adjunctionCell (firstParentArcFoot T v) (firstChildComplexTip T v))
          ((isClosedEmbedding_firstParentArcFamily T v).injective h)
      · exact extended_cross T v a b h
      · exact (extended_cross T v b a h.symm).symm
      · exact congrArg (adjunctionLower (i := firstParentArcFoot T v) (firstChildComplexTip T v))
          ((isClosedEmbedding_firstChildComplexMap T v).injective h)

theorem firstExtendedChildComplexMap_arc (w : BranchVertex T v 1) (t : I) :
    firstExtendedChildComplexMap T v
      (adjunctionCell (firstParentArcFoot T v) (firstChildComplexTip T v) (w,t)) =
      firstParentArcInBranch T v w t := rfl

theorem firstExtendedChildComplexMap_child (x : FirstChildComplex T v) :
    firstExtendedChildComplexMap T v
      (adjunctionLower (i := firstParentArcFoot T v) (firstChildComplexTip T v) x) =
      firstChildComplexMap T v x := rfl

end Poincare4D.ActualMitosis
