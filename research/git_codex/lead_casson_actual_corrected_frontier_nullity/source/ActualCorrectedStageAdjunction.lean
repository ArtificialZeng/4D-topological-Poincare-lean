import ActualExplicitDefining
import Poincare4D.FiniteAdjunctionGroupGeneration

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualCorrectedFrontier
open Set Function Topology ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Manifold.Attachment
open FiniteBranchingPlumbingTower (LevelTree Vertex rootVertex rootVertex_unique)
open PlacementContractR3 (Stage stageSet stageMap blockIn)
open CassonDesignRealization.ArbitraryTree
  (nodeBlock nodeEmbedding region disjoint_regions region_child_subset_openBase openBase_subset_region
    block node_trace block_outer isClosedEmbedding_nodeBlock)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (levelSet block_not_mem_two_levels adjacent_block_equal_iff)
open FiniteKinkMarkedAttachment (childMark parentMark childInclusion parentInclusion)
open FiniteCorrectedOuterMark (markingTwist correctedMark)
open CoreFramedTubeBridge (explicitAttachMap)

variable (T : LevelTree) (d : ℕ)

abbrev childCount (w : Vertex T (d+1)) := T.kinkCount (d+1) w

/-- Whole actual attaching torus in the old stage, indexed by the child vertex. -/
def attaching (w : Vertex T (d+1)) : C(FiniteKinkPorts.OuterTorus (childCount T d w),Stage T d) :=
  (blockIn T d d le_rfl (T.children d w).1).comp
    (explicitAttachMap (T.sign d (T.children d w).1) (fun _ => childCount T d w) (T.children d w).2)

/-- Reparameterize only the trace, using the inverse of the original child marking twist. -/
def reparamAttach (w : Vertex T (d+1)) : C(FiniteKinkPorts.OuterTorus (childCount T d w),Stage T d) :=
  (attaching T d w).comp ((markingTwist (T.sign (d+1) w)).symm :
    C(FiniteKinkPorts.OuterTorus (childCount T d w),FiniteKinkPorts.OuterTorus (childCount T d w)))

abbrev SuccessorAdjunction :=
  FiniteKinkMarkedAttachment.Space (T.sign (d+1)) (reparamAttach T d)

theorem corrected_trace (w : Vertex T (d+1)) (a : FiniteKinkPorts.OuterTorus (childCount T d w)) :
    blockIn T (d+1) (d+1) le_rfl w (correctedMark (T.sign (d+1) w) a) =
      stageMap T (Nat.le_succ d) (attaching T d w a) := by
  apply Subtype.ext
  change nodeEmbedding T (d+1) w (block (T.sign (d+1) w) (correctedMark (T.sign (d+1) w) a)) = _
  rw [block_outer]
  exact node_trace T d w a

private def stageRep :
    FiniteKinkMarkedAttachment.Children (T.sign (d+1)) ⊕ Stage T d → Stage T (d+1) :=
  Sum.elim (fun x => blockIn T (d+1) (d+1) le_rfl x.1 x.2) (stageMap T (Nat.le_succ d))

private theorem stageRep_rel (u v : FiniteKinkMarkedAttachment.Children (T.sign (d+1)) ⊕ Stage T d)
    (h : adjunctionRel (childMark (T.sign (d+1))) (parentMark (reparamAttach T d)) u v) :
    stageRep T d u = stageRep T d v := by
  have ht (a : FiniteKinkMarkedAttachment.Trace (childCount T d)) :
      stageRep T d (Sum.inl (childMark (T.sign (d+1)) a)) =
        stageRep T d (Sum.inr (parentMark (reparamAttach T d) a)) := by
    let e := markingTwist (T.sign (d+1) a.1)
    have he := corrected_trace T d a.1 (e.symm a.2)
    change blockIn T (d+1) (d+1) le_rfl a.1 (FiniteKinkPlumbing.outerMark _ (e (e.symm a.2))) =
      stageMap T (Nat.le_succ d) (attaching T d a.1 (e.symm a.2)) at he
    rw [Homeomorph.apply_symm_apply] at he
    exact he
  rcases h with ⟨a,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact ht a
  · exact (ht a).symm

def toStage : C(SuccessorAdjunction T d,Stage T (d+1)) :=
  ⟨Quot.lift (stageRep T d) (stageRep_rel T d),
    continuous_adjunction_lift _ _ _ ((continuous_sigma fun w =>
      (blockIn T (d+1) (d+1) le_rfl w).continuous).sumElim
      (stageMap T (Nat.le_succ d)).continuous)⟩

theorem toStage_parent (x : Stage T d) :
    toStage T d (parentInclusion (T.sign (d+1)) (reparamAttach T d) x) =
      stageMap T (Nat.le_succ d) x := rfl

theorem toStage_child (w : Vertex T (d+1)) (p : FiniteKinkPlumbing.Space (T.sign (d+1) w)) :
    toStage T d (childInclusion (T.sign (d+1)) (reparamAttach T d) w p) =
      blockIn T (d+1) (d+1) le_rfl w p := rfl

private theorem stageMap_injective {n m : ℕ} (h : n ≤ m) : Injective (stageMap T h) :=
  Set.inclusion_injective (PlacementContractR3.stageSet_mono T h)

private theorem mem_stageSet {n : ℕ} {x : PlacementContractR3.Handle T} (hx : x ∈ stageSet T n) :
    ∃ e, e ≤ n ∧ ∃ v : Vertex T e, ∃ p, nodeBlock T e v p = x := by
  obtain ⟨e,he⟩ := mem_iUnion.mp hx
  obtain ⟨v,p,hp⟩ := mem_iUnion.mp he
  exact ⟨e.val,Nat.le_of_lt_succ e.isLt,v,p,hp⟩

/-- At depth zero the original root block exhausts the literal corrected stage. -/
def rootStageHomeomorph : FiniteKinkPlumbing.Space (T.sign 0 (rootVertex T)) ≃ₜ Stage T 0 := by
  let F := blockIn T 0 0 le_rfl (rootVertex T)
  have hinj : Injective F := fun _ _ h =>
    (isClosedEmbedding_nodeBlock T 0 (rootVertex T)).injective (congrArg Subtype.val h)
  have hsurj : Surjective F := by
    intro x
    obtain ⟨e,he,v,p,hp⟩ := mem_stageSet T x.property
    have hz : e = 0 := Nat.eq_zero_of_le_zero he
    subst e
    have hv := rootVertex_unique T v
    subst v
    exact ⟨p,Subtype.ext hp⟩
  exact (Equiv.ofBijective F ⟨hinj,hsurj⟩).toHomeomorphOfContinuousClosed
    F.continuous F.continuous.isClosedMap

@[simp] theorem rootStageHomeomorph_apply (p : FiniteKinkPlumbing.Space (T.sign 0 (rootVertex T))) :
    rootStageHomeomorph T p = blockIn T 0 0 le_rfl (rootVertex T) p := rfl

theorem toStage_surjective : Surjective (toStage T d) := by
  intro x
  obtain ⟨e,he,v,p,hp⟩ := mem_stageSet T x.property
  by_cases h : e ≤ d
  · exact ⟨parentInclusion (T.sign (d+1)) (reparamAttach T d) (blockIn T d e h v p),Subtype.ext hp⟩
  · have hd : e = d+1 := by omega
    subst e
    exact ⟨childInclusion (T.sign (d+1)) (reparamAttach T d) v p,Subtype.ext hp⟩

/-- The old-stage to child block intersection is exactly the original corrected marked torus. -/
theorem old_eq_child_iff (x : Stage T d) (w : Vertex T (d+1))
    (q : FiniteKinkPlumbing.Space (T.sign (d+1) w)) :
    stageMap T (Nat.le_succ d) x = blockIn T (d+1) (d+1) le_rfl w q ↔
      ∃ a : FiniteKinkPorts.OuterTorus (childCount T d w),
        x = attaching T d w a ∧ q = correctedMark (T.sign (d+1) w) a := by
  constructor
  · intro hx
    have hq : x.val = nodeBlock T (d+1) w q := congrArg Subtype.val hx
    obtain ⟨e,he,v,p,hp⟩ := mem_stageSet T x.property
    have hpq := hp.trans hq
    have hd : e = d := by
      by_contra hn
      have hm : nodeBlock T e v p ∈ levelSet T (e+2) := by
        rw [hpq]
        exact CassonDesignRealization.ArbitraryTree.InfiniteCorrected.antitone_levelSet T
          (by omega : e+2 ≤ d+1) (mem_iUnion.mpr ⟨w,block (T.sign (d+1) w) q,rfl⟩)
      exact block_not_mem_two_levels T e v p hm
    subst e
    have hv : v = (T.children d w).1 := by
      by_contra hn
      apply disjoint_left.mp (disjoint_regions T d hn) (show nodeBlock T d v p ∈ region T d v from
        ⟨block (T.sign d v) p,rfl⟩)
      rw [hpq]
      exact openBase_subset_region T d _ (region_child_subset_openBase T d w
        ⟨block (T.sign (d+1) w) q,rfl⟩)
    subst v
    obtain ⟨a,ha,hb⟩ := (adjacent_block_equal_iff T d w p q).mp hpq
    refine ⟨a,Subtype.ext ?_,hb⟩
    exact hp.symm.trans (congrArg (nodeBlock T d (T.children d w).1) ha)
  · rintro ⟨a,rfl,rfl⟩
    exact (corrected_trace T d w a).symm

private theorem child_eq_child (w v : Vertex T (d+1))
    (p : FiniteKinkPlumbing.Space (T.sign (d+1) w)) (q : FiniteKinkPlumbing.Space (T.sign (d+1) v))
    (h : blockIn T (d+1) (d+1) le_rfl w p = blockIn T (d+1) (d+1) le_rfl v q) :
    (⟨w,p⟩ : FiniteKinkMarkedAttachment.Children (T.sign (d+1))) = ⟨v,q⟩ := by
  have hp : nodeBlock T (d+1) w p = nodeBlock T (d+1) v q := congrArg Subtype.val h
  have hw : w = v := by
    by_contra hn
    exact disjoint_left.mp (disjoint_regions T (d+1) hn)
      ⟨block (T.sign (d+1) w) p,rfl⟩ ⟨block (T.sign (d+1) v) q,hp.symm⟩
  subst v
  cases (isClosedEmbedding_nodeBlock T (d+1) w).injective hp
  rfl

private theorem lower_eq_cell (x : Stage T d) (w : Vertex T (d+1))
    (q : FiniteKinkPlumbing.Space (T.sign (d+1) w))
    (h : stageMap T (Nat.le_succ d) x = blockIn T (d+1) (d+1) le_rfl w q) :
    parentInclusion (T.sign (d+1)) (reparamAttach T d) x =
      childInclusion (T.sign (d+1)) (reparamAttach T d) w q := by
  obtain ⟨a,rfl,rfl⟩ := (old_eq_child_iff T d x w q).mp h
  have ht : reparamAttach T d w (markingTwist (T.sign (d+1) w) a) = attaching T d w a :=
    congrArg (attaching T d w) ((markingTwist (T.sign (d+1) w)).symm_apply_apply a)
  simpa only [ht, correctedMark, Function.comp_apply] using (FiniteKinkMarkedAttachment.coherence (T.sign (d+1))
    (reparamAttach T d) w (markingTwist (T.sign (d+1) w) a)).symm

theorem toStage_injective : Injective (toStage T d) := by
  intro a b h
  induction a using Quot.ind with
  | mk a =>
    induction b using Quot.ind with
    | mk b =>
      rcases a with ⟨w,p⟩ | a <;> rcases b with ⟨v,q⟩ | b
      · exact congrArg (adjunctionCell (childMark (T.sign (d+1))) (parentMark (reparamAttach T d)))
          (child_eq_child T d w v p q h)
      · exact (lower_eq_cell T d b w p h.symm).symm
      · exact lower_eq_cell T d a v q h
      · exact congrArg (parentInclusion (T.sign (d+1)) (reparamAttach T d))
          (stageMap_injective T (Nat.le_succ d) h)

/-- The finite adjunction of the actual old stage and child blocks is the literal successor. -/
def successorHomeomorph : SuccessorAdjunction T d ≃ₜ Stage T (d+1) :=
  (Equiv.ofBijective (toStage T d) ⟨toStage_injective T d,toStage_surjective T d⟩)
    |>.toHomeomorphOfContinuousClosed (toStage T d).continuous
      ((toStage T d).continuous.isClosedMap)

theorem successorHomeomorph_parent (x : Stage T d) :
    successorHomeomorph T d (parentInclusion (T.sign (d+1)) (reparamAttach T d) x) =
      stageMap T (Nat.le_succ d) x := rfl

theorem successorHomeomorph_child (w : Vertex T (d+1)) (p : FiniteKinkPlumbing.Space (T.sign (d+1) w)) :
    successorHomeomorph T d (childInclusion (T.sign (d+1)) (reparamAttach T d) w p) =
      blockIn T (d+1) (d+1) le_rfl w p := rfl

end Poincare4D.ActualCorrectedFrontier
