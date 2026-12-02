import ActualUpperBranch

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualMitosis
open Set Function Topology ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Manifold.Attachment
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open FiniteKinkMarkedAttachment (childMark parentMark childInclusion parentInclusion)
open PlacementContractR3 (Stage stageMap blockIn)
open ActualCorrectedFrontier
open CassonDesignRealization.ArbitraryTree (block disjoint_regions nodeBlock isClosedEmbedding_nodeBlock)

variable (T : LevelTree) (v : Vertex T 6) (k : ℕ)

abbrev branchSign (w : BranchVertex T v (k+1)) := T.sign (6+(k+1)) w.val

abbrev BranchAdjunction :=
  FiniteKinkMarkedAttachment.Space (branchSign T v k) (branchReparamAttach T v k)

private def branchRep :
    FiniteKinkMarkedAttachment.Children (branchSign T v k) ⊕ Branch T v k → Branch T v (k+1) :=
  Sum.elim (fun x => branchBlock T v (le_refl (k+1)) x.1 x.2) (branchStep T v k)

private theorem branchRep_rel (x y : FiniteKinkMarkedAttachment.Children (branchSign T v k) ⊕ Branch T v k)
    (h : adjunctionRel (childMark (branchSign T v k)) (parentMark (branchReparamAttach T v k)) x y) :
    branchRep T v k x = branchRep T v k y := by
  have ht (a : FiniteKinkMarkedAttachment.Trace
      (fun w : BranchVertex T v (k+1) => T.kinkCount (6+(k+1)) w.val)) :
      branchRep T v k (Sum.inl (childMark (branchSign T v k) a)) =
        branchRep T v k (Sum.inr (parentMark (branchReparamAttach T v k) a)) := by
    let d := 6+k
    let e := successorHomeomorph T d
    apply Subtype.ext
    change blockIn T (d+1) (d+1) le_rfl a.1.val
      (FiniteKinkPlumbing.outerMark (T.sign (d+1) a.1.val) a.2) =
        stageMap T (Nat.le_succ d) (reparamAttach T d a.1.val a.2)
    rw [← successorHomeomorph_child T d, ← successorHomeomorph_parent T d]
    exact congrArg e (FiniteKinkMarkedAttachment.coherence (T.sign (d+1))
      (reparamAttach T d) a.1.val a.2)
  rcases h with ⟨a,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact ht a
  · exact (ht a).symm

def toBranch : C(BranchAdjunction T v k,Branch T v (k+1)) :=
  ⟨Quot.lift (branchRep T v k) (branchRep_rel T v k),
    continuous_adjunction_lift _ _ _ ((continuous_sigma fun w =>
      (branchBlock T v (le_refl (k+1)) w).continuous).sumElim (branchStep T v k).continuous)⟩

theorem toBranch_parent (x : Branch T v k) :
    toBranch T v k (parentInclusion (branchSign T v k) (branchReparamAttach T v k) x) =
      branchStep T v k x := rfl

theorem toBranch_child (w : BranchVertex T v (k+1)) (p : FiniteKinkPlumbing.Space (branchSign T v k w)) :
    toBranch T v k (childInclusion (branchSign T v k) (branchReparamAttach T v k) w p) =
      branchBlock T v (le_refl (k+1)) w p := rfl

private theorem toBranch_surjective : Surjective (toBranch T v k) := by
  intro x
  obtain ⟨j,hj,w,p,hp⟩ := mem_branchSet T v x.property
  by_cases h : j ≤ k
  · refine ⟨parentInclusion (branchSign T v k) (branchReparamAttach T v k) (branchBlock T v h w p),?_⟩
    rw [toBranch_parent, branchStep_block]
    exact Subtype.ext hp
  · have he : j = k+1 := by omega
    subst j
    exact ⟨childInclusion (branchSign T v k) (branchReparamAttach T v k) w p,Subtype.ext hp⟩

private theorem branchChild_eq_child (w u : BranchVertex T v (k+1))
    (p : FiniteKinkPlumbing.Space (branchSign T v k w)) (q : FiniteKinkPlumbing.Space (branchSign T v k u))
    (h : branchBlock T v (le_refl (k+1)) w p = branchBlock T v (le_refl (k+1)) u q) :
    (⟨w,p⟩ : FiniteKinkMarkedAttachment.Children (branchSign T v k)) = ⟨u,q⟩ := by
  have hp : nodeBlock T (6+(k+1)) w.val p = nodeBlock T (6+(k+1)) u.val q :=
    congrArg (fun x : Branch T v (k+1) => x.val.val) h
  have hu : w = u := by
    apply Subtype.ext
    by_contra hn
    exact disjoint_left.mp (disjoint_regions T (6+(k+1)) hn)
      ⟨block _ p,rfl⟩ ⟨block _ q,hp.symm⟩
  subst u
  cases (isClosedEmbedding_nodeBlock T (6+(k+1)) w.val).injective hp
  rfl

private theorem branchLower_eq_cell (x : Branch T v k) (w : BranchVertex T v (k+1))
    (q : FiniteKinkPlumbing.Space (branchSign T v k w))
    (h : branchStep T v k x = branchBlock T v (le_refl (k+1)) w q) :
    parentInclusion (branchSign T v k) (branchReparamAttach T v k) x =
      childInclusion (branchSign T v k) (branchReparamAttach T v k) w q := by
  have he : stageMap T (Nat.le_succ (6+k)) x.val = blockIn T (6+(k+1)) (6+(k+1)) le_rfl w.val q :=
    congrArg Subtype.val h
  obtain ⟨a,ha,rfl⟩ := (old_eq_child_iff T (6+k) x.val w.val q).mp he
  let e := FiniteCorrectedOuterMark.markingTwist (branchSign T v k w)
  have hat : branchReparamAttach T v k w (e a) = x := by
    apply Subtype.ext
    change attaching T (6+k) w.val (e.symm (e a)) = x.val
    rw [e.symm_apply_apply, ha]
  exact (congrArg (parentInclusion (branchSign T v k) (branchReparamAttach T v k)) hat.symm).trans
    (FiniteKinkMarkedAttachment.coherence (branchSign T v k) (branchReparamAttach T v k) w (e a)).symm

private theorem branchStep_injective : Injective (branchStep T v k) := by
  intro x y h
  exact Subtype.ext ((Set.inclusion_injective
    (PlacementContractR3.stageSet_mono T (Nat.le_succ (6+k)))) (congrArg Subtype.val h))

private theorem toBranch_injective : Injective (toBranch T v k) := by
  intro a b h
  induction a using Quot.ind with
  | mk a =>
    induction b using Quot.ind with
    | mk b =>
      rcases a with ⟨w,p⟩ | a <;> rcases b with ⟨u,q⟩ | b
      · exact congrArg (adjunctionCell (childMark (branchSign T v k)) (parentMark (branchReparamAttach T v k)))
          (branchChild_eq_child T v k w u p q h)
      · exact (branchLower_eq_cell T v k b w p h.symm).symm
      · exact branchLower_eq_cell T v k a u q h
      · exact congrArg (parentInclusion (branchSign T v k) (branchReparamAttach T v k))
          (branchStep_injective T v k h)

/-- Finite marked adjunction on the actual selected old branch and its own new children. -/
def branchSuccessorHomeomorph : BranchAdjunction T v k ≃ₜ Branch T v (k+1) :=
  (Equiv.ofBijective (toBranch T v k) ⟨toBranch_injective T v k,toBranch_surjective T v k⟩)
    |>.toHomeomorphOfContinuousClosed (toBranch T v k).continuous
      (toBranch T v k).continuous.isClosedMap

theorem branchSuccessorHomeomorph_parent (x : Branch T v k) :
    branchSuccessorHomeomorph T v k (parentInclusion (branchSign T v k) (branchReparamAttach T v k) x) =
      branchStep T v k x := rfl

theorem branchSuccessorHomeomorph_child (w : BranchVertex T v (k+1))
    (p : FiniteKinkPlumbing.Space (branchSign T v k w)) :
    branchSuccessorHomeomorph T v k
      (childInclusion (branchSign T v k) (branchReparamAttach T v k) w p) =
      branchBlock T v (le_refl (k+1)) w p := rfl

end Poincare4D.ActualMitosis
