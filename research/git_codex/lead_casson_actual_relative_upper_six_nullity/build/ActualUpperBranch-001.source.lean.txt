import ActualMitosisUpperComponents
import ActualCorrectedStageAdjunction

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualMitosis
open Set Topology ContinuousMap
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open PlacementContractR3 (Stage stageMap blockIn)
open CassonDesignRealization.ArbitraryTree (region nodeBlock block isClosedEmbedding_nodeBlock)
open ActualCorrectedFrontier (reparamAttach)

variable (T : LevelTree) (v : Vertex T 6)

/-- The actual original vertices of the chosen branch at relative depth k. -/
abbrev BranchVertex (k : ℕ) := {w : Vertex T (6+k) // upperAncestor T k w = v}

/-- The actual selected blocks, as a subspace of the original corrected stage. -/
def branchSet (k : ℕ) : Set (Stage T (6+k)) :=
  ⋃ j : Fin (k+1), ⋃ w : BranchVertex T v j.val,
    range (blockIn T (6+k) (6+j.val) (by omega) w.val)

abbrev Branch (k : ℕ) := ↥(branchSet T v k)

theorem branchSet_five : branchSet T v 5 = upperSix T v := rfl

theorem isCompact_branchSet (k : ℕ) : IsCompact (branchSet T v k) := by
  classical
  exact isCompact_iUnion fun j => isCompact_iUnion fun w =>
    isCompact_range (blockIn T (6+k) (6+j.val) (by omega) w.val).continuous

instance (k : ℕ) : CompactSpace (Branch T v k) :=
  isCompact_iff_compactSpace.mp (isCompact_branchSet T v k)

theorem blockIn_mem_branch {j k : ℕ} (h : j ≤ k) (w : BranchVertex T v j)
    (p : FiniteKinkPlumbing.Space (T.sign (6+j) w.val)) :
    blockIn T (6+k) (6+j) (by omega) w.val p ∈ branchSet T v k :=
  mem_iUnion.mpr ⟨⟨j,by omega⟩, mem_iUnion.mpr ⟨w,mem_range_self p⟩⟩

def branchBlock {j k : ℕ} (h : j ≤ k) (w : BranchVertex T v j) :
    C(FiniteKinkPlumbing.Space (T.sign (6+j) w.val),Branch T v k) :=
  ⟨fun p => ⟨blockIn T (6+k) (6+j) (by omega) w.val p,blockIn_mem_branch T v h w p⟩,
    (blockIn T (6+k) (6+j) (by omega) w.val).continuous.subtype_mk _⟩

theorem branchBlock_val {j k : ℕ} (h : j ≤ k) (w : BranchVertex T v j)
    (p : FiniteKinkPlumbing.Space (T.sign (6+j) w.val)) :
    (branchBlock T v h w p).val = blockIn T (6+k) (6+j) (by omega) w.val p := rfl

theorem mem_branchSet {k : ℕ} {x : Stage T (6+k)} (hx : x ∈ branchSet T v k) :
    ∃ j, ∃ h : j ≤ k, ∃ w : BranchVertex T v j,
      ∃ p, (branchBlock T v h w p).val = x := by
  obtain ⟨j,hj⟩ := mem_iUnion.mp hx
  obtain ⟨w,p,hp⟩ := mem_iUnion.mp hj
  exact ⟨j.val,Nat.le_of_lt_succ j.isLt,w,p,hp⟩

theorem branch_subset_region (k : ℕ) (x : Branch T v k) : x.val.val ∈ region T 6 v := by
  obtain ⟨j,_,w,p,hp⟩ := mem_branchSet T v x.property
  rw [← hp]
  have h := region_subset_upperAncestor T j w.val
    (show nodeBlock T (6+j) w.val p ∈ region T (6+j) w.val from ⟨block _ p,rfl⟩)
  rw [w.property] at h
  exact h

/-- Inclusion of the chosen old branch into its literal successor. -/
def branchStep (k : ℕ) : C(Branch T v k,Branch T v (k+1)) := by
  let f : C(Stage T (6+k),Stage T (6+(k+1))) := stageMap T (Nat.le_succ (6+k))
  have hf (x : Branch T v k) : f x.val ∈ branchSet T v (k+1) := by
    obtain ⟨j,hj,w,p,hp⟩ := mem_branchSet T v x.property
    rw [← hp]
    exact blockIn_mem_branch T v (Nat.le_succ_of_le hj) w p
  exact ⟨fun x => ⟨f x.val,hf x⟩,(f.continuous.comp continuous_subtype_val).subtype_mk hf⟩

theorem branchStep_val (k : ℕ) (x : Branch T v k) :
    (branchStep T v k x).val = stageMap T (Nat.le_succ (6+k)) x.val := rfl

theorem branchStep_block {j k : ℕ} (h : j ≤ k) (w : BranchVertex T v j)
    (p : FiniteKinkPlumbing.Space (T.sign (6+j) w.val)) :
    branchStep T v k (branchBlock T v h w p) =
      branchBlock T v (Nat.le_succ_of_le h) w p := rfl

def branchParent {k : ℕ} (w : BranchVertex T v (k+1)) : BranchVertex T v k :=
  ⟨(T.children (6+k) w.val).1,w.property⟩

def branchChild {k : ℕ} (w : BranchVertex T v k) (i : Fin (T.kinkCount (6+k) w.val)) :
    BranchVertex T v (k+1) := by
  let a : FiniteBranchingPlumbingTower.PortIndex T (6+k) := ⟨w.val,i⟩
  refine ⟨(T.children (6+k)).symm a,?_⟩
  change upperAncestor T k (T.children (6+k) ((T.children (6+k)).symm a)).1 = v
  rw [Equiv.apply_symm_apply]
  exact w.property

def branchReparamAttach (k : ℕ) (w : BranchVertex T v (k+1)) :
    C(FiniteKinkPorts.OuterTorus (T.kinkCount (6+(k+1)) w.val),Branch T v k) :=
  ⟨fun a => ⟨reparamAttach T (6+k) w.val a,
    blockIn_mem_branch T v (le_refl k) (branchParent T v w) _⟩,
    (reparamAttach T (6+k) w.val).continuous.subtype_mk _⟩

/-- The branch at relative depth zero is exactly its original depth-six block. -/
def branchRootHomeomorph : FiniteKinkPlumbing.Space (T.sign 6 v) ≃ₜ Branch T v 0 := by
  let w : BranchVertex T v 0 := ⟨v,rfl⟩
  let F : C(FiniteKinkPlumbing.Space (T.sign 6 v),Branch T v 0) := branchBlock T v (le_refl 0) w
  have hinj : Function.Injective F := fun _ _ h =>
    (isClosedEmbedding_nodeBlock T 6 v).injective (congrArg (fun x : Branch T v 0 => x.val.val) h)
  have hsurj : Function.Surjective F := by
    intro x
    obtain ⟨j,hj,w,p,hp⟩ := mem_branchSet T v x.property
    have he := Nat.eq_zero_of_le_zero hj
    subst j
    have hw : w = ⟨v,rfl⟩ := Subtype.ext w.property
    subst w
    exact ⟨p,Subtype.ext hp⟩
  exact (Equiv.ofBijective F ⟨hinj,hsurj⟩).toHomeomorphOfContinuousClosed
    F.continuous F.continuous.isClosedMap

theorem branchRootHomeomorph_apply (p : FiniteKinkPlumbing.Space (T.sign 6 v)) :
    branchRootHomeomorph T v p = branchBlock T v (le_refl 0) ⟨v,rfl⟩ p := rfl

end Poincare4D.ActualMitosis
