import B7ChildCoreRay
import B7ChildMarkedMeridian

/-! The original outgoing tori of the actual child-root exterior. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Topology
open scoped ContinuousMap
namespace Poincare4D.B7ChildOutgoing

open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex rootVertex rootVertex_unique)
open PlacementContractR3 (Stage GeometricTower blockIn)
open Thm51Rows34.R2 (BlockPin)
open Row4Design (branchSet rootPortOf)
open B7ChildRootCore (sourceRootBlock sourceRootCore higherChildBlocks)
open CassonDesignRealization.ArbitraryTree (nodeBlock block)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected
  (adjacent_block_equal_iff levelSet antitone_levelSet block_not_mem_two_levels)

variable (T : LevelTree)

abbrev OutgoingParams (w : Vertex T 1) := FiniteKinkPorts.OuterTorus (T.kinkCount 1 w)
abbrev upperBranch (w : Vertex T 1) := branchSet T 1 (T.children 0 w)

def rootBlock : C(FiniteKinkPlumbing.Space (T.sign 0 (rootVertex T)),Stage T 2) :=
  blockIn T 2 0 (Nat.zero_le _) (rootVertex T)

def rootCore : Set (Stage T 2) :=
  range ((rootBlock T).comp (FiniteKinkCore.coreDisk (T.sign 0 (rootVertex T))))

abbrev Exterior := ↥((rootCore T)ᶜ)

def rootExterior : Set (Stage T 2) := range (rootBlock T) \ rootCore T

def attach (w : Vertex T 1) : C(OutgoingParams T w,Stage T 2) :=
  (blockIn T 2 0 (Nat.zero_le _) (T.children 0 w).1).comp
    (CoreFramedTubeBridge.explicitAttachMap (T.sign 0 (T.children 0 w).1)
      (fun _ => T.kinkCount 1 w) (T.children 0 w).2)

def childMark (w : Vertex T 1) : C(OutgoingParams T w,Stage T 2) :=
  (blockIn T 2 1 (by decide) w).comp
    ⟨FiniteCorrectedOuterMark.correctedMark (T.sign 1 w),
      (FiniteCorrectedOuterMark.isClosedEmbedding_correctedMark _).continuous⟩

theorem attach_eq_childMark (w : Vertex T 1) : attach T w = childMark T w := by
  apply ContinuousMap.ext
  intro p
  apply Subtype.ext
  exact (adjacent_block_equal_iff T 0 w _ _).2 ⟨p,rfl,rfl⟩

theorem childMark_mem_branch (w : Vertex T 1) (p : OutgoingParams T w) :
    childMark T w p ∈ upperBranch T w := by
  refine mem_iUnion.mpr ⟨0,mem_iUnion.mpr ⟨w,mem_iUnion.mpr ⟨?_,mem_range_self _⟩⟩⟩
  rfl

theorem attach_mem_root (w : Vertex T 1) (p : OutgoingParams T w) :
    attach T w p ∈ range (rootBlock T) := by
  have hroot (v : Vertex T 0) (q : FiniteKinkPlumbing.Space (T.sign 0 v)) :
      blockIn T 2 0 (Nat.zero_le _) v q ∈ range (rootBlock T) := by
    have hv := rootVertex_unique T v
    subst v
    exact mem_range_self q
  exact hroot (T.children 0 w).1 _

theorem root_branch_overlap (w : Vertex T 1) :
    range (rootBlock T) ∩ upperBranch T w = range (attach T w) := by
  apply Subset.antisymm
  · rintro x ⟨⟨p,rfl⟩,hx⟩
    obtain ⟨d,hd⟩ := mem_iUnion.mp hx
    obtain ⟨v,hv⟩ := mem_iUnion.mp hd
    obtain ⟨hw,q,hq⟩ := mem_iUnion.mp hv
    have he : nodeBlock T 0 (rootVertex T) p = nodeBlock T (d.val+1) v q :=
      congrArg Subtype.val hq.symm
    rcases d with ⟨_ | d,hd⟩
    · change T.children 0 v = T.children 0 w at hw
      have hvw : v = w := (T.children 0).injective hw
      subst v
      have read (u : Vertex T 0) (p' : FiniteKinkPlumbing.Space (T.sign 0 u))
          (h : nodeBlock T 0 u p' = nodeBlock T 1 w q) :
          ∃ z : OutgoingParams T w, q = FiniteCorrectedOuterMark.correctedMark (T.sign 1 w) z := by
        have hu : u = (T.children 0 w).1 :=
          (rootVertex_unique T u).trans (rootVertex_unique T _).symm
        subst u
        obtain ⟨z,_,hz⟩ := (adjacent_block_equal_iff T 0 w _ q).1 h
        exact ⟨z,hz⟩
      obtain ⟨z,hz⟩ := read _ p he
      refine ⟨z,?_⟩
      rw [attach_eq_childMark]
      exact (congrArg (blockIn T 2 1 (by decide) w) hz.symm).trans hq
    · have hh : nodeBlock T (d+1+1) v q ∈ levelSet T 2 :=
        antitone_levelSet T (show 2 ≤ d+1+1 by omega)
          (mem_iUnion.mpr ⟨v,⟨block (T.sign (d+1+1) v) q,rfl⟩⟩)
      exact False.elim (block_not_mem_two_levels T 0 (rootVertex T) p (he.symm ▸ hh))
  · rintro x ⟨p,rfl⟩
    exact ⟨attach_mem_root T w p,(attach_eq_childMark T w).symm ▸ childMark_mem_branch T w p⟩

variable {Q : LevelTree} (a : PortIndex Q 0)
local notation "U" => B7A.tree Q a

theorem higher_eq_union_branches :
    higherChildBlocks Q a = ⋃ w : Vertex U 1, upperBranch U w := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨d,hd⟩ := mem_iUnion.mp hx
    obtain ⟨v,hv⟩ := mem_iUnion.mp hd
    let w := ((U).children 0).symm (rootPortOf U d.val v)
    exact mem_iUnion.mpr ⟨w,mem_iUnion.mpr ⟨d,mem_iUnion.mpr ⟨v,
      mem_iUnion.mpr ⟨((U).children 0).apply_symm_apply _ |>.symm,hv⟩⟩⟩⟩
  · intro x hx
    obtain ⟨w,hw⟩ := mem_iUnion.mp hx
    obtain ⟨d,hd⟩ := mem_iUnion.mp hw
    obtain ⟨v,hv⟩ := mem_iUnion.mp hd
    obtain ⟨_,he⟩ := mem_iUnion.mp hv
    exact mem_iUnion.mpr ⟨d,mem_iUnion.mpr ⟨v,he⟩⟩

theorem upperBranch_off_core (w : Vertex U 1) : upperBranch U w ⊆ (rootCore U)ᶜ := by
  apply (subset_iUnion (upperBranch U) w).trans
  rw [← higher_eq_union_branches a]
  exact B7ChildRootCore.higherChildBlocks_off_core a

theorem exterior_cover :
    (rootCore U)ᶜ = rootExterior U ∪ ⋃ w : Vertex U 1, upperBranch U w := by
  rw [← higher_eq_union_branches a]
  exact B7ChildRootCore.source_core_complement_union a

theorem exterior_root_branch_overlap (w : Vertex U 1) :
    rootExterior U ∩ upperBranch U w = range (attach U w) := by
  rw [← root_branch_overlap U w]
  exact Set.Subset.antisymm (fun _ h => ⟨h.1.1,h.2⟩)
    (fun _ h => ⟨⟨h.1,upperBranch_off_core a w h.2⟩,h.2⟩)

end Poincare4D.B7ChildOutgoing
