import B7RoofCoverTarget
import B7BBranchStrip

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Topology
open scoped ContinuousMap
namespace Poincare4D.B7RoofCover

open FiniteBranchingPlumbingTower (LevelTree PortIndex Vertex rootVertex rootVertex_unique)
open PlacementContractR3 (Stage blockIn rootMark)
open Thm51Rows34 (upperPart)
open SmoothStageLead
open B7Parent
open B7BBranch
open B7Roof (roof positiveFace rootBlock)
open Row4Design (branchSet)
open ActualReembeddingContract (positiveBoundary)
open CassonDesignRealization.ArbitraryTree (region node_overlap)

variable {Q : LevelTree} {J : Input Q}

@[simp] theorem seamPort_seam (a : PortIndex Q 0) : seamPort (seam Q a).val = a :=
  seamPort_theorem42RootSeam Q a

theorem seam_injective (Q : LevelTree) : Function.Injective (seam Q) :=
  fun a b h => (seamPort_seam a).symm.trans
    ((congrArg (fun s : RootSeam Q 3 => seamPort s.val) h).trans (seamPort_seam b))

def chooseRadii (J : Input Q) : Radii J := by
  classical
  let hex := exists_simultaneous_expanded_parentPatches J.C
  let η := hex.choose
  have hη := hex.choose_spec
  refine ⟨fun a => (seam Q a).val.delta + η (seam Q a), fun a => (J.collar a).ε / 2,
    fun a => lt_add_of_pos_right _ (hη.1 (seam Q a)).1,
    fun a => add_lt_add_right (hη.1 (seam Q a)).2.1 _,
    fun a => half_pos (J.collar a).ε_pos, fun a => half_lt_self (J.collar a).ε_pos,
    fun a => (hη.1 (seam Q a)).2.2.1, ?_⟩
  intro a b hab
  exact hη.2 (fun h => hab (seam_injective Q h))

theorem parent_range (a : PortIndex Q 0) : range (parentIn (seam Q a).val) = range (rootBlock Q) := by
  change range (blockIn Q 3 0 (Nat.zero_le _) (Q.children 0 ((Q.children 0).symm a)).1) =
    range (blockIn Q 3 0 (Nat.zero_le _) (rootVertex Q))
  rw [rootVertex_unique Q (Q.children 0 ((Q.children 0).symm a)).1]

theorem parent_positive (a : PortIndex Q 0) :
    parentIn (seam Q a).val '' positiveBoundary (Q.sign (seam Q a).val.d (seam Q a).val.parent) =
      positiveFace Q := by
  change blockIn Q 3 0 (Nat.zero_le _) (Q.children 0 ((Q.children 0).symm a)).1 ''
    positiveBoundary (Q.sign 0 (Q.children 0 ((Q.children 0).symm a)).1) =
    blockIn Q 3 0 (Nat.zero_le _) (rootVertex Q) '' positiveBoundary (Q.sign 0 (rootVertex Q))
  rw [rootVertex_unique Q (Q.children 0 ((Q.children 0).symm a)).1]

theorem face_subset_boundary_range (a : PortIndex Q 0) :
    positiveFace Q ⊆ range (boundaryIn (seam Q a).val) := by
  rw [← parent_positive a]
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨⟨p, ActualLowSpinePi1Proof.positiveBoundary_subset_boundary _ hp⟩, rfl⟩

theorem patch_subset_closed (D : Radii J) (a : PortIndex Q 0) :
    patch D a ⊆ closedImage (J.collar a) (D.R a) := by
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨w, (show ‖w.2‖ < D.R a from hw).le, rfl⟩

theorem closedPatch_subset_face (D : Radii J) (a : PortIndex Q 0) :
    closedImage (J.collar a) (D.R a) ⊆ positiveFace Q := by
  intro x hx
  obtain ⟨b,hb⟩ := closedImage_subset_boundary (J.collar a) (D.R_lt a) hx
  have hneg : b.val ∉ ActualReembeddingContract.negativeFace
      (Q.sign (seam Q a).val.d (seam Q a).val.parent) := by
    intro h
    have he : x ∈ negativeImage (seam Q a).val := ⟨b.val,h,hb⟩
    rw [negativeImage_eq_rootMark (seam Q a).property] at he
    exact disjoint_left.mp (D.away a) hx he
  rw [← parent_positive a]
  exact ⟨b.val, subset_closure ⟨b.property,hneg⟩, hb⟩

theorem patch_subset_face (D : Radii J) (a : PortIndex Q 0) :
    patch D a ⊆ positiveFace Q := (patch_subset_closed D a).trans (closedPatch_subset_face D a)

theorem torus_subset_patch (D : Radii J) (a : PortIndex Q 0) : torus Q a ⊆ patch D a := by
  change closedSeam Q 3 (seam Q a).val ⊆ openImage (J.collar a) (D.R a)
  rw [← closedImage_delta (J.collar a)]
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨w, (show ‖w.2‖ ≤ (seam Q a).val.delta from hw).trans_lt (D.delta_lt a), rfl⟩

theorem strictStrip_model (D : Radii J) (a : PortIndex Q 0) :
    strictStrip (seam Q a).val.delta (D.h a) ⊆ seamModel (seam Q a).val.delta (J.collar a).ε := by
  rintro q ⟨hz, ht, hn⟩
  exact strip_subset_seamModel (J.collar a) (D.h_lt a) ⟨hz,ht.le,hn⟩

theorem branch_inter_cutoff (D : Radii J) (a : PortIndex Q 0) :
    branchSet Q 2 a ∩ collarBelow (J.collar a) (D.h a) = childStrip D a := by
  simpa only [seamPort_seam, childStrip] using
    branch_inter_collarBelow (J.collar a) (seam Q a).property (D.h_lt a)

theorem strip_subset_branch (D : Radii J) (a : PortIndex Q 0) : childStrip D a ⊆ branchSet Q 2 a := by
  rw [← branch_inter_cutoff]
  exact inter_subset_left

theorem torus_subset_strip (D : Radii J) (a : PortIndex Q 0) : torus Q a ⊆ childStrip D a := by
  change closedSeam Q 3 (seam Q a).val ⊆ _
  rw [← closedImage_delta (J.collar a)]
  rintro _ ⟨⟨t,z⟩, hz, rfl⟩
  exact ⟨((t : ℂ),z), ⟨by simp, by simpa using D.h_pos a, hz⟩, rfl⟩

theorem parent_branch_overlap (D : Radii J) (a : PortIndex Q 0) :
    range (parentIn (seam Q a).val) ∩ branchSet Q 2 a = torus Q a := by
  apply Subset.antisymm
  · rintro x ⟨⟨p,hp⟩, hx⟩
    rw [← B7A.into_range Q a 2] at hx
    obtain ⟨y,hy⟩ := hx
    have hv : (parentIn (seam Q a).val p).val ∈ region Q 1 ((Q.children 0).symm a) :=
      (hp.trans hy.symm).symm ▸ B7A.into_mem_region Q a 2 y
    have hr := (node_overlap Q 0 ((Q.children 0).symm a) p).mp hv
    obtain ⟨b,hb⟩ := hr
    exact ⟨b, (parentIn_attach (seam Q a).val b).symm.trans
      ((congrArg (parentIn (seam Q a).val) hb).trans hp)⟩
  · intro x hx
    refine ⟨?_, strip_subset_branch D a (torus_subset_strip D a hx)⟩
    obtain ⟨b,rfl⟩ := hx
    exact ⟨attach (seam Q a).val b, parentIn_attach (seam Q a).val b⟩

theorem face_branch_overlap (D : Radii J) (a : PortIndex Q 0) :
    positiveFace Q ∩ branchSet Q 2 a = torus Q a := by
  apply Subset.antisymm
  · rw [← parent_branch_overlap D a, parent_range a]
    exact inter_subset_inter_left _ (image_subset_range _ _)
  · exact subset_inter ((torus_subset_patch D a).trans (patch_subset_face D a))
      ((torus_subset_strip D a).trans (strip_subset_branch D a))

theorem joint_mem_torus (D : Radii J) (a : PortIndex Q 0) : B7UpperAccess.joint Q a ∈ torus Q a := by
  rw [← parent_branch_overlap D a, parent_range a]
  have hr : B7UpperAccess.joint Q a ∈ range (rootBlock Q) := by
    let f (v : Vertex Q 0) : Set (Stage Q 3) := range (blockIn Q 3 0 (Nat.zero_le _) v)
    have hm : B7UpperAccess.joint Q a ∈ f a.1 := mem_range_self _
    rw [rootVertex_unique Q a.1] at hm
    exact hm
  exact ⟨hr, B7UpperAccess.joint_mem_oldPiece Q a⟩

theorem face_isClosed (Q : LevelTree) : IsClosed (positiveFace Q) :=
  (isClosed_closure.isCompact.image (rootBlock Q).continuous).isClosed

theorem branch_isClosed (Q : LevelTree) (a : PortIndex Q 0) : IsClosed (branchSet Q 2 a) :=
  (B7UpperAccess.oldPiece_compact Q a).isClosed

end Poincare4D.B7RoofCover
