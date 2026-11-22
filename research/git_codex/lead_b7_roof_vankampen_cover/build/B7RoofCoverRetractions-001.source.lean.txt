import B7RoofOpenCover
import B7RoofStripMotion
import B7RoofPatchMotion
import B7RoofCoverPasting

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Topology unitInterval
open scoped ContinuousMap
namespace Poincare4D.B7RoofCover

open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3 (Stage)
open Row4Design (branchSet)
open B7Roof (positiveFace)
open B7BBranch (closedStripImage isCompact_closedStripImage closedStripImage_subset_branch branchSet_pairwise_disjoint)
open B7Parent (closedImage isCompact_closedImage)

variable {Q : LevelTree} {J : Input Q} (D : Radii J)

theorem strict_subset_closedStrip (a : PortIndex Q 0) :
    childStrip D a ⊆ closedStripImage (J.collar a) (D.h a) := by
  rintro _ ⟨q, hq, rfl⟩
  exact ⟨q,⟨hq.1,hq.2.1.le,hq.2.2⟩,rfl⟩

theorem closedStrip_subset_branch (a : PortIndex Q 0) :
    closedStripImage (J.collar a) (D.h a) ⊆ branchSet Q 2 a := by
  simpa only [seamPort_seam] using
    closedStripImage_subset_branch (J.collar a) (seam Q a).property (D.h_lt a)

private def idStage (A : Set (Stage Q 3)) : C(I × ↥A, Stage Q 3) :=
  ⟨fun p => p.2.val, continuous_subtype_val.comp continuous_snd⟩

private def ofStageMotion {A K : Set (Stage Q 3)} (sub : K ⊆ A)
    (f : C(I × ↥A, Stage Q 3)) (mem : ∀ t x, f (t,x) ∈ A)
    (zero : ∀ x, f (0,x) = x.val) (one : ∀ x, f (1,x) ∈ K)
    (fixed : ∀ t (x : ↥A), x.val ∈ K → f (t,x) = x.val) : Retraction A K where
  subset := sub
  motion := ⟨fun p => ⟨f p,mem p.1 p.2⟩, f.continuous.subtype_mk _⟩
  zero x := Subtype.ext (zero x)
  one_mem := one
  fixed t x hx := Subtype.ext (fixed t x hx)

private def principalPiece (a : Option (PortIndex Q 0)) : Set (Stage Q 3) :=
  a.elim (positiveFace Q) (fun b => closedStripImage (J.collar b) (D.h b))

private theorem principalPiece_closed (a : Option (PortIndex Q 0)) :
    IsClosed (principalPiece D a) := by
  cases a with
  | none => exact face_isClosed Q
  | some b => exact (isCompact_closedStripImage (J.collar b) (D.h_lt b)).isClosed

private theorem principalPiece_cover (x : ↥(principal D)) :
    ∃ a, x.val ∈ principalPiece D a := by
  rcases x.property with hf | hs
  · exact ⟨none,hf⟩
  · obtain ⟨a,ha⟩ := mem_iUnion.mp hs
    exact ⟨some a, strict_subset_closedStrip D a ha⟩

private def principalPieceMotion (a : Option (PortIndex Q 0)) :
    C(I × ↥(principalPiece D a), Stage Q 3) := by
  cases a with
  | none => exact idStage (positiveFace Q)
  | some a => exact depthMotion D a

private theorem principalPiece_agree (i j : Option (PortIndex Q 0)) (t : I) (x : Stage Q 3)
    (hi : x ∈ principalPiece D i) (hj : x ∈ principalPiece D j) :
    principalPieceMotion D i (t,⟨x,hi⟩) = principalPieceMotion D j (t,⟨x,hj⟩) := by
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some a =>
      have ht : x ∈ torus Q a := face_branch_overlap D a ▸
        (show x ∈ positiveFace Q ∩ branchSet Q 2 a from ⟨hi,closedStrip_subset_branch D a hj⟩)
      exact (depthMotion_fixed D a t ⟨x,hj⟩ ht).symm
  | some a =>
    cases j with
    | none =>
      have ht : x ∈ torus Q a := face_branch_overlap D a ▸
        (show x ∈ positiveFace Q ∩ branchSet Q 2 a from ⟨hj,closedStrip_subset_branch D a hi⟩)
      exact depthMotion_fixed D a t ⟨x,hi⟩ ht
    | some b =>
      by_cases h : a = b
      · subst b
        rfl
      · exact False.elim (disjoint_left.mp (branchSet_pairwise_disjoint Q 2 h)
          (closedStrip_subset_branch D a hi) (closedStrip_subset_branch D b hj))

def principalStageMotion : C(I × ↥(principal D), Stage Q 3) :=
  pasteMotion (principalPiece D) (principalPiece_cover D) (principalPieceMotion D)
    (principalPiece_agree D) (principalPiece_closed D)

theorem principalStageMotion_face (t : I) (x : ↥(principal D)) (hx : x.val ∈ positiveFace Q) :
    principalStageMotion D (t,x) = x.val :=
  pasteMotion_on _ _ _ _ _ none (t,x) hx

theorem principalStageMotion_strip (a : PortIndex Q 0) (t : I) (x : ↥(principal D))
    (hx : x.val ∈ closedStripImage (J.collar a) (D.h a)) :
    principalStageMotion D (t,x) = depthMotion D a (t,⟨x.val,hx⟩) :=
  pasteMotion_on _ _ _ _ _ (some a) (t,x) hx

def principalRetraction : Retraction (principal D) (positiveFace Q) := by
  refine ofStageMotion subset_union_left (principalStageMotion D) ?_ ?_ ?_ (principalStageMotion_face D)
  · intro t x
    rcases x.property with hf | hs
    · rw [principalStageMotion_face D t x hf]
      exact Or.inl hf
    · obtain ⟨a,ha⟩ := mem_iUnion.mp hs
      rw [principalStageMotion_strip D a t x (strict_subset_closedStrip D a ha)]
      exact Or.inr (mem_iUnion.mpr ⟨a,depthMotion_strict D a t _ ha⟩)
  · intro x
    rcases x.property with hf | hs
    · exact principalStageMotion_face D 0 x hf
    · obtain ⟨a,ha⟩ := mem_iUnion.mp hs
      rw [principalStageMotion_strip D a 0 x (strict_subset_closedStrip D a ha)]
      exact depthMotion_zero D a _
  · intro x
    rcases x.property with hf | hs
    · rwa [principalStageMotion_face D 1 x hf]
    · obtain ⟨a,ha⟩ := mem_iUnion.mp hs
      rw [principalStageMotion_strip D a 1 x (strict_subset_closedStrip D a ha)]
      exact patch_subset_face D a (torus_subset_patch D a (depthMotion_one D a _))

private theorem patchClosed (a : PortIndex Q 0) :
    IsClosed (closedImage (J.collar a) (D.R a)) :=
  (isCompact_closedImage (J.collar a) (D.R_lt a)).isClosed

private theorem closedPatch_branch_torus (a : PortIndex Q 0) {x : Stage Q 3}
    (hx : x ∈ closedImage (J.collar a) (D.R a)) (hy : x ∈ branchSet Q 2 a) :
    x ∈ torus Q a := face_branch_overlap D a ▸
  (show x ∈ positiveFace Q ∩ branchSet Q 2 a from ⟨closedPatch_subset_face D a hx,hy⟩)

def childRetraction (a : PortIndex Q 0) : Retraction (childOpen D a) (branchSet Q 2 a) := by
  let K := branchSet Q 2 a
  let L := closedImage (J.collar a) (D.R a)
  have h : childOpen D a ⊆ K ∪ L := union_subset_union_right _ (patch_subset_closed D a)
  have ha (t : I) (x : Stage Q 3) (hk : x ∈ K) (hl : x ∈ L) :
      idStage K (t,⟨x,hk⟩) = radialMotion D a (t,⟨x,hl⟩) :=
    (radialMotion_fixed D a t ⟨x,hl⟩ (closedPatch_branch_torus D a hl hk)).symm
  let f := pasteTwo (idStage K) (radialMotion D a) h (branch_isClosed Q a) (patchClosed D a) ha
  have left (t : I) (x : ↥(childOpen D a)) (hk : x.val ∈ K) : f (t,x) = x.val :=
    pasteTwo_left _ _ _ _ _ _ t x hk
  have right (t : I) (x : ↥(childOpen D a)) (hl : x.val ∈ L) :
      f (t,x) = radialMotion D a (t,⟨x.val,hl⟩) :=
    pasteTwo_right _ _ _ _ _ _ t x hl
  refine ofStageMotion subset_union_left f ?_ ?_ ?_ left
  · intro t x
    rcases x.property with hk | hp
    · rw [left t x hk]
      exact Or.inl hk
    · rw [right t x (patch_subset_closed D a hp)]
      exact Or.inr (radialMotion_open D a t _ hp)
  · intro x
    rcases x.property with hk | hp
    · exact left 0 x hk
    · rw [right 0 x (patch_subset_closed D a hp)]
      exact radialMotion_zero D a _
  · intro x
    rcases x.property with hk | hp
    · rwa [left 1 x hk]
    · rw [right 1 x (patch_subset_closed D a hp)]
      exact strip_subset_branch D a (torus_subset_strip D a (radialMotion_one D a _))

def overlapRetraction (a : PortIndex Q 0) :
    Retraction (principal D ∩ childOpen D a) (torus Q a) := by
  rw [exact_overlap]
  let A := patch D a ∪ childStrip D a
  let K := closedImage (J.collar a) (D.R a)
  let L := closedStripImage (J.collar a) (D.h a)
  have h : A ⊆ K ∪ L := union_subset_union (patch_subset_closed D a) (strict_subset_closedStrip D a)
  have hL : IsClosed L := (isCompact_closedStripImage (J.collar a) (D.h_lt a)).isClosed
  have ha (t : I) (x : Stage Q 3) (hk : x ∈ K) (hl : x ∈ L) :
      radialMotion D a (t,⟨x,hk⟩) = depthMotion D a (t,⟨x,hl⟩) := by
    have ht := closedPatch_branch_torus D a hk (closedStrip_subset_branch D a hl)
    exact (radialMotion_fixed D a t ⟨x,hk⟩ ht).trans (depthMotion_fixed D a t ⟨x,hl⟩ ht).symm
  let f := pasteTwo (radialMotion D a) (depthMotion D a) h (patchClosed D a) hL ha
  have left (t : I) (x : ↥A) (hk : x.val ∈ K) :
      f (t,x) = radialMotion D a (t,⟨x.val,hk⟩) :=
    pasteTwo_left _ _ _ _ _ _ t x hk
  have right (t : I) (x : ↥A) (hl : x.val ∈ L) :
      f (t,x) = depthMotion D a (t,⟨x.val,hl⟩) :=
    pasteTwo_right _ _ _ _ _ _ t x hl
  refine ofStageMotion ((torus_subset_patch D a).trans subset_union_left) f ?_ ?_ ?_ ?_
  · intro t x
    rcases x.property with hk | hl
    · rw [left t x (patch_subset_closed D a hk)]
      exact Or.inl (radialMotion_open D a t _ hk)
    · rw [right t x (strict_subset_closedStrip D a hl)]
      exact Or.inr (depthMotion_strict D a t _ hl)
  · intro x
    rcases x.property with hk | hl
    · rw [left 0 x (patch_subset_closed D a hk)]
      exact radialMotion_zero D a _
    · rw [right 0 x (strict_subset_closedStrip D a hl)]
      exact depthMotion_zero D a _
  · intro x
    rcases x.property with hk | hl
    · rw [left 1 x (patch_subset_closed D a hk)]
      exact radialMotion_one D a _
    · rw [right 1 x (strict_subset_closedStrip D a hl)]
      exact depthMotion_one D a _
  · intro t x hx
    rw [left t x (patch_subset_closed D a (torus_subset_patch D a hx))]
    exact radialMotion_fixed D a t _ hx

theorem actualRoofCover : actualRoofCoverTarget := by
  intro Q J
  let D := chooseRadii J
  exact ⟨D,openCover D,⟨principalRetraction D⟩,fun a => ⟨childRetraction D a⟩,
    fun a => ⟨overlapRetraction D a⟩⟩

end Poincare4D.B7RoofCover
