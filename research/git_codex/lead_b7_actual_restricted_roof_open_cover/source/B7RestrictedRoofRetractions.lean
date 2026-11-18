import B7RestrictedRoofMotion

/-! Strong deformations on the actual relative opens, with the literal annulus fixed. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Topology unitInterval
open scoped ContinuousMap
namespace Poincare4D.B7RestrictedRoof
open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3 (GeometricTower Stage)
open Thm51Rows34.R2 (BlockPin)
open Row4Design (theorem41Strong branchSet)
open B7Exterior (RetractionTrack)
open B7WholeExterior (positiveExterior positiveExterior_eq childExterior childExterior_eq)
open B7RoofCover (principalStageMotion principalStageMotion_face principalStageMotion_strip
  depthMotion depthMotion_zero depthMotion_fixed radialMotion radialMotion_zero radialMotion_fixed
  torus seam patch_subset_closed closedPatch_subset_face closedStrip_subset_branch
  strict_subset_closedStrip face_branch_overlap pasteTwo pasteTwo_left pasteTwo_right)
open B7Parent (closedImage isCompact_closedImage)
open B7BBranch (closedStripImage isCompact_closedStripImage)

variable {Q : LevelTree}

private def ofMotion {A T : Set (Stage Q 3)} (sub : T ⊆ A)
    (f : C(I × ↥A, Stage Q 3)) (mem : ∀ u x, f (u,x) ∈ A)
    (zero : ∀ x, f (0,x) = x.val) (one : ∀ x, f (1,x) ∈ T)
    (fixed : ∀ u (x : ↥A), x.val ∈ T → f (u,x) = x.val) : RetractionTrack A T where
  included := sub
  track := ⟨fun p => ⟨f p,mem p.1 p.2⟩, f.continuous.subtype_mk _⟩
  start x := Subtype.ext (zero x)
  finish := one
  fixed x hx u := Subtype.ext (fixed u x hx)

variable (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
local notation "D" => radii h41 G pin
local notation "E" => outside h41 G pin

private theorem annulus_face (a : PortIndex Q 0) :
    annulus h41 G pin a ⊆ positiveExterior Q := by
  intro x hx
  rw [positiveExterior_eq h41 G pin]
  exact ⟨((Set.ext_iff.mp (face_branch_overlap D a) x).2 hx.1).1,hx.2⟩

private theorem annulus_child (a : PortIndex Q 0) :
    annulus h41 G pin a ⊆ childExterior h41 G pin a := by
  intro x hx
  rw [childExterior_eq h41 G pin]
  exact ⟨((Set.ext_iff.mp (face_branch_overlap D a) x).2 hx.1).2,hx.2⟩

/-- Reuse the original continuous principal stage motion on the new open domain. -/
def principalRetraction : RetractionTrack (principalOpen h41 G pin) (positiveExterior Q) := by
  let A := principalOpen h41 G pin
  let inc : C(↥A, ↥(B7RoofCover.principal D)) := ContinuousMap.inclusion (fun _ h => h.1.1)
  let f : C(I × ↥A, Stage Q 3) :=
    (principalStageMotion D).comp
      ⟨fun z => (z.1,inc z.2), continuous_fst.prodMk (inc.continuous.comp continuous_snd)⟩
  have face (u : I) (x : ↥A) (hx : x.val ∈ positiveExterior Q) : f (u,x) = x.val :=
    principalStageMotion_face D u (inc x) hx.1
  have strip (a : PortIndex Q 0) (u : I) (x : ↥A) (hx : x.val ∈ shellStrip h41 G pin a) :
      f (u,x) = depthMotion D a (u,⟨x.val,strict_subset_closedStrip D a hx.1⟩) :=
    principalStageMotion_strip D a u (inc x) (strict_subset_closedStrip D a hx.1)
  have split (x : ↥A) : x.val ∈ positiveExterior Q ∨ ∃ a, x.val ∈ shellStrip h41 G pin a :=
    ((Set.ext_iff.mp (principal_eq h41 G pin) x.val).1 x.property).imp id mem_iUnion.mp
  refine ofMotion (positive_subset_principal h41 G pin) f ?_ ?_ ?_ face
  · intro u x
    rcases split x with h | ⟨a,h⟩
    · rw [face u x h]
      exact x.property
    · rw [strip a u x h]
      exact shellStrip_subset_principal h41 G pin a (depth_preserves_shell h41 G pin a u _ h)
  · intro x
    rcases split x with h | ⟨a,h⟩
    · exact face 0 x h
    · rw [strip a 0 x h]
      exact depthMotion_zero D a _
  · intro x
    rcases split x with h | ⟨a,h⟩
    · rwa [face 1 x h]
    · rw [strip a 1 x h]
      exact annulus_face h41 G pin a (depth_reaches_annulus h41 G pin a _ h)

private theorem closedPatch_branch_torus (a : PortIndex Q 0) {x : Stage Q 3}
    (hk : x ∈ closedImage ((coverInput G pin).collar a) ((D).R a)) (hb : x ∈ branchSet Q 2 a) :
    x ∈ torus Q a :=
  (Set.ext_iff.mp (face_branch_overlap D a) x).1 ⟨closedPatch_subset_face D a hk,hb⟩

/-- Paste the old radial clamp to identity on the old child branch in the restricted carrier. -/
def childRetraction (a : PortIndex Q 0) :
    RetractionTrack (childOpen h41 G pin a) (childExterior h41 G pin a) := by
  let A := childOpen h41 G pin a
  let K := branchSet Q 2 a
  let L := closedImage ((coverInput G pin).collar a) ((D).R a)
  let idStage : C(I × ↥K, Stage Q 3) := ⟨fun z => z.2.val,continuous_subtype_val.comp continuous_snd⟩
  have h : A ⊆ K ∪ L := fun _ hx => hx.1.imp id (fun hp => patch_subset_closed D a hp)
  have hK := B7RoofCover.branch_isClosed Q a
  have hL : IsClosed L := (isCompact_closedImage ((coverInput G pin).collar a) ((D).R_lt a)).isClosed
  have agree (u : I) (x : Stage Q 3) (hk : x ∈ K) (hl : x ∈ L) :
      idStage (u,⟨x,hk⟩) = radialMotion D a (u,⟨x,hl⟩) :=
    (radialMotion_fixed D a u ⟨x,hl⟩ (closedPatch_branch_torus h41 G pin a hl hk)).symm
  let f := pasteTwo idStage (radialMotion D a) h hK hL agree
  have left (u : I) (x : ↥A) (hx : x.val ∈ K) : f (u,x) = x.val :=
    pasteTwo_left _ _ _ _ _ _ u x hx
  have right (u : I) (x : ↥A) (hx : x.val ∈ B7RoofCover.patch D a) :
      f (u,x) = radialMotion D a (u,⟨x.val,patch_subset_closed D a hx⟩) :=
    pasteTwo_right _ _ _ _ _ _ u x (patch_subset_closed D a hx)
  have read {x : Stage Q 3} : x ∈ childExterior h41 G pin a ↔ x ∈ K ∩ E :=
    Set.ext_iff.mp (childExterior_eq h41 G pin a) x
  have incl : childExterior h41 G pin a ⊆ A := fun _ hx =>
    ⟨Or.inl (read.1 hx).1,(read.1 hx).2⟩
  refine ofMotion incl f ?_ ?_ ?_ (fun u x hx => left u x (read.1 hx).1)
  · intro u x
    rcases x.property.1 with hx | hx
    · rw [left u x hx]
      exact x.property
    · rw [right u x hx]
      have hr := radial_preserves_patch h41 G pin a u
        ⟨x.val,patch_subset_closed D a hx⟩ ⟨hx,x.property.2⟩
      exact ⟨Or.inr hr.1,hr.2⟩
  · intro x
    rcases x.property.1 with hx | hx
    · exact left 0 x hx
    · rw [right 0 x hx]
      exact radialMotion_zero D a _
  · intro x
    rcases x.property.1 with hx | hx
    · rw [left 1 x hx]
      exact read.2 ⟨hx,x.property.2⟩
    · rw [right 1 x hx]
      exact annulus_child h41 G pin a (radial_reaches_annulus h41 G pin a _ x.property.2)

/-- On the exact open overlap the patch clamp and depth slide agree on the fixed annulus. -/
def overlapRetraction (a : PortIndex Q 0) :
    RetractionTrack (principalOpen h41 G pin ∩ childOpen h41 G pin a) (annulus h41 G pin a) := by
  rw [exact_overlap]
  let A := patchOpen h41 G pin a ∪ shellStrip h41 G pin a
  let K := closedImage ((coverInput G pin).collar a) ((D).R a)
  let L := closedStripImage ((coverInput G pin).collar a) ((D).h a)
  have h : A ⊆ K ∪ L := union_subset_union (fun _ hx => patch_subset_closed D a hx.1)
    (fun _ hx => strict_subset_closedStrip D a hx.1)
  have hK : IsClosed K := (isCompact_closedImage ((coverInput G pin).collar a) ((D).R_lt a)).isClosed
  have hL : IsClosed L := (isCompact_closedStripImage ((coverInput G pin).collar a) ((D).h_lt a)).isClosed
  have agree (u : I) (x : Stage Q 3) (hk : x ∈ K) (hl : x ∈ L) :
      radialMotion D a (u,⟨x,hk⟩) = depthMotion D a (u,⟨x,hl⟩) := by
    have hx := closedPatch_branch_torus h41 G pin a hk (closedStrip_subset_branch D a hl)
    exact (radialMotion_fixed D a u ⟨x,hk⟩ hx).trans (depthMotion_fixed D a u ⟨x,hl⟩ hx).symm
  let f := pasteTwo (radialMotion D a) (depthMotion D a) h hK hL agree
  have left (u : I) (x : ↥A) (hx : x.val ∈ patchOpen h41 G pin a) :
      f (u,x) = radialMotion D a (u,⟨x.val,patch_subset_closed D a hx.1⟩) :=
    pasteTwo_left _ _ _ _ _ _ u x (patch_subset_closed D a hx.1)
  have right (u : I) (x : ↥A) (hx : x.val ∈ shellStrip h41 G pin a) :
      f (u,x) = depthMotion D a (u,⟨x.val,strict_subset_closedStrip D a hx.1⟩) :=
    pasteTwo_right _ _ _ _ _ _ u x (strict_subset_closedStrip D a hx.1)
  refine ofMotion ((annulus_subset_patch h41 G pin a).trans subset_union_left) f ?_ ?_ ?_ ?_
  · intro u x
    rcases x.property with hx | hx
    · rw [left u x hx]
      exact Or.inl (radial_preserves_patch h41 G pin a u _ hx)
    · rw [right u x hx]
      exact Or.inr (depth_preserves_shell h41 G pin a u _ hx)
  · intro x
    rcases x.property with hx | hx
    · rw [left 0 x hx]
      exact radialMotion_zero D a _
    · rw [right 0 x hx]
      exact depthMotion_zero D a _
  · intro x
    rcases x.property with hx | hx
    · rw [left 1 x hx]
      exact radial_reaches_annulus h41 G pin a _ hx.2
    · rw [right 1 x hx]
      exact depth_reaches_annulus h41 G pin a _ hx
  · intro u x hx
    rw [left u x (annulus_subset_patch h41 G pin a hx)]
    exact radialMotion_fixed D a u _ hx.1

def principalHomotopyEquiv : ↥(positiveExterior Q) ≃ₕ ↥(principalOpen h41 G pin) :=
  (principalRetraction h41 G pin).equiv

def childHomotopyEquiv (a : PortIndex Q 0) :
    ↥(childExterior h41 G pin a) ≃ₕ ↥(childOpen h41 G pin a) :=
  (childRetraction h41 G pin a).equiv

def overlapHomotopyEquiv (a : PortIndex Q 0) :
    ↥(annulus h41 G pin a) ≃ₕ ↥(principalOpen h41 G pin ∩ childOpen h41 G pin a) :=
  (overlapRetraction h41 G pin a).equiv

end Poincare4D.B7RestrictedRoof
