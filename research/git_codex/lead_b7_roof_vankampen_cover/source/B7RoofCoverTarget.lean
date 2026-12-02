import B7ActualRoofRead
import B7ParentPatchCoordinates

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Topology unitInterval
open scoped ContinuousMap
namespace Poincare4D.B7RoofCover

open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3 (Stage GeometricTower rootMark)
open Thm51Rows34.R2 (BlockPin)
open SmoothStageLead
open B7Parent (RootSeam closedImage openImage)
open B7Roof (roof positiveFace)
open B7BBranch (theorem42RootSeam strictStrip)
open Row4Design (branchSet)

def seam (Q : LevelTree) (a : PortIndex Q 0) : RootSeam Q 3 :=
  ⟨theorem42RootSeam Q a, rfl⟩

structure Input (Q : LevelTree) where
  G : GeometricTower Q 3
  pin : BlockPin G
  B : StageBase Q 3
  C : ∀ s : RootSeam Q 3, SeamCollar B s.val

variable {Q : LevelTree}

def Input.collar (J : Input Q) (a : PortIndex Q 0) := J.C (seam Q a)

def torus (Q : LevelTree) (a : PortIndex Q 0) : Set (Stage Q 3) :=
  closedSeam Q 3 (seam Q a).val

structure Radii (J : Input Q) where
  R : PortIndex Q 0 → ℝ
  h : PortIndex Q 0 → ℝ
  delta_lt : ∀ a, (seam Q a).val.delta < R a
  R_lt : ∀ a, R a < (seam Q a).val.delta + (J.collar a).ε
  h_pos : ∀ a, 0 < h a
  h_lt : ∀ a, h a < (J.collar a).ε
  away : ∀ a, Disjoint (closedImage (J.collar a) (R a)) (range (rootMark Q 3))
  disjoint : Pairwise fun a b =>
    Disjoint (closedImage (J.collar a) (R a)) (closedImage (J.collar b) (R b))

variable {J : Input Q}

def patch (D : Radii J) (a : PortIndex Q 0) : Set (Stage Q 3) :=
  openImage (J.collar a) (D.R a)

def childStrip (D : Radii J) (a : PortIndex Q 0) : Set (Stage Q 3) :=
  (J.collar a).Γ '' strictStrip (seam Q a).val.delta (D.h a)

def principal (D : Radii J) : Set (Stage Q 3) :=
  positiveFace Q ∪ ⋃ a, childStrip D a

def childOpen (D : Radii J) (a : PortIndex Q 0) : Set (Stage Q 3) :=
  branchSet Q 2 a ∪ patch D a

def relative (A : Set (Stage Q 3)) : Set ↥(roof Q) := Subtype.val ⁻¹' A

/-- A jointly continuous relative motion, recording the fixed subset literally
as a subset of the same stage. -/
structure Retraction (A K : Set (Stage Q 3)) where
  subset : K ⊆ A
  motion : C(I × ↥A, ↥A)
  zero : ∀ x, motion (0,x) = x
  one_mem : ∀ x, (motion (1,x)).val ∈ K
  fixed : ∀ t (x : ↥A), x.val ∈ K → motion (t,x) = x

structure Cover (D : Radii J) : Prop where
  principal_subset : principal D ⊆ roof Q
  child_subset : ∀ a, childOpen D a ⊆ roof Q
  principal_open : IsOpen (relative (principal D))
  child_open : ∀ a, IsOpen (relative (childOpen D a))
  covers : principal D ∪ (⋃ a, childOpen D a) = roof Q
  root_overlap : ∀ a, positiveFace Q ∩ branchSet Q 2 a = torus Q a
  overlap : ∀ a, principal D ∩ childOpen D a = patch D a ∪ childStrip D a
  pairwise : Pairwise fun a b => Disjoint (childOpen D a) (childOpen D b)
  anchor : ∀ a, B7UpperAccess.joint Q a ∈ torus Q a

def actualOpenCoverTarget : Prop :=
  ∀ (Q : LevelTree) (J : Input Q), ∃ D : Radii J, Cover D

def actualRoofCoverTarget : Prop :=
  ∀ (Q : LevelTree) (J : Input Q), ∃ D : Radii J, Cover D ∧
    Nonempty (Retraction (principal D) (positiveFace Q)) ∧
    (∀ a, Nonempty (Retraction (childOpen D a) (branchSet Q 2 a))) ∧
    (∀ a, Nonempty (Retraction (principal D ∩ childOpen D a) (torus Q a)))

end Poincare4D.B7RoofCover
