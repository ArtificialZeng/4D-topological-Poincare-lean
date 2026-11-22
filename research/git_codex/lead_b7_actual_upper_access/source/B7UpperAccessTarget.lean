import B7AdjustedChildFamily
import R34Row4R2

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set
open scoped ContinuousMap
namespace Poincare4D.B7UpperAccess

open FiniteBranchingPlumbingTower (LevelTree PortIndex rootVertex childCount)
open PlacementContractR3 (Stage GeometricTower blockIn lowerSpine)
open Row4Design (branchSet theorem41Strong theorem42ChildReembeddings)
open SmoothStageLead (StageBase SeamIndex SeamCollar)
open Thm51Rows34 (SpineComplement upperPart linkingCircle one)
open Thm51Rows34.R2 (BlockPin ComponentAccess basedUpperImage upperInclusion)

structure Input (Q : LevelTree) where
  h41 : theorem41Strong
  G : GeometricTower Q 3
  pin : BlockPin G
  B : StageBase Q 3
  C : ∀ s : SeamIndex Q 3, SeamCollar B s
  lam : PortIndex Q 0 → ℝ
  hpos : ∀ a, 0 < lam a
  hlt : ∀ a, lam a < 1

variable {Q : LevelTree}

def oldPiece (Q : LevelTree) (a : PortIndex Q 0) : Set (Stage Q 3) :=
  branchSet Q 2 a

def newPiece (I : Input Q) (a : PortIndex Q 0) : Set (Stage Q 3) :=
  range ((B7BBranch.theorem42AdjustedChildFamily I.h41 I.G I.pin I.C I.lam I.hpos I.hlt).child a).map

def newUpper (I : Input Q) : Set (Stage Q 3) := ⋃ a, newPiece I a

abbrev X (I : Input Q) := SpineComplement I.G.spines 0

def jointParameter (Q : LevelTree) (a : PortIndex Q 0) :
    FiniteKinkPorts.OuterTorus (childCount Q 0 a) :=
  ((FiniteOuterCoordinates.circleCoordinate _).symm (0 : DifferentialGeometry.Topology.loopCircle),
    GlobalPlumbingCore.normalZero)

def jointBlock (Q : LevelTree) (a : PortIndex Q 0) :
    FiniteKinkPlumbing.Space (Q.sign 0 a.1) :=
  CoreFramedTubeBridge.explicitAttachMap (Q.sign 0 a.1)
    (fun k => childCount Q 0 ⟨a.1,k⟩) a.2 (jointParameter Q a)

def joint (Q : LevelTree) (a : PortIndex Q 0) : Stage Q 3 :=
  blockIn Q 3 0 (Nat.zero_le _) a.1 (jointBlock Q a)

def rootBase (Q : LevelTree) : Stage Q 3 :=
  linkingCircle Q 3 0 (Nat.zero_le _) (rootVertex Q) one

def intoComplement (I : Input Q) (A : Set (Stage Q 3))
    (off : A ⊆ (lowerSpine I.G.spines 0)ᶜ) : C(↥A, X I) :=
  ⟨Set.inclusion off, continuous_subtype_val.subtype_mk _⟩

def upperComparison (I : Input Q) (sub : newUpper I ⊆ upperPart Q 3) :
    C(↥(newUpper I), ↥(upperPart Q 3)) :=
  ⟨Set.inclusion sub, continuous_subtype_val.subtype_mk _⟩

/-- Access to a finite family of port pieces with the specified stage anchors. -/
structure PortAccess (A : Set (Stage Q 3)) (P : PortIndex Q 0 → Set (Stage Q 3)) where
  component : ↥A → PortIndex Q 0
  mem_component : ∀ x, x.val ∈ P (component x)
  anchor : PortIndex Q 0 → ↥A
  anchor_eq : ∀ a, (anchor a).val = joint Q a
  anchor_component : ∀ a, component (anchor a) = a
  access : ∀ x, Path (anchor (component x)) x
  path_component : ∀ x y, Nonempty (Path x y) → component x = component y

structure Witness (I : Input Q) where
  old_off : upperPart Q 3 ⊆ (lowerSpine I.G.spines 0)ᶜ
  new_off : newUpper I ⊆ (lowerSpine I.G.spines 0)ᶜ
  new_sub : newUpper I ⊆ upperPart Q 3
  piece_sub : ∀ a, newPiece I a ⊆ oldPiece Q a
  old_joint : ∀ a, joint Q a ∈ oldPiece Q a
  new_joint : ∀ a, joint Q a ∈ newPiece I a
  base_off : rootBase Q ∈ (lowerSpine I.G.spines 0)ᶜ
  old : PortAccess (upperPart Q 3) (oldPiece Q)
  new : PortAccess (newUpper I) (newPiece I)
  whisker : ∀ a : PortIndex Q 0,
    Path (⟨rootBase Q, base_off⟩ : X I) (upperInclusion I.G.spines old_off (old.anchor a))

namespace Witness

variable {I : Input Q} (W : Witness I)

def base : X I := ⟨rootBase Q, W.base_off⟩

def oldMap : C(↥(upperPart Q 3), X I) := upperInclusion I.G.spines W.old_off

def newMap : C(↥(newUpper I), X I) := intoComplement I _ W.new_off

def comparison : C(↥(newUpper I), ↥(upperPart Q 3)) := upperComparison I W.new_sub

theorem comparison_anchor (a : PortIndex Q 0) :
    W.old.anchor a = W.comparison (W.new.anchor a) :=
  Subtype.ext ((W.old.anchor_eq a).trans (W.new.anchor_eq a).symm)

theorem comparison_apply (x : ↥(newUpper I)) :
    W.oldMap (W.comparison x) = W.newMap x := rfl

theorem map_anchor (a : PortIndex Q 0) :
    W.newMap (W.new.anchor a) = W.oldMap (W.old.anchor a) :=
  (W.comparison_apply (W.new.anchor a)).symm.trans
    (congrArg W.oldMap (W.comparison_anchor a).symm)

def oldAccess : ComponentAccess W.oldMap W.base where
  Components := PortIndex Q 0
  component := W.old.component
  anchor := W.old.anchor
  anchor_component := W.old.anchor_component
  access := W.old.access
  whisker := W.whisker
  path_component := W.old.path_component

def newAccess : ComponentAccess W.newMap W.base where
  Components := PortIndex Q 0
  component := W.new.component
  anchor := W.new.anchor
  anchor_component := W.new.anchor_component
  access := W.new.access
  whisker a := (W.whisker a).cast rfl (W.map_anchor a)
  path_component := W.new.path_component

def oldLoop (a : PortIndex Q 0) (γ : Path (W.new.anchor a) (W.new.anchor a)) :
    Path (W.old.anchor a) (W.old.anchor a) :=
  (γ.map W.comparison.continuous).cast (W.comparison_anchor a) (W.comparison_anchor a)

end Witness

def actualUpperAccessTarget : Prop :=
  ∀ (h41 : theorem41Strong) (Q : LevelTree) (G : GeometricTower Q 3)
    (pin : BlockPin G) (B : StageBase Q 3) (C : ∀ s : SeamIndex Q 3, SeamCollar B s)
    (lam : PortIndex Q 0 → ℝ) (hpos : ∀ a, 0 < lam a) (hlt : ∀ a, lam a < 1),
    ∃ W : Witness ⟨h41, G, pin, B, C, lam, hpos, hlt⟩,
      (∀ (a : PortIndex Q 0) (γ : Path (W.new.anchor a) (W.new.anchor a)),
        W.newAccess.loopClass a γ = W.oldAccess.loopClass a (W.oldLoop a γ)) ∧
      basedUpperImage W.newAccess ≤ basedUpperImage W.oldAccess

end Poincare4D.B7UpperAccess
