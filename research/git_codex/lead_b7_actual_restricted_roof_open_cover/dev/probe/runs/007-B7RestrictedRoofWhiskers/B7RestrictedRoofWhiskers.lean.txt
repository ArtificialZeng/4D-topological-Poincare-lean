import B7RestrictedRoofTrace

/-! The original pair of roof whiskers on exactly their surviving time parameters. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Topology unitInterval
open scoped ContinuousMap
namespace Poincare4D.B7RestrictedRoof
open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3 (GeometricTower)
open Thm51Rows34.R2 (BlockPin)
open Row4Design (theorem41Strong)
open B7Theorem42Actual (actualPlacement certifiedCollars half half_pos half_lt_one)
open B7WholeExterior (restrictedRoof roofInclusion)

variable {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)

def upperInput : B7UpperAccess.Input Q :=
  ⟨h41,G,pin,(certifiedCollars Q).base,(certifiedCollars Q).seam,half Q,half_pos Q,half_lt_one Q⟩

local notation "U" => upperInput h41 G pin
local notation "W" => B7UpperAccess.actualWitness U
local notation "R" => B7Roof.actualDeformation G pin
local notation "E" => outside h41 G pin
local notation "A" => restrictedRoof h41 G pin

def oldRoofWhisker (a : PortIndex Q 0) : C(I, ↥(B7Roof.roof Q)) :=
  ⟨((R).accessOnRoof (W).oldAccess).whisker a, (((R).accessOnRoof (W).oldAccess).whisker a).continuous⟩

def newRoofWhisker (a : PortIndex Q 0) : C(I, ↥(B7Roof.roof Q)) :=
  ⟨((R).accessOnRoof (W).newAccess).whisker a, (((R).accessOnRoof (W).newAccess).whisker a).continuous⟩

theorem roofWhiskers_eq (a : PortIndex Q 0) :
    oldRoofWhisker h41 G pin a = newRoofWhisker h41 G pin a := by
  apply ContinuousMap.ext
  intro t
  change ((R).accessOnRoof (W).oldAccess).whisker a t =
    ((R).accessOnRoof (W).newAccess).whisker a t
  rw [(R).roofWhisker_eq (W) a]
  rfl

/-- Both original endpoints are the same deleted normal-zero joint. -/
theorem original_joint_excluded (a : PortIndex Q 0) : B7UpperAccess.joint Q a ∉ E := by
  intro hx
  apply hx
  rw [(actualPlacement h41 G pin).whole_image]
  exact Or.inr (mem_iUnion.mpr ⟨a, (W).new_joint a⟩)

theorem oldRoofWhisker_endpoint (a : PortIndex Q 0) :
    (oldRoofWhisker h41 G pin a 1).val = B7UpperAccess.joint Q a := by
  let p := ((R).accessOnRoof (W).oldAccess).whisker a
  change (p 1).val = _
  rw [p.target]
  exact ((R).retract_oldMap (W) ((W).old.anchor a)).trans ((W).old.anchor_eq a)

/-- The exact time domain on which the original whiskers land in the restricted roof. -/
def whiskerTimes (a : PortIndex Q 0) : Set I :=
  {t | (oldRoofWhisker h41 G pin a t).val ∈ E}

theorem endpoint_not_whiskerTimes (a : PortIndex Q 0) :
    (1 : I) ∉ whiskerTimes h41 G pin a := by
  intro h
  change (oldRoofWhisker h41 G pin a 1).val ∈ E at h
  rw [oldRoofWhisker_endpoint] at h
  exact original_joint_excluded h41 G pin a h

/-- A continuous read of both untouched original whiskers wherever they are in the exterior. -/
def survivingWhisker (a : PortIndex Q 0) : C(↥(whiskerTimes h41 G pin a), ↥A) :=
  ⟨fun t => ⟨(oldRoofWhisker h41 G pin a t.val).val,
    (oldRoofWhisker h41 G pin a t.val).property,t.property⟩,
   (continuous_subtype_val.comp ((oldRoofWhisker h41 G pin a).continuous.comp
    continuous_subtype_val)).subtype_mk _⟩

theorem survivingWhisker_read (a : PortIndex Q 0) (t : whiskerTimes h41 G pin a) :
    roofInclusion h41 G pin (survivingWhisker h41 G pin a t) = oldRoofWhisker h41 G pin a t.val ∧
      roofInclusion h41 G pin (survivingWhisker h41 G pin a t) = newRoofWhisker h41 G pin a t.val := by
  constructor
  · rfl
  · rw [← roofWhiskers_eq]
    rfl

end Poincare4D.B7RestrictedRoof
