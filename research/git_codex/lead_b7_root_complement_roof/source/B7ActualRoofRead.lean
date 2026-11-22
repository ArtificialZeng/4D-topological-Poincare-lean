import B7RoofDeformation
import B7RoofBased
import BlockFlatPieces

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Metric Topology unitInterval
open scoped ContinuousMap
namespace Poincare4D.B7Roof

open FiniteBranchingPlumbingTower (LevelTree PortIndex rootVertex)
open PlacementContractR3 (GeometricTower)
open Thm51Rows34 (S1 upperPart linkingCircle one)
open Thm51Rows34.R2 (BlockPin circlePath)
open ActualPositiveRayOpenProof (coreCompl)
open ActualLowSpinePi1Proof (blockPush)
open B7UpperAccess (Input Witness actualWitness newUpper joint)

variable {Q : LevelTree}

def meridianCorePoint (Q : LevelTree) (z : S1) : ↥(coreCompl (sign Q)) :=
  ⟨FiniteKinkPlumbing.outsideInclusion (sign Q) (ThreeStageMeridian.meridianOutside _ z), by
    change _ ∉ range (FiniteKinkCore.coreDisk _)
    rw [FiniteKinkRetraction.range_coreDisk, ActualLowSpinePi1Proof.outside_core_iff]
    have hz : (z : ℂ) ≠ 0 := by
      intro h
      have hn := mem_sphere_zero_iff_norm.mp z.property
      rw [h, norm_zero] at hn
      norm_num at hn
    exact smul_ne_zero (by norm_num [ThreeStageMeridian.meridianRadius] :
      ThreeStageMeridian.meridianRadius ≠ 0) hz⟩

/-- The same root linking circle used for the original ambient base. -/
def meridian (G : GeometricTower Q 3) (pin : BlockPin G) : C(S1, X G) :=
  ⟨fun z => ⟨linkingCircle Q 3 0 (Nat.zero_le _) (rootVertex Q) z,
      (rootBlock_off_iff G pin _).mpr (meridianCorePoint Q z).property⟩,
    (linkingCircle Q 3 0 (Nat.zero_le _) (rootVertex Q)).continuous.subtype_mk _⟩

def meridianLoop {J : Input Q} (W : Witness J) : Path W.base W.base :=
  (circlePath (meridian J.G J.pin)).cast (Subtype.ext rfl) (Subtype.ext rfl)

namespace Deformation
variable {J : Input Q} (R : Deformation J.G) (W : Witness J)

theorem retract_oldMap (x : ↥(upperPart Q 3)) : (R.retract (W.oldMap x)).val = x.val :=
  congrArg (fun x : X J.G => x.val) (R.fixed 1 (W.oldMap x) (Or.inr x.property))

theorem retract_newMap (x : ↥(newUpper J)) : (R.retract (W.newMap x)).val = x.val :=
  congrArg (fun x : X J.G => x.val) (R.fixed 1 (W.newMap x) (Or.inr (W.new_sub x.property)))

theorem roofWhisker_eq (a : PortIndex Q 0) :
    (R.accessOnRoof W.newAccess).whisker a =
      ((R.accessOnRoof W.oldAccess).whisker a).cast rfl (congrArg R.retract (W.map_anchor a)) := by
  change (W.newAccess.whisker a).map R.retract.continuous = _
  rw [W.whisker_eq]
  rfl

theorem roofLoopClass_eq (a : PortIndex Q 0) (p : Path (W.new.anchor a) (W.new.anchor a)) :
    (R.accessOnRoof W.newAccess).loopClass a p =
      (R.accessOnRoof W.oldAccess).loopClass a (W.oldLoop a p) := by
  rw [← R.roofRead_loopClass, ← R.roofRead_loopClass, W.loopClass_eq]

def pushedMeridian : C(S1, ↥(roof Q)) := R.retract.comp (meridian J.G J.pin)

theorem pushedMeridian_eq (z : S1) : (R.pushedMeridian z).val =
    rootBlock Q (blockPush (sign Q) 1 (meridianCorePoint Q z)).val :=
  R.root_step 1 (meridianCorePoint Q z) (meridian J.G J.pin z) rfl

def pushedMeridianLoop : Path (R.retract W.base) (R.retract W.base) :=
  (circlePath R.pushedMeridian).cast
    (congrArg R.retract (Subtype.ext rfl)) (congrArg R.retract (Subtype.ext rfl))

theorem roofRead_meridian :
    R.roofRead W.base (FundamentalGroup.fromPath ⟦meridianLoop W⟧) =
      FundamentalGroup.fromPath ⟦R.pushedMeridianLoop W⟧ := rfl

end Deformation

/-- The simultaneous original and compressed branch reads at the original chosen base. -/
theorem actualRoofLoopClass_eq (J : Input Q) (a : PortIndex Q 0)
    (p : Path ((actualWitness J).new.anchor a) ((actualWitness J).new.anchor a)) :
    let R := actualDeformation J.G J.pin
    let W := actualWitness J
    (R.accessOnRoof W.newAccess).loopClass a p =
      (R.accessOnRoof W.oldAccess).loopClass a (W.oldLoop a p) :=
  (actualDeformation J.G J.pin).roofLoopClass_eq (actualWitness J) a p

theorem actualRoofRead_meridian (J : Input Q) :
    let R := actualDeformation J.G J.pin
    let W := actualWitness J
    R.roofRead W.base (FundamentalGroup.fromPath ⟦meridianLoop W⟧) =
      FundamentalGroup.fromPath ⟦R.pushedMeridianLoop W⟧ :=
  (actualDeformation J.G J.pin).roofRead_meridian (actualWitness J)

end Poincare4D.B7Roof
