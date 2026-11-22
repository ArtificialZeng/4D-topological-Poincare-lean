import B7SharedJointComparison

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Topology unitInterval
open scoped ContinuousMap
namespace Poincare4D.B7Shared

open B7AnnularAccess B7RestrictedRoof B7Based B7RoofCover
open B7Roof (roof sign rootBlock)
open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3 (GeometricTower)
open Thm51Rows34 (one)
open Thm51Rows34.R2 (BlockPin)
open Row4Design (theorem41Strong)
open ActualLowSpinePi1Proof (rayHomeo rayHomeo_one blockPush pushTime pushTime_one)

variable {Q : LevelTree}

/-- The old base lies on the positive face, by the actual time-one block push of one. -/
def legacyBaseFace (Q : LevelTree) : spaceX Q :=
  B7PositiveRoot.positiveBoundaryIntoRoof Q
    ((rayHomeo (sign Q)).symm (B7Roof.meridianCorePoint Q one)).1

abbrev legacyBase (K : B7UpperAccess.Input Q) :=
  (B7Roof.actualDeformation K.G K.pin).retract (B7UpperAccess.actualWitness K).base

theorem legacyBaseFace_eq (K : B7UpperAccess.Input Q) :
    includeFace Q (legacyBaseFace Q) = legacyBase K := by
  apply Subtype.ext
  let q := B7Roof.meridianCorePoint Q one
  have h := (B7Roof.actualDeformation K.G K.pin).pushedMeridian_eq
    (J := K) one
  change (legacyBaseFace Q).val = (legacyBase K).val
  change _ = (((B7Roof.actualDeformation K.G K.pin).pushedMeridian (J := K)) one).val
  rw [h]
  apply congrArg (rootBlock Q)
  change ((rayHomeo (sign Q)).symm q).1.val =
    (rayHomeo (sign Q) (((rayHomeo (sign Q)).symm q).1,
      pushTime 1 ((rayHomeo (sign Q)).symm q).2)).val
  rw [pushTime_one,rayHomeo_one]

variable (k : Kinks Q) (K : B7UpperAccess.Input Q) (p : OutsidePoint Q)

def legacyBaseBridge : Path (legacyBase K) (includeFace Q (sharedPoint Q p)) :=
  (((faceJoined Q k (legacyBaseFace Q) (sharedPoint Q p)).somePath).map
    (includeFace Q).continuous).cast (legacyBaseFace_eq K).symm rfl

variable (h41 : theorem41Strong) (E : Radii (fromUpperInput K))
  (F : Set (PortIndex Q 0)) (a : PortIndex Q 0)

theorem stepAnchor_is_joint :
    subsetMap (step_subset E F a) (stepAnchor E F a) = oldJointRoof K.G K.pin h41 a :=
  Subtype.ext rfl

/-- Use the old chosen common roof whisker itself, allowing only its endpoint cast. -/
def legacyWhiskerAtJoint : Path (legacyBase K) (oldJointRoof K.G K.pin h41 a) :=
  (commonRoofWhisker K E F a).cast rfl (stepAnchor_is_joint K h41 E F a).symm

def newWhiskerAtJoint :
    Path (includeFace Q (sharedPoint Q p)) (oldJointRoof K.G K.pin h41 a) :=
  ((jointViaFalse k h41 K.G K.pin p a).map (includeFace Q).continuous).cast rfl
    (annularEndpoint_joint h41 K.G K.pin a).symm

def legacyDifference : FundamentalGroup ↥(roof Q) (legacyBase K) :=
  whiskerDifference (legacyWhiskerAtJoint K h41 E F a)
    ((legacyBaseBridge k K p).trans (newWhiskerAtJoint k K p h41 a))

theorem legacyWhisker_conjugacy (g : FundamentalGroup ↥(roof Q) (oldJointRoof K.G K.pin h41 a)) :
    pull (legacyWhiskerAtJoint K h41 E F a) g =
      (legacyDifference k K p h41 E F a)⁻¹ *
        pull (legacyBaseBridge k K p) (pull (newWhiskerAtJoint k K p h41 a) g) *
        legacyDifference k K p h41 E F a := by
  rw [← pull_trans]
  exact pull_differ _ _ _

end Poincare4D.B7Shared
