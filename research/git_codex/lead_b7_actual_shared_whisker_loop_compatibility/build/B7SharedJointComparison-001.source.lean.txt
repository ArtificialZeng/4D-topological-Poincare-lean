import B7SharedAnnularSlide

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Topology unitInterval
open scoped ContinuousMap
namespace Poincare4D.B7Shared

open B7AnnularAccess B7RestrictedRoof B7PositiveRoot B7PositiveFaceCover B7Based
open B7Roof (sign)
open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3 (GeometricTower)
open Thm51Rows34.R2 (BlockPin)
open Row4Design (theorem41Strong)

variable (Q : LevelTree) (k : Kinks Q)

include k in
/-- Join points through the two literal open pieces and their common false mark. -/
theorem faceJoined (x y : spaceX Q) : Joined x y := by
  have atFalse (z : spaceX Q) : Joined (roofObject Q k false) z := by
    have hz : z ∈ roofU Q k ∪ roofV Q k := by
      rw [roofCover]
      exact mem_univ z
    rcases hz with hz | hz
    · let u : spaceU Q k := ⟨z,hz⟩
      have h := U_joined (sign Q) k (objectU (sign Q) k false) ((roofUHomeo Q k).symm u)
      have h' := (h.map (roofUHomeo Q k).continuous).map (includeU Q k).continuous
      rw [Homeomorph.apply_symm_apply] at h'
      exact h'
    · let v : spaceV Q k := ⟨z,hz⟩
      have h := V_joined (sign Q) k (objectV (sign Q) k false) ((roofVHomeo Q k).symm v)
      have h' := (h.map (roofVHomeo Q k).continuous).map
        (continuous_subtype_val : Continuous (Subtype.val : spaceV Q k → spaceX Q))
      rw [Homeomorph.apply_symm_apply] at h'
      exact h'
  exact (atFalse x).symm.trans (atFalse y)

variable {Q} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)

def falseMarkToJoint (a : PortIndex Q 0) :
    Path (roofObject Q k false) (annularEndpoint h41 G pin a (annularAnchor h41 G pin a)) :=
  (faceJoined Q k _ _).somePath

variable (p : OutsidePoint Q) (hp : (outsideRoofPoint Q p).val ∈ outside h41 G pin)

def jointViaFalse (a : PortIndex Q 0) :
    Path (sharedPoint Q p) (annularEndpoint h41 G pin a (annularAnchor h41 G pin a)) :=
  (sharedWhisker Q k p).trans (falseMarkToJoint k h41 G pin a)

def annularDifference (a : PortIndex Q 0) : FundamentalGroup (spaceX Q) (sharedPoint Q p) :=
  whiskerDifference (oldFaceWhisker h41 G pin p hp a) (jointViaFalse k h41 G pin p a)

theorem old_joint_word (a : PortIndex Q 0)
    (g : FundamentalGroup (spaceX Q) (annularEndpoint h41 G pin a (annularAnchor h41 G pin a))) :
    let d := commonPresentation Q k p (annularDifference k h41 G pin p hp a)
    commonPresentation Q k p (pull (oldFaceWhisker h41 G pin p hp a) g) =
      d⁻¹ * roofBasedPresentation Q k (pull (falseMarkToJoint k h41 G pin a) g) * d := by
  dsimp only
  rw [pull_differ (oldFaceWhisker h41 G pin p hp a) (jointViaFalse k h41 G pin p a),
    map_mul, map_mul, map_inv, jointViaFalse, pull_trans, commonPresentation_pull]
  rfl

/-- The original surviving path and the literal phase-preserving slide give
the same transported loop as the endpoint read, with the actual difference
from the new false-mark route written as a conjugation. -/
theorem old_annular_word (a : PortIndex Q 0)
    (l : Path (annularAnchor h41 G pin a) (annularAnchor h41 G pin a)) :
    let d := commonPresentation Q k p (annularDifference k h41 G pin p hp a)
    commonPresentation Q k p
      (pull (oldExteriorLeg h41 G pin p hp a) (loopClass (l.map (annularEntry h41 G pin a).continuous))) =
      d⁻¹ * roofBasedPresentation Q k (pull (falseMarkToJoint k h41 G pin a)
        (loopClass (l.map (annularEndpoint h41 G pin a).continuous))) * d := by
  dsimp only
  rw [annularLoop_slide, ← pull_trans]
  exact old_joint_word k h41 G pin p hp a _

theorem old_annular_word_at_original_port
    (l : Path (annularAnchor h41 G pin (B7Thinning.rootPort Q k))
      (annularAnchor h41 G pin (B7Thinning.rootPort Q k))) :
    let a := B7Thinning.rootPort Q k
    let d := commonPresentation Q k p (annularDifference k h41 G pin p hp a)
    commonPresentation Q k p
      (pull (oldExteriorLeg h41 G pin p hp a) (loopClass (l.map (annularEntry h41 G pin a).continuous))) =
      d⁻¹ * roofBasedPresentation Q k (pull (falseMarkToJoint k h41 G pin a)
        (loopClass (l.map (annularEndpoint h41 G pin a).continuous))) * d :=
  old_annular_word k h41 G pin p hp _ l

end Poincare4D.B7Shared
