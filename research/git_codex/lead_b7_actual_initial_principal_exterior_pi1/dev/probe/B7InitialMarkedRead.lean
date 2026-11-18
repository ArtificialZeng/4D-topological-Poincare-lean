import B7InitialPrincipal
import B7SharedAnnularLongitude

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Topology
open scoped ContinuousMap
namespace Poincare4D.B7InitialPrincipal

open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3 (GeometricTower)
open Thm51Rows34.R2 (BlockPin)
open Row4Design (theorem41Strong)
open B7Roof (positiveFace)
open B7WholeExterior (positiveExterior)
open B7RestrictedRoof (principalOpen radii outside annularAnchor)
open B7AnnularAccess (rootAnnularPath outsideRoofPoint survivingOutsideFace annulusIntoFace)
open B7Shared
open B7RestrictedPort
open DifferentialGeometry.Topology.VanKampen

variable {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
local notation "D" => radii h41 G pin
local notation "F" => (∅ : Set (PortIndex Q 0))

private theorem joined_empty :
    joinedPart h41 G pin F = principalOpen h41 G pin := by
  unfold joinedPart
  simp

private theorem old_joined_empty :
    B7RoofCover.joinedPart D F = B7RoofCover.principal D := by
  unfold B7RoofCover.joinedPart
  simp

def principalIntoFirstLeft (a : PortIndex Q 0) :
    ↥(principalOpen h41 G pin) ≃ₜ ↥(stepLeft h41 G pin F a) :=
  (Homeomorph.setCongr (joined_empty h41 G pin).symm).trans
    (B7Exterior.relativeHomeo (show joinedPart h41 G pin F ⊆ stepSpace h41 G pin F a
      from subset_union_left))

def oldPrincipalIntoFirstLeft (a : PortIndex Q 0) :
    ↥(B7RoofCover.principal D) ≃ₜ ↥(B7RoofCover.stepLeft D F a) :=
  (Homeomorph.setCongr (old_joined_empty h41 G pin).symm).trans
    (B7Exterior.relativeHomeo (show B7RoofCover.joinedPart D F ⊆ B7RoofCover.stepSpace D F a
      from subset_union_left))

/-- At the empty previous port set the step's left inclusion is literally the
principal inclusion, through the two canonical subtype homeomorphisms. -/
theorem firstLeft_inclusion (a : PortIndex Q 0) :
    (toOldLeft h41 G pin F a).comp (principalIntoFirstLeft h41 G pin a).toHomotopyEquiv.toFun =
      (oldPrincipalIntoFirstLeft h41 G pin a).toHomotopyEquiv.toFun.comp
        (principalInclusion h41 G pin) := rfl

variable (x : ↥(positiveExterior Q)) (a : PortIndex Q 0)
local notation "N" => principalIntoFirstLeft h41 G pin a
local notation "i" => toOldLeft h41 G pin F a
local notation "b" => stepAnchor h41 G pin F a
local notation "b₀" => B7RoofCover.stepAnchor D F a
local notation "l" => leftBasepoint (stepLeft h41 G pin F a) b (stepAnchor_mem h41 G pin F a).1
local notation "l₀" => leftBasepoint (B7RoofCover.stepLeft D F a) b₀
  (B7RoofCover.stepAnchor_mem D F a).1

def firstLeftWhisker : Path ((N) (restrictedFaceIn h41 G pin x)) l :=
  (((rootAnnularPath h41 G pin x a).map (restrictedFaceIn h41 G pin).continuous).map
    (N).continuous).cast rfl (Subtype.ext (Subtype.ext rfl))

def firstOldLeftWhisker : Path (i ((N) (restrictedFaceIn h41 G pin x))) l₀ :=
  ((firstLeftWhisker h41 G pin x a).map (i).continuous).trans (leftSlide h41 G pin F a)

theorem compareFirstLeft_at_root (v : FundamentalGroup ↥(stepLeft h41 G pin F a) l) :
    pull (firstOldLeftWhisker h41 G pin x a) (compareLeft h41 G pin F a v) =
      FundamentalGroup.map (i) ((N) (restrictedFaceIn h41 G pin x))
        (pull (firstLeftWhisker h41 G pin x a) v) := by
  rw [firstOldLeftWhisker,pull_trans, pull_map]
  congr 1
  exact (pull (leftSlide h41 G pin F a)).apply_symm_apply _

def exteriorLongitude : FundamentalGroup ↥(positiveExterior Q) x :=
  pull (rootAnnularPath h41 G pin x a)
    (loopClass ((annularLongitudeLoop h41 G pin a).map (annulusIntoFace h41 G pin a).continuous))

variable (p : OutsidePoint Q) (hp : (outsideRoofPoint Q p).val ∈ outside h41 G pin)
local notation "x₀" => survivingOutsideFace h41 G pin p hp

/-- The principal comparison retains the actual original longitude, at the
same base and with the old radial slide and conjugating loop. -/
theorem facePi1_longitude_word (k : Kinks Q) :
    let e := annularEndpoint_eq_longitudeAnchor h41 G pin a
    let d := commonPresentation Q k p (annularDifference k h41 G pin p hp a)
    commonPresentation Q k p (facePi1 h41 G pin p hp (exteriorLongitude h41 G pin x₀ a)) =
      d⁻¹ * B7Based.roofBasedPresentation Q k
        (pull (falseMarkToJoint k h41 G pin a)
          (loopClass ((B7RoofCover.rootMarkedLongitudeLoop D a).cast e e))) * d := by
  dsimp only
  let longitudePath := (annularLongitudeLoop h41 G pin a).map (annulusIntoFace h41 G pin a).continuous
  let q := rootAnnularPath h41 G pin x₀ a
  have h : facePi1 h41 G pin p hp (exteriorLongitude h41 G pin x₀ a) =
      pull (oldExteriorLeg h41 G pin p hp a) (loopClass (longitudePath.map (faceInclusion Q).continuous)) :=
    (DFunLike.congr_fun (mapOfEq_same (faceInclusion Q) x₀ _) (pull q (loopClass longitudePath))).trans
      (pull_map q (faceInclusion Q) (loopClass longitudePath))
  rw [h]
  have hl : longitudePath.map (faceInclusion Q).continuous =
      (annularLongitudeLoop h41 G pin a).map (annularEntry h41 G pin a).continuous := by
    apply Path.ext
    rfl
  rw [hl]
  exact old_annular_longitude_word h41 G pin a k p hp

end Poincare4D.B7InitialPrincipal
