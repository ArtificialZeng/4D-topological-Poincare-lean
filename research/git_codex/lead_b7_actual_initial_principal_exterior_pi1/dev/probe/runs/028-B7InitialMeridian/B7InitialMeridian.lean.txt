import B7InitialPrincipal
import B7PrincipalTubeGroups

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Topology unitInterval
open scoped ContinuousMap
namespace Poincare4D.B7InitialPrincipal

open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3 (GeometricTower)
open Thm51Rows34.R2 (BlockPin)
open Row4Design (theorem41Strong)
open B7Roof (positiveFace)
open B7WholeExterior (positiveExterior)
open B7AnnularAccess (anchorFace rootAnnularPath outsideRoofPoint survivingOutsideFace)
open B7RestrictedRoof (outside coverInput)
open B7Shared (OutsidePoint sharedPoint loopClass pull pull_map phaseTurn)
open B7RoofCover (seam)
open DifferentialGeometry.Topology (loopCircle)

variable {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
variable (a : PortIndex Q 0)

/-- The actual marked meridian has phase zero and a full normal turn at radius 3δ/4. -/
theorem normalMeridian_coords (u : I) :
    (normalMeridian h41 G pin a u).val =
      B7Parent.zeroRead ((coverInput G pin).collar a)
        (0,((3 / 4 : ℝ) * (seam Q a).val.delta) • (phaseTurn (1 : Circle) u).val) := by
  change (exteriorTubeChart h41 G pin a ((0 : loopCircle),
    normalCircleMap G pin a (phaseTurn (1 : Circle) u))).val = _
  exact exteriorTubeChart_coords h41 G pin a 0 _

def annulusToExterior : C(↥(exteriorTube G pin a),↥(positiveExterior Q)) :=
  ContinuousMap.inclusion inter_subset_left

def tubeToOldFace : C(↥(portTube G pin a),↥(positiveFace Q)) :=
  ContinuousMap.inclusion ((portTube_safe h41 G pin a).trans sdiff_subset)

theorem annulusToExterior_anchor :
    annulusToExterior G pin a (tubeAnchor h41 G pin a) = anchorFace h41 G pin a :=
  Subtype.ext (tubeAnchor_original h41 G pin a)

def markedMeridianAt (x : ↥(positiveExterior Q)) : FundamentalGroup ↥(positiveExterior Q) x :=
  pull ((rootAnnularPath h41 G pin x a).cast rfl (annulusToExterior_anchor h41 G pin a))
    (FundamentalGroup.map (annulusToExterior G pin a) (tubeAnchor h41 G pin a)
      (loopClass (normalMeridian h41 G pin a)))

theorem markedMeridian_killed_at_face (x : ↥(positiveExterior Q)) :
    FundamentalGroup.map (faceInclusion Q) x (markedMeridianAt h41 G pin a x) = 1 := by
  let l := loopClass (normalMeridian h41 G pin a)
  let b := tubeAnchor h41 G pin a
  let q := (rootAnnularPath h41 G pin x a).cast rfl (annulusToExterior_anchor h41 G pin a)
  have he : (FundamentalGroup.map (faceInclusion Q) (annulusToExterior G pin a b)).comp
      (FundamentalGroup.map (annulusToExterior G pin a) b) =
      (FundamentalGroup.map (tubeToOldFace h41 G pin a) (intoTube G pin a b)).comp
        (FundamentalGroup.map (intoTube G pin a) b) :=
    (B7Exterior.pi1_map_comp (annulusToExterior G pin a) (faceInclusion Q) b).symm.trans
      (B7Exterior.pi1_map_comp (intoTube G pin a) (tubeToOldFace h41 G pin a) b)
  change FundamentalGroup.map (faceInclusion Q) x
    (pull q (FundamentalGroup.map (annulusToExterior G pin a) b l)) = 1
  rw [pull_map]
  have h := DFunLike.congr_fun he l
  change FundamentalGroup.map (faceInclusion Q) _ (FundamentalGroup.map (annulusToExterior G pin a) b l) =
    FundamentalGroup.map (tubeToOldFace h41 G pin a) _ (FundamentalGroup.map (intoTube G pin a) b l) at h
  rw [h,show FundamentalGroup.map (intoTube G pin a) b l = 1 from
    normalMeridian_killed_in_tube h41 G pin a,map_one,map_one]

variable (p : OutsidePoint Q) (hp : (outsideRoofPoint Q p).val ∈ outside h41 G pin)

theorem markedMeridian_killed_common :
    facePi1 h41 G pin p hp
      (markedMeridianAt h41 G pin a (survivingOutsideFace h41 G pin p hp)) = 1 := by
  unfold facePi1
  rw [B7RestrictedPort.mapOfEq_same]
  exact markedMeridian_killed_at_face h41 G pin a _

/-- A nonidentity marked exterior meridian would obstruct injectivity of
the literal principal comparison at the original common point. -/
theorem principal_not_injective_of_markedMeridian
    (h : markedMeridianAt h41 G pin a (survivingOutsideFace h41 G pin p hp) ≠ 1) :
    ¬ Function.Injective (principalPi1 h41 G pin p hp) := by
  intro hi
  apply h
  apply (principalPi1_injective_iff h41 G pin p hp).1 hi
  rw [markedMeridian_killed_common,map_one]

end Poincare4D.B7InitialPrincipal
