import B7SharedOutsideWhiskers
import B7AnnularRoofComparison

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Topology unitInterval
open scoped ContinuousMap
namespace Poincare4D.B7Shared

open B7AnnularAccess B7RestrictedRoof B7PositiveRoot B7PositiveFaceCover B7Based
open B7Roof (positiveFace roof sign)
open B7RoofCover (patchStageCoordinates closedPatch_subset_face seam)
open B7WholeExterior (positiveExterior)
open DifferentialGeometry.Topology (loopCircle)
open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3 (GeometricTower)
open Thm51Rows34.R2 (BlockPin)
open Row4Design (theorem41Strong)

variable {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3)
  (pin : BlockPin G)

theorem sharedPoint_eq_oldOutside (p : OutsidePoint Q) :
    sharedPoint Q p = outsideRoofPoint Q p := rfl

def includeFace (Q : LevelTree) : C(spaceX Q,↥(roof Q)) :=
  ContinuousMap.inclusion (fun _ h => Or.inl h)

def exteriorIntoFace (Q : LevelTree) : C(↥(positiveExterior Q),spaceX Q) :=
  ContinuousMap.inclusion (fun _ h => h.1)

def annularEntry (a : PortIndex Q 0) : C(↥(annulus h41 G pin a),spaceX Q) :=
  (exteriorIntoFace Q).comp (annulusIntoFace h41 G pin a)

theorem oldRadialTrack_in_face (a : PortIndex Q 0) (p : I × ↥(annulus h41 G pin a)) :
    (oldRadialTrack G pin h41 a p).val ∈ positiveFace Q := by
  apply closedPatch_subset_face (radii h41 G pin) a
  exact (patchStageCoordinates (radii h41 G pin) a _).property

def radialFaceTrack (a : PortIndex Q 0) : C(I × ↥(annulus h41 G pin a),spaceX Q) :=
  ⟨fun p => ⟨(oldRadialTrack G pin h41 a p).val, oldRadialTrack_in_face h41 G pin a p⟩,
   (continuous_subtype_val.comp (oldRadialTrack G pin h41 a).continuous).subtype_mk _⟩

def annularEndpoint (a : PortIndex Q 0) : C(↥(annulus h41 G pin a),spaceX Q) :=
  (radialFaceTrack h41 G pin a).comp ⟨fun x => (1,x),continuous_const.prodMk continuous_id⟩

def annularFaceHomotopy (a : PortIndex Q 0) :
    (annularEntry h41 G pin a).Homotopy (annularEndpoint h41 G pin a) where
  toFun := radialFaceTrack h41 G pin a
  continuous_toFun := (radialFaceTrack h41 G pin a).continuous
  map_zero_left x := Subtype.ext (oldRadialTrack_zero G pin h41 a x)
  map_one_left _ := rfl

theorem radialFaceTrack_coords (a : PortIndex Q 0) (u : I) (r : ℝ)
    (z : B7Parent.NormalDisk ((radii h41 G pin).R a))
    (hz : (patchStageCoordinates (radii h41 G pin) a ((r : loopCircle),z)).val ∈
      annulus h41 G pin a) :
    (radialFaceTrack h41 G pin a
      (u,⟨(patchStageCoordinates (radii h41 G pin) a ((r : loopCircle),z)).val,hz⟩)).val =
      B7Parent.zeroRead ((coverInput G pin).collar a) (r,(1-u.val) • z.val) :=
  oldRadialTrack_coords G pin h41 a u r z hz

def radialFaceSlide (a : PortIndex Q 0) :=
  (annularFaceHomotopy h41 G pin a).evalAt (annularAnchor h41 G pin a)

theorem radialFaceSlide_coords (a : PortIndex Q 0) (u : I) :
    (radialFaceSlide h41 G pin a u).val =
      B7Parent.zeroRead ((coverInput G pin).collar a)
        (0,(1-u.val) • (((3 / 4 : ℝ) * (seam Q a).val.delta : ℝ) : ℂ)) :=
  oldRadial_at_anchor G pin h41 a u

theorem annularEndpoint_joint (a : PortIndex Q 0) :
    includeFace Q (annularEndpoint h41 G pin a (annularAnchor h41 G pin a)) =
      oldJointRoof G pin h41 a := by
  apply Subtype.ext
  change (radialFaceSlide h41 G pin a 1).val = B7UpperAccess.joint Q a
  rw [radialFaceSlide_coords]
  simpa using zeroRead_oldJoint G pin a

variable (p : OutsidePoint Q) (hp : (outsideRoofPoint Q p).val ∈ outside h41 G pin)

def oldExteriorLeg (a : PortIndex Q 0) :
    Path (sharedPoint Q p) (annularEntry h41 G pin a (annularAnchor h41 G pin a)) :=
  (rootAnnularPath h41 G pin (survivingOutsideFace h41 G pin p hp) a).map
    (exteriorIntoFace Q).continuous

theorem oldExteriorLeg_mem (a : PortIndex Q 0) (u : I) :
    (oldExteriorLeg h41 G pin p hp a u).val ∈ positiveExterior Q :=
  (rootAnnularPath h41 G pin (survivingOutsideFace h41 G pin p hp) a u).property

def oldFaceWhisker (a : PortIndex Q 0) :
    Path (sharedPoint Q p) (annularEndpoint h41 G pin a (annularAnchor h41 G pin a)) :=
  (oldExteriorLeg h41 G pin p hp a).trans (radialFaceSlide h41 G pin a)

theorem oldFaceWhisker_is_old (a : PortIndex Q 0) :
    ((oldFaceWhisker h41 G pin p hp a).map (includeFace Q).continuous).cast rfl
      (annularEndpoint_joint h41 G pin a).symm =
    oldRootWhiskerViaAnnulus h41 G pin (survivingOutsideFace h41 G pin p hp) a := by
  apply Path.ext
  funext t
  apply Subtype.ext
  change ((oldExteriorLeg h41 G pin p hp a).trans (radialFaceSlide h41 G pin a) t).val =
    ((((rootAnnularPath h41 G pin (survivingOutsideFace h41 G pin p hp) a).map
      (faceToOldRoof Q).continuous).trans (oldAnnularSlide G pin h41 a)) t).val
  rw [Path.trans_apply,Path.trans_apply]
  split_ifs <;> rfl

theorem annularLoop_slide (a : PortIndex Q 0)
    (l : Path (annularAnchor h41 G pin a) (annularAnchor h41 G pin a)) :
    loopClass (l.map (annularEntry h41 G pin a).continuous) =
      pull (radialFaceSlide h41 G pin a)
        (loopClass (l.map (annularEndpoint h41 G pin a).continuous)) :=
  pull_homotopy (annularFaceHomotopy h41 G pin a) l

end Poincare4D.B7Shared
