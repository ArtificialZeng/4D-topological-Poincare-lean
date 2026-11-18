import B7SharedJointComparison

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Metric Topology unitInterval
open scoped ContinuousMap
namespace Poincare4D.B7Shared

open B7AnnularAccess B7RestrictedRoof B7Based
open B7RoofCover
open B7Parent (NormalDisk zeroRead zeroCoord_mem_model parentIn attach parentIn_attach)
open DifferentialGeometry.Topology (loopCircle)
open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3 (GeometricTower)
open Thm51Rows34.R2 (BlockPin)
open Row4Design (theorem41Strong)

variable {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3)
  (pin : BlockPin G) (a : PortIndex Q 0)

local notation "D" => radii h41 G pin

private def annularRadiusValue : ℂ := ↑((3 / 4 : ℝ) * (seam Q a).val.delta)

include pin in
private theorem annularRadius_norm :
    ‖annularRadiusValue a‖ = (3 / 4 : ℝ) * (seam Q a).val.delta := by
  have hd := seam_delta_pos (coverInput G pin) a
  rw [annularRadiusValue,Complex.norm_real,Real.norm_of_nonneg (by positivity)]

private def annularDiskPoint : B7Parent.NormalDisk ((D).R a) := by
  have h := annularRadius_norm G pin a
  have hd := seam_delta_pos (coverInput G pin) a
  exact ⟨annularRadiusValue a,mem_closedBall_zero_iff.mpr
    ((by linarith : ‖annularRadiusValue a‖ ≤ (seam Q a).val.delta).trans ((D).delta_lt a).le)⟩

private theorem annularPoint_mem (θ : loopCircle) :
    (patchStageCoordinates D a (θ,annularDiskPoint h41 G pin a)).val ∈ annulus h41 G pin a := by
  have surj : Function.Surjective ((↑) : ℝ → loopCircle) := QuotientAddGroup.mk_surjective
  obtain ⟨r,rfl⟩ := surj θ
  have hd := seam_delta_pos (coverInput G pin) a
  rw [patchStageCoordinates_eq,annulus_coords]
  refine ⟨(r,annularRadiusValue a),?_,rfl⟩
  change (1 / 2 : ℝ) * (seam Q a).val.delta < ‖annularRadiusValue a‖ ∧ ‖annularRadiusValue a‖ ≤ (seam Q a).val.delta
  rw [annularRadius_norm G pin]
  constructor <;> linarith

/-- The full phase circle at the old annular anchor's fixed normal coordinate. -/
def annularLongitude : C(loopCircle,↥(annulus h41 G pin a)) :=
  ⟨fun θ => ⟨(patchStageCoordinates D a (θ,annularDiskPoint h41 G pin a)).val,
    annularPoint_mem h41 G pin a θ⟩,
    (continuous_subtype_val.comp ((patchStageCoordinates D a).continuous.comp
      (continuous_id.prodMk continuous_const))).subtype_mk _⟩

theorem annularLongitude_zero : annularLongitude h41 G pin a 0 = annularAnchor h41 G pin a := by
  apply Subtype.ext
  have h := patchStageCoordinates_eq D a 0 (annularDiskPoint h41 G pin a)
  exact h

private theorem zeroRead_markedLongitude (r : ℝ) :
    zeroRead ((coverInput G pin).collar a) (r,0) = (rootMarkedLongitude D a (r : loopCircle)).val := by
  have hd := seam_delta_pos (coverInput G pin) a
  have hm := zeroCoord_mem_model ((coverInput G pin).collar a) (t := r) (z := (0 : ℂ))
    (by rw [norm_zero]; exact add_pos hd ((coverInput G pin).collar a).ε_pos)
  obtain ⟨p,hphase,hnormal,he⟩ := ((coverInput G pin).collar a).seam ((r : ℂ),0) hm (Complex.ofReal_im r)
    (by simpa only [norm_zero] using hd.le)
  have hp : p = parentLongitudeParameter a (r : loopCircle) := by
    apply Prod.ext
    · change p.1 = (FiniteOuterCoordinates.circleCoordinate (seam Q a).val.count).symm (r : loopCircle)
      simpa only [Complex.ofReal_re] using hphase
    · apply Subtype.ext
      change p.2.val = (0 : ℂ)
      simpa only [smul_zero] using hnormal
  rw [rootMarkedLongitude_parent,parentIn_attach,← hp]
  exact he

theorem annularLongitude_after_slide (θ : loopCircle) :
    annularEndpoint h41 G pin a (annularLongitude h41 G pin a θ) = rootMarkedLongitude D a θ := by
  have surj : Function.Surjective ((↑) : ℝ → loopCircle) := QuotientAddGroup.mk_surjective
  obtain ⟨r,rfl⟩ := surj θ
  apply Subtype.ext
  change (radialFaceTrack h41 G pin a (1,annularLongitude h41 G pin a (r : loopCircle))).val = _
  rw [show annularLongitude h41 G pin a (r : loopCircle) = ⟨_,annularPoint_mem h41 G pin a _⟩ from rfl,
    radialFaceTrack_coords]
  simpa using zeroRead_markedLongitude h41 G pin a r

def annularLongitudeLoop : Path (annularAnchor h41 G pin a) (annularAnchor h41 G pin a) :=
  (circleGeneratorPath.map (annularLongitude h41 G pin a).continuous).cast
    (annularLongitude_zero h41 G pin a).symm (annularLongitude_zero h41 G pin a).symm

theorem annularEndpoint_eq_longitudeAnchor :
    annularEndpoint h41 G pin a (annularAnchor h41 G pin a) = parentLongitudeAnchor D a := by
  rw [← annularLongitude_zero h41 G pin a,annularLongitude_after_slide,rootMarkedLongitude_zero]

theorem annularLongitudeLoop_after_slide :
    (annularLongitudeLoop h41 G pin a).map (annularEndpoint h41 G pin a).continuous =
      (rootMarkedLongitudeLoop D a).cast
        (annularEndpoint_eq_longitudeAnchor h41 G pin a) (annularEndpoint_eq_longitudeAnchor h41 G pin a) := by
  apply Path.ext
  funext u
  exact annularLongitude_after_slide h41 G pin a (circleGeneratorPath u)

variable (k : Kinks Q) (p : OutsidePoint Q) (hp : (outsideRoofPoint Q p).val ∈ outside h41 G pin)

theorem old_annular_longitude_word :
    let l := annularLongitudeLoop h41 G pin a
    let e := annularEndpoint_eq_longitudeAnchor h41 G pin a
    let d := commonPresentation Q k p (annularDifference k h41 G pin p hp a)
    commonPresentation Q k p
      (pull (oldExteriorLeg h41 G pin p hp a) (loopClass (l.map (annularEntry h41 G pin a).continuous))) =
      d⁻¹ * roofBasedPresentation Q k (pull (falseMarkToJoint k h41 G pin a)
        (loopClass ((rootMarkedLongitudeLoop D a).cast e e))) * d := by
  dsimp only
  rw [← annularLongitudeLoop_after_slide]
  exact old_annular_word k h41 G pin p hp a _

end Poincare4D.B7Shared
