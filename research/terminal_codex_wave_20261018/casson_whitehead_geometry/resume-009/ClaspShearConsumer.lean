import ClaspShearAmbient

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace Poincare4D.ClaspBandShear
open Set Metric Topology ContinuousMap
open IndependentSignedClasp ClaspRelativeCut DifferentialGeometry.Topology
open StandardCapAttachment

def domeBody (w : Dome) : RBody :=
  ⟨(StandardKirbyReference.height w,w),by
    have hh := domePoint_height (by norm_num : (0:ℝ)<1/2) w.property
    have hu : (w:ℂ)∈ball (0:ℂ) 1 := by
      rw [mem_ball_zero_iff]
      have hw:=w.property
      change (1/2:ℝ)^2+‖(w:ℂ)‖^2<1 at hw
      nlinarith [norm_nonneg (w:ℂ)]
    refine ⟨hh.le,?_⟩
    change StandardKirbyReference.height (w:ℂ)^2+‖(w:ℂ)‖^2≤1
    rw [StandardKirbyReference.height_sq hu]
    linarith⟩

theorem radialBodyBall_domeBody (w : Dome) :
    StandardDottedComplement.radialBodyBall (by norm_num : (0:ℝ)<1/2) (by norm_num) (domeBody w)=
      ⟨domeSphere (by norm_num : (0:ℝ)<1/2) (by norm_num) w,
        sphere_subset_closedBall (domeSphere (by norm_num : (0:ℝ)<1/2) (by norm_num) w).property⟩ := by
  apply Subtype.ext
  rfl

/-- Literal action on the entire spherical dome, independent of any chosen
interior cap coordinates. -/
theorem bodyMap_domeBody (b : Bool) (t : unitInterval) (w : Dome) :
    bodyMap b t (domeBody w)=domeBody (domePlane b t w) := by
  let R := StandardDottedComplement.radialBodyBall (by norm_num : (0:ℝ)<1/2) (by norm_num)
  apply R.injective
  change R (R.symm (closedBallHomeomorphExtension (sphereMap b t) (R (domeBody w))))=_
  rw [R.apply_symm_apply]
  change closedBallHomeomorphExtension (sphereMap b t)
    (StandardDottedComplement.radialBodyBall (by norm_num : (0:ℝ)<1/2) (by norm_num) (domeBody w))=
      StandardDottedComplement.radialBodyBall (by norm_num : (0:ℝ)<1/2) (by norm_num) (domeBody (domePlane b t w))
  rw [radialBodyBall_domeBody,closedBallHomeomorphExtension_apply_sphere,
    radialBodyBall_domeBody,sphereMap_dome]

def actualDome (b : Bool) (p : Torus) : Dome :=
  ⟨tubeNormal b (orientedParameters p),by
    apply supportDisk_dome
    change tubeNormal b (orientedParameters p)∈closedBall (1/2:ℂ) (1/3)
    rw [mem_closedBall,dist_eq_norm]
    have hz:=actual_normal_bounds b p
    have hf:=frame_norm_le_of_bounds _ hz.1 (hz.2.trans (by norm_num))
    rw [frame_norm] at hf
    linarith⟩

def flatDome (b side : Bool) (p : Band side) : Dome :=
  ⟨flatNormal b side p,by
    rw [←plane_actual_band b side p]
    exact supported_preserves_dome _ (plane_support b (bandTime side p)).1 (actualDome b (bandParameters side p)).property⟩

theorem targetBand_body (b side : Bool) (p : Band side) :
    (targetBand b side p).2=domeBody (actualDome b (bandParameters side p)) := by
  apply Subtype.ext
  change ((StandardDottedComplement.coordinates (by norm_num : (0:ℝ)<1/2))
    (orientedTube b (bandParameters side p))).2.val=_
  rw [StandardDottedComplement.coordinates_radial]
  change (‖(tubeValue b (orientedParameters (bandParameters side p))).1‖,
    (tubeValue b (orientedParameters (bandParameters side p))).2)=_
  unfold tubeValue
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,Circle.norm_coe,mul_one,
    abs_of_pos (StandardKirbyReference.height_pos (tubeNormal_mem_unit_ball b _))]
  rfl

/-- Explicit intermediate band, not a redefinition of the frozen target. -/
def straightBand (b side : Bool) (p : Band side) : StandardSliceCut.CutSpace (1/2) :=
  (bandTime side p,domeBody (flatDome b side p))

/-- The actual ambient cut-ball homeomorphism carries EVERY frozen band point
to its explicit straightened formula, retaining the complete normal disk. -/
theorem cutHomeomorph_targetBand (b side : Bool) (p : Band side) :
    cutHomeomorph b (targetBand b side p)=straightBand b side p := by
  apply Prod.ext
  · rfl
  · change bodyMap b (bandTime side p) (targetBand b side p).2=_
    rw [targetBand_body,bodyMap_domeBody]
    apply congrArg domeBody
    apply Subtype.ext
    exact plane_actual_band b side p

theorem cutHomeomorph_targetBand_inverse (b side : Bool) (p : Band side) :
    (cutHomeomorph b).symm (straightBand b side p)=targetBand b side p := by
  rw [←cutHomeomorph_targetBand,Homeomorph.symm_apply_apply]

def generatorDome (b : Bool)
    (w : ReferenceCancellation.NormalDisk (FiniteSingleCancellation.tubeRadius (oneSign b))) : Dome :=
  ⟨w,by
    have hw:=mem_closedBall_zero_iff.mp w.property
    have hr:FiniteSingleCancellation.tubeRadius (oneSign b)<1/8 :=
      (FiniteSingleCancellation.tubeRadius_le (oneSign b)).trans_lt (SingleKinkCancellation.radius_lt_eighth b)
    change (1/2:ℝ)^2+‖(w:ℂ)‖^2<1
    nlinarith [norm_nonneg (w:ℂ)]⟩

theorem plane_generator_fixed (b : Bool) (t : unitInterval)
    (w : ReferenceCancellation.NormalDisk (FiniteSingleCancellation.tubeRadius (oneSign b))) :
    plane b t (w:ℂ)=(w:ℂ) := by
  apply plane_fixed
  have hw:=mem_closedBall_zero_iff.mp w.property
  have hr:FiniteSingleCancellation.tubeRadius (oneSign b)<1/8 :=
    (FiniteSingleCancellation.tubeRadius_le (oneSign b)).trans_lt (SingleKinkCancellation.radius_lt_eighth b)
  have hn:=norm_sub_le (w:ℂ) ((w:ℂ)-1/2)
  have he:(w:ℂ)-((w:ℂ)-1/2)=1/2 := by ring
  rw [he] at hn
  norm_num at hn
  linarith

def actualGeneratorLift (b : Bool) :=
  StandardSliceCut.tubeLift (by norm_num : (0:ℝ)<1/2)
    (FiniteSingleCancellation.tubeRadius_pos (oneSign b))
    ((FiniteSingleCancellation.tubeRadius_le (oneSign b)).trans_lt (SingleKinkCancellation.radius_lt_one b))
    (SingleKinkCancellation.restricted_reference_margin b
      (FiniteSingleCancellation.tubeRadius_pos (oneSign b))
      (FiniteSingleCancellation.tubeRadius_le (oneSign b))).le

/-- The entire ACTUAL finite-radius generator cylinder is fixed pointwise.
This includes both attached disks and every transverse rim point. -/
theorem cutHomeomorph_generator (b : Bool)
    (p : unitInterval × ReferenceCancellation.NormalDisk (FiniteSingleCancellation.tubeRadius (oneSign b))) :
    cutHomeomorph b (actualGeneratorLift b p)=actualGeneratorLift b p := by
  apply Prod.ext
  · rfl
  · have hp : (actualGeneratorLift b p).2=domeBody (generatorDome b p.2) := by
      apply Subtype.ext
      exact StandardSliceCut.tubeBody_value _ _ _ _ p.2
    change bodyMap b p.1 (actualGeneratorLift b p).2=(actualGeneratorLift b p).2
    rw [hp,bodyMap_domeBody]
    apply congrArg domeBody
    apply Subtype.ext
    exact plane_generator_fixed b p.1 p.2

theorem cutHomeomorph_generator_inverse (b : Bool)
    (p : unitInterval × ReferenceCancellation.NormalDisk (FiniteSingleCancellation.tubeRadius (oneSign b))) :
    (cutHomeomorph b).symm (actualGeneratorLift b p)=actualGeneratorLift b p := by
  apply (cutHomeomorph b).injective
  rw [Homeomorph.apply_symm_apply,cutHomeomorph_generator]

end Poincare4D.ClaspBandShear
