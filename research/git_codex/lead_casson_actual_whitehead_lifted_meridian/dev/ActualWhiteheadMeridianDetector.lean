import ActualWhiteheadMeridianSlice

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualDesignDatum
open Set Metric Real Topology
open BingShrinking.Whitehead
open ActualSignedRamifiedDesignBridge (Parameters signedTubeParam₀)
open ActualBoundaryPsi (continuous_signedTubeParam₀ continuous_toCircle_coe)
open ActualDesignOpenCharts (toPair)

local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

/-- Choose the source normal direction by the exact old framing.
The displayed phase is in the original transverse image coordinates. -/
def meridianMarkedParam (u : Real.Angle) : Parameters :=
  (locθ₀,⟨(2 : ℂ) * (((u - (locθ₀ + locθ₀)).toCircle : Circle) : ℂ),by
    apply mem_closedBall_zero_iff.mpr
    rw [norm_mul,Circle.norm_coe,mul_one]
    norm_num⟩)

theorem continuous_meridianMarkedParam : Continuous meridianMarkedParam :=
  continuous_const.prodMk (((continuous_toCircle_coe.comp
    (continuous_id.sub continuous_const)).const_mul _).subtype_mk _)

theorem meridianMarkedParam_norm (u : Real.Angle) : ‖((meridianMarkedParam u).2 : ℂ)‖ = 2 := by
  change ‖(2 : ℂ) * (((u - (locθ₀ + locθ₀)).toCircle : Circle) : ℂ)‖ = 2
  rw [norm_mul,Circle.norm_coe,mul_one]
  norm_num

private theorem marked_phase_read (u : Real.Angle) :
    ((locθ₀.toCircle : ℂ) ^ 2) * ((meridianMarkedParam u).2 : ℂ) = (2 : ℂ) * (u.toCircle : ℂ) := by
  have h : (locθ₀ + locθ₀) + (u - (locθ₀ + locθ₀)) = u := by abel
  have he := congrArg (fun x : Real.Angle => ((x.toCircle : Circle) : ℂ)) h
  simp only [Real.Angle.toCircle_add,Circle.coe_mul] at he
  change ((locθ₀.toCircle : ℂ) ^ 2) * ((2 : ℂ) * ((u - (locθ₀ + locθ₀)).toCircle : ℂ)) =
    (2 : ℂ) * (u.toCircle : ℂ)
  rw [← he]
  ring

/-- The lifted meridian uses the old, not the adjacent, component and
avoids the fixed own core on the literal normal-radius boundary. -/
def meridianLift (b : Bool) (u : Real.Angle) : SignedLiftComplement b :=
  ⟨oldTubeLift b (meridianMarkedParam u),oldTubeLift_avoids_ownCore b _
    (fun h => by have hs := meridianMarkedParam_norm u; rw [h,norm_zero] at hs; norm_num at hs)⟩

theorem continuous_meridianLift (b : Bool) : Continuous (meridianLift b) :=
  ((oldTubeLift b).continuous.comp continuous_meridianMarkedParam).subtype_mk _

theorem meridianLift_slice (b : Bool) (u : Real.Angle) :
    (meridianLift b u).val =
      mirrorLift b (mI,lq + (wtr : ℂ) * ((2 : ℂ) * (u.toCircle : ℂ))) := by
  change oldTubeLift b (locθ₀,(meridianMarkedParam u).2) = _
  rw [oldTubeLift_loc,marked_phase_read]

/-- The same closed meridian in the literal exterior of the signed prototype. -/
def markedExteriorMeridian (b : Bool) (u : Real.Angle) : prototypeExterior b :=
  ⟨signedTubeParam₀ b (meridianMarkedParam u),
    signedTube_mark_mem_exterior b _ (meridianMarkedParam_norm u)⟩

theorem continuous_markedExteriorMeridian (b : Bool) : Continuous (markedExteriorMeridian b) :=
  ((continuous_signedTubeParam₀ b).comp continuous_meridianMarkedParam).subtype_mk _

theorem meridianLift_projects_to_exterior (b : Bool) (u : Real.Angle) :
    projectLift (meridianLift b u).val = toPair (markedExteriorMeridian b u).val :=
  oldTubeLift_project b _

def meridianRadius : ℝ := 8 * wtr

theorem meridianRadius_bounds : 0 < meridianRadius ∧ meridianRadius < 1 := by
  norm_num [meridianRadius,wtr]

private theorem capsuleExcess_loc : capsuleExcess mI = 0 := by
  have h1 : spanA - mI ≤ 0 := by unfold spanA mI; linarith [pi_gt']
  have h2 : mI - spanB ≤ 0 := by unfold spanB mI; linarith [pi_gt']
  rw [capsuleExcess,max_eq_left (max_le h1 h2)]

private theorem coordinate_meridian (u : Real.Angle) :
    straightenedLiftCoordinate (mI,lq + (wtr : ℂ) * ((2 : ℂ) * (u.toCircle : ℂ))) =
      1 + (meridianRadius : ℂ) * (u.toCircle : ℂ) := by
  change (lq + (wtr : ℂ) * ((2 : ℂ) * (u.toCircle : ℂ))) / WI mI = _
  rw [WI_loc]
  norm_num [lq,meridianRadius,wtr]; ring

/-- The raw detector on the literal old lifted meridian, in the same
physical frame. Its imaginary semiaxis is the positive number (c). -/
def meridianRaw (u : Real.Angle) : ℂ :=
  ((((1 + meridianRadius * u.cos) ^ 2 - 1 : ℝ)) : ℂ) +
    ((meridianRadius * u.sin : ℝ) : ℂ) * Complex.I

theorem liftDetector_meridianRaw (u : Real.Angle) :
    liftDetector (mI,lq + (wtr : ℂ) * ((2 : ℂ) * (u.toCircle : ℂ))) = meridianRaw u := by
  rw [liftDetector,coordinate_meridian]
  have hre : ((1 : ℂ) + (meridianRadius : ℂ) * (u.toCircle : ℂ)).re =
      1 + meridianRadius * u.cos := by
    rw [Complex.add_re,Complex.re_ofReal_mul,Real.Angle.coe_toCircle]
    simp [Complex.mul_re]
  have him : ((1 : ℂ) + (meridianRadius : ℂ) * (u.toCircle : ℂ)).im =
      meridianRadius * u.sin := by
    rw [Complex.add_im,Complex.im_ofReal_mul,Real.Angle.coe_toCircle]
    simp [Complex.mul_im]
  rw [hre,him]
  change (((capsuleGauge (mI,1 + meridianRadius * u.cos) - 1 : ℝ) : ℂ) + _) = _
  simp [capsuleGauge,capsuleExcess_loc,meridianRaw]

private theorem angle_normalizedLift_arg (x : ↥((liftedSpan '' spanEdge)ᶜ)) :
    AddCircle.homeomorphCircle'.symm (normalizedLiftDetector x) =
      (Complex.arg (liftDetector x.val) : Real.Angle) := by
  apply AddCircle.homeomorphCircle'.injective
  rw [Homeomorph.apply_symm_apply,AddCircle.homeomorphCircle'_apply]
  apply Subtype.ext
  change liftDetector x.val / (‖liftDetector x.val‖ : ℂ) =
    (((Complex.arg (liftDetector x.val) : Real.Angle).toCircle : Circle) : ℂ)
  rw [Real.Angle.toCircle_coe,Circle.coe_exp]
  have hn : liftDetector x.val ≠ 0 :=
    fun h => x.property ((liftDetector_zero_iff _).mp h)
  apply (div_eq_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hn))).mpr
  rw [mul_comm]
  exact (Complex.norm_mul_exp_arg_mul_I (liftDetector x.val)).symm

/-- The exact signed angular detector on this meridian. Reflection
conjugates the detector phase, preserving the same source meridian. -/
theorem meridianDetector_arg (b : Bool) (u : Real.Angle) :
    signedAngleDetector b (meridianLift b u) =
      if b then -(Complex.arg (meridianRaw u) : Real.Angle)
      else (Complex.arg (meridianRaw u) : Real.Angle) := by
  have he (x : SignedLiftComplement b) :
      signedAngleDetector b x =
        if b then -(Complex.arg (liftDetector ((mirrorLift b).symm x.val)) : Real.Angle)
        else (Complex.arg (liftDetector ((mirrorLift b).symm x.val)) : Real.Angle) := by
    unfold signedAngleDetector
    rw [angle_normalizedLift_arg]
    rfl
  rw [he,meridianLift_slice,Homeomorph.symm_apply_apply,liftDetector_meridianRaw]

end Poincare4D.ActualDesignDatum
