import ActualWhiteheadMeridianDetector

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualDesignDatum
open Set Real Topology
open scoped unitInterval

local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

/-- Fix the actual positive-imaginary detector basepoint and traverse the
original transverse image circle once in increasing phase. -/
def meridianRealPhase (t : unitInterval) : ℝ := π / 2 + 2 * π * (t : ℝ)

def meridianPhase (t : unitInterval) : Real.Angle := (meridianRealPhase t : Real.Angle)

theorem continuous_meridianRealPhase : Continuous meridianRealPhase :=
  continuous_const.add (continuous_const.mul continuous_subtype_val)

theorem continuous_meridianPhase : Continuous meridianPhase :=
  Real.Angle.continuous_coe.comp continuous_meridianRealPhase

theorem meridianPhase_endpoints : meridianPhase 1 = meridianPhase 0 := by
  have h : meridianRealPhase 1 = meridianRealPhase 0 + 2 * π := by
    simp [meridianRealPhase]
  unfold meridianPhase
  rw [h,Real.Angle.coe_add,Real.Angle.coe_two_pi,add_zero]

/-- Closed lift of the actual radius-two source meridian. -/
def ownLiftedMeridianLoop (b : Bool) :
    Path (meridianLift b (meridianPhase 0)) (meridianLift b (meridianPhase 0)) where
  toFun t := meridianLift b (meridianPhase t)
  continuous_toFun := (continuous_meridianLift b).comp continuous_meridianPhase
  source' := rfl
  target' := by rw [meridianPhase_endpoints]

def prototypeExteriorMeridianLoop (b : Bool) :
    Path (markedExteriorMeridian b (meridianPhase 0)) (markedExteriorMeridian b (meridianPhase 0)) where
  toFun t := markedExteriorMeridian b (meridianPhase t)
  continuous_toFun := (continuous_markedExteriorMeridian b).comp continuous_meridianPhase
  source' := rfl
  target' := by rw [meridianPhase_endpoints]

theorem ownLiftedMeridianLoop_projects (b : Bool) (t : unitInterval) :
    projectLift (ownLiftedMeridianLoop b t).val =
      ActualDesignOpenCharts.toPair (prototypeExteriorMeridianLoop b t).val :=
  meridianLift_projects_to_exterior b (meridianPhase t)

/-- Horizontally remove the quadratic term while keeping the imaginary
coordinate and the positive-imaginary physical detector basepoint fixed. -/
def meridianRawHomotopy (p : unitInterval × unitInterval) : ℂ :=
  let u := meridianPhase p.2
  ((meridianRadius * u.cos * (1 + (1 - (p.1 : ℝ)) * (1 + meridianRadius * u.cos)) : ℝ) : ℂ) +
    ((meridianRadius * u.sin : ℝ) : ℂ) * Complex.I

private theorem continuous_meridianRawHomotopy : Continuous meridianRawHomotopy := by
  change Continuous (fun p : unitInterval × unitInterval =>
    ((meridianRadius * (meridianPhase p.2).cos * (1 + (1 - (p.1 : ℝ)) *
      (1 + meridianRadius * (meridianPhase p.2).cos)) : ℝ) : ℂ) +
      ((meridianRadius * (meridianPhase p.2).sin : ℝ) : ℂ) * Complex.I)
  have hc : Continuous (fun p : unitInterval × unitInterval => meridianRadius * (meridianPhase p.2).cos) :=
    continuous_const.mul (Real.Angle.continuous_cos.comp (continuous_meridianPhase.comp continuous_snd))
  have hs : Continuous (fun p : unitInterval × unitInterval => meridianRadius * (meridianPhase p.2).sin) :=
    continuous_const.mul (Real.Angle.continuous_sin.comp (continuous_meridianPhase.comp continuous_snd))
  have ht : Continuous (fun p : unitInterval × unitInterval => (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  exact (Complex.continuous_ofReal.comp (hc.mul
    (continuous_const.add ((continuous_const.sub ht).mul (continuous_const.add hc))))).add
    ((Complex.continuous_ofReal.comp hs).mul continuous_const)

theorem meridianRawHomotopy_nonzero (p : unitInterval × unitInterval) :
    meridianRawHomotopy p ≠ 0 := by
  intro h
  let u := meridianPhase p.2
  let c := meridianRadius
  have hc : 0 < c := meridianRadius_bounds.1
  have hcos : -1 ≤ u.cos := by
    rw [← Real.Angle.cos_toReal]
    exact (abs_le.mp (Real.abs_cos_le_one _)).1
  have hbound : 0 < 1 + c * u.cos := by
    have ht := mul_le_mul_of_nonneg_left hcos hc.le
    nlinarith [meridianRadius_bounds.2]
  have hfactor : 0 < 1 + (1 - (p.1 : ℝ)) * (1 + c * u.cos) := by
    have hh : (0 : ℝ) ≤ 1 - (p.1 : ℝ) := sub_nonneg.mpr p.1.property.2
    linarith [mul_nonneg hh hbound.le]
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [meridianRawHomotopy,Complex.add_re,Complex.add_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
    mul_zero,mul_one,sub_zero,add_zero,zero_add,Complex.zero_re,Complex.zero_im] at hre him
  have hR : u.cos = 0 := by
    change c * u.cos * (1 + (1 - (p.1 : ℝ)) * (1 + c * u.cos)) = 0 at hre
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hre).resolve_right hfactor.ne')).resolve_left hc.ne'
  have hI : u.sin = 0 := by
    change c * u.sin = 0 at him
    exact (mul_eq_zero.mp him).resolve_left hc.ne'
  have hh := Real.sin_sq_add_cos_sq u.toReal
  rw [Real.Angle.sin_toReal,Real.Angle.cos_toReal,hI,hR] at hh
  norm_num at hh

theorem meridianRawHomotopy_zero (t : unitInterval) :
    meridianRawHomotopy (0,t) = meridianRaw (meridianPhase t) := by
  unfold meridianRawHomotopy meridianRaw
  push_cast
  simp only [sub_zero,one_mul]
  ring

theorem meridianRawHomotopy_one (t : unitInterval) :
    meridianRawHomotopy (1,t) = (meridianRadius : ℂ) * ((meridianPhase t).toCircle : ℂ) := by
  unfold meridianRawHomotopy
  rw [Real.Angle.coe_toCircle]
  push_cast
  simp only [sub_self,zero_mul,add_zero,mul_one]
  ring

theorem meridianRawHomotopy_fixed (s : unitInterval) :
    meridianRawHomotopy (s,0) = meridianRawHomotopy (0,0) := by
  have h0 : meridianPhase 0 = ((π / 2 : ℝ) : Real.Angle) := by simp [meridianPhase,meridianRealPhase]
  simp [meridianRawHomotopy,h0,Real.Angle.sin_coe,Real.Angle.cos_coe]

def meridianDecor (b : Bool) (u : Real.Angle) : Real.Angle := if b then -u else u

theorem continuous_meridianDecor (b : Bool) : Continuous (meridianDecor b) := by
  cases b
  · exact continuous_id
  · exact continuous_neg

def meridianPhaseHomotopy (b : Bool) : C(unitInterval × unitInterval,Real.Angle) :=
  ⟨fun p => meridianDecor b (Complex.arg (meridianRawHomotopy p) : Real.Angle),by
    apply (continuous_meridianDecor b).comp
    exact continuous_iff_continuousAt.mpr fun p =>
      (Complex.continuousAt_arg_coe_angle (meridianRawHomotopy_nonzero p)).comp
        continuous_meridianRawHomotopy.continuousAt⟩

def ownMeridianDetectorValue (b : Bool) (t : unitInterval) : Real.Angle :=
  signedAngleDetector b (ownLiftedMeridianLoop b t)

theorem meridianPhaseHomotopy_zero (b : Bool) (t : unitInterval) :
    meridianPhaseHomotopy b (0,t) = ownMeridianDetectorValue b t := by
  change meridianDecor b (Complex.arg (meridianRawHomotopy (0,t)) : Real.Angle) =
    signedAngleDetector b (meridianLift b (meridianPhase t))
  rw [meridianRawHomotopy_zero,meridianDetector_arg]
  rfl

theorem meridianPhaseHomotopy_one (b : Bool) (t : unitInterval) :
    meridianPhaseHomotopy b (1,t) = meridianDecor b (meridianPhase t) := by
  change meridianDecor b (Complex.arg (meridianRawHomotopy (1,t)) : Real.Angle) = _
  rw [meridianRawHomotopy_one,Complex.arg_real_mul _ meridianRadius_bounds.1,Real.Angle.arg_toCircle]

theorem meridianPhaseHomotopy_endpoints (b : Bool) (s : unitInterval) :
    meridianPhaseHomotopy b (s,1) = meridianPhaseHomotopy b (s,0) := by
  change meridianDecor b (Complex.arg (meridianRawHomotopy (s,1)) : Real.Angle) =
    meridianDecor b (Complex.arg (meridianRawHomotopy (s,0)) : Real.Angle)
  simp only [meridianRawHomotopy,meridianPhase_endpoints]

theorem meridianPhaseHomotopy_fixed (b : Bool) (s : unitInterval) :
    meridianPhaseHomotopy b (s,0) = ownMeridianDetectorValue b 0 := by
  rw [← meridianPhaseHomotopy_zero b 0]
  change meridianDecor b (Complex.arg (meridianRawHomotopy (s,0)) : Real.Angle) = _
  rw [meridianRawHomotopy_fixed]
  rfl

def ownMeridianDetectorLoop (b : Bool) :
    Path (ownMeridianDetectorValue b 0) (ownMeridianDetectorValue b 0) where
  toFun := ownMeridianDetectorValue b
  continuous_toFun := by
    rw [show ownMeridianDetectorValue b = fun t => meridianPhaseHomotopy b (0,t) from
      funext (fun t => (meridianPhaseHomotopy_zero b t).symm)]
    exact (meridianPhaseHomotopy b).continuous.comp (continuous_const.prodMk continuous_id)
  source' := rfl
  target' := by rw [← meridianPhaseHomotopy_zero,meridianPhaseHomotopy_endpoints,meridianPhaseHomotopy_zero]

private theorem detector_base_eq (b : Bool) :
    meridianDecor b (meridianPhase 0) = ownMeridianDetectorValue b 0 :=
  (meridianPhaseHomotopy_one b 0).symm.trans (meridianPhaseHomotopy_fixed b 1)

def ownMeridianLinearLoop (b : Bool) :
    Path (ownMeridianDetectorValue b 0) (ownMeridianDetectorValue b 0) where
  toFun t := meridianDecor b (meridianPhase t)
  continuous_toFun := (continuous_meridianDecor b).comp continuous_meridianPhase
  source' := detector_base_eq b
  target' := by rw [meridianPhase_endpoints,detector_base_eq]

/-- An actual based homotopy of the detector to the linear phase loop. -/
def ownMeridianDetector_basedHomotopy (b : Bool) :
    (ownMeridianDetectorLoop b).Homotopy (ownMeridianLinearLoop b) where
  toContinuousMap := meridianPhaseHomotopy b
  map_zero_left := meridianPhaseHomotopy_zero b
  map_one_left := meridianPhaseHomotopy_one b
  prop' := by
    intro s t ht
    rcases ht with ht | ht
    · subst t
      exact meridianPhaseHomotopy_fixed b s
    · have he : t = 1 := ht
      subst t
      exact (meridianPhaseHomotopy_endpoints b s).trans
        ((meridianPhaseHomotopy_fixed b s).trans (ownMeridianDetectorLoop b).target.symm)

private theorem meridian_linear_winding (b : Bool) :
    AddCircle.windingNumber (FundamentalGroup.fromPath ⟦ownMeridianLinearLoop b⟧) =
      if b then -1 else 1 := by
  let f : C(unitInterval, ℝ) := ⟨fun t => if b then -meridianRealPhase t else meridianRealPhase t,by
    cases b
    · exact continuous_meridianRealPhase
    · exact continuous_meridianRealPhase.neg⟩
  have hf : ((↑) : ℝ → Real.Angle) ∘ f = ownMeridianLinearLoop b := by
    funext t
    cases b
    · rfl
    · change ((-meridianRealPhase t : ℝ) : Real.Angle) = -(meridianRealPhase t : Real.Angle)
      rw [Real.Angle.coe_neg]
  have hδ : meridianRealPhase 1 - meridianRealPhase 0 = 2 * π := by
    simp [meridianRealPhase]
  have hne : (2 * π : ℝ) ≠ 0 := by positivity
  apply Int.cast_injective (α := ℝ)
  refine (AddCircle.windingNumber_eq_div (ownMeridianLinearLoop b) f hf).trans ?_
  cases b
  · change (meridianRealPhase 1 - meridianRealPhase 0) / (2 * π) = ((1 : ℤ) : ℝ)
    rw [hδ,div_self hne]
    norm_num
  · change (-meridianRealPhase 1 - -meridianRealPhase 0) / (2 * π) = ((-1 : ℤ) : ℝ)
    rw [show -meridianRealPhase 1 - -meridianRealPhase 0 =
      -(meridianRealPhase 1 - meridianRealPhase 0) by ring,hδ,neg_div,div_self hne]
    norm_num

/-- The original unmirrored own meridian has winding +1 and its mirror
has winding −1, for the same original transverse phase orientation. -/
theorem ownMeridianDetector_winding (b : Bool) :
    AddCircle.windingNumber (FundamentalGroup.fromPath ⟦ownMeridianDetectorLoop b⟧) =
      if b then -1 else 1 := by
  have he : Path.Homotopic.Quotient.mk (ownMeridianDetectorLoop b) =
      Path.Homotopic.Quotient.mk (ownMeridianLinearLoop b) :=
    Path.Homotopic.Quotient.eq.mpr ⟨ownMeridianDetector_basedHomotopy b⟩
  exact (congrArg (fun x => AddCircle.windingNumber (FundamentalGroup.fromPath x)) he).trans
    (meridian_linear_winding b)

end Poincare4D.ActualDesignDatum
