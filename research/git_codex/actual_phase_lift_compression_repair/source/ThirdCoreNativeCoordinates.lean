import ThirdCoreNativeTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualThirdCoreTrack
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ActualIncomingJointCollar

def angularCoordinates (u v : Circle) (x : ℝ × ℝ) : ℂ × ℂ :=
  ((u:ℂ)*phase x.1,(v:ℂ)*phase x.2)

def angularColumns (u v : Circle) : (ℝ × ℝ) →L[ℝ] (ℂ × ℂ) :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ((u:ℂ)*Complex.I)).prod
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ((v:ℂ)*Complex.I))

def normalColumns (u v : Circle) : (ℝ × ℝ) →L[ℝ] (ℂ × ℂ) :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (u:ℂ)).prod
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (v:ℂ))

theorem angularCoordinates_zero (u v : Circle) : angularCoordinates u v 0=((u:ℂ),(v:ℂ)) := by
  simp [angularCoordinates]

theorem markedTrack_crossing (negative : Bool) :
    markedTrack negative (1/8,7/36)=
      (((crossingAngles negative).1:ℂ),((crossingAngles negative).2:ℂ)) := by
  unfold markedTrack
  rw [trackRadii_at_crossing]
  norm_num

theorem angularCoordinates_smooth (u v : Circle) : ContDiff ℝ ∞ (angularCoordinates u v) := by
  exact (contDiff_const.mul (phase_smooth.comp contDiff_fst)).prodMk
    (contDiff_const.mul (phase_smooth.comp contDiff_snd))

theorem markedTrack_smooth (negative : Bool) : ContDiff ℝ ∞ (markedTrack negative) := by
  unfold markedTrack trackRadii
  fun_prop

theorem phase_derivative_general {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : E→ℝ} {p : E} (hb : DifferentiableAt ℝ b p) (v : E) :
    fderiv ℝ (fun x => phase (b x)) p v =
      phase (b p)*((fderiv ℝ b p v : ℂ)*Complex.I) := by
  have h := ((Complex.ofRealCLM.hasFDerivAt.comp p hb.hasFDerivAt).mul_const Complex.I).cexp
  have he := congrArg (fun L : E→L[ℝ]ℂ => L v) h.fderiv
  simpa [phase,Function.comp_def,mul_comm,mul_left_comm,mul_assoc] using he

theorem angularCoordinates_derivative (u v : Circle) :
    fderiv ℝ (angularCoordinates u v) 0=angularColumns u v := by
  have hf : DifferentiableAt ℝ (fun x : ℝ × ℝ => phase x.1) 0 :=
    (phase_smooth.comp contDiff_fst).differentiable (by simp) 0
  have hs : DifferentiableAt ℝ (fun x : ℝ × ℝ => phase x.2) 0 :=
    (phase_smooth.comp contDiff_snd).differentiable (by simp) 0
  unfold angularCoordinates
  rw [(hf.const_mul (u:ℂ)).fderiv_prodMk (hs.const_mul (v:ℂ))]
  apply ContinuousLinearMap.ext
  intro w
  apply Prod.ext
  · change (fderiv ℝ (fun x : ℝ × ℝ => (u:ℂ)*phase x.1) 0) w = _
    rw [(hf.hasFDerivAt.const_mul (u:ℂ)).fderiv]
    have hp := phase_derivative_general (b := fun x : ℝ × ℝ => x.1)
      (p := (0 : ℝ × ℝ)) differentiableAt_fst w
    simpa [angularColumns,Complex.real_smul,fderiv_fst,mul_comm,mul_left_comm,mul_assoc]
      using congrArg (fun z : ℂ => (u:ℂ)*z) hp
  · change (fderiv ℝ (fun x : ℝ × ℝ => (v:ℂ)*phase x.2) 0) w = _
    rw [(hs.hasFDerivAt.const_mul (v:ℂ)).fderiv]
    have hp := phase_derivative_general (b := fun x : ℝ × ℝ => x.2)
      (p := (0 : ℝ × ℝ)) differentiableAt_snd w
    simpa [angularColumns,Complex.real_smul,fderiv_snd,mul_comm,mul_left_comm,mul_assoc]
      using congrArg (fun z : ℂ => (v:ℂ)*z) hp

theorem markedTrack_derivative (negative : Bool) (x : ℝ × ℝ) :
    fderiv ℝ (markedTrack negative) x =
      (normalColumns (crossingAngles negative).1 (crossingAngles negative).2).comp (trackDerivative x) := by
  have h1 := ((trackRadii_hasFDerivAt x).fst.const_add 1).sub_const (7/64:ℝ)
  have h2 := ((trackRadii_hasFDerivAt x).snd.const_add 1).sub_const (3/16:ℝ)
  have h := (h1.smul_const ((crossingAngles negative).1:ℂ)).prodMk
    (h2.smul_const ((crossingAngles negative).2:ℂ))
  change HasFDerivAt (markedTrack negative) _ x at h
  rw [h.fderiv]
  apply ContinuousLinearMap.ext
  intro w
  rfl

theorem angular_normal_kernel (u v : Circle) (a b : ℝ × ℝ)
    (h : angularColumns u v a + normalColumns u v b = 0) : a=0 ∧ b=0 := by
  have hu : (u:ℂ) ≠ 0 := Circle.coe_ne_zero u
  have hv : (v:ℂ) ≠ 0 := Circle.coe_ne_zero v
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  change a.1 • ((u:ℂ)*Complex.I)+b.1 • (u:ℂ)=0 at h1
  change a.2 • ((v:ℂ)*Complex.I)+b.2 • (v:ℂ)=0 at h2
  have e1 : (u:ℂ)*((a.1:ℂ)*Complex.I+(b.1:ℂ))=0 := by
    simpa only [Complex.real_smul,mul_add,mul_comm,mul_left_comm,mul_assoc] using h1
  have e2 : (v:ℂ)*((a.2:ℂ)*Complex.I+(b.2:ℂ))=0 := by
    simpa only [Complex.real_smul,mul_add,mul_comm,mul_left_comm,mul_assoc] using h2
  have f1 := (mul_eq_zero.mp e1).resolve_left hu
  have f2 := (mul_eq_zero.mp e2).resolve_left hv
  have a1 := congrArg Complex.im f1
  have a2 := congrArg Complex.im f2
  have b1 := congrArg Complex.re f1
  have b2 := congrArg Complex.re f2
  simp only [Complex.add_im,Complex.add_re,Complex.mul_im,Complex.mul_re,Complex.I_re,Complex.I_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.zero_im,Complex.zero_re,mul_one,mul_zero,add_zero,
    zero_add,sub_zero] at a1 a2 b1 b2
  exact ⟨Prod.ext a1 a2,Prod.ext b1 b2⟩

theorem markedTrack_E2_derivative (negative : Bool) :
    fderiv ℝ (fun x : E2 => markedTrack negative (e2Prod x)) nativeCrossing =
      ((normalColumns (crossingAngles negative).1 (crossingAngles negative).2).comp
        (trackDerivative (1/8,7/36))).comp e2Prod.toContinuousLinearMap := by
  change fderiv ℝ (markedTrack negative ∘ e2Prod) nativeCrossing = _
  rw [fderiv_comp nativeCrossing ((markedTrack_smooth negative).differentiable (by simp) _)
    e2Prod.differentiableAt,markedTrack_derivative]
  have he : fderiv ℝ (e2Prod : E2 → ℝ × ℝ) nativeCrossing = e2Prod.toContinuousLinearMap :=
    e2Prod.hasFDerivAt.fderiv
  rw [he]
  simp [nativeCrossing]

end Poincare4D.ActualThirdCoreTrack
