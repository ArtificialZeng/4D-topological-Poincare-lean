import IntegerFrequencyPatchTarget
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped ContDiff Classical
namespace Poincare4D.ActualIntegerFrequencyTwistPatch
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch

def multiDerivative (m : ℤ) (q : Plane) : Plane →L[ℝ] Four :=
  let A := ContinuousLinearMap.fst ℝ ℝ ℝ
  let B := ContinuousLinearMap.snd ℝ ℝ ℝ
  let T := (2*Real.pi*(m:ℝ)*deriv flatTime q.1) • A
  let P := (deriv amplitude q.2) • B
  let S := Real.sin (angle_m m q.1)
  let C := Real.cos (angle_m m q.1)
  let DS := C • T
  let DC := -S • T
  let V := amplitude q.2 • DS + S • P
  ContinuousLinearMap.pi ![A,V,B+amplitude q.2 • DC+(C-1) • P,
    -(1/2:ℝ) • V + (amplitude q.2*(1-C)) • B + (q.2*(1-C)) • P - (q.2*amplitude q.2) • DC]

theorem multi_hasFDerivAt (m : ℤ) (q : Plane) : HasFDerivAt (multiPatch m) (multiDerivative m q) q := by
  let A := ContinuousLinearMap.fst ℝ ℝ ℝ
  let B := ContinuousLinearMap.snd ℝ ℝ ℝ
  let T := (2*Real.pi*(m:ℝ)*deriv flatTime q.1) • A
  let P := (deriv amplitude q.2) • B
  have hu : HasFDerivAt (fun z : Plane=>z.1) A q := hasFDerivAt_fst
  have hv : HasFDerivAt (fun z : Plane=>z.2) B q := hasFDerivAt_snd
  have ht : HasFDerivAt (fun z : Plane=>angle_m m z.1) T q := by
    convert ((flatTime_smooth.differentiable (by norm_num) q.1).hasDerivAt.comp_hasFDerivAt q hu).const_mul (2*Real.pi*(m:ℝ)) using 1
    all_goals ext
    all_goals simp [angle_m,T,A]
  have hp : HasFDerivAt (fun z : Plane=>amplitude z.2) P q :=
    (amplitude_smooth.differentiable (by norm_num) q.2).hasDerivAt.comp_hasFDerivAt q hv
  have hs := ht.sin
  have hc := ht.cos
  have hps : HasFDerivAt (fun z : Plane=>amplitude z.2*Real.sin (angle_m m z.1))
      (amplitude q.2 • (Real.cos (angle_m m q.1) • T)+Real.sin (angle_m m q.1) • P) q := by
    convert hp.smul hs using 1
    all_goals ext
    all_goals simp [smul_eq_mul]
    all_goals ring
  have hpc : HasFDerivAt (fun z : Plane=>amplitude z.2*(Real.cos (angle_m m z.1)-1))
      (amplitude q.2 • (-Real.sin (angle_m m q.1) • T)+(Real.cos (angle_m m q.1)-1) • P) q := by
    convert hp.smul (hc.sub_const 1) using 1
    all_goals ext
    all_goals simp [smul_eq_mul]
    all_goals ring
  have hh := hps.const_mul (-(1/2:ℝ))
  have hz := (hv.smul hp).smul (hc.const_sub 1)
  have hl := hh.add hz
  unfold multiDerivative
  apply hasFDerivAt_pi.mpr
  intro i
  fin_cases i
  · simpa [multiPatch,A] using hu
  · simpa [multiPatch,T,P] using hps
  · convert hv.add hpc using 1
    all_goals ext
    all_goals simp [multiPatch,T,P,A,B]
  · convert hl using 1
    all_goals ext
    all_goals simp [multiPatch,T,P,A,B,smul_eq_mul]
    all_goals ring

theorem multi_fderiv (m : ℤ) (q w : Plane) : fderiv ℝ (multiPatch m) q w =
    ![w.1,
      amplitude q.2*Real.cos (angle_m m q.1)*(2*Real.pi*(m:ℝ)*deriv flatTime q.1)*w.1+
        deriv amplitude q.2*Real.sin (angle_m m q.1)*w.2,
      -amplitude q.2*Real.sin (angle_m m q.1)*(2*Real.pi*(m:ℝ)*deriv flatTime q.1)*w.1+
        (1+deriv amplitude q.2*(Real.cos (angle_m m q.1)-1))*w.2,
      (-amplitude q.2*Real.cos (angle_m m q.1)*(2*Real.pi*(m:ℝ)*deriv flatTime q.1)/2+
        q.2*amplitude q.2*Real.sin (angle_m m q.1)*(2*Real.pi*(m:ℝ)*deriv flatTime q.1))*w.1+
        (-deriv amplitude q.2*Real.sin (angle_m m q.1)/2+
          (amplitude q.2+q.2*deriv amplitude q.2)*(1-Real.cos (angle_m m q.1)))*w.2] := by
  rw [(multi_hasFDerivAt m q).fderiv]
  ext i
  fin_cases i <;> simp [multiDerivative] <;> ring

@[fun_prop] theorem angle_m_smooth (m : ℤ) : ContDiff ℝ ∞ (angle_m m) := by unfold angle_m; fun_prop
@[fun_prop] theorem multi_smooth (m : ℤ) : ContDiff ℝ ∞ (multiPatch m) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> dsimp [multiPatch] <;> fun_prop
#print axioms multi_hasFDerivAt
#print axioms multi_fderiv
end Poincare4D.ActualIntegerFrequencyTwistPatch
