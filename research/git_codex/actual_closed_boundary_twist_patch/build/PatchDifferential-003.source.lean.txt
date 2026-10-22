import PatchCutoff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped ContDiff Classical
namespace Poincare4D.ClosedBoundaryTwistPatch
open ActualBoundaryTwistStrip EndpointFlatTwistStrip

def patchDerivative (q : Plane) : Plane →L[ℝ] Four :=
  let A := ContinuousLinearMap.fst ℝ ℝ ℝ
  let B := ContinuousLinearMap.snd ℝ ℝ ℝ
  let T := (2*Real.pi*deriv flatTime q.1) • A
  let P := (deriv amplitude q.2) • B
  let S := Real.sin (angle q.1)
  let C := Real.cos (angle q.1)
  let DS := C • T
  let DC := -S • T
  let V := amplitude q.2 • DS + S • P
  ContinuousLinearMap.pi ![A,V,B+amplitude q.2 • DC+(C-1) • P,
    -(1/2:ℝ) • V + (amplitude q.2*(1-C)) • B + (q.2*(1-C)) • P - (q.2*amplitude q.2) • DC]

theorem patch_hasFDerivAt (q : Plane) : HasFDerivAt completePatch (patchDerivative q) q := by
  let A := ContinuousLinearMap.fst ℝ ℝ ℝ
  let B := ContinuousLinearMap.snd ℝ ℝ ℝ
  let T := (2*Real.pi*deriv flatTime q.1) • A
  let P := (deriv amplitude q.2) • B
  have hu : HasFDerivAt (fun z : Plane=>z.1) A q := hasFDerivAt_fst
  have hv : HasFDerivAt (fun z : Plane=>z.2) B q := hasFDerivAt_snd
  have ht : HasFDerivAt (fun z : Plane=>angle z.1) T q := by
    convert ((flatTime_smooth.differentiable (by norm_num) q.1).hasDerivAt.comp_hasFDerivAt q hu).const_mul (2*Real.pi) using 1
    all_goals ext
    all_goals simp [angle,T,A]
  have hp : HasFDerivAt (fun z : Plane=>amplitude z.2) P q :=
    (amplitude_smooth.differentiable (by norm_num) q.2).hasDerivAt.comp_hasFDerivAt q hv
  have hs := ht.sin
  have hc := ht.cos
  have hps : HasFDerivAt (fun z : Plane=>amplitude z.2*Real.sin (angle z.1))
      (amplitude q.2 • (Real.cos (angle q.1) • T)+Real.sin (angle q.1) • P) q := by
    convert hp.smul hs using 1
    all_goals ext
    all_goals simp [smul_eq_mul]
    all_goals ring
  have hpc : HasFDerivAt (fun z : Plane=>amplitude z.2*(Real.cos (angle z.1)-1))
      (amplitude q.2 • (-Real.sin (angle q.1) • T)+(Real.cos (angle q.1)-1) • P) q := by
    convert hp.smul (hc.sub_const 1) using 1
    all_goals ext
    all_goals simp [smul_eq_mul]
    all_goals ring
  have hh := hps.const_mul (-(1/2:ℝ))
  have hz := (hv.smul hp).smul (hc.const_sub 1)
  have hl := hh.add hz
  unfold patchDerivative
  apply hasFDerivAt_pi.mpr
  intro i
  fin_cases i
  · simpa [completePatch,A] using hu
  · simpa [completePatch,T,P] using hps
  · convert hv.add hpc using 1
    all_goals ext
    all_goals simp [completePatch,T,P,A,B]
  · convert hl using 1
    all_goals ext
    all_goals simp [completePatch,T,P,A,B,smul_eq_mul]
    all_goals ring

theorem patch_fderiv (q w : Plane) : fderiv ℝ completePatch q w =
    ![w.1,
      amplitude q.2*Real.cos (angle q.1)*(2*Real.pi*deriv flatTime q.1)*w.1+
        deriv amplitude q.2*Real.sin (angle q.1)*w.2,
      -amplitude q.2*Real.sin (angle q.1)*(2*Real.pi*deriv flatTime q.1)*w.1+
        (1+deriv amplitude q.2*(Real.cos (angle q.1)-1))*w.2,
      (-amplitude q.2*Real.cos (angle q.1)*(2*Real.pi*deriv flatTime q.1)/2+
        q.2*amplitude q.2*Real.sin (angle q.1)*(2*Real.pi*deriv flatTime q.1))*w.1+
        (-deriv amplitude q.2*Real.sin (angle q.1)/2+
          (amplitude q.2+q.2*deriv amplitude q.2)*(1-Real.cos (angle q.1)))*w.2] := by
  rw [(patch_hasFDerivAt q).fderiv]
  ext i
  fin_cases i <;> simp [patchDerivative] <;> ring

end Poincare4D.ClosedBoundaryTwistPatch
