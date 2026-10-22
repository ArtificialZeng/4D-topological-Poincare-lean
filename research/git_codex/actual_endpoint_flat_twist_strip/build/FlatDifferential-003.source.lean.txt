import FlatScalar

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Topology
open scoped ContDiff Classical
namespace Poincare4D.EndpointFlatTwistStrip
open ActualBoundaryTwistStrip

def flatDerivative (p : Plane) : Plane→L[ℝ] Four :=
  let A := ContinuousLinearMap.fst ℝ ℝ ℝ
  let B := ContinuousLinearMap.snd ℝ ℝ ℝ
  let T := (2*Real.pi*deriv flatTime p.1) • A
  let DS := Real.cos (angle p.1) • T
  let DC := -Real.sin (angle p.1) • T
  let V := p.2 • DS+Real.sin (angle p.1) • B
  ContinuousLinearMap.pi ![A,V,p.2 • DC+Real.cos (angle p.1) • B,
    (2*p.2) • B-(1/2:ℝ) • V]

theorem flat_smooth : ContDiff ℝ ∞ flatStrip := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> dsimp [flatStrip] <;> fun_prop

theorem flat_hasFDerivAt (p : Plane) : HasFDerivAt flatStrip (flatDerivative p) p := by
  let A := ContinuousLinearMap.fst ℝ ℝ ℝ
  let B := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hu : HasFDerivAt (fun q : Plane=>q.1) A p := hasFDerivAt_fst
  have hv : HasFDerivAt (fun q : Plane=>q.2) B p := hasFDerivAt_snd
  have hh := (flatTime_smooth.differentiable (by norm_num) p.1).hasDerivAt.comp_hasFDerivAt p hu
  have ht := hh.const_mul (2*Real.pi)
  simp only [smul_smul] at ht
  change HasFDerivAt (fun q : Plane=>angle q.1) ((2*Real.pi*deriv flatTime p.1) • A) p at ht
  have hs := ht.sin
  have hc := ht.cos
  have hvs : HasFDerivAt (fun q : Plane=>q.2*Real.sin (angle q.1))
      (p.2 • (Real.cos (angle p.1) • ((2*Real.pi*deriv flatTime p.1) • A))+
        Real.sin (angle p.1) • B) p := by
    convert hv.smul hs using 1
    all_goals ext
    all_goals simp [smul_eq_mul,angle]
    all_goals ring
  have hvc : HasFDerivAt (fun q : Plane=>q.2*Real.cos (angle q.1))
      (p.2 • (-Real.sin (angle p.1) • ((2*Real.pi*deriv flatTime p.1) • A))+
        Real.cos (angle p.1) • B) p := by
    convert hv.smul hc using 1
    all_goals ext
    all_goals simp [smul_eq_mul,angle]
    all_goals ring
  have hv2 : HasFDerivAt (fun q : Plane=>q.2^2) ((2*p.2) • B) p := by
    simpa using hv.pow 2
  have hhalf : HasFDerivAt (fun q : Plane=>q.2*Real.sin (angle q.1)/2)
      ((1/2:ℝ) • (p.2 • (Real.cos (angle p.1) • ((2*Real.pi*deriv flatTime p.1) • A))+
        Real.sin (angle p.1) • B)) p := by
    convert hvs.const_mul (1/2:ℝ) using 1
    funext q
    ring
  have hlast := hv2.sub hhalf
  unfold flatDerivative
  apply hasFDerivAt_pi.mpr
  intro i
  fin_cases i
  · simpa [flatStrip,A] using hu
  · simpa [flatStrip,A,B] using hvs
  · simpa [flatStrip,A,B] using hvc
  · convert hlast using 1
    all_goals ext
    all_goals simp [flatStrip,A,B,one_div]

theorem flat_fderiv (p w : Plane) : fderiv ℝ flatStrip p w =
    ![w.1,2*Real.pi*deriv flatTime p.1*p.2*Real.cos (angle p.1)*w.1+Real.sin (angle p.1)*w.2,
      -2*Real.pi*deriv flatTime p.1*p.2*Real.sin (angle p.1)*w.1+Real.cos (angle p.1)*w.2,
      -Real.pi*deriv flatTime p.1*p.2*Real.cos (angle p.1)*w.1+(2*p.2-Real.sin (angle p.1)/2)*w.2] := by
  rw [(flat_hasFDerivAt p).fderiv]
  ext i
  fin_cases i <;> simp [flatDerivative] <;> ring

theorem flat_recover_v (p : Plane) :
    Real.sin (angle p.1)*(flatStrip p) 1+
      Real.cos (angle p.1)*(flatStrip p) 2=p.2 := by
  calc
    _=p.2*(Real.sin (angle p.1)^2+Real.cos (angle p.1)^2) := by dsimp [flatStrip];ring
    _=p.2 := by rw [Real.sin_sq_add_cos_sq];ring

theorem flat_injective : Injective flatStrip := by
  intro p q h
  have hu : p.1=q.1 := by simpa [flatStrip] using congrFun h 0
  apply Prod.ext hu
  calc
    p.2=Real.sin (angle p.1)*(flatStrip p) 1+
      Real.cos (angle p.1)*(flatStrip p) 2 := (flat_recover_v p).symm
    _=Real.sin (angle q.1)*(flatStrip q) 1+
      Real.cos (angle q.1)*(flatStrip q) 2 := by rw [hu,h]
    _=q.2 := flat_recover_v q

theorem derivative_flat_recover_v (p w : Plane) :
    Real.sin (angle p.1)*(fderiv ℝ flatStrip p w) 1+
      Real.cos (angle p.1)*(fderiv ℝ flatStrip p w) 2=w.2 := by
  calc
    _=(Real.sin (angle p.1)^2+Real.cos (angle p.1)^2)*w.2 := by rw [flat_fderiv];dsimp;ring
    _=w.2 := by rw [Real.sin_sq_add_cos_sq];ring

theorem flat_derivative_injective (p : Plane) : Injective (fderiv ℝ flatStrip p) := by
  intro w z h
  have ha : w.1=z.1 := by simpa [flat_fderiv] using congrFun h 0
  apply Prod.ext ha
  calc
    w.2=Real.sin (angle p.1)*(fderiv ℝ flatStrip p w) 1+
      Real.cos (angle p.1)*(fderiv ℝ flatStrip p w) 2 := (derivative_flat_recover_v p w).symm
    _=Real.sin (angle p.1)*(fderiv ℝ flatStrip p z) 1+
      Real.cos (angle p.1)*(fderiv ℝ flatStrip p z) 2 := by rw [h]
    _=z.2 := derivative_flat_recover_v p z

def flatNormalProjection : Four→L[ℝ] Plane :=
  (ContinuousLinearMap.proj 2).prod (ContinuousLinearMap.proj 3)

theorem flat_normal_fderiv (p w : Plane) : fderiv ℝ flatNormal p w =
    (-2*Real.pi*deriv flatTime p.1*p.2*Real.sin (angle p.1)*w.1+Real.cos (angle p.1)*w.2,
      -Real.pi*deriv flatTime p.1*p.2*Real.cos (angle p.1)*w.1+(2*p.2-Real.sin (angle p.1)/2)*w.2) := by
  have h := flatNormalProjection.hasFDerivAt.comp p (flat_hasFDerivAt p)
  have heq : flatNormalProjection ∘ flatStrip=flatNormal := rfl
  rw [heq] at h
  rw [h.fderiv]
  have hd := flat_fderiv p w
  rw [(flat_hasFDerivAt p).fderiv] at hd
  change flatNormalProjection (flatDerivative p w)=_
  rw [hd]
  rfl

end Poincare4D.EndpointFlatTwistStrip
