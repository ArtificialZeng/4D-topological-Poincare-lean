import BoundaryTwistStripTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Topology
open scoped ContDiff Classical
namespace Poincare4D.ActualBoundaryTwistStrip

def actualDerivative (p : Plane) : Plane→L[ℝ] Four :=
  let A := ContinuousLinearMap.fst ℝ ℝ ℝ
  let B := ContinuousLinearMap.snd ℝ ℝ ℝ
  let T := (2*Real.pi) • A
  let DS := Real.cos (2*Real.pi*p.1) • T
  let DC := -Real.sin (2*Real.pi*p.1) • T
  let V := p.2 • DS+Real.sin (2*Real.pi*p.1) • B
  ContinuousLinearMap.pi ![A,V,p.2 • DC+Real.cos (2*Real.pi*p.1) • B,
    (2*p.2) • B-(1/2:ℝ) • V]

theorem strip_smooth : ContDiff ℝ ∞ stripModel := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> dsimp [stripModel] <;> fun_prop

theorem strip_hasFDerivAt (p : Plane) : HasFDerivAt stripModel (actualDerivative p) p := by
  let A := ContinuousLinearMap.fst ℝ ℝ ℝ
  let B := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hu : HasFDerivAt (fun q : Plane=>q.1) A p := hasFDerivAt_fst
  have hv : HasFDerivAt (fun q : Plane=>q.2) B p := hasFDerivAt_snd
  have ht := hu.const_mul (2*Real.pi)
  have hs := ht.sin
  have hc := ht.cos
  have hvs : HasFDerivAt (fun q : Plane=>q.2*Real.sin (2*Real.pi*q.1))
      (p.2 • (Real.cos (2*Real.pi*p.1) • ((2*Real.pi) • A))+
        Real.sin (2*Real.pi*p.1) • B) p := by
    convert hv.smul hs using 1
    all_goals ext
    all_goals simp [smul_eq_mul]
    all_goals ring
  have hvc : HasFDerivAt (fun q : Plane=>q.2*Real.cos (2*Real.pi*q.1))
      (p.2 • (-Real.sin (2*Real.pi*p.1) • ((2*Real.pi) • A))+
        Real.cos (2*Real.pi*p.1) • B) p := by
    convert hv.smul hc using 1
    all_goals ext
    all_goals simp [smul_eq_mul]
    all_goals ring
  have hv2 : HasFDerivAt (fun q : Plane=>q.2^2) ((2*p.2) • B) p := by
    simpa using hv.pow 2
  have hhalf : HasFDerivAt (fun q : Plane=>q.2*Real.sin (2*Real.pi*q.1)/2)
      ((1/2:ℝ) • (p.2 • (Real.cos (2*Real.pi*p.1) • ((2*Real.pi) • A))+
        Real.sin (2*Real.pi*p.1) • B)) p := by
    convert hvs.const_mul (1/2:ℝ) using 1
    funext q
    ring
  have hlast := hv2.sub hhalf
  unfold actualDerivative
  apply hasFDerivAt_pi.mpr
  intro i
  fin_cases i
  · simpa [stripModel,A] using hu
  · simpa [stripModel,A,B] using hvs
  · simpa [stripModel,A,B] using hvc
  · convert hlast using 1
    all_goals ext
    all_goals simp [stripModel,A,B,one_div]

theorem strip_fderiv (p w : Plane) : fderiv ℝ stripModel p w =
    ![w.1,2*Real.pi*p.2*Real.cos (2*Real.pi*p.1)*w.1+Real.sin (2*Real.pi*p.1)*w.2,
      -2*Real.pi*p.2*Real.sin (2*Real.pi*p.1)*w.1+Real.cos (2*Real.pi*p.1)*w.2,
      -Real.pi*p.2*Real.cos (2*Real.pi*p.1)*w.1+(2*p.2-Real.sin (2*Real.pi*p.1)/2)*w.2] := by
  rw [(strip_hasFDerivAt p).fderiv]
  ext i
  fin_cases i <;> simp [actualDerivative] <;> ring

theorem recover_v (p : Plane) :
    Real.sin (2*Real.pi*p.1)*(stripModel p) 1+
      Real.cos (2*Real.pi*p.1)*(stripModel p) 2=p.2 := by
  calc
    _=p.2*(Real.sin (2*Real.pi*p.1)^2+Real.cos (2*Real.pi*p.1)^2) := by dsimp [stripModel];ring
    _=p.2 := by rw [Real.sin_sq_add_cos_sq];ring

theorem strip_injective : Injective stripModel := by
  intro p q h
  have hu : p.1=q.1 := by simpa [stripModel] using congrFun h 0
  apply Prod.ext hu
  calc
    p.2=Real.sin (2*Real.pi*p.1)*(stripModel p) 1+
      Real.cos (2*Real.pi*p.1)*(stripModel p) 2 := (recover_v p).symm
    _=Real.sin (2*Real.pi*q.1)*(stripModel q) 1+
      Real.cos (2*Real.pi*q.1)*(stripModel q) 2 := by rw [hu,h]
    _=q.2 := recover_v q

theorem derivative_recover_v (p w : Plane) :
    Real.sin (2*Real.pi*p.1)*(fderiv ℝ stripModel p w) 1+
      Real.cos (2*Real.pi*p.1)*(fderiv ℝ stripModel p w) 2=w.2 := by
  calc
    _=(Real.sin (2*Real.pi*p.1)^2+Real.cos (2*Real.pi*p.1)^2)*w.2 := by rw [strip_fderiv];dsimp;ring
    _=w.2 := by rw [Real.sin_sq_add_cos_sq];ring

theorem strip_derivative_injective (p : Plane) : Injective (fderiv ℝ stripModel p) := by
  intro w z h
  have ha : w.1=z.1 := by simpa [strip_fderiv] using congrFun h 0
  apply Prod.ext ha
  calc
    w.2=Real.sin (2*Real.pi*p.1)*(fderiv ℝ stripModel p w) 1+
      Real.cos (2*Real.pi*p.1)*(fderiv ℝ stripModel p w) 2 := (derivative_recover_v p w).symm
    _=Real.sin (2*Real.pi*p.1)*(fderiv ℝ stripModel p z) 1+
      Real.cos (2*Real.pi*p.1)*(fderiv ℝ stripModel p z) 2 := by rw [h]
    _=z.2 := derivative_recover_v p z

def normalProjection : Four→L[ℝ] Plane :=
  (ContinuousLinearMap.proj 2).prod (ContinuousLinearMap.proj 3)

theorem normal_fderiv (p w : Plane) : fderiv ℝ normalModel p w =
    (-2*Real.pi*p.2*Real.sin (2*Real.pi*p.1)*w.1+Real.cos (2*Real.pi*p.1)*w.2,
      -Real.pi*p.2*Real.cos (2*Real.pi*p.1)*w.1+(2*p.2-Real.sin (2*Real.pi*p.1)/2)*w.2) := by
  have h := normalProjection.hasFDerivAt.comp p (strip_hasFDerivAt p)
  have heq : normalProjection ∘ stripModel=normalModel := rfl
  rw [heq] at h
  rw [h.fderiv]
  have hd := strip_fderiv p w
  rw [(strip_hasFDerivAt p).fderiv] at hd
  change normalProjection (actualDerivative p w)=_
  rw [hd]
  rfl

end Poincare4D.ActualBoundaryTwistStrip
