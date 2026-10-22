import PatchDifferential
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped ContDiff Classical
namespace Poincare4D.ClosedBoundaryTwistPatch
open ActualBoundaryTwistStrip EndpointFlatTwistStrip

theorem cos_cases {t : ℝ} (hs : Real.sin t=0) : Real.cos t=1 ∨ Real.cos t= -1 := by
  have htr := Real.sin_sq_add_cos_sq t
  rw [hs] at htr
  have hf : (Real.cos t-1)*(Real.cos t+1)=0 := by nlinarith
  rcases mul_eq_zero.mp hf with he|he
  · left; linarith
  · right; linarith

theorem vertical_column_nonzero (u v : ℝ) :
    ¬(deriv amplitude v*Real.sin (angle u)=0 ∧
      1+deriv amplitude v*(Real.cos (angle u)-1)=0 ∧
      -deriv amplitude v*Real.sin (angle u)/2+
        (amplitude v+v*deriv amplitude v)*(1-Real.cos (angle u))=0) := by
  rintro ⟨ha,hb,hd⟩
  have htr := Real.sin_sq_add_cos_sq (angle u)
  by_cases hv : v<1/2
  · rw [amplitude_deriv_low hv] at ha hb
    norm_num at ha hb
    nlinarith
  · have hv0 : 0<v := by linarith
    have hp := amplitude_nonneg hv0.le
    have hk : deriv amplitude v≠0 := by intro he; rw [he] at hb; norm_num at hb
    have hs : Real.sin (angle u)=0 := (mul_eq_zero.mp ha).resolve_left hk
    have hc : Real.cos (angle u)= -1 := by
      rcases cos_cases hs with he|he
      · rw [he] at hb; norm_num at hb
      · exact he
    rw [hc] at hb
    rw [hs,hc] at hd
    nlinarith

theorem patch_derivative_injective (q : Plane) : Injective (fderiv ℝ completePatch q) := by
  intro w z h
  have hx : w.1=z.1 := by simpa [patch_fderiv] using congrFun h 0
  apply Prod.ext hx
  by_contra hy
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  rw [patch_fderiv,patch_fderiv] at h1 h2 h3
  dsimp at h1 h2 h3
  rw [hx] at h1 h2 h3
  have ha : deriv amplitude q.2*Real.sin (angle q.1)=0 := by
    apply (mul_eq_zero.mp (show (deriv amplitude q.2*Real.sin (angle q.1))*(w.2-z.2)=0 by nlinarith)).resolve_right
    exact sub_ne_zero.mpr hy
  have hb : 1+deriv amplitude q.2*(Real.cos (angle q.1)-1)=0 := by
    apply (mul_eq_zero.mp (show (1+deriv amplitude q.2*(Real.cos (angle q.1)-1))*(w.2-z.2)=0 by nlinarith)).resolve_right
    exact sub_ne_zero.mpr hy
  have hd : -deriv amplitude q.2*Real.sin (angle q.1)/2+
      (amplitude q.2+q.2*deriv amplitude q.2)*(1-Real.cos (angle q.1))=0 := by
    apply (mul_eq_zero.mp (show (-deriv amplitude q.2*Real.sin (angle q.1)/2+
      (amplitude q.2+q.2*deriv amplitude q.2)*(1-Real.cos (angle q.1)))*(w.2-z.2)=0 by nlinarith)).resolve_right
    exact sub_ne_zero.mpr hy
  exact vertical_column_nonzero q.1 q.2 ⟨ha,hb,hd⟩

theorem patch_injOn : InjOn completePatch {q | 0≤q.2} := by
  rintro ⟨u,v⟩ hv ⟨t,w⟩ hw he
  have hu : u=t := by simpa [completePatch] using congrFun he 0
  subst t
  suffices v=w by simp [this]
  have h1 := congrFun he 1
  have h2 := congrFun he 2
  have h3 := congrFun he 3
  dsimp [completePatch] at h1 h2 h3
  by_cases hs : Real.sin (angle u)=0
  · have hc := cos_cases hs
    rcases hc with hc|hc
    · rw [hc] at h2; nlinarith
    · rw [hc] at h2
      rw [hc,hs] at h3
      change 0≤v at hv
      change 0≤w at hw
      have hp := amplitude_nonneg hv
      have hfac : (v-w)*(w+2*amplitude v)=0 := by nlinarith
      rcases mul_eq_zero.mp hfac with h|h
      · linarith
      · have hw0 : w=0 := by linarith
        have hp0 : amplitude v=0 := by linarith
        rw [hw0,hp0,amplitude_low (by norm_num : (0:ℝ)≤1/2)] at h2
        linarith
  · have hp : amplitude v=amplitude w := (mul_right_cancel₀ hs h1)
    rw [hp] at h2
    linarith

theorem support_compact : IsCompact supportContainer := isCompact_Icc.prod isCompact_Icc

end Poincare4D.ClosedBoundaryTwistPatch
