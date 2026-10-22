import PatchGeometry
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped ContDiff Classical
namespace Poincare4D.ClosedBoundaryTwistPatch
open ActualBoundaryTwistStrip EndpointFlatTwistStrip

theorem a_formula (q : Plane) : aCoeff q=deriv amplitude q.2*Real.sin (angle q.1) := by simp [aCoeff,vColumn,patch_fderiv]
theorem b_formula (q : Plane) : bCoeff q=1+deriv amplitude q.2*(Real.cos (angle q.1)-1) := by simp [bCoeff,vColumn,patch_fderiv]
theorem d_formula (q : Plane) : dCoeff q= -deriv amplitude q.2*Real.sin (angle q.1)/2+
    (amplitude q.2+q.2*deriv amplitude q.2)*(1-Real.cos (angle q.1)) := by simp [dCoeff,vColumn,patch_fderiv]

theorem quotient_zero_iff (q : Plane) :
    (Submodule.Quotient.mk e1 : Q q)=0 ↔ bCoeff q=0 ∧ dCoeff q=0 := by
  rw [Submodule.Quotient.mk_eq_zero]
  change (∃ w : Plane, fderiv ℝ completePatch q w=e1) ↔ _
  constructor
  · rintro ⟨⟨x,y⟩,he⟩
    have hx : x=0 := by simpa [patch_fderiv,e1] using congrFun he 0
    subst x
    have ha : aCoeff q*y=1 := by simpa [patch_fderiv,e1,a_formula] using congrFun he 1
    have hb : bCoeff q*y=0 := by simpa [patch_fderiv,e1,b_formula] using congrFun he 2
    have hd : dCoeff q*y=0 := by simpa [patch_fderiv,e1,d_formula] using congrFun he 3
    have hy : y≠0 := by intro hz; rw [hz] at ha; norm_num at ha
    exact ⟨(mul_eq_zero.mp hb).resolve_right hy,(mul_eq_zero.mp hd).resolve_right hy⟩
  · rintro ⟨hb,hd⟩
    have ha : aCoeff q≠0 := by
      intro hz
      apply vertical_column_nonzero q.1 q.2
      exact ⟨(a_formula q).symm.trans hz,(b_formula q).symm.trans hb,(d_formula q).symm.trans hd⟩
    refine ⟨(0,(aCoeff q)⁻¹),?_⟩
    rw [patch_fderiv]
    ext i
    fin_cases i
    · simp [e1]
    · simp [e1,←a_formula,ha]
    · simp [e1,←b_formula,hb]
    · convert (mul_eq_zero_of_left ((d_formula q).symm.trans hd) ((aCoeff q)⁻¹)) using 1
      all_goals dsimp [e1]
      all_goals ring

theorem no_transition_zero (u v : ℝ) (hv : 1/2<v) : ¬(bCoeff (u,v)=0 ∧ dCoeff (u,v)=0) := by
  rintro ⟨hb,hd⟩
  rw [b_formula] at hb
  rw [d_formula] at hd
  dsimp at hb hd
  have hp := amplitude_nonneg (show 0≤v by linarith)
  have hk := amplitude_deriv_le (show 0≤v by linarith)
  have hc := Real.cos_le_one (angle u)
  have hkp : 0<deriv amplitude v := by
    by_contra hn
    have hm := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn) (show 0≤1-Real.cos (angle u) by linarith)
    nlinarith
  have hks : 1<deriv amplitude v*Real.sin (angle u) := by
    have hmul := mul_nonneg hp (show 0≤1-Real.cos (angle u) by linarith)
    nlinarith [congrArg (fun x : ℝ=>v*x) hb]
  have htr := Real.sin_sq_add_cos_sq (angle u)
  have he : (deriv amplitude v*Real.sin (angle u))^2=2*deriv amplitude v-1 := by
    nlinarith [congrArg (fun x : ℝ=>(deriv amplitude v)^2*x) htr]
  nlinarith [sq_nonneg (deriv amplitude v*Real.sin (angle u)-1)]

theorem unique_quotient_zero {τ : ℝ} (ht : flatTime τ=1/4)
    (huτ : ∀ u : ℝ, flatTime u=1/4 ↔ u=τ) (u v : ℝ) (hv : 0≤v) :
    (Submodule.Quotient.mk e1 : Q (u,v))=0 ↔ u=τ ∧ v=1/4 := by
  rw [quotient_zero_iff]
  constructor
  · intro hh
    have hvl : v≤1/2 := by by_contra hn; exact no_transition_zero u v (lt_of_not_ge hn) hh
    rw [b_formula,d_formula] at hh
    dsimp at hh
    rw [amplitude_low hvl,amplitude_deriv_low_closed hvl] at hh
    have hc : Real.cos (angle u)=0 := by nlinarith [hh.1]
    have hs : Real.sin (angle u)=4*v := by nlinarith [hh.2]
    have hb := flatTime_bounds u
    have hphase : flatTime u=1/4 := by
      rcases cosine_zero_in_unit hb.1 hb.2 hc with he|he
      · exact he
      · have hn : Real.sin (angle u)= -1 := by simpa only [angle,he] using threequarter_sin
        linarith
    have hs1 := (crossing_trig hphase).1
    exact ⟨(huτ u).mp hphase,by linarith⟩
  · rintro ⟨rfl,rfl⟩
    have hs := crossing_trig ht
    rw [b_formula,d_formula]
    dsimp
    rw [amplitude_low (by norm_num : (1/4:ℝ)≤1/2),amplitude_deriv_low (by norm_num : (1/4:ℝ)<1/2),hs.1,hs.2]
    constructor <;> norm_num
end Poincare4D.ClosedBoundaryTwistPatch
