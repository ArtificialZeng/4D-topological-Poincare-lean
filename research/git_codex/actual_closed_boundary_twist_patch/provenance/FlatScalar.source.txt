import EndpointFlatTarget
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped ContDiff Classical
namespace Poincare4D.EndpointFlatTwistStrip
open ActualBoundaryTwistStrip

@[fun_prop] theorem flatTime_smooth : ContDiff ℝ ∞ flatTime := by unfold flatTime; fun_prop
@[fun_prop] theorem angle_smooth : ContDiff ℝ ∞ angle := by unfold angle; fun_prop

theorem glue_deriv (x : ℝ) : HasDerivAt expNegInvGlue (x⁻¹^2*expNegInvGlue x) x := by
  simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (1 : Polynomial ℝ) x

theorem transition_deriv_pos {x : ℝ} (hx : 0<x) (hx1 : x<1) :
    0<deriv Real.smoothTransition x := by
  have ha := glue_deriv x
  have hb := (glue_deriv (1-x)).comp x ((hasDerivAt_id x).const_sub 1)
  have hd := ha.div (ha.add hb) (Real.smoothTransition.pos_denom x).ne'
  change HasDerivAt Real.smoothTransition _ x at hd
  rw [hd.deriv]
  have ha0 := expNegInvGlue.pos_of_pos hx
  have hb0 := expNegInvGlue.pos_of_pos (show 0<1-x by linarith)
  have hia : 0<x⁻¹^2 := sq_pos_of_pos (inv_pos.mpr hx)
  have hib : 0<(1-x)⁻¹^2 := sq_pos_of_pos (inv_pos.mpr (show 0<1-x by linarith))
  apply div_pos _ (sq_pos_of_pos (Real.smoothTransition.pos_denom x))
  dsimp
  nlinarith [mul_pos (mul_pos hia ha0) hb0,mul_pos (mul_pos hib hb0) ha0]

theorem flatTime_deriv_pos {u : ℝ} (hu : 1/4<u) (hu1 : u<3/4) : 0<deriv flatTime u := by
  have h := ((Real.smoothTransition.contDiff : ContDiff ℝ ∞ Real.smoothTransition).differentiable (by norm_num)
    (2*u-1/2)).hasDerivAt.comp u (((hasDerivAt_id u).const_mul 2).sub_const (1/2))
  have hpos := transition_deriv_pos (x:=2*u-1/2) (by linarith) (by linarith)
  change HasDerivAt flatTime _ u at h
  rw [h.deriv]
  positivity

theorem flatTime_left {u : ℝ} (hu : u≤1/4) : flatTime u=0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)
theorem flatTime_right {u : ℝ} (hu : 3/4≤u) : flatTime u=1 :=
  Real.smoothTransition.one_of_one_le (by linarith)
theorem flatTime_bounds (u : ℝ) : 0≤flatTime u ∧ flatTime u≤1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
theorem flatTime_strict : StrictMonoOn flatTime (Icc (1/4:ℝ) (3/4)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) flatTime_smooth.continuous.continuousOn
  intro x hx
  rw [interior_Icc] at hx
  exact flatTime_deriv_pos hx.1 hx.2

theorem crossing_parameter : ∃ τ : ℝ, 1/4<τ ∧ τ<3/4 ∧ flatTime τ=1/4 ∧
    0<deriv flatTime τ ∧ ∀ u : ℝ, flatTime u=1/4 ↔ u=τ := by
  have hl := flatTime_left (u:=1/4) le_rfl
  have hr := flatTime_right (u:=3/4) le_rfl
  have hv : (1/4:ℝ)∈Icc (flatTime (1/4)) (flatTime (3/4)) := by rw [hl,hr]; constructor <;> norm_num
  obtain ⟨τ,hτ,hval⟩ := intermediate_value_Icc (by norm_num : (1/4:ℝ)≤3/4)
    flatTime_smooth.continuous.continuousOn hv
  have ht0 : 1/4<τ := by
    by_contra hn
    have := flatTime_left (le_of_not_gt hn)
    linarith
  have ht1 : τ<3/4 := by
    by_contra hn
    have := flatTime_right (le_of_not_gt hn)
    linarith
  refine ⟨τ,ht0,ht1,hval,flatTime_deriv_pos ht0 ht1,?_⟩
  intro u
  constructor
  · intro hu
    have hu0 : 1/4≤u := by
      by_contra hn
      have := flatTime_left (le_of_lt (lt_of_not_ge hn))
      linarith
    have hu1 : u≤3/4 := by
      by_contra hn
      have := flatTime_right (le_of_lt (lt_of_not_ge hn))
      linarith
    exact flatTime_strict.injOn ⟨hu0,hu1⟩ hτ (hu.trans hval.symm)
  · rintro rfl; exact hval
end Poincare4D.EndpointFlatTwistStrip
