import ClosedPatchTarget
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped ContDiff Classical
namespace Poincare4D.ClosedBoundaryTwistPatch
open ActualBoundaryTwistStrip EndpointFlatTwistStrip

@[fun_prop] theorem cutoff_smooth : ContDiff ℝ ∞ cutoff := by unfold cutoff; fun_prop
@[fun_prop] theorem amplitude_smooth : ContDiff ℝ ∞ amplitude := by unfold amplitude; fun_prop
@[fun_prop] theorem patch_smooth : ContDiff ℝ ∞ completePatch := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> dsimp [completePatch] <;> fun_prop

theorem cutoff_bounds (v : ℝ) : 0≤cutoff v ∧ cutoff v≤1 := by
  have := Real.smoothTransition.nonneg (2*v-1)
  have := Real.smoothTransition.le_one (2*v-1)
  dsimp [cutoff]; constructor <;> linarith

theorem cutoff_one {v : ℝ} (hv : v≤1/2) : cutoff v=1 := by
  rw [cutoff,Real.smoothTransition.zero_of_nonpos (by linarith)];ring

theorem cutoff_zero {v : ℝ} (hv : 1≤v) : cutoff v=0 := by
  rw [cutoff,Real.smoothTransition.one_of_one_le (by linarith)];ring

theorem cutoff_deriv_nonpos (v : ℝ) : deriv cutoff v≤0 := by
  have hd := ((Real.smoothTransition.contDiff : ContDiff ℝ ∞ Real.smoothTransition).differentiable (by norm_num)
    (2*v-1)).hasDerivAt.comp v (((hasDerivAt_id v).const_mul 2).sub_const 1)
  have h := hd.const_sub 1
  change HasDerivAt cutoff _ v at h
  rw [h.deriv]
  have := Real.smoothTransition.monotone.deriv_nonneg (x:=2*v-1)
  nlinarith

theorem amplitude_low {v : ℝ} (hv : v≤1/2) : amplitude v=v := by rw [amplitude,cutoff_one hv,mul_one]
theorem amplitude_high {v : ℝ} (hv : 1≤v) : amplitude v=0 := by rw [amplitude,cutoff_zero hv,mul_zero]
theorem amplitude_nonneg {v : ℝ} (hv : 0≤v) : 0≤amplitude v := mul_nonneg hv (cutoff_bounds v).1

theorem amplitude_deriv (v : ℝ) : deriv amplitude v=cutoff v+v*deriv cutoff v := by
  have h := (hasDerivAt_id v).mul ((cutoff_smooth.differentiable (by norm_num) v).hasDerivAt)
  change HasDerivAt amplitude _ v at h
  rw [h.deriv]; dsimp; ring

theorem amplitude_deriv_le {v : ℝ} (hv : 0≤v) : deriv amplitude v≤1 := by
  rw [amplitude_deriv]
  have := cutoff_deriv_nonpos v
  have := (cutoff_bounds v).2
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hv (cutoff_deriv_nonpos v)]

theorem amplitude_deriv_low {v : ℝ} (hv : v<1/2) : deriv amplitude v=1 := by
  have he : amplitude =ᶠ[𝓝 v] (fun x : ℝ=>x) := by
    filter_upwards [eventually_lt_nhds hv] with x hx using amplitude_low hx.le
  exact he.deriv_eq.trans (deriv_id v)

theorem amplitude_deriv_low_closed {v : ℝ} (hv : v≤1/2) : deriv amplitude v=1 := by
  have hc : IsClosed {x : ℝ | deriv amplitude x=1} :=
    isClosed_eq (amplitude_smooth.continuous_deriv (by norm_num)) continuous_const
  have hs : Iio (1/2:ℝ) ⊆ {x : ℝ | deriv amplitude x=1} := fun x hx=> amplitude_deriv_low hx
  apply closure_minimal hs hc
  simpa only [closure_Iio,mem_Iic] using hv

end Poincare4D.ClosedBoundaryTwistPatch
