import ControlledBoundarySelfTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualControlledBoundarySelfCleaning
open Set Function Metric
open scoped ContDiff

/-- One actual globally smooth circle parametrization. The angle interval
[-pi,pi] covers the native unit circle, including its repeated endpoint. -/
def boundaryCircle (t : ℝ) : ℂ :=
  Complex.exp (((2*Real.pi*t-Real.pi : ℝ) : ℂ)*Complex.I)

theorem boundaryCircle_smooth : ContDiff ℝ ∞ boundaryCircle := by
  have hreal : ContDiff ℝ ∞ (fun t : ℝ => 2*Real.pi*t-Real.pi) := by fun_prop
  have hcast : ContDiff ℝ ∞ (fun t : ℝ => ((2*Real.pi*t-Real.pi : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hreal
  exact (hcast.mul contDiff_const).cexp

theorem boundaryCircle_mem_sphere (t : ℝ) : boundaryCircle t∈sphere (0:ℂ) 1 := by
  rw [mem_sphere_zero_iff_norm]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Full coverage is proved with the actual complex argument, not supplied
as a successful parametrization assumption. -/
theorem boundaryCircle_covers (x : ℂ) (hx : x∈sphere (0:ℂ) 1) :
    ∃ t∈Icc (0:ℝ) 1, boundaryCircle t=x := by
  let t := (Complex.arg x+Real.pi)/(2*Real.pi)
  have hpos : 0<2*Real.pi := by positivity
  have ht0 : 0≤t := div_nonneg (by linarith [Complex.neg_pi_lt_arg x]) hpos.le
  have ht1 : t≤1 := (div_le_one hpos).mpr (by linarith [Complex.arg_le_pi x])
  have hangle : 2*Real.pi*t-Real.pi=Complex.arg x := by
    dsimp [t]
    field_simp [Real.pi_ne_zero]
    ring
  refine ⟨t,⟨ht0,ht1⟩,?_⟩
  unfold boundaryCircle
  rw [hangle]
  have hn : ‖x‖=1 := mem_sphere_zero_iff_norm.mp hx
  have h := Complex.norm_mul_exp_arg_mul_I x
  simpa only [hn,Complex.ofReal_one,one_mul] using h

end Poincare4D.ActualControlledBoundarySelfCleaning
#print axioms Poincare4D.ActualControlledBoundarySelfCleaning.boundaryCircle_covers
