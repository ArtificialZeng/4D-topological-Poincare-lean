import B2SWorkerTargets
import B2SBirthHessian
import B2SBirthIndex
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.B2S
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse

#check Real.hasDerivAt_exp
#check Real.tendsto_exp_atTop
#check Real.tendsto_exp_atBot
#check Real.tendsto_exp_neg_atTop_nhds_zero
#check Real.exp_pos
#check Real.exp_ne_zero
#check Real.exp_add
#check Real.exp_neg
#check HasDerivAt.div
#check HasDerivAt.mul
#check HasDerivAt.sub
#check HasDerivAt.add
#check HasDerivAt.const_mul
#check HasDerivAt.comp
#check hasDerivAt_const
#check hasDerivAt_id
#check hasDerivAt_neg
#check ContinuousAt.div
#check Tendsto.div
#check Filter.Tendsto.div
#check tendsto_inv_atTop_zero
#check tendsto_one_div_atTop_nhds_zero
#check tendsto_const_nhds
#check Tendsto.const_mul
#check Tendsto.neg
#check Tendsto.inv₀
#check Tendsto.inv
#check Tendsto.congr'
#check Filter.Tendsto.congr'
#check Tendsto.comp
#check tendsto_pi_nhds
#check HasDerivAt.congr_deriv
#check HasDerivAt.congr_of_eventuallyEq
#check hasDerivAt_pi
#check tendsto_nhds_iff
#check Continuous.tendsto
#check continuous_pi
#check continuous_apply
#check continuous_const
#check tendsto_atTop_atTop_of_monotone
#check tendsto_neg_atTop_atBot
#check tendsto_neg_atBot_atTop
#check tendsto_id
#check Tendsto.const_mul_atTop
#check Tendsto.const_mul_atBot
#check Filter.Tendsto.const_mul_atTop
#check Monotone.tendsto_atTop_atTop
#check Real.exp_monotone

end Poincare4D.B2S
