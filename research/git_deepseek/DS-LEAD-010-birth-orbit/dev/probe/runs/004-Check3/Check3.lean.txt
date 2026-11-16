import B2SWorkerTargets
import B2SBirthHessian
import B2SBirthIndex

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.B2S
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse

#check Tendsto.div_atTop
#check Filter.Tendsto.div_atTop
#check tendsto_atTop_add_const_right
#check Tendsto.atTop_add_const
#check Filter.Tendsto.atTop_add_const
#check tendsto_atTop_add_const_left
#check HasDerivAt.const_sub
#check HasDerivAt.sub_const
#check HasDerivAt.add_const
#check HasDerivAt.const_add
#check HasDerivAt.div
#check div_eq_mul_inv
#check Filter.Tendsto.const_mul
#check Real.exp_pos
#check ne_of_gt
#check HasDerivAt.congr_deriv
#check HasDerivAt.congr_of_eventuallyEq
#check HasDerivAt.filter_mono
#check HasDerivAt.neg
#check HasDerivAt.const_mul

end Poincare4D.B2S
