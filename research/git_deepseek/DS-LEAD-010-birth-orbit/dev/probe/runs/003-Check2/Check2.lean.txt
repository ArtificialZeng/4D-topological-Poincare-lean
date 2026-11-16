import B2SWorkerTargets
import B2SBirthHessian
import B2SBirthIndex

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.B2S
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse

#check Real.hasDerivAt_exp
#check HasDerivAt.div
#check Real.tendsto_exp_atBot
#check Real.tendsto_exp_atTop

end Poincare4D.B2S
