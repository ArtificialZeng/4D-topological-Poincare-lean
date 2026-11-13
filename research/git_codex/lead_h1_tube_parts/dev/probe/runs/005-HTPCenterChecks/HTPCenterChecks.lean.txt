import HTPFlow
import Mathlib.Analysis.Normed.Module.ContinuousInverse
import Mathlib.Geometry.Manifold.ImmersionDiff
open Set Function Filter Topology
open scoped ContDiff Manifold
#check ContDiffAt.toOpenPartialHomeomorph
#check ContDiffAt.to_localInverse
#check ContDiffAt.localInverse_apply_image
#check OpenPartialHomeomorph.eventually_left_inverse
#check ContDiff.fderiv
#check ContDiffAt.fderiv
#check ContDiff.contDiff_fderiv
#check ContDiff.fderiv_apply
#check ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional
#check ContinuousLinearEquiv.refl
#check hasFDerivAt_id
#check Poincare4D.H1.Handle.ha_core_height_deriv_zero
