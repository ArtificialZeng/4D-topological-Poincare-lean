import SmoothNormalFrameFinal
import SmoothLocalNormalLift

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Bundle Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualSmoothNormalTrivialization
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualNormalQuotientBundle
open ActualSmoothNormalQuotientBundle ActualSmoothNormalFrameApproximation
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

#check ContinuousLinearMap.inverse_equiv
#check ContinuousLinearMap.IsInvertible.inverse_apply_eq
#check ContMDiffAt.clm_apply
#check ContMDiffAt.comp_of_eq
#check contMDiffAt_subtype_iff
#check ContMDiffOn.contMDiffAt
#check ContMDiffAt.smul
#check Bundle.Trivialization.contMDiffAt_section_iff
#check Bundle.Trivialization.contMDiffOn
#check Homeomorph.toOpenPartialHomeomorph
#check Bundle.Trivialization
#print Bundle.Trivialization
end Poincare4D.ActualSmoothNormalTrivialization
