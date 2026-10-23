import TargetCurveRankCore

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Manifold ContDiff
namespace Poincare4D.ActualTargetCurveRankExclusion
open ManifoldRelativeImmersion ActualFixedSheetTransverseStep

theorem targetCurveRankExclusionTarget_holds : targetCurveRankExclusionTarget := by
  refine ⟨smooth_theta, range_theta, ?_⟩
  intro X _ _ _ β γ hβ hγ C hC
  exact target_curve_disjoint_of_native_mixed β γ hβ hγ C hC

end Poincare4D.ActualTargetCurveRankExclusion
