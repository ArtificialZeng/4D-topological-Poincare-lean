import NativeChartMixedNonsingularNative
import NativeChartMixedNonsingularCoordinates
import NativeChartMixedCoefficientMain

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualNativeChartMixedNonsingular
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualOriginalMixedTransversality ActualNativeChartMixedCoefficient

/-- Actual old native mixed transversality supplies BOTH nonzero matrices
and the native coefficient unit; the written dictionary is genuinely reused. -/
theorem nativeChartMixedNonsingularTarget_holds : nativeChartMixedNonsingularTarget := by
  intro X _ _ _ _ c f g hf hg x y h hc htrans
  have hs := native_chart_difference_surjective X c f g hf hg x y h hc htrans
  have hn := complex_jointMatrix_det_ne_zero
    (nativeChartPlaneFirst c f x) (nativeChartPlaneSecond c f g x y h) hs
  have hu : nativeChartPlaneCoefficient c f g x y h=1 ∨
      nativeChartPlaneCoefficient c f g x y h= -1 :=
    ActualIntersectionSign.localSign_eq_one_or_neg_one _ _ hn
  refine ⟨hn,hu,?_⟩
  rw [←nativeChartPlaneFirst_eq_fderiv c f hf x hc,
    ←nativeChartPlaneSecond_eq_fderiv c f g hg x y h hc]
  exact hn

end Poincare4D.ActualNativeChartMixedNonsingular
#print axioms Poincare4D.ActualNativeChartMixedNonsingular.nativeChartMixedNonsingularTarget_holds
