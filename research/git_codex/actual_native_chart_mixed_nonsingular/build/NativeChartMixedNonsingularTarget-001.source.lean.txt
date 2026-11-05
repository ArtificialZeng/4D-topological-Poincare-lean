import NativeChartMixedCoefficientTarget
import OriginalMixedTransportTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualNativeChartMixedNonsingular
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualOriginalMixedTransversality
open ActualNativeChartMixedCoefficient

/-- Actual native mixed transversality at the actual physical hit gives
both native and written fixed-chart matrix nonsingularity and a real unit.
No determinant, written-surjectivity or compatible-frame success is input. -/
def nativeChartMixedNonsingularTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (c : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞)
    (f g : ℂ → X)
    (_hf : ContMDiff IPlane JFour ∞ f) (_hg : ContMDiff IPlane JFour ∞ g)
    (x y : ℂ) (h : f x=g y) (_hc : f x∈c.source)
    (_htrans : PlaneMixedSurjectiveOn f g ({(x,y)} : Set (ℂ × ℂ))),
    (ActualIntersectionSign.jointMatrix
      (complexSheetMatrix (nativeChartPlaneFirst c f x))
      (complexSheetMatrix (nativeChartPlaneSecond c f g x y h))).det ≠ 0 ∧
    (nativeChartPlaneCoefficient c f g x y h=1 ∨
      nativeChartPlaneCoefficient c f g x y h= -1) ∧
    (ActualIntersectionSign.jointMatrix
      (complexSheetMatrix (fderiv ℝ (fun z=>c (f z)) x))
      (complexSheetMatrix (fderiv ℝ (fun z=>c (g z)) y))).det ≠ 0

end Poincare4D.ActualNativeChartMixedNonsingular
#print axioms Poincare4D.ActualNativeChartMixedNonsingular.nativeChartMixedNonsingularTarget
