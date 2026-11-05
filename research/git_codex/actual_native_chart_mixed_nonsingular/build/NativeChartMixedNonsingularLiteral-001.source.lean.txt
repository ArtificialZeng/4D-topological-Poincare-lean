import NativeChartMixedNonsingularTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualNativeChartMixedNonsingular
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualOriginalMixedTransversality
open ActualNativeChartMixedCoefficient

/-- Entire closed raw, with all three genuine conclusions written out. -/
def nativeChartMixedNonsingularLiteralTarget : Prop :=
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

theorem nativeChartMixedNonsingular_contract_iff :
    nativeChartMixedNonsingularTarget ↔ nativeChartMixedNonsingularLiteralTarget := Iff.rfl

end Poincare4D.ActualNativeChartMixedNonsingular
#print axioms Poincare4D.ActualNativeChartMixedNonsingular.nativeChartMixedNonsingular_contract_iff
