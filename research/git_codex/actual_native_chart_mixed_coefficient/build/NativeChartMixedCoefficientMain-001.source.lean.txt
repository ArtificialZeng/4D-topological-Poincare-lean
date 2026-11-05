import NativeChartMixedCoefficientCore

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped Manifold ContDiff
namespace Poincare4D.ActualNativeChartMixedCoefficient
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualFixedSheetTransverseStep (SphereModel)

/-- Actual native derivatives in one physical chart, with the genuine
outward-source sphere/complex cap dictionary for every positive frame. -/
theorem actual_native_chart_mixed_coefficient : nativeChartMixedCoefficientTarget :=
  nativeChartMixedCoefficientTarget_holds

/-- Complete visible expansion of BOTH clauses of the actual producer. -/
theorem actual_native_chart_mixed_coefficient_literal :
(∀ (X : Type) [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  (c : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞)
  (f g : ℂ → X)
  (_hf : ContMDiff IPlane JFour ∞ f) (_hg : ContMDiff IPlane JFour ∞ g)
  (x y : ℂ) (h : f x=g y) (_hc : f x∈c.source),
  nativeChartPlaneCoefficient c f g x y h =
    ActualIntersectionSign.localSign
      (complexSheetMatrix (fderiv ℝ (fun z=>c (f z)) x))
      (complexSheetMatrix (fderiv ℝ (fun z=>c (g z)) y))) ∧
(∀ (X : Type) [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  (c : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞)
  (f g : ℂ → X)
  (_hf : ContMDiff IPlane JFour ∞ f) (_hg : ContMDiff IPlane JFour ∞ g)
  (S : CellBoundary 3 → X) (p : CellBoundary 3) (y : ℂ)
  (_hdeep : CompressionSphere.sh p < -(1/2:ℝ) ∨
    (1/2:ℝ) < CompressionSphere.sh p)
  (_hGerm : S =ᶠ[𝓝 p] f ∘ CompressionSphere.capCoord)
  (h : f (CompressionSphere.capCoord p)=g y)
  (hS : S p=g y) (_hc : S p∈c.source)
  (u w : EuclideanSpace ℝ (Fin 2))
  (_hpositive : ActualCompressionCapSign.positiveFrame p u w),
  nativeChartSphereFrameCoefficient c S g p y hS u w =
    (if CompressionSphere.sh p<0 then (-1:ℤ) else 1) *
      nativeChartPlaneCoefficient c f g (CompressionSphere.capCoord p) y h) := actual_native_chart_mixed_coefficient

end Poincare4D.ActualNativeChartMixedCoefficient
#print axioms Poincare4D.ActualNativeChartMixedCoefficient.actual_native_chart_mixed_coefficient
#print axioms Poincare4D.ActualNativeChartMixedCoefficient.actual_native_chart_mixed_coefficient_literal
