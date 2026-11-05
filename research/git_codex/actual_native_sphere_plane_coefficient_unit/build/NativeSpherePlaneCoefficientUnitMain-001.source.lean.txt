import NativeSpherePlaneCoefficientUnitCore
import NativeSpherePlaneCoefficientUnitLiteral

noncomputable section
set_option autoImplicit false
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeSpherePlaneCoefficientUnit
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel MixedSpace NativeMixedSurjectiveOn)
open ActualNativeChartGlobalSignBridge (orientedSpherePlaneCoefficient)
open ActualCompressionCapSign (positiveFrame)

theorem actual_native_sphere_plane_coefficient_unit : nativeSpherePlaneCoefficientUnitTarget :=
  nativeSpherePlaneCoefficientUnitTarget_holds

theorem actual_native_sphere_plane_coefficient_unit_literal :
∀ (X : Type) [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
  (S : CellBoundary 3 → X) (g : ℂ → X) (p : CellBoundary 3) (y : ℂ) (h : S p = g y)
  (_hS : MDifferentiableAt SphereModel JFour S p)
  (_hg : MDifferentiableAt IPlane JFour g y)
  (_hmix : NativeMixedSurjectiveOn g S ({(y, p)} : Set MixedSpace))
  (u w : EuclideanSpace ℝ (Fin 2)) (_hframe : positiveFrame p u w),
  orientedSpherePlaneCoefficient oX S g p y h u w = 1 ∨
    orientedSpherePlaneCoefficient oX S g p y h u w = -1 := actual_native_sphere_plane_coefficient_unit

#print axioms actual_native_sphere_plane_coefficient_unit
#print axioms actual_native_sphere_plane_coefficient_unit_literal
end Poincare4D.ActualNativeSpherePlaneCoefficientUnit
