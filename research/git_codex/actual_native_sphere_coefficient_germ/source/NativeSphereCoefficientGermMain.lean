import NativeSphereCoefficientGermCore
import NativeSphereCoefficientGermLiteral

noncomputable section
set_option autoImplicit false
open Filter Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeSphereCoefficientGerm
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (JFour)
open ActualNativeChartGlobalSignBridge (orientedSpherePlaneCoefficient)

theorem actual_native_sphere_coefficient_germ : nativeSphereCoefficientGermTarget :=
  nativeSphereCoefficientGermTarget_holds

theorem actual_native_sphere_coefficient_germ_literal :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (S S0 : CellBoundary 3 → X) (g : ℂ → X) (p : CellBoundary 3) (y : ℂ)
    (h : S p = g y) (h0 : S0 p = g y) (_hGerm : S =ᶠ[𝓝 p] S0)
    (u w : EuclideanSpace ℝ (Fin 2)),
    orientedSpherePlaneCoefficient oX S g p y h u w =
      orientedSpherePlaneCoefficient oX S0 g p y h0 u w :=
  nativeSphereCoefficientGermTarget_iff_literal.mp actual_native_sphere_coefficient_germ

end Poincare4D.ActualNativeSphereCoefficientGerm
#print axioms Poincare4D.ActualNativeSphereCoefficientGerm.actual_native_sphere_coefficient_germ
#print axioms Poincare4D.ActualNativeSphereCoefficientGerm.actual_native_sphere_coefficient_germ_literal
