import NativeSpherePositiveFrameCore
import NativeSpherePositiveFrameLiteral

noncomputable section
set_option autoImplicit false
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeSpherePositiveFrame
open DifferentialGeometry.Topology (CellBoundary)
open ActualSmoothMorseNormalProducts (E2)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel MixedSpace NativeMixedSurjectiveOn)
open ActualNativeChartGlobalSignBridge (orientedSpherePlaneCoefficient)
open ActualCompressionCapSign (positiveFrame)

theorem actual_sphere_positive_frame_exists : spherePositiveFrameExistsTarget :=
  spherePositiveFrameExistsTarget_holds

theorem actual_sphere_positive_frame_exists_literal :
∀ p : CellBoundary 3, ∃ u w : E2, positiveFrame p u w := actual_sphere_positive_frame_exists

theorem actual_oriented_sphere_plane_coefficient_frame_invariant : orientedSpherePlaneCoefficientFrameInvariantTarget :=
  orientedSpherePlaneCoefficientFrameInvariantTarget_holds

theorem actual_oriented_sphere_plane_coefficient_frame_invariant_literal :
∀ (X : Type) [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
  (S : CellBoundary 3 → X) (g : ℂ → X) (p : CellBoundary 3) (y : ℂ) (h : S p = g y)
  (r s u w : E2),
  positiveFrame p r s → positiveFrame p u w →
    orientedSpherePlaneCoefficient oX S g p y h u w =
      orientedSpherePlaneCoefficient oX S g p y h r s := actual_oriented_sphere_plane_coefficient_frame_invariant

theorem actual_native_sphere_plane_coefficient_common_unit : nativeSpherePlaneCoefficientCommonUnitTarget :=
  nativeSpherePlaneCoefficientCommonUnitTarget_holds

theorem actual_native_sphere_plane_coefficient_common_unit_literal :
∀ (X : Type) [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
  (S : CellBoundary 3 → X) (g : ℂ → X) (p : CellBoundary 3) (y : ℂ) (h : S p = g y)
  (_hS : MDifferentiableAt SphereModel JFour S p)
  (_hg : MDifferentiableAt IPlane JFour g y)
  (_hmix : NativeMixedSurjectiveOn g S ({(y, p)} : Set MixedSpace)),
  ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧
    ∀ u w : E2, positiveFrame p u w →
      orientedSpherePlaneCoefficient oX S g p y h u w = σ := actual_native_sphere_plane_coefficient_common_unit

#print axioms actual_sphere_positive_frame_exists
#print axioms actual_sphere_positive_frame_exists_literal
#print axioms actual_oriented_sphere_plane_coefficient_frame_invariant
#print axioms actual_oriented_sphere_plane_coefficient_frame_invariant_literal
#print axioms actual_native_sphere_plane_coefficient_common_unit
#print axioms actual_native_sphere_plane_coefficient_common_unit_literal
end Poincare4D.ActualNativeSpherePositiveFrame
