import NativeSpherePositiveFrameTarget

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

theorem spherePositiveFrameExistsTarget_iff_literal :
    spherePositiveFrameExistsTarget ↔
      (∀ p : CellBoundary 3, ∃ u w : E2, positiveFrame p u w) := Iff.rfl

theorem orientedSpherePlaneCoefficientFrameInvariantTarget_iff_literal :
    orientedSpherePlaneCoefficientFrameInvariantTarget ↔
      (∀ (X : Type) [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
  (S : CellBoundary 3 → X) (g : ℂ → X) (p : CellBoundary 3) (y : ℂ) (h : S p = g y)
  (r s u w : E2),
  positiveFrame p r s → positiveFrame p u w →
    orientedSpherePlaneCoefficient oX S g p y h u w =
      orientedSpherePlaneCoefficient oX S g p y h r s) := Iff.rfl

theorem nativeSpherePlaneCoefficientCommonUnitTarget_iff_literal :
    nativeSpherePlaneCoefficientCommonUnitTarget ↔
      (∀ (X : Type) [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
  (S : CellBoundary 3 → X) (g : ℂ → X) (p : CellBoundary 3) (y : ℂ) (h : S p = g y)
  (_hS : MDifferentiableAt SphereModel JFour S p)
  (_hg : MDifferentiableAt IPlane JFour g y)
  (_hmix : NativeMixedSurjectiveOn g S ({(y, p)} : Set MixedSpace)),
  ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧
    ∀ u w : E2, positiveFrame p u w →
      orientedSpherePlaneCoefficient oX S g p y h u w = σ) := Iff.rfl

#print axioms spherePositiveFrameExistsTarget_iff_literal
#print axioms orientedSpherePlaneCoefficientFrameInvariantTarget_iff_literal
#print axioms nativeSpherePlaneCoefficientCommonUnitTarget_iff_literal
end Poincare4D.ActualNativeSpherePositiveFrame
