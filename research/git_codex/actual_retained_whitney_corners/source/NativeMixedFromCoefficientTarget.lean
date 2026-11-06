import NativeSpherePlaneCoefficientUnitMain

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Manifold ContDiff
namespace Poincare4D.ActualRetainedWhitneyCorners
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel MixedSpace NativeMixedSurjectiveOn)
open ActualNativeChartGlobalSignBridge (orientedSpherePlaneCoefficient)

/-- The actual nonzero signed coefficient recovers the native product
difference surjectivity at the very same physical intersection. -/
def nativeMixedFromCoefficientTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (S : CellBoundary 3 → X) (g : ℂ → X)
    (p : CellBoundary 3) (y : ℂ) (h : S p = g y)
    (u w : EuclideanSpace ℝ (Fin 2)),
    MDifferentiableAt SphereModel JFour S p → MDifferentiableAt IPlane JFour g y →
    orientedSpherePlaneCoefficient oX S g p y h u w ≠ 0 →
    NativeMixedSurjectiveOn g S ({(y,p)} : Set MixedSpace)

end Poincare4D.ActualRetainedWhitneyCorners
#print axioms Poincare4D.ActualRetainedWhitneyCorners.nativeMixedFromCoefficientTarget
