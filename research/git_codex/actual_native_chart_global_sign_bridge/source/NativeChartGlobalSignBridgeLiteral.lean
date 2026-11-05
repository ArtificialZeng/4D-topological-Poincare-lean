import NativeChartGlobalSignBridgeTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualNativeChartGlobalSignBridge
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (JFour IPlane ICoord)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualNativeChartMixedCoefficient ActualNativeOrientationNextSpec
open ActualIntersectionSign ActualImmersionSelfPairs
open ActualSphereCoorientationIndex TransverseSphereIntersections

def nativeChartGlobalSignBridgeLiteralTarget : Prop :=
∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (c : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞),
    (∀ x : c.source,
      actualChartOrientationGauge oX c x.val=1 ∨
        actualChartOrientationGauge oX c x.val= -1) ∧
    IsLocallyConstant (fun x : c.source=>actualChartOrientationGauge oX c x.val) ∧
    ∀ (S : CellBoundary 3 → X) (g : ℂ → X)
      (p : CellBoundary 3) (y : ℂ) (h : S p=g y) (_hc : S p∈c.source)
      (u w : EuclideanSpace ℝ (Fin 2)),
      orientedSpherePlaneCoefficient oX S g p y h u w =
        actualChartOrientationGauge oX c (S p) *
          nativeChartSphereFrameCoefficient c S g p y h u w

theorem nativeChartGlobalSignBridge_contract_iff :
    nativeChartGlobalSignBridgeTarget ↔ nativeChartGlobalSignBridgeLiteralTarget := Iff.rfl

end Poincare4D.ActualNativeChartGlobalSignBridge
#print axioms Poincare4D.ActualNativeChartGlobalSignBridge.nativeChartGlobalSignBridge_contract_iff
