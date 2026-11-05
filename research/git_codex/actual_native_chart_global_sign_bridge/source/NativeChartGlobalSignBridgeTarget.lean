import NativeChartMixedCoefficientMain
import NativeOrientationTarget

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

section NativeDefinitions
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

def sphereNativeColumns (S : CellBoundary 3 → X) (p : CellBoundary 3)
    (u w : EuclideanSpace ℝ (Fin 2)) : SheetMatrix :=
  Matrix.of fun i j => euclideanCoordinates4
    (mfderiv SphereModel JFour S p (if j=0 then u else w)) i

def planeNativeColumns (S : CellBoundary 3 → X) (g : ℂ → X)
    (p : CellBoundary 3) (y : ℂ) (h : S p=g y) : SheetMatrix :=
  Matrix.of fun i j => euclideanCoordinates4
    ((ActualImmersionSelfPairs.tangentTransport h.symm).toContinuousLinearMap
      (mfderiv IPlane JFour g y (if j=0 then (1:ℂ) else Complex.I))) i

def orientedSpherePlaneCoefficient
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (S : CellBoundary 3 → X) (g : ℂ → X)
    (p : CellBoundary 3) (y : ℂ) (h : S p=g y)
    (u w : EuclideanSpace ℝ (Fin 2)) : ℤ :=
  nativeOrientationCorrection oX (S p) *
    localSign (sphereNativeColumns S p u w) (planeNativeColumns S g p y h)

def actualChartMatrix
    (c : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞) (x : X) : AmbientMatrix :=
  Matrix.of fun i j => complexPairCoordinates
    (mfderiv JFour ICoord c x (euclideanCoordinates4.symm (Pi.single j 1))) i

def actualChartOrientationGauge
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (c : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞) (x : X) : ℤ :=
  nativeOrientationCorrection oX x *
    ((SignType.sign (actualChartMatrix c x).det : SignType) : ℤ)

end NativeDefinitions

/-- Exact computed native global coefficient bridge, with no successful sign,
determinant or continuity input. -/
def nativeChartGlobalSignBridgeTarget : Prop :=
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

end Poincare4D.ActualNativeChartGlobalSignBridge
#print axioms Poincare4D.ActualNativeChartGlobalSignBridge.nativeChartGlobalSignBridgeTarget
