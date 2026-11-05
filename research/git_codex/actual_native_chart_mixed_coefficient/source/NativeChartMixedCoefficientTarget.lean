import ActualIntersectionSignDerivative
import CapSignGerms
import MaskedCapSphereFeetMain

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped Manifold ContDiff
namespace Poincare4D.ActualNativeChartMixedCoefficient
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualFixedSheetTransverseStep (SphereModel)

/-- Literal oriented real order: Re(first), Im(first), Re(second), Im(second). -/
def complexPairCoordinates (z : ℂ × ℂ) : Fin 4 → ℝ :=
  ![z.1.re,z.1.im,z.2.re,z.2.im]

/-- The actual real columns in the oriented complex source basis (1,i). -/
def complexSheetMatrix (L : ℂ →L[ℝ] (ℂ × ℂ)) : ActualIntersectionSign.SheetMatrix :=
  Matrix.of fun i j => complexPairCoordinates (L (if j=0 then 1 else Complex.I)) i

def stdFirstSheetMatrix : ActualIntersectionSign.SheetMatrix :=
  complexSheetMatrix (ContinuousLinearMap.inl ℝ ℂ ℂ)

section NativeDefinitions
variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X]

/-- Native first derivative, represented in the actual fixed ambient chart. -/
def nativeChartPlaneFirst (c : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞)
    (f : ℂ → X) (x : ℂ) : ℂ →L[ℝ] (ℂ × ℂ) :=
  (mfderiv JFour ICoord c (f x)).comp (mfderiv IPlane JFour f x)

/-- Native second derivative equality-transported into the SAME physical fiber. -/
def nativeChartPlaneSecond (c : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞)
    (f g : ℂ → X) (x y : ℂ) (h : f x=g y) : ℂ →L[ℝ] (ℂ × ℂ) :=
  (mfderiv JFour ICoord c (f x)).comp
    ((ActualImmersionSelfPairs.tangentTransport h.symm).toContinuousLinearMap.comp
      (mfderiv IPlane JFour g y))

def nativeChartPlaneCoefficient (c : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞)
    (f g : ℂ → X) (x y : ℂ) (h : f x=g y) : ℤ :=
  ActualIntersectionSign.localSign (complexSheetMatrix (nativeChartPlaneFirst c f x))
    (complexSheetMatrix (nativeChartPlaneSecond c f g x y h))

def nativeChartSphereFirst (c : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞)
    (S : CellBoundary 3 → X) (p : CellBoundary 3) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] (ℂ × ℂ) :=
  (mfderiv JFour ICoord c (S p)).comp (mfderiv SphereModel JFour S p)

def nativeChartSphereSecond (c : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞)
    (S : CellBoundary 3 → X) (g : ℂ → X) (p : CellBoundary 3) (y : ℂ)
    (h : S p=g y) : ℂ →L[ℝ] (ℂ × ℂ) :=
  (mfderiv JFour ICoord c (S p)).comp
    ((ActualImmersionSelfPairs.tangentTransport h.symm).toContinuousLinearMap.comp
      (mfderiv IPlane JFour g y))

def nativeChartSphereFrameCoefficient
    (c : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞)
    (S : CellBoundary 3 → X) (g : ℂ → X) (p : CellBoundary 3) (y : ℂ)
    (h : S p=g y) (u w : EuclideanSpace ℝ (Fin 2)) : ℤ :=
  ActualIntersectionSign.localSign
    (Matrix.of fun i j => complexPairCoordinates
      (nativeChartSphereFirst c S p (if j=0 then u else w)) i)
    (complexSheetMatrix (nativeChartSphereSecond c S g p y h))
end NativeDefinitions

/-- Actual mfderiv/fiber-transport dictionary, followed by the genuine outward
sphere-to-complex cap orientation dictionary. No desired coefficient/transport
identity, frame compatibility, global orientation or new-cap reflection is input. -/
def nativeChartMixedCoefficientTarget : Prop :=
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
      nativeChartPlaneCoefficient c f g (CompressionSphere.capCoord p) y h)

end Poincare4D.ActualNativeChartMixedCoefficient
#print axioms Poincare4D.ActualNativeChartMixedCoefficient.nativeChartMixedCoefficientTarget
