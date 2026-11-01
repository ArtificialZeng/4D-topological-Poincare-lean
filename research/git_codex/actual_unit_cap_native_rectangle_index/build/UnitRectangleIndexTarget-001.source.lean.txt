import UnitCommonOrientationMain
import UnitCapRectangleMain
import IntegerWholeBoundaryCore
import RectangleTransitionHomotopy

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitCapNativeRectangleIndex
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualImmersionNormalFrame
open ActualUnitBoundaryPolarRoom ActualUnitCapIntegerInsertion ActualUnitCapPrescribedSection
open ActualUnitCapNativeBottomCoordinates ActualUnitCapRelativeNormalMatching
open ActualUnitCapCommonOrientation ActualUnitCapNativeRectangleCoordinates
open ActualSmoothNormalTrivialization ActualIntegerFramingObstruction ActualNormalQuotientBundle
open ActualUnitSourceComplementRetraction ActualFramingCoordinateNaturality
open ActualIntegerFrequencyQuotient ActualTwistWholeBoundaryIndex ActualNativePatchBoundaryIndex

def rectCorner : Rect := ⟨(0,0),by norm_num [Rect,ClosedBoundaryTwistPatch.rectangle]⟩

/-- SAME actual L/Sec/R/Mat; the boundary value is a genuine native quotient
class read by the actual new global disk coordinates. -/
structure UnitRectangleIndexData
    {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    {cap : ℂ → X} {hc : ContMDiff IPlane JFour ∞ cap}
    {C0 : SmoothNormalCoordinateData cap hc UnitDisk}
    {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞}
    {theta0 : Circle} {beta : ℂ} {a : ℝ} {U : Set X}
    {E : PolarRoom cap c theta0 beta a U} {m : ℤ} {caller : ℝ}
    (L : UnitCapIntegerInsertionData E m caller) (Sec : UnitCapPrescribedSectionData L)
    (R : UnitCapRectangleCoordinatesData L Sec)
    (Mat : UnitCapRelativeNormalMatchingData C0 L Sec.sigma) (tau : ℝ) where
  T : Rect → ℂ ≃L[ℝ] ℂ
  value : ∀ q w,T q w=(Mat.integer.diskCoordinates ⟨rectDisk L q,(R.Q q).symm w⟩).2
  native : ∀ q v,(Mat.integer.diskCoordinates ⟨rectDisk L q,Submodule.Quotient.mk (R.A q v)⟩).2=
    T q (multiReading m q.val v)
  joint : Continuous (fun p : Rect × ℂ=>T p.1 p.2)
  operator_continuous : Continuous (fun q : Rect=>(T q : ℂ→L[ℝ]ℂ))
  inverse_joint : Continuous (fun p : Rect × ℂ=>(T p.1).symm p.2)
  det_continuous : Continuous (fun q : Rect=>LinearMap.det (T q : ℂ→ₗ[ℝ]ℂ))
  det_nonzero : ∀ q,LinearMap.det (T q : ℂ→ₗ[ℝ]ℂ)≠0
  bottom_compat : ∀ (Bot : UnitCapBottomCoordinatesData L Sec) u,
    T (bottomRect u)=unitTransition L Sec Bot Mat u
  corner_source : rectSource L rectCorner=leftSource theta0 L.P.epsilon
  b : Circle ≃ₜ frontier RectangleRadialExcision.rectangle
  boundary_formula : ∀ z,(b z).val=RectangleRadialExcision.boundaryPoint tau z
  loop : C(Circle,Punctured)
  loop_value : ∀ z,(loop z).val=(Mat.integer.diskCoordinates
    ⟨rectDisk L (boundaryBase b z),Submodule.Quotient.mk (R.A (boundaryBase b z) ClosedBoundaryTwistPatch.e1)⟩).2
  winding : integerWinding loop= -(orientationSign (T rectCorner))*m

def unitRectangleIndexChosenTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap : ℂ → X) (hc : ContMDiff IPlane JFour ∞ cap)
    (C0 : SmoothNormalCoordinateData cap hc UnitDisk)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (theta0 : Circle) (beta : ℂ) (a : ℝ) (U : Set X)
    (E : PolarRoom cap c theta0 beta a U) (m : ℤ) (caller : ℝ)
    (L : UnitCapIntegerInsertionData E m caller) (Sec : UnitCapPrescribedSectionData L)
    (R : UnitCapRectangleCoordinatesData L Sec)
    (Mat : UnitCapRelativeNormalMatchingData C0 L Sec.sigma) (tau : ℝ),
    0<tau → tau<1 → Nonempty (UnitRectangleIndexData L Sec R Mat tau)

/-- A real common family keeps EXACT common matrices/sign; every rectangle
supplier and every native boundary-index witness are produced internally. -/
structure UnitRectangleFamilyIndexData
    {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    {cap : ℂ → X} {hc : ContMDiff IPlane JFour ∞ cap}
    {C0 : SmoothNormalCoordinateData cap hc UnitDisk}
    {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞}
    {theta0 : Circle} {beta : ℂ} {a : ℝ} {U : Set X}
    {E : PolarRoom cap c theta0 beta a U} {caller : ℝ}
    (F : UnitCommonOrientationFamilyData C0 E caller) (tau : ℝ) where
  R : ∀ m,UnitCapRectangleCoordinatesData (F.L m) (F.Sec m)
  I : ∀ m,UnitRectangleIndexData (F.L m) (F.Sec m) (R m) (F.Match m) tau
  common_bottom : ∀ m u,(I m).T (bottomRect u)=F.common.T m u
  winding_common : ∀ m,integerWinding (I m).loop= -(F.common.s)*m

def unitRectangleIndexFamilyTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap : ℂ → X) (hc : ContMDiff IPlane JFour ∞ cap)
    (C0 : SmoothNormalCoordinateData cap hc UnitDisk)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (theta0 : Circle) (beta : ℂ) (a : ℝ) (U : Set X)
    (E : PolarRoom cap c theta0 beta a U) (caller : ℝ)
    (F : UnitCommonOrientationFamilyData C0 E caller) (tau : ℝ),
    0<tau → tau<1 → Nonempty (UnitRectangleFamilyIndexData F tau)

def unitRectangleIndexPrimitiveTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap : ℂ → X) (hc : ContMDiff IPlane JFour ∞ cap)
    (_himm : ∀ z∈UnitDisk,Injective (mfderiv IPlane JFour cap z))
    (_oldHint : ∀ z∈UnitDisk,JFour.IsInteriorPoint (cap z))
    (C0 : SmoothNormalCoordinateData cap hc UnitDisk)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (theta0 : Circle) (beta : ℂ) (a : ℝ) (U : Set X)
    (_hU : ∀ x∈U,JFour.IsInteriorPoint x)
    (E : PolarRoom cap c theta0 beta a U) (caller : ℝ),0<caller → 0<a →
    (∀ z : ℂ,|‖z‖-1|<a → cap z=c (z,beta)) →
    (∀ u : Circle,((u : ℂ),beta)∈c.source) →
    ∃ F : UnitCommonOrientationFamilyData C0 E caller,
      ∀ tau : ℝ,0<tau → tau<1 → Nonempty (UnitRectangleFamilyIndexData F tau)
end Poincare4D.ActualUnitCapNativeRectangleIndex
#print axioms Poincare4D.ActualUnitCapNativeRectangleIndex.unitRectangleIndexChosenTarget
#print axioms Poincare4D.ActualUnitCapNativeRectangleIndex.unitRectangleIndexFamilyTarget
#print axioms Poincare4D.ActualUnitCapNativeRectangleIndex.unitRectangleIndexPrimitiveTarget
