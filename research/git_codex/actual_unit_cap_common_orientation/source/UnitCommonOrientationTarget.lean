import UnitNormalMatchingMain
import UnitUniformMain
import UnitCapBottomTarget
import IntegerCommonOrientationCore
import NormalDiskRoundContinuous

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitCapCommonOrientation
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualImmersionNormalFrame
open ActualUnitBoundaryPolarRoom ActualUnitCapIntegerInsertion ActualUnitCapPrescribedSection
open ActualUnitCapNativeBottomCoordinates ActualUnitCapRelativeNormalMatching
open ActualSmoothNormalTrivialization ActualIntegerFramingObstruction
open ActualUnitSourceComplementRetraction ActualUnitSourcePolarCoordinates
open ActualFramingCoordinateNaturality ActualIntegerFrequencyQuotient

/-- Literal LEFT endpoint in the SAME clock, never the m-dependent midpoint. -/
def leftSource (theta0 : Circle) (epsilon : ℝ) : ℂ :=
  (theta0 : ℂ)*Complex.exp (-Complex.I*(epsilon : ℂ)/2)

structure UnitCommonOrientationData
    {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    {cap : ℂ → X} {hc : ContMDiff IPlane JFour ∞ cap}
    (C0 : SmoothNormalCoordinateData cap hc UnitDisk)
    {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞}
    {theta0 : Circle} {beta : ℂ} {a : ℝ} {U : Set X}
    {E : PolarRoom cap c theta0 beta a U} {caller : ℝ}
    (epsilon : ℝ) (L : ∀ m : ℤ,UnitCapIntegerInsertionData E m caller)
    (Sec : ∀ m,UnitCapPrescribedSectionData (L m))
    (Bot : ∀ m,UnitCapBottomCoordinatesData (L m) (Sec m))
    (Match : ∀ m,UnitCapRelativeNormalMatchingData C0 (L m) (Sec m).sigma) where
  T : ℤ → Arc → ℂ ≃L[ℝ] ℂ
  value : ∀ m u w,T m u w=
    ((Match m).integer.diskCoordinates
      ⟨bottomDisk (L m) u,((Bot m).Q u).symm w⟩).2
  operator_continuous : ∀ m,Continuous (fun u : Arc=>(T m u : ℂ→L[ℝ]ℂ))
  inverse_joint : ∀ m,Continuous (fun p : Arc × ℂ=>(T m p.1).symm p.2)
  det_continuous : ∀ m,Continuous (fun u : Arc=>LinearMap.det (T m u : ℂ→ₗ[ℝ]ℂ))
  det_nonzero : ∀ m u,LinearMap.det (T m u : ℂ→ₗ[ℝ]ℂ)≠0
  boundary_trace : ∀ m u,((Match m).integer.loop (bottomTheta (L m) u)).val=
    T m u (bottomReading m (u : ℝ))
  actual_left_source : ∀ m,bottomSource (L m) (0 : Arc)=leftSource theta0 epsilon
  actual_left_outside : ∀ m,bottomSource (L m) (0 : Arc)∉(L m).sourceChart '' patchInterior
  anchor : ∀ m,T m (0 : Arc)=T 0 (0 : Arc)
  s : ℤ
  sign_actual : s=orientationSign (T 0 (0 : Arc))
  sign_cases : s=1 ∨ s= -1
  common_sign : ∀ m u,orientationSign (T m u)=s

def unitCommonOrientationGivenTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap : ℂ → X) (hc : ContMDiff IPlane JFour ∞ cap)
    (C0 : SmoothNormalCoordinateData cap hc UnitDisk)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (theta0 : Circle) (beta : ℂ) (a : ℝ) (U : Set X)
    (E : PolarRoom cap c theta0 beta a U) (caller epsilon : ℝ),0<epsilon →
    ∀ (L : ∀ m : ℤ,UnitCapIntegerInsertionData E m caller),
      (∀ m,(L m).P.epsilon=epsilon) →
      ∀ (Sec : ∀ m,UnitCapPrescribedSectionData (L m))
        (Bot : ∀ m,UnitCapBottomCoordinatesData (L m) (Sec m))
        (Match : ∀ m,UnitCapRelativeNormalMatchingData C0 (L m) (Sec m).sigma),
        Nonempty (UnitCommonOrientationData C0 epsilon L Sec Bot Match)

structure UnitCommonOrientationFamilyData
    {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    {cap : ℂ → X} {hc : ContMDiff IPlane JFour ∞ cap}
    (C0 : SmoothNormalCoordinateData cap hc UnitDisk)
    {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞}
    {theta0 : Circle} {beta : ℂ} {a : ℝ} {U : Set X}
    (E : PolarRoom cap c theta0 beta a U) (caller : ℝ) where
  D : SourcePolarData theta0 a
  b : ℝ
  epsilon : ℝ
  b_pos : 0<b
  b_quarter : b≤1/4
  epsilon_pos : 0<epsilon
  epsilon_bound : epsilon<min caller b
  L : ∀ m : ℤ,UnitCapIntegerInsertionData E m caller
  fixed_D : ∀ m,(L m).D=D
  fixed_b : ∀ m,(L m).commonBound=b
  fixed_epsilon : ∀ m,(L m).P.epsilon=epsilon
  Sec : ∀ m,UnitCapPrescribedSectionData (L m)
  Bot : ∀ m,UnitCapBottomCoordinatesData (L m) (Sec m)
  Match : ∀ m,UnitCapRelativeNormalMatchingData C0 (L m) (Sec m).sigma
  common : UnitCommonOrientationData C0 epsilon L Sec Bot Match

/-- Genuine primitive family factory. Old/interior/collar feeds remain explicit;
all L/Sec/Bot/Match/native matrices/common sign are produced internally. -/
def unitCommonOrientationFamilyTarget : Prop :=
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
    Nonempty (UnitCommonOrientationFamilyData C0 E caller)
end Poincare4D.ActualUnitCapCommonOrientation
#print axioms Poincare4D.ActualUnitCapCommonOrientation.unitCommonOrientationGivenTarget
#print axioms Poincare4D.ActualUnitCapCommonOrientation.unitCommonOrientationFamilyTarget
