import UnitTransitionJoint
import UnitLinearFamilyCore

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
open ActualUnitSourceComplementRetraction ActualFramingCoordinateNaturality
open ActualIntegerFrequencyQuotient ActualContinuousNormalDiskRounding

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap : ℂ → X} {hc : ContMDiff IPlane JFour ∞ cap}
  {C0 : SmoothNormalCoordinateData cap hc UnitDisk}
  {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞}
  {theta0 : Circle} {beta : ℂ} {a : ℝ} {U : Set X}
  {E : PolarRoom cap c theta0 beta a U} {caller : ℝ} {m : ℤ}
  (L : UnitCapIntegerInsertionData E m caller) (Sec : UnitCapPrescribedSectionData L)
  (Bot : UnitCapBottomCoordinatesData L Sec)
  (Mat : UnitCapRelativeNormalMatchingData C0 L Sec.sigma)

lemma unitTransition_operator_continuous :
    Continuous (fun u : Arc=>(unitTransition L Sec Bot Mat u : ℂ→L[ℝ]ℂ)) :=
  common_operator_of_joint (unitTransition L Sec Bot Mat) (unitTransition_joint L Sec Bot Mat)

lemma unitTransition_inverse_joint :
    Continuous (fun p : Arc × ℂ=>(unitTransition L Sec Bot Mat p.1).symm p.2) :=
  common_inverse_of_operator (unitTransition L Sec Bot Mat)
    (unitTransition_operator_continuous L Sec Bot Mat)

lemma unitTransition_det_continuous :
    Continuous (fun u : Arc=>LinearMap.det (unitTransition L Sec Bot Mat u : ℂ→ₗ[ℝ]ℂ)) :=
  common_det_of_operator (unitTransition L Sec Bot Mat)
    (unitTransition_operator_continuous L Sec Bot Mat)

lemma unitTransition_det_nonzero (u : Arc) :
    LinearMap.det (unitTransition L Sec Bot Mat u : ℂ→ₗ[ℝ]ℂ)≠0 :=
  common_det_nonzero (unitTransition L Sec Bot Mat u)
end Poincare4D.ActualUnitCapCommonOrientation
#print axioms Poincare4D.ActualUnitCapCommonOrientation.unitTransition_operator_continuous
#print axioms Poincare4D.ActualUnitCapCommonOrientation.unitTransition_inverse_joint
#print axioms Poincare4D.ActualUnitCapCommonOrientation.unitTransition_det_nonzero
