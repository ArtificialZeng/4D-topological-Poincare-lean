import UnitRectangleTransitionCore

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

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap : ℂ → X} {hc : ContMDiff IPlane JFour ∞ cap}
  {C0 : SmoothNormalCoordinateData cap hc UnitDisk}
  {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞}
  {theta0 : Circle} {beta : ℂ} {a : ℝ} {U : Set X}
  {E : PolarRoom cap c theta0 beta a U} {caller : ℝ} {m : ℤ}
  (L : UnitCapIntegerInsertionData E m caller) (Sec : UnitCapPrescribedSectionData L)
  (R : UnitCapRectangleCoordinatesData L Sec)
  (Mat : UnitCapRelativeNormalMatchingData C0 L Sec.sigma)

lemma rectTransition_joint : Continuous (fun p : Rect × ℂ=>rectTransition L Sec R Mat p.1 p.2) := by
  let e : Trivialization ℂ (π ℂ (NormalFiber L.capNew UnitDisk)) := Mat.integer.diskCoordinates
  let f : Rect × ℂ → NormalTotal L.capNew UnitDisk :=
    fun p=>⟨rectDisk L p.1,(R.Q p.1).symm p.2⟩
  have hf : Continuous f := R.inverse_joint
  have he : e.baseSet=univ := Mat.integer.disk_baseSet
  have hc : Continuous (e : NormalTotal L.capNew UnitDisk → UnitDisk × ℂ) :=
    common_full_trivialization_continuous e he
  have h : Continuous (fun p : Rect × ℂ=>(e (f p)).2) := (hc.comp hf).snd
  exact h.congr (fun p=>(rectTransition_value L Sec R Mat p.1 p.2).symm)

lemma rectTransition_operator_continuous :
    Continuous (fun q : Rect=>(rectTransition L Sec R Mat q : ℂ→L[ℝ]ℂ)) :=
  common_operator_of_joint (rectTransition L Sec R Mat) (rectTransition_joint L Sec R Mat)

lemma rectTransition_inverse_joint :
    Continuous (fun p : Rect × ℂ=>(rectTransition L Sec R Mat p.1).symm p.2) :=
  common_inverse_of_operator (rectTransition L Sec R Mat)
    (rectTransition_operator_continuous L Sec R Mat)

lemma rectTransition_det_continuous :
    Continuous (fun q : Rect=>LinearMap.det (rectTransition L Sec R Mat q : ℂ→ₗ[ℝ]ℂ)) :=
  common_det_of_operator (rectTransition L Sec R Mat)
    (rectTransition_operator_continuous L Sec R Mat)

lemma rectTransition_det_nonzero (q : Rect) :
    LinearMap.det (rectTransition L Sec R Mat q : ℂ→ₗ[ℝ]ℂ)≠0 :=
  common_det_nonzero (rectTransition L Sec R Mat q)
end Poincare4D.ActualUnitCapNativeRectangleIndex
#print axioms Poincare4D.ActualUnitCapNativeRectangleIndex.rectTransition_joint
#print axioms Poincare4D.ActualUnitCapNativeRectangleIndex.rectTransition_inverse_joint
