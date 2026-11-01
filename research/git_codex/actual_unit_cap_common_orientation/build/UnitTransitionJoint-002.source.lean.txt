import UnitTransitionCore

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

/-- Full-base coordinate continuity uses the generic partial-homeomorphism API.
The specialized total-space `Trivialization.continuousOn` overload is avoided. -/
lemma common_full_trivialization_continuous
    {B F Z : Type*} [TopologicalSpace B] [TopologicalSpace F] [TopologicalSpace Z]
    {proj : Z → B} (e : Trivialization F proj) (he : e.baseSet=univ) :
    Continuous (e : Z → B × F) := by
  have hs : e.source=univ := by rw [e.source_eq,he,preimage_univ]
  rw [←continuousOn_univ,←hs]
  exact e.toOpenPartialHomeomorph.continuousOn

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

lemma unitTransition_joint : Continuous (fun p : Arc × ℂ=>unitTransition L Sec Bot Mat p.1 p.2) := by
  let e : Trivialization ℂ (π ℂ (ActualNormalQuotientBundle.NormalFiber L.capNew UnitDisk)) :=
    Mat.integer.diskCoordinates
  let f : Arc × ℂ → ActualNormalQuotientBundle.NormalTotal L.capNew UnitDisk :=
    fun p=>⟨bottomDisk L p.1,(Bot.Q p.1).symm p.2⟩
  have hf : Continuous f := Bot.inverse_joint
  have he : e.baseSet=univ := Mat.integer.disk_baseSet
  have hc : Continuous (e : ActualNormalQuotientBundle.NormalTotal L.capNew UnitDisk → UnitDisk × ℂ) :=
    common_full_trivialization_continuous e he
  have h : Continuous (fun p : Arc × ℂ=>(e (f p)).2) := (hc.comp hf).snd
  apply h.congr
  intro p
  exact (unitTransition_value L Sec Bot Mat p.1 p.2).symm

end Poincare4D.ActualUnitCapCommonOrientation
#print axioms Poincare4D.ActualUnitCapCommonOrientation.unitTransition_joint
