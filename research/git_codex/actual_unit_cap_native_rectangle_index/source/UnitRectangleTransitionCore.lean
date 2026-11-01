import UnitRectangleIndexTarget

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

/-- Genuine whole-rectangle native-to-global coordinate transition. -/
def rectTransition (q : Rect) : ℂ ≃L[ℝ]ℂ := by
  letI := Mat.integer.disk_linear
  have hz : rectDisk L q∈Mat.integer.diskCoordinates.baseSet := by
    rw [Mat.integer.disk_baseSet]
    trivial
  let lin : ℂ ≃ₗ[ℝ]ℂ := (R.Q q).symm.trans
    (Mat.integer.diskCoordinates.linearEquivAt ℝ (rectDisk L q) hz)
  exact lin.toContinuousLinearEquiv

lemma rectTransition_value (q : Rect) (w : ℂ) :
    rectTransition L Sec R Mat q w=
      (Mat.integer.diskCoordinates ⟨rectDisk L q,(R.Q q).symm w⟩).2 := by
  let := Mat.integer.disk_linear
  exact Mat.integer.diskCoordinates.linearEquivAt_apply (R:=ℝ) (rectDisk L q)
    (by rw [Mat.integer.disk_baseSet];trivial) ((R.Q q).symm w)

lemma rectTransition_native (q : Rect) (v : ActualUnitPolarTwistPatch.Four) :
    rectTransition L Sec R Mat q (multiReading m q.val v)=
      (Mat.integer.diskCoordinates ⟨rectDisk L q,Submodule.Quotient.mk (R.A q v)⟩).2 := by
  have hQ : R.Q q (Submodule.Quotient.mk (R.A q v))=multiReading m q.val v := by
    rw [R.Q_mk,ContinuousLinearEquiv.symm_apply_apply]
  rw [rectTransition_value,←hQ,LinearEquiv.symm_apply_apply]

lemma rectTransition_bottom (Bot : UnitCapBottomCoordinatesData L Sec) (u : Arc) :
    rectTransition L Sec R Mat (bottomRect u)=unitTransition L Sec Bot Mat u := by
  apply ContinuousLinearEquiv.ext
  funext w
  rw [rectTransition_value,unitTransition_value]
  change (Mat.integer.diskCoordinates ⟨bottomDisk L u,(R.Q (bottomRect u)).symm w⟩).2=
    (Mat.integer.diskCoordinates ⟨bottomDisk L u,(Bot.Q u).symm w⟩).2
  rw [R.Q_bottom_compat Bot u]
  rfl

lemma rectCorner_source : rectSource L rectCorner=leftSource theta0 L.P.epsilon :=
  bottom_left_source L L.P.epsilon rfl
end Poincare4D.ActualUnitCapNativeRectangleIndex
#print axioms Poincare4D.ActualUnitCapNativeRectangleIndex.rectTransition_native
#print axioms Poincare4D.ActualUnitCapNativeRectangleIndex.rectTransition_bottom
