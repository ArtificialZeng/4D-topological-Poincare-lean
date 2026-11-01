import UnitRectangleRatioTarget
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitCapNativeRectangleRatio
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualImmersionNormalFrame
open ActualUnitBoundaryPolarRoom ActualUnitCapIntegerInsertion ActualUnitCapPrescribedSection
open ActualUnitCapNativeBottomCoordinates ActualUnitCapNativeRectangleCoordinates ActualUnitCapRelativeNormalMatching
open ActualSmoothNormalTrivialization ActualIntegerFramingObstruction ActualOriginalSameCapBoundaryFrame
open ActualUnitCapCommonOrientation ActualNormalQuotientBundle ActualIntegerFrequencyQuotient

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap : ℂ → X} {hc : ContMDiff IPlane JFour ∞ cap}
  {C0 : SmoothNormalCoordinateData cap hc disk}
  {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞}
  {theta0 : Circle} {beta : ℂ} {a : ℝ} {U : Set X}
  {E : PolarRoom cap c theta0 beta a U} {m : ℤ} {caller : ℝ}
  (L : UnitCapIntegerInsertionData E m caller) (Sec : UnitCapPrescribedSectionData L)
  (Mat : UnitCapRelativeNormalMatchingData C0 L Sec.sigma) (R : UnitCapRectangleCoordinatesData L Sec)

def rectangleTransition (q : NativeRect) : ℂ ≃L[ℝ] ℂ := by
  letI := Mat.integer.disk_linear
  have hz : rectDisk L q∈Mat.integer.diskCoordinates.baseSet := by rw [Mat.integer.disk_baseSet];trivial
  exact ((R.Q q).symm.trans (Mat.integer.diskCoordinates.linearEquivAt ℝ (rectDisk L q) hz)).toContinuousLinearEquiv

lemma rectangleTransition_value (q : NativeRect) (w : ℂ) :
    rectangleTransition L Sec Mat R q w=(Mat.integer.diskCoordinates ⟨rectDisk L q,(R.Q q).symm w⟩).2 := by
  let := Mat.integer.disk_linear
  exact Mat.integer.diskCoordinates.linearEquivAt_apply (R:=ℝ) (rectDisk L q)
    (by rw [Mat.integer.disk_baseSet];trivial) ((R.Q q).symm w)

lemma rectangleTransition_joint : Continuous (fun p : NativeRect × ℂ=>rectangleTransition L Sec Mat R p.1 p.2) := by
  have he := common_full_trivialization_continuous Mat.integer.diskCoordinates Mat.integer.disk_baseSet
  have h := (he.comp R.inverse_joint).snd
  apply h.congr
  intro p
  exact (rectangleTransition_value L Sec Mat R p.1 p.2).symm

lemma rectangleTransition_native (q : NativeRect) (v : ActualUnitPolarTwistPatch.Four) :
    rectangleTransition L Sec Mat R q (multiReading m q.val v)=
      (Mat.integer.diskCoordinates ⟨rectDisk L q,Submodule.Quotient.mk (R.A q v)⟩).2 := by
  have hQ : R.Q q (Submodule.Quotient.mk (R.A q v))=multiReading m q.val v := by
    rw [R.Q_mk,ContinuousLinearEquiv.symm_apply_apply]
  rw [rectangleTransition_value,←hQ,LinearEquiv.symm_apply_apply]

def newReading (q : NativeRect) : ℂ :=
  (Mat.integer.diskCoordinates ⟨rectDisk L q,Submodule.Quotient.mk (R.A q ClosedBoundaryTwistPatch.e1)⟩).2

lemma newReading_continuous : Continuous (newReading L Sec Mat R) := by
  have hRead : Continuous (fun q : NativeRect=>multiReading m q.val ClosedBoundaryTwistPatch.e1) :=
    ((multiReading_continuous m).comp_continuous continuous_subtype_val (fun q=>q.property)).clm_apply continuous_const
  have h := (rectangleTransition_joint L Sec Mat R).comp (continuous_id.prodMk hRead)
  apply h.congr
  intro q
  exact rectangleTransition_native L Sec Mat R q ClosedBoundaryTwistPatch.e1

def actualNew : C(NativeRect,ℂ) := ⟨newReading L Sec Mat R,newReading_continuous L Sec Mat R⟩

lemma newReading_transition (q : NativeRect) :
    newReading L Sec Mat R q=rectangleTransition L Sec Mat R q (multiReading m q.val ClosedBoundaryTwistPatch.e1) :=
  (rectangleTransition_native L Sec Mat R q ClosedBoundaryTwistPatch.e1).symm

lemma newReading_bottom (u : Arc) :
    newReading L Sec Mat R (bottomRect u)=(Mat.integer.loop (bottomTheta L u)).val := by
  have hRead : R.Q (bottomRect u) (Submodule.Quotient.mk (R.A (bottomRect u) ClosedBoundaryTwistPatch.e1))=
      bottomReading m (u : ℝ) := by
    rw [R.Q_mk,ContinuousLinearEquiv.symm_apply_apply]
    exact bottom_reading_formula m (u : ℝ)
  have hclass := (R.Q (bottomRect u)).injective (hRead.trans (R.prescribed_bottom u).symm)
  rw [Mat.integer.loop_value]
  change (Mat.integer.diskCoordinates
    ⟨rectDisk L (bottomRect u),Submodule.Quotient.mk (R.A (bottomRect u) ClosedBoundaryTwistPatch.e1)⟩).2=
    (Mat.integer.diskCoordinates ⟨rectDisk L (bottomRect u),Sec.sigma.value (bottomTheta L u)⟩).2
  exact congrArg (fun q : DiskNormalQuotient L.capNew (bottomSource L u)=>
    (Mat.integer.diskCoordinates ⟨rectDisk L (bottomRect u),q⟩).2) hclass
end Poincare4D.ActualUnitCapNativeRectangleRatio
#print axioms Poincare4D.ActualUnitCapNativeRectangleRatio.rectangleTransition_joint
#print axioms Poincare4D.ActualUnitCapNativeRectangleRatio.newReading_bottom
