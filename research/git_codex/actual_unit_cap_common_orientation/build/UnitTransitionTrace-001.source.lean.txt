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

lemma unitTransition_native (u : Arc) (w : ActualUnitPolarTwistPatch.Four) :
    unitTransition L Sec Bot Mat u (multiReading m ((u : ℝ),0) w)=
      (Mat.integer.diskCoordinates ⟨bottomDisk L u,Submodule.Quotient.mk (Bot.A u w)⟩).2 := by
  have hQ : Bot.Q u (Submodule.Quotient.mk (Bot.A u w))=multiReading m ((u : ℝ),0) w := by
    rw [Bot.Q_mk,ContinuousLinearEquiv.symm_apply_apply]
  rw [unitTransition_value,←hQ,LinearEquiv.symm_apply_apply]

lemma unitTransition_boundary_trace (u : Arc) :
    (Mat.integer.loop (bottomTheta L u)).val=
      unitTransition L Sec Bot Mat u (bottomReading m (u : ℝ)) := by
  rw [Mat.integer.loop_value]
  change (Mat.integer.diskCoordinates ⟨bottomDisk L u,Sec.sigma.value (bottomTheta L u)⟩).2=_
  rw [unitTransition_value,←Bot.prescribed_reading u,LinearEquiv.symm_apply_apply]
end Poincare4D.ActualUnitCapCommonOrientation
#print axioms Poincare4D.ActualUnitCapCommonOrientation.unitTransition_boundary_trace
