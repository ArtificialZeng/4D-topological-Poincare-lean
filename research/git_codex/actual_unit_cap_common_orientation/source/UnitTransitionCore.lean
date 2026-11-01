import UnitCommonOrientationTarget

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

/-- Genuine global fibre coordinate equivalence AFTER the actual native Q inverse. -/
def unitTransition (u : Arc) : ℂ ≃L[ℝ] ℂ := by
  letI := Mat.integer.disk_linear
  have hz : bottomDisk L u∈Mat.integer.diskCoordinates.baseSet := by
    rw [Mat.integer.disk_baseSet]
    trivial
  exact ((Bot.Q u).symm.trans
    (Mat.integer.diskCoordinates.linearEquivAt ℝ (bottomDisk L u) hz)).toContinuousLinearEquiv

#check unitTransition

lemma unitTransition_value (u : Arc) (w : ℂ) :
    unitTransition L Sec Bot Mat u w=
      (Mat.integer.diskCoordinates ⟨bottomDisk L u,(Bot.Q u).symm w⟩).2 := by
  let := Mat.integer.disk_linear
  exact Mat.integer.diskCoordinates.linearEquivAt_apply (R:=ℝ) (bottomDisk L u)
    (by rw [Mat.integer.disk_baseSet];trivial) ((Bot.Q u).symm w)


end Poincare4D.ActualUnitCapCommonOrientation
#print axioms Poincare4D.ActualUnitCapCommonOrientation.unitTransition_value
