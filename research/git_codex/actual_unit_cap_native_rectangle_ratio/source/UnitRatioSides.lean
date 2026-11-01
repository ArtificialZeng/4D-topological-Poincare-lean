import UnitRatioOldReading
import UnitRatioNewReading
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitCapNativeRectangleRatio
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualImmersionNormalFrame
open ActualUnitBoundaryPolarRoom ActualUnitCapIntegerInsertion ActualUnitPolarTwistPatch
open ActualOriginalSameCapBoundaryFrame ActualUnitCapNativeBottomCoordinates ActualUnitCapNativeRectangleCoordinates
open ActualNormalQuotientBundle ActualSmoothNormalTrivialization ActualIntegerFramingObstruction
open ActualUnitCapPrescribedSection ActualUnitCapRelativeNormalMatching ActualIntegerFrequencyTwistPatch ActualDoublePointNormalForm
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap : ℂ → X} {hc : ContMDiff IPlane JFour ∞ cap}
  {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞}
  {theta0 : Circle} {beta : ℂ} {a : ℝ} {U : Set X}
  {E : PolarRoom cap c theta0 beta a U} {m : ℤ} {caller : ℝ}

lemma sidePoint_old (L : UnitCapIntegerInsertionData E m caller)
    (q : NativeRect) (hs : threeSides q) : rectPoint L q=oldPoint L q := by
  have hq : q.val.1<1/4 ∨ 3/4<q.val.1 ∨ 1<q.val.2 := by
    rcases hs with hs|hs|hs
    · left;rw [hs];norm_num
    · right;left;rw [hs];norm_num
    · right;right;rw [hs];norm_num
  exact congrArg (centeredScale L.P.epsilon) (multi_fixed_germs m hq)

lemma sideA_transport (L : UnitCapIntegerInsertionData E m caller)
    (Sec : UnitCapPrescribedSectionData L) (R : UnitCapRectangleCoordinatesData L Sec)
    (q : NativeRect) (hs : threeSides q)
    (he : cap (rectSource L q)=L.capNew (rectSource L q)) (v : V4) :
    R.A q v=tangentTransport he (oldA L q v) := by
  have hn : (show NV from R.A q v)=
      mfderiv ActualUnitPolarTwistPatch.sourceModel JFour E.chart (rectPoint L q) v :=
    (R.A_actual q v).trans (transport_apply (rectBaseEq L q) _)
  have ho : (show NV from oldA L q v)=
      mfderiv ActualUnitPolarTwistPatch.sourceModel JFour E.chart (oldPoint L q) v :=
    oldA_native L q v
  have hp := congrArg (fun p : V4=>(show V4 →L[ℝ] NV from
    mfderiv ActualUnitPolarTwistPatch.sourceModel JFour E.chart p) v) (sidePoint_old L q hs)
  exact hn.trans (hp.trans (ho.symm.trans (transport_apply he _).symm))

lemma newReading_sides (M : MarkedBoundaryFrame cap c beta)
    (Dold : ActualIntegerFramingData cap hc disk (Homeomorph.refl _) M.sigma)
    (L : UnitCapIntegerInsertionData E m caller) (Sec : UnitCapPrescribedSectionData L)
    (Mat : UnitCapRelativeNormalMatchingData Dold.coordinates L Sec.sigma)
    (R : UnitCapRectangleCoordinatesData L Sec) (q : NativeRect) (hs : threeSides q) :
    newReading L Sec Mat R q=oldReading M Dold L q := by
  obtain ⟨he,hm⟩ := Mat.unchanged_matching (rectDisk L q) (R.side_outside q hs)
  calc
    _ = (Mat.integer.diskCoordinates ⟨rectDisk L q,
        Submodule.Quotient.mk (tangentTransport he (oldA L q ClosedBoundaryTwistPatch.e1))⟩).2 :=
      congrArg (fun v : TangentSpace JFour (L.capNew (rectSource L q))=>
        (Mat.integer.diskCoordinates ⟨rectDisk L q,Submodule.Quotient.mk v⟩).2)
        (sideA_transport L Sec R q hs he _)
    _ = (globalTrivialization Dold.coordinates
        ⟨⟨rectDisk L q,Dold.coordinates.room.contains (rectDisk L q).property⟩,
          Submodule.Quotient.mk (oldA L q ClosedBoundaryTwistPatch.e1)⟩).2 := (hm _).symm
    _ = _ := (oldReading_global M Dold L q).symm
end Poincare4D.ActualUnitCapNativeRectangleRatio
#print axioms Poincare4D.ActualUnitCapNativeRectangleRatio.newReading_sides
