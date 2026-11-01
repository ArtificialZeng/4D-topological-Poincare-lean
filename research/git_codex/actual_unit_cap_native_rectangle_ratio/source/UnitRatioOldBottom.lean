import UnitRatioOldReading
import UnitCapSectionRay
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitCapNativeRectangleRatio
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualImmersionNormalFrame
open ActualUnitBoundaryPolarRoom ActualUnitCapIntegerInsertion ActualUnitPolarTwistPatch
open ActualOriginalSameCapBoundaryFrame ActualUnitCapNativeBottomCoordinates ActualUnitCapNativeRectangleCoordinates
open ActualNormalQuotientBundle ActualSmoothNormalTrivialization ActualIntegerFramingObstruction ActualUnitCapPrescribedSection
open ActualDoublePointNormalForm ActualIntegerFrequencyTwistPatch
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap : ℂ → X} {hc : ContMDiff IPlane JFour ∞ cap}
  {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞}
  {theta0 : Circle} {beta : ℂ} {a : ℝ} {U : Set X}
  {E : PolarRoom cap c theta0 beta a U} {m : ℤ} {caller : ℝ}

lemma oldPoint_bottom (L : UnitCapIntegerInsertionData E m caller) (u : Arc) :
    oldPoint L (bottomRect u)=bottomPoint L u := by
  change centeredScale L.P.epsilon (ClosedBoundaryTwistPatch.straightBaseline ((u : ℝ),0))=
    centeredScale L.P.epsilon (multiPatch m ((u : ℝ),0))
  rw [multi_bottom]
  rfl

lemma old_bottom_column (M : MarkedBoundaryFrame cap c beta)
    (L : UnitCapIntegerInsertionData E m caller) (u : Arc) :
    oldA L (bottomRect u) ClosedBoundaryTwistPatch.e1=
      markedColumn cap c beta M.boundary_eq (bottomTheta L u) 0 := by
  have hbase : oldPrescribedRay c theta0 beta L.P.epsilon (u : ℝ) 0=cap (bottomSource L u) := by
    have hM : cap (bottomSource L u)=c (bottomSource L u,beta) := M.boundary_eq (bottomTheta L u)
    simpa only [oldPrescribedRay,bottomSource,mul_zero,Complex.ofReal_zero,add_zero] using hM.symm
  have hray := actual_old_ray_is_literal_column cap c theta0 beta L.P.epsilon (u : ℝ)
    M.boundary_eq (bottomTheta L u) rfl (bottom_c_source L u) hbase
  obtain ⟨he,hder,_hnot⟩ := L.P.prescribed_normal (u : ℝ) u.property
  have hscaled : (show NV from L.P.epsilon • markedColumn cap c beta M.boundary_eq (bottomTheta L u) 0)=
      L.P.epsilon • (show NV from oldA L (bottomRect u) ClosedBoundaryTwistPatch.e1) := by
    rw [←hray,transport_apply]
    have hnative := hder
    rw [transport_apply] at hnative
    have hp := congrArg (fun p : V4=>(show V4 →L[ℝ] NV from
      mfderiv ActualUnitPolarTwistPatch.sourceModel JFour E.chart p) ClosedBoundaryTwistPatch.e1)
        (oldPoint_bottom L u)
    exact hnative.trans (congrArg (fun v : NV=>L.P.epsilon • v)
      (hp.symm.trans (oldA_native L (bottomRect u) _).symm))
  exact ((smul_right_injective NV L.P.positive.ne') hscaled).symm

lemma oldReading_bottom (M : MarkedBoundaryFrame cap c beta)
    (Dold : ActualIntegerFramingData cap hc disk (Homeomorph.refl _) M.sigma)
    (L : UnitCapIntegerInsertionData E m caller) (u : Arc) :
    oldReading M Dold L (bottomRect u)=(Dold.loop (bottomTheta L u)).val := by
  rw [Dold.loop_value]
  change (Dold.diskCoordinates
    ⟨rectDisk L (bottomRect u),Submodule.Quotient.mk (oldA L (bottomRect u) ClosedBoundaryTwistPatch.e1)⟩).2=
    (Dold.diskCoordinates ⟨rectDisk L (bottomRect u),M.sigma.value (bottomTheta L u)⟩).2
  have hclass : (Submodule.Quotient.mk (oldA L (bottomRect u) ClosedBoundaryTwistPatch.e1) :
      DiskNormalQuotient cap (bottomSource L u))=M.sigma.value (bottomTheta L u) := by
    rw [old_bottom_column M L u,M.sigma_value]
  exact congrArg (fun q : DiskNormalQuotient cap (bottomSource L u)=>
    (Dold.diskCoordinates ⟨rectDisk L (bottomRect u),q⟩).2) hclass
end Poincare4D.ActualUnitCapNativeRectangleRatio
#print axioms Poincare4D.ActualUnitCapNativeRectangleRatio.oldReading_bottom
