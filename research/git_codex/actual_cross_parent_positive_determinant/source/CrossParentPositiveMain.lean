import CrossParentBaseAngleCore
import CrossParentRadialCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualCrossParentPositiveDeterminant
open ThreeStageSmoothAtlas
open BoundaryPeriodicLocal (leftParameter rightParameter)
open GlobalSelfPlumbing (normalRadius)

/-- Equality with the original physical coordinate map, without changing its formula. -/
theorem cross_parent_factorization (negative : Bool) :
    crossParent negative = radialPolarStage ∘ angleStage negative ∘ baseStage negative ∘ sourceStage negative := by
  funext q
  simp only [crossParent,collarReal,sourceStage,baseStage,angleStage,radialPolarStage,
    Function.comp_apply, collarAngle, expI, lineMap_real]

/-- The full native real four-dimensional Jacobian sign on precisely the frozen depth guards. -/
theorem crossParentCoordinateOrientationTarget_holds : crossParentCoordinateOrientationTarget := by
  intro negative q hq hR
  let a := sourceStage negative q
  let b := baseStage negative a
  let c := angleStage negative b
  have had : a.2.im = -q.1.im := rfl
  have hbd : b.2.im = -q.1.im := rfl
  have hcd : c.2.im = -q.1.im := rfl
  have hd : 0 < -q.1.im := neg_pos.mpr hq
  have hA := source_stage_derivative negative q
  have hB := base_stage_det negative a (by rw [had]; exact ne_of_gt hd)
  have hC := angle_stage_det negative b (by rw [hbd]; exact ne_of_gt hd)
  have hD := radial_polar_det c (by rw [hcd]; exact hd)
  have hDc : 0 < LinearMap.det (fderiv ℝ radialPolarStage c).toLinearMap :=
    radial_polar_det_positive c (by rw [hcd]; exact hd) (by rw [hcd]; exact hR)
  have hAB := hB.1.comp q hA.differentiableAt
  have hABC := hC.1.comp q hAB
  rw [cross_parent_factorization]
  rw [fderiv_comp q hD.1 hABC, fderiv_comp q hC.1 hAB, fderiv_comp q hB.1 hA.differentiableAt]
  simp only [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
  change 0 < LinearMap.det (fderiv ℝ radialPolarStage c).toLinearMap *
    (LinearMap.det (fderiv ℝ (angleStage negative) b).toLinearMap *
      (LinearMap.det (fderiv ℝ (baseStage negative) a).toLinearMap *
        LinearMap.det (fderiv ℝ (sourceStage negative) q).toLinearMap))
  rw [hB.2,hC.2,source_stage_det]
  have hl : 0 < rightParameter negative-leftParameter negative :=
    sub_pos.mpr (BoundaryPeriodicLocal.left_lt_right negative)
  nlinarith

end Poincare4D.ActualCrossParentPositiveDeterminant
#print axioms Poincare4D.ActualCrossParentPositiveDeterminant.cross_parent_factorization
#print axioms Poincare4D.ActualCrossParentPositiveDeterminant.crossParentCoordinateOrientationTarget_holds
