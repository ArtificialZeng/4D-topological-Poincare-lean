import Poincare4D.NormalPolynomialDerivative

/-! Actual ordered derivative frames for the polynomial normal graph and the
unperturbed horizontal core. The determinant identity is a real four-space
calculation, not a chosen definition of a local index. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.NormalSectionLocalIndices
open Set Metric Topology
open KinkyPlumbing
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule AddCommGroup.toAddCommMonoid

/-- Genuine block upper-triangular map used only to calculate a determinant. -/
def upperFrame (D : Plane →L[ℝ] Plane) : Ambient →L[ℝ] Ambient :=
  ((ContinuousLinearMap.fst ℝ Plane Plane)+(ContinuousLinearMap.snd ℝ Plane Plane)).prod
    (D.comp (ContinuousLinearMap.snd ℝ Plane Plane))

theorem det_upperFrame (D : Plane →L[ℝ] Plane) : (upperFrame D).toLinearMap.det=D.toLinearMap.det := by
  let b:=Complex.basisOneI.prod Complex.basisOneI
  have hm : LinearMap.toMatrix b b (upperFrame D).toLinearMap=
      Matrix.fromBlocks 1 1 0 (LinearMap.toMatrix Complex.basisOneI Complex.basisOneI D.toLinearMap) := by
    ext i j
    rcases i with i|i <;> rcases j with j|j <;>
      fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix_apply,b,upperFrame,Module.Basis.prod_apply,Matrix.fromBlocks]
  rw [←LinearMap.det_toMatrix b,hm,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,one_mul,
    LinearMap.det_toMatrix]

/-- Ordered graph-source and core-source tangent parameters. -/
def graphFrame (D : Plane →L[ℝ] Plane) : Ambient →L[ℝ] Ambient :=
  ((ContinuousLinearMap.id ℝ Plane).prod D).coprod leftBranch

theorem graphFrame_factorization (D : Plane →L[ℝ] Plane) :
    graphFrame D=(upperFrame D).comp (ContinuousLinearEquiv.prodComm ℝ Plane Plane).toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro p
  simp [graphFrame,upperFrame,leftBranch,add_comm]

theorem det_graphFrame (D : Plane →L[ℝ] Plane) :
    (graphFrame D).toLinearMap.det=D.toLinearMap.det := by
  rw [graphFrame_factorization]
  change LinearMap.det ((upperFrame D).toLinearMap.comp
    (ContinuousLinearEquiv.prodComm ℝ Plane Plane).toLinearMap)=_
  rw [LinearMap.det_comp,det_upperFrame,PlumbingPushOffLocalSigns.det_planeSwap,mul_one]

def graphMap (negative : Bool) (w z : Plane) : Ambient := (z,normalGraph negative w z)

theorem hasFDerivAt_graphMap (negative : Bool) (w z : Plane) :
    HasFDerivAt (graphMap negative w) ((ContinuousLinearMap.id ℝ Plane).prod
      (normalDerivative negative w z)) z :=
  (hasFDerivAt_id z).prodMk (hasFDerivAt_normalGraph negative w z)

@[simp] theorem fderiv_graphMap (negative : Bool) (w z : Plane) :
    fderiv ℝ (graphMap negative w) z=(ContinuousLinearMap.id ℝ Plane).prod
      (normalDerivative negative w z) := (hasFDerivAt_graphMap negative w z).fderiv

/-- This frame is literally assembled from the actual two map derivatives. -/
def graphCoreFrame (negative : Bool) (w z v : Plane) : Ambient →L[ℝ] Ambient :=
  (fderiv ℝ (graphMap negative w) z).coprod
    (fderiv ℝ (PlumbingPushOffLocalSigns.leftPushOff 0) v)

theorem graphCoreFrame_eq (negative : Bool) (w z v : Plane) :
    graphCoreFrame negative w z v=graphFrame (normalDerivative negative w z) := by
  simp [graphCoreFrame,graphFrame]

theorem det_graphCoreFrame_zero (negative b : Bool) (w v : Plane) :
    (graphCoreFrame negative w (zeroPoint b) v).toLinearMap.det=
      if negative then ‖w‖^2/9 else -(‖w‖^2/9) := by
  rw [graphCoreFrame_eq,det_graphFrame,det_normalDerivative_zero]

theorem determinant_magnitude_positive (w : Plane) (hw : w≠0) : 0<‖w‖^2/9 :=
  div_pos (sq_pos_of_pos (norm_pos_iff.mpr hw)) (by norm_num)

theorem det_graphCoreFrame_zero_ne (negative b : Bool) (w v : Plane) (hw : w≠0) :
    (graphCoreFrame negative w (zeroPoint b) v).toLinearMap.det≠0 := by
  rw [det_graphCoreFrame_zero]
  have hp:=determinant_magnitude_positive w hw
  cases negative <;> simp [ne_of_gt hp]

theorem bijective_graphCoreFrame_zero (negative b : Bool) (w v : Plane) (hw : w≠0) :
    Function.Bijective (graphCoreFrame negative w (zeroPoint b) v) := by
  let h : IsUnit (graphCoreFrame negative w (zeroPoint b) v).toLinearMap.det :=
    isUnit_iff_ne_zero.mpr (det_graphCoreFrame_zero_ne negative b w v hw)
  have hb:=(LinearMap.equivOfIsUnitDet h).bijective
  convert hb using 1
  funext p
  exact (LinearMap.equivOfIsUnitDet_apply h p).symm

/-- The graph and the actual horizontal core agree at this point. -/
theorem graphMap_zeroPoint (negative b : Bool) (w : Plane) :
    graphMap negative w (zeroPoint b)=leftBranch (zeroPoint b) := by
  simp [graphMap]

theorem det_intersectionFrame (negative b : Bool) (w : Plane) :
    (graphCoreFrame negative w (zeroPoint b) (zeroPoint b)).toLinearMap.det=
      if negative then ‖w‖^2/9 else -(‖w‖^2/9) :=
  det_graphCoreFrame_zero negative b w (zeroPoint b)

theorem bijective_intersectionFrame (negative b : Bool) (w : Plane) (hw : w≠0) :
    Function.Bijective (graphCoreFrame negative w (zeroPoint b) (zeroPoint b)) :=
  bijective_graphCoreFrame_zero negative b w (zeroPoint b) hw

end Poincare4D.NormalSectionLocalIndices
