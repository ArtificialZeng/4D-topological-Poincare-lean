import Poincare4D.KinkyPlumbing
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Basis.Prod

/-! Actual affine sheet push-offs and their ordered real four-dimensional
crossing derivatives. These are local coordinate calculations; no global
orientation, relative intersection number or zero-framing claim is made. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.PlumbingPushOffLocalSigns
open Set Metric Topology
open KinkyPlumbing
open scoped ContDiff

/-- Interchanging two real two-planes has positive real determinant. -/
theorem det_planeSwap :
    (ContinuousLinearEquiv.prodComm ℝ Plane Plane).toLinearMap.det=1 := by
  let b := (Complex.basisOneI.prod Complex.basisOneI).reindex (finSumFinEquiv : Fin 2⊕Fin 2≃Fin 4)
  have hm : LinearMap.toMatrix b b
      (ContinuousLinearEquiv.prodComm ℝ Plane Plane).toLinearMap=
      (!![0,0,1,0;0,0,0,1;1,0,0,0;0,1,0,0] : Matrix (Fin 4) (Fin 4) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [LinearMap.toMatrix_apply,b,Module.Basis.repr_reindex_apply,
        Module.Basis.reindex_apply,finSumFinEquiv,Fin.addCases]
  rw [←LinearMap.det_toMatrix b,hm]
  norm_num [Matrix.det_succ_row_zero,Matrix.det_fin_three,Matrix.det_fin_two,Matrix.det_fin_one,Fin.sum_univ_succ,Fin.succAbove]

/-- Both conjugated complex factors contribute their real sign; together
with the real two-plane swap their product is positive. -/
theorem det_signedSwap (negative : Bool) : (signedSwap negative).toLinearMap.det=1 := by
  change LinearMap.det
    (((planeTwist negative).toLinearMap.prodMap (planeTwist negative).toLinearMap).comp
      (ContinuousLinearEquiv.prodComm ℝ Plane Plane).toLinearMap)=1
  rw [LinearMap.det_comp,LinearMap.det_prodMap,det_planeTwist,det_planeSwap]
  cases negative <;> norm_num

def leftPushOff (w z : Plane) : Ambient := (z,w)
def rightPushOff (negative : Bool) (w z : Plane) : Ambient := signedSwap negative (z,w)

@[simp] theorem leftPushOff_apply (w z : Plane) : leftPushOff w z=(z,w) := rfl
@[simp] theorem rightPushOff_apply (negative : Bool) (w z : Plane) :
    rightPushOff negative w z=(planeTwist negative w,planeTwist negative z) := rfl

theorem hasFDerivAt_leftPushOff (w z : Plane) : HasFDerivAt (leftPushOff w) leftBranch z :=
  (hasFDerivAt_id z).prodMk (hasFDerivAt_const w z)

theorem hasFDerivAt_rightPushOff (negative : Bool) (w z : Plane) :
    HasFDerivAt (rightPushOff negative w) (rightBranch negative) z := by
  change HasFDerivAt (fun v=>(planeTwist negative w,planeTwist negative v)) (rightBranch negative) z
  exact (hasFDerivAt_const (planeTwist negative w) z).prodMk
    (planeTwist negative).toContinuousLinearMap.hasFDerivAt

@[simp] theorem fderiv_leftPushOff (w z : Plane) : fderiv ℝ (leftPushOff w) z=leftBranch :=
  (hasFDerivAt_leftPushOff w z).fderiv
@[simp] theorem fderiv_rightPushOff (negative : Bool) (w z : Plane) :
    fderiv ℝ (rightPushOff negative w) z=rightBranch negative :=
  (hasFDerivAt_rightPushOff negative w z).fderiv

theorem contDiff_leftPushOff (w : Plane) : ContDiff ℝ ∞ (leftPushOff w) :=
  contDiff_id.prodMk contDiff_const

theorem contDiff_rightPushOff (negative : Bool) (w : Plane) :
    ContDiff ℝ ∞ (rightPushOff negative w) := by
  change ContDiff ℝ ∞ (fun v=>(planeTwist negative w,planeTwist negative v))
  exact contDiff_const.prodMk (planeTwist negative).contDiff

@[simp] theorem leftPushOff_zero (z : Plane) : leftPushOff 0 z=leftBranch z := rfl
@[simp] theorem rightPushOff_zero (negative : Bool) (z : Plane) :
    rightPushOff negative 0 z=rightBranch negative z := by
  simp [rightPushOff,signedSwap_apply,rightBranch]

/-- Actual joint derivative columns, first from the pushed-off left sheet,
then from the original right sheet, with both source planes oriented by
Complex's existing real coordinates. -/
def leftFrame (negative : Bool) (w z v : Plane) : Ambient →L[ℝ] Ambient :=
  (fderiv ℝ (leftPushOff w) z).coprod (fderiv ℝ (rightPushOff negative 0) v)

/-- The reverse crossing uses the actual pushed-off right parametrization
followed by the original left parametrization; the order is retained. -/
def rightFrame (negative : Bool) (w z v : Plane) : Ambient →L[ℝ] Ambient :=
  (fderiv ℝ (rightPushOff negative w) z).coprod (fderiv ℝ (leftPushOff 0) v)

theorem leftFrame_eq (negative : Bool) (w z v : Plane) :
    leftFrame negative w z v=(crossingFrame negative).toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro p
  change fderiv ℝ (leftPushOff w) z p.1+fderiv ℝ (rightPushOff negative 0) v p.2=
    crossingFrame negative p
  rw [fderiv_leftPushOff,fderiv_rightPushOff,crossingFrame_apply]

theorem rightFrame_eq (negative : Bool) (w z v : Plane) :
    rightFrame negative w z v=((crossingFrame negative).trans (signedSwap negative)).toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro p
  simp [rightFrame,ContinuousLinearMap.coprod_apply,crossingFrame,signedSwap_apply,
    leftBranch_apply,rightBranch_apply]

theorem det_leftFrame (negative : Bool) (w z v : Plane) :
    (leftFrame negative w z v).toLinearMap.det=if negative then (-1:ℝ) else 1 := by
  rw [leftFrame_eq]
  exact det_crossingFrame negative

theorem det_rightFrame (negative : Bool) (w z v : Plane) :
    (rightFrame negative w z v).toLinearMap.det=if negative then (-1:ℝ) else 1 := by
  rw [rightFrame_eq]
  change LinearMap.det ((signedSwap negative).toLinearMap.comp (crossingFrame negative).toLinearMap)=_
  rw [LinearMap.det_comp,det_signedSwap,one_mul,det_crossingFrame]

theorem bijective_leftFrame (negative : Bool) (w z v : Plane) :
    Function.Bijective (leftFrame negative w z v) := by
  rw [leftFrame_eq]
  exact (crossingFrame negative).bijective

theorem bijective_rightFrame (negative : Bool) (w z v : Plane) :
    Function.Bijective (rightFrame negative w z v) := by
  rw [rightFrame_eq]
  exact ((crossingFrame negative).trans (signedSwap negative)).bijective

/-- The actual affine pushed-off sheet meets its opposite original sheet
at exactly these two source parameters. No transverse-surface predicate is
used to assume this intersection. -/
theorem leftPushOff_eq_opposite_iff (negative : Bool) (w z v : Plane) :
    leftPushOff w z=rightPushOff negative 0 v ↔ z=0 ∧ v=planeTwist negative w := by
  constructor
  · intro h
    have hz : z=0 := by simpa using congrArg Prod.fst h
    have hw : w=planeTwist negative v := by simpa using congrArg Prod.snd h
    refine ⟨hz,?_⟩
    rw [hw,planeTwist_involutive]
  · rintro ⟨rfl,rfl⟩
    simp

theorem rightPushOff_eq_opposite_iff (negative : Bool) (w z v : Plane) :
    rightPushOff negative w z=leftPushOff 0 v ↔ z=0 ∧ v=planeTwist negative w := by
  constructor
  · intro h
    have hz : planeTwist negative z=0 := by simpa using congrArg Prod.snd h
    have hw : planeTwist negative w=v := by simpa using congrArg Prod.fst h
    refine ⟨?_,hw.symm⟩
    have hh:=congrArg (planeTwist negative) hz
    simpa using hh
  · rintro ⟨rfl,rfl⟩
    simp

theorem det_leftIntersectionFrame (negative : Bool) (w : Plane) :
    (leftFrame negative w 0 (planeTwist negative w)).toLinearMap.det=
      if negative then (-1:ℝ) else 1 := det_leftFrame negative w 0 _

theorem det_rightIntersectionFrame (negative : Bool) (w : Plane) :
    (rightFrame negative w 0 (planeTwist negative w)).toLinearMap.det=
      if negative then (-1:ℝ) else 1 := det_rightFrame negative w 0 _

end Poincare4D.PlumbingPushOffLocalSigns
