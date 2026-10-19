import Poincare4D.PlumbingPushOffLocalSigns
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! The genuine polynomial normal germ and its actual real derivative.
These formulas do not identify this polynomial with a global section. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.NormalSectionLocalIndices
open Set Metric Topology
open KinkyPlumbing
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule AddCommGroup.toAddCommMonoid

/-- Actual real-linear complex multiplication. -/
def complexMul (a : Plane) : Plane →L[ℝ] Plane := a • ContinuousLinearMap.id ℝ Plane
@[simp] theorem complexMul_apply (a z : Plane) : complexMul a z=a*z := rfl

theorem det_complexMul (a : Plane) : (complexMul a).toLinearMap.det=‖a‖^2 := by
  have hm : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI (complexMul a).toLinearMap=
      (!![a.re,-a.im;a.im,a.re] : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [LinearMap.toMatrix_apply,complexMul,Complex.coe_basisOneI,Complex.coe_basisOneI_repr]
  rw [←LinearMap.det_toMatrix Complex.basisOneI,hm,Matrix.det_fin_two_of,←Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply]

def polynomial (z : Plane) : Plane := (z^2+(9/4:Plane))/9

def zeroPoint (b : Bool) : Plane := if b then (3/2:Plane)*Complex.I else -(3/2:Plane)*Complex.I

def normalGraph (negative : Bool) (w z : Plane) : Plane :=
  w*planeTwist (!negative) (polynomial z)

def normalDerivative (negative : Bool) (w z : Plane) : Plane →L[ℝ] Plane :=
  (complexMul w).comp ((planeTwist (!negative)).toContinuousLinearMap.comp (complexMul (2*z/9)))

theorem hasFDerivAt_polynomial (z : Plane) : HasFDerivAt polynomial (complexMul (2*z/9)) z := by
  have h:=(((hasFDerivAt_id (𝕜:=ℝ) z).mul (hasFDerivAt_id z)).add_const (9/4:Plane)).mul_const ((9:Plane)⁻¹)
  convert h using 1
  · funext v
    simp [polynomial,pow_two,div_eq_mul_inv]
  · apply ContinuousLinearMap.ext
    intro v
    simp [complexMul,div_eq_mul_inv]
    ring

theorem hasFDerivAt_normalGraph (negative : Bool) (w z : Plane) :
    HasFDerivAt (normalGraph negative w) (normalDerivative negative w z) z := by
  change HasFDerivAt (fun x=>w*planeTwist (!negative) (polynomial x))
    ((complexMul w).comp ((planeTwist (!negative)).toContinuousLinearMap.comp (complexMul (2*z/9)))) z
  have h1:=(planeTwist (!negative)).toContinuousLinearMap.hasFDerivAt.comp z (hasFDerivAt_polynomial z)
  have h2:=(complexMul w).hasFDerivAt.comp z h1
  convert h2 using 1
  funext x
  rfl

@[simp] theorem fderiv_normalGraph (negative : Bool) (w z : Plane) :
    fderiv ℝ (normalGraph negative w) z=normalDerivative negative w z :=
  (hasFDerivAt_normalGraph negative w z).fderiv

theorem norm_polynomial_derivative_zero (b : Bool) :
    ‖(2*zeroPoint b/9:Plane)‖^2=(1:ℝ)/9 := by
  cases b <;> norm_num [zeroPoint,norm_div,norm_mul]

theorem det_normalDerivative_zero (negative b : Bool) (w : Plane) :
    (normalDerivative negative w (zeroPoint b)).toLinearMap.det=
      if negative then ‖w‖^2/9 else -(‖w‖^2/9) := by
  change LinearMap.det ((complexMul w).toLinearMap.comp
    ((planeTwist (!negative)).toLinearMap.comp (complexMul (2*zeroPoint b/9)).toLinearMap))=_
  rw [LinearMap.det_comp,LinearMap.det_comp,det_complexMul,det_complexMul,
    det_planeTwist,norm_polynomial_derivative_zero]
  cases negative <;> norm_num <;> ring

@[simp] theorem polynomial_zeroPoint (b : Bool) : polynomial (zeroPoint b)=0 := by
  cases b <;> norm_num [polynomial,zeroPoint,mul_pow,Complex.I_sq]

@[simp] theorem normalGraph_zeroPoint (negative b : Bool) (w : Plane) :
    normalGraph negative w (zeroPoint b)=0 := by
  simp [normalGraph]

end Poincare4D.NormalSectionLocalIndices
