import SignedBeltDiskTarget
noncomputable section
set_option autoImplicit false
open Set Function Topology Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualSignedBeltDiskProof
open DifferentialGeometry.Topology
open Poincare4D.ActualSmoothMorseNormalProducts (E2)
open Poincare4D.ActualSignedBeltDisk

def mk2 (x y : ℝ) : E2 := WithLp.toLp 2 ![x, y]
@[simp] theorem mk2_apply_zero (x y : ℝ) : (mk2 x y) 0 = x := rfl
@[simp] theorem mk2_apply_one (x y : ℝ) : (mk2 x y) 1 = y := rfl
theorem eq_mk2 (v : E2) : v = mk2 (v 0) (v 1) := PiLp.ext fun i => by fin_cases i <;> rfl
theorem mk2_eq (x y : ℝ) : mk2 x y = x • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + y • EuclideanSpace.single 1 1 := by
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp [mk2]

def ent (A : E2 →L[ℝ] E2) (i j : Fin 2) : ℝ := (A (EuclideanSpace.single j 1)) i

theorem clm_apply_eq (A : E2 →L[ℝ] E2) (v : E2) :
    A v = mk2 (ent A 0 0 * v 0 + ent A 0 1 * v 1) (ent A 1 0 * v 0 + ent A 1 1 * v 1) := by
  have hv : v = v 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + v 1 • EuclideanSpace.single 1 1 := by
    conv_lhs => rw [eq_mk2 v]
    exact mk2_eq _ _
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul]
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp [ent] <;> ring

theorem det_eq_ent (A : E2 →L[ℝ] E2) :
    LinearMap.det (A : E2 →ₗ[ℝ] E2) = ent A 0 0 * ent A 1 1 - ent A 0 1 * ent A 1 0 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, ent]

example (B : E2 →L[ℝ] E2) (h : LinearMap.det (B : E2 →ₗ[ℝ] E2) ≠ 0) : True := by
  let Be : E2 ≃L[ℝ] E2 := (LinearMap.equivOfDetNeZero (B : E2 →ₗ[ℝ] E2) h).toContinuousLinearEquiv
  have : ∀ v, Be v = B v := fun v => rfl
  trivial

theorem norm_signedParameter (negative : Bool) (w : E2) : ‖signedParameter negative w‖ = ‖w‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp [signedParameter, Fin.sum_univ_two]
  cases negative <;> simp

end Poincare4D.ActualSignedBeltDiskProof
