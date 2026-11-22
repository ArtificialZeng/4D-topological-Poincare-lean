import B2SBirthIndex

noncomputable section
set_option autoImplicit false
open Set
open scoped Manifold ContDiff
namespace Poincare4D.B2S.ZeroOne
open Poincare4D.B2S
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse

def birth (s : ℝ) (x : E5) : ℝ :=
  x 0 ^ 3 - s * x 0 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2

def birthD (s : ℝ) (x : E5) : E5 →L[ℝ] ℝ :=
  (3*x 0^2-s) • ContinuousLinearMap.proj 0 +
  (2*x 1) • ContinuousLinearMap.proj 1 +
  (2*x 2) • ContinuousLinearMap.proj 2 +
  (2*x 3) • ContinuousLinearMap.proj 3 +
  (2*x 4) • ContinuousLinearMap.proj 4

theorem hasFDerivAt_birth (s : ℝ) (x : E5) : HasFDerivAt (birth s) (birthD s x) x := by
  have h0 : HasFDerivAt (fun y : E5 => y 0) (ContinuousLinearMap.proj 0) x :=
    (ContinuousLinearMap.proj 0 : E5 →L[ℝ] ℝ).hasFDerivAt
  have h1 : HasFDerivAt (fun y : E5 => y 1) (ContinuousLinearMap.proj 1) x :=
    (ContinuousLinearMap.proj 1 : E5 →L[ℝ] ℝ).hasFDerivAt
  have h2 : HasFDerivAt (fun y : E5 => y 2) (ContinuousLinearMap.proj 2) x :=
    (ContinuousLinearMap.proj 2 : E5 →L[ℝ] ℝ).hasFDerivAt
  have h3 : HasFDerivAt (fun y : E5 => y 3) (ContinuousLinearMap.proj 3) x :=
    (ContinuousLinearMap.proj 3 : E5 →L[ℝ] ℝ).hasFDerivAt
  have h4 : HasFDerivAt (fun y : E5 => y 4) (ContinuousLinearMap.proj 4) x :=
    (ContinuousLinearMap.proj 4 : E5 →L[ℝ] ℝ).hasFDerivAt
  convert (((((h0.pow 3).sub (h0.const_mul s)).add (h1.pow 2)).add (h2.pow 2)).add
    (h3.pow 2)).add (h4.pow 2) using 1
  all_goals first | rfl | (ext v; simp [birthD]; ring)

theorem fderiv_birth (s : ℝ) (x : E5) : fderiv ℝ (birth s) x = birthD s x :=
  (hasFDerivAt_birth s x).fderiv

theorem birth_smooth (s : ℝ) : ContDiff ℝ ∞ (birth s) := by
  unfold birth
  fun_prop

def birthDD (x : E5) : E5 →L[ℝ] (E5 →L[ℝ] ℝ) :=
  (6*x 0) • (ContinuousLinearMap.proj 0).smulRight (ContinuousLinearMap.proj 0) +
  2 • (ContinuousLinearMap.proj 1).smulRight (ContinuousLinearMap.proj 1) +
  2 • (ContinuousLinearMap.proj 2).smulRight (ContinuousLinearMap.proj 2) +
  2 • (ContinuousLinearMap.proj 3).smulRight (ContinuousLinearMap.proj 3) +
  2 • (ContinuousLinearMap.proj 4).smulRight (ContinuousLinearMap.proj 4)

theorem hasFDerivAt_birthD (s : ℝ) (x : E5) : HasFDerivAt (birthD s) (birthDD x) x := by
  have h0 : HasFDerivAt (fun y : E5 => y 0) (ContinuousLinearMap.proj 0) x :=
    (ContinuousLinearMap.proj 0 : E5 →L[ℝ] ℝ).hasFDerivAt
  have h1 : HasFDerivAt (fun y : E5 => y 1) (ContinuousLinearMap.proj 1) x :=
    (ContinuousLinearMap.proj 1 : E5 →L[ℝ] ℝ).hasFDerivAt
  have h2 : HasFDerivAt (fun y : E5 => y 2) (ContinuousLinearMap.proj 2) x :=
    (ContinuousLinearMap.proj 2 : E5 →L[ℝ] ℝ).hasFDerivAt
  have h3 : HasFDerivAt (fun y : E5 => y 3) (ContinuousLinearMap.proj 3) x :=
    (ContinuousLinearMap.proj 3 : E5 →L[ℝ] ℝ).hasFDerivAt
  have h4 : HasFDerivAt (fun y : E5 => y 4) (ContinuousLinearMap.proj 4) x :=
    (ContinuousLinearMap.proj 4 : E5 →L[ℝ] ℝ).hasFDerivAt
  have d0 := (((h0.pow 2).const_mul 3).sub_const s).smul_const
    (ContinuousLinearMap.proj 0 : E5 →L[ℝ] ℝ)
  have d1 := (h1.const_mul 2).smul_const (ContinuousLinearMap.proj 1 : E5 →L[ℝ] ℝ)
  have d2 := (h2.const_mul 2).smul_const (ContinuousLinearMap.proj 2 : E5 →L[ℝ] ℝ)
  have d3 := (h3.const_mul 2).smul_const (ContinuousLinearMap.proj 3 : E5 →L[ℝ] ℝ)
  have d4 := (h4.const_mul 2).smul_const (ContinuousLinearMap.proj 4 : E5 →L[ℝ] ℝ)
  convert (((d0.add d1).add d2).add d3).add d4 using 1
  all_goals first | rfl | (ext v w; simp [birthDD]; ring)

theorem birth_second (s : ℝ) (x v w : E5) :
    fderiv ℝ (fderiv ℝ (birth s)) x v w =
      6*x 0*v 0*w 0 + 2*v 1*w 1 + 2*v 2*w 2 + 2*v 3*w 3 + 2*v 4*w 4 := by
  have he : fderiv ℝ (birth s) = birthD s := funext (fderiv_birth s)
  rw [he,(hasFDerivAt_birthD s x).fderiv]
  simp [birthDD]
  ring

theorem birth_hessian (s : ℝ) (x : E5) :
    chartHessianAt (birth s) x =
      QuadraticMap.weightedSumSquares ℝ (![6*x 0,2,2,2,2] : Fin 5 → ℝ) := by
  ext v
  change fderiv ℝ (fderiv ℝ (birth s)) x v v = _
  rw [birth_second]
  simp [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_succ]
  ring
theorem birth_index_zero {r : ℝ} (hr : 0 < r) :
    morseIndex 𝓘(ℝ,E5) (birth (3*r^2)) (axis r) = 0 := by
  unfold morseIndex hessianAt
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq]
  rw [birth_hessian, QuadraticForm.sigNeg_weightedSumSquares]
  have he : {i : Fin 5 | (![6*(axis r) 0,2,2,2,2] : Fin 5 → ℝ) i < 0} = ∅ := by
    ext i
    (fin_cases i <;> norm_num [axis]); linarith
  rw [he]
  norm_num

theorem birth_index_one {r : ℝ} (hr : 0 < r) :
    morseIndex 𝓘(ℝ,E5) (birth (3*r^2)) (axis (-r)) = 1 := by
  unfold morseIndex hessianAt
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq]
  rw [birth_hessian, QuadraticForm.sigNeg_weightedSumSquares]
  have he : {i : Fin 5 | (![6*(axis (-r)) 0,2,2,2,2] : Fin 5 → ℝ) i < 0} = {0} := by
    ext i
    (fin_cases i <;> norm_num [axis]); linarith
  rw [he]
  norm_num
end Poincare4D.B2S.ZeroOne
