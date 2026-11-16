import B2SBirthHessian
noncomputable section
set_option autoImplicit false
open scoped Manifold ContDiff
open Set
namespace Poincare4D.B2S
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse

theorem birth_index_two {r : ℝ} (hr : 0 < r) :
    morseIndex 𝓘(ℝ,E5) (birth (3*r^2)) (axis r) = 2 := by
  unfold morseIndex hessianAt
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq]
  rw [birth_hessian, QuadraticForm.sigNeg_weightedSumSquares]
  have he : {i : Fin 5 | (![6*(axis r) 0,-2,-2,2,2] : Fin 5 → ℝ) i < 0} = {1,2} := by
    ext i
    (fin_cases i <;> norm_num [axis]); linarith
  rw [he]
  norm_num

theorem birth_index_three {r : ℝ} (hr : 0 < r) :
    morseIndex 𝓘(ℝ,E5) (birth (3*r^2)) (axis (-r)) = 3 := by
  unfold morseIndex hessianAt
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq]
  rw [birth_hessian, QuadraticForm.sigNeg_weightedSumSquares]
  have he : {i : Fin 5 | (![6*(axis (-r)) 0,-2,-2,2,2] : Fin 5 → ℝ) i < 0} = {0,1,2} := by
    ext i
    (fin_cases i <;> norm_num [axis]); linarith
  rw [he]
  norm_num
end Poincare4D.B2S
