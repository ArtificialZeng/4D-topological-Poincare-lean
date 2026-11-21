import H2FStatementsR31
import DifferentialGeometry.Topology.Morse.Strip.Foundations.ModelField

noncomputable section
set_option autoImplicit false
open Filter Set Function Topology
open scoped RealInnerProductSpace
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment

namespace Poincare4D.H2F

/-- Squaring the product radius makes a smooth first integral, including on
both axes of the critical chart. -/
def nativeProductRadiusSqR31 {n k : ℕ} (hk : k ≤ n) (y : Fin n → ℝ) : ℝ :=
  ‖negPart hk y‖^2 * ‖posPart hk y‖^2

/-- The exact native chart field preserves the dividing radius. Positive
or negative speed rescalings leave this derivative zero. -/
theorem nativeProductRadiusSq_deriv_R31 {n k : ℕ} (hk : k ≤ n)
    (r : ℝ) (y : Fin n → ℝ) (speed : ℝ) :
    fderiv ℝ (nativeProductRadiusSqR31 hk) y (speed • ModelField.modelField k r y) = 0 := by
  let N := ModelField.negPartL hk
  let P := ModelField.posPartL hk
  have hN := N.hasFDerivAt (x := y) |>.norm_sq
  have hP := P.hasFDerivAt (x := y) |>.norm_sq
  have hf := (hN.mul hP).fderiv
  change fderiv ℝ ((fun x => ‖N x‖^2) * fun x => ‖P x‖^2) y _ = _
  rw [hf,map_smul]
  have hd := ModelField.negPart_modelField hk r y
  have hu := ModelField.posPart_modelField hk r y
  dsimp [N,P] at *
  simp [hd,hu,ModelField.negPartL_apply,ModelField.posPartL_apply,
    ContinuousLinearMap.comp_apply,inner_smul_right,real_inner_self_eq_norm_sq]
  exact Or.inr (by ring)

end Poincare4D.H2F
