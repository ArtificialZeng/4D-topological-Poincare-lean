import ActualAlphaDesignQuotientTarget
set_option autoImplicit false
noncomputable section
open Set Topology
open Poincare4D Poincare4D.ActualAlphaDesign Poincare4D.IdealDesign
open Poincare4D.IdealHandleModel
namespace IndependentAlphaDegenerate
-- Concrete protected points obstruct the constant quotient realization.
def rightPoint : Handle := ⟨(4,0), by norm_num [handleSet]⟩
def leftPoint : Handle := ⟨(-4,0), by norm_num [handleSet]⟩
theorem points_distinct : rightPoint ≠ leftPoint := by
  intro he
  have hp := congrArg (fun x : Handle => (x : ℂ × ℂ).1) he
  norm_num [rightPoint,leftPoint] at hp

theorem constant_quotient_fails (S : CantorTreeCode)
    (theta : List Bool → List Step → ℝ × ℝ → ℝ)
    (h : AdmissibleDesign (pathDesignOf S) theta) :
    ¬ IsAlphaQuotient S theta (fun _ : Handle => PUnit.unit) := by
  intro hq
  obtain ⟨a,ha⟩ := (idealTheorem81_holds (pathDesignOf S) theta h).2.1
  have hr : rightPoint ∈ protectedCollar := by norm_num [protectedCollar,rightPoint]
  have hl : leftPoint ∈ protectedCollar := by norm_num [protectedCollar,leftPoint]
  apply points_distinct
  apply a.injective
  rw [ha rightPoint hr,ha leftPoint hl]
  exact Quot.eqvGen_sound ((hq.2 rightPoint leftPoint).mp rfl)
#print axioms constant_quotient_fails
end IndependentAlphaDegenerate
