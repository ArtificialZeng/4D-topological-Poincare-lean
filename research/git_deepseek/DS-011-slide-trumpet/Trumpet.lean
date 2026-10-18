import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# DS-011 (proposed): the trumpet chart, model layer (definitions)

The trumpet domain is the open cone `Umodel r = {p | -2 < p.1 ∧ ‖p.2‖ < 2 r p.1}`.  The forward chart
sends it into `ℝ × ball 0 1` (axis `s ↦ log (s+2)`, transverse scaled by `(2 r s)⁻¹`); composing with
`ℝ × ball ≃ ℝ × E3` (the unit-ball homeomorphism) gives the chart into the model.  The chart
definitions and their membership lemmas are compiled here; the round-trip proofs are the immediate
next obligation (they were not committed while still failing).
-/

open Set Metric

noncomputable section

namespace DSTubeModel

abbrev E3 := EuclideanSpace ℝ (Fin 3)

abbrev Model := ℝ × E3

def Umodel (r : ℝ → ℝ) : Set Model := {p | -2 < p.1 ∧ ‖p.2‖ < 2 * r p.1}
theorem mem_Umodel {r : ℝ → ℝ} {p : Model} : p ∈ Umodel r ↔ -2 < p.1 ∧ ‖p.2‖ < 2 * r p.1 := Iff.rfl
variable {r : ℝ → ℝ}

noncomputable def trumpetForward (hpos : ∀ s > -2, 0 < r s) (p : Umodel r) : ℝ × ↥(ball (0 : E3) 1) :=
  (Real.log (p.1.1 + 2), ⟨(2 * r p.1.1)⁻¹ • p.1.2, by
    have hs : -2 < p.1.1 := (mem_Umodel.mp p.2).1
    have hpos' : 0 < r p.1.1 := hpos _ hs
    have h2 : 0 < 2 * r p.1.1 := by positivity
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h2]
    have hlt : ‖p.1.2‖ < 2 * r p.1.1 := (mem_Umodel.mp p.2).2
    rw [← div_eq_inv_mul, div_lt_one h2]
    exact hlt⟩)

noncomputable def trumpetInverse (hpos : ∀ s > -2, 0 < r s) (q : ℝ × ↥(ball (0 : E3) 1)) : Umodel r :=
  ⟨(Real.exp q.1 - 2, (2 * r (Real.exp q.1 - 2)) • (q.2 : E3)), by
    have hs : -2 < Real.exp q.1 - 2 := by
      have := Real.exp_pos q.1
      linarith
    refine ⟨hs, ?_⟩
    have hpos' : 0 < r (Real.exp q.1 - 2) := hpos _ hs
    have h2 : 0 < 2 * r (Real.exp q.1 - 2) := by positivity
    have hu : ‖(q.2 : E3)‖ < 1 := mem_ball_zero_iff.mp q.2.2
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos h2]
    nlinarith⟩


end DSTubeModel
