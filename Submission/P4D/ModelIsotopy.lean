import Submission.P4D.Port436
import Submission.P4D.TopCellShell
import Mathlib.Topology.UnitInterval

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
open Set Metric Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open EdwardsKirbyDerivedHandlePair

namespace DS026

abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The model isotopy from the identity to `e.symm`: the Alexander trick applied to the inverse
compression, which fixes the exterior of the `b`-ball. -/
theorem exists_model_isotopy {e : E4 ≃ₜ E4} {b : ℝ} (hb : 0 ≤ b)
    (hfix : ∀ x : E4, b ≤ ‖x‖ → e.symm x = x) :
    ∃ H : ℝ → E4 ≃ₜ E4,
      Continuous (fun q : ℝ × E4 => H q.1 q.2) ∧
      Continuous (fun q : ℝ × E4 => (H q.1).symm q.2) ∧
      H 0 = Homeomorph.refl E4 ∧ H 1 = e.symm ∧
      (∀ t : ℝ, EqOn (H t) id (ball (0 : E4) b)ᶜ ∧ EqOn (H t).symm id (ball (0 : E4) b)ᶜ) := by
  have hEq : EqOn (e.symm : E4 → E4) id (ball (0 : E4) b)ᶜ := by
    intro x hx
    rw [mem_compl_iff, mem_ball, not_lt] at hx
    exact hfix x (by simpa using hx)
  obtain ⟨H, hcont, hcont_inv, h0, h1, hfixall, _hshr, _h0'⟩ :=
    Homeomorph.alexander_trick e.symm hb hEq
  exact ⟨H, hcont, hcont_inv, h0, h1, hfixall⟩

end DS026
