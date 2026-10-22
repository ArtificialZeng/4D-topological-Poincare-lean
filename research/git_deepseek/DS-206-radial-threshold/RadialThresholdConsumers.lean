import RadialThreshold
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! DS-206 expanded consumer.  The frozen original forall body is copied
verbatim and proved from the constructed homeomorphism; it is not discharged by
aliasing the main theorem. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.RadialThreshold

/-- Expanded copy of the frozen target body, with the homeomorphism as output. -/
theorem radialThresholdTarget_expanded :
    ∀ (c k : ℝ), 0 < c → 0 < k → ∃ H : ℂ ≃ₜ ℂ,
      (∀ z, H z = thresholdMap c k z) ∧
      (∀ z, H.symm z = thresholdMap c (1/k) z) ∧
      (∀ z, ‖z‖ ≤ c → H z = z) ∧
      (∀ z, c ≤ ‖z‖ → ‖H z‖ = c + k*(‖z‖-c)) ∧
      H 0 = 0 ∧
      (∀ z, H (star z) = star (H z)) := by
  intro c k hc hk
  refine ⟨thresholdHomeomorph c k hc hk, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    exact thresholdHomeomorph_apply c k hc hk z
  · intro z
    exact thresholdHomeomorph_symm_apply c k hc hk z
  · intro z hz
    exact thresholdHomeomorph_fixed c k hc hk hz
  · intro z hz
    exact thresholdHomeomorph_outer_norm c k hc hk hz
  · exact thresholdHomeomorph_zero c k hc hk
  · intro z
    exact thresholdHomeomorph_commutes_conj c k hc hk z

#print axioms radialThresholdTarget_holds
#print axioms thresholdHomeomorph
#print axioms radialThresholdTarget_expanded

end Poincare4D.RadialThreshold
