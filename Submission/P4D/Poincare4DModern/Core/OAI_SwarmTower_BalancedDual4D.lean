import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmTower_DualLatitudeGeneric4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmTower_DualPatchRoom4D
import Submission.P4D.OAIBridge.A8_MultiKinkStage

set_option maxSynthPendingDepth 3

noncomputable section


/-! Full-framing boundary test for the concrete kink models.
The zero slice is fixed for every signed kink count, but equality of
the complete boundary framing detects the entire integer twist.
This distinction is needed before any closed-dual balance surgery. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Function Filter Topology Metric
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped ContDiff Manifold

theorem swarm_circlePow_turn (n : ℤ) (t : ℝ) :
    OAIBridge.circlePow n (circleParam t) = circleParam ((n : ℝ) * t) := by
  change (Real.fourierChar t) ^ n = Real.fourierChar ((n : ℝ) * t)
  rw [← zsmul_eq_mul]
  exact (Real.fourierChar.map_zsmul_eq_zpow n t).symm

theorem swarm_circlePow_constant_iff (n : ℤ) :
    (∀ u : unitCircle, OAIBridge.circlePow n u = 1) ↔ n = 0 := by
  constructor
  · intro h
    by_contra hn
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    have he := h (circleParam (1 / (2 * (n : ℝ))))
    rw [swarm_circlePow_turn, show (n : ℝ) * (1 / (2 * (n : ℝ))) = (1 / 2 : ℝ) by field_simp,
      ← circleParam_zero] at he
    have he' := (circleParam_eq_of_close (by norm_num : |(1/2 : ℝ) - 0| < 1)).mp he
    norm_num at he'
  · rintro rfl u
    exact OAIBridge.circlePow_zero u

/-- For the actual compiled multi-kink model, all outer zero-slice points
are fixed, whether or not the signed count is zero. -/
theorem swarm_multiKink_outer_core_fixed {m : ℕ} (σ : Fin m → Bool)
    (z : ℂ) (hz : 7 / 8 ≤ ‖z‖) :
    OAIBridge.multiKinkFramed σ (z,0) = (z,0) := by
  rw [OAIBridge.multiKinkFramed_outer σ hz, rotateNormal_base]

/-- Even winding is not equality of full normal framings.
Testing the single normal vector 1 on every boundary fiber detects
the exact signed count, unlike the zero slice or a mod-two test. -/
theorem swarm_multiKink_boundary_fixed_iff {m : ℕ} (σ : Fin m → Bool) :
    (∀ u : unitCircle, OAIBridge.multiKinkFramed σ (u.val,1) = (u.val,1)) ↔
      OAIBridge.boolSignSum σ = 0 := by
  constructor
  · intro h
    have hPow : ∀ u : unitCircle, OAIBridge.circlePow (2 * OAIBridge.boolSignSum σ) u = 1 := by
      intro u
      have hEq := h u
      rw [OAIBridge.multiKinkFramed_outer σ (by rw [u.unit]; norm_num)] at hEq
      have hv := congrArg Prod.snd hEq
      change planeRotation (OAIBridge.circlePow (2 * OAIBridge.boolSignSum σ) (radialDirection u.val)) 1 = 1 at hv
      rw [radialDirection_at,planeRotation_apply,mul_one] at hv
      exact Subtype.ext hv
    have hZero := (swarm_circlePow_constant_iff _).mp hPow
    omega
  · intro h u
    rw [OAIBridge.multiKinkFramed_outer σ (by rw [u.unit]; norm_num),h,mul_zero]
    rw [show OAIBridge.circlePow (0 : ℤ) = (1 : unitCircle → unitCircle) from
      funext OAIBridge.circlePow_zero,rotateNormal_one]
    rfl

/-- The complete collar identity holds exactly in the balanced case. -/
theorem swarm_multiKink_full_outer_fixed_iff {m : ℕ} (σ : Fin m → Bool) :
    (∀ z w : ℂ, 7/8 ≤ ‖z‖ → OAIBridge.multiKinkFramed σ (z,w) = (z,w)) ↔
      OAIBridge.boolSignSum σ = 0 := by
  constructor
  · intro h
    apply (swarm_multiKink_boundary_fixed_iff σ).mp
    intro u
    exact h u.val 1 (by rw [u.unit]; norm_num)
  · intro h z w hz
    rw [OAIBridge.multiKinkFramed_outer σ hz,h,mul_zero]
    rw [show OAIBridge.circlePow (0 : ℤ) = (1 : unitCircle → unitCircle) from
      funext OAIBridge.circlePow_zero,rotateNormal_one]
    rfl

/-- If a proposed correction changes the signed count additively by the
kinks in this model while fixing the complete prescribed framing,
then it cannot change a nonzero signed count to zero. -/
theorem swarm_multiKink_no_nonzero_additive_balance {m : ℕ} (σ : Fin m → Bool)
    (d : ℤ)
    (hFix : ∀ u : unitCircle, OAIBridge.multiKinkFramed σ (u.val,1) = (u.val,1))
    (hBal : d + OAIBridge.boolSignSum σ = 0) :
    d = 0 := by
  rwa [(swarm_multiKink_boundary_fixed_iff σ).mp hFix,add_zero] at hBal

#print axioms swarm_circlePow_turn
#print axioms swarm_circlePow_constant_iff
#print axioms swarm_multiKink_outer_core_fixed
#print axioms swarm_multiKink_boundary_fixed_iff
#print axioms swarm_multiKink_full_outer_fixed_iff
#print axioms swarm_multiKink_no_nonzero_additive_balance
end Poincare4DModern.Core
