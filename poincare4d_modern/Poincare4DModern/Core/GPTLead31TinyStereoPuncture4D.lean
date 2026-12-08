import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31S_00E2_TinyStereoPuncture4D
import Poincare4DModern.Core.GPTLead30StereoPunctureTransfer4D

noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- The full ChildBWire stereographic puncture, including its global positive
decreasing radius and annular separation, from the same S31S sphere chart. -/
theorem gpt31_exists_tiny_stereo_puncture
    {r_dom : ℝ} (hr_dom : 0 < r_dom)
    {g : Euc 2 → Euc 2} (hg_cd : ContDiffOn ℝ ∞ g (Metric.ball (0 : Euc 2) r_dom))
    (hg_0 : g 0 = 0)
    (hg_bij : Function.Bijective (fderiv ℝ g 0)) :
    ∃ (flipY : Bool) (r_tiny δ_σ : ℝ) (r_rad : ℝ → ℝ) (σ_tiny : Euc 2 → Euc 3),
      0 < r_tiny ∧ 4 * r_tiny < r_dom ∧
      0 < δ_σ ∧ δ_σ ≤ 1 / 16 ∧
      ContDiffOn ℝ ∞ r_rad (Set.Ioi (0 : ℝ)) ∧
      StrictAntiOn r_rad (Set.Ioi (0 : ℝ)) ∧
      (∀ ρ, 0 < ρ → 0 < r_rad ρ) ∧
      r_rad 1 = r_tiny ∧
      (∀ ρ, 7 / 8 ≤ ρ → ρ ≤ 1 + δ_σ → r_rad ρ < r_dom / 2) ∧
      (∀ ρ, 7 / 8 ≤ ρ → ρ ≤ 1 + δ_σ → deriv r_rad ρ < 0) ∧
      ContDiffOn ℝ ∞ σ_tiny (Metric.ball (0 : Euc 2) (1 + δ_σ)) ∧
      (∀ u, ‖u‖ < 1 + δ_σ → ‖σ_tiny u‖ = 1) ∧
      (∀ u, ‖u‖ < 1 + δ_σ → Function.Injective (fderiv ℝ σ_tiny u)) ∧
      Set.InjOn σ_tiny (Metric.closedBall (0 : Euc 2) (1 + δ_σ / 2)) ∧
      (∀ u, ‖u‖ ≤ 1 / 2 →
        σ_tiny u = childBWireRotZ swarmZeroAngle (childBWireInvStereoPlus ((4 : ℝ) • childBWireReflY flipY u))) ∧
      (∀ u, 7 / 8 ≤ ‖u‖ → ‖u‖ < 1 + δ_σ →
        σ_tiny u = childBWireRotZ swarmZeroAngle (childBWireInvStereoMinus (g (r_rad ‖u‖ • (‖u‖⁻¹ • u))))) ∧
      (∀ p : Euc 3, ‖p‖ = 1 →
        (p ∈ σ_tiny '' Metric.closedBall (0 : Euc 2) 1 ↔
          p ∉ (fun v => childBWireRotZ swarmZeroAngle (childBWireInvStereoMinus (g v))) ''
            Metric.ball (0 : Euc 2) r_tiny)) ∧
      (∀ u, 1 / 2 ≤ ‖u‖ → ‖u‖ ≤ 1 →
        σ_tiny u ∉ (fun z => childBWireRotZ swarmZeroAngle (childBWireInvStereoPlus ((4 : ℝ) • childBWireReflY flipY z))) ''
          Metric.ball (0 : Euc 2) (1 / 2)) :=
  gpt30_stereo_puncture_contracts_equivalent.mp (@s31s_exists_tiny_stereo_puncture)
    hr_dom hg_cd hg_0 hg_bij

#print axioms gpt31_exists_tiny_stereo_puncture
end Poincare4DModern.Core
