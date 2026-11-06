import NativeWhitneyNormalGermBridgeCore
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped ContDiff
namespace Poincare4D.ActualNativeWhitneySeamBlend

/-- Literal weighted seam with uniform original-sheet exclusion away from its axis. -/
def nativeWhitneySeamBlendTarget : Prop :=
  ∀ (J K : Set ℝ) (r : ℝ) (γ N : ℝ → ℂ) (θ : ℝ → ℝ)
    (C M : ℝ × ℝ → ℂ × ℂ),
    IsOpen J → IsCompact K → K ⊆ J → 0 < r →
    ContDiffOn ℝ ∞ γ J → ContinuousOn N J →
    (∀ t ∈ J, fderiv ℝ γ t (1 : ℝ) ≠ 0 ∧ N t ≠ 0) →
    ContDiffOn ℝ ∞ θ J →
    ContDiffOn ℝ ∞ C (J ×ˢ Ioo (-r) r) → ContDiffOn ℝ ∞ M (J ×ˢ Ioo (-r) r) →
    (∀ t ∈ J, C (t,0) = (γ t,0) ∧ M (t,0) = (γ t,0)) →
    (∀ t ∈ J, (fderiv ℝ C (t,0) (0,1)).2 = N t ∧
      (fderiv ℝ M (t,0) (0,1)).2 = N t) →
    let B : ℝ × ℝ → ℂ × ℂ := fun p =>
      (1 - θ p.1) • C p + θ p.1 • M p
    ContDiffOn ℝ ∞ B (J ×ˢ Ioo (-r) r) ∧
    (∀ p, θ p.1 = 0 → B p = C p) ∧
    (∀ p, θ p.1 = 1 → B p = M p) ∧
    (∀ t ∈ J, B (t,0) = (γ t,0) ∧
      fderiv ℝ B (t,0) (1,0) = (fderiv ℝ γ t 1,0) ∧
      (fderiv ℝ B (t,0) (0,1)).2 = N t ∧
      Injective (fderiv ℝ B (t,0))) ∧
    ∃ (U : Set ℝ) (η : ℝ), IsOpen U ∧ K ⊆ U ∧ U ⊆ J ∧
      0 < η ∧ η ≤ r ∧ ∀ p ∈ U ×ˢ Ioo (-η) η, (B p).2 = 0 ↔ p.2 = 0

end Poincare4D.ActualNativeWhitneySeamBlend
#print axioms Poincare4D.ActualNativeWhitneySeamBlend.nativeWhitneySeamBlendTarget
