import NativeWhitneyMiddleTubeChartCore
import NormalFieldBridge

noncomputable section
set_option autoImplicit false
open Set Function Metric
open scoped ContDiff
namespace Poincare4D.ActualNativeWhitneyNormalGermBridge

/-- Smooth nonzero interpolation with both prescribed varying germs unchanged. -/
def nativeWhitneyNormalGermBridgeTarget : Prop :=
  ∀ (a b η : ℝ) (u v : ℝ → ℂ), 0 < η → 4*η < b-a →
    ContDiffOn ℝ ∞ u (ball a η) → ContDiffOn ℝ ∞ v (ball b η) →
    (∀ t ∈ ball a η, u t ≠ 0) → (∀ t ∈ ball b η, v t ≠ 0) →
    ∃ N : ℝ → ℂ, ContDiff ℝ ∞ N ∧ (∀ t, N t ≠ 0) ∧
      EqOn N u (ball a (η/2)) ∧ EqOn N v (ball b (η/2))

end Poincare4D.ActualNativeWhitneyNormalGermBridge
#print axioms Poincare4D.ActualNativeWhitneyNormalGermBridge.nativeWhitneyNormalGermBridgeTarget
