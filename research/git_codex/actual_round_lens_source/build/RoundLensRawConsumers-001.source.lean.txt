import RoundLensHomeomorph
import RoundLensNativeRank

noncomputable section
set_option autoImplicit false
open Set Function Metric
open scoped ContDiff Classical
namespace Poincare4D.ActualRoundLensSource
open WholeWhitneyCollar

/-- Literal frozen original homeomorphism target. -/
theorem exact_raw_round_lens_homeomorph :
  Continuous roundLensFormula ∧
  ∃ h : (closedBall (0:ℂ) 1) ≃ₜ Lens,
    (∀ z, (h z).val = roundLensFormula z.val) ∧
    (∀ z : closedBall (0:ℂ) 1,
      z.val ∈ ball (0:ℂ) 1 ↔ (h z).val ∈ interior lens) :=
  roundLensHomeomorphTarget_holds

/-- Literal frozen global finite-exception source target. -/
theorem exact_raw_round_lens_smooth_source :
  ∃ α : ℂ → Plane, Continuous α ∧
    ContDiffOn ℝ ∞ α roundCornersᶜ ∧
    EqOn α roundLensFormula (closedBall (0:ℂ) 1) ∧
    (∀ z ∈ closedBall (0:ℂ) 1, z ∉ roundCorners →
      Injective (fderiv ℝ α z) ∧
      ∃ V : Set ℂ, IsOpen V ∧ z∈V ∧ EqOn α roundLensFormula V) :=
  roundLensSmoothSourceTarget_holds

#print axioms exact_raw_round_lens_homeomorph
#print axioms exact_raw_round_lens_smooth_source
end Poincare4D.ActualRoundLensSource
