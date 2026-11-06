import PipingSmoothFrameGermsTarget

noncomputable section
set_option autoImplicit false
open Set Metric
open scoped ContDiff Matrix.Norms.Elementwise
namespace Poincare4D.ActualPipingSmoothFrameGerms



theorem pipingSmoothFrameGerms_literal (h : pipingSmoothFrameGermsTarget) :
  ∀ (B₀ B₁ : ℝ → NormalMatrix) (ε₀ ε₁ : ℝ),
    0 < ε₀ → 0 < ε₁ →
    ContDiffOn ℝ ∞ B₀ (ball 0 ε₀) →
    ContDiffOn ℝ ∞ B₁ (ball 1 ε₁) →
    (∀ t ∈ ball 0 ε₀, (B₀ t).det ≠ 0) →
    (∀ t ∈ ball 1 ε₁, (B₁ t).det ≠ 0) →
    0 < (B₀ 0).det * (B₁ 1).det →
    ∃ (B : ℝ → NormalMatrix) (δ : ℝ),
      0 < δ ∧ δ < ε₀ ∧ δ < ε₁ ∧ δ < 1/8 ∧
      ContDiff ℝ ∞ B ∧ (∀ t : ℝ, (B t).det ≠ 0) ∧
      EqOn B B₀ (ball 0 δ) ∧ EqOn B B₁ (ball 1 δ)

  := h

end Poincare4D.ActualPipingSmoothFrameGerms
#print axioms Poincare4D.ActualPipingSmoothFrameGerms.pipingSmoothFrameGerms_literal
