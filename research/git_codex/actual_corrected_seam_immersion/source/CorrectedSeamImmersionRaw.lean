import CorrectedSeamImmersionTarget
set_option autoImplicit false
namespace Poincare4D.ActualCorrectedSeamImmersion
theorem exactRaw (h : correctedSeamImmersionTarget) :
    ∀ (n : ℕ) (parentSign : Fin n → Bool) (count : Fin n → ℕ)
      (childSign : ∀ k, Fin (count k) → Bool) (k : Fin n),
      (∀ i (p : ℝ × ℂ), p ∈ ActualCorrectedSeamSmoothPiecesNext.piece parentSign k i →
        Function.Injective (fderiv ℝ (ActualCorrectedSeamSmoothPiecesNext.physicalMap parentSign k i) p)) ∧
      (∀ p : ℝ × ℂ, Function.Injective
        (fderiv ℝ (ActualCorrectedMarkSmoothLiftNext.physical (childSign k)) p)) := h
end Poincare4D.ActualCorrectedSeamImmersion
