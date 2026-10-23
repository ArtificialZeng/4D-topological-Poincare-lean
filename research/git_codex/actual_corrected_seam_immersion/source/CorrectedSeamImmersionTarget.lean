import CorrectedSeamSmoothPiecesTarget
import BoundaryPieceImmersionMain
import OutsideStripMain
import CorrectedMarkSmoothLift

/-! Rank of the literal physical maps used by the original corrected attachment,
including the complete old normal disk and every closed cell edge. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualCorrectedSeamImmersion
open ActualCorrectedSeamSmoothPiecesNext

def correctedSeamImmersionTarget : Prop :=
  ∀ (n : ℕ) (parentSign : Fin n → Bool) (count : Fin n → ℕ)
    (childSign : ∀ k, Fin (count k) → Bool) (k : Fin n),
    (∀ i (p : ℝ × ℂ), p ∈ piece parentSign k i →
      Function.Injective (fderiv ℝ (physicalMap parentSign k i) p)) ∧
    (∀ p : ℝ × ℂ, Function.Injective
      (fderiv ℝ (ActualCorrectedMarkSmoothLiftNext.physical (childSign k)) p))

end Poincare4D.ActualCorrectedSeamImmersion
