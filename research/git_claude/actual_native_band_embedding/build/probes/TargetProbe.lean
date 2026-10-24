import TerminalCompactChartTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualNativeBandEmbeddingNext
open Set Topology unitInterval
open ActualTerminalCompactChartCover (nativeBand)

/-- **UNPROVED specification (CL-ACTUAL-NATIVE-BAND-EMBEDDING).** The literal ORIGINAL native band is a closed
embedding, and the bands of distinct original ports are disjoint. NOT claimed: changed `C_j`, 4.3, DET. -/
def nativeBandEmbeddingTarget : Prop :=
  -- (1) the literal original band is a closed embedding of the whole loopCircle × I
  (∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (r s : I), 0 < (r : ℝ) → r < s →
    IsClosedEmbedding (nativeBand sign k r s)) ∧
  -- (2) bands of distinct original ports are disjoint (any positive clock windows)
  (∀ (n : ℕ) (sign : Fin n → Bool) (k k' : Fin n) (r s r' s' : I), k ≠ k' →
    0 < (r : ℝ) → r < s → 0 < (r' : ℝ) → r' < s' →
    Disjoint (range (nativeBand sign k r s)) (range (nativeBand sign k' r' s')))

end Poincare4D.ActualNativeBandEmbeddingNext

#print axioms Poincare4D.ActualNativeBandEmbeddingNext.nativeBandEmbeddingTarget
