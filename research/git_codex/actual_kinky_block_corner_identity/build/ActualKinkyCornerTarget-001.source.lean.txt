import ReembeddingCoreConsistency

/-! The original physical closure and full corrected face are fixed.
No corner identity, mapping-cylinder presentation or reembedding is assumed. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualKinkyBlockCorner
open Set
open ActualReembeddingContract

def actualKinkyCornerTarget : Prop :=
  ∀ (n : ℕ) (sign : Fin n → Bool),
    positiveBoundary sign ∩ negativeFace sign =
      FiniteCorrectedOuterMark.correctedMark sign '' FiniteCorrectedOuterMark.torusBoundary n

end Poincare4D.ActualKinkyBlockCorner
