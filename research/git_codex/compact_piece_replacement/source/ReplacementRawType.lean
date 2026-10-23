import ReplacementTarget
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CompactPieceReplacement
open Set Topology
/-- Replace a compact piece through a homeomorphism fixing its complement of an
ambient open subset. No compactness assumption on the entire ambient space. -/
def rawCompactPieceReplacementTarget : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [T2Space X]
    (Z L O : Set X), IsCompact Z → L ⊆ Z → IsOpen O → O ⊆ Z →
    ∀ J : Z ≃ₜ L, (∀ z : Z, z.val ∉ O → (J z).val = z.val) →
    ∃ K : X ≃ₜ (Zᶜ ∪ L : Set X),
      (∀ z : Z, (K z.val).val = (J z).val) ∧
      (∀ x : X, x ∉ Z → (K x).val = x)
example : rawCompactPieceReplacementTarget = compactPieceReplacementTarget := rfl
end Poincare4D.CompactPieceReplacement
