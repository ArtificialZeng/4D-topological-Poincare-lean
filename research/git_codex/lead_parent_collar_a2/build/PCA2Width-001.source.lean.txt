import PCA2Profile
import RevPCPlugR2

/-! Arbitrarily small widths reduce to constructing a single genuine collar per tube. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ParentCollarLead
namespace PCA2

/-- The accepted restriction lemma preserves the global collar map exactly. -/
theorem restrict_G {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {N : ℕ}
    (P : ParentCollarR2 sign k N) (ε : ℝ) (hε : 0 < ε) (hle : ε ≤ P.ε) :
    (RevPC.ParentCollarR2.restrict P ε hε hle).G = P.G := rfl

/-- Any already constructed collar can be restricted to a prescribed positive width. -/
theorem exists_width_le {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {N : ℕ}
    (P : ParentCollarR2 sign k N) (ε₀ : ℝ) (hε₀ : 0 < ε₀) :
    ∃ Q : ParentCollarR2 sign k N, Q.ε ≤ ε₀ ∧ Q.G = P.G := by
  let ε := min ε₀ P.ε
  have hε : 0 < ε := lt_min hε₀ P.ε_pos
  have hle : ε ≤ P.ε := min_le_right _ _
  refine ⟨RevPC.ParentCollarR2.restrict P ε hε hle, ?_, rfl⟩
  exact min_le_left _ _

/-- This equivalence isolates the actual remaining construction obligation. -/
theorem target_iff_nonempty : pcollA2TargetR2 ↔
    ∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (N : ℕ),
      Nonempty (ParentCollarR2 sign k N) := by
  constructor
  · intro h n sign k N
    obtain ⟨P, _⟩ := h n sign k N 1 (by norm_num)
    exact ⟨P⟩
  · intro h n sign k N ε₀ hε₀
    obtain ⟨P⟩ := h n sign k N
    obtain ⟨Q, hQ, _⟩ := exists_width_le P ε₀ hε₀
    exact ⟨Q, hQ⟩

end PCA2
end Poincare4D.ParentCollarLead
