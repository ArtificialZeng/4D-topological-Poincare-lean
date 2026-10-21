import SignedWhitneyFillingsTarget

noncomputable section
set_option autoImplicit false
open Set Function Topology

namespace Poincare4D.SignedWhitneyFillings

/-- Bookkeeping on an ALREADY PRODUCED sign-reversing involution: the positive
subtype has exactly one representative of each orbit. No matching or finite
group-ring arithmetic is re-proved here. Empty index sets require no witness. -/
theorem positive_representatives_unique {J : Type*} (σ : J ≃ J)
    (hi : Involutive σ) (sign : J → ℤ) (hs : ∀ x, sign x = 1 ∨ sign x = -1)
    (hr : ∀ x, sign (σ x) = -sign x) :
    ∀ x, ∃! p : PositiveIndex sign, x = p.val ∨ x = σ p.val := by
  intro x
  rcases hs x with hx|hx
  · refine ⟨⟨x,hx⟩,Or.inl rfl,?_⟩
    intro p hp
    apply Subtype.ext
    rcases hp with hp|hp
    · exact hp.symm
    · have h := hr p.val
      rw [p.property,← hp,hx] at h
      norm_num at h
  · have hpos : sign (σ x) = 1 := by rw [hr,hx]; norm_num
    refine ⟨⟨σ x,hpos⟩,Or.inr (hi x).symm,?_⟩
    intro p hp
    apply Subtype.ext
    rcases hp with hp|hp
    · rw [hp,p.property] at hx
      norm_num at hx
    · have h := congrArg σ hp
      rw [hi p.val] at h
      exact h.symm

end Poincare4D.SignedWhitneyFillings
