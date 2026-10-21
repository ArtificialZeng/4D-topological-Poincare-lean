import PositivePairRepresentatives

noncomputable section
set_option autoImplicit false
open Set Function

namespace Poincare4D.SignedWhitneyFillings

/-- Orient every produced pair by its positive representative. -/
def positiveEndpoints {J : Type*} (σ : J ≃ J) (sign : J → ℤ) :
    PositiveIndex sign ⊕ PositiveIndex sign → J :=
  Sum.elim Subtype.val (fun p => σ p.val)

/-- Interface bookkeeping for CLI4's actual network supplier: all original
intersection points occur exactly once in the positive-pair endpoint list.
No finite matching or planar/spherical network is constructed here. -/
theorem positiveEndpoints_bijective {J : Type*} (σ : J ≃ J)
    (hi : Involutive σ) (sign : J → ℤ) (hs : ∀ x, sign x = 1 ∨ sign x = -1)
    (hr : ∀ x, sign (σ x) = -sign x) : Bijective (positiveEndpoints σ sign) := by
  constructor
  · intro x y he
    cases x with
    | inl a =>
      cases y with
      | inl b => exact congrArg Sum.inl (Subtype.ext he)
      | inr b =>
        change a.val = σ b.val at he
        have hh := hr b.val
        rw [b.property,← he,a.property] at hh
        norm_num at hh
    | inr a =>
      cases y with
      | inl b =>
        change σ a.val = b.val at he
        have hh := hr a.val
        rw [a.property,he,b.property] at hh
        norm_num at hh
      | inr b => exact congrArg Sum.inr (Subtype.ext (σ.injective he))
  · intro x
    obtain ⟨p,hp,_⟩ := positive_representatives_unique σ hi sign hs hr x
    rcases hp with hp|hp
    · exact ⟨Sum.inl p,hp.symm⟩
    · exact ⟨Sum.inr p,hp.symm⟩

end Poincare4D.SignedWhitneyFillings
