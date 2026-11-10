import QuotientShrinkTarget
import CompactQuotient

/-!
# The relative Bing criterion through a quotient (proof)

Proof of the frozen `quotientShrinkTarget`.

1. `k` is the factor of `q ∘ h` through `q` (`compactQuotient_holds`, factorization clause); its inverse is the
   factor of `q ∘ h.symm`.
2. The induced homeomorphisms are shrinking homeomorphisms for `b` relative to `q '' A₀`
   (`nearHomeomorphismRel_of_shrinkableRel`).
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.QuotientShrink

open Set
open Poincare4D.BingShrinking (NearHomeomorphismRel ShrinkableRel nearHomeomorphismRel_of_shrinkableRel)
open Poincare4D.CompactQuotient (compactQuotient_holds)

/-- A homeomorphism which respects the fibres of a quotient map acts on the quotient. -/
theorem exists_induced {X Y : Type} [MetricSpace X] [CompactSpace X] [MetricSpace Y] (q : X → Y)
    (hq : Continuous q) (hsurj : Function.Surjective q) (h : X ≃ₜ X)
    (hresp : ∀ x y : X, q x = q y ↔ q (h x) = q (h y)) : ∃ k : Y ≃ₜ Y, ∀ x : X, k (q x) = q (h x) := by
  obtain ⟨g, hg, hgq⟩ := compactQuotient_holds.2.2 q (fun x => q (h x)) hq hsurj (hq.comp h.continuous)
    fun x y hxy => (hresp x y).1 hxy
  have hresp' : ∀ x y : X, q x = q y → q (h.symm x) = q (h.symm y) := by
    intro x y hxy
    refine (hresp (h.symm x) (h.symm y)).2 ?_
    rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
    exact hxy
  obtain ⟨g', hg', hg'q⟩ := compactQuotient_holds.2.2 q (fun x => q (h.symm x)) hq hsurj
    (hq.comp h.symm.continuous) hresp'
  refine ⟨{ toFun := g
            invFun := g'
            left_inv := ?_
            right_inv := ?_
            continuous_toFun := hg
            continuous_invFun := hg' }, hgq⟩
  · intro y
    obtain ⟨x, rfl⟩ := hsurj y
    rw [hgq, hg'q, Homeomorph.symm_apply_apply]
  · intro y
    obtain ⟨x, rfl⟩ := hsurj y
    rw [hg'q, hgq, Homeomorph.apply_symm_apply]

/-- **The relative Bing criterion through a quotient.** -/
theorem quotientShrink_holds : quotientShrinkTarget := by
  refine ⟨fun q hq hsurj h hresp => exists_induced q hq hsurj h hresp, ?_⟩
  intro X Y Z _ _ _ _ q b hq hsurj hb hbsurj A₀ hyp
  have hY : CompactSpace Y := ⟨by
    rw [← hsurj.range_eq]
    exact isCompact_range hq⟩
  have hZ : CompactSpace Z := ⟨by
    rw [← hbsurj.range_eq]
    exact isCompact_range hb⟩
  refine nearHomeomorphismRel_of_shrinkableRel b hb hbsurj ?_
  intro ε hε
  obtain ⟨h, hresp, hA, hfib, hmove⟩ := hyp ε hε
  obtain ⟨k, hk⟩ := exists_induced q hq hsurj h hresp
  refine ⟨k, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [hk, hA x hx]
  · intro u u' huu'
    obtain ⟨x, rfl⟩ := hsurj u
    obtain ⟨x', rfl⟩ := hsurj u'
    rw [hk, hk]
    exact hfib x x' huu'
  · intro u
    obtain ⟨x, rfl⟩ := hsurj u
    rw [hk]
    exact hmove x

end Poincare4D.QuotientShrink
