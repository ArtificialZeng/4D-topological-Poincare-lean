/-
Copyright (c) 2026 DeepSeek. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# The genuine exterior of a nonshrinking decomposition quotient

For an actual finite nested decomposition `S` of a compact Hausdorff ambient
space, the quotient end set is exactly the quotient image of the limit set.
Consequently the quotient map restricts to a homeomorphism from the ambient
exterior onto the complement of the quotient ends.  No shrinking, metric,
connectedness, or new nonemptiness hypothesis is used; the empty ambient and
empty-branch cases are included.
-/
import Poincare4D.Freedman.Casson.TreeRealization.QuotientEnds
import Mathlib.Topology.Basic

noncomputable section
set_option autoImplicit false

namespace Poincare4D.NestedQuotientExterior
open Set Topology Function

universe u

variable {width : ℕ → ℕ}
variable {parent : ∀ n, Fin (width (n+1)) → Fin (width n)}
variable {H : Type u} [TopologicalSpace H] [T2Space H] [CompactSpace H]
variable (S : CassonDecompositionEnds.Regions parent H)

/-- The ambient exterior of the decomposition: the complement of the limit set.
Named so that no complement of a type is ever parsed. -/
def exterior (S : CassonDecompositionEnds.Regions parent H) : Set H := S.limitSetᶜ

/-- The quotient exterior: the complement of the actual quotient end set. -/
def quotientExterior (S : CassonDecompositionEnds.Regions parent H) : Set S.Space :=
  S.endSetᶜ

omit [T2Space H] [CompactSpace H] in
/-- The quotient ends are exactly the quotient image of the limit set. -/
theorem preimage_endSet : S.quotientMap ⁻¹' S.endSet = S.limitSet := by
  ext x
  change S.quotientMap x ∈ S.endSet ↔ x ∈ S.limitSet
  change (∃ y, y ∈ S.limitSet ∧ S.quotientMap y = S.quotientMap x) ↔ x ∈ S.limitSet
  constructor
  · rintro ⟨y, hy, hq⟩
    rcases (S.quotientMap_eq_iff y x).mp hq with rfl | h
    · exact hy
    · exact mem_iInter.mpr fun n => by
        obtain ⟨v, _hyv, hxv⟩ := h n
        exact mem_iUnion.mpr ⟨v, hxv⟩
  · intro hx
    exact ⟨x, hx, rfl⟩

/-- Restriction of the literal quotient map to the genuine ambient exterior. -/
def exteriorMap : (exterior S) → (quotientExterior S) :=
  fun x =>
    ⟨S.quotientMap x.1, by
      intro hx
      have hx' : x.1 ∈ S.quotientMap ⁻¹' S.endSet := hx
      rw [preimage_endSet S] at hx'
      exact x.2 hx'⟩

omit [T2Space H] [CompactSpace H] in
theorem continuous_exteriorMap : Continuous (exteriorMap S) :=
  (S.continuous_quotientMap.comp continuous_subtype_val).subtype_mk _

omit [T2Space H] [CompactSpace H] in
theorem injective_exteriorMap : Injective (exteriorMap S) := by
  intro x y hxy
  apply Subtype.ext
  exact (S.singleton_off_limit y.2 x).mp (congrArg Subtype.val hxy)

omit [T2Space H] [CompactSpace H] in
theorem surjective_exteriorMap : Surjective (exteriorMap S) := by
  intro z
  obtain ⟨x, hx⟩ := Quotient.exists_rep z.1
  have hxT : x ∈ exterior S := by
    intro hxlim
    exact z.2 (hx ▸ ⟨x, hxlim, rfl⟩)
  refine ⟨⟨x, hxT⟩, ?_⟩
  apply Subtype.ext
  exact hx

/-- The restricted quotient map is closed: a relatively closed set in the
source is `q ⁻¹' U ∩ F` with `F` closed in the compact ambient space, and its
image is the relatively closed set `U ∩ q '' F` in the quotient exterior. -/
theorem isClosedMap_exteriorMap : IsClosedMap (exteriorMap S) := by
  intro C hC
  rw [isClosed_induced_iff] at hC ⊢
  obtain ⟨F, hF, rfl⟩ := hC
  refine ⟨S.quotientMap '' F, S.continuous_quotientMap.isClosedMap F hF, ?_⟩
  ext z
  constructor
  · rintro ⟨x, hxF, hxq⟩
    have hxT : x ∈ exterior S := by
      intro hxlim
      exact z.2 (hxq ▸ ⟨x, hxlim, rfl⟩)
    refine ⟨⟨x, hxT⟩, hxF, ?_⟩
    apply Subtype.ext
    exact hxq
  · rintro ⟨x, hxF, hxz⟩
    exact ⟨x.1, hxF, congrArg Subtype.val hxz⟩

/-- The quotient map is a bijection from the ambient exterior onto the
complement of the quotient ends. -/
def exteriorEquiv : (exterior S) ≃ (quotientExterior S) :=
  Equiv.ofBijective (exteriorMap S)
    ⟨injective_exteriorMap S, surjective_exteriorMap S⟩

/-- The genuine exterior homeomorphism, whose underlying map is exactly the
restricted quotient map.  Neither exterior is asserted to be compact. -/
def exteriorHomeomorph : (exterior S) ≃ₜ (quotientExterior S) :=
  (exteriorEquiv S).toHomeomorphOfContinuousClosed
    (continuous_exteriorMap S) (isClosedMap_exteriorMap S)

theorem exteriorHomeomorph_apply (x : exterior S) :
    (exteriorHomeomorph S x).val = S.quotientMap x.val :=
  rfl

/-- The inverse of the exterior homeomorphism on the exact image of `x` is `x`. -/
theorem exteriorHomeomorph_symm_mk (x : exterior S) :
    (exteriorHomeomorph S).symm (exteriorMap S x) = x :=
  (exteriorHomeomorph S).symm_apply_apply x

end Poincare4D.NestedQuotientExterior
