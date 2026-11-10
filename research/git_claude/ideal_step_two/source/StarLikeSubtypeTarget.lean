import StarLikeChart

/-!
# Star-like charts in subspaces and under homeomorphisms (frozen target)

Generic bookkeeping for Steps 2 and 3 of Freedman 1982, §8 on a compact core: Theorem 7.2 of the October library
(`nearHomeomorphismRel_of_countableNull_of_starLike`) is stated for compact metric spaces and asks for a star-like
chart (`StarLikeChart`, a local chart into a cone) of every nondegenerate fibre; the fibres live in a subspace
`↥K` of a larger space, and they are images of charted sets under homeomorphisms.

**`starLikeSubtypeTarget`.**
1. If `T` has a star-like chart in `X`, `T` is nonempty and `T ⊆ U ⊆ K` with `U` open in `X`, then the set
   `Subtype.val ⁻¹' T` of the subspace `↥K` has a star-like chart.
2. If `T` has a star-like chart in `X` and `e : X ≃ₜ Y` is a homeomorphism, then `e '' T` has a star-like chart.

Not claimed: any particular chart, the design, Step 2, Step 3, Theorem 8.1, standardness, DET, Poincaré.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.StarLikeSubtype

open Set
open Poincare4D.BingShrinking (StarLikeChart)

/-- **Star-like charts in subspaces and under homeomorphisms.** -/
def starLikeSubtypeTarget : Prop :=
  (∀ {X : Type} [TopologicalSpace X] {T U K : Set X}, IsOpen U → T ⊆ U → U ⊆ K → T.Nonempty →
    Nonempty (StarLikeChart T) → Nonempty (StarLikeChart (Subtype.val ⁻¹' T : Set ↥K))) ∧
  (∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) {T : Set X},
    Nonempty (StarLikeChart T) → Nonempty (StarLikeChart (e '' T)))

end Poincare4D.StarLikeSubtype
