import StarLikeChart

/-!
# Star-like charts along open embeddings (frozen target)

Generic bookkeeping for Step 3 of Freedman 1982, §8 (`SPEC.md` of this scope): a star-like chart constructed in an
open piece of a space (or in a model homeomorphic to an open piece) has to be read in the whole space. This
complements `starLikeSubtypeTarget` (restriction to a subspace, images under homeomorphisms).

**`starLikeEmbedTarget`.** If `f : X' → X` is an open embedding and a nonempty set `T ⊆ X'` has a star-like chart
(`StarLikeChart`, October library), then `f '' T` has a star-like chart in `X`.

Not claimed: any particular chart, the design, Step 3, Theorem 8.1, standardness, DET, Poincaré.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.StarLikeSubtype

open Set
open Poincare4D.BingShrinking (StarLikeChart)

/-- **Star-like charts along open embeddings.** -/
def starLikeEmbedTarget : Prop :=
  ∀ {X' X : Type} [TopologicalSpace X'] [TopologicalSpace X] (f : X' → X), Topology.IsOpenEmbedding f →
    ∀ {T : Set X'}, T.Nonempty → Nonempty (StarLikeChart T) → Nonempty (StarLikeChart (f '' T))

end Poincare4D.StarLikeSubtype
