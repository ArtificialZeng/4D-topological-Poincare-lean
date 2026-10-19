import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes

/-! Genuine simplicial homotopies are preserved by each internal-hom functor. -/

open CategoryTheory MonoidalCategory MonoidalClosed
open scoped Simplicial

universe u

noncomputable section

namespace LashofSimplicialHomotopy

variable {X Y : SSet.{u}}

private lemma endpoint_zero (K A X : SSet.{u}) (ev : K ⊗ A ⟶ X) :
    K ◁ (SSet.ι₀ : A ⟶ A ⊗ Δ[1]) ≫ (α_ K A Δ[1]).inv ≫ ev ▷ Δ[1] =
      ev ≫ SSet.ι₀ := by
  ext n x
  rfl

private lemma endpoint_one (K A X : SSet.{u}) (ev : K ⊗ A ⟶ X) :
    K ◁ (SSet.ι₁ : A ⟶ A ⊗ Δ[1]) ≫ (α_ K A Δ[1]).inv ≫ ev ▷ Δ[1] =
      ev ≫ SSet.ι₁ := by
  ext n x
  rfl

/-- Apply the internal-hom functor to a genuine simplicial-interval homotopy.
The new homotopy is the curry of evaluation followed by the original homotopy. -/
def mapInternalHom (K : SSet.{u}) {f g : X ⟶ Y} (H : SSet.Homotopy f g) :
    SSet.Homotopy ((ihom K).map f) ((ihom K).map g) where
  h := curry ((α_ K ((ihom K).obj X) Δ[1]).inv ≫
    (ihom.ev K).app X ▷ Δ[1] ≫ H.h)
  h₀ := by
    change SSet.ι₀ ≫ curry _ = (ihom K).map f
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_ihom_map]
    rw [← Category.assoc, ← Category.assoc, endpoint_zero, Category.assoc, H.h₀]
  h₁ := by
    change SSet.ι₁ ≫ curry _ = (ihom K).map g
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_ihom_map]
    rw [← Category.assoc, ← Category.assoc, endpoint_one, Category.assoc, H.h₁]
  rel := by
    ext n x
    exact (show False from x.1.property).elim

end LashofSimplicialHomotopy
