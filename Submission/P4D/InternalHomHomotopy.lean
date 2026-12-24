import Submission.P4D.Port436
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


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
  ext n x <;> rfl

private lemma endpoint_one (K A X : SSet.{u}) (ev : K ⊗ A ⟶ X) :
    K ◁ (SSet.ι₁ : A ⟶ A ⊗ Δ[1]) ≫ (α_ K A Δ[1]).inv ≫ ev ▷ Δ[1] =
      ev ≫ SSet.ι₁ := by
  ext n x <;> rfl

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
    calc
      _ = (K ◁ SSet.ι₀ ≫ (α_ K ((ihom K).obj X) Δ[1]).inv ≫
          (ihom.ev K).app X ▷ Δ[1]) ≫ H.h := by simp only [Category.assoc]
      _ = ((ihom.ev K).app X ≫ SSet.ι₀) ≫ H.h :=
        congrArg (fun a => a ≫ H.h) (endpoint_zero K _ X ((ihom.ev K).app X))
      _ = _ := by rw [Category.assoc, H.h₀]
  h₁ := by
    change SSet.ι₁ ≫ curry _ = (ihom K).map g
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_ihom_map]
    calc
      _ = (K ◁ SSet.ι₁ ≫ (α_ K ((ihom K).obj X) Δ[1]).inv ≫
          (ihom.ev K).app X ▷ Δ[1]) ≫ H.h := by simp only [Category.assoc]
      _ = ((ihom.ev K).app X ≫ SSet.ι₁) ≫ H.h :=
        congrArg (fun a => a ≫ H.h) (endpoint_one K _ X ((ihom.ev K).app X))
      _ = _ := by rw [Category.assoc, H.h₁]
  rel := by
    ext n x
    exact (show False from x.1.property).elim

end LashofSimplicialHomotopy
