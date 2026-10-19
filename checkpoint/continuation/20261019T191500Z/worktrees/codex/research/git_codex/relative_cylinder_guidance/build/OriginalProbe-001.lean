import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.UnionProd

noncomputable section
open CategoryTheory Simplicial MonoidalCategory
open HomotopicalAlgebra

namespace RelativeCylinderGuidance

universe u

open SSet.modelCategoryQuillen

variable {X Y Z : SSet.{u}}

/-- Exact relative cylinder lifting against the actual fibration. -/
example
    (A : X.Subcomplex) (p : Y ⟶ Z) [Fibration p]
    (f : A ⟶ Y) (u : X ⟶ Y) (g : X ⟶ Z) (hu : u ≫ p = g)
    (H : SSet.Homotopy f (A.ι ≫ u))
    (hH : H.h ≫ p = SemiCartesianMonoidalCategory.fst (A : SSet.{u}) Δ[1] ≫ A.ι ≫ g) :
    ∃ v : X ⟶ Y, A.ι ≫ v = f ∧ v ≫ p = g ∧
      ∃ Ht : SSet.Homotopy v u,
        (A.ι ▷ (Δ[1] : SSet)) ≫ Ht.h = H.h ∧
        Ht.h ≫ p = SemiCartesianMonoidalCategory.fst X Δ[1] ≫ g := by
  sorry

end RelativeCylinderGuidance
