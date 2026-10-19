import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

noncomputable section
open CategoryTheory Simplicial

namespace DS031

universe u

variable {X Y : SSet.{u}}

/-- The degreewise two-copy simplicial set. -/
def TwoCopies (X : SSet.{u}) : SSet.{u} where
  obj n := X.obj n ⊕ X.obj n
  map {n m} f : (X.obj n ⊕ X.obj n) → (X.obj m ⊕ X.obj m) := Sum.map (X.map f) (X.map f)
  map_id n := by ext x; cases x <;> rfl
  map_comp {m n k} f g := by ext x; cases x <;> rfl

/-- The left inclusion. -/
def left (X : SSet.{u}) : X ⟶ TwoCopies X where
  app n : X.obj n → (TwoCopies X).obj n := Sum.inl
  naturality _ _ _ := rfl

/-- The right inclusion. -/
def right (X : SSet.{u}) : X ⟶ TwoCopies X where
  app n : X.obj n → (TwoCopies X).obj n := Sum.inr
  naturality _ _ _ := rfl

/-- The endpoint map from the two copies into the cylinder. -/
def jmap (X : SSet.{u}) : TwoCopies X ⟶ X ⊗ Δ[1] where
  app n : (TwoCopies X).obj n → (X ⊗ Δ[1]).obj n := Sum.elim (fun a => (SSet.ι₀.app n a)) (fun b => (SSet.ι₁.app n b))
  naturality := by
    intro m n f
    ext x
    cases x <;> rfl

end DS031
