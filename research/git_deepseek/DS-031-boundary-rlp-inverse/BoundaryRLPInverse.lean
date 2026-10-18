import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy

noncomputable section
open CategoryTheory Simplicial

namespace DS031

universe u

variable {X Y : SSet.{u}}

/-- The boundary lifting hypothesis in monomorphism form (Mathlib's `rlp_monomorphisms`). -/
theorem rlp_mono (f : X ⟶ Y) (hf : SSet.modelCategoryQuillen.I.rlp f) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp f := by
  rw [SSet.rlp_monomorphisms]
  exact hf

end DS031
