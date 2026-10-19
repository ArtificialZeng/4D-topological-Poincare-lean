import LashofHandleContract

noncomputable section
open Set
open scoped ContinuousMap
open LashofHandleContract Poincare4D

namespace DSCalibration

/-- **The identity instance of the step's conclusion**, with `N := expanded` fixed.  The full
conclusion of `CubicalIndexOneHandleInput` holds for the identity regular families: the handle core is
inside `expanded`, the front face of the produced family equals the old identity family, and it agrees
with the new family near the attaching region.  The general step remains open. -/
theorem identity_instance (k : ℕ) :
    handleCore ⊆ (expanded : Set Euclidean4) ∧
    ∃ F : RegularFamily (LashofHandleContract.Cube k × unitInterval) expanded Euclidean4,
      (∀ (p : LashofHandleContract.Cube k) (x : expanded),
        F.eval ((p, 0), x) =
          ((RegularFamily.identity (LashofHandleContract.Cube k) Euclidean4).restrict
            expanded).eval (p, x)) ∧
      AgreeNear attaching F.eval
        (((RegularFamily.identity (LashofHandleContract.Cube k × unitInterval)
          Euclidean4).restrict expanded).eval) := by
  refine ⟨core_subset_expanded, ?_⟩
  refine ⟨(RegularFamily.identity _ _).restrict expanded, ?_, ?_⟩
  · intro p x
    rfl
  · exact AgreeNear.refl (attaching_subset_collar.trans collar_subset_expanded) _

end DSCalibration
