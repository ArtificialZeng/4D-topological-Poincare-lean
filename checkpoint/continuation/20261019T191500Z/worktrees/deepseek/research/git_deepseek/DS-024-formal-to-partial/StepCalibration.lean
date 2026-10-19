import LashofHandleContract

/-! Non-vacuity calibration for the real `CubicalIndexOneHandleInput` premises: the identity regular
families on the expanded handle satisfy the `AgreeNear attaching` hypothesis.  This checks that the
contract's hypotheses are jointly satisfiable; the step's conclusion is not proved here. -/

noncomputable section
open Set
open scoped ContinuousMap
open LashofHandleContract Poincare4D

namespace DSCalibration

/-- **The premises of the real handle step are satisfiable.**  With `U := expanded` and the identity
regular families, the `AgreeNear attaching` hypothesis holds (both eval maps are the spatial
projection). -/
theorem exists_step_premises (k : ℕ) :
    ∃ (U : TopologicalSpace.Opens Euclidean4)
      (_hUE : (U : Set Euclidean4) ⊆ expanded) (_hOA : outerAttaching ⊆ U)
      (f : RegularFamily (LashofHandleContract.Cube k) expanded Euclidean4)
      (g : RegularFamily (LashofHandleContract.Cube k × unitInterval) U Euclidean4),
      AgreeNear attaching f.eval (g.along (front k)) := by
  refine ⟨expanded, le_rfl, outer_subset_collar.trans collar_subset_expanded,
    (RegularFamily.identity _ _).restrict expanded,
    (RegularFamily.identity _ _).restrict expanded, ?_⟩
  -- both maps are the spatial projection, so they agree on `expanded`
  refine ⟨expanded, attaching_subset_collar.trans collar_subset_expanded, le_rfl, le_rfl, ?_⟩
  intro p x
  rfl

end DSCalibration
