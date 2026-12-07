import Poincare4DModern.Outer.BKKPR20_Step1_W2NonVacuitySource5D
import Poincare4DModern.Outer.BKKPR20_Step1_W2NonVacuityBirth5D

/-! Concrete non-vacuity of the adopted Step 1B bounded-spread package.
On the actual Euclidean product cylinder, a single compact local birth
produces nonempty index-two and index-three handle index families. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical

/-- The actual bounded-spread cobordism package is inhabited on
`CappedCylinder (Set.univ : Set Euc4)` with at least one index-2 handle
and at least one index-3 handle. -/
theorem bkkpr20_step1B_package_nonvacuous :
    ∃ S : BoundedSpreadPure23Data5D isOpen_univ w2ModelCappedEndData
        (Homeomorph.Set.univ Euc4) w2ModelRadius,
      Nonempty (BoundedSpreadCobordismPackage5D S) ∧
      Nonempty (Σ n : ℕ, Fin (S.slabCount 2 n)) ∧
      Nonempty (Σ n : ℕ, Fin (S.slabCount 3 n)) := by
  obtain ⟨S,C,hreg,hvert,hF,hr,hV0,hV1⟩ := w2_exists_regular_vertical_model_source
  let p₀ : CappedInterior (Set.univ : Set Euc4) :=
    ⟨⟨(0,⟨1/2,by norm_num,by norm_num⟩),Or.inr trivial⟩,
      by constructor <;> norm_num⟩
  have hp₀ : S.F_self p₀.1 = 5/2 := by
    rw [hF]
    norm_num [cappedHeight,p₀]
  exact w2_exists_nonempty_23_package_of_regular_source S C hreg hvert p₀ hp₀

#print axioms bkkpr20_step1B_package_nonvacuous
end Poincare4DModern.Outer
