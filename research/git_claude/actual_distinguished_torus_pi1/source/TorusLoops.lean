import CoordinateLoops

/-!
# CL-ACTUAL-DISTINGUISHED-TORUS-PI1, main target: every loop of the actual child torus is null

We prove the frozen `torusPi1ZeroTarget` and `basedPi1ZeroTarget`, and their equivalence.

- **CP1** (`coordinateLoops_holds`) makes both coordinate loops null at every base.
- **Line splitting and winding scaling** (`lineLoop_null_of_coords`) then make every line loop of
  every integer slope `(p, q)` null.
- **Classification** (`torus_loops_null`, by lifting through Mathlib's `AddCircle` covering map): every
  loop `γ` of `Circle × Circle` is path-homotopic at its base, after `childTor`, to such a line. Hence
  `childTor ∘ γ` is null.
- The based form follows from `free_iff_based`.

This is the statement that the induced map on `π₁` is zero. The nullity of the torus map `childTor`
itself is NOT claimed; it would be a strictly stronger, `π₂`-level statement.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.DistinguishedTorus

open ThreeStageMeridian (childTor lineLoop)

/-- **Main target.** -/
theorem torusPi1Zero_holds : torusPi1ZeroTarget := by
  intro T hT v j γ
  exact torus_loops_null (childTor T v j)
    (lineLoop_null_of_coords (childTor T v j) (fun α β => (coordinateLoops_holds T hT v j α β).1)
      (fun α β => (coordinateLoops_holds T hT v j α β).2)) γ

/-- The free all-loops form and the based form are equivalent, for the actual torus. -/
theorem torusPi1Zero_iff_based : torusPi1ZeroTarget ↔ basedPi1ZeroTarget := by
  constructor
  · intro h T hT v j
    exact (free_iff_based (childTor T v j)).mp (h T hT v j)
  · intro h T hT v j
    exact (free_iff_based (childTor T v j)).mpr (h T hT v j)

/-- **Based form.** -/
theorem basedPi1Zero_holds : basedPi1ZeroTarget := torusPi1Zero_iff_based.mp torusPi1Zero_holds

end Poincare4D.DistinguishedTorus
