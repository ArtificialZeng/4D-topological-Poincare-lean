import H3XReflectCharts

/-! An inhabited geometric test: real four-dimensional coordinate planes. -/
set_option autoImplicit false
namespace Poincare4D.H3X

open Thm51Rows34.R2

theorem coordinate_crossing_reversed :
    TransverseAt firstPlaneImmersion (ImmersedSurface.opposite secondPlaneImmersion) 0 0 ∧
    intersectionSign firstPlaneImmersion secondPlaneImmersion 0 0 = 1 ∧
    intersectionSign firstPlaneImmersion (ImmersedSurface.opposite secondPlaneImmersion) 0 0 = -1 := by
  have h : TransverseAt firstPlaneImmersion secondPlaneImmersion 0 0 :=
    coordinatePlaneSingle.transverse
  refine ⟨opposite_second_transverse h, coordinatePlaneSign, ?_⟩
  rw [opposite_second_sign h, coordinatePlaneSign]

#print axioms coordinate_crossing_reversed
end Poincare4D.H3X
