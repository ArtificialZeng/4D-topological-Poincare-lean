import Submission.P4D.Port436
import Submission.P4D.ActualCompactConvexDifferential
import Submission.P4D.OneHandleConvex

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
open Set CategoryTheory Poincare4D
open LashofHandleContract DS042OneHandleTrace DS043OneHandleConvex

namespace LashofOneHandleDifferential

/-- Actual whole original cylindrical core, not a renamed round disk. -/
theorem original_core_differential_homotopy_equivalence :
    ∃ r : LashofFormalGermSSet.formal (E := Euclidean4) Euclidean4 Euclidean4 handleCore ⟶
        LashofRegularGermSSet.regular Euclidean4 Euclidean4 handleCore,
      Nonempty (SSet.Homotopy
        (LashofFormalGermSSet.differential (E := Euclidean4) Euclidean4 Euclidean4 handleCore ≫ r)
        (𝟙 _)) ∧
      Nonempty (SSet.Homotopy
        (r ≫ LashofFormalGermSSet.differential (E := Euclidean4) Euclidean4 Euclidean4 handleCore)
        (𝟙 _)) :=
  LashofActualCompactConvexDifferential.actual_compact_convex_differential_homotopy_equivalence
    (by simp [Euclidean4]) core_compact core_convex 0 zero_mem_core

/-- Original negative thin attaching disk and its original ambient germ complex. -/
theorem negative_trace_differential_homotopy_equivalence :
    ∃ r : LashofFormalGermSSet.formal (E := Euclidean4) Euclidean4 Euclidean4 negativeTrace ⟶
        LashofRegularGermSSet.regular Euclidean4 Euclidean4 negativeTrace,
      Nonempty (SSet.Homotopy
        (LashofFormalGermSSet.differential (E := Euclidean4) Euclidean4 Euclidean4 negativeTrace ≫ r)
        (𝟙 _)) ∧
      Nonempty (SSet.Homotopy
        (r ≫ LashofFormalGermSSet.differential (E := Euclidean4) Euclidean4 Euclidean4 negativeTrace)
        (𝟙 _)) :=
  LashofActualCompactConvexDifferential.actual_compact_convex_differential_homotopy_equivalence
    (by simp [Euclidean4]) negative_compact negative_convex _ negative_center_mem

/-- Original positive thin attaching disk and its original ambient germ complex. -/
theorem positive_trace_differential_homotopy_equivalence :
    ∃ r : LashofFormalGermSSet.formal (E := Euclidean4) Euclidean4 Euclidean4 positiveTrace ⟶
        LashofRegularGermSSet.regular Euclidean4 Euclidean4 positiveTrace,
      Nonempty (SSet.Homotopy
        (LashofFormalGermSSet.differential (E := Euclidean4) Euclidean4 Euclidean4 positiveTrace ≫ r)
        (𝟙 _)) ∧
      Nonempty (SSet.Homotopy
        (r ≫ LashofFormalGermSSet.differential (E := Euclidean4) Euclidean4 Euclidean4 positiveTrace)
        (𝟙 _)) :=
  LashofActualCompactConvexDifferential.actual_compact_convex_differential_homotopy_equivalence
    (by simp [Euclidean4]) positive_compact positive_convex _ positive_center_mem

end LashofOneHandleDifferential
#print axioms LashofOneHandleDifferential.original_core_differential_homotopy_equivalence
#print axioms LashofOneHandleDifferential.negative_trace_differential_homotopy_equivalence
#print axioms LashofOneHandleDifferential.positive_trace_differential_homotopy_equivalence
