import Submission.P4D.Port436
import Submission.P4D.ZeroHandleExtension
import Submission.P4D.NormedCompactConvexDifferential
import Submission.P4D.RelativeComparisonContract
import Submission.P4D.KanHomotopyJoin
import Submission.P4D.EmptySpatialGermExt

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! The actual zero-handle is D⁰ × D⁴. Its existing absolute differential
comparison and literal empty attaching carrier supply strict relative data. -/
noncomputable section
set_option autoImplicit false
open Set Metric CategoryTheory

namespace LashofOriginalZeroHandleComparison
open LashofZeroHandle LashofRelativeComparisonIsoTransport

theorem core_eq_product : core = closedBall (0 : Side) 1 ×ˢ closedBall (0 : Free) 1 := by
  ext x
  simp [core, mem_closedBall, dist_zero_right]

theorem core_compact : IsCompact core := by
  rw [core_eq_product]
  exact (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)

theorem core_convex : Convex ℝ core := by
  rw [core_eq_product]
  exact (convex_closedBall (0 : Side) 1).prod (convex_closedBall (0 : Free) 1)

theorem attaching_subset_core : attaching ⊆ core := by
  rw [attaching_eq_empty]
  exact empty_subset _

/-- The relative consumer uses the actual core inverse. Exact restriction of
both the map and WHOLE chosen homotopy follows at the empty spatial carrier;
no uniqueness of representatives or empty parameter assumption is used. -/
theorem zero_model_relative_comparison :
    StrictRelativeComparison
      (LashofRegularGermSSet.restriction (Q := Space) attaching_subset_core)
      (LashofFormalGermSSet.restriction (E := Space) (Q := Space) attaching_subset_core)
      (LashofFormalGermSSet.differential (E := Space) Space Space core)
      (LashofFormalGermSSet.differential (E := Space) Space Space attaching) := by
  obtain ⟨r, _, ⟨G⟩⟩ :=
    LashofNormedCompactConvexDifferential.actual_compact_convex_differential_homotopy_equivalence
      finrank_space core_compact core_convex 0 (by simp [core])
  intro K f₂ φ₁ h₂
  refine ⟨φ₁ ≫ r, ?_, ?_⟩
  · exact LashofEmptySpatialGermExt.regular_map_eq_of_empty attaching_eq_empty _ _ _
  · have h₁ : SSet.Homotopy
        ((φ₁ ≫ r) ≫ LashofFormalGermSSet.differential (E := Space) Space Space core) φ₁ := by
      simpa only [Category.assoc, Category.comp_id] using
        LashofKanHomotopyJoin.whiskerLeft φ₁ G
    exact ⟨h₁, LashofEmptySpatialGermExt.formal_map_eq_of_empty attaching_eq_empty _ _ _⟩

end LashofOriginalZeroHandleComparison
#print axioms LashofOriginalZeroHandleComparison.core_eq_product
#print axioms LashofOriginalZeroHandleComparison.core_compact
#print axioms LashofOriginalZeroHandleComparison.core_convex
#print axioms LashofOriginalZeroHandleComparison.attaching_subset_core
#print axioms LashofOriginalZeroHandleComparison.zero_model_relative_comparison
