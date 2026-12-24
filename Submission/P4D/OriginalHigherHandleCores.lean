import Submission.P4D.Port436
import Submission.P4D.NormedCompactConvexDifferential
import Submission.P4D.TwoHandleGeometry
import Submission.P4D.ThreeHandleGeometry

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Actual original product-norm higher-handle cores. Neither product is
asserted to have a norm-compatible inner product. The original core and
original self-model tangent-microbundle differential are retained. -/
noncomputable section
set_option autoImplicit false
open Set CategoryTheory
namespace LashofOriginalHigherHandleCores

/-- Convexity of the literal original two-handle core. -/
theorem two_core_convex : Convex ℝ LashofTwoHandleGeometry.core := by
  have hset : LashofTwoHandleGeometry.core =
      Metric.closedBall (0 : LashofTwoHandleGeometry.Plane) 1 ×ˢ
      Metric.closedBall (0 : LashofTwoHandleGeometry.Plane) 1 := by
    ext x
    simp [LashofTwoHandleGeometry.core, Metric.mem_closedBall, dist_zero_right]
  rw [hset]
  exact (convex_closedBall (0 : LashofTwoHandleGeometry.Plane) 1).prod
    (convex_closedBall (0 : LashofTwoHandleGeometry.Plane) 1)

/-- Two-sided comparison for the original two-handle core in its ordinary
product norm, with no remaining comparison or model-transport input. -/
theorem two_core_differential_homotopy_equivalence :
    ∃ r : LashofFormalGermSSet.formal (E := LashofTwoHandleGeometry.Space)
        LashofTwoHandleGeometry.Space LashofTwoHandleGeometry.Space LashofTwoHandleGeometry.core ⟶
        LashofRegularGermSSet.regular LashofTwoHandleGeometry.Space LashofTwoHandleGeometry.Space LashofTwoHandleGeometry.core,
      Nonempty (SSet.Homotopy
        (LashofFormalGermSSet.differential (E := LashofTwoHandleGeometry.Space)
          LashofTwoHandleGeometry.Space LashofTwoHandleGeometry.Space LashofTwoHandleGeometry.core ≫ r)
        (𝟙 (LashofRegularGermSSet.regular LashofTwoHandleGeometry.Space LashofTwoHandleGeometry.Space LashofTwoHandleGeometry.core))) ∧
      Nonempty (SSet.Homotopy
        (r ≫ LashofFormalGermSSet.differential (E := LashofTwoHandleGeometry.Space)
          LashofTwoHandleGeometry.Space LashofTwoHandleGeometry.Space LashofTwoHandleGeometry.core)
        (𝟙 (LashofFormalGermSSet.formal (E := LashofTwoHandleGeometry.Space)
          LashofTwoHandleGeometry.Space LashofTwoHandleGeometry.Space LashofTwoHandleGeometry.core))) := by
  exact LashofNormedCompactConvexDifferential.actual_compact_convex_differential_homotopy_equivalence
    LashofTwoHandleGeometry.finrank_space LashofTwoHandleGeometry.isCompact_core
    two_core_convex 0 (by constructor <;> simp)

/-- Convexity of the literal original three-handle core. -/
theorem three_core_convex : Convex ℝ LashofThreeHandleGeometry.core := by
  have hset : LashofThreeHandleGeometry.core =
      Metric.closedBall (0 : LashofThreeHandleGeometry.Side) 1 ×ˢ
      Metric.closedBall (0 : LashofThreeHandleGeometry.Free) 1 := by
    ext x
    simp [LashofThreeHandleGeometry.core, Metric.mem_closedBall, dist_zero_right]
  rw [hset]
  exact (convex_closedBall (0 : LashofThreeHandleGeometry.Side) 1).prod
    (convex_closedBall (0 : LashofThreeHandleGeometry.Free) 1)

/-- Two-sided comparison for the original three-handle core in its ordinary
product norm, with no remaining comparison or model-transport input. -/
theorem three_core_differential_homotopy_equivalence :
    ∃ r : LashofFormalGermSSet.formal (E := LashofThreeHandleGeometry.Space)
        LashofThreeHandleGeometry.Space LashofThreeHandleGeometry.Space LashofThreeHandleGeometry.core ⟶
        LashofRegularGermSSet.regular LashofThreeHandleGeometry.Space LashofThreeHandleGeometry.Space LashofThreeHandleGeometry.core,
      Nonempty (SSet.Homotopy
        (LashofFormalGermSSet.differential (E := LashofThreeHandleGeometry.Space)
          LashofThreeHandleGeometry.Space LashofThreeHandleGeometry.Space LashofThreeHandleGeometry.core ≫ r)
        (𝟙 (LashofRegularGermSSet.regular LashofThreeHandleGeometry.Space LashofThreeHandleGeometry.Space LashofThreeHandleGeometry.core))) ∧
      Nonempty (SSet.Homotopy
        (r ≫ LashofFormalGermSSet.differential (E := LashofThreeHandleGeometry.Space)
          LashofThreeHandleGeometry.Space LashofThreeHandleGeometry.Space LashofThreeHandleGeometry.core)
        (𝟙 (LashofFormalGermSSet.formal (E := LashofThreeHandleGeometry.Space)
          LashofThreeHandleGeometry.Space LashofThreeHandleGeometry.Space LashofThreeHandleGeometry.core))) := by
  exact LashofNormedCompactConvexDifferential.actual_compact_convex_differential_homotopy_equivalence
    LashofThreeHandleGeometry.finrank_space LashofThreeHandleGeometry.isCompact_core
    three_core_convex 0 (by constructor <;> simp)

#print axioms two_core_convex
#print axioms two_core_differential_homotopy_equivalence
#print axioms three_core_convex
#print axioms three_core_differential_homotopy_equivalence
end LashofOriginalHigherHandleCores
