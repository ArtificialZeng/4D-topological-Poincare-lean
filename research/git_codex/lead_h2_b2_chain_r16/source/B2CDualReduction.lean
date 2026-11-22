import B2SOriginalDualHighIndex

set_option autoImplicit false
open scoped Manifold ContDiff

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton TopologicalSpace

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- The full frozen dual leaf reduces to four frozen lower suppliers at the
actual reversed collar. The birth and isotopy suppliers are already discharged. -/
theorem b2s8_of_reversed_leaves {Z : RelTriad U} (D : BoundaryData Z)
    (h2 : B2S2 (reversedBoundaryData D))
    (h3 : B2S3 (reversedBoundaryData D))
    (h6 : B2S6 (reversedBoundaryData D))
    (h7 : B2S7 (reversedBoundaryData D)) : B2S8 D := by
  refine ⟨literal_b2s8_reverse D, ?_⟩
  intro _ _ _ _ _ _ hπ S hS
  exact original_dual_high_index h2 h3 h6 h7 hπ S hS

/-- Universal producers of the four lower leaves imply the entire frozen B2S8. -/
theorem b2s8_of_universal_leaves {Z : RelTriad U} (D : BoundaryData Z)
    (h2 : ∀ (Q : RelTriad U) (B : BoundaryData Q), B2S2 B)
    (h3 : ∀ (Q : RelTriad U) (B : BoundaryData Q), B2S3 B)
    (h6 : ∀ (Q : RelTriad U) (B : BoundaryData Q), B2S6 B)
    (h7 : ∀ (Q : RelTriad U) (B : BoundaryData Q), B2S7 B) : B2S8 D :=
  b2s8_of_reversed_leaves D (h2 _ _) (h3 _ _) (h6 _ _) (h7 _ _)

end Poincare4D.B2S
