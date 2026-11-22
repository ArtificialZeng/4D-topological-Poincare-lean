import B2S5OriginalDisk
import B2SAmbientFlowExtension
import B2SLiteralLocalBirth
import B2SStatements

set_option autoImplicit false

open scoped Manifold ContDiff

namespace Poincare4D.B2S

/-- The original disk construction and its ambient extension give the frozen B2S5. -/
theorem b2s5_holds : B2S5 :=
  ⟨literal_b2s5_disk, b2s5Extend_holds⟩

section
open Section10Skeleton ProperCobordism TopologicalSpace

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {Z : RelTriad U}

/-- Apply the original trading proposition with its birth and disk inputs supplied. -/
theorem b2s6_apply (D : BoundaryData Z) (trade : B2S6 D) :
    B2S7 D → Pi1Data Z → ∀ S : MorseState D, Ordered S → Allowed S {k | 1 ≤ k} →
      ∃ T : MorseState D, Changes S T ∧ Allowed T {k | 2 ≤ k} ∧
        countIndex T 3 = countIndex S 3 + countIndex S 1 ∧
        (∀ k, k ≠ 0 → k ≠ 1 → k ≠ 3 → countIndex T k = countIndex S k) :=
  trade literal_b2s4 b2s5_holds

end
end Poincare4D.B2S
