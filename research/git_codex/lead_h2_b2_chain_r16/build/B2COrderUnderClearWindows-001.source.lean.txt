import B2CCriticalHeightSplit
import B2CNativeWindowOrderR2

set_option autoImplicit false
open TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P} {Z : RelTriad U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- For admissible data the full frozen ordering conclusion follows from
the original native window supplier. The normalization of the old charts,
the tie split, the swap, and the finite descent in inversions are explicit. -/
theorem b2s2_of_clear_native_windows [SigmaCompactSpace (W U)] (D : BoundaryData Z)
    (A : AdmissibleInput Z D) (win : B2CNativeWindowSupply D) : B2S2 D := by
  apply b2s2_of_admissible_native_windows A ?_ win
  intro S
  exact split_critical_heights_interior A S (fun _ hx => state_critical_native_interior S hx)

end Poincare4D.B2S
