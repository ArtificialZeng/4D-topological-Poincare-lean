import H1I2NetRouting
import H1I2NetFrontier
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.H1I2
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Probe-only attempt. Never an official module or accepted theorem. -/
theorem netInjectiveRouting_holds_attempt (R : OriginalRealization U) : NetInjectiveRouting R := by
  refine ⟨1,?_⟩
  intro m n hn X N hX hInv hdeep h htail
  have hInv1 : Inv1 X := hInv.1 (by omega)
  have hdeep0 : X ⊆ {w | R.inputs.level m < R.function w} := by
    intro w hw
    exact (level_strictMono R (Nat.lt_succ_self m)).trans (hdeep hw)
  have hfinite := neat_frontier_band_finite R N m h hdeep0 htail
  have hsurjB := neat_end_surjective R N hInv1 h htail Side.bottom
  have hsurjT := neat_end_surjective R N hInv1 h htail Side.top
  have hcontrol := R.control m
  exact?
end Poincare4D.H1.Handle.H1I2
