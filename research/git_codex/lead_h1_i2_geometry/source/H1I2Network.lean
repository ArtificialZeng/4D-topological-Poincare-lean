import H1I2CompactFrontier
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

/-- Attempt 3: derive local path-connected neat neighborhoods from regularity. -/
theorem networkLeaf_holds (R : OriginalRealization U) : NetworkLeaf R := by
  refine ⟨1, ?_⟩
  intro m n hn X N hX hInv hdeep h htail
  have hfrontier := frontier_compact_of_upper_tail R h htail
  have hlocalNeat : ∀ w ∈ frontier X, ∃ O : Set (W U),
      IsOpen O ∧ w ∈ O ∧ IsPathConnected (O ∩ X) := by
    intro w hw
    have hlevel : N.ρ w = N.c := by
      rwa [neat_frontier_eq N] at hw
    have hregular := N.regular w hlevel
    exact?
  have hcontrol := R.control m
  have hbottom := R.bottom_deformation
  have htop := R.top_deformation
  exact?
end Poincare4D.H1.Handle.H1I2
