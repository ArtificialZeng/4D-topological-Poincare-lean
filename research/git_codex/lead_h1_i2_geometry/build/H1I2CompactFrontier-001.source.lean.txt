import H1I2Prelim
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

/-- Every arbitrary tail containing an original upper tail has compact frontier.
This supplies the compactness input without replacing X by an original stage. -/
theorem frontier_compact_of_upper_tail (R : OriginalRealization U)
    {X : Set (W U)} (h : ℕ) (htail : {x | R.inputs.level h ≤ R.function x} ⊆ X) :
    IsCompact (frontier X) := by
  have hopen : IsOpen {x | R.inputs.level h < R.function x} :=
    isOpen_lt continuous_const R.data.smooth.continuous
  have hin : {x | R.inputs.level h < R.function x} ⊆ interior X :=
    interior_maximal (fun x (hx : R.inputs.level h < R.function x) => htail hx.le) hopen
  apply (R.exhaustion.isCompact h).of_isClosed_subset isClosed_frontier
  intro w hw
  rw [R.exhaustion_eq h]
  change R.function w ≤ R.inputs.level h
  exact le_of_not_gt (fun hgt => hw.2 (hin hgt))

/-- A finite path family contributes a compact set to the old tail. -/
theorem network_added_compact {X : Set (W U)} {j : ℕ} (A : Fin j → ArcRequest X) :
    IsCompact (⋃ i, range (A i).path) :=
  isCompact_iUnion (fun i => request_range_compact (A i))
end Poincare4D.H1.Handle.H1I2
