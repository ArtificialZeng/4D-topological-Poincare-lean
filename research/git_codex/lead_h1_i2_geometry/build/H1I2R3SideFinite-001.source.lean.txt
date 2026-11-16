import H1I2R3SideLocal
import H1I2R3FiniteFrontier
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

theorem finite_bottom_branches (R : OriginalRealization U) {X : Set (W U)}
    (N : NeatFrontier U X) (h : ℕ) (htail : {w | R.inputs.level h ≤ R.function w} ⊆ X) :
    ∃ t : Finset ((bottom (U : Set P)) ⁻¹' X),
      ∀ x : ((bottom (U : Set P)) ⁻¹' X), ∃ y ∈ t, Joined x y := by
  letI : ContractibleSpace (W U) := R.contractible
  have hsurj : Surjective R.bottom_retraction :=
    fun p => ⟨bottom (U : Set P) p,DFunLike.congr_fun R.bottom_retracts p⟩
  letI : ConnectedSpace P := hsurj.connectedSpace R.bottom_retraction.continuous
  letI := bottom_tail_locallyPathConnected R N
  obtain ⟨t,ht⟩ := finite_components_compact_frontier
    ((bottom (U : Set P)) ⁻¹' X) ((neat_isClosed N).preimage (bottom (U : Set P)).continuous)
    ((bottom (U : Set P)) ⁻¹' frontier X)
    (R.bottom_proper.isCompact_preimage (frontier_compact_of_upper_tail R h htail))
    ((bottom (U : Set P)).continuous.frontier_preimage_subset X)
  refine ⟨t,?_⟩
  intro x
  obtain ⟨y,hy,hxy⟩ := ht x
  exact ⟨y,hy,(connectedComponent_eq_iff_joined x y).mp hxy⟩

theorem finite_top_branches (R : OriginalRealization U) {X : Set (W U)}
    (N : NeatFrontier U X) (h : ℕ) (htail : {w | R.inputs.level h ≤ R.function w} ⊆ X) :
    ∃ t : Finset ((top (U : Set P)) ⁻¹' X),
      ∀ x : ((top (U : Set P)) ⁻¹' X), ∃ y ∈ t, Joined x y := by
  letI : ContractibleSpace (W U) := R.contractible
  have hsurj : Surjective R.top_retraction :=
    fun p => ⟨top (U : Set P) p,DFunLike.congr_fun R.top_retracts p⟩
  letI : ConnectedSpace U := hsurj.connectedSpace R.top_retraction.continuous
  letI := top_tail_locallyPathConnected R N
  obtain ⟨t,ht⟩ := finite_components_compact_frontier
    ((top (U : Set P)) ⁻¹' X) ((neat_isClosed N).preimage (top (U : Set P)).continuous)
    ((top (U : Set P)) ⁻¹' frontier X)
    (R.top_proper.isCompact_preimage (frontier_compact_of_upper_tail R h htail))
    ((top (U : Set P)).continuous.frontier_preimage_subset X)
  refine ⟨t,?_⟩
  intro x
  obtain ⟨y,hy,hxy⟩ := ht x
  exact ⟨y,hy,(connectedComponent_eq_iff_joined x y).mp hxy⟩
end Poincare4D.H1.Handle.H1I2
