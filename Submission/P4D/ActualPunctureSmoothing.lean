import Submission.P4D.Port436
import Submission.P4D.ActualHistoryGrouping
import Submission.P4D.EnumerationCompletion
import Submission.P4D.FiniteRunPrefixCompletion
import Submission.P4D.ActualPunctureConstructedStages
import Submission.P4D.GroupedStagesSmoothingConsumer

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Actual smoothing on the original puncture, with the formal seed, compact
exhaustion, infinite stages, enumeration, placement and exact closed-hole ledger
all supplied by proved constructions. No stage or smoothing input remains. -/
noncomputable section
set_option autoImplicit false
open Set Metric Topology Poincare4D
open scoped Simplicial ContinuousMap Manifold ContDiff
namespace LashofActualStageHoleGlobalization

/-- The original homotopy four-sphere hypothesis supplies a compatible smooth
atlas on the original puncture topology. This proves no Euclidean recognition
or proper product statement. -/
theorem exists_actual_puncture_smoothing
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]
    (h : M ≃ₕ Sphere4) (p : M) :
    ∃ atlas : ChartedSpace Euclidean4 ({p}ᶜ : Set M),
      let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := atlas
      IsManifold 𝓘(ℝ, Euclidean4) ∞ ({p}ᶜ : Set M) := by
  let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) :=
    TopologicalSpace.Opens.instChartedSpace (s := ⟨{p}ᶜ, isOpen_compl_singleton⟩)
  let : TopologicalSpace.MetrizableSpace ({p}ᶜ : Set M) :=
    LashofActualPunctureConstructedStages.actual_puncture_metrizable h p
  obtain ⟨φ, K, s, _hdomain, _hbase, _hK, hzero, hD, _hholes, hcore, hOld, hrun⟩ :=
    LashofActualPunctureConstructedStages.exists_actual_puncture_constructed_stages h p
  obtain ⟨k, b, hplace, hledger⟩ := exists_grouped_original_history
    DS061EnumerationCompletion.enumeration_checkpoint
    LashofFiniteRunPrefixCompletion.prefix_placement_checkpoint K s hzero hrun
  exact LashofGroupedStagesCoverConsumer.exists_actual_puncture_smoothing_of_grouped_stage_ledger
    h p φ K s hcore hD hOld k b hplace hledger

#print axioms exists_actual_puncture_smoothing
end LashofActualStageHoleGlobalization
