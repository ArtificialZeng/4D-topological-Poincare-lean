import Submission.P4D.Port436
import Submission.P4D.InfiniteAnnularStages
import Submission.P4D.ActualGlobalFormalSeed
import Mathlib.Geometry.Manifold.Metrizable

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Actual stage construction on the original puncture. Both the global formal
seed and a genuine compact exhaustion are produced from the original hypothesis.
The puncture topology is the original subtype topology, and its atlas is the
original open-subspace atlas. No regular realization or hole-family input occurs. -/
noncomputable section
set_option autoImplicit false
open Set Metric Topology Poincare4D
open scoped Simplicial ContinuousMap Manifold
open LashofFormalSpatialGerms LashofPointRelativeRepresentatives
open LashofRegularGermSSet (Parameter)
open LashofFiniteAnnularStageIteration LashofInfiniteAnnularStages
namespace LashofActualPunctureConstructedStages

/-- Metrizability of the original puncture topology, derived from the original
homotopy-sphere hypothesis. This does not install a replacement topology. -/
theorem actual_puncture_metrizable
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]
    (h : M ≃ₕ Sphere4) (p : M) : TopologicalSpace.MetrizableSpace ({p}ᶜ : Set M) := by
  let : SecondCountableTopology M := secondCountableTopology_of_homotopyEquiv_sphere4 h
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euclidean4 M
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace 𝓘(ℝ, Euclidean4) M
  infer_instance

/-- The original homotopy four-sphere and the chosen puncture produce actual
infinite annular stages. The global formal seed has constant zero base and
the whole spatial domain. Each finite history remains available as Type data. -/
theorem exists_actual_puncture_constructed_stages
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]
    (h : M ≃ₕ Sphere4) (p : M) :
    letI : ChartedSpace Euclidean4 ({p}ᶜ : Set M) :=
      TopologicalSpace.Opens.instChartedSpace (s := ⟨{p}ᶜ, isOpen_compl_singleton⟩)
    letI : TopologicalSpace.MetrizableSpace ({p}ᶜ : Set M) :=
      actual_puncture_metrizable h p
    ∃ (φ : FormalRepresentative (E := Euclidean4) (Parameter ⦋0⦌)
        ({p}ᶜ : Set M) Euclidean4 univ)
      (K : CompactExhaustion ({p}ᶜ : Set M)) (s : ℕ → RecurrenceState φ),
      φ.domain = ⊤ ∧
      (∀ z : (Parameter ⦋0⦌) × φ.domain, φ.base z = 0) ∧
      K 1 = ∅ ∧ s 0 = initialState φ ∧
      Monotone (fun n => (s n).D) ∧
      Monotone (fun n => (s n).holes) ∧
      (∀ n, CoreCoverage K n (s n)) ∧
      (∀ n, WholeOldRepresentativeAgreement
        (s n).f (s n).H (s (n+1)).f (s (n+1)).H) ∧
      ∀ n, ∃ ps : List (AnnularPiece K n), Nonempty (FiniteRun K n (s n) ps (s (n+1))) := by
  let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) :=
    TopologicalSpace.Opens.instChartedSpace (s := ⟨{p}ᶜ, isOpen_compl_singleton⟩)
  let : TopologicalSpace.MetrizableSpace ({p}ᶜ : Set M) := actual_puncture_metrizable h p
  let : SecondCountableTopology M := secondCountableTopology_of_homotopyEquiv_sphere4 h
  let : LocallyCompactSpace ({p}ᶜ : Set M) :=
    ChartedSpace.locallyCompactSpace Euclidean4 ({p}ᶜ : Set M)
  let K := CompactExhaustion.choice ({p}ᶜ : Set M)
  obtain ⟨φ, hdomain, hbase⟩ :=
    LashofActualGlobalFormalSeed.exists_actual_puncture_global_formal_seed h p
      (ContinuousMap.const ({p}ᶜ : Set M) (0 : Euclidean4)) (Parameter ⦋0⦌)
  obtain ⟨s, hzero, hD, hholes, hcore, hagree, hrun⟩ :=
    exists_actual_infinite_annular_stages_of_exhaustion φ K
  exact ⟨φ, K.shiftr.shiftr, s, hdomain, hbase, rfl, hzero, hD, hholes,
    hcore, hagree, hrun⟩

#print axioms actual_puncture_metrizable
#print axioms exists_actual_puncture_constructed_stages
end LashofActualPunctureConstructedStages
