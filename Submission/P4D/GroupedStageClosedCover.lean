import Submission.P4D.Port436
import Submission.P4D.InfiniteAnnularStages
import Submission.P4D.GroupedAnnularHoles

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! The original state holes, with their unchanged radii, provide the precise
closed-hole prefix needed by the global consumer after shifting stage n to n+1. -/
noncomputable section
set_option autoImplicit false
open Set Metric Topology Poincare4D
open scoped Simplicial ContinuousMap
open LashofFormalSpatialGerms LashofPointRelativeRepresentatives
open LashofRegularGermSSet (Parameter)
open LashofFiniteAnnularStageIteration DS060GroupedAnnularHolesContract
namespace LashofGroupedStagesCoverConsumer

variable {M : Type} [TopologicalSpace M]
  [TopologicalSpace.MetrizableSpace M] [ChartedSpace Euclidean4 M]
  {φ : FormalRepresentative (E := Euclidean4) (Parameter ⦋0⦌) M Euclidean4 univ}

/-- Notational abbreviation for the original closed-hole union. Its expansion
is definitionally the same ledger used by DS061; no alternate hole set is chosen. -/
abbrev stateClosed (s : RecurrenceState φ) : Set M :=
  ⋃ i : s.Index, s.charts i '' closedBall 0 (s.radii i)

theorem state_open_subset_closed (s : RecurrenceState φ) : s.holes ⊆ stateClosed s := by
  apply iUnion_mono
  intro i
  exact image_mono ball_subset_closedBall

/-- The original open-hole core coverage implies the same closed-hole coverage.
No continuity or normalization claim is hidden in this inclusion. -/
theorem core_closed_coverage (K : CompactExhaustion M) (n : ℕ)
    (s : RecurrenceState φ) (hcore : CoreCoverage K n s) :
    K (n+1) \ stateClosed s ⊆ s.D := by
  rintro x ⟨hx, hn⟩
  exact hcore ⟨hx, fun ho => hn (state_open_subset_closed s ho)⟩

/-- Layer n has already been fully executed in state n+1. The consumer asks
only for K(n+1), whereas that state covers the larger K(n+2). -/
theorem shifted_grouped_closed_cover
    (K : CompactExhaustion M) (s : ℕ → RecurrenceState φ)
    (hcore : ∀ n, CoreCoverage K n (s n))
    (k : ℕ → ℕ) (b : GroupedOriginalBatches M k)
    (hledger : ∀ n, stateClosed (s (n+1)) =
      ⋃ m : Fin (n+1), ⋃ j : Fin (k m.val), (b.holes m.val j).closedHoles) :
    ∀ n, K (n+1) \
      (⋃ m : Fin (n+1), ⋃ j : Fin (k m.val), (b.holes m.val j).closedHoles) ⊆
        (s (n+1)).D := by
  intro n
  rw [← hledger n]
  rintro x ⟨hx, hn⟩
  apply core_closed_coverage K (n+1) (s (n+1)) (hcore (n+1))
  exact ⟨interior_subset (K.subset_interior_succ (n+1) hx), hn⟩

end LashofGroupedStagesCoverConsumer
