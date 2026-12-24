import Submission.P4D.Port436
import Submission.P4D.GroupedStageClosedCover
import Submission.P4D.ActualPunctureConstructedStages
import Submission.P4D.ActualPunctureStageSmoothing

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Consume actual stage coverage and an exact grouped original-hole ledger.
Only the grouped placement and cross-layer ledger identification remain input;
no global regularity or smoothing statement is assumed. -/
noncomputable section
set_option autoImplicit false
open Set Metric Topology Poincare4D
open scoped Simplicial ContinuousMap Manifold ContDiff
open LashofFormalSpatialGerms LashofPointRelativeRepresentatives
open LashofRegularGermSSet (Parameter)
open LashofFiniteAnnularStageIteration DS060GroupedAnnularHolesContract
namespace LashofGroupedStagesCoverConsumer

/-- The original puncture smoothing consumer after the exact stage n+1 /
closed-hole-prefix n alignment. The hypothesis is an equality of the original
chart-image closed balls, not a global regular-map or smoothing certificate. -/
theorem exists_actual_puncture_smoothing_of_grouped_stage_ledger
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]
    (h : M ≃ₕ Sphere4) (p : M) :
    letI : ChartedSpace Euclidean4 ({p}ᶜ : Set M) :=
      TopologicalSpace.Opens.instChartedSpace (s := ⟨{p}ᶜ, isOpen_compl_singleton⟩)
    letI : TopologicalSpace.MetrizableSpace ({p}ᶜ : Set M) :=
      LashofActualPunctureConstructedStages.actual_puncture_metrizable h p
    ∀ (φ : FormalRepresentative (E := Euclidean4) (Parameter ⦋0⦌)
        ({p}ᶜ : Set M) Euclidean4 univ)
      (K : CompactExhaustion ({p}ᶜ : Set M)) (s : ℕ → RecurrenceState φ),
      (∀ n, CoreCoverage K n (s n)) →
      Monotone (fun n => (s n).D) →
      (∀ n, WholeOldRepresentativeAgreement
        (s n).f (s n).H (s (n+1)).f (s (n+1)).H) →
      ∀ (k : ℕ → ℕ) (b : GroupedOriginalBatches ({p}ᶜ : Set M) k),
        b.Placement K →
        (∀ n, (⋃ i : (s (n+1)).Index,
          (s (n+1)).charts i '' closedBall 0 ((s (n+1)).radii i)) =
          ⋃ m : Fin (n+1), ⋃ j : Fin (k m.val), (b.holes m.val j).closedHoles) →
        ∃ atlas : ChartedSpace Euclidean4 ({p}ᶜ : Set M),
          let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := atlas
          IsManifold 𝓘(ℝ, Euclidean4) ∞ ({p}ᶜ : Set M) := by
  let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) :=
    TopologicalSpace.Opens.instChartedSpace (s := ⟨{p}ᶜ, isOpen_compl_singleton⟩)
  let : TopologicalSpace.MetrizableSpace ({p}ᶜ : Set M) :=
    LashofActualPunctureConstructedStages.actual_puncture_metrizable h p
  intro φ K s hcore hD hOld k b hplace hledger
  obtain ⟨hsource, _hcompact, hsep, hLF, hfinite, _hunion, hprefix⟩ :=
    grouped_family_checkpoint K k b hplace
  let : ∀ n, Finite (b.Prefix n) := hfinite
  have hcover : ∀ n, K (n+1) \
      (⋃ i : b.Prefix n, b.charts (b.select n i) '' closedBall 0 1) ⊆
        (s (n+1)).D := by
    intro n
    rw [hprefix n]
    exact shifted_grouped_closed_cover K s hcore k b hledger n
  exact LashofRegularFamilyOpenImmersionEndgame.exists_actual_puncture_smoothing_of_whole_old_stages
    h p b.charts hsource hsep hLF K (fun n => (s (n+1)).D)
    (fun n => hD (Nat.le_succ (n+1)))
    (fun n => b.Prefix n) (fun n i => b.select n i) hcover
    (fun n => (s (n+1)).f) (fun n => (s (n+1)).H) (fun n => hOld (n+1))

end LashofGroupedStagesCoverConsumer
