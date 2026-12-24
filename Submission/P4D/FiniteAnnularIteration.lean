import Submission.P4D.Port436
import Submission.P4D.AnnularRecurrenceState

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false
namespace LashofFiniteAnnularStageIteration

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [TopologicalSpace.MetrizableSpace M] [ChartedSpace Poincare4D.Euclidean4 M]
  {φ : LashofFormalSpatialGerms.FormalRepresentative (E := Poincare4D.Euclidean4)
    (LashofRegularGermSSet.Parameter (SimplexCategory.mk 0)) M Poincare4D.Euclidean4 Set.univ}

/-- The literal finite generated history. Every cons stores the actual g/d,
normalized chart identity, annular placement, and adjacent whole-I agreement.
The next state's index is the original Sum extension by construction. -/
inductive FiniteRun (K : CompactExhaustion M) (n : ℕ) :
    RecurrenceState φ → List (AnnularPiece K n) → RecurrenceState φ → Type 1 where
  | emptyHistory : (state : RecurrenceState φ) → FiniteRun K n state List.nil state
  | extendHistory : {s t : RecurrenceState φ} → {p : AnnularPiece K n} →
      {ps : List (AnnularPiece K n)} →
      (batch : BatchStep K n s p) → FiniteRun K n batch.result ps t →
      FiniteRun K n s (p :: ps) t

open Set Metric Topology Poincare4D
open scoped Simplicial ContinuousMap
open LashofFormalSpatialGerms LashofPointRelativeRepresentatives
open LashofRegularGermSSet (Parameter)
open LashofActualPerforatedCompactExtension

/-- Actual finite iteration, without a stage-existence assumption. -/
theorem exists_finite_annular_iteration (K : CompactExhaustion M) (n : ℕ)
    (s : RecurrenceState φ) (hcore : CoreCoverage K n s)
    (ps : List (AnnularPiece K n)) :
    ∃ t : RecurrenceState φ,
      Nonempty (FiniteRun K n s ps t) ∧
      s.D ⊆ t.D ∧ s.holes ⊆ t.holes ∧
      (∀ p ∈ ps, (p.chart '' p.compact) \ t.holes ⊆ t.D) ∧
      CoreCoverage K n t ∧ WholeOldRepresentativeAgreement s.f s.H t.f t.H := by
  induction ps generalizing s with
  | nil =>
    refine ⟨s, ⟨FiniteRun.emptyHistory s⟩, subset_rfl, subset_rfl, ?_, hcore, ?_⟩
    · simp
    · exact wholeOldRepresentativeAgreement_of_germ_eq subset_rfl s.f s.H s.f s.H rfl rfl
  | cons p ps ih =>
    obtain ⟨b⟩ := exists_batch_step K n s hcore p
    obtain ⟨t, hrun, hD, hHoles, hPieces, hCore, hAgree⟩ :=
      ih b.result b.core_coverage
    obtain ⟨run⟩ := hrun
    refine ⟨t, ⟨FiniteRun.extendHistory b run⟩,
      b.old_subset.trans hD, b.old_holes_subset.trans hHoles, ?_, hCore, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · rintro x ⟨hx, hn⟩
        exact hD (b.piece_coverage ⟨hx, fun h => hn (hHoles h)⟩)
      · exact hPieces q hq
    · exact wholeOldRepresentativeAgreement_trans b.old_subset hD
        s.f s.H b.result.f b.result.H t.f t.H b.agreement hAgree

omit [T2Space M] in
/-- Previously completed compact pieces remain covered throughout the finite run. -/
theorem coverage_retained {s t : RecurrenceState φ}
    (hD : s.D ⊆ t.D) (hHoles : s.holes ⊆ t.holes)
    (T : Set M) (hT : T \ s.holes ⊆ s.D) : T \ t.holes ⊆ t.D := by
  rintro x ⟨hx, hn⟩
  exact hD (hT ⟨hx, fun h => hn (hHoles h)⟩)

/-- One whole exhaustion layer: the finite chart list is produced from the
actual original manifold and compact exhaustion, then every step is executed. -/
theorem exists_next_exhaustion_stage (K : CompactExhaustion M) (n : ℕ)
    (s : RecurrenceState φ) (hcore : CoreCoverage K n s) :
    ∃ (ps : List (AnnularPiece K n)) (t : RecurrenceState φ),
      Nonempty (FiniteRun K n s ps t) ∧
      s.D ⊆ t.D ∧ s.holes ⊆ t.holes ∧
      CoreCoverage K (n+1) t ∧
      WholeOldRepresentativeAgreement s.f s.H t.f t.H := by
  classical
  obtain ⟨k, χ, C, hC, hsrc, hplace, hcover⟩ :=
    LashofCompactChartPieces.exists_annular_chart_pieces K n
  let pieces : Fin k → AnnularPiece K n :=
    fun i => ⟨χ i, C i, hC i, hsrc i, hplace i⟩
  let ps := List.ofFn pieces
  obtain ⟨t, hrun, hD, hHoles, hPieces, _hCore, hAgree⟩ :=
    exists_finite_annular_iteration K n s hcore ps
  refine ⟨ps, t, hrun, hD, hHoles, ?_, hAgree⟩
  rintro x ⟨hx, hn⟩
  have hx' : x ∈ K (n+2) := by simpa [Nat.add_assoc] using hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hx')
  have hmem : pieces i ∈ ps := List.mem_ofFn.mpr ⟨i, rfl⟩
  exact hPieces (pieces i) hmem ⟨hi, hn⟩

end LashofFiniteAnnularStageIteration
