import Submission.P4D.Port436
import Submission.P4D.FiniteAnnularIteration
import Submission.P4D.GroupedAnnularHoles

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false
open Set Metric Topology Poincare4D
open LashofFormalSpatialGerms LashofPointRelativeRepresentatives
open LashofRegularGermSSet (Parameter)
open LashofActualPerforatedCompactExtension LashofAnnularRepresentativeStageStep
open LashofFiniteAnnularStageIteration
open DS057OriginalPerforatedCarrier (TopFaces)

namespace DS061FiniteRunGroupingContract
variable {M : Type} [TopologicalSpace M] [T2Space M]
  [TopologicalSpace.MetrizableSpace M] [ChartedSpace Euclidean4 M]
  {φ : FormalRepresentative (E := Euclidean4) (Parameter (SimplexCategory.mk 0)) M Euclidean4 univ}

def stateClosed (s : RecurrenceState φ) : Set M :=
  ⋃ i, s.charts i '' closedBall 0 (s.radii i)
def stateDouble (s : RecurrenceState φ) : Set M :=
  ⋃ i, s.charts i '' closedBall 0 (2 * s.radii i)

/-- A stored original step, not a newly chosen finite extension. -/
structure BatchEntry (K : CompactExhaustion M) (n : ℕ) where
  state : RecurrenceState φ
  piece : AnnularPiece K n
  step : BatchStep K n state piece

namespace BatchEntry
variable {K : CompactExhaustion M} {n : ℕ}
abbrev Faces (e : BatchEntry (φ := φ) K n) := TopFaces e.step.g.S e.step.g.L
def normalizedCharts (e : BatchEntry (φ := φ) K n) := e.step.d.charts
def openHoles (e : BatchEntry (φ := φ) K n) : Set M :=
  ⋃ s : e.Faces, e.normalizedCharts s '' ball 0 1
def closedHoles (e : BatchEntry (φ := φ) K n) : Set M := e.step.d.closedHoles
def doubledHoles (e : BatchEntry (φ := φ) K n) : Set M :=
  ⋃ s : e.Faces, e.normalizedCharts s '' closedBall 0 2
end BatchEntry

/-- Literal membership at a position of the original dependent run.
Its constructors expose only that run's stored BatchStep values. -/
inductive EntryAt (K : CompactExhaustion M) (n : ℕ) :
    {s t : RecurrenceState φ} → {ps : List (AnnularPiece K n)} →
    FiniteRun K n s ps t → ℕ → BatchEntry (φ := φ) K n → Prop where
  | atHead : {s t : RecurrenceState φ} → {p : AnnularPiece K n} →
      {ps : List (AnnularPiece K n)} → (b : BatchStep K n s p) →
      (r : FiniteRun K n b.result ps t) →
      (EntryAt K n (FiniteRun.extendHistory b r) 0 (BatchEntry.mk s p b))
  | inTail : {s t : RecurrenceState φ} → {p : AnnularPiece K n} →
      {ps : List (AnnularPiece K n)} → (b : BatchStep K n s p) →
      (r : FiniteRun K n b.result ps t) → (i : ℕ) → (e : BatchEntry (φ := φ) K n) →
      EntryAt K n r i e → EntryAt K n (FiniteRun.extendHistory b r) (i+1) e

def earlierOpen {K : CompactExhaustion M} {n ℓ : ℕ}
    (entry : Fin ℓ → BatchEntry (φ := φ) K n) (j : Fin ℓ) : Set M :=
  ⋃ i : Fin j.val, (entry ⟨i.val,lt_trans i.isLt j.isLt⟩).openHoles
def earlierClosed {K : CompactExhaustion M} {n ℓ : ℕ}
    (entry : Fin ℓ → BatchEntry (φ := φ) K n) (j : Fin ℓ) : Set M :=
  ⋃ i : Fin j.val, (entry ⟨i.val,lt_trans i.isLt j.isLt⟩).closedHoles
def earlierDouble {K : CompactExhaustion M} {n ℓ : ℕ}
    (entry : Fin ℓ → BatchEntry (φ := φ) K n) (j : Fin ℓ) : Set M :=
  ⋃ i : Fin j.val, (entry ⟨i.val,lt_trans i.isLt j.isLt⟩).doubledHoles

/-- Checkpoint 1: actual enumeration and terminal same-hole ledger identities. -/
def EnumerationCheckpoint : Prop :=
  ∀ (K : CompactExhaustion M) (n : ℕ) {s t : RecurrenceState φ}
    {ps : List (AnnularPiece K n)} (run : FiniteRun K n s ps t),
    ∃ entry : Fin ps.length → BatchEntry (φ := φ) K n,
      (∀ j, EntryAt K n run j.val (entry j)) ∧
      (∀ j, (entry j).piece = ps.get j) ∧
      t.holes = s.holes ∪ (⋃ j, (entry j).openHoles) ∧
      stateClosed t = stateClosed s ∪ (⋃ j, (entry j).closedHoles) ∧
      stateDouble t = stateDouble s ∪ (⋃ j, (entry j).doubledHoles)

/-- Checkpoint 2: prefix identities and actual original-buffer placement. -/
def PrefixPlacementCheckpoint : Prop :=
  ∀ (K : CompactExhaustion M) (n : ℕ) {s t : RecurrenceState φ}
    {ps : List (AnnularPiece K n)} (run : FiniteRun K n s ps t)
    (entry : Fin ps.length → BatchEntry (φ := φ) K n),
    (∀ j, EntryAt K n run j.val (entry j)) →
    ∀ j,
      (entry j).state.holes = s.holes ∪ earlierOpen entry j ∧
      stateClosed (entry j).state = stateClosed s ∪ earlierClosed entry j ∧
      stateDouble (entry j).state = stateDouble s ∪ earlierDouble entry j ∧
      (entry j).piece.chart '' (entry j).step.B ⊆ interior (K (n+3)) \
        (K n ∪ (stateDouble s ∪ earlierDouble entry j))

/-! ### Single-step ledger identities -/

theorem result_holes {K : CompactExhaustion M} {n : ℕ} {s : RecurrenceState φ}
    {p : AnnularPiece K n} (b : BatchStep K n s p) :
    b.result.holes = s.holes ∪ (BatchEntry.mk s p b).openHoles := by
  ext y
  simp only [RecurrenceState.holes, BatchEntry.openHoles, BatchEntry.normalizedCharts,
    BatchStep.result, extendedCharts, extendedRadii, Sum.elim_inl, Sum.elim_inr,
    Set.mem_iUnion, Set.mem_union, Sum.exists]
  constructor
  · rintro (⟨i, hy⟩ | ⟨s', hy⟩)
    · exact Or.inl ⟨i, hy⟩
    · rw [LashofOriginalBatchRecurrenceData.originalCharts_open_hole] at hy
      exact Or.inr ⟨s', hy⟩
  · rintro (⟨i, hy⟩ | ⟨s', hy⟩)
    · exact Or.inl ⟨i, hy⟩
    · refine Or.inr ⟨s', ?_⟩
      rw [LashofOriginalBatchRecurrenceData.originalCharts_open_hole]
      exact hy

theorem result_closed {K : CompactExhaustion M} {n : ℕ} {s : RecurrenceState φ}
    {p : AnnularPiece K n} (b : BatchStep K n s p) :
    stateClosed b.result = stateClosed s ∪ (BatchEntry.mk s p b).closedHoles := by
  ext y
  simp only [stateClosed, BatchEntry.closedHoles, OriginalHoleFamily.closedHoles,
    BatchStep.result, extendedCharts, extendedRadii, Sum.elim_inl, Sum.elim_inr,
    Set.mem_iUnion, Set.mem_union, Sum.exists]
  constructor
  · rintro (⟨i, hy⟩ | ⟨s', hy⟩)
    · exact Or.inl ⟨i, hy⟩
    · rw [LashofOriginalBatchRecurrenceData.originalCharts_closed_hole] at hy
      exact Or.inr ⟨s', hy⟩
  · rintro (⟨i, hy⟩ | ⟨s', hy⟩)
    · exact Or.inl ⟨i, hy⟩
    · refine Or.inr ⟨s', ?_⟩
      rw [LashofOriginalBatchRecurrenceData.originalCharts_closed_hole]
      exact hy

theorem result_double {K : CompactExhaustion M} {n : ℕ} {s : RecurrenceState φ}
    {p : AnnularPiece K n} (b : BatchStep K n s p) :
    stateDouble b.result = stateDouble s ∪ (BatchEntry.mk s p b).doubledHoles := by
  have h2 : (2 : ℝ) * (1/4) = 1/2 := by norm_num
  ext y
  simp only [stateDouble, BatchEntry.doubledHoles, BatchEntry.normalizedCharts,
    BatchStep.result, extendedCharts, extendedRadii, Sum.elim_inl, Sum.elim_inr,
    Set.mem_iUnion, Set.mem_union, Sum.exists, h2]
  constructor
  · rintro (⟨i, hy⟩ | ⟨s', hy⟩)
    · exact Or.inl ⟨i, hy⟩
    · rw [LashofOriginalBatchRecurrenceData.originalCharts_doubled_hole] at hy
      exact Or.inr ⟨s', hy⟩
  · rintro (⟨i, hy⟩ | ⟨s', hy⟩)
    · exact Or.inl ⟨i, hy⟩
    · refine Or.inr ⟨s', ?_⟩
      rw [LashofOriginalBatchRecurrenceData.originalCharts_doubled_hole]
      exact hy

end DS061FiniteRunGroupingContract

#print axioms DS061FiniteRunGroupingContract.result_holes
#print axioms DS061FiniteRunGroupingContract.result_closed
#print axioms DS061FiniteRunGroupingContract.result_double
