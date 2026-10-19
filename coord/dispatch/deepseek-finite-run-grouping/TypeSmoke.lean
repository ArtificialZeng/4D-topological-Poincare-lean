import FiniteAnnularIteration
import GroupedAnnularHoles

/-! DS061 specifications only. No proposed checkpoint is asserted as proved. -/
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

/-- Checkpoint 2: prefix identities and actual original-buffer placement
derived from the run, not supplied as independent avoidance assumptions. -/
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

#check EnumerationCheckpoint (φ := φ)
#check PrefixPlacementCheckpoint (φ := φ)
#check FiniteRun.emptyHistory
#check FiniteRun.extendHistory
#check BatchStep.result
#check DS060GroupedAnnularHolesContract.GroupedOriginalBatches

/-- Type smoke only: exact data required for the downstream per-layer fields. -/
def groupedConsumerFields (K : CompactExhaustion M) (k : ℕ → ℕ)
    (entry : ∀ n, Fin (k n) → BatchEntry (φ := φ) K n) :
    DS060GroupedAnnularHolesContract.GroupedOriginalBatches M k where
  chart n j := (entry n j).piece.chart
  oldCarrier n j := (entry n j).state.D
  target _ _ := univ
  buffer n j := (entry n j).step.B
  compactPiece n j := remainder K n (entry n j).state (entry n j).piece
  geometry n j := (entry n j).step.g
  holes n j := (entry n j).step.d

end DS061FiniteRunGroupingContract
