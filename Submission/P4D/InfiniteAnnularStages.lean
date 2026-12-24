import Submission.P4D.Port436
import Submission.P4D.InitialAnnularState
import Submission.P4D.FiniteAnnularIteration

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Construct the actual countable sequence by repeatedly executing the proved
finite compact-chart construction. Each link retains its literal finite history.
There is no successor-existence premise and no assumed global regular family. -/
noncomputable section
set_option autoImplicit false
open Set Metric Topology Poincare4D
open scoped Simplicial ContinuousMap
open LashofFormalSpatialGerms LashofPointRelativeRepresentatives
open LashofRegularGermSSet (Parameter)
open LashofFiniteAnnularStageIteration LashofActualPerforatedCompactExtension

namespace LashofInfiniteAnnularStages
variable {M : Type} [TopologicalSpace M] [T2Space M]
  [TopologicalSpace.MetrizableSpace M] [ChartedSpace Euclidean4 M]
  {φ : FormalRepresentative (E := Euclidean4) (Parameter ⦋0⦌) M Euclidean4 univ}

structure CoveredStage (K : CompactExhaustion M) (n : ℕ) where
  state : RecurrenceState φ
  core : CoreCoverage K n state

structure ActualSuccessor (K : CompactExhaustion M) (n : ℕ)
    (s : CoveredStage (φ := φ) K n) where
  pieces : List (AnnularPiece K n)
  next : CoveredStage (φ := φ) K (n+1)
  history : FiniteRun K n s.state pieces next.state
  carrier_inclusion : s.state.D ⊆ next.state.D
  holes_inclusion : s.state.holes ⊆ next.state.holes
  agreement : WholeOldRepresentativeAgreement s.state.f s.state.H next.state.f next.state.H

theorem nonempty_actualSuccessor (K : CompactExhaustion M) (n : ℕ)
    (s : CoveredStage (φ := φ) K n) : Nonempty (ActualSuccessor K n s) := by
  obtain ⟨ps,t,⟨run⟩,hD,hH,hcore,hagree⟩ :=
    exists_next_exhaustion_stage K n s.state s.core
  exact ⟨⟨ps,⟨t,hcore⟩,run,hD,hH,hagree⟩⟩

def chosenSuccessor (K : CompactExhaustion M) (n : ℕ)
    (s : CoveredStage (φ := φ) K n) : ActualSuccessor K n s :=
  Classical.choice (nonempty_actualSuccessor K n s)

def initialCoveredStage
    (φ : FormalRepresentative (E := Euclidean4) (Parameter ⦋0⦌) M Euclidean4 univ)
    (K : CompactExhaustion M) (hK : K 1 = ∅) : CoveredStage (φ := φ) K 0 :=
  ⟨initialState φ,initialState_core φ K hK⟩

def constructedStages
    (φ : FormalRepresentative (E := Euclidean4) (Parameter ⦋0⦌) M Euclidean4 univ)
    (K : CompactExhaustion M) (hK : K 1 = ∅) : (n : ℕ) → CoveredStage (φ := φ) K n :=
  Nat.rec (motive := fun n => CoveredStage (φ := φ) K n)
    (initialCoveredStage φ K hK) (fun n s => (chosenSuccessor K n s).next)

def constructedLink
    (φ : FormalRepresentative (E := Euclidean4) (Parameter ⦋0⦌) M Euclidean4 univ)
    (K : CompactExhaustion M) (hK : K 1 = ∅) (n : ℕ) :
    ActualSuccessor K n (constructedStages φ K hK n) :=
  chosenSuccessor K n (constructedStages φ K hK n)

variable (φ : FormalRepresentative (E := Euclidean4) (Parameter ⦋0⦌) M Euclidean4 univ)
  (K : CompactExhaustion M) (hK : K 1 = ∅)

@[simp] theorem constructedLink_next (n : ℕ) :
    (constructedLink φ K hK n).next = constructedStages φ K hK (n+1) := rfl

theorem constructedStages_carrier_mono :
    Monotone (fun n => (constructedStages φ K hK n).state.D) := by
  apply monotone_nat_of_le_succ
  intro n
  exact (constructedLink φ K hK n).carrier_inclusion

theorem constructedStages_holes_mono :
    Monotone (fun n => (constructedStages φ K hK n).state.holes) := by
  apply monotone_nat_of_le_succ
  intro n
  exact (constructedLink φ K hK n).holes_inclusion

theorem constructedStages_whole_old (n : ℕ) :
    WholeOldRepresentativeAgreement
      (constructedStages φ K hK n).state.f (constructedStages φ K hK n).state.H
      (constructedStages φ K hK (n+1)).state.f (constructedStages φ K hK (n+1)).state.H :=
  (constructedLink φ K hK n).agreement

include hK in
/-- Actual original stage sequence. The full finite-history witnesses are
returned for later extraction of the globally separated original-hole family. -/
theorem exists_actual_infinite_annular_stages :
    ∃ s : ℕ → RecurrenceState φ,
      s 0 = initialState φ ∧
      Monotone (fun n => (s n).D) ∧
      Monotone (fun n => (s n).holes) ∧
      (∀ n, CoreCoverage K n (s n)) ∧
      (∀ n, WholeOldRepresentativeAgreement (s n).f (s n).H (s (n+1)).f (s (n+1)).H) ∧
      ∀ n, ∃ ps : List (AnnularPiece K n), Nonempty (FiniteRun K n (s n) ps (s (n+1))) := by
  refine ⟨fun n => (constructedStages φ K hK n).state, rfl,
    constructedStages_carrier_mono φ K hK, constructedStages_holes_mono φ K hK,
    fun n => (constructedStages φ K hK n).core,
    constructedStages_whole_old φ K hK, ?_⟩
  intro n
  exact ⟨(constructedLink φ K hK n).pieces,⟨(constructedLink φ K hK n).history⟩⟩

/-- Any genuine compact exhaustion can initialize the construction: two empty
sets are prepended, preserving the underlying space and exhaustion union. -/
theorem exists_actual_infinite_annular_stages_of_exhaustion :
    ∃ s : ℕ → RecurrenceState φ,
      s 0 = initialState φ ∧
      Monotone (fun n => (s n).D) ∧
      Monotone (fun n => (s n).holes) ∧
      (∀ n, CoreCoverage K.shiftr.shiftr n (s n)) ∧
      (∀ n, WholeOldRepresentativeAgreement (s n).f (s n).H (s (n+1)).f (s (n+1)).H) ∧
      ∀ n, ∃ ps : List (AnnularPiece K.shiftr.shiftr n),
        Nonempty (FiniteRun K.shiftr.shiftr n (s n) ps (s (n+1))) :=
  exists_actual_infinite_annular_stages φ K.shiftr.shiftr rfl

end LashofInfiniteAnnularStages
