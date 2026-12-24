import Submission.P4D.Port436
import Submission.P4D.FiniteRunGrouping

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Prefix identities for the existing literal DS061 EntryAt relation.
The actual three single-step ledgers are imported unchanged from DS061. -/
noncomputable section
set_option autoImplicit false
open Set Metric Topology Poincare4D
open LashofFormalSpatialGerms LashofPointRelativeRepresentatives
open LashofActualPerforatedCompactExtension LashofAnnularRepresentativeStageStep
open LashofFiniteAnnularStageIteration DS061FiniteRunGroupingContract
namespace LashofFiniteRunPrefixCompletion

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [TopologicalSpace.MetrizableSpace M] [ChartedSpace Euclidean4 M]
  {φ : FormalRepresentative (E := Euclidean4)
    (LashofRegularGermSSet.Parameter (SimplexCategory.mk 0)) M Euclidean4 univ}
  {K : CompactExhaustion M} {n : ℕ}

omit [T2Space M] in
theorem entryAt_head {s t : RecurrenceState φ} {p : AnnularPiece K n}
    {ps : List (AnnularPiece K n)} (b : BatchStep K n s p)
    (r : FiniteRun K n b.result ps t) (e : BatchEntry (φ := φ) K n)
    (he : EntryAt K n (FiniteRun.extendHistory b r) 0 e) :
    e = BatchEntry.mk s p b := by
  cases he
  rfl

omit [T2Space M] in
theorem entryAt_tail {s t : RecurrenceState φ} {p : AnnularPiece K n}
    {ps : List (AnnularPiece K n)} (b : BatchStep K n s p)
    (r : FiniteRun K n b.result ps t) (i : ℕ) (e : BatchEntry (φ := φ) K n)
    (he : EntryAt K n (FiniteRun.extendHistory b r) (i+1) e) :
    EntryAt K n r i e := by
  cases he with
  | inTail _ _ _ _ h => exact h

omit [T2Space M] in
private theorem prefix_ledger
    (A : RecurrenceState φ → Set M) (B : BatchEntry (φ := φ) K n → Set M)
    (hstep : ∀ {s : RecurrenceState φ} {p : AnnularPiece K n}
      (b : BatchStep K n s p), A b.result = A s ∪ B (BatchEntry.mk s p b))
    {s t : RecurrenceState φ} {ps : List (AnnularPiece K n)}
    (run : FiniteRun K n s ps t) :
    ∀ (entry : Fin ps.length → BatchEntry (φ := φ) K n),
      (∀ j, EntryAt K n run j.val (entry j)) →
      ∀ j, A (entry j).state = A s ∪
        ⋃ i : Fin j.val, B (entry ⟨i.val, lt_trans i.isLt j.isLt⟩) := by
  induction run with
  | emptyHistory s =>
    intro entry h j
    exact Fin.elim0 j
  | @extendHistory s t p ps b r ih =>
    intro entry h j
    have hhead : entry 0 = BatchEntry.mk s p b := entryAt_head b r _ (h 0)
    let tail : Fin ps.length → BatchEntry (φ := φ) K n := fun i => entry i.succ
    have htail : ∀ i, EntryAt K n r i.val (tail i) :=
      fun i => entryAt_tail b r i.val (tail i) (h i.succ)
    refine Fin.cases ?_ (fun j => ?_) j
    · simp only [Fin.val_zero, iUnion_of_empty, union_empty, hhead]
    · have hj := ih tail htail j
      simpa only [tail, Fin.val_succ, Set.iUnion_fin_add_one_eq_iUnion_succ,
        Fin.val_zero, Fin.zero_eta, Fin.succ_mk, Function.comp_def,
        hhead, hstep b, union_assoc] using hj

/-- The original DS061 checkpoint, for any enumeration of the actual entries.
No enumeration theorem or prefix-avoidance hypothesis is assumed. -/
theorem prefix_placement_checkpoint : PrefixPlacementCheckpoint (φ := φ) := by
  intro K n s t ps run entry hentry j
  have ho := prefix_ledger (fun s => s.holes) BatchEntry.openHoles
    (fun b => result_holes b) run entry hentry j
  have hc := prefix_ledger stateClosed BatchEntry.closedHoles
    (fun b => result_closed b) run entry hentry j
  have hd := prefix_ledger stateDouble BatchEntry.doubledHoles
    (fun b => result_double b) run entry hentry j
  refine ⟨ho, hc, hd, ?_⟩
  have hp : (entry j).piece.chart '' (entry j).step.B ⊆
      interior (K (n+3)) \ (K n ∪ stateDouble (entry j).state) := (entry j).step.placement
  rw [hd] at hp
  exact hp

#print axioms entryAt_head
#print axioms entryAt_tail
#print axioms prefix_ledger
#print axioms prefix_placement_checkpoint

end LashofFiniteRunPrefixCompletion
