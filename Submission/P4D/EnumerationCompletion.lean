import Submission.P4D.Port436
import Submission.P4D.FiniteRunGrouping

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

namespace DS061EnumerationCompletion
variable {M : Type} [TopologicalSpace M] [T2Space M]
  [TopologicalSpace.MetrizableSpace M] [ChartedSpace Euclidean4 M]
  {φ : FormalRepresentative (E := Euclidean4) (Parameter (SimplexCategory.mk 0)) M Euclidean4 univ}

/-- Splitting an `iUnion` indexed by `Fin (n + 1)` into its first term and the
`Fin.cases` tail.  This is the literal union computed by the `Fin.cases`
enumeration used in the induction step. -/
private theorem iUnion_fin_succ {α : Type*} {n : ℕ} (f : Fin (n + 1) → Set α) :
    (⋃ i, f i) = f 0 ∪ ⋃ i : Fin n, f i.succ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_union]
  constructor
  · rintro ⟨i, hi⟩
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · exact Or.inl hi
    · exact Or.inr ⟨j, hi⟩
  · rintro (h | ⟨j, hj⟩)
    · exact ⟨0, h⟩
    · exact ⟨j.succ, hj⟩

/-- Checkpoint 1 of the finite-run grouping contract, proved by induction on the
literal stored run: enumerate each stored `BatchStep` with `Fin.cases`, expose
its position with `EntryAt.atHead`/`EntryAt.inTail`, and accumulate the three
terminal ledgers through the already proved single-step identities. -/
theorem enumeration_checkpoint :
    DS061FiniteRunGroupingContract.EnumerationCheckpoint (φ := φ) := by
  intro K n s t ps run
  induction run with
  | emptyHistory s =>
      refine ⟨fun j => Fin.elim0 j, ?_, ?_, ?_, ?_, ?_⟩
      · intro j; exact Fin.elim0 j
      · intro j; exact Fin.elim0 j
      · simp
      · simp
      · simp
  | extendHistory b r ih =>
      rename_i s0 t0 p ps0
      obtain ⟨tailEntry, hTailEntryAt, hTailPiece, hTailHoles, hTailClosed, hTailDouble⟩ := ih
      let entry : Fin (p :: ps0).length → DS061FiniteRunGroupingContract.BatchEntry (φ := φ) K n :=
        fun j => Fin.cases (DS061FiniteRunGroupingContract.BatchEntry.mk s0 p b) tailEntry j
      refine ⟨entry, ?_, ?_, ?_, ?_, ?_⟩
      · intro j
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
        · exact DS061FiniteRunGroupingContract.EntryAt.atHead b r
        · exact DS061FiniteRunGroupingContract.EntryAt.inTail b r i.val (tailEntry i) (hTailEntryAt i)
      · intro j
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
        · rfl
        · exact hTailPiece i
      · have hsplit : (⋃ j : Fin (p :: ps0).length, (entry j).openHoles)
            = (DS061FiniteRunGroupingContract.BatchEntry.mk s0 p b).openHoles
              ∪ ⋃ i : Fin ps0.length, (tailEntry i).openHoles := by
          exact iUnion_fin_succ (f := fun j : Fin (p :: ps0).length => (entry j).openHoles)
        rw [hTailHoles, DS061FiniteRunGroupingContract.result_holes b, hsplit]
        exact Set.union_assoc _ _ _
      · have hsplit : (⋃ j : Fin (p :: ps0).length, (entry j).closedHoles)
            = (DS061FiniteRunGroupingContract.BatchEntry.mk s0 p b).closedHoles
              ∪ ⋃ i : Fin ps0.length, (tailEntry i).closedHoles := by
          exact iUnion_fin_succ (f := fun j : Fin (p :: ps0).length => (entry j).closedHoles)
        rw [hTailClosed, DS061FiniteRunGroupingContract.result_closed b, hsplit]
        exact Set.union_assoc _ _ _
      · have hsplit : (⋃ j : Fin (p :: ps0).length, (entry j).doubledHoles)
            = (DS061FiniteRunGroupingContract.BatchEntry.mk s0 p b).doubledHoles
              ∪ ⋃ i : Fin ps0.length, (tailEntry i).doubledHoles := by
          exact iUnion_fin_succ (f := fun j : Fin (p :: ps0).length => (entry j).doubledHoles)
        rw [hTailDouble, DS061FiniteRunGroupingContract.result_double b, hsplit]
        exact Set.union_assoc _ _ _

end DS061EnumerationCompletion

#print axioms DS061EnumerationCompletion.enumeration_checkpoint
