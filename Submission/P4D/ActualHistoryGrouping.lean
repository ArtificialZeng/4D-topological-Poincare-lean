import Submission.P4D.Port436
import Submission.P4D.PrefixLedger
import Submission.P4D.InfiniteAnnularStages
import Submission.P4D.FiniteRunGrouping

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Global placement of the same original holes, extracted from the literal
finite histories of the actual annular sequence. During assembly the two
finite-run checkpoints are explicit parameters; the final theorem will supply
their compiled proofs. No separation or local-finiteness premise is introduced. -/
noncomputable section
set_option autoImplicit false
open Set Metric Topology Poincare4D
open scoped Simplicial ContinuousMap
open LashofFormalSpatialGerms LashofPointRelativeRepresentatives
open LashofRegularGermSSet (Parameter)
open LashofFiniteAnnularStageIteration LashofInfiniteAnnularStages
open DS061FiniteRunGroupingContract DS060GroupedAnnularHolesContract
namespace LashofActualStageHoleGlobalization
variable {M : Type} [TopologicalSpace M] [T2Space M]
  [TopologicalSpace.MetrizableSpace M] [ChartedSpace Euclidean4 M]
  {φ : FormalRepresentative (E := Euclidean4) (Parameter ⦋0⦌) M Euclidean4 univ}

omit [T2Space M] in
theorem exists_grouped_original_history
    (hEnum : EnumerationCheckpoint (φ := φ))
    (hPrefix : PrefixPlacementCheckpoint (φ := φ))
    (K : CompactExhaustion M) (s : ℕ → RecurrenceState φ)
    (hzero : s 0 = initialState φ)
    (hrun : ∀ n, ∃ ps : List (AnnularPiece K n),
      Nonempty (FiniteRun K n (s n) ps (s (n+1)))) :
    ∃ (k : ℕ → ℕ) (b : GroupedOriginalBatches M k),
      b.Placement K ∧
      ∀ n, stateClosed (s (n+1)) =
        ⋃ m : Fin (n+1), ⋃ j : Fin (k m.val), (b.holes m.val j).closedHoles := by
  classical
  choose ps hr using hrun
  let run (n : ℕ) : FiniteRun K n (s n) (ps n) (s (n+1)) := Classical.choice (hr n)
  choose entry hAt hpiece hopen hclosed hdouble using fun n => hEnum K n (run n)
  let k : ℕ → ℕ := fun n => (ps n).length
  let b : GroupedOriginalBatches M k := {
    chart := fun n j => (entry n j).piece.chart
    oldCarrier := fun n j => (entry n j).state.D
    target := fun _ _ => univ
    buffer := fun n j => (entry n j).step.B
    compactPiece := fun n j => remainder K n (entry n j).state (entry n j).piece
    geometry := fun n j => (entry n j).step.g
    holes := fun n j => (entry n j).step.d }
  have hzC : stateClosed (s 0) = ∅ := by
    rw [hzero]
    simp [stateClosed, initialState]
  have hzD : stateDouble (s 0) = ∅ := by
    rw [hzero]
    simp [stateDouble, initialState]
  have hc : ∀ n, stateClosed (s n) =
      ⋃ m : Fin n, ⋃ j : Fin (k m.val), (entry m.val j).closedHoles :=
    ledger_eq_prefix (fun n => stateClosed (s n))
      (fun n => ⋃ j, (entry n j).closedHoles) hzC hclosed
  have hd : ∀ {m n : ℕ}, m < n →
      (⋃ j : Fin (k m), (entry m j).doubledHoles) ⊆ stateDouble (s n) := by
    intro m n hmn
    exact layer_subset_ledger (fun n => stateDouble (s n))
      (fun n => ⋃ j, (entry n j).doubledHoles) hzD hdouble hmn
  refine ⟨k,b,?_,?_⟩
  · intro n j x hx
    have hlocal := (hPrefix K n (run n) (entry n) (hAt n) j).2.2.2 hx
    refine ⟨hlocal.1,?_⟩
    rintro (hxK | hxOld)
    · exact hlocal.2 (Or.inl hxK)
    · obtain ⟨m, hxOld⟩ := mem_iUnion.mp hxOld
      obtain ⟨l, hxOld⟩ := mem_iUnion.mp hxOld
      obtain ⟨hbefore, hxOld⟩ := mem_iUnion.mp hxOld
      obtain ⟨f, hxf⟩ := mem_iUnion.mp hxOld
      have hmem : x ∈ (entry m l).doubledHoles := mem_iUnion.mpr ⟨f,hxf⟩
      apply hlocal.2
      apply Or.inr
      rcases hbefore with hmn | ⟨rfl,hlj⟩
      · exact Or.inl (hd hmn (mem_iUnion.mpr ⟨l,hmem⟩))
      · apply Or.inr
        exact mem_iUnion.mpr ⟨⟨l.val,hlj⟩,by simpa using hmem⟩
  · intro n
    exact hc (n+1)

end LashofActualStageHoleGlobalization
