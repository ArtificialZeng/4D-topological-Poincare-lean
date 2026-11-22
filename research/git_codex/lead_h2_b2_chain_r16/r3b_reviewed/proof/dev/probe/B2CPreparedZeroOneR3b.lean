import B2CZeroOnePreparationR3b

noncomputable section
set_option autoImplicit false
open Set TopologicalSpace
open scoped Manifold ContDiff Topology
namespace Poincare4D.B2S.StandaloneR3b
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse NativeRelativeCriticalSwap

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {Z : RelTriad U}
  {D : BoundaryData Z}

/-- Supported preparation can separate tied values and make a selected
native bridge adjacent. It preserves the ordered critical-index counts. -/
def B2CPreparedZeroOneCrossingSupplyR3b (A : AdmissibleInputR3 D) : Prop :=
  Pi1Data Z → ∀ S : AdmissibleState A, Ordered S.val → 0 < countIndex S.val 0 →
    ∃ T : AdmissibleState A, Changes S.val T.val ∧ Ordered T.val ∧
      (∀ k, countIndex T.val k = countIndex S.val k) ∧
      ∃ C : NativePair T.val, Index T.val C.p = 0 ∧
        B2CActiveStripBand A T.val C.strip ∧ Nonempty (OneCrossing C)

variable [T2Space P]

/-- Ordering-preserving preparation is compatible with the exact frozen
B2S3R3b count statement, including when it runs at each iteration. -/
theorem b2s3R3b_of_prepared_zero_one_crossings {A : AdmissibleInputR3 D}
    (supplier : B2CPreparedZeroOneCrossingSupplyR3b A) : B2S3R3b A := by
  intro _ hπ S hOrder
  generalize hn : countIndex S.val 0 = n
  induction n generalizing S with
  | zero =>
      refine ⟨S,b2c_changes_refl S.val,?_,fun _ _ => rfl⟩
      intro x hx
      have h := (b2c_countIndex_zero_iff S.val 0).mp hn x hx
      change 1 ≤ Index S.val x
      omega
  | succ n ih =>
      obtain ⟨S',hPrep,hOrd',hCounts,C,hp,hActive,⟨X⟩⟩ :=
        supplier hπ S hOrder (by omega)
      have hActive' : Poincare4D.B2S.B2CActiveStripBand A.toPredecessor S'.val C.strip :=
        ⟨hActive.a_in,hActive.b_in,hActive.fixed,hActive.defect_in⟩
      obtain ⟨T,hChange,hC,hIdx,hHeight⟩ :=
        banded_pairRemoval_preserves_heightsR3b A.toPredecessor X
          (clearance_active_bandR3 A.toPredecessor X hActive')
      have hOrdT : Ordered T.val := by
        intro p hp' q hq' he
        rw [hHeight p hp',hHeight q hq']
        exact hOrd' p (hC ▸ hp').1 q (hC ▸ hq').1
          (by simpa [hIdx p hp',hIdx q hq'] using he)
      obtain ⟨hDrop,hKeep⟩ := counts_after_zero_oneR3b C hp hC hIdx
      have hNext : countIndex T.val 0 = n := by
        rw [hCounts 0,hn] at hDrop
        omega
      obtain ⟨R,hR,hAllowed,hPreserve⟩ := ih T hOrdT hNext
      exact ⟨R,b2c_changes_trans hPrep (b2c_changes_trans hChange hR),hAllowed,
        fun k hk => (hPreserve k hk).trans ((hKeep k hk).trans (hCounts k))⟩

end Poincare4D.B2S.StandaloneR3b
