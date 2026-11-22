import B2CStandaloneTransferR3b
import B2CZeroOneIterationR3b
import B2CBandedSplitR3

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

/-- A same-height second minimum already violates the ambient exact
critical-set clause of any proposed crossing from an index-zero point. -/
theorem zero_one_pair_has_unique_minimum_heightR3b {S : MorseState D}
    (C : NativePair S) (X : OneCrossing C) (hp : Index S C.p = 0)
    {r : W U} (hr : r ∈ Crit S) (he : S.f r = S.f C.p) :
    r = C.p := by
  have hw : S.f r ∈ Ioo C.a C.b := by
    rw [he]
    exact ⟨C.window.2.1,C.window.2.2.1.trans C.window.2.2.2.1⟩
  rcases (X.critical_exact r hw).mp hr.2 with h | h
  · exact h
  · have hv := C.window.2.2.1
    rw [← he, h] at hv
    exact (lt_irrefl _ hv).elim

/-- If every candidate minimum has a tied companion, a literal already
existing two-critical strip cannot be selected from that state. -/
theorem zero_one_crossings_empty_of_tied_minimaR3b (A : AdmissibleInputR3 D)
    (S : AdmissibleState A)
    (hties : ∀ p ∈ Crit S.val, Index S.val p = 0 →
      ∃ r ∈ Crit S.val, r ≠ p ∧ S.val.f r = S.val.f p) :
    ¬ ∃ C : NativePair S.val, Index S.val C.p = 0 ∧
      B2CActiveStripBand A S.val C.strip ∧ Nonempty (OneCrossing C) := by
  rintro ⟨C,hp,_,⟨X⟩⟩
  obtain ⟨r,hr,hn,he⟩ := hties C.p C.pcrit hp
  exact hn (zero_one_pair_has_unique_minimum_heightR3b C X hp hr he)

/-- An ambient critical point at the lower center's height invalidates
the same clause, even if the exterior point never enters the carrier. -/
theorem zero_one_crossings_empty_of_exterior_tiesR3b (A : AdmissibleInputR3 D)
    (S : AdmissibleState A)
    (hExt : ∀ p ∈ Crit S.val, Index S.val p = 0 → ∃ r ∉ Z.carrier,
      IsCriticalPointAt nativeModel S.val.f r ∧ S.val.f r = S.val.f p) :
    ¬ ∃ C : NativePair S.val, Index S.val C.p = 0 ∧
      B2CActiveStripBand A S.val C.strip ∧ Nonempty (OneCrossing C) := by
  rintro ⟨C,hp,_,⟨X⟩⟩
  obtain ⟨r,hr,hrCrit,hHeight⟩ := hExt C.p C.pcrit hp
  have hw : S.val.f r ∈ Ioo C.a C.b := by
    rw [hHeight]
    exact ⟨C.window.2.1,C.window.2.2.1.trans C.window.2.2.2.1⟩
  rcases (X.critical_exact r hw).mp hrCrit with rfl | rfl
  · exact hr C.pcrit.1
  · exact hr C.qcrit.1

/-- The remaining selector works on an ordered state after the supported
split of tied critical values. The selected pair is still literal. -/
def B2CSeparatedZeroOneCrossingSupplyR3b (A : AdmissibleInputR3 D) : Prop :=
  Pi1Data Z → ∀ S : AdmissibleState A, Ordered S.val → InjOn S.val.f (Crit S.val) →
    0 < countIndex S.val 0 → ∃ C : NativePair S.val,
      Index S.val C.p = 0 ∧ B2CActiveStripBand A S.val C.strip ∧ Nonempty (OneCrossing C)

variable [T2Space P]

private theorem count_eq_of_same_points_and_indices {S T : MorseState D}
    (hc : Crit T = Crit S) (hi : ∀ x ∈ Crit T, Index T x = Index S x) (k : ℕ) :
    countIndex T k = countIndex S k := by
  unfold countIndex
  congr 1
  ext x
  change (x ∈ Crit T ∧ Index T x = k) ↔ (x ∈ Crit S ∧ Index S x = k)
  constructor
  · rintro ⟨hx,hk⟩
    exact ⟨hc ▸ hx,(hi x hx).symm.trans hk⟩
  · rintro ⟨hx,hk⟩
    have hxT : x ∈ Crit T := hc.symm ▸ hx
    exact ⟨hxT,(hi x hxT).trans hk⟩

/-- Supported separation preserves strict comparisons, so it may occur
inside each iteration before attempting the first crossing. -/
theorem b2s3R3b_of_separated_zero_one_crossings [SecondCountableTopology P]
    {A : AdmissibleInputR3 D} (supplier : B2CSeparatedZeroOneCrossingSupplyR3b A) :
    B2S3R3b A := by
  letI : SigmaCompactSpace (W U) := b2c_ambient_sigmaCompactR3b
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
      obtain ⟨S',hPrep,hCrit,hIndex,hDistinct,hBand,hCompare⟩ :=
        split_banded_critical_heights A.toPredecessor S.val S.property
          (fun _ hx => state_critical_native_interior S.val hx)
      have hOrd' : Ordered S' := by
        intro p hp q hq h
        have hP : p ∈ Crit S.val := hCrit ▸ hp
        have hQ : q ∈ Crit S.val := hCrit ▸ hq
        exact hCompare p hP q hQ (hOrder p hP q hQ (by rwa [hIndex p hp,hIndex q hq] at h))
      have hCounts := count_eq_of_same_points_and_indices hCrit hIndex
      obtain ⟨C,hp,hActive,⟨X⟩⟩ :=
        supplier hπ ⟨S',hBand⟩ hOrd' hDistinct (by rw [hCounts,hn]; omega)
      have hActive' : Poincare4D.B2S.B2CActiveStripBand A.toPredecessor S' C.strip :=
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

/-- Exact reduction to the already-frozen literal supplier. -/
theorem b2s3R3b_of_zero_one_crossings (A : AdmissibleInputR3 D)
    (supplier : Poincare4D.B2S.B2CZeroOneCrossingSupplyR3b A.toPredecessor) :
    B2S3R3b A :=
  fun _ => Poincare4D.B2S.b2s3R3b_of_zero_one_crossings supplier
    (Poincare4D.B2S.b2s7R3b_holds A.toPredecessor)

end Poincare4D.B2S.StandaloneR3b
