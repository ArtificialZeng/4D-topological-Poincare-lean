import B2CZeroOneProductPath
import B2CIsolatedZeroOneWindowR3b
import B2CProductCancellationR3b
import B2CZeroOneProductPi1

noncomputable section
set_option autoImplicit false
open Set TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.B2S.StandaloneR3b
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse NativeRelativeCriticalSwap
open ZeroOne

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance : IsManifold fiveModel ∞ ProductNativeR3b := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ ProductNativeR3b
  infer_instance

theorem productBorn_orderedR3b (B : ProductBorn) : Ordered B.T.val := by
  intro x hx y hy h
  rw [B.critical] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact (lt_irrefl _ h).elim
  · exact B.pq_order
  · rw [B.q_index,B.p_index] at h
    omega
  · exact (lt_irrefl _ h).elim

/-- This instance actually takes the positive-minimum branch of the
prepared supplier. The model's support is isolated before crossing. -/
theorem product_prepared_zero_one_at_born_of_windowR3b (B : ProductBorn)
    (window : Nonempty (B2CIsolatedZeroOneWindowR3b (A := compactProductInputR3b) B.T)) :
    Changes B.T.val B.T.val ∧ Ordered B.T.val ∧ 0 < countIndex B.T.val 0 ∧
      ∃ C : NativePair B.T.val, Index B.T.val C.p = 0 ∧ Index B.T.val C.q = 1 ∧
        Crit B.T.val = {C.p,C.q} ∧ B2CActiveStripBand compactProductInputR3b B.T.val C.strip ∧
        Nonempty (OneCrossing C) := by
  have hp : B.p ∈ Crit B.T.val := B.critical.symm ▸ (mem_insert _ _)
  have hpos : 0 < countIndex B.T.val 0 := by
    apply Nat.zero_lt_of_ne_zero
    intro h
    exact (b2c_countIndex_zero_iff _ _).mp h _ hp B.p_index
  obtain ⟨I⟩ := window
  obtain ⟨C,_,_,h0,hBand,hX⟩ := native_crossing_of_isolated_zero_one I
  have h1 : Index B.T.val C.q = 1 := C.adjacent.trans (by rw [h0])
  have hp' : C.p = B.p := by
    have hc := C.pcrit
    rw [B.critical] at hc
    rcases hc with h | h
    · exact h
    · exact (by rw [h,B.q_index] at h0; omega : False).elim
  have hq' : C.q = B.q := by
    have hc := C.qcrit
    rw [B.critical] at hc
    rcases hc with h | h
    · exact (by rw [h,B.p_index] at h1; omega : False).elim
    · exact h
  exact ⟨b2c_changes_refl B.T.val,productBorn_orderedR3b B,hpos,
    C,h0,h1,by rw [hp',hq']; exact B.critical,hBand,hX⟩

/-- The 0/1 model has the literal pi1 input, a positive minimum count,
an actual one-crossing, and a cancellation that removes exactly its pair. -/
theorem exists_product_exercised_zero_one_of_windowR3b
    (window : ∀ B : ProductBorn, Nonempty (B2CIsolatedZeroOneWindowR3b
      (A := compactProductInputR3b) B.T)) :
    ∃ (S : AdmissibleState compactProductInputR3b) (C : NativePair S.val)
      (_ : OneCrossing C) (T : AdmissibleState compactProductInputR3b),
      Pi1Data productTriadR2 ∧ Ordered S.val ∧ 0 < countIndex S.val 0 ∧
      Index S.val C.p = 0 ∧ Index S.val C.q = 1 ∧
      Crit S.val = {C.p,C.q} ∧ B2CActiveStripBand compactProductInputR3b S.val C.strip ∧
      Changes S.val T.val ∧ Crit T.val = Crit S.val \ {C.p,C.q} ∧
      Crit T.val = ∅ ∧ Allowed T.val {k | 1 ≤ k} ∧
      (∀ k, 2 ≤ k → countIndex T.val k = countIndex S.val k) := by
  obtain ⟨B⟩ := exists_product_zero_one_born_state
  obtain ⟨_,hOrder,hpos,C,h0,h1,hCrit,hBand,⟨X⟩⟩ := product_prepared_zero_one_at_born_of_windowR3b B (window B)
  obtain ⟨T,hChanges,hT,_⟩ := b2s7R3b_holds compactProductInputR3b B.T C hBand X
  have hEmpty : Crit T.val = ∅ := by rw [hT,hCrit,sdiff_self]
  have hIndex (k : ℕ) (hk : 2 ≤ k) : countIndex B.T.val k = 0 := by
    apply (b2c_countIndex_zero_iff _ _).mpr
    intro x hx he
    rw [hCrit] at hx
    rcases hx with rfl | rfl
    · rw [h0] at he; omega
    · rw [h1] at he; omega
  refine ⟨B.T,C,X,T,productPi1DataR3b,hOrder,hpos,h0,h1,hCrit,hBand,hChanges,hT,hEmpty,?_,?_⟩
  · intro x hx
    rw [hEmpty] at hx
    exact hx.elim
  · intro k hk
    rw [hIndex k hk]
    unfold countIndex
    rw [hEmpty,empty_inter,Set.ncard_empty]

end Poincare4D.B2S.StandaloneR3b
