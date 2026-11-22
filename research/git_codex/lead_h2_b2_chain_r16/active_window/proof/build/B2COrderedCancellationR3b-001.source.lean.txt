import B2CClearanceR3b
import B2CTradeIteration
import B2SOriginalLowerModelSection

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.GradientLikeStrip
open NativeRelativeCriticalSwap NativeCancelTimeCalculus NativeRelativeCancelTransit

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
private local instance : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ (W U)
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} (A : AdmissibleInputR3 D)
  {S : MorseState D} {C : NativePair S}

/-- The chosen cancellation retains the heights of surviving centers.
Keeping the actual calibrated height visible upgrades the R2 result to a
state whose critical values still lie in the fixed band. -/
theorem banded_pairRemoval_preserves_heightsR3b {S' : AdmissibleState A} {C' : NativePair S'.val}
    (X : OneCrossing C') (H : B2CCrossingClearance D X) :
    ∃ T : AdmissibleState A, Changes S'.val T.val ∧ Crit T.val = Crit S'.val \ {C'.p,C'.q} ∧
      (∀ x ∈ Crit T.val, Index T.val x = Index S'.val x) ∧
      (∀ x ∈ Crit T.val, T.val.f x = S'.val.f x) := by
  obtain ⟨B,F,R,⟨L⟩⟩ := exists_originalCentralLyapunovBand X H.hclear
  obtain ⟨J⟩ := exists_originalWholeLyapunov L H.hclear
  obtain ⟨M,R',O,l,A',c,T,_,hMc,hMco,hO,hXO,hOM,hOs,hnr,hfield,hsmooth,hends,hA,_,_⟩ :=
    exists_original_transit_with_cleared_changeSweep X J.compact_K J.covers J.safe J.exact_supplier
  have hroom : originalCalibratedHeightSupport T ⊆ originalCancellationRoom D := by
    refine original_heightSupport_room_of_old_defect A' T hfield hA ?_
    intro x hx
    exact H.hOld ⟨hx.1,⟨by linarith [c.η₀_pos,hx.2.1],by linarith [c.η₀_pos,hx.2.2]⟩⟩
  obtain ⟨Q⟩ := exists_survivorLocalized_ascent_cancellation X A' T hfield hroom H.hmark
  have hSame (x : W U) (hx : x ∈ Crit Q.state) :
      Q.state.f x = S'.val.f x := by
    have hsurv : x ∈ Crit S'.val \ {C'.p,C'.q} := Q.crit ▸ hx
    have hStay := original_calibrated_germ_of_off_band T (x := x) (fun h =>
      (original_surviving_critical_center_outside_closed_strip (C := C') hsurv).elim
        (fun r => r.not_ge h.1.le) (fun r => r.not_ge h.2.le))
    rw [Q.height, hStay.eq_of_nhds]
  have hBanded (x : W U) (hx : x ∈ Crit Q.state) :
      Q.state.f x ∈ Ioo A.δ (1 - A.δ) := by
    rw [hSame x hx]
    exact S'.property x ((Q.crit ▸ hx).1)
  exact ⟨⟨Q.state,hBanded⟩, Q.changes, Q.crit,Q.index,hSame⟩

end Poincare4D.B2S
