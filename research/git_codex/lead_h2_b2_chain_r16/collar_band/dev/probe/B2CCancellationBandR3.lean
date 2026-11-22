import B2CBandFlowR3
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

omit [T2Space P] in
theorem hmark_bandR3 (A : AdmissibleInputR3 D) (p q : W U) :
    Disjoint (Crit S \ {p,q}) (closure D.N) :=
  Disjoint.mono_left sdiff_subset
    (critical_disjoint_closed_collarR2 A.toAdmissibleInput S)

private theorem critical_in_band_room (A : AdmissibleInputR3 D) {x : W U} (hx : x ∈ Crit S) : x ∈ originalCancellationRoom D :=
  ⟨(S.critical_interior x hx.1 hx.2).1,
    disjoint_left.mp (critical_disjoint_closed_collarR2 A.toAdmissibleInput S) hx⟩

theorem hclear_bandR3 (X : OneCrossing C) (B : B2CStripBand A S C.strip) :
    closure (range X.gamma) ⊆ originalCancellationRoom D := by
  have hp := critical_in_band_room A C.pcrit
  have hq := critical_in_band_room A C.qcrit
  have hO : IsOpen (originalCancellationRoom D) := isOpen_interior.sdiff isClosed_closure
  obtain ⟨t,ht⟩ := (X.lower_limit.eventually (hO.mem_nhds hp)).exists
  have hband (r : ℝ) : S.f (X.gamma r) ∈ Icc C.a C.b := by
    have h := originalOrbit_strict_heights X r
    exact ⟨C.window.2.1.le.trans h.1.le,h.2.le.trans C.window.2.2.2.1.le⟩
  intro x hx
  rw [crossing_closure_range X] at hx
  rcases hx with ⟨r,rfl⟩ | hr
  · have he : X.gamma r = C.flow.flow (r-t) (X.gamma t) := by
      simpa only [sub_add_cancel] using X.orbit (r-t) t
    rw [he]
    exact b2c_flow_preserves_active_room A C.flow B ht (hband t) (by rw [← he]; exact hband r)
  · rcases hr with h | h
    · exact (mem_singleton_iff.mp h).symm ▸ hp
    · exact (mem_singleton_iff.mp h).symm ▸ hq

theorem hOld_bandR3 (B : B2CStripBand A S C.strip) :
    originalSweep C (C.b - C.a) (originalStripUnitDefect C) ∩
      S.f ⁻¹' Ioo C.a C.b ⊆ originalCancellationRoom D := by
  rintro x ⟨⟨⟨t,y⟩,⟨_,hy⟩,rfl⟩,hx⟩
  have hywin : S.f y ∈ Icc C.a C.b := by
    apply closure_minimal (t := S.f ⁻¹' Icc C.a C.b) _ (isClosed_Icc.preimage S.smooth.continuous) hy
    exact fun _ h => h.1
  exact b2c_flow_preserves_active_room A C.flow B (B.defect_in hy) hywin
    (Ioo_subset_Icc_self hx)

theorem clearance_bandR3 (X : OneCrossing C) (B : B2CStripBand A S C.strip) :
    B2CCrossingClearance D X :=
  ⟨hclear_bandR3 A X B,hOld_bandR3 A B,hmark_bandR3 (S := S) A C.p C.q⟩

/-- The chosen cancellation retains the heights of surviving centers.
Keeping the actual calibrated height visible upgrades the R2 result to a
state whose critical values still lie in the fixed band. -/
theorem banded_pairRemoval_of_clearance {S' : AdmissibleState A} {C' : NativePair S'.val}
    (X : OneCrossing C') (H : B2CCrossingClearance D X) :
    ∃ T : AdmissibleState A, Changes S'.val T.val ∧ Crit T.val = Crit S'.val \ {C'.p,C'.q} ∧
      (∀ x ∈ Crit T.val, Index T.val x = Index S'.val x) := by
  obtain ⟨B,F,R,⟨L⟩⟩ := exists_originalCentralLyapunovBand X H.hclear
  obtain ⟨J⟩ := exists_originalWholeLyapunov L H.hclear
  obtain ⟨M,R',O,l,A',c,T,_,hMc,hMco,hO,hXO,hOM,hOs,hnr,hfield,hsmooth,hends,hA,_,_⟩ :=
    exists_original_transit_with_cleared_changeSweep X J.compact_K J.covers J.safe J.exact_supplier
  have hroom : originalCalibratedHeightSupport T ⊆ originalCancellationRoom D := by
    refine original_heightSupport_room_of_old_defect A' T hfield hA ?_
    intro x hx
    exact H.hOld ⟨hx.1,⟨by linarith [c.η₀_pos,hx.2.1],by linarith [c.η₀_pos,hx.2.2]⟩⟩
  obtain ⟨Q⟩ := exists_survivorLocalized_ascent_cancellation X A' T hfield hroom H.hmark
  have hBanded (x : W U) (hx : x ∈ Crit Q.state) :
      Q.state.f x ∈ Ioo A.δ (1 - A.δ) := by
    have hsurv : x ∈ Crit S'.val \ {C'.p,C'.q} := Q.crit ▸ hx
    have hStay := original_calibrated_germ_of_off_band T (x := x) (fun h =>
      (original_surviving_critical_center_outside_closed_strip (C := C') hsurv).elim
        (fun r => r.not_ge h.1.le) (fun r => r.not_ge h.2.le))
    rw [Q.height, hStay.eq_of_nhds]
    exact S'.property x hsurv.1
  exact ⟨⟨Q.state,hBanded⟩, Q.changes, Q.crit,Q.index⟩

theorem b2s7R3_holds : B2S7R3 A := by
  intro S' C' B X
  exact banded_pairRemoval_of_clearance A X (clearance_bandR3 A X B)

end Poincare4D.B2S
