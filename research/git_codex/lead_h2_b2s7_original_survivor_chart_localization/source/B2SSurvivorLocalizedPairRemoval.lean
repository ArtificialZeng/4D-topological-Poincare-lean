import B2SSurvivorLocalizedState

noncomputable section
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

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D}
  {C : NativePair S}

/-- The old strip, its flow, and the original crossing are retained all
the way through the chosen transit. Surviving charts are normalized in
disjoint neighborhoods on the unchanged height regions of that transit. -/
theorem original_pairRemoval_of_cleared_defect_and_survivor_centers (X : OneCrossing C)
    (hclear : closure (range X.gamma) ⊆ originalCancellationRoom D)
    (hOld : originalSweep C (C.b-C.a) (originalStripUnitDefect C) ∩
      S.f ⁻¹' Ioo C.a C.b ⊆ originalCancellationRoom D)
    (hmark : Disjoint (Crit S \ {C.p,C.q}) (closure D.N)) :
    PairRemoval C := by
  obtain ⟨B,F,R,⟨L⟩⟩ := exists_originalCentralLyapunovBand X hclear
  obtain ⟨J⟩ := exists_originalWholeLyapunov L hclear
  obtain ⟨M,R',O,l,A,c,T,_,hMc,hMco,hO,hXO,hOM,hOs,hnr,hfield,hsmooth,hends,hA,_,_⟩ :=
    exists_original_transit_with_cleared_changeSweep X J.compact_K J.covers J.safe J.exact_supplier
  have hroom : originalCalibratedHeightSupport T ⊆ originalCancellationRoom D := by
    refine original_heightSupport_room_of_old_defect A T hfield hA ?_
    intro x hx
    exact hOld ⟨hx.1,⟨by linarith [c.η₀_pos,hx.2.1],by linarith [c.η₀_pos,hx.2.2]⟩⟩
  obtain ⟨Q⟩ := exists_survivorLocalized_ascent_cancellation X A T hfield hroom hmark
  exact Q.pairRemoval

end Poincare4D.B2S
