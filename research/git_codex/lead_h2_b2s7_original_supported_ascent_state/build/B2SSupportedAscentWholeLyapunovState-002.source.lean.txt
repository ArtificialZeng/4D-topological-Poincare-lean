import B2SSupportedAscentStateSplice
import B2SSupportedAscentChartClearance
import B2SWholeLyapunov
import B2SCentralLyapunov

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
  {C : NativePair S} {X : OneCrossing C}

namespace OriginalWholeLyapunov
variable (J : OriginalWholeLyapunov X)
include J

/-- The actual whole Lyapunov supplier constructs one original supported
ascent transit and its corresponding same-carrier Morse state. The two
explicit geometric inputs concern only old defect visits in the open
band, and clearance of the surviving original chart data. -/
theorem exists_supported_ascent_cancellation
    (hOld : originalSweep C (C.b-C.a) (originalStripUnitDefect C) ∩
      S.f ⁻¹' Ioo C.a C.b ⊆ originalCancellationRoom D)
    (hCharts : Disjoint (S.f ⁻¹' Ioo C.a C.b)
      (originalStateChartFootprint S (Crit S \ {C.p,C.q}))) :
    ∃ (M O : Set (W U)) (L : W U → ℝ) (A : OriginalSupportedAscentField C M O L)
      (c : SourceData fiveModel S.f C.a C.b) (T : Transit c),
      IsCompact M ∧ closure (range X.gamma) ⊆ interior M ∧ OriginalNoReturn C M O ∧
      T.cancellationField = A.field ∧
      ContMDiff (𝓘(ℝ,ℝ).prod nativeModel) nativeModel ∞
        (fun q : ℝ × W U => T.cancellationFlow q.1 q.2) ∧
      originalSweep C (C.b-C.a) A.changeSupport ⊆ originalCancellationRoom D ∧
      (∀ x t, (T.cancellationFlow t x ∈ range (bottom (U : Set P)) ↔ x ∈ range (bottom (U : Set P))) ∧
        (T.cancellationFlow t x ∈ range (top (U : Set P)) ↔ x ∈ range (top (U : Set P)))) ∧
      Nonempty (OriginalSupportedAscentCancellation A T) := by
  obtain ⟨M,R,O,L,A,c,T,_,hMc,hMco,hO,hXO,hOM,hOs,hnr,hfield,hsmooth,hends,hA,_,_⟩ :=
    exists_original_transit_with_cleared_changeSweep X J.compact_K J.covers J.safe J.exact_supplier
  have hR : originalCalibratedHeightSupport T ⊆ originalCancellationRoom D := by
    refine original_heightSupport_room_of_old_defect A T hfield hA ?_
    intro x hx
    exact hOld ⟨hx.1,⟨by linarith [c.η₀_pos,hx.2.1],by linarith [c.η₀_pos,hx.2.2]⟩⟩
  have hfoot : Disjoint (originalCalibratedHeightSupport T)
      (originalStateChartFootprint S (Crit S \ {C.p,C.q})) :=
    hCharts.mono_left (originalCalibratedHeightSupport_in_open_strip A T hfield)
  exact ⟨M,O,L,A,c,T,hMc,hMco,hnr,hfield,hsmooth,hA,hends,
    exists_originalSupportedAscentCancellation X A T hfield hR hfoot⟩

/-- The original pair removal follows directly from the constructed
state, using sided height bounds on the original chart data. -/
theorem pairRemoval_of_defect_and_chart_heights
    (hOld : originalSweep C (C.b-C.a) (originalStripUnitDefect C) ∩
      S.f ⁻¹' Ioo C.a C.b ⊆ originalCancellationRoom D)
    (hCharts : ∀ p (hp : p ∈ Crit S \ {C.p,C.q}),
       let d := S.chart p hp.1.1 hp.1.2
       (∀ y : Fin 5 → ℝ, ‖y‖ ≤ d.R → S.f (d.χ y) ≤ C.a) ∨
       (∀ y : Fin 5 → ℝ, ‖y‖ ≤ d.R → C.b ≤ S.f (d.χ y))) :
    PairRemoval C := by
  obtain ⟨M,O,L,A,c,T,_,_,_,_,_,_,_,⟨Q⟩⟩ :=
    J.exists_supported_ascent_cancellation hOld (original_surviving_chartFootprint_avoids_open_strip hCharts)
  exact Q.pairRemoval

end OriginalWholeLyapunov

/-- Starting with the actual original crossing, construct the central and
whole Lyapunov data, its own transit, and the original pair-removal state.
The inputs are the three explicit geometric clearances. -/
theorem original_pairRemoval_of_cleared_defect_and_surviving_charts (X : OneCrossing C)
    (hclear : closure (range X.gamma) ⊆ originalCancellationRoom D)
    (hOld : originalSweep C (C.b-C.a) (originalStripUnitDefect C) ∩
      S.f ⁻¹' Ioo C.a C.b ⊆ originalCancellationRoom D)
    (hCharts : Disjoint (S.f ⁻¹' Ioo C.a C.b)
      (originalStateChartFootprint S (Crit S \ {C.p,C.q}))) :
    PairRemoval C := by
  obtain ⟨B,F,R,⟨H⟩⟩ := exists_originalCentralLyapunovBand X hclear
  obtain ⟨J⟩ := exists_originalWholeLyapunov H hclear
  obtain ⟨M,O,L,A,c,T,_,_,_,_,_,_,_,⟨Q⟩⟩ := J.exists_supported_ascent_cancellation hOld hCharts
  exact Q.pairRemoval

end Poincare4D.B2S
