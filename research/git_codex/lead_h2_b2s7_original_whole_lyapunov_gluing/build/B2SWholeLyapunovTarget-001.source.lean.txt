import B2SLowerRegularAscent
import B2SUpperLyapunovSupport
import B2SOriginalModifiedFlowCapture

noncomputable section
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.GradientLikeStrip
open DifferentialGeometry.Topology.Morse.CellAttachment NativeRelativeCriticalSwap

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {C : NativePair S}

/-- A fixed compact set and the exact original modified-flow supplier,
with compact support kept in the same protected room. -/
structure OriginalWholeLyapunov (X : OneCrossing C) where
  K : Set (W U)
  compact_K : IsCompact K
  covers : closure (range X.gamma) ⊆ interior K
  safe : K ⊆ originalCancellationRoom D
  physical : ∀ x ∈ K, nativeModel.IsInteriorPoint x
  strip : K ⊆ S.f ⁻¹' Ioo C.a C.b
  supplier : ∀ O : Set (W U), IsOpen O → closure (range X.gamma) ⊆ O →
    ∃ F : W U → ℝ, ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ F ∧ HasCompactSupport F ∧
      tsupport F ⊆ originalCancellationRoom D ∧
      originalLyapunovBad C K F ⊆ O ∧
      ∀ x ∈ originalLyapunovBad C K F, mfderiv fiveModel 𝓘(ℝ,ℝ) F x ≠ 0

#check exists_original_modified_flow_passage

end Poincare4D.B2S
