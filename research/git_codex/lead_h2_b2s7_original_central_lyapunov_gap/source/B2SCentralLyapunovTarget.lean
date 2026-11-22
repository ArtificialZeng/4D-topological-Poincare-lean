import B2SHeightMixedQuadratic
import B2SOriginalMixedActualSpan
import B2SCommonCalibratedComparison
import Mathlib.Analysis.Calculus.ContDiff.Deriv

noncomputable section
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip NativeRelativeCriticalSwap UpperTransverse

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D}
  {C : NativePair S} {X : OneCrossing C} {B : OriginalCommonRegularTube X}

namespace OriginalCommonBlendCutoffs

variable (A : OriginalCommonBlendCutoffs B)

abbrev centralAxial : W U → ℝ := A.blend B.pAxial B.qCalibrated

abbrev centralQuadratic (η : ℝ) : W U → ℝ := A.blend (B.pQuadratic η) (B.qQuadratic η)

end OriginalCommonBlendCutoffs

/-- A compactly contained shrink of the actual calibrated patch.
Both estimates hold on one open original flow patch. -/
structure OriginalCentralLyapunovPatch {A : OriginalCommonBlendCutoffs B}
    (R : OriginalCommonCalibratedPatch A) where
  l : ℝ
  r : ℝ
  order : R.l < l ∧ l < A.lo ∧ A.hi < r ∧ r < R.r
  V : Set (W U)
  open_V : IsOpen V
  anchor_mem : X.gamma B.lower.sectionData.τ ∈ V
  compact_V : IsCompact (closure V)
  section_in : closure V ⊆ R.V
  closed_sweep : ∀ y ∈ closure V, ∀ s ∈ Icc l r, commonRegularMove C B.cp s y ∈ R.room
  admitted : calibratedSubTube B l r V ⊆ R.room
  η₀ : ℝ
  η₀_pos : 0 < η₀
  axialMargin : ℝ
  axialMargin_pos : 0 < axialMargin
  axial_contraction : ∀ x ∈ calibratedSubTube B l r V,
    dfV fiveModel A.centralAxial C.strip.V x ≤ -axialMargin
  quadratic_gap : ∀ η ∈ Ioc 0 η₀, ∀ x ∈ calibratedSubTube B l r V,
    B.qQuadratic η x ≤ B.pQuadratic η x - commonMixedNormSq B x / 2

end Poincare4D.B2S
