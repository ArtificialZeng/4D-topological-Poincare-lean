import B2STwoChartLocalization
import NativeCompactGradientSlab
import FlowCompactLyapunov

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.GradientLikeStrip
open DifferentialGeometry.Topology.Morse.CellAttachment
open NativeRelativeCriticalSwap
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {C : NativePair S}

/-- Escape from the literal closed strip on the actual complete native flow. -/
def OriginalCrossingEscape (X : OneCrossing C) : Prop :=
  ∀ x, S.f x ∈ Icc C.a C.b → x ∉ closure (range X.gamma) →
    (∃ t : ℝ, 0 < t ∧ S.f (C.flow.flow t x) < C.a) ∨
    (∃ t : ℝ, t < 0 ∧ C.b < S.f (C.flow.flow t x))

/-- A visit outside the outer neighborhood cannot precede a return to the inner one. -/
def OriginalNoReturn (C : NativePair S) (O V : Set (W U)) : Prop :=
  ∀ x ∈ V, ∀ s t : ℝ, 0 ≤ s → s ≤ t →
    C.flow.flow s x ∉ O → C.flow.flow t x ∉ V

/-- The inner neighborhood has compact closure in the given room and original band. -/
def OriginalCrossingNoReturn (X : OneCrossing C) (O : Set (W U)) : Prop :=
  ∃ V : Set (W U), IsOpen V ∧ closure (range X.gamma) ⊆ V ∧
    IsCompact (closure V) ∧ closure V ⊆ O ∩ S.f ⁻¹' Icc C.a C.b ∧
    OriginalNoReturn C (O ∩ S.f ⁻¹' Icc C.a C.b) V

end Poincare4D.B2S
