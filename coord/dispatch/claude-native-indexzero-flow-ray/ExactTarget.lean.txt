import NativeIndexZeroBasinTube
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.NativeRadialFlowTargets
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {a b : ℝ} {crit : Finset (CappedCylinder (U:Set P))}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance
/-- Specification only: actual positive-time radial trajectory from the true
native index-zero model, not a chosen solution or desired radial certificate. -/
def nativeIndexZeroFlowRayTarget : Prop :=
  ∀ (D : GradientLikeStrip fiveModel g a b crit) (F : RelativeGradientFlow D)
    {p : CappedCylinder (U:Set P)} (hp : p∈crit), (D.chart p hp).k=0 →
    ∀ {y : Fin 5→ℝ}, morseNorm 5 y<D.rm p hp →
    ∀ {t : ℝ}, 0≤t →
    ∃ l : ℝ, 0<l ∧ l≤1 ∧ F.flow t ((D.chart p hp).χ y)=(D.chart p hp).χ (l • y)
end Poincare4D.NativeRelativeCriticalSwap.NativeRadialFlowTargets
