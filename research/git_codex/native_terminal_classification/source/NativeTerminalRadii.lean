import NativeBottomBasinSeparation
import NativeModelFlowExits

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.NativeRelativeCriticalSwap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ}
  {a b : ℝ} {crit : Finset (CappedCylinder (U:Set P))}

private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- Actual chart-dependent terminal thresholds. Only values on the original
finite critical set are used; no uniform radius or changed field is assumed. -/
def terminalEpsilon (D : GradientLikeStrip fiveModel g a b crit)
    (p : CappedCylinder (U:Set P)) : ℝ :=
  if hp : p ∈ crit then (D.rm p hp ^ 2 + 4 * (D.chart p hp).r₀ ^ 2) / 16 else 1

omit [T2Space P] in
/-- The exact two model/exit margins are produced from the radius condition
already present in the SAME D. They need not hold for a common epsilon. -/
theorem terminal_epsilon_bounds (D : GradientLikeStrip fiveModel g a b crit)
    (p : CappedCylinder (U:Set P)) (hp : p ∈ crit) :
    0 < terminalEpsilon D p ∧
      (D.chart p hp).r₀ ^ 2 < 2 * terminalEpsilon D p ∧
      8 * terminalEpsilon D p < D.rm p hp ^ 2 := by
  have hr₀ := (D.chart p hp).hr₀
  have hrm := (D.hrm p hp).1
  have hsq : (2 * (D.chart p hp).r₀) ^ 2 < D.rm p hp ^ 2 :=
    pow_lt_pow_left₀ hrm (by positivity) two_ne_zero
  simp only [terminalEpsilon,dif_pos hp]
  refine ⟨by positivity,?_,?_⟩ <;> nlinarith

end Poincare4D.NativeRelativeCriticalSwap
