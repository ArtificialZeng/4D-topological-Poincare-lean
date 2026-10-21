import NativeNoCommonTrajectories

/-! Native forms of the reference flow-comparison lemmas
`flow_eq_of_agree_above`, `flow_eq_of_agree_above_neg` and
`flow_eq_of_agree_above_of_le` (EqualIndexPosition.lean:453-471).

The reference proofs use the old boundaryless `GradientLikeStrip.flow`.
Here the two trajectories are the genuinely constructed
`RelativeGradientFlow`s `F₁`/`F₂` on the original physical-boundary
`CappedCylinder U`.  The only comparison input is equality of the actual
vector fields on the open superlevel `{x | L < g x}`; the three variants
use the actual monotonicity and finite-speed estimates to keep that
superlevel for the required time interval.  The direction of the
conclusion is `F₂.flow s x = F₁.flow s x`, as in the reference. -/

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
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {a b : ℝ} {crit:Finset (CappedCylinder (U:Set P))}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

namespace ArmFlowComparison

/-- Positive-time comparison known to end above `L`.  The actual flow
`F₁` is antitone in `g`, so its whole initial segment stays in the open
superlevel where the two actual fields agree. -/
theorem flow_eq_of_agree_above
    {D₁ D₂ : GradientLikeStrip fiveModel g a b crit}
    (F₁ : RelativeGradientFlow D₁) (F₂ : RelativeGradientFlow D₂)
    (hg : ContMDiff fiveModel 𝓘(ℝ, ℝ) ∞ g) {L : ℝ}
    (hV : ∀ x, L < g x → D₁.V x = D₂.V x)
    {x : CappedCylinder (U:Set P)} {t : ℝ} (hx : L < g (F₁.flow t x)) :
    ∀ s ∈ Icc 0 t, F₂.flow s x = F₁.flow s x := by
  refine relative_flow_eq_of_agree F₁ F₂
    (isOpen_lt continuous_const hg.continuous) hV ?_
  intro s hs
  exact lt_of_lt_of_le hx ((F₁.f_flow_antitone hg x) (le_of_lt hs.2))

/-- Negative-time comparison from a point above `L`.  For nonpositive
times the actual flow `F₁` does not decrease `g`, so the initial segment
stays in the open superlevel. -/
theorem flow_eq_of_agree_above_neg
    {D₁ D₂ : GradientLikeStrip fiveModel g a b crit}
    (F₁ : RelativeGradientFlow D₁) (F₂ : RelativeGradientFlow D₂)
    (hg : ContMDiff fiveModel 𝓘(ℝ, ℝ) ∞ g) {L : ℝ}
    (hV : ∀ x, L < g x → D₁.V x = D₂.V x)
    {x : CappedCylinder (U:Set P)} (hx : L < g x) {T : ℝ} (hT : 0 ≤ T) :
    ∀ s ∈ Icc (-T) 0, F₂.flow s x = F₁.flow s x := by
  refine relative_flow_eq_of_agree_neg F₁ F₂
    (isOpen_lt continuous_const hg.continuous) hV hT ?_
  intro s hs
  exact lt_of_lt_of_le hx ((F₁.le_f_flow_of_nonpos hg x) (le_of_lt hs.2))

/-- Finite-speed comparison over `[0, T]` from the strict bound
`L < g x - T`.  The actual finite-speed estimate `g x - s ≤ g (F₁.flow s x)`
keeps the whole segment in the open superlevel. -/
theorem flow_eq_of_agree_above_of_le
    {D₁ D₂ : GradientLikeStrip fiveModel g a b crit}
    (F₁ : RelativeGradientFlow D₁) (F₂ : RelativeGradientFlow D₂)
    (hg : ContMDiff fiveModel 𝓘(ℝ, ℝ) ∞ g) {L : ℝ}
    (hV : ∀ x, L < g x → D₁.V x = D₂.V x)
    {x : CappedCylinder (U:Set P)} {T : ℝ} (hx : L < g x - T) :
    ∀ s ∈ Icc 0 T, F₂.flow s x = F₁.flow s x := by
  refine relative_flow_eq_of_agree F₁ F₂
    (isOpen_lt continuous_const hg.continuous) hV ?_
  intro s hs
  change L < g (F₁.flow s x)
  have hsub := F₁.sub_le_f_flow hg x hs.1
  linarith [hs.2]

end ArmFlowComparison

end Poincare4D.NativeRelativeCriticalSwap
