import NativeAllPairGeometry
import NativeNoBallOfTubePoint

/-!
# CL-NATIVE-ALLPAIR-GEOMETRY, CP1 (no_ball supplier consumed): the all-pairs output from the actual tube geometry

This consumes Codex's frozen `Poincare4D.NativeRelativeCriticalSwap.no_ball_of_tube_point` (`81b5b9172`,
`native_no_ball_tube_repair`). That is the native port of reference `EqualIndexPosition.lean:1327-1383`, and its
dynamic intermediate-avoidance premise is discharged by a finite maximal visited point. It also consumes my CP0/CP1
module (`b44049f04`).

`allPairs_of_tubes` gives the reference `exists_allPairs_of_setup` output (with `r' = ρ`) for the SAME actual `E`
and `F`. Its only inputs are:
- the original numeric setup: common `ε`, `40ε` gaps, end margins, critical-height injectivity, static
  `crit₁`-closure;
- the radius data: `r₀ = ρ / 2`, `rm² = 32ε` on `crit₁`, `24ε < rm²` off it, and the `δ₀` inequalities;
- the actual common-level right/left tube disjointness.

The former explicit `hnoball` hypothesis is now discharged by the supplier.

It remains CONDITIONAL on the real tube geometry. That geometry is supplied by root's uniform re-shrink (reference
1224–1326, consuming DS176), which is not yet frozen. No from-original all-pairs producer is claimed.
-/

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.AllPairGeometry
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

/-- **The all-pairs output from the actual tube geometry.** The no_ball input is discharged by Codex's frozen
`no_ball_of_tube_point`. The outputs are all-real near-ball orbit separation and positive-time left-sphere avoidance,
for the actual `F`. -/
theorem allPairs_of_tubes (hf : ContMDiff fiveModel 𝓘(ℝ, ℝ) ∞ g)
    {E : GradientLikeStrip fiveModel g a b crit} (F : RelativeGradientFlow E)
    {crit₁ : Finset (CappedCylinder (U:Set P))} {ε ρ δ₀ : ℝ} (hε : 0 < ε)
    (hcrit₁ : ∀ q, q ∈ crit₁ ↔ q ∈ crit ∧ morseIndex fiveModel g q = 1)
    (hgap : ∀ p ∈ crit, ∀ q ∈ crit, g p < g q → g p + 40 * ε < g q)
    (hab : ∀ p ∈ crit, a + 40 * ε < g p ∧ g p + 40 * ε < b)
    (hinj : ∀ p ∈ crit, ∀ q ∈ crit, g p = g q → p = q)
    (hmid : ∀ m ∈ crit, ∀ q ∈ crit₁, ∀ q' ∈ crit₁, g q < g m → g m < g q' → m ∈ crit₁)
    (hρ : 0 < ρ) (hρε : 4 * ρ ^ 2 < ε)
    (hE2 : ∀ q hq, (E.chart q hq).r₀ = ρ / 2)
    (hE3 : ∀ q hq, q ∈ crit₁ → E.rm q hq ^ 2 = 32 * ε)
    (hE4 : ∀ q hq, q ∉ crit₁ → 24 * ε < E.rm q hq ^ 2)
    (hδ₀ : 0 < δ₀) (hδ₀ε : δ₀ ≤ ε) (hρδ : (2 * ρ) ^ 4 ≤ 2 * ε * δ₀)
    (htube : ∀ q hq q' hq', q ∈ crit₁ → q' ∈ crit₁ → g q < g q' →
      Disjoint (F.flow (g q + ε - (g q + 33 * ε)) '' ((E.chart q hq).χ '' E.rightTube q hq ε δ₀))
        (F.flow (g q' - ε - (g q + 33 * ε)) '' ((E.chart q' hq').χ '' E.leftTube q' hq' ε δ₀))) :
    0 < ρ ∧ ρ ^ 2 < ε ∧
      (∀ q hq, (E.chart q hq).r₀ < ρ ∧ 24 * ε < E.rm q hq ^ 2) ∧
      (∀ p hp q hq, (E.chart p hp).k = 1 → (E.chart q hq).k = 1 → g p < g q →
        ∀ x ∈ (E.chart p hp).χ '' {y | morseNorm 5 y < ρ}, ∀ t,
          F.flow t x ∉ (E.chart q hq).χ '' {y | morseNorm 5 y < ρ}) ∧
      (∀ p hp q hq, (E.chart p hp).k = 1 → (E.chart q hq).k = 1 → g p < g q →
        ∀ x ∈ (E.chart q hq).χ '' (E.chart q hq).leftModelSphere ε, ∀ t, 0 ≤ t →
          F.flow t x ∉ (E.chart p hp).χ '' {y | morseNorm 5 y < ρ}) :=
  allPairs_of_tube_noBall hf F hε hcrit₁ hgap hρ hρε hE2 hE3 hE4 hδ₀ hρδ
    (fun _ hq' hq'₁ _ he => no_ball_of_tube_point F hf hε hgap hab hinj hmid hρ hρε hE2 hE3 hδ₀ε hρδ htube
      hq' hq'₁ he)

end Poincare4D.NativeRelativeCriticalSwap.AllPairGeometry
