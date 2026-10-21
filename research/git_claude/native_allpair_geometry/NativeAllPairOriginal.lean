import NativeAllPairOfTubes
import NativeEqualIndexStageOriginal
import NativeUniformPairTubeShrink

/-!
# CL-NATIVE-ALLPAIR-GEOMETRY, CP2: the actual from-ORIGINAL index-one all-pairs producer

The native counterpart of reference `EqualIndexPosition.lean:1384-1572` (`exists_allPairs_of_setup` /
`exists_gradientLike_allPairs`). It starts from the ORIGINAL actual `D : GradientLikeStrip fiveModel g a b crit`
with the honest original inputs `hg`, `htan`, `hint`, `hinj`, `hidx`, and composes only frozen, consumed suppliers:

1. **DS174** (`f53094fe6`) through my CP3 `EqualIndexStage.exists_nativeEqualIndexStage_of_original` (`eba288b48`):
   one common `ε`, the initial shrunk strip, the setup, and the full finite stage invariant with `S = crit₁`.
2. **Root re-shrink** `UniformPairTubeShrink.exists_gradientLikeStrip_disjoint_tubes` (`5b1c41b72`, consuming DS176,
   DS172 and root's pair-tube control). It produces the actual `E`, `FE`, `ρ`, `δ₀` and whole-tube disjointness, and
   preserves the charts, `rm`, the end fields and the end flows.
3. **Codex no_ball** (`81b5b9172`) through my `allPairs_of_tubes` (`85a007b5a`): the all-real near-ball orbit
   separation and the positive-time left-sphere avoidance (CP0/CP1, `b44049f04`).

**Output, for the actual `FE`.**
- The reference all-pairs output with `r' = ρ`: both families, for every pair of index-one critical points.
- The final charts (`χ`, `k`, `R`, `R'`) EQUAL those of the original `D`.
- `E.V = D.V` on both physical ends.
- Every actual flow of the original `D` agrees with `FE` on both ends, for all real times.
- End tangency and chart-ball interiority for `E`.

**Inputs.** Only the original data, plus `hinj` and `hidx`, which stay honest outstanding original Morse inputs as
in DS174. There is no geometry certificate, no desired orbit or arm input, and no Boundaryless.

Not claimed: the native bridge / `leftSphere_direct` consumer, cancellation, working-level SC, a proper product,
Whitney/DET, or Poincaré.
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

/-- **CP2: the actual from-ORIGINAL index-one all-pairs producer.** It is built from the original `D`, its smoothness,
end tangency, chart-ball interiority, critical-value injectivity and index/height order. -/
theorem exists_nativeAllPairs_of_original (D : GradientLikeStrip fiveModel g a b crit)
    (hg : ContMDiff fiveModel 𝓘(ℝ, ℝ) ∞ g)
    (htan : NativeFlow.TangentToEnds U (toNativeField D.V))
    (hint : ∀ (p : CappedCylinder (U:Set P)) (hp : p ∈ crit) (x : CappedCylinder (U:Set P)),
      x ∈ (D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R' → nativeModel.IsInteriorPoint x)
    (hinj : Set.InjOn g (↑crit : Set (CappedCylinder (U:Set P))))
    (hidx : ∀ (p : CappedCylinder (U:Set P)) (hp : p ∈ crit) (q : CappedCylinder (U:Set P)) (hq : q ∈ crit),
      (D.chart p hp).k < (D.chart q hq).k → g p < g q) :
    ∃ (ε : ℝ) (E : GradientLikeStrip fiveModel g a b crit) (FE : RelativeGradientFlow E) (r' : ℝ),
      0 < ε ∧ 0 < r' ∧ r' ^ 2 < ε ∧
      (∀ q hq, (E.chart q hq).χ = (D.chart q hq).χ ∧ (E.chart q hq).k = (D.chart q hq).k ∧
        (E.chart q hq).R = (D.chart q hq).R ∧ (E.chart q hq).R' = (D.chart q hq).R') ∧
      (∀ q hq, (E.chart q hq).r₀ < r' ∧ 24 * ε < E.rm q hq ^ 2) ∧
      (∀ p hp q hq, (E.chart p hp).k = 1 → (E.chart q hq).k = 1 → g p < g q →
        ∀ x ∈ (E.chart p hp).χ '' {y | morseNorm 5 y < r'}, ∀ t,
          FE.flow t x ∉ (E.chart q hq).χ '' {y | morseNorm 5 y < r'}) ∧
      (∀ p hp q hq, (E.chart p hp).k = 1 → (E.chart q hq).k = 1 → g p < g q →
        ∀ x ∈ (E.chart q hq).χ '' (E.chart q hq).leftModelSphere ε, ∀ t, 0 ≤ t →
          FE.flow t x ∉ (E.chart p hp).χ '' {y | morseNorm 5 y < r'}) ∧
      NativeFlow.TangentToEnds U (toNativeField E.V) ∧
      (∀ p hp x, x ∈ (E.chart p hp).χ '' Metric.ball 0 (E.chart p hp).R' → nativeModel.IsInteriorPoint x) ∧
      (∀ x ∈ range (bottom (U:Set P)) ∪ range (top (U:Set P)), E.V x = D.V x) ∧
      (∀ FD : RelativeGradientFlow D, ∀ x ∈ range (bottom (U:Set P)) ∪ range (top (U:Set P)), ∀ t,
        FE.flow t x = FD.flow t x) := by
  classical
  -- 1. DS174 + the finite stage, through CP3
  obtain ⟨ε, E₀, FE₀, D', F', hS, hD', hE₀chart, -, -, -, hD'end, -⟩ :=
    EqualIndexStage.exists_nativeEqualIndexStage_of_original D hg htan hint hinj hidx
  -- 2. root's frozen uniform re-shrink
  obtain ⟨E, FE, ρ, hρ, hρε, hE1, hE2, hE3, hE4, δ₀, hδ₀, hδ₀ε, hρδ, htube, htanE, hintE, hendV, -, -, -⟩ :=
    UniformPairTubeShrink.exists_gradientLikeStrip_disjoint_tubes hS hD'
  have hE4' : ∀ q hq, q ∉ crit.filter (fun q => morseIndex fiveModel g q = 1) → 24 * ε < E.rm q hq ^ 2 :=
    fun q hq h => by rw [hE4 q hq h]; linarith [hS.hrm q hq, hS.hε]
  -- 3. Codex no_ball + CP0/CP1, through `allPairs_of_tubes`
  obtain ⟨-, hρsq, hrad, horbit, harm⟩ :=
    allPairs_of_tubes hg FE hS.hε hS.hcrit₁ hS.hgap hS.hab hS.hinj hS.hmid hρ hρε hE2 hE3 hE4' hδ₀ hδ₀ε hρδ htube
  -- the final field equals the ORIGINAL field on both physical ends
  have hendD : ∀ x ∈ range (bottom (U:Set P)) ∪ range (top (U:Set P)), E.V x = D.V x := fun x hx =>
    (hendV x hx).trans ((hD'.end_field hx).symm.trans (hD'end x hx))
  refine ⟨ε, E, FE, ρ, hS.hε, hρ, hρsq, fun q hq => ⟨?_, ?_, ?_, ?_⟩, hrad, horbit, harm, htanE, hintE, hendD,
    fun FD x hx t => EqualIndex.flow_eq_on_ends_of_V_eq FD FE hendD hx t⟩
  · exact (hE1 q hq).1.trans (hE₀chart q hq).1
  · exact (hE1 q hq).2.1.trans (hE₀chart q hq).2.1
  · exact (hE1 q hq).2.2.1.trans (hE₀chart q hq).2.2.1
  · exact (hE1 q hq).2.2.2.trans (hE₀chart q hq).2.2.2

end Poincare4D.NativeRelativeCriticalSwap.AllPairGeometry
