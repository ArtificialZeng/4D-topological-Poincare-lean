import NativeEqualIndexStage
import NativeCommonEpsilonSetup

/-!
# CL-NATIVE-EQUAL-INDEX-STAGE, CP3: the actual finite equal-index stage from the ORIGINAL data

This consumes DeepSeek DS174 (`f53094fe6`, `NativeCommonEpsilonSetup.exists_common_epsilon_setup`). From the
ORIGINAL actual `D` with smoothness, end tangency, chart-ball interiority, critical-value injectivity and the original
index/height order `hidx`, DS174 chooses ONE common `ε` internally. It returns an actually shrunk `E` with an actual
flow `FE`, satisfying every raw setup inequality.

This module only consumes that output; it does not reproduce DS174's `ε` selection or its finite-minimum lemma.
- `crit₁ := crit.filter (fun q => morseIndex fiveModel g q = 1)`, and `hmid` is DS174's derived middle-index
  property.
- With these, the output is a `NativeStageSetup E crit₁ ε`.
- The stage induction `exists_nativeStageInv_all` then runs from `FE`.

`hinj` and `hidx` stay honest outstanding inputs of the original Morse data, as in DS174.

Not claimed: the global pair-tube / open-thickening / `no_ball_of_tube_point` / all-pairs stages, the bridge,
cancellation, a proper product, or Poincaré.
-/

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.EqualIndexStage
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

/-- **CP3: the actual finite equal-index stage from the ORIGINAL data.** DS174's common-ε setup is turned into a
`NativeStageSetup`, and the stage induction is run from DS174's actual flow. The output also relates everything back
to the ORIGINAL `D`:
- the charts, `k`, `R` and `R'` of the final strip are those of `D`;
- the final field equals `D.V` on both physical ends;
- the final actual flow equals DS174's actual flow there. -/
theorem exists_nativeEqualIndexStage_of_original (D : GradientLikeStrip fiveModel g a b crit)
    (hg : ContMDiff fiveModel 𝓘(ℝ, ℝ) ∞ g)
    (htan : NativeFlow.TangentToEnds U (toNativeField D.V))
    (hint : ∀ (p : CappedCylinder (U:Set P)) (hp : p ∈ crit) (x : CappedCylinder (U:Set P)),
      x ∈ (D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R' → nativeModel.IsInteriorPoint x)
    (hinj : Set.InjOn g (↑crit : Set (CappedCylinder (U:Set P))))
    (hidx : ∀ (p : CappedCylinder (U:Set P)) (hp : p ∈ crit) (q : CappedCylinder (U:Set P)) (hq : q ∈ crit),
      (D.chart p hp).k < (D.chart q hq).k → g p < g q) :
    ∃ (ε : ℝ) (E : GradientLikeStrip fiveModel g a b crit) (FE : RelativeGradientFlow E)
      (D' : GradientLikeStrip fiveModel g a b crit) (F' : RelativeGradientFlow D'),
      NativeStageSetup E (crit.filter fun q => morseIndex fiveModel g q = 1) ε ∧
      NativeStageInv E FE D' F' (crit.filter fun q => morseIndex fiveModel g q = 1)
        (crit.filter fun q => morseIndex fiveModel g q = 1) ε ∧
      (∀ p hp, (E.chart p hp).χ = (D.chart p hp).χ ∧ (E.chart p hp).k = (D.chart p hp).k ∧
        (E.chart p hp).R = (D.chart p hp).R ∧ (E.chart p hp).R' = (D.chart p hp).R') ∧
      (∀ p hp, E.rm p hp = D.rm p hp) ∧ (∀ p hp, (E.chart p hp).r₀ ≤ (D.chart p hp).r₀) ∧
      (∀ p hp, (D'.chart p hp).χ = (D.chart p hp).χ ∧ (D'.chart p hp).k = (D.chart p hp).k ∧
        (D'.chart p hp).R = (D.chart p hp).R ∧ (D'.chart p hp).R' = (D.chart p hp).R') ∧
      (∀ x ∈ range (bottom (U:Set P)) ∪ range (top (U:Set P)), D'.V x = D.V x) ∧
      (∀ x ∈ range (bottom (U:Set P)) ∪ range (top (U:Set P)), ∀ t, F'.flow t x = FE.flow t x) := by
  classical
  obtain ⟨ε, E, FE, hε, hgap, hab, hrad, hchart, hrm, hr₀, htanE, hendE, hintE, hinjE, hmidE⟩ :=
    NativeCommonEpsilonSetup.exists_common_epsilon_setup D hg htan hint hinj hidx
  have hS : NativeStageSetup E (crit.filter fun q => morseIndex fiveModel g q = 1) ε :=
    { hf := hg
      hε := hε
      hcrit₁ := fun q => Finset.mem_filter
      hgap := fun p hp q hq h => hgap p hp q hq h
      hab := fun p hp => hab p hp
      hinj := fun p hp q hq h => hinjE hp hq h
      hmid := fun m hm q hq q' hq' h1 h2 =>
        hmidE m hm q (Finset.mem_filter.1 hq).1 q' (Finset.mem_filter.1 hq').1 hq hq' h1 h2
      hR := fun q hq => (hrad q hq).1
      hr₀ := fun q hq => (hrad q hq).2.1
      hrm := fun q hq => (hrad q hq).2.2
      htan := htanE
      hint := hintE }
  obtain ⟨D', F', hD'⟩ := exists_nativeStageInv_all FE hS
  refine ⟨ε, E, FE, D', F', hS, hD', hchart, hrm, hr₀, fun p hp => ⟨?_, ?_, ?_, ?_⟩,
    fun x hx => (hD'.end_field hx).trans (hendE x hx), fun x hx t => hD'.end_flow hx t⟩
  · exact (hD'.1 p hp).1.trans (hchart p hp).1
  · exact (hD'.1 p hp).2.1.trans (hchart p hp).2.1
  · exact (hD'.1 p hp).2.2.1.trans (hchart p hp).2.2.1
  · exact (hD'.1 p hp).2.2.2.trans (hchart p hp).2.2.2

end Poincare4D.NativeRelativeCriticalSwap.EqualIndexStage
