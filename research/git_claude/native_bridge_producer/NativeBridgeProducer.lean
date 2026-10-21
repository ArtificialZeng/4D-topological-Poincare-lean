import NativeAllPairOriginal
import NativeCommonEpsilonBridge

/-!
# CL-NATIVE-BRIDGE-PRODUCER: the actual index-0/1 `nativeGoodPairAt` witness from the ORIGINAL data

Root dispatch `91b36d4f6`. Root's frozen common-ε bridge `RelativeGradientFlow.exists_bridge_at_of_bounded_path`
(`4004130767`, `native_common_epsilon_bridge`) had the same-index geometry input `harm`. Here that input is
DISCHARGED by my frozen from-original all-pairs producer `AllPairGeometry.exists_nativeAllPairs_of_original`
(`ed3667129`): its REAL positive-time left-model-sphere avoidance, family 2, is exactly `harm` for the actual flow
`FE`, with `ρ = r'` and the same `ε`.

* **Primary terminal, `exists_nativeGoodPair_of_original`.**
  - **Inputs.** The ORIGINAL `D` with `hg`, `htan`, `hint`, `hinj`, `hidx`; an original index-zero critical point
    `p₀`; a point `q` with `g q ≤ a`; and ONE genuine original path `γ : Path p₀ q` staying below `b`.
  - **Output.** `ε > 0` and the actual final `E`, `FE` with `∃ p q hp hq, FE.nativeGoodPairAt ε p q hp hq` (root's
    EXACT existing definition). The final `χ`/`k`/`R`/`R'` equal the ORIGINAL `D`'s, `E.V = D.V` on both physical
    ends, and every actual flow of `D` agrees with `FE` there for all real times.
  - **Transfers.** The same `g`, cut and path are used. `hidx` and `hk₀` move to `E` through the exact chart `k`
    identity, and `24ε < rm²` gives the bridge's `8ε` margin.
* **Optional second terminal, `exists_nativeGoodPair_of_original_connected`.** The same output, through root's
  `exists_bridge_at`. Its EXTRA inputs are clearly labelled: genuine `ConnectedSpace (g ⁻¹' Icc a b)` and a nonempty
  level `a`. That connectedness is NOT derived here.

**Explicit scope.** This does NOT construct `OriginalMorseData` or an admissible triad function. It does not remove
the current whole-window boundary noncritical hypotheses of the original strip constructor, and it does not let an
arbitrary wide window enter that constructor. `hinj` and `hidx` remain honest original Morse inputs. This is the next
real input to the isolated-pair / 0–1 cancellation; it is not a cancellation, Whitney/DET, a proper product or
Poincaré.
-/

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.BridgeProducer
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

/-- **Primary terminal: the actual index-0/1 `nativeGoodPairAt` witness from the ORIGINAL data and ONE genuine
bounded original path.** -/
theorem exists_nativeGoodPair_of_original (D : GradientLikeStrip fiveModel g a b crit)
    (hg : ContMDiff fiveModel 𝓘(ℝ, ℝ) ∞ g)
    (htan : NativeFlow.TangentToEnds U (toNativeField D.V))
    (hint : ∀ (p : CappedCylinder (U:Set P)) (hp : p ∈ crit) (x : CappedCylinder (U:Set P)),
      x ∈ (D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R' → nativeModel.IsInteriorPoint x)
    (hinj : Set.InjOn g (↑crit : Set (CappedCylinder (U:Set P))))
    (hidx : ∀ (p : CappedCylinder (U:Set P)) (hp : p ∈ crit) (q : CappedCylinder (U:Set P)) (hq : q ∈ crit),
      (D.chart p hp).k < (D.chart q hq).k → g p < g q)
    {p₀ q : CappedCylinder (U:Set P)} (hp₀ : p₀ ∈ crit) (hk₀ : (D.chart p₀ hp₀).k = 0)
    (hq : g q ≤ a) (γ : Path p₀ q) (hγ : ∀ t, g (γ t) ≤ b) :
    ∃ (ε : ℝ) (E : GradientLikeStrip fiveModel g a b crit) (FE : RelativeGradientFlow E),
      0 < ε ∧ (∃ p q hp hq, FE.nativeGoodPairAt ε p q hp hq) ∧
      (∀ r hr, (E.chart r hr).χ = (D.chart r hr).χ ∧ (E.chart r hr).k = (D.chart r hr).k ∧
        (E.chart r hr).R = (D.chart r hr).R ∧ (E.chart r hr).R' = (D.chart r hr).R') ∧
      NativeFlow.TangentToEnds U (toNativeField E.V) ∧
      (∀ r hr x, x ∈ (E.chart r hr).χ '' Metric.ball 0 (E.chart r hr).R' → nativeModel.IsInteriorPoint x) ∧
      (∀ x ∈ range (bottom (U:Set P)) ∪ range (top (U:Set P)), E.V x = D.V x) ∧
      (∀ FD : RelativeGradientFlow D, ∀ x ∈ range (bottom (U:Set P)) ∪ range (top (U:Set P)), ∀ t,
        FE.flow t x = FD.flow t x) := by
  obtain ⟨ε, E, FE, r', hε, hr', -, hchart, hrad, -, harm, htanE, hintE, hendD, hflowD⟩ :=
    AllPairGeometry.exists_nativeAllPairs_of_original D hg htan hint hinj hidx
  have hεr : ∀ r hr, 8 * ε < E.rm r hr ^ 2 := fun r hr => by linarith [(hrad r hr).2]
  have hidxE : ∀ p hp q hq, (E.chart p hp).k < (E.chart q hq).k → g p < g q := fun p hp q hq h => by
    rw [(hchart p hp).2.1, (hchart q hq).2.1] at h; exact hidx p hp q hq h
  have hk₀E : (E.chart p₀ hp₀).k = 0 := by rw [(hchart p₀ hp₀).2.1]; exact hk₀
  exact ⟨ε, E, FE, hε,
    FE.exists_bridge_at_of_bounded_path hg hε hεr hr' hidxE harm hinj hp₀ hk₀E hq γ hγ,
    hchart, htanE, hintE, hendD, hflowD⟩

/-- **Optional second terminal.** The same witness through root's `exists_bridge_at`. Its EXTRA inputs are LABELLED:
genuine connectedness of the compact strip `g ⁻¹' Icc a b`, and a nonempty level `a`. Neither is derived here. -/
theorem exists_nativeGoodPair_of_original_connected (D : GradientLikeStrip fiveModel g a b crit)
    (hg : ContMDiff fiveModel 𝓘(ℝ, ℝ) ∞ g)
    (htan : NativeFlow.TangentToEnds U (toNativeField D.V))
    (hint : ∀ (p : CappedCylinder (U:Set P)) (hp : p ∈ crit) (x : CappedCylinder (U:Set P)),
      x ∈ (D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R' → nativeModel.IsInteriorPoint x)
    (hinj : Set.InjOn g (↑crit : Set (CappedCylinder (U:Set P))))
    (hidx : ∀ (p : CappedCylinder (U:Set P)) (hp : p ∈ crit) (q : CappedCylinder (U:Set P)) (hq : q ∈ crit),
      (D.chart p hp).k < (D.chart q hq).k → g p < g q)
    (hconn_EXTRA : ConnectedSpace (g ⁻¹' Icc a b)) (ha_EXTRA : (g ⁻¹' {a}).Nonempty)
    {p₀ : CappedCylinder (U:Set P)} (hp₀ : p₀ ∈ crit) (hk₀ : (D.chart p₀ hp₀).k = 0) :
    ∃ (ε : ℝ) (E : GradientLikeStrip fiveModel g a b crit) (FE : RelativeGradientFlow E),
      0 < ε ∧ (∃ p q hp hq, FE.nativeGoodPairAt ε p q hp hq) ∧
      (∀ r hr, (E.chart r hr).χ = (D.chart r hr).χ ∧ (E.chart r hr).k = (D.chart r hr).k ∧
        (E.chart r hr).R = (D.chart r hr).R ∧ (E.chart r hr).R' = (D.chart r hr).R') ∧
      (∀ x ∈ range (bottom (U:Set P)) ∪ range (top (U:Set P)), E.V x = D.V x) := by
  obtain ⟨ε, E, FE, r', hε, hr', -, hchart, hrad, -, harm, -, -, hendD, -⟩ :=
    AllPairGeometry.exists_nativeAllPairs_of_original D hg htan hint hinj hidx
  have hεr : ∀ r hr, 8 * ε < E.rm r hr ^ 2 := fun r hr => by linarith [(hrad r hr).2]
  have hidxE : ∀ p hp q hq, (E.chart p hp).k < (E.chart q hq).k → g p < g q := fun p hp q hq h => by
    rw [(hchart p hp).2.1, (hchart q hq).2.1] at h; exact hidx p hp q hq h
  have hk₀E : (E.chart p₀ hp₀).k = 0 := by rw [(hchart p₀ hp₀).2.1]; exact hk₀
  exact ⟨ε, E, FE, hε, FE.exists_bridge_at hg hε hεr hr' hidxE harm hinj hconn_EXTRA ha_EXTRA hp₀ hk₀E,
    hchart, hendD⟩

end Poincare4D.NativeRelativeCriticalSwap.BridgeProducer
