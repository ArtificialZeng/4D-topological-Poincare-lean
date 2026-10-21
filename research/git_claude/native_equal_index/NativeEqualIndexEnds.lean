import NativeEqualIndexPosition

/-!
# CL-NATIVE-EQUAL-INDEX, CP2: both indices one, and relative preservation on the two physical ends

Root dispatch `0210928e3`, CP2. The setting is the actual one: `W = CappedCylinder (U : Set P)`, with its two physical
ends `range (bottom U)` and `range (top U)`. Those ends are exactly `nativeModel.boundary W`, by
`CappedBoundary.boundary_eq_ends`.

* `end_not_mem_chartBall`: a physical end point lies in no actual chart-ball image. The original hypothesis `hint`
  says those images consist of interior points.
* **`flow_eq_on_ends_of_V_eq`: relative preservation by genuine local flow uniqueness.** Assume POINTWISE equality
  `D₂.V = D₁.V` on the two ends.
  - The actual end invariance `F₂.ends` keeps every `F₂`-trajectory starting on an end inside that end. So each such
    trajectory is an integral curve of the OLD native field `toNativeField D₁.V`.
  - The existing native local uniqueness `NativeFlow.integralCurveAt_eventuallyEq` makes the agreement set
    `{s | F₂.flow s x = F₁.flow s x}` open. It is closed by continuity and contains `0`. Since `ℝ` is connected,
    it is all of `ℝ`, so the conclusion holds for ALL real times.
  - Tangency (`TangentToEnds`) is never used in place of the pointwise equality.
* **`exists_native_gradient_generalPosition_both_index_one`**: the transparent specialization of CP1 with BOTH chart
  indices equal to one.
  - Its output is the complete CP1 output, unchanged: the actual `D'` and `F'`, end tangency, chart, `r₀` and `rm`
    laws, both `V` support laws, the higher left sphere, the disjoint spheres, the all-real-time small-ball avoidance
    and the transported thick tubes.
  - It adds the relative preservation `F'.flow t x = F.flow t x` for every real `t` and every point `x` of the two
    physical ends. This is derived from the proved `V` law and `hint`.
* `exists_native_gradient_generalPosition_morseIndex_one`: the same statement, indexed by `morseIndex`, through the
  chart field `hkidx`.

This is ONE actual local pair perturbation. It is not the finite equal-index separation stage.
-/

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.EqualIndex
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

omit [T2Space P] in
/-- A point of the two physical ends lies in no actual chart-ball image. The chart-ball images consist of interior
points (the original hypothesis `hint`), and the physical ends are exactly the boundary. -/
theorem end_not_mem_chartBall {D : GradientLikeStrip fiveModel g a b crit}
    (hint : ∀ p hp x, x ∈ (D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R' →
      nativeModel.IsInteriorPoint x)
    {x : CappedCylinder (U:Set P)} (hx : x ∈ range (bottom (U:Set P)) ∪ range (top (U:Set P)))
    (r : CappedCylinder (U:Set P)) (hr : r ∈ crit) :
    x ∉ (D.chart r hr).χ '' Metric.ball 0 (D.chart r hr).R' := by
  have hbdy : x ∈ nativeModel.boundary (CappedCylinder (U:Set P)) := by
    rw [CappedBoundary.boundary_eq_ends (E:=Euclidean4) U]; exact hx
  intro hm
  exact (nativeModel.isInteriorPoint_iff_not_isBoundaryPoint x).mp (hint r hr x hm) hbdy

/-- **Relative preservation on the two physical ends, by genuine local flow uniqueness.** Pointwise equality of
the two gradient fields on the ends forces equality of the two actual relative flows there, for ALL real times. -/
theorem flow_eq_on_ends_of_V_eq {D₁ D₂ : GradientLikeStrip fiveModel g a b crit}
    (F₁ : RelativeGradientFlow D₁) (F₂ : RelativeGradientFlow D₂)
    (hV : ∀ x ∈ range (bottom (U:Set P)) ∪ range (top (U:Set P)), D₂.V x = D₁.V x)
    {x : CappedCylinder (U:Set P)} (hx : x ∈ range (bottom (U:Set P)) ∪ range (top (U:Set P)))
    (t : ℝ) : F₂.flow t x = F₁.flow t x := by
  have hmem : ∀ s, F₂.flow s x ∈ range (bottom (U:Set P)) ∪ range (top (U:Set P)) := fun s => by
    rcases hx with h | h
    · exact Or.inl ((F₂.ends x s).1.2 h)
    · exact Or.inr ((F₂.ends x s).2.2 h)
  have hγ₂ : IsMIntegralCurve (fun s => F₂.flow s x) (toNativeField D₁.V) := by
    intro s
    have heq : toNativeField D₂.V (F₂.flow s x) = toNativeField D₁.V (F₂.flow s x) :=
      congrArg (mfderiv fiveModel nativeModel (modelChange U).symm (F₂.flow s x)) (hV _ (hmem s))
    exact (F₂.native_integral x s).congr_mfderiv (congrArg ((1:ℝ→L[ℝ]ℝ).smulRight) heq)
  have hS : IsClopen {s : ℝ | F₂.flow s x = F₁.flow s x} := by
    refine ⟨isClosed_eq (F₂.native_integral x).continuous (F₁.native_integral x).continuous, ?_⟩
    refine isOpen_iff_mem_nhds.2 fun s hs => ?_
    have heq := NativeFlow.integralCurveAt_eventuallyEq
      ((toNativeField_smooth D₁.V D₁.smooth).of_le (by simp : (1:ℕ∞ω)≤∞)).contMDiffAt
      ((F₁.native_integral x).isMIntegralCurveAt s) (hγ₂.isMIntegralCurveAt s)
      (show F₂.flow s x = F₁.flow s x from hs).symm
    exact heq.mono fun _ h => h.symm
  have h0 : (0:ℝ) ∈ {s : ℝ | F₂.flow s x = F₁.flow s x} := by
    show F₂.flow 0 x = F₁.flow 0 x
    rw [F₁.initial, F₂.initial]
  exact Set.eq_univ_iff_forall.1 (hS.eq_univ ⟨0, h0⟩) t

/-- **CP2: the transparent both-index-one specialization.** It has the complete CP1 output, plus the relative
preservation of the actual flow on the two physical ends. -/
theorem exists_native_gradient_generalPosition_both_index_one (hf : ContMDiff fiveModel 𝓘(ℝ, ℝ) ∞ g)
    {D : GradientLikeStrip fiveModel g a b crit} (F:RelativeGradientFlow D)
    (htan:NativeFlow.TangentToEnds U (toNativeField D.V))
    (hint:∀p hp x,x∈(D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R'→
      nativeModel.IsInteriorPoint x) {p q : (CappedCylinder (U:Set P))} (hp : p ∈ crit) (hq : q ∈ crit) (hpq : p ≠ q)
    (hkq : (D.chart q hq).k = 1) (hkp : (D.chart p hp).k = 1) {ε c : ℝ} (hε : 0 < ε)
    (hr₀p : (D.chart p hp).r₀ ^ 2 < 2 * ε) (hr₀q : (D.chart q hq).r₀ ^ 2 < 2 * ε)
    (hrmp : 24 * ε < D.rm p hp ^ 2) (hrmq : 4 * ε < D.rm q hq ^ 2)
    (hc : g p + 8 * ε < c) (hcq : c < g q - ε)
    (hlev : ∀ y, g y ∈ Icc (g p + ε) (g q - ε) → ∀ p' hp', y ∉ D.smallBall p' hp') :
    ∃ (D' : GradientLikeStrip fiveModel g a b crit) (F':RelativeGradientFlow D'),
      NativeFlow.TangentToEnds U (toNativeField D'.V) ∧
      (∀ x ∈ range (bottom (U:Set P)) ∪ range (top (U:Set P)), ∀ t, F'.flow t x = F.flow t x) ∧
      (∀ p' hp', (D'.chart p' hp').χ = (D.chart p' hp').χ ∧
        (D'.chart p' hp').k = (D.chart p' hp').k ∧ (D'.chart p' hp').R = (D.chart p' hp').R ∧
        (D'.chart p' hp').R' = (D.chart p' hp').R') ∧
      (∀ p' hp', (D'.chart p' hp').r₀ ≤ (D.chart p' hp').r₀) ∧
      D'.rm p hp ^ 2 = 8 * ε ∧ (∀ p' hp', p' ≠ p → D'.rm p' hp' = D.rm p' hp') ∧
      (∀ x, x ∉ (D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R' →
        x ∉ (D.chart q hq).χ '' Metric.ball 0 (D.chart q hq).R' → D'.V x = D.V x) ∧
      (∀ x, (g x ≤ g p + 4 * ε ∨ g p + 8 * ε ≤ g x) →
        x ∉ (D.chart p hp).χ '' {y | morseNorm 5 y ≤ (D.chart p hp).r₀ / 2} →
        x ∉ (D.chart q hq).χ '' {y | morseNorm 5 y ≤ (D.chart q hq).r₀ / 2} → D'.V x = D.V x) ∧
      F'.leftSphere q hq ε c = F.leftSphere q hq ε c ∧
      Disjoint (F'.rightSphere p hp ε c) (F'.leftSphere q hq ε c) ∧
      ∃ r', 0 < r' ∧ (D'.chart p hp).r₀ < r' ∧ (D'.chart q hq).r₀ < r' ∧ r' ^ 2 < ε ∧
        (∀ x ∈ (D'.chart p hp).χ '' {y | morseNorm 5 y < r'}, ∀ t,
          F'.flow t x ∉ (D'.chart q hq).χ '' {y | morseNorm 5 y < r'}) ∧
        ∃ δ, 0 < δ ∧ δ ≤ ε ∧ r' ^ 4 ≤ 2 * ε * δ ∧
          Disjoint (F'.flow (g p + ε - c) '' ((D'.chart p hp).χ '' D'.rightTube p hp ε δ))
            (F'.flow (g q - ε - c) '' ((D'.chart q hq).χ '' D'.leftTube q hq ε δ)) := by
  obtain ⟨D', F', htan', hchart, hr₀, hrmp', hrm', hVout, hVhalf, hleft, hsep, r', hr', hr'p, hr'q, hr'ε,
    havoid, δ, hδ, hδε, hr'δ, htube⟩ :=
    exists_native_gradient_generalPosition_index_one hf F htan hint hp hq hpq hkq hkp.ge hε hr₀p hr₀q hrmp hrmq
      hc hcq hlev
  have hendV : ∀ x ∈ range (bottom (U:Set P)) ∪ range (top (U:Set P)), D'.V x = D.V x := fun x hx =>
    hVout x (end_not_mem_chartBall hint hx p hp) (end_not_mem_chartBall hint hx q hq)
  exact ⟨D', F', htan', fun x hx t => flow_eq_on_ends_of_V_eq F F' hendV hx t, hchart, hr₀, hrmp', hrm', hVout,
    hVhalf, hleft, hsep, r', hr', hr'p, hr'q, hr'ε, havoid, δ, hδ, hδε, hr'δ, htube⟩

/-- The same specialization, indexed by the original Morse indices `morseIndex fiveModel g p = 1` and
`morseIndex fiveModel g q = 1` (through `MorseNormalChart.hkidx`). -/
theorem exists_native_gradient_generalPosition_morseIndex_one (hf : ContMDiff fiveModel 𝓘(ℝ, ℝ) ∞ g)
    {D : GradientLikeStrip fiveModel g a b crit} (F:RelativeGradientFlow D)
    (htan:NativeFlow.TangentToEnds U (toNativeField D.V))
    (hint:∀p hp x,x∈(D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R'→
      nativeModel.IsInteriorPoint x) {p q : (CappedCylinder (U:Set P))} (hp : p ∈ crit) (hq : q ∈ crit) (hpq : p ≠ q)
    (hiq : morseIndex fiveModel g q = 1) (hip : morseIndex fiveModel g p = 1) {ε c : ℝ} (hε : 0 < ε)
    (hr₀p : (D.chart p hp).r₀ ^ 2 < 2 * ε) (hr₀q : (D.chart q hq).r₀ ^ 2 < 2 * ε)
    (hrmp : 24 * ε < D.rm p hp ^ 2) (hrmq : 4 * ε < D.rm q hq ^ 2)
    (hc : g p + 8 * ε < c) (hcq : c < g q - ε)
    (hlev : ∀ y, g y ∈ Icc (g p + ε) (g q - ε) → ∀ p' hp', y ∉ D.smallBall p' hp') :
    ∃ (D' : GradientLikeStrip fiveModel g a b crit) (F':RelativeGradientFlow D'),
      NativeFlow.TangentToEnds U (toNativeField D'.V) ∧
      (∀ x ∈ range (bottom (U:Set P)) ∪ range (top (U:Set P)), ∀ t, F'.flow t x = F.flow t x) ∧
      (∀ p' hp', (D'.chart p' hp').χ = (D.chart p' hp').χ ∧
        (D'.chart p' hp').k = (D.chart p' hp').k ∧ (D'.chart p' hp').R = (D.chart p' hp').R ∧
        (D'.chart p' hp').R' = (D.chart p' hp').R') ∧
      (∀ p' hp', (D'.chart p' hp').r₀ ≤ (D.chart p' hp').r₀) ∧
      D'.rm p hp ^ 2 = 8 * ε ∧ (∀ p' hp', p' ≠ p → D'.rm p' hp' = D.rm p' hp') ∧
      (∀ x, x ∉ (D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R' →
        x ∉ (D.chart q hq).χ '' Metric.ball 0 (D.chart q hq).R' → D'.V x = D.V x) ∧
      (∀ x, (g x ≤ g p + 4 * ε ∨ g p + 8 * ε ≤ g x) →
        x ∉ (D.chart p hp).χ '' {y | morseNorm 5 y ≤ (D.chart p hp).r₀ / 2} →
        x ∉ (D.chart q hq).χ '' {y | morseNorm 5 y ≤ (D.chart q hq).r₀ / 2} → D'.V x = D.V x) ∧
      F'.leftSphere q hq ε c = F.leftSphere q hq ε c ∧
      Disjoint (F'.rightSphere p hp ε c) (F'.leftSphere q hq ε c) ∧
      ∃ r', 0 < r' ∧ (D'.chart p hp).r₀ < r' ∧ (D'.chart q hq).r₀ < r' ∧ r' ^ 2 < ε ∧
        (∀ x ∈ (D'.chart p hp).χ '' {y | morseNorm 5 y < r'}, ∀ t,
          F'.flow t x ∉ (D'.chart q hq).χ '' {y | morseNorm 5 y < r'}) ∧
        ∃ δ, 0 < δ ∧ δ ≤ ε ∧ r' ^ 4 ≤ 2 * ε * δ ∧
          Disjoint (F'.flow (g p + ε - c) '' ((D'.chart p hp).χ '' D'.rightTube p hp ε δ))
            (F'.flow (g q - ε - c) '' ((D'.chart q hq).χ '' D'.leftTube q hq ε δ)) :=
  exists_native_gradient_generalPosition_both_index_one hf F htan hint hp hq hpq
    ((D.chart q hq).hkidx.symm.trans hiq) ((D.chart p hp).hkidx.symm.trans hip) hε hr₀p hr₀q hrmp hrmq hc hcq hlev

end Poincare4D.NativeRelativeCriticalSwap.EqualIndex
