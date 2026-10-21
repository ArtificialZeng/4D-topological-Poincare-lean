import NativeEqualIndexStage
import NativeModelFlowExits

/-!
# CL-NATIVE-ALLPAIR-GEOMETRY, CP0–CP1: actual near-ball orbit separation from the concrete tube geometry

Root dispatch `57a1d5134`. This is a faithful native port of reference
`stable435/differential-geometry/DifferentialGeometry/Topology/Morse/Rearrangement/EqualIndexPosition.lean:1384-1497`
(the geometric part of `exists_allPairs_of_setup` after the separated tubes are produced). The reference module is
NOT imported. The setting is the SAME actual strip `E : GradientLikeStrip fiveModel g a b crit` and its actual flow
`F : RelativeGradientFlow E` on the original physical-boundary `W = CappedCylinder (U : Set P)`. There is no
`Boundaryless` and no old `D.flow`.

* **The LOCAL whole-tube no_ball statement is an explicit hypothesis `hnoball`.** It is the conclusion of reference
  `no_ball_of_tube_point` (lines 1327–1383) for the actual `F`. Its supplier is Codex's
  `native_no_ball_tube_repair` and is NOT reproved here. It is not an original hypothesis, and it is not a desired
  orbit / arm separation of the pair being proved: it is a statement about whole LEFT TUBES. The theorems below are
  therefore conditional on that supplier, and NO from-original all-pairs producer is claimed.
* **CP0, `orbit_separation_of_tube_noBall`.** This is the all-real near-critical ρ-ball orbit separation (reference
  1426–1492). Let `p` lie below `q` with both selected index-one, and let `x` lie in the original ρ-ball at `p`.
  Then for EVERY real `t`, `F.flow t x` avoids the original ρ-ball at `q`. The proof follows the reference:
  - height monotonicity forces the time order;
  - the stable case `negPart = 0` is trapped in the disjoint original charts
    (`F.flow_mem_of_negPart_eq_zero`, `E.disjoint`);
  - otherwise the native `F.exists_exit_desc` gives a real left-tube entry;
  - the norm-product estimate, `(2ρ)⁴ ≤ 2εδ₀` and actual flow addition then contradict `hnoball`.
* **CP1, `leftSphere_avoid_of_tube_noBall`.** For every nonnegative time, the higher index-one left model sphere
  avoids the lower ρ-ball. This goes through its inclusion in the actual left tube.
* **CP1, `allPairs_of_tube_noBall`.** This is the reference `exists_allPairs_of_setup` output for the supplied real
  tube geometry, with `r' = ρ`. It is CONDITIONAL on `hnoball`.

Not claimed: the no_ball supplier, root's uniform re-shrink (reference 1224–1326), a from-original all-pairs
producer, cancellation, Whitney, DET, a proper product, Poincaré, or whole-window boundary regularity.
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

omit [T2Space P] in
/-- Port of reference `EqualIndexPosition.lean:363-383` (`f_mem_Icc_of_morseNorm_le`, `f_mem_Icc_of_mem_image_lt`):
the height on an actual chart ball of radius `r ≤ R`. -/
theorem chart_level_of_lt {E : GradientLikeStrip fiveModel g a b crit} {p : CappedCylinder (U:Set P)}
    {hp : p ∈ crit} {r : ℝ} (hr : r ≤ (E.chart p hp).R) {x : CappedCylinder (U:Set P)}
    (hx : x ∈ (E.chart p hp).χ '' {y | morseNorm 5 y < r}) :
    g x ∈ Icc (g p - r ^ 2 / 2) (g p + r ^ 2 / 2) := by
  obtain ⟨y, hy, rfl⟩ := hx
  have hy' : morseNorm 5 y ≤ r := le_of_lt hy
  rw [(E.chart p hp).hnorm y (hy'.trans hr), morseNormalForm_split]
  have h1 := morseNorm_sq_eq_negPart_add_posPart (E.chart p hp).hk y
  have h2 := sq_nonneg ‖negPart (E.chart p hp).hk y‖
  have h3 := sq_nonneg ‖posPart (E.chart p hp).hk y‖
  have h4 : morseNorm 5 y ^ 2 ≤ r ^ 2 :=
    pow_le_pow_left₀ (ModelField.morseNorm_nonneg y) hy' 2
  constructor <;> linarith

/-- **CP0: the all-real near-critical ρ-ball orbit separation** (native port of reference
`EqualIndexPosition.lean:1426-1492`). The only geometric input is the explicit LOCAL whole-tube no_ball statement
`hnoball` for the same actual flow `F`; its supplier is not reproved here. -/
theorem orbit_separation_of_tube_noBall (hf : ContMDiff fiveModel 𝓘(ℝ, ℝ) ∞ g)
    {E : GradientLikeStrip fiveModel g a b crit} (F : RelativeGradientFlow E)
    {crit₁ : Finset (CappedCylinder (U:Set P))} {ε ρ δ₀ : ℝ} (hε : 0 < ε)
    (hcrit₁ : ∀ q, q ∈ crit₁ ↔ q ∈ crit ∧ morseIndex fiveModel g q = 1)
    (hgap : ∀ p ∈ crit, ∀ q ∈ crit, g p < g q → g p + 40 * ε < g q)
    (hρ : 0 < ρ) (hρε : 4 * ρ ^ 2 < ε)
    (hE3 : ∀ q hq, q ∈ crit₁ → E.rm q hq ^ 2 = 32 * ε)
    (hρδ : (2 * ρ) ^ 4 ≤ 2 * ε * δ₀)
    (hnoball : ∀ q' hq', q' ∈ crit₁ → ∀ e, e ∈ (E.chart q' hq').χ '' E.leftTube q' hq' ε δ₀ →
      ∀ q hq, q ∈ crit₁ → g q < g q' → ∀ t, 0 ≤ t →
        F.flow t e ∉ (E.chart q hq).χ '' {z | morseNorm 5 z < ρ}) :
    ∀ p hp q hq, (E.chart p hp).k = 1 → (E.chart q hq).k = 1 → g p < g q →
      ∀ x ∈ (E.chart p hp).χ '' {y | morseNorm 5 y < ρ}, ∀ t,
        F.flow t x ∉ (E.chart q hq).χ '' {y | morseNorm 5 y < ρ} := by
  intro p hp q hq hkp hkq hlt x hx t hmem
  have hk₁ : ∀ q hq, (E.chart q hq).k = 1 ↔ q ∈ crit₁ := fun q hq => by
    rw [hcrit₁, ← (E.chart q hq).hkidx]; exact ⟨fun h => ⟨hq, h⟩, fun h => h.2⟩
  have hR4 : ∀ m hm, m ∈ crit₁ → 4 * ε ≤ (E.chart m hm).R ^ 2 := fun m hm hm₁ => by
    have h1 : E.rm m hm ^ 2 ≤ (E.chart m hm).R ^ 2 :=
      pow_le_pow_left₀ (E.rm_pos m hm).le (E.hrm m hm).2 2
    rw [hE3 m hm hm₁] at h1; linarith
  have hp₁ := (hk₁ p hp).1 hkp
  have hq₁ := (hk₁ q hq).1 hkq
  have hgap' := hgap p hp q hq hlt
  have hρR : ρ ≤ (E.chart q hq).R := by
    have h := hR4 q hq hq₁
    nlinarith [(E.chart q hq).R_pos]
  have hρR' : ρ ≤ (E.chart p hp).R := by
    have h := hR4 p hp hp₁
    nlinarith [(E.chart p hp).R_pos]
  obtain ⟨x', hx'⟩ : ∃ x' : CappedCylinder (U:Set P), F.flow t x = x' := ⟨_, rfl⟩
  have hxx' : F.flow (-t) x' = x := by rw [← hx', F.flow_neg_flow]
  rw [hx'] at hmem
  rw [← hxx'] at hx
  clear hx' hxx'
  have hfx := chart_level_of_lt hρR hmem
  have hft := chart_level_of_lt hρR' hx
  have ht : 0 ≤ -t := by
    by_contra hneg
    have := F.le_f_flow_of_nonpos hf x' (not_le.1 hneg).le
    linarith [hfx.1, hft.2]
  obtain ⟨y, hy, rfl⟩ := hmem
  have hy : morseNorm 5 y < ρ := hy
  have hysq : morseNorm 5 y ^ 2 < ρ ^ 2 :=
    pow_lt_pow_left₀ hy (ModelField.morseNorm_nonneg y) two_ne_zero
  have hsq := morseNorm_sq_eq_negPart_add_posPart (E.chart q hq).hk y
  have hu0 := sq_nonneg ‖negPart (E.chart q hq).hk y‖
  have hv0 := sq_nonneg ‖posPart (E.chart q hq).hk y‖
  have hrmq := hE3 q hq hq₁
  have hrmq0 := E.rm_pos q hq
  have hyrm : morseNorm 5 y < E.rm q hq := by
    apply lt_of_pow_lt_pow_left₀ 2 hrmq0.le; rw [hrmq]; linarith
  have hyR : morseNorm 5 y ≤ (E.chart q hq).R := hyrm.le.trans (E.hrm q hq).2
  have hnfy : morseNormalForm (E.chart q hq).hk (g q) y = g ((E.chart q hq).χ y) :=
    ((E.chart q hq).hnorm y hyR).symm
  have hpq : p ≠ q := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
  have hu : negPart (E.chart q hq).hk y ≠ 0 := by
    intro hu0'
    have h1 := F.flow_mem_of_negPart_eq_zero hq hyrm hu0' ht
    have h2 : F.flow (-t) ((E.chart q hq).χ y) ∈
        (E.chart q hq).χ '' Metric.ball 0 (E.chart q hq).R' :=
      image_mono (fun z hz => (E.chart q hq).mem_ball_of_le (hz.1.trans hyR)) h1
    have h3 : F.flow (-t) ((E.chart q hq).χ y) ∈
        (E.chart p hp).χ '' Metric.ball 0 (E.chart p hp).R' :=
      image_mono (fun z (hz : morseNorm 5 z < ρ) =>
        (E.chart p hp).mem_ball_of_le (hz.le.trans hρR')) hx
    exact Set.disjoint_left.1 (E.disjoint q hq p hp (Ne.symm hpq)) h2 h3
  obtain ⟨t₁, ht₁, hft₁, hstay, hprod⟩ := F.exists_exit_desc hf hq hε (y := y)
    (by rw [hrmq]; linarith) hu (by rw [hnfy]; linarith [hfx.1])
  obtain ⟨y₁, hy₁, hy₁e⟩ := hstay t₁ (right_mem_Icc.2 ht₁)
  have hy₁sq : morseNorm 5 y₁ ^ 2 ≤ 2 * ε + 2 * ‖posPart (E.chart q hq).hk y‖ ^ 2 := hy₁
  have hy₁R : morseNorm 5 y₁ ≤ (E.chart q hq).R := by
    have h2 : E.rm q hq ^ 2 ≤ (E.chart q hq).R ^ 2 :=
      pow_le_pow_left₀ hrmq0.le (E.hrm q hq).2 2
    refine MorseNormalChart.morseNorm_le_of_sq_le (E.chart q hq).R_pos.le ?_
    rw [hrmq] at h2; linarith
  have hsymm : (E.chart q hq).χ.symm (F.flow t₁ ((E.chart q hq).χ y)) = y₁ := by
    rw [← hy₁e, (E.chart q hq).χ.left_inv ((E.chart q hq).hsrc y₁ hy₁R)]
  rw [hsymm] at hprod
  have he : F.flow t₁ ((E.chart q hq).χ y) ∈ (E.chart q hq).χ '' E.leftTube q hq ε δ₀ := by
    refine ⟨y₁, ⟨?_, ?_⟩, hy₁e⟩
    · rw [← (E.chart q hq).hnorm y₁ hy₁R, hy₁e]; exact hft₁
    · have hprod' : ‖negPart (E.chart q hq).hk y‖ ^ 2 * ‖posPart (E.chart q hq).hk y‖ ^ 2 ≤
          (2 * ρ) ^ 4 / 16 := by
        have h1 : ‖negPart (E.chart q hq).hk y‖ ^ 2 ≤ ρ ^ 2 := by linarith
        have h2 : ‖posPart (E.chart q hq).hk y‖ ^ 2 ≤ ρ ^ 2 := by linarith
        calc _ ≤ ρ ^ 2 * ρ ^ 2 := mul_le_mul h1 h2 hv0 (by positivity)
          _ = (2 * ρ) ^ 4 / 16 := by ring
      have h3 : (2 * ρ) ^ 4 / 16 ≤ 2 * ε * δ₀ :=
        (div_le_self (by positivity) (by norm_num)).trans hρδ
      exact le_of_mul_le_mul_left (hprod.trans (hprod'.trans h3)) (by positivity)
  have htt₁ : t₁ ≤ -t := by
    by_contra hneg
    have := F.f_flow_antitone hf ((E.chart q hq).χ y) (not_le.1 hneg).le
    simp only at this
    rw [hft₁] at this
    linarith [hft.2]
  have := hnoball q hq hq₁ _ he p hp hp₁ hlt (-t - t₁) (by linarith)
  rw [F.add, add_sub_cancel] at this
  exact this hx

omit [T2Space P] in
/-- **CP1: positive-time left-model-sphere avoidance** (native port of reference `EqualIndexPosition.lean:1493-1496`).
The higher index-one left model sphere lies in the actual left tube (`EqualIndexStage.leftModelSphere_subset_leftTube`),
so the LOCAL whole-tube no_ball statement applies to it. -/
theorem leftSphere_avoid_of_tube_noBall {E : GradientLikeStrip fiveModel g a b crit} (F : RelativeGradientFlow E)
    {crit₁ : Finset (CappedCylinder (U:Set P))} {ε ρ δ₀ : ℝ}
    (hcrit₁ : ∀ q, q ∈ crit₁ ↔ q ∈ crit ∧ morseIndex fiveModel g q = 1) (hδ₀ : 0 < δ₀)
    (hnoball : ∀ q' hq', q' ∈ crit₁ → ∀ e, e ∈ (E.chart q' hq').χ '' E.leftTube q' hq' ε δ₀ →
      ∀ q hq, q ∈ crit₁ → g q < g q' → ∀ t, 0 ≤ t →
        F.flow t e ∉ (E.chart q hq).χ '' {z | morseNorm 5 z < ρ}) :
    ∀ p hp q hq, (E.chart p hp).k = 1 → (E.chart q hq).k = 1 → g p < g q →
      ∀ x ∈ (E.chart q hq).χ '' (E.chart q hq).leftModelSphere ε, ∀ t, 0 ≤ t →
        F.flow t x ∉ (E.chart p hp).χ '' {y | morseNorm 5 y < ρ} := by
  intro p hp q hq hkp hkq hlt x hx t ht
  have hk₁ : ∀ q hq, (E.chart q hq).k = 1 ↔ q ∈ crit₁ := fun q hq => by
    rw [hcrit₁, ← (E.chart q hq).hkidx]; exact ⟨fun h => ⟨hq, h⟩, fun h => h.2⟩
  exact hnoball q hq ((hk₁ q hq).1 hkq) x
    (image_mono (EqualIndexStage.leftModelSphere_subset_leftTube E q hq hδ₀.le) hx) p hp ((hk₁ p hp).1 hkp) hlt t ht

/-- **CP1: the reference `exists_allPairs_of_setup` output for the supplied real tube geometry**, with `r' = ρ`, for
the actual flow `F`. It is CONDITIONAL on the explicit LOCAL whole-tube no_ball statement `hnoball`. The radius data
(`r₀ = ρ / 2`, the `rm²` bounds) are explicit numeric inputs. -/
theorem allPairs_of_tube_noBall (hf : ContMDiff fiveModel 𝓘(ℝ, ℝ) ∞ g)
    {E : GradientLikeStrip fiveModel g a b crit} (F : RelativeGradientFlow E)
    {crit₁ : Finset (CappedCylinder (U:Set P))} {ε ρ δ₀ : ℝ} (hε : 0 < ε)
    (hcrit₁ : ∀ q, q ∈ crit₁ ↔ q ∈ crit ∧ morseIndex fiveModel g q = 1)
    (hgap : ∀ p ∈ crit, ∀ q ∈ crit, g p < g q → g p + 40 * ε < g q)
    (hρ : 0 < ρ) (hρε : 4 * ρ ^ 2 < ε)
    (hE2 : ∀ q hq, (E.chart q hq).r₀ = ρ / 2)
    (hE3 : ∀ q hq, q ∈ crit₁ → E.rm q hq ^ 2 = 32 * ε)
    (hE4 : ∀ q hq, q ∉ crit₁ → 24 * ε < E.rm q hq ^ 2)
    (hδ₀ : 0 < δ₀) (hρδ : (2 * ρ) ^ 4 ≤ 2 * ε * δ₀)
    (hnoball : ∀ q' hq', q' ∈ crit₁ → ∀ e, e ∈ (E.chart q' hq').χ '' E.leftTube q' hq' ε δ₀ →
      ∀ q hq, q ∈ crit₁ → g q < g q' → ∀ t, 0 ≤ t →
        F.flow t e ∉ (E.chart q hq).χ '' {z | morseNorm 5 z < ρ}) :
    0 < ρ ∧ ρ ^ 2 < ε ∧
      (∀ q hq, (E.chart q hq).r₀ < ρ ∧ 24 * ε < E.rm q hq ^ 2) ∧
      (∀ p hp q hq, (E.chart p hp).k = 1 → (E.chart q hq).k = 1 → g p < g q →
        ∀ x ∈ (E.chart p hp).χ '' {y | morseNorm 5 y < ρ}, ∀ t,
          F.flow t x ∉ (E.chart q hq).χ '' {y | morseNorm 5 y < ρ}) ∧
      (∀ p hp q hq, (E.chart p hp).k = 1 → (E.chart q hq).k = 1 → g p < g q →
        ∀ x ∈ (E.chart q hq).χ '' (E.chart q hq).leftModelSphere ε, ∀ t, 0 ≤ t →
          F.flow t x ∉ (E.chart p hp).χ '' {y | morseNorm 5 y < ρ}) := by
  refine ⟨hρ, by nlinarith, fun q hq => ⟨by rw [hE2]; linarith, ?_⟩,
    orbit_separation_of_tube_noBall hf F hε hcrit₁ hgap hρ hρε hE3 hρδ hnoball,
    leftSphere_avoid_of_tube_noBall F hcrit₁ hδ₀ hnoball⟩
  by_cases hq₁ : q ∈ crit₁
  · rw [hE3 q hq hq₁]; linarith
  · exact hE4 q hq hq₁

end Poincare4D.NativeRelativeCriticalSwap.AllPairGeometry
