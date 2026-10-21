import Target

/-!
# CL-NATIVE-MOVE-VALUE-BANDS: actual finite value levels and q/p numeric bands

Root dispatch `e9fc45849`. Same actual `W = CappedCylinder (U : Set P)`, model `fiveModel`,
`D : GradientLikeStrip fiveModel g a b crit` with arbitrary finite `crit`. There is no `Boundaryless` and no global
self-indexing. The three suppliers prove EXACTLY root's typed propositions in `Target`
(`NextIsolationTargets.nativeValueLevelsTarget`, `nativeLoweringBandTarget`, `nativePostLoweringZeroBandTarget`).

* **Phase 1, `exists_native_value_levels`.** A faithful native port of reference
  `stable435/.../Morse/Cancellation/Setup/Isolate.lean:1915–1964` (`exists_value_levels`). The reference obtains
  `hidx` from self-indexing. Here the honest strict index-to-height `hidx` is the consumer's input. The finite
  extrema are taken over `crit.filter` by `morseIndex fiveModel g`, converted faithfully by the genuine
  `(D.chart r hr).hkidx`. If there are no critical points of index `≥ 2`, then `w₂ = b`.
* **Phase 2, `native_lowering_band`.** The numeric blocks of reference `exists_moves` (`Isolate.lean:2015–2063`)
  for q-lowering, at `a₂ = v₀+G`, `b₂ = w₂−G`, `a₃ = v₀+5G/4`, `b₃ = w₂−5G/4`, `y₂ = v₀+8G` and the native
  `c = v₀+2G`.
* **Phase 3, `native_post_lowering_zero_band`.** The numeric blocks of reference `exists_moves`
  (`Isolate.lean:2079–2117`) for p-raising after lowering, at `a₁ = a+G`, `b₁ = v₀+6G`, `a₃ = a+2G`,
  `b₃ = v₀+11G/2`, `y₁ = v₀+4G`. The model separation for `p` uses the genuine `D.hrm` (`rm ≤ R`) and
  `D.rm_pos`, not an added hypothesis.

Not done here: the restriction / same-flow constructor (DS182), and q/p composition and full isolation (Codex). Not
claimed: cancellation, Whitney/DET, a proper product, Poincaré.
-/

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.MoveValueBands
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
/-- **Phase 1: the actual finite value levels** (native port of reference `Isolate.lean:1915`,
`exists_value_levels`, with the honest `hidx` as input instead of self-indexing). -/
theorem exists_native_value_levels (D : GradientLikeStrip fiveModel g a b crit)
    (hidx : ∀ r hr s hs, (D.chart r hr).k < (D.chart s hs).k → g r < g s) {G : ℝ} (hG : 0 < G)
    (hgap : ∀ r ∈ crit, ∀ s ∈ crit, g r < g s → g r + 16 * G < g s)
    (hab : ∀ r ∈ crit, a + 16 * G < g r ∧ g r + 16 * G < b)
    {p q : CappedCylinder (U:Set P)} (hp : p ∈ crit) (hq : q ∈ crit)
    (hkp : (D.chart p hp).k = 0) (hkq : (D.chart q hq).k = 1) :
    ∃ v₀ u₁ w₂ : ℝ,
      (∀ r hr, (D.chart r hr).k=0 → g r≤v₀) ∧ a+16*G<v₀ ∧
      (∀ r hr, 1≤(D.chart r hr).k → v₀+16*G<g r) ∧
      (∀ r hr, 1≤(D.chart r hr).k → u₁≤g r) ∧ v₀+16*G<u₁ ∧ u₁≤g q ∧
      (∀ r hr, 2≤(D.chart r hr).k → w₂≤g r) ∧
      (∀ r hr, (D.chart r hr).k≤1 → g r+16*G<w₂) ∧ w₂≤b := by
  classical
  have hkidx : ∀ r hr, (D.chart r hr).k = morseIndex fiveModel g r := fun r hr =>
    (D.chart r hr).hkidx.symm
  set S₀ := crit.filter fun r => morseIndex fiveModel g r = 0 with hS₀
  have hpS₀ : p ∈ S₀ := Finset.mem_filter.2 ⟨hp, by rw [← hkidx p hp]; exact hkp⟩
  obtain ⟨r₀, hr₀S, hr₀max⟩ := Finset.exists_max_image S₀ g ⟨p, hpS₀⟩
  obtain ⟨hr₀c, hr₀k⟩ := Finset.mem_filter.1 hr₀S
  have hr₀k' : (D.chart r₀ hr₀c).k = 0 := by rw [hkidx]; exact hr₀k
  set S₁ := crit.filter fun r => 1 ≤ morseIndex fiveModel g r with hS₁
  have hqS₁ : q ∈ S₁ := Finset.mem_filter.2 ⟨hq, by rw [← hkidx q hq, hkq]⟩
  obtain ⟨s₁, hs₁S, hs₁min⟩ := Finset.exists_min_image S₁ g ⟨q, hqS₁⟩
  obtain ⟨hs₁c, hs₁k⟩ := Finset.mem_filter.1 hs₁S
  have hs₁k' : 1 ≤ (D.chart s₁ hs₁c).k := by rw [hkidx]; exact hs₁k
  have hv₀ : ∀ r hr, (D.chart r hr).k = 0 → g r ≤ g r₀ := fun r hr hk =>
    hr₀max r (Finset.mem_filter.2 ⟨hr, by rw [← hkidx r hr]; exact hk⟩)
  have hu₁ : ∀ r hr, 1 ≤ (D.chart r hr).k → g s₁ ≤ g r := fun r hr hk =>
    hs₁min r (Finset.mem_filter.2 ⟨hr, by rw [← hkidx r hr]; exact hk⟩)
  have hv₀u : ∀ r hr, 1 ≤ (D.chart r hr).k → g r₀ + 16 * G < g r := fun r hr hk =>
    hgap r₀ hr₀c r hr (hidx r₀ hr₀c r hr (by rw [hr₀k']; exact hk))
  set S₂ := crit.filter fun r => 2 ≤ morseIndex fiveModel g r with hS₂
  rcases S₂.eq_empty_or_nonempty with hemp | hne
  · refine ⟨g r₀, g s₁, b, hv₀, (hab r₀ hr₀c).1, hv₀u, hu₁, hv₀u s₁ hs₁c hs₁k', hu₁ q hq (by
      rw [hkq]), fun r hr hk => ?_, fun r hr _ => (hab r hr).2, le_rfl⟩
    exfalso
    have : r ∈ S₂ := Finset.mem_filter.2 ⟨hr, by rw [← hkidx r hr]; exact hk⟩
    rw [hemp] at this
    exact Finset.notMem_empty r this
  · obtain ⟨t₂, ht₂S, ht₂min⟩ := Finset.exists_min_image S₂ g hne
    obtain ⟨ht₂c, ht₂k⟩ := Finset.mem_filter.1 ht₂S
    have ht₂k' : 2 ≤ (D.chart t₂ ht₂c).k := by rw [hkidx]; exact ht₂k
    refine ⟨g r₀, g s₁, g t₂, hv₀, (hab r₀ hr₀c).1, hv₀u, hu₁, hv₀u s₁ hs₁c hs₁k', hu₁ q hq (by
      rw [hkq]), fun r hr hk => ?_, fun r hr hk => ?_, by linarith [(hab t₂ ht₂c).2]⟩
    · exact ht₂min r (Finset.mem_filter.2 ⟨hr, by rw [← hkidx r hr]; exact hk⟩)
    · exact hgap r hr t₂ ht₂c (hidx r hr t₂ ht₂c (by omega))

omit [T2Space P] in
/-- **Phase 2: the actual q-lowering band** (numeric blocks of reference `exists_moves`). The target's `0 < G` is
kept as an input for the exact shape; the proof gets it from `0 < ε` and `24 ε < G`. -/
theorem native_lowering_band (D : GradientLikeStrip fiveModel g a b crit) {G ε v₀ w₂ : ℝ}
    (_hG : 0 < G) (hε : 0 < ε) (hεG : 24 * ε < G) (hR : ∀ r hr, (D.chart r hr).R ^ 2 ≤ G)
    (hav₀ : a + 16 * G < v₀) (hw₂b : w₂ ≤ b)
    (hv₀ : ∀ r hr, (D.chart r hr).k = 0 → g r ≤ v₀)
    (hv₀u : ∀ r hr, 1 ≤ (D.chart r hr).k → v₀ + 16 * G < g r)
    (hw₂a : ∀ r hr, 2 ≤ (D.chart r hr).k → w₂ ≤ g r)
    (hw₂b' : ∀ r hr, (D.chart r hr).k ≤ 1 → g r + 16 * G < w₂)
    {q : CappedCylinder (U:Set P)} (hq : q ∈ crit) (hkq : (D.chart q hq).k = 1) :
    a ≤ v₀ + G ∧ w₂ - G ≤ b ∧ (v₀ + G < v₀ + 5 * G / 4 ∧ w₂ - 5 * G / 4 < w₂ - G) ∧
      (∀ r hr, g r ∈ Ioo (v₀ + G) (w₂ - G) → (D.chart r hr).k = 1) ∧
      (∀ r hr, g r ∉ Ioo (v₀ + G) (w₂ - G) →
        g r + (D.chart r hr).R ^ 2 / 2 + ε < v₀ + G ∨ w₂ - G + ε < g r - (D.chart r hr).R ^ 2 / 2) ∧
      g q ∈ Ioo (v₀ + G) (w₂ - G) ∧ (v₀ + 5 * G / 4 + ε < v₀ + 8 * G ∧ v₀ + 8 * G < g q) ∧
      g q + ε < w₂ - 5 * G / 4 ∧ v₀ + 2 * G ∈ Ioo (v₀ + G) (w₂ - G) ∧
      (∀ r ∈ crit, g r ∈ Ioo (v₀ + G) (w₂ - G) → v₀ + 2 * G < g r - ε) := by
  have hkcases : ∀ r hr, (D.chart r hr).k = 0 ∨ (D.chart r hr).k = 1 ∨ 2 ≤ (D.chart r hr).k :=
    fun r hr => by omega
  have hidx1 : ∀ r hr, g r ∈ Ioo (v₀ + G) (w₂ - G) → (D.chart r hr).k = 1 := by
    intro r hr hrI
    rcases hkcases r hr with h | h | h
    · exfalso; have := hv₀ r hr h; linarith [hrI.1]
    · exact h
    · exfalso; have := hw₂a r hr h; linarith [hrI.2]
  have hval1 : ∀ r hr, (D.chart r hr).k = 1 → g r ∈ Ioo (v₀ + G) (w₂ - G) := fun r hr hk =>
    ⟨by linarith [hv₀u r hr (by rw [hk])], by linarith [hw₂b' r hr (by rw [hk])]⟩
  have hqI := hval1 q hq hkq
  have hq1 := hv₀u q hq (by rw [hkq])
  have hq2 := hw₂b' q hq (by rw [hkq])
  refine ⟨by linarith, by linarith, ⟨by linarith, by linarith⟩, hidx1, fun r hr hrI => ?_, hqI,
    ⟨by linarith, by linarith⟩, by linarith, ⟨by linarith, by linarith⟩, fun r hr hrI => ?_⟩
  · rcases hkcases r hr with h | h | h
    · left; have := hv₀ r hr h; have := hR r hr; linarith
    · exact absurd (hval1 r hr h) hrI
    · right; have := hw₂a r hr h; have := hR r hr; linarith
  · have := hv₀u r hr (by rw [hidx1 r hr hrI]); linarith

omit [T2Space P] in
/-- **Phase 3: the actual post-lowering zero band for p-raising** (numeric blocks of reference `exists_moves`). The
model separation of `p` uses the genuine `D.hrm`. -/
theorem native_post_lowering_zero_band (D : GradientLikeStrip fiveModel g a b crit) {G v₀ : ℝ}
    (hG : 0 < G) (hv₀b : v₀ + 16 * G < b) (hR : ∀ r hr, (D.chart r hr).R ^ 2 ≤ G)
    (hlo : ∀ r hr, (D.chart r hr).k = 0 → a + 16 * G < g r ∧ g r ≤ v₀)
    (hhi : ∀ r hr, 1 ≤ (D.chart r hr).k → v₀ + 8 * G ≤ g r)
    {p : CappedCylinder (U:Set P)} (hp : p ∈ crit) (hkp : (D.chart p hp).k = 0) :
    a ≤ a + G ∧ v₀ + 6 * G ≤ b ∧ (a + G < a + 2 * G ∧ v₀ + 11 * G / 2 < v₀ + 6 * G) ∧
      (∀ r hr, g r ∈ Ioo (a + G) (v₀ + 6 * G) → (D.chart r hr).k = 0) ∧
      (∀ r hr, g r ∉ Ioo (a + G) (v₀ + 6 * G) →
        g r + (D.chart r hr).R ^ 2 / 2 < a + G ∨ v₀ + 6 * G < g r - (D.chart r hr).R ^ 2 / 2) ∧
      g p ∈ Ioo (a + G) (v₀ + 6 * G) ∧ g p < v₀ + 4 * G ∧
      (a + 2 * G < g p - D.rm p hp ^ 2 / 2 ∧ v₀ + 4 * G + D.rm p hp ^ 2 / 2 < v₀ + 11 * G / 2) := by
  have hp0 := hlo p hp hkp
  have hrm : D.rm p hp ^ 2 ≤ G :=
    (pow_le_pow_left₀ (D.rm_pos p hp).le (D.hrm p hp).2 2).trans (hR p hp)
  refine ⟨by linarith, by linarith, ⟨by linarith, by linarith⟩, fun r hr hrI => ?_,
    fun r hr hrI => ?_, ⟨by linarith [hp0.1], by linarith [hp0.2]⟩, by linarith [hp0.2],
    ⟨by linarith [hp0.1], by linarith⟩⟩
  · rcases Nat.eq_zero_or_pos (D.chart r hr).k with h | h
    · exact h
    · exfalso; have := hhi r hr h; linarith [hrI.2]
  · rcases Nat.eq_zero_or_pos (D.chart r hr).k with h | h
    · exfalso
      have := hlo r hr h
      exact hrI ⟨by linarith [this.1], by linarith [this.2]⟩
    · right; have := hhi r hr h; have := hR r hr; linarith

/-! ## Exact-target checks: root's typed propositions, proved. -/

omit [T2Space P] in
/-- Phase 1 proves EXACTLY `NextIsolationTargets.nativeValueLevelsTarget`. -/
theorem nativeValueLevelsTarget_holds :
    NextIsolationTargets.nativeValueLevelsTarget (P := P) (U := U) (g := g) (a := a) (b := b)
      (crit := crit) := by
  unfold NextIsolationTargets.nativeValueLevelsTarget
  intro D hidx G hG hgap hab p q hp hq hkp hkq
  exact exists_native_value_levels D hidx hG hgap hab hp hq hkp hkq

omit [T2Space P] in
/-- Phase 2 proves EXACTLY `NextIsolationTargets.nativeLoweringBandTarget`. -/
theorem nativeLoweringBandTarget_holds :
    NextIsolationTargets.nativeLoweringBandTarget (P := P) (U := U) (g := g) (a := a) (b := b)
      (crit := crit) := by
  unfold NextIsolationTargets.nativeLoweringBandTarget
  intro D G ε v₀ w₂ hG hε hεG hR hav₀ hw₂b hv₀ hv₀u hw₂a hw₂b' q hq hkq
  exact native_lowering_band D hG hε hεG hR hav₀ hw₂b hv₀ hv₀u hw₂a hw₂b' hq hkq

omit [T2Space P] in
/-- Phase 3 proves EXACTLY `NextIsolationTargets.nativePostLoweringZeroBandTarget`. -/
theorem nativePostLoweringZeroBandTarget_holds :
    NextIsolationTargets.nativePostLoweringZeroBandTarget (P := P) (U := U) (g := g) (a := a) (b := b)
      (crit := crit) := by
  unfold NextIsolationTargets.nativePostLoweringZeroBandTarget
  intro D G v₀ hG hv₀b hR hlo hhi p hp hkp
  exact native_post_lowering_zero_band D hG hv₀b hR hlo hhi hp hkp

end Poincare4D.NativeRelativeCriticalSwap.MoveValueBands
