import NativeArmFlowComparison

/-! Faithful native port of the reference `arm_avoids_of_tube`
(EqualIndexPosition.lean:673-812) to the original physical-boundary
`W = CappedCylinder U`, with the actual complete relative flows
`F' : RelativeGradientFlow D'` and `Ft : RelativeGradientFlow Dt`.

All geometric hypotheses are the original concrete ones: the `40 * ε`
critical-value gap, the endpoint margins, the original `smallBall` height
bounds, the local `hmid` induction hypothesis, and the actual
thick-tube disjointness for the actual flow `Ft` at the common level `c`.
The conclusion is exactly the reference positive-time avoidance of the
`q`-arm by the real trajectory of `F'` starting in the `q'` left tube.

This is a port of existing proved reference mathematics, not a new
mathematical discovery.  No global arm avoidance, all-pairs statement,
Boundaryless instance, compact-strip connectivity or exit/hitting
certificate is asserted. -/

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

/-- Exact reference `arm_avoids_of_tube` on the actual physical-boundary
`CappedCylinder U`, with explicit actual flows `F'` and `Ft`. -/
theorem arm_avoids_of_tube
    {D' Dt : GradientLikeStrip fiveModel g a b crit}
    (F' : RelativeGradientFlow D') (Ft : RelativeGradientFlow Dt)
    (hg : ContMDiff fiveModel 𝓘(ℝ, ℝ) ∞ g)
    {ε : ℝ} (hε : 0 < ε)
    {q q' : CappedCylinder (U:Set P)} (hq : q ∈ crit) (hq' : q' ∈ crit)
    (hlt : g q < g q') {c : ℝ} (hcdef : c = g q + 33 * ε) (hcab : c ∈ Icc a b)
    {δ : ℝ} {r' : ℝ} (hr'0 : 0 < r') (hr'ε : r' ^ 2 < ε) (hr'δ : r' ^ 4 ≤ 2 * ε * δ)
    (hrm'p : D'.rm q hq ^ 2 = 32 * ε)
    (hχt : ∀ q hq, (D'.chart q hq).χ = (Dt.chart q hq).χ)
    (hkt : ∀ q hq, (D'.chart q hq).k = (Dt.chart q hq).k)
    (hV't : ∀ x, g q + ε / 2 ≤ g x → D'.V x = Dt.V x)
    (hsb'' : ∀ p' hp' x, x ∈ D'.smallBall p' hp' →
      g x ∈ Icc (g p' - ε / 4) (g p' + ε / 4))
    (hfar : ∀ p' ∈ crit, p' ≠ q → g p' + 40 * ε < g q ∨ g q + 40 * ε < g p')
    (hq'ab : a + 40 * ε < g q' ∧ g q' + 40 * ε < b)
    (hqab : a + 40 * ε < g q ∧ g q + 40 * ε < b)
    (hδdisj : Disjoint
      (Ft.flow (g q + ε - c) '' ((Dt.chart q hq).χ '' Dt.rightTube q hq ε δ))
      (Ft.flow (g q' - ε - c) '' ((Dt.chart q' hq').χ '' Dt.leftTube q' hq' ε δ)))
    {x : CappedCylinder (U:Set P)}
    (hx : x ∈ (D'.chart q' hq').χ '' D'.leftTube q' hq' ε δ)
    (hfx : g x = g q' - ε)
    (hmid : ∀ p' hp', g q < g p' → g p' < g q' →
      ∀ s ∈ Icc 0 (g q' - ε - c), F'.flow s x ∉ D'.smallBall p' hp')
    {t : ℝ} (ht : 0 ≤ t) :
    F'.flow t x ∉ (D'.chart q hq).χ '' {z | morseNorm 5 z < r' / 2} := by
  intro hmem
  have hq'q : q' ≠ q := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
  have hgap' : g q + 40 * ε < g q' := by
    rcases hfar q' hq' hq'q with h | h <;> linarith
  have hcq' : c ≤ g q' - ε := by rw [hcdef]; linarith
  have hcU : ∀ p' hp', ∀ y ∈ D'.smallBall p' hp', g y ≠ c := by
    intro p' hp' y hy hyc
    have h := hsb'' p' hp' y hy
    by_cases hpp : p' = q
    · subst hpp; linarith [h.2]
    · rcases hfar p' hp' hpp with h' | h' <;> linarith [h.1, h.2]
  have harmt : (D'.chart q' hq').χ '' D'.leftTube q' hq' ε δ =
      (Dt.chart q' hq').χ '' Dt.leftTube q' hq' ε δ := by
    rw [hχt q' hq', leftTube_eq (D := Dt) hq' (hkt q' hq')]
  obtain ⟨y, hy, hyx⟩ := hmem
  have hy : morseNorm 5 y < r' / 2 := hy
  have hrm'0 : 0 < D'.rm q hq := D'.rm_pos q hq
  have hysq' : morseNorm 5 y ^ 2 < (r' / 2) ^ 2 :=
    pow_lt_pow_left₀ hy (ModelField.morseNorm_nonneg y) two_ne_zero
  have hhalf : (r' / 2) ^ 2 = r' ^ 2 / 4 := by ring
  have hysq : morseNorm 5 y ^ 2 < ε / 4 := by linarith
  have hsq := morseNorm_sq_eq_negPart_add_posPart (D'.chart q hq).hk y
  have hu0 := sq_nonneg ‖negPart (D'.chart q hq).hk y‖
  have hv0 := sq_nonneg ‖posPart (D'.chart q hq).hk y‖
  have hyrm : morseNorm 5 y < D'.rm q hq := by
    apply lt_of_pow_lt_pow_left₀ 2 hrm'0.le; rw [hrm'p]; linarith
  have hyR : morseNorm 5 y ≤ (D'.chart q hq).R := hyrm.le.trans (D'.hrm q hq).2
  have hnfy := morseNormalForm_split (D'.chart q hq).hk (g q) y
  have hv : posPart (D'.chart q hq).hk y ≠ 0 := by
    intro hv0'
    have := F'.f_flow_le_f_p_of_posPart_eq_zero hq hyrm hv0' (t := -t) (by linarith)
    rw [hyx, F'.flow_neg_flow] at this
    linarith
  obtain ⟨t₂, ht₂, hft₂, hstay, hprod⟩ := F'.exists_exit_asc hg hq hε (y := y)
    (by rw [hrm'p]; linarith [hsq, hu0, hysq]) hv
    (by rw [hnfy]; linarith [hsq, hu0, hysq])
  obtain ⟨e', he'⟩ : ∃ e' : CappedCylinder (U:Set P),
      F'.flow (-t₂) ((D'.chart q hq).χ y) = e' := ⟨_, rfl⟩
  have he'x : e' = F'.flow (t - t₂) x := by rw [← he', hyx, F'.add, sub_eq_add_neg]
  have hfe' : g e' = g q + ε := by rw [← he']; exact hft₂
  have hs₁ : 0 ≤ t - t₂ := by
    by_contra hneg
    have := F'.le_f_flow_of_nonpos hg x (t := t - t₂) (by linarith)
    rw [← he'x, hfe', hfx] at this
    linarith
  obtain ⟨y₂, hy₂, hy₂e⟩ := hstay (-t₂) (left_mem_Icc.2 (by linarith))
  rw [he'] at hy₂e
  have hy₂sq : morseNorm 5 y₂ ^ 2 ≤ 2 * ε + 2 * ‖negPart (D'.chart q hq).hk y‖ ^ 2 := hy₂
  have hy₂R : morseNorm 5 y₂ ≤ (D'.chart q hq).R := by
    have h2 : D'.rm q hq ^ 2 ≤ (D'.chart q hq).R ^ 2 :=
      pow_le_pow_left₀ hrm'0.le (D'.hrm q hq).2 2
    refine MorseNormalChart.morseNorm_le_of_sq_le (D'.chart q hq).R_pos.le ?_
    rw [hrm'p] at h2; linarith [hsq, hu0, hysq]
  have hsymm : (D'.chart q hq).χ.symm e' = y₂ := by
    rw [← hy₂e, (D'.chart q hq).χ.left_inv ((D'.chart q hq).hsrc y₂ hy₂R)]
  rw [he', hsymm] at hprod
  have he'T : e' ∈ (D'.chart q hq).χ '' D'.rightTube q hq ε δ := by
    refine ⟨y₂, ⟨?_, ?_⟩, hy₂e⟩
    · rw [← (D'.chart q hq).hnorm y₂ hy₂R, hy₂e]; exact hfe'
    · have hprod' : ‖negPart (D'.chart q hq).hk y‖ ^ 2 *
          ‖posPart (D'.chart q hq).hk y‖ ^ 2 ≤ r' ^ 4 := by
        have h1 : ‖negPart (D'.chart q hq).hk y‖ ^ 2 ≤ r' ^ 2 := by
          linarith [sq_nonneg r']
        have h2 : ‖posPart (D'.chart q hq).hk y‖ ^ 2 ≤ r' ^ 2 := by
          linarith [sq_nonneg r']
        calc _ ≤ r' ^ 2 * r' ^ 2 := mul_le_mul h1 h2 hv0 (by positivity)
          _ = r' ^ 4 := by ring
      exact le_of_mul_le_mul_left (hprod.trans (hprod'.trans hr'δ)) (by positivity)
  have hT₁ : g q + ε - c = -(32 * ε) := by rw [hcdef]; ring
  have hfe'T : g (F'.flow (g q + ε - c) e') = c := by
    have := F'.f_flow_eq_sub_of_levels hg (x := e') (T := g q + ε - c)
      (by rw [hfe']; exact ⟨by linarith [hqab.1], by linarith [hqab.2]⟩)
      (by rw [hfe', sub_sub_cancel]; exact hcab) (by
        intro y hy p' hp' hmem
        rw [hfe', sub_sub_cancel, uIcc_of_le (by linarith)] at hy
        have h := hsb'' p' hp' y hmem
        by_cases hpp : p' = q
        · subst hpp; linarith [hy.1, h.2]
        · rcases hfar p' hp' hpp with h' | h' <;> linarith [hy.1, hy.2, h.1, h.2])
      _ right_mem_uIcc
    rw [this, hfe']; ring
  have hVt : ∀ x, g q + ε / 2 < g x → Dt.V x = D'.V x := fun x hx => (hV't x hx.le).symm
  have he'Tt : F'.flow (g q + ε - c) e' = Ft.flow (g q + ε - c) e' :=
    ArmFlowComparison.flow_eq_of_agree_above_neg (D₁ := Dt) (D₂ := D') Ft F' hg hVt
      (x := e') (by rw [hfe']; linarith) (T := 32 * ε) (by positivity)
      (g q + ε - c) ⟨by rw [hT₁], by rw [hT₁]; linarith⟩
  have he'R : Ft.flow (g q + ε - c) e' ∈
      Ft.flow (g q + ε - c) '' ((Dt.chart q hq).χ '' Dt.rightTube q hq ε δ) := by
    refine ⟨e', ?_, rfl⟩
    rw [← hχt q hq, ← rightTube_eq (D := Dt) hq (hkt q hq)]
    exact he'T
  have hT₂ : 0 ≤ g q' - ε - c := by linarith
  have hxab : g x ∈ Icc a b := by
    rw [hfx]; exact ⟨by linarith [hq'ab.1], by linarith [hq'ab.2]⟩
  have hfxT : g (F'.flow (g q' - ε - c) x) = c := by
    have := F'.f_flow_eq_sub_of_avoid_uIcc hg (x := x) (T := g q' - ε - c) hxab
      (by rw [hfx]; exact ⟨by linarith [hcab.1], by linarith [hcab.2]⟩) (by
        intro s hs p' hp' hmem
        rw [uIcc_of_le hT₂] at hs
        have hlevm := hsb'' p' hp' _ hmem
        have hup : g (F'.flow s x) ≤ g x := F'.f_flow_le hg x hs.1
        have hlow : g x - s ≤ g (F'.flow s x) := F'.sub_le_f_flow hg x hs.1
        by_cases hpp : p' = q
        · subst hpp; linarith [hlevm.2, hs.2]
        · rcases hfar p' hp' hpp with h' | h'
          · linarith [hlevm.2, hs.2]
          · rcases lt_or_ge (g p') (g q') with h'' | h''
            · exact hmid p' hp' (by linarith) h'' s hs hmem
            · linarith [hlevm.1]) _ right_mem_uIcc
    rw [this, hfx]; ring
  have hxTt : F'.flow (g q' - ε - c) x = Ft.flow (g q' - ε - c) x :=
    ArmFlowComparison.flow_eq_of_agree_above_of_le (D₁ := Dt) (D₂ := D') Ft F' hg hVt
      (x := x) (T := g q' - ε - c) (by rw [hfx]; linarith)
      (g q' - ε - c) (right_mem_Icc.2 hT₂)
  have hxL : Ft.flow (g q' - ε - c) x ∈
      Ft.flow (g q' - ε - c) '' ((Dt.chart q' hq').χ '' Dt.leftTube q' hq' ε δ) := by
    refine ⟨x, ?_, rfl⟩
    rw [harmt] at hx
    exact hx
  have hcU' : ∀ y, g y = c → dfV fiveModel g D'.V y = -1 := fun y hy =>
    D'.dfV_eq_neg_one_of_level hcab hcU hy
  have heq : F'.flow (g q + ε - c) e' = F'.flow (g q' - ε - c) x := by
    rw [he'x, F'.add] at hfe'T ⊢
    rw [F'.flow_level_unique hg hcU' hfe'T hfxT]
  exact Set.disjoint_left.1 hδdisj he'R (by rw [← he'Tt, heq, hxTt]; exact hxL)

end Poincare4D.NativeRelativeCriticalSwap
