import NativeQChartZTarget

/-!
# DS187 — actual q-chart transport of the actual native transverse field

This module proves the literal open specification
`NativeQChartZTargets.nativeQChartZTarget` from the frozen actual native
transverse-field producer and the raw DS184 numeric data.

The proof is organized along the three checkpoints of the dispatch:

* CP1: the whole actual `F.flow` segment `s ∈ uIcc 0 (g x - c₂)` stays in the
  actual `q`-chart `rm` ball;
* CP2: the actual `nativeTransverseZeta` is a positive multiple of `posPart`
  of the actual chart coordinate;
* CP3: the literal chart inverse derivative of the actual
  `nativeTransverseField` is the explicit `recombine` expression with the
  reference kappa.

No intermediate `hstay`/transport hypothesis is used: flow-segment
containment is derived below from the raw radius and level data.
-/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeQChartZTargets
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open NativeTransverseFieldTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}

private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {crit : Finset (CappedCylinder (U:Set P))}
  {D : GradientLikeStrip fiveModel g a b crit} (F : RelativeGradientFlow D)
  {q : CappedCylinder (U:Set P)} (hq : q ∈ crit)

/-- The actual `q`-chart `rm` ball, the CP1 target set. -/
def qChartBall (D : GradientLikeStrip fiveModel g a b crit) (q : CappedCylinder (U:Set P))
    (hq : q ∈ crit) : Set (CappedCylinder (U:Set P)) :=
  (D.chart q hq).χ '' {z | morseNorm 5 z < D.rm q hq}

/-! ## CP1: whole actual flow segment in the actual `q`-chart `rm` ball

This is the native port of the reference two-sign flow containment
(`CancelField.flow_mem_qBall_of_nonneg/pos`, reference lines 407-548). The
closed model ball of squared radius `norm² + 2|t|` is a genuine flow-invariant
set; the proof uses the actual chart ODE, the actual `g`-monotonicity, and
compact closed balls at the `rm` scale. -/

/-- Positive-time closed-ball confinement for the actual native flow. -/
theorem flow_mem_qChartBall_of_nonneg
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    {y : Fin 5 → ℝ} (hy : morseNorm 5 y < D.rm q hq) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : morseNorm 5 y ^ 2 + 2 * t < D.rm q hq ^ 2) :
    ∀ s ∈ Icc 0 t, F.flow s ((D.chart q hq).χ y) ∈
      (D.chart q hq).χ '' {z | morseNorm 5 z ^ 2 ≤ morseNorm 5 y ^ 2 + 2 * t} := by
  set x := (D.chart q hq).χ y with hx
  set B := morseNorm 5 y ^ 2 + 2 * t with hB
  set S : Set (Fin 5 → ℝ) := {z | morseNorm 5 z ^ 2 ≤ B} with hS
  have hrm := D.rm_pos q hq
  have hR := (D.hrm q hq).2
  have hSsub : S ⊆ {z | morseNorm 5 z < D.rm q hq} := fun z hz =>
    (pow_lt_pow_iff_left₀ (ModelField.morseNorm_nonneg z) hrm.le two_ne_zero).1
      (lt_of_le_of_lt hz ht)
  have hSK : IsCompact ((D.chart q hq).χ '' S) :=
    (D.chart q hq).isCompact_image_of_subset
      ((isCompact_morseNorm_le (Real.sqrt B)).of_isClosed_subset
        (isClosed_le (continuous_morseNorm.pow 2) continuous_const)
        fun z hz => Real.le_sqrt_of_sq_le hz)
      (D.rm_lt_R' q hq) fun z hz => show morseNorm 5 z ≤ D.rm q hq from (hSsub hz).le
  have hQc : IsClosed {s : ℝ | F.flow s x ∈ (D.chart q hq).χ '' S} :=
    hSK.isClosed.preimage (F.continuous_flow_curve x)
  have hyR : morseNorm 5 y ≤ (D.chart q hq).R := hy.le.trans hR
  have hfx : g x = g q + (1 / 2) * (‖posPart (D.chart q hq).hk y‖ ^ 2 -
      ‖negPart (D.chart q hq).hk y‖ ^ 2) := by
    rw [hx, (D.chart q hq).hnorm y hyR, morseNormalForm_split]
  refine Icc_subset_of_isClosed_of_step hQc ?_ ?_
  · change F.flow 0 x ∈ (D.chart q hq).χ '' S
    rw [F.flow_zero]
    exact ⟨y, by change morseNorm 5 y ^ 2 ≤ B; linarith, rfl⟩
  · intro s hs hIcc
    have hsO : F.flow s x ∈ (D.chart q hq).χ '' {z | morseNorm 5 z < D.rm q hq} :=
      image_mono hSsub (hIcc (right_mem_Icc.2 hs.1))
    obtain ⟨δ, hδpos, hδO⟩ := F.exists_Icc_flow_mem_open (D.isOpen_modelBall q hq) hsO
    refine mem_nhdsGT_iff_exists_Ioc_subset.2 ⟨min (s + δ) t,
      lt_min (by linarith) hs.2, fun s' hs' => ?_⟩
    have hs'δ : s' ≤ s + δ := hs'.2.trans (min_le_left _ _)
    have hs't : s' ≤ t := hs'.2.trans (min_le_right _ _)
    change F.flow s' x ∈ (D.chart q hq).χ '' S
    have hODE : ∀ u ∈ Icc 0 s', F.flow u x ∈
        (D.chart q hq).χ '' {z | morseNorm 5 z < D.rm q hq} := by
      intro u hu
      rcases le_or_gt u s with hus | hus
      · exact image_mono hSsub (hIcc ⟨hu.1, hus⟩)
      · exact hδO u ⟨by linarith [hus], hu.2.trans hs'δ⟩
    have hγ := F.hasDerivAt_symm_flow_Icc hq hODE
    have hss' : 0 ≤ s' := hs.1.trans hs'.1.le
    have hγ0 : (D.chart q hq).χ.symm (F.flow 0 x) = y := by
      rw [F.flow_zero, hx, (D.chart q hq).χ.left_inv ((D.chart q hq).hsrc y hyR)]
    have hanti : ‖posPart (D.chart q hq).hk ((D.chart q hq).χ.symm (F.flow s' x))‖ ^ 2 ≤
        ‖posPart (D.chart q hq).hk ((D.chart q hq).χ.symm (F.flow 0 x))‖ ^ 2 :=
      ModelField.normSq_posPart_antitoneOn (D.chart q hq).hk (D.chart q hq).hr₀ hγ
        (left_mem_Icc.2 hss') (right_mem_Icc.2 hss') hss'
    rw [hγ0] at hanti
    have hmem' : F.flow s' x ∈ (D.chart q hq).χ '' Metric.ball 0 (D.chart q hq).R' :=
      D.modelBall_subset_image_ball q hq (hODE s' (right_mem_Icc.2 hss'))
    have hlev : g (F.flow s' x) = g q + (1 / 2) *
        (‖posPart (D.chart q hq).hk ((D.chart q hq).χ.symm (F.flow s' x))‖ ^ 2 -
          ‖negPart (D.chart q hq).hk ((D.chart q hq).χ.symm (F.flow s' x))‖ ^ 2) := by
      rw [(D.chart q hq).f_eq_nf_symm
        (D.modelBall_subset_image_le q hq (hODE s' (right_mem_Icc.2 hss'))),
        morseNormalForm_split]
    have hf1 := F.sub_le_f_flow hg x hss'
    refine (D.chart q hq).mem_image_of_symm_mem hmem' ?_
    change morseNorm 5 ((D.chart q hq).χ.symm (F.flow s' x)) ^ 2 ≤ B
    rw [morseNorm_sq_eq_negPart_add_posPart (D.chart q hq).hk]
    have h2 := morseNorm_sq_eq_negPart_add_posPart (D.chart q hq).hk y
    nlinarith

/-- Negative-time closed-ball confinement for the actual native flow. -/
theorem flow_mem_qChartBall_of_nonpos
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    {y : Fin 5 → ℝ} (hy : morseNorm 5 y < D.rm q hq) {t : ℝ}
    (ht0 : t ≤ 0) (ht : morseNorm 5 y ^ 2 - 2 * t < D.rm q hq ^ 2) :
    ∀ s ∈ Icc t 0, F.flow s ((D.chart q hq).χ y) ∈
      (D.chart q hq).χ '' {z | morseNorm 5 z ^ 2 ≤ morseNorm 5 y ^ 2 - 2 * t} := by
  set x := (D.chart q hq).χ y with hx
  set B := morseNorm 5 y ^ 2 - 2 * t with hB
  set S : Set (Fin 5 → ℝ) := {z | morseNorm 5 z ^ 2 ≤ B} with hS
  have hrm := D.rm_pos q hq
  have hR := (D.hrm q hq).2
  have hSsub : S ⊆ {z | morseNorm 5 z < D.rm q hq} := fun z hz =>
    (pow_lt_pow_iff_left₀ (ModelField.morseNorm_nonneg z) hrm.le two_ne_zero).1
      (lt_of_le_of_lt hz ht)
  have hSK : IsCompact ((D.chart q hq).χ '' S) :=
    (D.chart q hq).isCompact_image_of_subset
      ((isCompact_morseNorm_le (Real.sqrt B)).of_isClosed_subset
        (isClosed_le (continuous_morseNorm.pow 2) continuous_const)
        fun z hz => Real.le_sqrt_of_sq_le hz)
      (D.rm_lt_R' q hq) fun z hz => show morseNorm 5 z ≤ D.rm q hq from (hSsub hz).le
  have hQc : IsClosed {s : ℝ | F.flow s x ∈ (D.chart q hq).χ '' S} :=
    hSK.isClosed.preimage (F.continuous_flow_curve x)
  have hyR : morseNorm 5 y ≤ (D.chart q hq).R := hy.le.trans hR
  have hfx : g x = g q + (1 / 2) * (‖posPart (D.chart q hq).hk y‖ ^ 2 -
      ‖negPart (D.chart q hq).hk y‖ ^ 2) := by
    rw [hx, (D.chart q hq).hnorm y hyR, morseNormalForm_split]
  have hmain := Icc_neg_subset_of_isClosed_of_step hQc (T := -t) ?_ ?_
  · rwa [neg_neg] at hmain
  · change F.flow 0 x ∈ (D.chart q hq).χ '' S
    rw [F.flow_zero]
    exact ⟨y, by change morseNorm 5 y ^ 2 ≤ B; linarith, rfl⟩
  · intro s hs hIcc
    have hsO : F.flow s x ∈ (D.chart q hq).χ '' {z | morseNorm 5 z < D.rm q hq} :=
      image_mono hSsub (hIcc (left_mem_Icc.2 hs.2))
    obtain ⟨δ, hδpos, hδO⟩ := F.exists_Icc_flow_mem_open (D.isOpen_modelBall q hq) hsO
    have hts : t < s := by have := hs.1; rwa [neg_neg] at this
    refine mem_nhdsLT_iff_exists_Ico_subset.2 ⟨max (s - δ) t,
      max_lt (by linarith) hts, fun s' hs' => ?_⟩
    have hs'δ : s - δ ≤ s' := (le_max_left _ _).trans hs'.1
    have hs't : t ≤ s' := (le_max_right _ _).trans hs'.1
    change F.flow s' x ∈ (D.chart q hq).χ '' S
    have hODE : ∀ u ∈ Icc s' 0, F.flow u x ∈
        (D.chart q hq).χ '' {z | morseNorm 5 z < D.rm q hq} := by
      intro u hu
      rcases le_or_gt s u with hus | hus
      · exact image_mono hSsub (hIcc ⟨hus, hu.2⟩)
      · exact hδO u ⟨hs'δ.trans hu.1, by linarith [hus]⟩
    have hγ := F.hasDerivAt_symm_flow_Icc hq hODE
    have hss' : s' ≤ 0 := hs'.2.le.trans hs.2
    have hγ0 : (D.chart q hq).χ.symm (F.flow 0 x) = y := by
      rw [F.flow_zero, hx, (D.chart q hq).χ.left_inv ((D.chart q hq).hsrc y hyR)]
    have hmono : ‖negPart (D.chart q hq).hk ((D.chart q hq).χ.symm (F.flow s' x))‖ ^ 2 ≤
        ‖negPart (D.chart q hq).hk ((D.chart q hq).χ.symm (F.flow 0 x))‖ ^ 2 :=
      ModelField.normSq_negPart_monotoneOn (D.chart q hq).hk (D.chart q hq).hr₀ hγ
        (left_mem_Icc.2 hss') (right_mem_Icc.2 hss') hss'
    rw [hγ0] at hmono
    have hmem' : F.flow s' x ∈ (D.chart q hq).χ '' Metric.ball 0 (D.chart q hq).R' :=
      D.modelBall_subset_image_ball q hq (hODE s' (left_mem_Icc.2 hss'))
    have hlev : g (F.flow s' x) = g q + (1 / 2) *
        (‖posPart (D.chart q hq).hk ((D.chart q hq).χ.symm (F.flow s' x))‖ ^ 2 -
          ‖negPart (D.chart q hq).hk ((D.chart q hq).χ.symm (F.flow s' x))‖ ^ 2) := by
      rw [(D.chart q hq).f_eq_nf_symm
        (D.modelBall_subset_image_le q hq (hODE s' (left_mem_Icc.2 hss'))),
        morseNormalForm_split]
    have hf1 := F.f_flow_le_sub_of_nonpos hg x hss'
    refine (D.chart q hq).mem_image_of_symm_mem hmem' ?_
    change morseNorm 5 ((D.chart q hq).χ.symm (F.flow s' x)) ^ 2 ≤ B
    rw [morseNorm_sq_eq_negPart_add_posPart (D.chart q hq).hk]
    have h2 := morseNorm_sq_eq_negPart_add_posPart (D.chart q hq).hk y
    nlinarith

/-- Both time signs at once: the whole closed segment lies in the strict `rm`
ball, from the single raw squared-radius bound. -/
theorem flow_mem_qChartBall_of_sq_lt
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    {y : Fin 5 → ℝ} (hy : morseNorm 5 y < D.rm q hq) {t : ℝ}
    (ht : morseNorm 5 y ^ 2 + 2 * |t| < D.rm q hq ^ 2) :
    ∀ s ∈ uIcc 0 t, F.flow s ((D.chart q hq).χ y) ∈ qChartBall D q hq := by
  intro s hs
  rcases le_or_gt 0 t with ht0 | ht0
  · rw [abs_of_nonneg ht0] at ht
    rw [uIcc_of_le ht0] at hs
    exact image_mono (fun z hz => (pow_lt_pow_iff_left₀ (ModelField.morseNorm_nonneg z)
      (D.rm_pos q hq).le two_ne_zero).1 (lt_of_le_of_lt hz ht))
      (flow_mem_qChartBall_of_nonneg (F := F) (hq := hq) hg hy ht0 ht s hs)
  · rw [abs_of_neg ht0] at ht
    rw [uIcc_of_ge ht0.le] at hs
    have ht' : morseNorm 5 y ^ 2 - 2 * t < D.rm q hq ^ 2 := by linarith
    exact image_mono (fun z hz => (pow_lt_pow_iff_left₀ (ModelField.morseNorm_nonneg z)
      (D.rm_pos q hq).le two_ne_zero).1 (lt_of_le_of_lt hz ht'))
      (flow_mem_qChartBall_of_nonpos (F := F) (hq := hq) hg hy ht0.le ht' s hs)

/-! ## CP1 for the literal raw DS187 data

`norm² < 3ε`, the actual band membership, and the literal reference scales give
`|g x − c₂| < 3ε/2`; hence `norm² + 2|t| < 6ε < rm²`, and the closed-ball
confinement above gives the whole actual flow segment. -/

/-- CP1 from the raw radius/level data and the literal `ε₁`, `ν`, `c₁`, `c₂`,
`η` formulas. -/
theorem flow_segment_mem_qChartBall_of_raw
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    {p : CappedCylinder (U:Set P)}
    {ε ε₁ ν c₁ c₂ η : ℝ} (hε : 0 < ε)
    (hrm : 8 * ε < D.rm q hq ^ 2)
    (hε₁ : ε / 2 < ε₁) (hν₁ : ε / 2 < ν) (hη : η < ε / 2)
    (hc₁ : c₁ = g p + ε₁) (hc₂ : c₂ = g q - ν)
    (hlt : g p + 2 * ε < g q)
    {y : Fin 5 → ℝ} (hy : morseNorm 5 y ^ 2 < 3 * ε)
    (hband : g ((D.chart q hq).χ y) ∈ Ioo (c₁ - η) (c₂ + η)) :
    ∀ s ∈ uIcc 0 (g ((D.chart q hq).χ y) - c₂),
      F.flow s ((D.chart q hq).χ y) ∈ qChartBall D q hq := by
  have hyrm : morseNorm 5 y < D.rm q hq := by
    apply lt_of_pow_lt_pow_left₀ 2 (D.rm_pos q hq).le
    nlinarith
  have hyR : morseNorm 5 y ≤ (D.chart q hq).R := hyrm.le.trans (D.hrm q hq).2
  have hnf : g ((D.chart q hq).χ y) = g q + (1 / 2) *
      (‖posPart (D.chart q hq).hk y‖ ^ 2 - ‖negPart (D.chart q hq).hk y‖ ^ 2) := by
    rw [(D.chart q hq).hnorm y hyR, morseNormalForm_split]
  have hb : |g ((D.chart q hq).χ y) - c₂| < 3 * ε / 2 := by
    rw [abs_lt]
    constructor
    · rw [hnf, hc₂]
      have hsq := morseNorm_sq_eq_negPart_add_posPart (D.chart q hq).hk y
      nlinarith [hsq, hy, sq_nonneg (‖posPart (D.chart q hq).hk y‖), hν₁]
    · rw [hnf] at hband
      rw [hc₂] at hband ⊢
      nlinarith [hband.2, hη, hε]
  have hB : morseNorm 5 y ^ 2 + 2 * |g ((D.chart q hq).χ y) - c₂| < D.rm q hq ^ 2 := by
    nlinarith
  exact flow_mem_qChartBall_of_sq_lt (F := F) (hq := hq) hg hyrm hB
