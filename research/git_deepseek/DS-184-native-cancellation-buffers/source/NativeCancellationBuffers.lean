import DS184CancellationBufferTarget

/-!
# DS-184: actual native cancellation buffers

This file ports the quantitative cancellation setup of
`Cancellation/Setup/CancelSetup.lean` (the block containing `ε₁`, `ε₂`, `c₁`,
`c₂`, `η`, `ρa`, `ρb`, `ua`, `ub`, `m` through `exists_η₀`) to the actual
native two-critical strip and its actual complete relative gradient flow.

The reusable output is the record `NativeCancellationBuffers`: the explicit
numeric scales together with the closed-model-ball avoidance on the whole
tube, the containment of that whole tube in `F.regularFlowDomain c₂`, and a
common positive margin `η₀` keeping both closed chart model balls inside
`(a + η₀, b - η₀)`.

No desired flow-domain input, boundaryless assumption, cancellation input, or
product input is used.
-/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.CancellationBufferTargets
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- Chart height bound obtained from the actual Morse normal form.  This is
the native form of `abs_f_sub_le_of_mem_closedSmallBall`: on a closed model
ball of radius `ρ ≤ R`, the value of `g` is within `ρ²/2` of the critical
value. -/
private theorem chart_level_of_model_bound
    {p q : CappedCylinder (U:Set P)}
    {D : GradientLikeStrip fiveModel g a b ({p, q} : Finset (CappedCylinder (U:Set P)))}
    {r : CappedCylinder (U:Set P)}
    {hr : r ∈ ({p, q} : Finset (CappedCylinder (U:Set P)))} {ρ : ℝ}
    (hρR : ρ ≤ (D.chart r hr).R) {y : Fin 5 → ℝ}
    (hy : morseNorm 5 y ≤ ρ) :
    g ((D.chart r hr).χ y) ∈ Icc (g r - ρ ^ 2 / 2) (g r + ρ ^ 2 / 2) := by
  rw [(D.chart r hr).hnorm y (hy.trans hρR), morseNormalForm_split]
  have hsq := morseNorm_sq_eq_negPart_add_posPart (D.chart r hr).hk y
  have hysq := pow_le_pow_left₀ (ModelField.morseNorm_nonneg y) hy 2
  constructor <;> linarith [sq_nonneg ‖negPart (D.chart r hr).hk y‖,
    sq_nonneg ‖posPart (D.chart r hr).hk y‖]

/-- The reusable native cancellation-buffer record.  Its fields are exactly
the quantitative and geometric outputs needed by a later cancellation field:
the explicit reference scales, closed-model-ball avoidance on the whole tube,
regular-flow-domain containment of that tube, and the common `η₀` margin. -/
structure NativeCancellationBuffers
    {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b ({p,q} : Finset (CappedCylinder (U:Set P))))
    (F : RelativeGradientFlow D)
    (hf : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    (hp : p ∈ ({p,q} : Finset (CappedCylinder (U:Set P))))
    (hq : q ∈ ({p,q} : Finset (CappedCylinder (U:Set P))))
    {ε : ℝ}
    (rp rq ε₁ ε₂ c₁ c₂ η ρa ρb ua ub m : ℝ) : Prop where
  eps_left : rp ^ 2 / 2 < ε₁ ∧ ε₁ < ε ∧ 0 < ε₁
  eps_right : rq ^ 2 / 2 < ε₂ ∧ ε₂ < ε ∧ 0 < ε₂
  c_lt : c₁ < c₂
  eta_pos : 0 < η
  eta_left : η < ε₁ - rp ^ 2 / 2
  eta_right : η < ε₂ - rq ^ 2 / 2
  level_left : g p + rp ^ 2 / 2 < c₁ - η
  level_right : c₂ + η < g q - rq ^ 2 / 2
  strip_left : a < c₁ - η
  strip_right : c₂ + η < b
  rho_bounds : rp < ρa ∧ ρa < ρb ∧ ρb < Real.sqrt (2 * ε₁) ∧
    ρb < D.rm p hp / 2 ∧ 0 < ρa
  u_bounds : rq < ua ∧ ua < ub ∧ ub < Real.sqrt (2 * ε₂) ∧
    ub < D.rm q hq / 2 ∧ 0 < ua
  m_bounds : 2 / rp < m ∧ 2 / rq < m ∧ 0 < m
  theta_left : ∀ y : Fin 5 → ℝ, rp / 2 ≤ morseNorm 5 y →
    ModelField.theta rp y * morseNorm 5 y < m
  theta_right : ∀ y : Fin 5 → ℝ, rq / 2 ≤ morseNorm 5 y →
    ModelField.theta rq y * morseNorm 5 y < m
  avoid_closed_ball : ∀ y, g y ∈ Icc (c₁ - η) (c₂ + η) → ∀ r hr,
    y ∉ (D.chart r hr).χ '' {z | morseNorm 5 z ≤ (D.chart r hr).r₀}
  tube_flow_domain : {x | g x ∈ Icc (c₁ - η) (c₂ + η)} ⊆ F.regularFlowDomain c₂
  margin : ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ r hr,
    ∀ x ∈ (D.chart r hr).χ '' {z | morseNorm 5 z ≤ (D.chart r hr).R},
      a + η₀ < g x ∧ g x < b - η₀

/-- The concrete producer: from the actual two-critical strip data, the actual
complete flow, and the literal hypotheses `r₀² < 2ε`, `8ε < rm²`, and
`g p + 2ε < g q`, construct all buffers with the exact reference formulas. -/
theorem nativeCancellationBuffers
    {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b ({p,q} : Finset (CappedCylinder (U:Set P))))
    (F : RelativeGradientFlow D) (hf : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    (hp : p ∈ ({p,q} : Finset (CappedCylinder (U:Set P))))
    (hq : q ∈ ({p,q} : Finset (CappedCylinder (U:Set P)))) {ε : ℝ}
    (hε : 0 < ε)
    (hchart : ∀ r hr, (D.chart r hr).r₀ ^ 2 < 2 * ε ∧ 8 * ε < D.rm r hr ^ 2)
    (hlt : g p + 2 * ε < g q) :
    let rp := (D.chart p hp).r₀
    let rq := (D.chart q hq).r₀
    let ε₁ := (rp ^ 2 / 2 + ε) / 2
    let ε₂ := (rq ^ 2 / 2 + ε) / 2
    let c₁ := g p + ε₁
    let c₂ := g q - ε₂
    let η := min (ε₁ - rp ^ 2 / 2) (ε₂ - rq ^ 2 / 2) / 2
    let ρa := (2 * rp + Real.sqrt (2 * ε₁)) / 3
    let ρb := (rp + 2 * Real.sqrt (2 * ε₁)) / 3
    let ua := (2 * rq + Real.sqrt (2 * ε₂)) / 3
    let ub := (rq + 2 * Real.sqrt (2 * ε₂)) / 3
    let m := 2 / rp + 2 / rq + 1
    NativeCancellationBuffers (ε := ε) D F hf hp hq rp rq ε₁ ε₂ c₁ c₂ η ρa ρb ua ub m := by
  dsimp only
  let rp := (D.chart p hp).r₀
  let rq := (D.chart q hq).r₀
  let ε₁ := (rp ^ 2 / 2 + ε) / 2
  let ε₂ := (rq ^ 2 / 2 + ε) / 2
  let c₁ := g p + ε₁
  let c₂ := g q - ε₂
  let η := min (ε₁ - rp ^ 2 / 2) (ε₂ - rq ^ 2 / 2) / 2
  let ρa := (2 * rp + Real.sqrt (2 * ε₁)) / 3
  let ρb := (rp + 2 * Real.sqrt (2 * ε₁)) / 3
  let ua := (2 * rq + Real.sqrt (2 * ε₂)) / 3
  let ub := (rq + 2 * Real.sqrt (2 * ε₂)) / 3
  let m := 2 / rp + 2 / rq + 1
  change NativeCancellationBuffers (ε := ε) D F hf hp hq rp rq ε₁ ε₂ c₁ c₂ η ρa ρb ua ub m
  have hrp : 0 < rp := (D.chart p hp).hr₀
  have hrq : 0 < rq := (D.chart q hq).hr₀
  have hr0p : rp ^ 2 < 2 * ε := (hchart p hp).1
  have hr0q : rq ^ 2 < 2 * ε := (hchart q hq).1
  have hrmp : 8 * ε < (D.rm p hp) ^ 2 := (hchart p hp).2
  have hrmq : 8 * ε < (D.rm q hq) ^ 2 := (hchart q hq).2
  have hε₁lo : rp ^ 2 / 2 < ε₁ := by
    change rp ^ 2 / 2 < (rp ^ 2 / 2 + ε) / 2
    linarith
  have hε₁lt : ε₁ < ε := by
    change (rp ^ 2 / 2 + ε) / 2 < ε
    linarith
  have hε₁pos : 0 < ε₁ := by linarith [sq_nonneg rp]
  have hε₂lo : rq ^ 2 / 2 < ε₂ := by
    change rq ^ 2 / 2 < (rq ^ 2 / 2 + ε) / 2
    linarith
  have hε₂lt : ε₂ < ε := by
    change (rq ^ 2 / 2 + ε) / 2 < ε
    linarith
  have hε₂pos : 0 < ε₂ := by linarith [sq_nonneg rq]
  have hc : c₁ < c₂ := by
    change g p + ε₁ < g q - ε₂
    linarith
  have heta_pos : 0 < η := by
    change 0 < min (ε₁ - rp ^ 2 / 2) (ε₂ - rq ^ 2 / 2) / 2
    exact half_pos (lt_min (by linarith) (by linarith))
  have heta_left : η < ε₁ - rp ^ 2 / 2 := by
    change min (ε₁ - rp ^ 2 / 2) (ε₂ - rq ^ 2 / 2) / 2 < ε₁ - rp ^ 2 / 2
    have h := min_le_left (ε₁ - rp ^ 2 / 2) (ε₂ - rq ^ 2 / 2)
    have h' : 0 < min (ε₁ - rp ^ 2 / 2) (ε₂ - rq ^ 2 / 2) :=
      lt_min (by linarith) (by linarith)
    linarith
  have heta_right : η < ε₂ - rq ^ 2 / 2 := by
    change min (ε₁ - rp ^ 2 / 2) (ε₂ - rq ^ 2 / 2) / 2 < ε₂ - rq ^ 2 / 2
    have h := min_le_right (ε₁ - rp ^ 2 / 2) (ε₂ - rq ^ 2 / 2)
    have h' : 0 < min (ε₁ - rp ^ 2 / 2) (ε₂ - rq ^ 2 / 2) :=
      lt_min (by linarith) (by linarith)
    linarith
  have hlevel_left : g p + rp ^ 2 / 2 < c₁ - η := by
    change g p + rp ^ 2 / 2 < g p + ε₁ - η
    linarith
  have hlevel_right : c₂ + η < g q - rq ^ 2 / 2 := by
    change g q - ε₂ + η < g q - rq ^ 2 / 2
    linarith
  have hstrip_left : a < c₁ - η := by
    have h0 : g p ≤ g p + rp ^ 2 / 2 := by nlinarith [sq_nonneg rp]
    exact (D.f_mem_Ioo p hp).1.trans_le (h0.trans hlevel_left.le)
  have hstrip_right : c₂ + η < b := by
    have h0 : g q - rq ^ 2 / 2 ≤ g q := by nlinarith [sq_nonneg rq]
    exact (hlevel_right.trans_le h0).trans (D.f_mem_Ioo q hq).2
  have hsqrtp : rp < Real.sqrt (2 * ε₁) := by
    rw [Real.lt_sqrt hrp.le]
    linarith
  have hsqrtq : rq < Real.sqrt (2 * ε₂) := by
    rw [Real.lt_sqrt hrq.le]
    linarith
  have hsqrtε₁ : Real.sqrt (2 * ε₁) < Real.sqrt (2 * ε) :=
    Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have hsqrtε₂ : Real.sqrt (2 * ε₂) < Real.sqrt (2 * ε) :=
    Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have hsqrt_rmp : Real.sqrt (2 * ε) < D.rm p hp / 2 := by
    rw [Real.sqrt_lt' (by linarith [D.rm_pos p hp])]
    nlinarith
  have hsqrt_rmq : Real.sqrt (2 * ε) < D.rm q hq / 2 := by
    rw [Real.sqrt_lt' (by linarith [D.rm_pos q hq])]
    nlinarith
  have hρa : rp < ρa := by
    change rp < (2 * rp + Real.sqrt (2 * ε₁)) / 3
    linarith
  have hρab : ρa < ρb := by
    change (2 * rp + Real.sqrt (2 * ε₁)) / 3 <
      (rp + 2 * Real.sqrt (2 * ε₁)) / 3
    linarith
  have hρb : ρb < Real.sqrt (2 * ε₁) := by
    change (rp + 2 * Real.sqrt (2 * ε₁)) / 3 < Real.sqrt (2 * ε₁)
    linarith
  have hρbrm : ρb < D.rm p hp / 2 := by
    change (rp + 2 * Real.sqrt (2 * ε₁)) / 3 < D.rm p hp / 2
    linarith
  have hρapos : 0 < ρa := hrp.trans hρa
  have hua : rq < ua := by
    change rq < (2 * rq + Real.sqrt (2 * ε₂)) / 3
    linarith
  have huab : ua < ub := by
    change (2 * rq + Real.sqrt (2 * ε₂)) / 3 <
      (rq + 2 * Real.sqrt (2 * ε₂)) / 3
    linarith
  have hub : ub < Real.sqrt (2 * ε₂) := by
    change (rq + 2 * Real.sqrt (2 * ε₂)) / 3 < Real.sqrt (2 * ε₂)
    linarith
  have hubrm : ub < D.rm q hq / 2 := by
    change (rq + 2 * Real.sqrt (2 * ε₂)) / 3 < D.rm q hq / 2
    linarith
  have huapos : 0 < ua := hrq.trans hua
  have hm1 : 2 / rp < m := by
    change 2 / rp < 2 / rp + 2 / rq + 1
    have : 0 < 2 / rq := div_pos (by norm_num) hrq
    linarith
  have hm2 : 2 / rq < m := by
    change 2 / rq < 2 / rp + 2 / rq + 1
    have : 0 < 2 / rp := div_pos (by norm_num) hrp
    linarith
  have hmpos : 0 < m := by
    have : 0 < 2 / rp := div_pos (by norm_num) hrp
    linarith
  have htheta_p : ∀ y : Fin 5 → ℝ, rp / 2 ≤ morseNorm 5 y →
      ModelField.theta rp y * morseNorm 5 y < m := by
    intro y hy
    rw [ModelField.theta_eq hrp hy]
    have hpos : 0 < morseNorm 5 y := by linarith
    have h1 : (morseNorm 5 y ^ 2)⁻¹ * morseNorm 5 y = 1 / morseNorm 5 y := by
      field_simp
    rw [h1]
    calc 1 / morseNorm 5 y ≤ 2 / rp := by
          rw [div_le_div_iff₀ hpos hrp]
          linarith
      _ < m := hm1
  have htheta_q : ∀ y : Fin 5 → ℝ, rq / 2 ≤ morseNorm 5 y →
      ModelField.theta rq y * morseNorm 5 y < m := by
    intro y hy
    rw [ModelField.theta_eq hrq hy]
    have hpos : 0 < morseNorm 5 y := by linarith
    have h1 : (morseNorm 5 y ^ 2)⁻¹ * morseNorm 5 y = 1 / morseNorm 5 y := by
      field_simp
    rw [h1]
    calc 1 / morseNorm 5 y ≤ 2 / rq := by
          rw [div_le_div_iff₀ hpos hrq]
          linarith
      _ < m := hm2
  have havoid : ∀ y, g y ∈ Icc (c₁ - η) (c₂ + η) → ∀ r hr,
      y ∉ (D.chart r hr).χ '' {z | morseNorm 5 z ≤ (D.chart r hr).r₀} := by
    intro y hy r hr hmem
    obtain ⟨z, hz, rfl⟩ := hmem
    have hlev := chart_level_of_model_bound (D := D) (r := r) (hr := hr)
      (ρ := (D.chart r hr).r₀) (D.r₀_lt_R r hr).le hz
    have hy1 : g p + rp ^ 2 / 2 < g ((D.chart r hr).χ z) := by
      linarith [hy.1]
    have hy2 : g ((D.chart r hr).χ z) < g q - rq ^ 2 / 2 := by
      linarith [hy.2]
    rcases Finset.mem_insert.1 hr with h | h
    · have hrp' : r = p := h
      subst hrp'
      have hhr : hr = hp := Subsingleton.elim _ _
      rw [hhr] at hlev
      linarith [hlev.2]
    · have hrq' : r = q := Finset.mem_singleton.1 h
      subst hrq'
      have hhr : hr = hq := Subsingleton.elim _ _
      rw [hhr] at hlev
      linarith [hlev.1]
  have hflow : {x | g x ∈ Icc (c₁ - η) (c₂ + η)} ⊆ F.regularFlowDomain c₂ := by
    intro x hx
    constructor
    · constructor
      · exact hstrip_left.trans_le hx.1
      · exact hx.2.trans_lt hstrip_right
    · intro s hs r hr hmem
      have hflowmem := F.f_flow_mem_uIcc hf x s
      have hxI := hx
      change g x ∈ Icc (c₁ - η) (c₂ + η) at hxI
      rw [mem_Icc] at hxI
      rw [mem_uIcc] at hflowmem hs
      have hs' : g (F.flow s x) ∈ Icc (c₁ - η) (c₂ + η) := by
        rw [mem_Icc]
        rcases hflowmem with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          rcases hs with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
          constructor <;> linarith
      exact havoid _ hs' r hr hmem
  have hmargin : ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ r hr,
      ∀ x ∈ (D.chart r hr).χ '' {z | morseNorm 5 z ≤ (D.chart r hr).R},
        a + η₀ < g x ∧ g x < b - η₀ := by
    have hfc : Continuous g := hf.continuous
    set Kp : Set (CappedCylinder (U:Set P)) :=
      (D.chart p hp).χ '' {y | morseNorm 5 y ≤ (D.chart p hp).R} with hKp
    set Kq : Set (CappedCylinder (U:Set P)) :=
      (D.chart q hq).χ '' {y | morseNorm 5 y ≤ (D.chart q hq).R} with hKq
    have hKpc : IsCompact Kp := (D.chart p hp).isCompact_image_le (D.chart p hp).hRR'
    have hKqc : IsCompact Kq := (D.chart q hq).isCompact_image_le (D.chart q hq).hRR'
    have hKp' : Kp ⊆ g ⁻¹' Ioo a b :=
      (image_mono ((D.chart p hp).le_subset_ball (D.chart p hp).hRR')).trans
        (D.inStrip p hp)
    have hKq' : Kq ⊆ g ⁻¹' Ioo a b :=
      (image_mono ((D.chart q hq).le_subset_ball (D.chart q hq).hRR')).trans
        (D.inStrip q hq)
    set S : Set ℝ := g '' Kp ∪ g '' Kq with hS
    have hSc : IsCompact S := (hKpc.image hfc).union (hKqc.image hfc)
    have hSsub : S ⊆ Ioo a b := by
      rintro z (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · exact hKp' hx
      · exact hKq' hx
    obtain ⟨δ, hδ, hδS⟩ := hSc.exists_cthickening_subset_open isOpen_Ioo hSsub
    refine ⟨δ, hδ, ?_⟩
    intro r hr x hx
    have hxS : g x ∈ S := by
      rcases Finset.mem_insert.1 hr with h | h
      · have hrp' : r = p := h
        subst hrp'
        have hhr : hr = hp := Subsingleton.elim _ _
        rw [hhr] at hx
        exact Or.inl ⟨x, hx, rfl⟩
      · have hrq' : r = q := Finset.mem_singleton.1 h
        subst hrq'
        have hhr : hr = hq := Subsingleton.elim _ _
        rw [hhr] at hx
        exact Or.inr ⟨x, hx, rfl⟩
    have h1 : g x - δ ∈ Metric.cthickening δ S :=
      Metric.mem_cthickening_of_dist_le _ _ δ S hxS
        (by rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ])
    have h2 : g x + δ ∈ Metric.cthickening δ S :=
      Metric.mem_cthickening_of_dist_le _ _ δ S hxS
        (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ])
    exact ⟨by linarith [(hδS h1).1], by linarith [(hδS h2).2]⟩
  exact ⟨⟨hε₁lo, hε₁lt, hε₁pos⟩, ⟨hε₂lo, hε₂lt, hε₂pos⟩, hc, heta_pos,
    heta_left, heta_right, hlevel_left, hlevel_right, hstrip_left, hstrip_right,
    ⟨hρa, hρab, hρb, hρbrm, hρapos⟩,
    ⟨hua, huab, hub, hubrm, huapos⟩,
    ⟨hm1, hm2, hmpos⟩, htheta_p, htheta_q, havoid, hflow, hmargin⟩

/-- The exact conclusion of the snapshotted target, stated as a named
proposition so that both the producer and the final theorem consume it. -/
def nativeCancellationBufferConclusion
    {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b ({p,q} : Finset (CappedCylinder (U:Set P))))
    (F : RelativeGradientFlow D) (hf : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    (hp : p ∈ ({p,q} : Finset (CappedCylinder (U:Set P))))
    (hq : q ∈ ({p,q} : Finset (CappedCylinder (U:Set P)))) {ε : ℝ}
    (hε : 0 < ε)
    (hchart : ∀ r hr, (D.chart r hr).r₀ ^ 2 < 2 * ε ∧ 8 * ε < D.rm r hr ^ 2)
    (hlt : g p + 2 * ε < g q) : Prop :=
  let rp := (D.chart p hp).r₀
  let rq := (D.chart q hq).r₀
  let ε₁ := (rp ^ 2 / 2 + ε) / 2
  let ε₂ := (rq ^ 2 / 2 + ε) / 2
  let c₁ := g p + ε₁
  let c₂ := g q - ε₂
  let η := min (ε₁ - rp ^ 2 / 2) (ε₂ - rq ^ 2 / 2) / 2
  let ρa := (2 * rp + Real.sqrt (2 * ε₁)) / 3
  let ρb := (rp + 2 * Real.sqrt (2 * ε₁)) / 3
  let ua := (2 * rq + Real.sqrt (2 * ε₂)) / 3
  let ub := (rq + 2 * Real.sqrt (2 * ε₂)) / 3
  let m := 2 / rp + 2 / rq + 1
  (rp ^ 2 / 2 < ε₁ ∧ ε₁ < ε ∧ 0 < ε₁) ∧ (rq ^ 2 / 2 < ε₂ ∧ ε₂ < ε ∧ 0 < ε₂) ∧
  c₁ < c₂ ∧ 0 < η ∧ η < ε₁ - rp ^ 2 / 2 ∧ η < ε₂ - rq ^ 2 / 2 ∧
  g p + rp ^ 2 / 2 < c₁ - η ∧ c₂ + η < g q - rq ^ 2 / 2 ∧
  a < c₁ - η ∧ c₂ + η < b ∧
  (rp < ρa ∧ ρa < ρb ∧ ρb < Real.sqrt (2 * ε₁) ∧ ρb < D.rm p hp / 2 ∧ 0 < ρa) ∧
  (rq < ua ∧ ua < ub ∧ ub < Real.sqrt (2 * ε₂) ∧ ub < D.rm q hq / 2 ∧ 0 < ua) ∧
  2 / rp < m ∧ 2 / rq < m ∧ 0 < m ∧
  (∀ y : Fin 5 → ℝ, rp / 2 ≤ morseNorm 5 y → ModelField.theta rp y * morseNorm 5 y < m) ∧
  (∀ y : Fin 5 → ℝ, rq / 2 ≤ morseNorm 5 y → ModelField.theta rq y * morseNorm 5 y < m) ∧
  (∀ y, g y ∈ Icc (c₁ - η) (c₂ + η) → ∀ r hr,
    y ∉ (D.chart r hr).χ '' {z | morseNorm 5 z ≤ (D.chart r hr).r₀}) ∧
  {x | g x ∈ Icc (c₁ - η) (c₂ + η)} ⊆ F.regularFlowDomain c₂ ∧
  ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ r hr,
    ∀ x ∈ (D.chart r hr).χ '' {z | morseNorm 5 z ≤ (D.chart r hr).R},
      a + η₀ < g x ∧ g x < b - η₀

/-- The exact target conclusion follows from the reusable buffer record. -/
theorem nativeCancellationBufferConclusion_proof
    {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b ({p,q} : Finset (CappedCylinder (U:Set P))))
    (F : RelativeGradientFlow D) (hf : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    (hp : p ∈ ({p,q} : Finset (CappedCylinder (U:Set P))))
    (hq : q ∈ ({p,q} : Finset (CappedCylinder (U:Set P)))) {ε : ℝ}
    (hε : 0 < ε)
    (hchart : ∀ r hr, (D.chart r hr).r₀ ^ 2 < 2 * ε ∧ 8 * ε < D.rm r hr ^ 2)
    (hlt : g p + 2 * ε < g q) :
    nativeCancellationBufferConclusion D F hf hp hq hε hchart hlt := by
  dsimp only [nativeCancellationBufferConclusion]
  have h := nativeCancellationBuffers D F hf hp hq hε hchart hlt
  dsimp only at h
  exact ⟨h.eps_left, h.eps_right, h.c_lt, h.eta_pos, h.eta_left, h.eta_right,
    h.level_left, h.level_right, h.strip_left, h.strip_right, h.rho_bounds,
    h.u_bounds, h.m_bounds.1, h.m_bounds.2.1, h.m_bounds.2.2,
    h.theta_left, h.theta_right, h.avoid_closed_ball,
    h.tube_flow_domain, h.margin⟩

/-- The snapshotted DS-184 target, proved from actual native strip/flow data. -/
theorem nativeCancellationBufferTarget_proof :
    nativeCancellationBufferTarget (P := P) (U := U) (g := g) (a := a) (b := b) := by
  intro p q D F hf hp hq ε hε hchart hlt
  change nativeCancellationBufferConclusion D F hf hp hq hε hchart hlt
  exact nativeCancellationBufferConclusion_proof D F hf hp hq hε hchart hlt

end Poincare4D.NativeRelativeCriticalSwap.CancellationBufferTargets
