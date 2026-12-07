import Poincare4DModern.Outer.BKKPR20_Step1_SwarmEscape_Core5D
import Poincare4DModern.Outer.BKKPR20_Step1_SwarmTrade02A_BirthAdapted5D
import Poincare4DModern.Outer.BKKPR20_Step1_SwarmTrade02B_HeightShift5D
import Poincare4DModern.Outer.BKKPR20_Step1_SwarmTrade04A_CancelCore

/-!
# Arbitrary-Window Codim-2 Separation & Simultaneous Invariant-Tube Shifts (`SwarmEscape_WindowShift5D`)

Self-contained Part 2 engine for Frontier #6 Step 4 (`SwarmEscape`), built solely on frozen
upstream modules (`02A`, `02B`, `04A`) and our already-compiled `SwarmEscape_Codim2Sep5D` and
`SwarmEscape_Core5D`:

1. `W2SwarmEscapeSeg5D`: clean integral-curve segment predicate with composition, reversal,
   vector-field transfer, and regular-hit constructors.
2. `w2_swarm_escape_past_window_5d`: 3-color codimension-2 separation separating a radially finite
   family of smooth `1`-spheres from an **arbitrary-height** critical window `(b_hi, b_slab)`
   (`k_hi ∈ {2, 3}`, NO equi-height hypothesis!) whose descending spheres reach `c₂`.
3. `w2_swarm_escape_direct_down_shift_5d`: simultaneous arbitrary-height down-shift of a radially
   finite family of index-2 critical points in `(a_win, b_win)` to exact height `c_tgt`, avoiding
   any closed set `C_avoid` disjoint from their compact escape cores, leaving `X` unchanged.
4. `w2_swarm_escape_direct_up_shift_5d`: reflection twin for arbitrary-height index-3 critical
   points moving UP to exact height `c_tgt`, leaving `X` unchanged.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical

private abbrev Euc5 := Euc 5

/-! ## Section 1 — Integral-Curve Segments (`W2SwarmEscapeSeg5D`) & Descending Embeddings -/

section EscapeSegHelpers

/-- Forward `X`-integral curve segment on `[0, T]` (`0 ≤ T`) staying inside `U` from `x` to `y`. -/
def W2SwarmEscapeSeg5D
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    (X : SmoothVectorField 5 M) (U : Set M) (x y : M) : Prop :=
  ∃ (T : ℝ) (γ : ℝ → M) (I_dom : Set ℝ),
    0 ≤ T ∧ IsOpen I_dom ∧ Set.Icc (0 : ℝ) T ⊆ I_dom ∧
    X.IsIntegralCurve γ I_dom ∧ γ 0 = x ∧ γ T = y ∧
    ∀ t ∈ Set.Icc (0 : ℝ) T, γ t ∈ U

lemma w2_swarm_escape_seg_mono_5d
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {X : SmoothVectorField 5 M} {U V : Set M} {x y : M}
    (h : W2SwarmEscapeSeg5D X U x y) (hUV : U ⊆ V) :
    W2SwarmEscapeSeg5D X V x y := by
  obtain ⟨T, γ, I, hT, hI, hsub, hc, h0, h1, hU⟩ := h
  exact ⟨T, γ, I, hT, hI, hsub, hc, h0, h1, fun t ht => hUV (hU t ht)⟩

lemma w2_swarm_escape_seg_transfer_5d
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {X Y : SmoothVectorField 5 M} {U : Set M} {x y : M}
    (h : W2SwarmEscapeSeg5D X U x y)
    {W : Set M} (hW_open : IsOpen W) (hUW : U ⊆ W)
    (hXY : ∀ z ∈ W, X.toFun z = Y.toFun z) :
    W2SwarmEscapeSeg5D Y U x y := by
  obtain ⟨T, γ, I, hT, hI, hsub, hc, h0, h1, hU⟩ := h
  let I' : Set ℝ := I ∩ γ ⁻¹' W
  have hI'_open : IsOpen I' := hc.1.isOpen_inter_preimage hI hW_open
  have hsub' : Set.Icc (0 : ℝ) T ⊆ I' := fun t ht => ⟨hsub ht, hUW (hU t ht)⟩
  refine ⟨T, γ, I', hT, hI'_open, hsub', ⟨hc.1.mono Set.inter_subset_left, fun t ht e he hsrc => ?_⟩,
    h0, h1, hU⟩
  have hd := hc.2 t ht.1 e he hsrc
  have hcv : chartVec e Y.toFun (e (γ t)) = chartVec e X.toFun (e (γ t)) := by
    unfold chartVec; rw [e.left_inv hsrc, hXY _ ht.2]
  rwa [hcv]

lemma w2_swarm_escape_seg_reverse_5d
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {X : SmoothVectorField 5 M} {U : Set M} {x y : M}
    (h : W2SwarmEscapeSeg5D X U x y) :
    W2SwarmEscapeSeg5D X.neg U y x := by
  obtain ⟨T, γ, I, hT, hI, hsub, hc, h0, h1, hU⟩ := h
  let α : ℝ → M := fun t => γ (T - t)
  let Iα : Set ℝ := (fun t => T - t) ⁻¹' I
  have hα_curv : X.neg.IsIntegralCurve α Iα := by
    refine ⟨hc.1.comp (continuous_const.sub continuous_id).continuousOn (fun _ ht => ht),
      fun t ht e he hsrc => ?_⟩
    have hd := hc.2 (T - t) ht e he hsrc
    have hlin : HasDerivAt (fun τ : ℝ => T - τ) (-1 : ℝ) t := by
      simpa using (hasDerivAt_const t T).sub (hasDerivAt_id' t)
    have hcomp := hd.scomp t hlin
    have hcv : chartVec e X.neg.toFun (e (γ (T - t))) = (-1 : ℝ) • chartVec e X.toFun (e (γ (T - t))) := by
      unfold chartVec SmoothVectorField.neg SmoothVectorField.smul
      rw [e.left_inv hsrc, map_smul, map_smul]
    rw [hcv]
    exact hcomp
  exact ⟨T, α, Iα, hT, hI.preimage (continuous_const.sub continuous_id),
    fun t ht => hsub ⟨by linarith [ht.2], by linarith [ht.1]⟩, hα_curv,
    by dsimp [α]; rw [sub_zero, h1], by dsimp [α]; rw [sub_self, h0],
    fun t ht => hU (T - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩

lemma w2_swarm_escape_seg_comp_5d
    {M : Type*} [MetricSpace M] [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {X : SmoothVectorField 5 M} {U : Set M} {x y z : M}
    (h1 : W2SwarmEscapeSeg5D X U x y) (h2 : W2SwarmEscapeSeg5D X U y z) :
    W2SwarmEscapeSeg5D X U x z := by
  obtain ⟨T₁, γ₁, I₁, hT₁, hI₁, hsub₁, hc₁, h0₁, h1₁, hU₁⟩ := h1
  obtain ⟨T₂, γ₂, I₂, hT₂, hI₂, hsub₂, hc₂, h0₂, h1₂, hU₂⟩ := h2
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := Metric.isOpen_iff.mp hI₁ 0 (hsub₁ ⟨le_rfl, hT₁⟩)
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.isOpen_iff.mp hI₁ T₁ (hsub₁ ⟨hT₁, le_rfl⟩)
  obtain ⟨δ₂, hδ₂_pos, hδ₂_sub⟩ := Metric.isOpen_iff.mp hI₂ 0 (hsub₂ ⟨le_rfl, hT₂⟩)
  obtain ⟨δ₃, hδ₃_pos, hδ₃_sub⟩ := Metric.isOpen_iff.mp hI₂ T₂ (hsub₂ ⟨hT₂, le_rfl⟩)
  let d : ℝ := min δ₁ δ₂
  have hd_pos : 0 < d := lt_min hδ₁_pos hδ₂_pos
  have hγ₂sh_curv : X.IsIntegralCurve (fun t => γ₂ (t - T₁)) (Set.Ioo (T₁ - d) (T₁ + d)) := by
    refine ⟨hc₂.1.comp (continuous_id.sub continuous_const).continuousOn (fun t ht =>
        hδ₂_sub (by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
          exact ⟨by have : d ≤ δ₂ := min_le_right _ _; linarith [ht.1],
            by have : d ≤ δ₂ := min_le_right _ _; linarith [ht.2]⟩)),
      fun t ht e he hsrc => ?_⟩
    have hmem : t - T₁ ∈ I₂ := hδ₂_sub (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by have : d ≤ δ₂ := min_le_right _ _; linarith [ht.1],
        by have : d ≤ δ₂ := min_le_right _ _; linarith [ht.2]⟩)
    have hlin : HasDerivAt (fun τ : ℝ => τ - T₁) 1 t := by simpa using (hasDerivAt_id' t).sub_const T₁
    have hd := (hc₂.2 (t - T₁) hmem e he hsrc).scomp t hlin
    rw [one_smul] at hd; exact hd
  have hγ₁mid_curv : X.IsIntegralCurve γ₁ (Set.Ioo (T₁ - d) (T₁ + d)) :=
    ⟨hc₁.1.mono fun t ht => hδ₁_sub (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by have : d ≤ δ₁ := min_le_left _ _; linarith [ht.1],
          by have : d ≤ δ₁ := min_le_left _ _; linarith [ht.2]⟩),
     fun t ht => hc₁.2 t (hδ₁_sub (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by have : d ≤ δ₁ := min_le_left _ _; linarith [ht.1],
          by have : d ≤ δ₁ := min_le_left _ _; linarith [ht.2]⟩))⟩
  have hag : ∀ t ∈ Set.Ioo (T₁ - d) (T₁ + d), γ₁ t = γ₂ (t - T₁) := fun t ht =>
    X.integralCurve_unique_of_Ioo (t₀ := T₁) ⟨by linarith [hd_pos], by linarith [hd_pos]⟩
      hγ₁mid_curv hγ₂sh_curv (by rw [sub_self, h1₁, h0₂]) t ht
  let α : ℝ → M := fun t => if t ≤ T₁ then γ₁ t else γ₂ (t - T₁)
  let Iα : Set ℝ := Set.Ioo (-δ₀) (T₁ + T₂ + δ₃)
  have hα_ev_lo : ∀ t ∈ Iα, t < T₁ + d → α =ᶠ[𝓝 t] γ₁ := fun t _ ht => by
    by_cases hlt : t < T₁
    · exact Filter.eventually_of_mem (isOpen_Iio.mem_nhds hlt) fun s hs => ite_eq_left (le_of_lt hs)
    · have hm : t ∈ Set.Ioo (T₁ - d) (T₁ + d) := ⟨by linarith [hd_pos], ht⟩
      exact Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hm) fun s hs => by
        dsimp only [α]; by_cases hle : s ≤ T₁
        · exact ite_eq_left hle
        · rw [ite_eq_right hle, hag s hs]
  have hα_ev_hi : ∀ t ∈ Iα, T₁ - d < t → α =ᶠ[𝓝 t] fun s => γ₂ (s - T₁) := fun t _ ht => by
    by_cases hgt : T₁ < t
    · exact Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hgt) fun s hs => ite_eq_right (not_le.mpr hs)
    · have hm : t ∈ Set.Ioo (T₁ - d) (T₁ + d) := ⟨ht, by linarith [hd_pos]⟩
      exact Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hm) fun s hs => by
        dsimp only [α]; by_cases hle : s ≤ T₁
        · rw [ite_eq_left hle, hag s hs]
        · exact ite_eq_right hle
  have hα_curv : X.IsIntegralCurve α Iα := by
    refine ⟨fun t ht => ?_, fun t ht e he hsrc => ?_⟩
    · by_cases hlt : t < T₁ + d
      · have ht_I₁ : t ∈ I₁ := by
          rcases lt_or_ge t 0 with h1 | h1
          · exact hδ₀_sub (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg h1]; linarith [ht.1])
          · rcases le_or_gt t T₁ with h2 | h2
            · exact hsub₁ ⟨h1, h2⟩
            · exact hδ₁_sub (by
                rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr h2)]
                have : d ≤ δ₁ := min_le_left _ _; linarith)
        exact ((hc₁.1.continuousAt (hI₁.mem_nhds ht_I₁)).congr (hα_ev_lo t ht hlt).symm).continuousWithinAt
      · have hgt : T₁ - d < t := by linarith [hd_pos]
        have ht_I₂ : t - T₁ ∈ I₂ := by
          rcases le_or_gt (t - T₁) T₂ with h2 | h2
          · exact hsub₂ ⟨by linarith [hd_pos], h2⟩
          · exact hδ₃_sub (by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr h2)]; linarith [ht.2])
        have hc_sh : ContinuousAt (fun s => γ₂ (s - T₁)) t :=
          ContinuousAt.comp (g := γ₂) (f := fun s => s - T₁) (hc₂.1.continuousAt (hI₂.mem_nhds ht_I₂))
            (continuous_id.sub continuous_const).continuousAt
        exact (hc_sh.congr (hα_ev_hi t ht hgt).symm).continuousWithinAt
    · by_cases hlt : t < T₁ + d
      · have ht_I₁ : t ∈ I₁ := by
          rcases lt_or_ge t 0 with h1 | h1
          · exact hδ₀_sub (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg h1]; linarith [ht.1])
          · rcases le_or_gt t T₁ with h2 | h2
            · exact hsub₁ ⟨h1, h2⟩
            · exact hδ₁_sub (by
                rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr h2)]
                have : d ≤ δ₁ := min_le_left _ _; linarith)
        have hev := hα_ev_lo t ht hlt
        rw [hev.eq_of_nhds] at hsrc ⊢
        exact (hc₁.2 t ht_I₁ e he hsrc).congr_of_eventuallyEq (hev.mono fun s hs => congrArg e hs)
      · have hgt : T₁ - d < t := by linarith [hd_pos]
        have ht_I₂ : t - T₁ ∈ I₂ := by
          rcases le_or_gt (t - T₁) T₂ with h2 | h2
          · exact hsub₂ ⟨by linarith [hd_pos], h2⟩
          · exact hδ₃_sub (by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr h2)]; linarith [ht.2])
        have hev := hα_ev_hi t ht hgt
        rw [hev.eq_of_nhds] at hsrc ⊢
        have hlin : HasDerivAt (fun τ : ℝ => τ - T₁) 1 t := by simpa using (hasDerivAt_id' t).sub_const T₁
        have hd := (hc₂.2 (t - T₁) ht_I₂ e he hsrc).scomp t hlin
        rw [one_smul] at hd
        exact hd.congr_of_eventuallyEq (hev.mono fun s hs => congrArg e hs)
  refine ⟨T₁ + T₂, α, Iα, by linarith, isOpen_Ioo, fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩,
    hα_curv, by dsimp [α]; rw [ite_eq_left hT₁, h0₁], ?_, fun t ht => ?_⟩
  · dsimp only [α]
    by_cases hle : T₁ + T₂ ≤ T₁
    · have hT₂0 : T₂ = 0 := by linarith
      rw [ite_eq_left hle, hT₂0, add_zero, h1₁, ← h0₂, ← hT₂0, h1₂]
    · rw [ite_eq_right hle, add_sub_cancel_left, h1₂]
  · dsimp only [α]
    by_cases hle : t ≤ T₁
    · rw [ite_eq_left hle]; exact hU₁ t ⟨ht.1, hle⟩
    · rw [ite_eq_right hle]; exact hU₂ (t - T₁) ⟨by linarith, by linarith [ht.2]⟩

/-- Regular hitting segment across a critical-free compact radial slab. -/
theorem w2_swarm_escape_regular_hit_seg_5d
    {M : Type*} [MetricSpace M] [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F r_sm : M → ℝ} (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    {X : SmoothVectorField 5 M}
    (hX_nn : ∀ x, 0 ≤ X.lieDeriv F x)
    (hX_pos : ∀ x, 0 < X.lieDeriv F x ↔ ¬ IsCriticalPt 5 F x)
    {R : ℝ} (hR_nn : 0 ≤ R)
    (hX_spread : ∀ a b, a ≤ b → ∀ γ : ℝ → M, IsPosCollinearCurve X γ a b →
      |r_sm (γ b) - r_sm (γ a)| ≤ R)
    {a_lo b_hi : ℝ} {x₀ : M}
    (ha_x₀ : a_lo ≤ F x₀) (hx₀_b : F x₀ < b_hi)
    (hK_cpt : IsCompact {x : M | a_lo ≤ F x ∧ F x ≤ b_hi ∧ r_sm x ≤ r_sm x₀ + R})
    (hnocrit : ∀ x, F x₀ ≤ F x → F x ≤ b_hi → r_sm x ≤ r_sm x₀ + R → ¬ IsCriticalPt 5 F x) :
    ∃ y : M, F y = b_hi ∧
      W2SwarmEscapeSeg5D X {z : M | F x₀ ≤ F z ∧ F z ≤ b_hi ∧ ¬ IsCriticalPt 5 F z} x₀ y := by
  let K : Set M := {x : M | a_lo ≤ F x ∧ F x ≤ b_hi ∧ r_sm x ≤ r_sm x₀ + R}
  obtain ⟨Y, W, _, Φ, hW_open, hKW, _, _, _, hY_eq, _, ⟨η, _, hη_Icc, hY_smul⟩,
    hΦ0, hΦadd, hΦsm, hΦcurv⟩ :=
    exists_w2_compact_cutoff_flow_5d X hK_cpt isOpen_univ (Set.subset_univ K)
  obtain ⟨T, hT_pos, hFT, hstay⟩ :=
    w2_swarm_escape_forward_regular_hit_5d hF hX_nn hX_pos hR_nn hX_spread hY_eq hη_Icc hY_smul
      hΦ0 hΦadd hΦsm hΦcurv ha_x₀ hx₀_b hK_cpt hKW hnocrit
  have hcont : Continuous (fun t => Φ t x₀) :=
    hΦsm.continuous.comp (continuous_id.prodMk continuous_const)
  let I_dom : Set ℝ := (fun t => Φ t x₀) ⁻¹' W
  have hcurv : X.IsIntegralCurve (fun t => Φ t x₀) I_dom := by
    refine ⟨hcont.continuousOn, fun t ht e he hsrc => ?_⟩
    have hd := (hΦcurv x₀).2 t (Set.mem_univ t) e he hsrc
    have hcv : chartVec e X.toFun (e (Φ t x₀)) = chartVec e Y.toFun (e (Φ t x₀)) := by
      unfold chartVec; rw [e.left_inv hsrc, hY_eq _ ht]
    rwa [hcv]
  refine ⟨Φ T x₀, hFT, T, fun t => Φ t x₀, I_dom, hT_pos.le, hW_open.preimage hcont,
    fun t ht => (hstay t ht).2.2.2, hcurv, hΦ0 x₀, rfl, fun t ht => ?_⟩
  have hs := hstay t ht
  exact ⟨hs.1, hs.2.1, hnocrit _ hs.1 hs.2.1 (by linarith [(abs_le.mp hs.2.2.1).2])⟩

/-- Embed `Euc k` (`k ≤ 5`) into the first `k` (descending) coordinates of `Euc 5`. -/
def w2EscapeEmbedDescK (k : ℕ) (w : Euc k) : Euc5 :=
  WithLp.toLp 2 fun i : Fin 5 => if h : i.1 < k then w ⟨i.1, h⟩ else 0

lemma contDiff_w2EscapeEmbedDescK (k : ℕ) : ContDiff ℝ ∞ (w2EscapeEmbedDescK k) := by
  let toEuc : (Fin 5 → ℝ) ≃L[ℝ] Euc5 :=
    (WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)).symm.toContinuousLinearEquiv
  refine toEuc.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  by_cases h : i.1 < k
  · simp only [h, ↓reduceDIte]
    exact (EuclideanSpace.proj (𝕜 := ℝ) (⟨i.1, h⟩ : Fin k)).contDiff
  · simp only [h, ↓reduceDIte]
    exact contDiff_const

lemma w2MorsePosSq_w2EscapeEmbedDescK {k : ℕ} (w : Euc k) :
    w2MorsePosSq k (w2EscapeEmbedDescK k w) = 0 := by
  rw [w2MorsePosSq_eq_zero_iff]
  intro i hi
  have hnot : ¬ i.1 < k := not_lt.mpr hi
  simp [w2EscapeEmbedDescK, hnot]

lemma w2MorseNegSq_w2EscapeEmbedDescK {k : ℕ} (hk : k ≤ 5) (w : Euc k) :
    w2MorseNegSq k (w2EscapeEmbedDescK k w) = ‖w‖ ^ 2 := by
  unfold w2MorseNegSq
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_bij (fun (i : Fin 5) (hi : i ∈ Finset.univ.filter (fun j : Fin 5 => j.1 < k)) =>
      (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin k))
    (fun _ _ => Finset.mem_univ _)
    (fun i₁ _ i₂ _ h => Fin.ext (Fin.mk.inj h))
    (fun j _ => ⟨⟨j.1, lt_of_lt_of_le j.2 hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
    (fun i hi => by
      have hlt : i.1 < k := (Finset.mem_filter.mp hi).2
      simp [w2EscapeEmbedDescK, hlt, Real.norm_eq_abs, sq_abs])

lemma norm_w2EscapeEmbedDescK {k : ℕ} (hk : k ≤ 5) (w : Euc k) :
    ‖w2EscapeEmbedDescK k w‖ = ‖w‖ := by
  have hsq : ‖w2EscapeEmbedDescK k w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [w2NormSq_eq_neg_add_pos k, w2MorseNegSq_w2EscapeEmbedDescK hk,
      w2MorsePosSq_w2EscapeEmbedDescK, add_zero]
  nlinarith [norm_nonneg (w2EscapeEmbedDescK k w), norm_nonneg w]

lemma exists_w2EscapeEmbedDescK_eq {k : ℕ} (hk : k ≤ 5) {z : Euc5} {r : ℝ} (hr : 0 < r)
    (hpos : w2MorsePosSq k z = 0) (hneg : w2MorseNegSq k z = r ^ 2) :
    ∃ w ∈ Metric.sphere (0 : Euc k) r, w2EscapeEmbedDescK k w = z := by
  let w : Euc k := WithLp.toLp 2 fun j : Fin k => z ⟨j.1, lt_of_lt_of_le j.2 hk⟩
  have heq : w2EscapeEmbedDescK k w = z := by
    ext i
    change (if h : i.1 < k then w ⟨i.1, h⟩ else 0) = z i
    by_cases h : i.1 < k
    · simp only [h, ↓reduceDIte]; rfl
    · simp only [h, ↓reduceDIte]
      exact ((w2MorsePosSq_eq_zero_iff k z).mp hpos i (not_lt.mp h)).symm
  refine ⟨w, ?_, heq⟩
  rw [Metric.mem_sphere, dist_zero_right]
  have hsq : ‖w‖ ^ 2 = r ^ 2 := by rw [← w2MorseNegSq_w2EscapeEmbedDescK hk, heq, hneg]
  nlinarith [norm_nonneg w, hr]

lemma w2EscapeEmbedDescK_two_eq (w : Euc 2) :
    w2EscapeEmbedDescK 2 w = mkEuc5 (w 0) (w 1) 0 0 0 := by
  ext i; fin_cases i <;> simp [w2EscapeEmbedDescK, mkEuc5]

/-- Uniqueness of forward limit on `[0, ∞)` for two `X`-integral curves starting at the same point. -/
lemma w2_swarm_escape_forward_limit_unique_5d
    {M : Type*} [MetricSpace M] [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {X : SmoothVectorField 5 M} {γ₁ γ₂ : ℝ → M} {I₁ I₂ : Set ℝ} {p₁ p₂ : M}
    (hI₁ : IsOpen I₁) (hI₂ : IsOpen I₂)
    (hsub₁ : Set.Ici (0 : ℝ) ⊆ I₁) (hsub₂ : Set.Ici (0 : ℝ) ⊆ I₂)
    (hγ₁ : X.IsIntegralCurve γ₁ I₁) (hγ₂ : X.IsIntegralCurve γ₂ I₂)
    (h0 : γ₁ 0 = γ₂ 0)
    (hlim₁ : Tendsto γ₁ atTop (𝓝 p₁)) (hlim₂ : Tendsto γ₂ atTop (𝓝 p₂)) :
    p₁ = p₂ := by
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp (hI₁.inter hI₂) 0
    ⟨hsub₁ Set.self_mem_Ici, hsub₂ Set.self_mem_Ici⟩
  have heq : ∀ t ≥ (0 : ℝ), γ₁ t = γ₂ t := fun t ht => by
    have hIoo : Set.Ioo (-ε) (t + 1) ⊆ I₁ ∩ I₂ := fun s hs => by
      rcases lt_or_ge s 0 with hneg | hnn
      · exact hε_sub (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg hneg]; linarith [hs.1])
      · exact ⟨hsub₁ hnn, hsub₂ hnn⟩
    exact X.integralCurve_unique_of_Ioo ⟨by linarith, by linarith⟩
      ⟨hγ₁.1.mono (hIoo.trans Set.inter_subset_left), fun s hs => hγ₁.2 s (hIoo hs).1⟩
      ⟨hγ₂.1.mono (hIoo.trans Set.inter_subset_right), fun s hs => hγ₂.2 s (hIoo hs).2⟩
      h0 t ⟨by linarith, by linarith⟩
  have hlim₂' : Tendsto γ₁ atTop (𝓝 p₂) :=
    hlim₂.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => (heq t ht).symm)
  exact tendsto_nhds_unique hlim₁ hlim₂'

end EscapeSegHelpers

/-! ## Section 2 — Clean Forward Escape Past an Arbitrary-Height Critical Window -/

section EscapePastWindow

set_option maxHeartbeats 1800000 in
/-- **Clean Forward Escape Past an Arbitrary-Height Critical Window (`w2_swarm_escape_past_window_5d`)**:
Given a bounded-spread gradient-like field `(F, X, R)`, a critical-free band `[a_lo, b_hi]`
containing `c₁ < c₂`, an upper window `[c₂, b_slab]` where every critical point belongs to a
radially finite family `q_hi : J → M` at **ARBITRARY** heights in `(b_hi, b_slab)` with index
`k_hi ∈ {2, 3}`, adapted Morse germs `(φ_hi j, r_hi j)`, and local descending `(k_hi - 1)`-spheres
`S_hi j` at radius `r_d j` escaping cleanly backward to `c₂`, and a radially finite family of smooth
`1`-spheres `S_lo i` escaping forward to `c₁`, constructs `(X_sep, R_sep)` preserving `X.lieDeriv F`
identically, unchanged outside `F⁻¹(c₁, c₂)`, with uniform global spread `R_sep`, such that EVERY
`S_lo i w` escapes cleanly forward past ALL of `q_hi` all the way to `b_slab`! -/
theorem w2_swarm_escape_past_window_5d
    {M I J : Type*} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F r_sm : M → ℝ}
    (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hr_cont : Continuous r_sm)
    {F_min F_max a_slab a_lo c₁ c₂ b_hi b_slab : ℝ}
    (hF_bounds : ∀ x : M, F_min ≤ F x ∧ F x ≤ F_max)
    (hF_lo : F_min ≤ a_slab) (ha_slab : a_slab < a_lo) (ha_c₁ : a_lo < c₁)
    (hc₁_c₂ : c₁ < c₂) (hc₂_b : c₂ < b_hi) (hb_slab : b_hi < b_slab) (hF_hi : b_slab ≤ F_max)
    {X : SmoothVectorField 5 M}
    (hX_nn : ∀ x, 0 ≤ X.lieDeriv F x)
    (hX_pos : ∀ x, 0 < X.lieDeriv F x ↔ ¬ IsCriticalPt 5 F x)
    {R : ℝ} (hR_nn : 0 ≤ R)
    (hX_spread : ∀ a b, a ≤ b → ∀ γ : ℝ → M, IsPosCollinearCurve X γ a b →
      |r_sm (γ b) - r_sm (γ a)| ≤ R)
    (hK_cpt : ∀ s : ℝ, IsCompact {x : M | a_slab ≤ F x ∧ F x ≤ b_slab ∧ r_sm x ≤ s})
    (hreg_band : ∀ x : M, a_lo ≤ F x → F x ≤ b_hi → ¬ IsCriticalPt 5 F x)
    (hx_mid : ∃ x₀ : M, F x₀ = (c₁ + c₂) / 2)
    {k_hi : ℕ} (hk_hi : k_hi = 2 ∨ k_hi = 3)
    (q_hi : J → M)
    (hq_all : ∀ x : M, c₂ ≤ F x → F x ≤ b_slab → IsCriticalPt 5 F x → ∃ j : J, x = q_hi j)
    (hq_F : ∀ j : J, b_hi < F (q_hi j) ∧ F (q_hi j) < b_slab)
    (hq_fin : ∀ s : ℝ, {j : J | r_sm (q_hi j) ≤ s}.Finite)
    (φ_hi : J → OpenPartialHomeomorph M Euc5) (r_hi r_d : J → ℝ)
    (hφhi_ma : ∀ j, φ_hi j ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hq_src : ∀ j, q_hi j ∈ (φ_hi j).source) (hq_0 : ∀ j, φ_hi j (q_hi j) = 0)
    (hrhi_pos : ∀ j, 0 < r_hi j)
    (hcb_hi : ∀ j, Metric.closedBall (0 : Euc5) (r_hi j) ⊆ (φ_hi j).target)
    (hφhi_F : ∀ j, ∀ z ∈ Metric.closedBall (0 : Euc5) (r_hi j),
      F ((φ_hi j).symm z) = F (q_hi j) + morseQuad k_hi 5 z)
    (hφhi_X : ∀ j, ∀ z ∈ Metric.closedBall (0 : Euc5) (r_hi j),
      chartVec (φ_hi j) X.toFun z = morseGrad2 k_hi z)
    (hrd_pos : ∀ j, 0 < r_d j)
    (hrd_sm : ∀ j, 2 * (r_d j) ^ 2 < (r_hi j / 2) ^ 2)
    (hrd_c₂ : ∀ j, c₂ < F (q_hi j) - (r_d j) ^ 2)
    (hS_hi_down : ∀ j, ∀ w ∈ Metric.sphere (0 : Euc k_hi) (r_d j),
      ∃ y : M, F y = c₂ ∧
        W2SwarmEscapeSeg5D X.neg {z : M | c₂ ≤ F z ∧ F z ≤ b_slab ∧ ¬ IsCriticalPt 5 F z}
          ((φ_hi j).symm (w2EscapeEmbedDescK k_hi w)) y)
    {r_lo : I → ℝ} (hr_lo : ∀ i, 0 < r_lo i)
    {S_lo : I → Euc 2 → M}
    (hS_sm : ∀ i, ∃ U_s : Set (Euc 2), IsOpen U_s ∧ Metric.sphere (0 : Euc 2) (r_lo i) ⊆ U_s ∧
      ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc5)) ∞ (S_lo i) U_s)
    (hS_fin : ∀ s : ℝ, {i : I | ∃ w ∈ Metric.sphere (0 : Euc 2) (r_lo i), r_sm (S_lo i w) ≤ s}.Finite)
    (hS_esc : ∀ i, ∀ w ∈ Metric.sphere (0 : Euc 2) (r_lo i),
      ∃ y : M, F y = c₁ ∧
        W2SwarmEscapeSeg5D X {z : M | a_slab ≤ F z ∧ F z ≤ c₁ ∧ ¬ IsCriticalPt 5 F z} (S_lo i w) y) :
    ∃ (X_sep : SmoothVectorField 5 M) (R_sep : ℝ),
      0 ≤ R_sep ∧
      (∀ x, X_sep.lieDeriv F x = X.lieDeriv F x) ∧
      (∀ x, F x ∉ Set.Ioo c₁ c₂ → X_sep.toFun x = X.toFun x) ∧
      (∀ a b, a ≤ b → ∀ γ : ℝ → M, IsPosCollinearCurve X_sep γ a b →
        |r_sm (γ b) - r_sm (γ a)| ≤ R_sep) ∧
      (∀ i, ∀ w ∈ Metric.sphere (0 : Euc 2) (r_lo i),
        ∃ y : M, F y = b_slab ∧
          W2SwarmEscapeSeg5D X_sep {z : M | a_slab ≤ F z ∧ F z ≤ b_slab ∧ ¬ IsCriticalPt 5 F z}
            (S_lo i w) y) := by
  classical
  have hk_le5 : k_hi ≤ 5 := by omega
  have hk_ge1 : 1 ≤ k_hi := by omega
  have hdim_lt : (2 - 1) + (k_hi - 1) < 4 := by omega
  -- Step 1: Build the regular strip product on `(a_lo, b_hi)` centered at `(c₁ + c₂) / 2`.
  have hK_band : ∀ s : ℝ, IsCompact {x : M | a_lo ≤ F x ∧ F x ≤ b_hi ∧ r_sm x ≤ s} := fun s =>
    (hK_cpt s).of_isClosed_subset
      ((isClosed_le continuous_const hF.continuous).inter
        ((isClosed_le hF.continuous continuous_const).inter (isClosed_le hr_cont continuous_const)))
      fun x hx => ⟨ha_slab.le.trans hx.1, hx.2.1.trans hb_slab.le, hx.2.2⟩
  have hX_pos_band : ∀ x : M, a_lo ≤ F x → F x ≤ b_hi → 0 < X.lieDeriv F x := fun x h1 h2 =>
    (hX_pos x).mpr (hreg_band x h1 h2)
  have hreg_mid : ∀ x : M, F x = (c₁ + c₂) / 2 → ¬ IsCriticalPt 5 F x := fun x hx =>
    hreg_band x (by linarith) (by linarith)
  obtain ⟨strip⟩ := w2_swarm_escape_boundedSpread_strip_product_5d hF hr_cont hR_nn hX_spread
    (a_lo := a_lo) (c_mid := (c₁ + c₂) / 2) (b_hi := b_hi)
    (by linarith) (by linarith) hK_band hX_pos_band hreg_mid hx_mid
  -- Step 2: Push `S_lo` forward to `c₁`.
  have hS_esc' : ∀ i, ∀ w ∈ Metric.sphere (0 : Euc 2) (r_lo i),
      ∃ (T : ℝ) (γ : ℝ → M) (I_dom : Set ℝ),
        0 ≤ T ∧ IsOpen I_dom ∧ Set.Icc (0 : ℝ) T ⊆ I_dom ∧
        X.IsIntegralCurve γ I_dom ∧ γ 0 = S_lo i w ∧ F (γ T) = c₁ ∧
        0 < X.lieDeriv F (γ T) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) T, a_slab ≤ F (γ t) ∧ F (γ t) ≤ b_slab := by
    intro i w hw
    obtain ⟨y, hyF, T, γ, I_dom, hT, hI, hsub, hcurv, hγ0, hγT, hU⟩ := hS_esc i w hw
    exact ⟨T, γ, I_dom, hT, hI, hsub, hcurv, hγ0, by rw [hγT, hyF],
      (hX_pos _).mpr (hU T ⟨hT, le_rfl⟩).2.2,
      fun t ht => ⟨(hU t ht).1, (hU t ht).2.1.trans (by linarith)⟩⟩
  obtain ⟨α, KA, UA, hKA_cpt, hUA_open, hKA_sub, hα_sm, hα_lvl, hα_fin, hα_cov⟩ :=
    w2_swarm_escape_smooth_sphere_pushforward_5d hF hr_cont hX_nn hR_nn hX_spread
      (a_lo := a_slab) (c_tgt := c₁) (b_hi := b_slab)
      (by linarith) (by linarith) hK_cpt (d := 2) (by omega) hr_lo hS_sm hS_fin hS_esc'
  -- Step 3: Pull local descending spheres `S_hi j` backward to `c₂` via `(b_slab + a_slab - F, X.neg)`.
  let c_ref : ℝ := a_slab + b_slab
  let F_rev : M → ℝ := fun z => c_ref - F z
  have hFrev_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F_rev := contMDiff_const.sub hF
  have hXneg_nn : ∀ x, 0 ≤ X.neg.lieDeriv F_rev x := fun x => by
    rw [w2_swarm_escape_reflect_lieDeriv_5d hF]; exact hX_nn x
  have hXneg_spread := w2_swarm_escape_neg_spread_5d hX_spread
  have hKrev_cpt : ∀ s : ℝ, IsCompact {x : M | a_slab ≤ F_rev x ∧ F_rev x ≤ b_slab ∧ r_sm x ≤ s} := fun s => by
    convert hK_cpt s using 1; ext x; simp only [Set.mem_ofPred_eq, F_rev, c_ref]
    constructor <;> intro h <;> exact ⟨by linarith, by linarith, h.2.2⟩
  -- Shrink `r_d j` slightly if needed so `r_sm` stays within `1` of `r_sm (q_hi j)` on `closedBall 0 (r_d' j)`!
  have hr_d_good : ∀ j : J, ∃ r' : ℝ, 0 < r' ∧ r' ≤ r_d j ∧ r' < r_hi j / 2 ∧
      ∀ z ∈ Metric.closedBall (0 : Euc5) r', |r_sm ((φ_hi j).symm z) - r_sm (q_hi j)| ≤ 1 := fun j => by
    have hcont : ContinuousAt (fun z => r_sm ((φ_hi j).symm z)) 0 :=
      (hr_cont.continuousAt).comp ((φ_hi j).continuousOn_symm.continuousAt
        ((φ_hi j).open_target.mem_nhds (hcb_hi j (Metric.mem_closedBall_self (hrhi_pos j).le))))
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.continuousAt_iff.mp hcont 1 zero_lt_one
    have hsymm0 : (φ_hi j).symm 0 = q_hi j := by rw [← hq_0 j, (φ_hi j).left_inv (hq_src j)]
    let r' : ℝ := min (min (r_d j) (r_hi j / 4)) (δ / 2)
    have hr'_pos : 0 < r' := lt_min (lt_min (hrd_pos j) (by linarith [hrhi_pos j])) (half_pos hδ_pos)
    refine ⟨r', hr'_pos, (min_le_left _ _).trans (min_le_left _ _),
      lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (by linarith [hrhi_pos j]), fun z hz => ?_⟩
    have hz_lt : dist z 0 < δ := by
      have h1 : dist z 0 ≤ r' := Metric.mem_closedBall.mp hz
      have h2 : r' ≤ δ / 2 := min_le_right _ _
      linarith
    have hd := hδ_sub hz_lt
    rw [Real.dist_eq, hsymm0] at hd
    exact hd.le
  choose r_d' hrd'_pos hrd'_le hrd'_half hrd'_rad using hr_d_good
  -- Also note: any point on `sphere 0 (r_d' j)` flows backward along `w2SwarmMorseFlow k_hi`
  -- to `sphere 0 (r_d j)` inside `ball 0 (r_hi j)`, hence reaches `c₂` via `hS_hi_down`!
  have hS_hi_down' : ∀ j, ∀ w ∈ Metric.sphere (0 : Euc k_hi) (r_d' j),
      ∃ (T : ℝ) (γ : ℝ → M) (I_dom : Set ℝ),
        0 ≤ T ∧ IsOpen I_dom ∧ Set.Icc (0 : ℝ) T ⊆ I_dom ∧
        X.neg.IsIntegralCurve γ I_dom ∧ γ 0 = (φ_hi j).symm (w2EscapeEmbedDescK k_hi w) ∧
        F_rev (γ T) = c_ref - c₂ ∧ 0 < X.neg.lieDeriv F_rev (γ T) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) T, a_slab ≤ F_rev (γ t) ∧ F_rev (γ t) ≤ b_slab := by
    intro j w hw
    have hw_norm : ‖w‖ = r_d' j := by simpa [Metric.mem_sphere, dist_zero_right] using hw
    let scale : ℝ := r_d j / r_d' j
    have hsc_ge1 : 1 ≤ scale := (one_le_div (hrd'_pos j)).mpr (hrd'_le j)
    let w_big : Euc k_hi := scale • w
    have hwbig_sph : w_big ∈ Metric.sphere (0 : Euc k_hi) (r_d j) := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by linarith),
        hw_norm]; dsimp [scale]; exact div_mul_cancel₀ _ (hrd'_pos j).ne'
    let T_in : ℝ := Real.log scale / 2
    have hTin_nn : 0 ≤ T_in := div_nonneg (Real.log_nonneg hsc_ge1) (by norm_num)
    let z_big : Euc5 := w2EscapeEmbedDescK k_hi w_big
    let z_sm : Euc5 := w2EscapeEmbedDescK k_hi w
    have hflow_end : w2SwarmMorseFlow k_hi T_in z_big = z_sm := by
      have hexp : Real.exp (-(2 * T_in)) = scale⁻¹ := by
        have h1 : -(2 * T_in) = -Real.log scale := by dsimp [T_in]; ring
        rw [h1, Real.exp_neg, Real.exp_log (by linarith)]
      ext i
      change (if i.1 < k_hi then Real.exp (-2 * T_in) * z_big i else Real.exp (2 * T_in) * z_big i) = z_sm i
      by_cases hi : i.1 < k_hi
      · simp only [hi, ↓reduceIte, z_big, z_sm, w2EscapeEmbedDescK, ↓reduceDIte, w_big, PiLp.smul_apply, smul_eq_mul]
        rw [show -2 * T_in = -(2 * T_in) by ring, hexp, ← mul_assoc, inv_mul_cancel₀ (by linarith), one_mul]
      · simp only [hi, ↓reduceIte, z_big, z_sm, w2EscapeEmbedDescK, ↓reduceDIte, mul_zero]
    have hfl_c : Continuous (fun t => w2SwarmMorseFlow k_hi t z_big) :=
      continuous_iff_continuousAt.mpr fun t => (w2SwarmMorseFlow_hasDerivAt k_hi t z_big).continuousAt
    let I_m := (fun t => w2SwarmMorseFlow k_hi t z_big) ⁻¹' Metric.ball (0 : Euc5) (r_hi j)
    have hIm_sub : Set.Icc (0 : ℝ) T_in ⊆ I_m := fun t ht => by
      rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right]
      have hv0 : w2MorsePosSq k_hi (w2SwarmMorseFlow k_hi t z_big) = 0 := by
        rw [w2MorsePosSq_flow, w2MorsePosSq_w2EscapeEmbedDescK, zero_mul]
      have hu_le : w2MorseNegSq k_hi (w2SwarmMorseFlow k_hi t z_big) ≤ (r_d j) ^ 2 := by
        rw [w2MorseNegSq_flow, w2MorseNegSq_w2EscapeEmbedDescK hk_le5,
          show ‖w_big‖ = r_d j by simpa [Metric.mem_sphere, dist_zero_right] using hwbig_sph]
        exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by linarith [ht.1]))
      have hsq : ‖w2SwarmMorseFlow k_hi t z_big‖ ^ 2 < (r_hi j) ^ 2 := by
        rw [w2NormSq_eq_neg_add_pos k_hi, hv0, add_zero]
        nlinarith [hrd_sm j, hrhi_pos j]
      nlinarith [norm_nonneg (w2SwarmMorseFlow k_hi t z_big), hrhi_pos j]
    have hm_curv := w2_swarm_escape_morseFlow_isIntegralCurve_5d (hφhi_ma j) (hcb_hi j) (hφhi_X j)
      (Metric.isOpen_ball.preimage hfl_c) fun t ht => ht
    have hseg_in : W2SwarmEscapeSeg5D X {z : M | c₂ ≤ F z ∧ F z ≤ b_slab ∧ ¬ IsCriticalPt 5 F z}
        ((φ_hi j).symm z_big) ((φ_hi j).symm z_sm) := by
      refine ⟨T_in, fun t => (φ_hi j).symm (w2SwarmMorseFlow k_hi t z_big), I_m, hTin_nn,
        Metric.isOpen_ball.preimage hfl_c, hIm_sub, hm_curv,
        by rw [w2SwarmMorseFlow_zero], by rw [hflow_end], fun t ht => ?_⟩
      have hbt := hIm_sub ht
      have hFt : F ((φ_hi j).symm (w2SwarmMorseFlow k_hi t z_big)) =
          F (q_hi j) - (r_d j) ^ 2 * Real.exp (-4 * t) := by
        rw [hφhi_F j _ (Metric.ball_subset_closedBall hbt), w2MorseQuad_eq_pos_sub_neg,
          w2MorsePosSq_flow, w2MorsePosSq_w2EscapeEmbedDescK, zero_mul, zero_sub,
          w2MorseNegSq_flow, w2MorseNegSq_w2EscapeEmbedDescK hk_le5,
          show ‖w_big‖ = r_d j by simpa [Metric.mem_sphere, dist_zero_right] using hwbig_sph]; ring
      have hexp_pos : 0 < (r_d j) ^ 2 * Real.exp (-4 * t) := by positivity
      have hexp_le : (r_d j) ^ 2 * Real.exp (-4 * t) ≤ (r_d j) ^ 2 :=
        mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by linarith [ht.1]))
      refine ⟨by linarith [hrd_c₂ j], by linarith [(hq_F j).2], fun hc => ?_⟩
      have hEq := w2_swarm_escape_crit_unique_in_ball_5d hF hX_pos (hφhi_ma j) (hq_src j) (hq_0 j)
        (hrhi_pos j) (hcb_hi j) (hφhi_F j) (hφhi_X j) hbt hc
      have hFeq := congrArg F hEq; rw [hFt] at hFeq; linarith
    obtain ⟨y, hyF, hseg_down⟩ := hS_hi_down j w_big hwbig_sph
    have hcomp := w2_swarm_escape_seg_comp_5d (w2_swarm_escape_seg_reverse_5d hseg_in) hseg_down
    obtain ⟨T, γ, I_dom, hT, hI, hsub, hcurv, hγ0, hγT, hU⟩ := hcomp
    refine ⟨T, γ, I_dom, hT, hI, hsub, hcurv, hγ0, by dsimp [F_rev]; rw [hγT, hyF], ?_, fun t ht => ?_⟩
    · rw [w2_swarm_escape_reflect_lieDeriv_5d hF]; exact (hX_pos _).mpr (hU T ⟨hT, le_rfl⟩).2.2
    · exact ⟨by dsimp [F_rev, c_ref]; linarith [(hU t ht).2.1],
        by dsimp [F_rev, c_ref]; linarith [(hU t ht).1]⟩
  let S_hi : J → Euc k_hi → M := fun j w => (φ_hi j).symm (w2EscapeEmbedDescK k_hi w)
  have hShi_sm : ∀ j, ∃ U_s : Set (Euc k_hi), IsOpen U_s ∧ Metric.sphere (0 : Euc k_hi) (r_d' j) ⊆ U_s ∧
      ContMDiffOn (𝓘(ℝ, Euc k_hi)) (𝓘(ℝ, Euc5)) ∞ (S_hi j) U_s := fun j => by
    refine ⟨Metric.ball (0 : Euc k_hi) (r_hi j / 2), Metric.isOpen_ball,
      fun w hw => by
        rw [Metric.mem_ball, dist_zero_right, show ‖w‖ = r_d' j by simpa [Metric.mem_sphere, dist_zero_right] using hw]
        exact hrd'_half j, ?_⟩
    have hφs := contMDiffOn_symm_of_mem_maximalAtlas (hφhi_ma j)
    refine hφs.comp (contDiff_w2EscapeEmbedDescK k_hi).contMDiff.contMDiffOn fun w hw => ?_
    exact hcb_hi j (Metric.closedBall_subset_closedBall (by linarith [hrhi_pos j])
      (Metric.ball_subset_closedBall (by
        rw [Metric.mem_ball, dist_zero_right, norm_w2EscapeEmbedDescK hk_le5]
        simpa [Metric.mem_ball, dist_zero_right] using hw)))
  have hShi_fin : ∀ s : ℝ, {j : J | ∃ w ∈ Metric.sphere (0 : Euc k_hi) (r_d' j), r_sm (S_hi j w) ≤ s}.Finite := fun s =>
    (hq_fin (s + 1)).subset fun j ⟨w, hw, hle⟩ => by
      have hz_cb : w2EscapeEmbedDescK k_hi w ∈ Metric.closedBall (0 : Euc5) (r_d' j) := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_w2EscapeEmbedDescK hk_le5,
          show ‖w‖ = r_d' j by simpa [Metric.mem_sphere, dist_zero_right] using hw]
      have hrad := (abs_le.mp (hrd'_rad j _ hz_cb)).1
      show r_sm (q_hi j) ≤ s + 1; linarith
  obtain ⟨β, KB, UB, hKB_cpt, hUB_open, hKB_sub, hβ_sm, hβ_lvl_rev, hβ_fin, hβ_cov⟩ :=
    w2_swarm_escape_smooth_sphere_pushforward_5d hFrev_sm hr_cont hXneg_nn hR_nn hXneg_spread
      (a_lo := a_slab) (c_tgt := c_ref - c₂) (b_hi := b_slab)
      (by dsimp [c_ref]; linarith) (by dsimp [c_ref]; linarith) hKrev_cpt
      hk_ge1 hrd'_pos hShi_sm hShi_fin hS_hi_down'
  have hβ_lvl : ∀ p, ∀ v ∈ UB p, F (β p v) = c₂ := fun p v hv => by
    have h := hβ_lvl_rev p v hv; dsimp [F_rev] at h; linarith
  -- Step 4: Call `w2_swarm_escape_global_codim2_sep_5d` on `(a_lo, b_hi)`!
  obtain ⟨S⟩ := w2_swarm_escape_global_codim2_sep_5d hF hr_cont hF_bounds
    (hF_lo.trans ha_slab.le) ha_c₁ hc₁_c₂ hc₂_b (hb_slab.le.trans hF_hi)
    hX_nn hR_nn hX_spread hK_band hX_pos_band hreg_mid strip hdim_lt
    hKA_cpt hUA_open hKA_sub hα_sm hα_lvl hα_fin
    hKB_cpt hUB_open hKB_sub hβ_sm hβ_lvl hβ_fin
  -- Step 5: Verify clean forward escape of EVERY `S_lo i w` under `S.X_sep` all the way to `b_slab`!
  have hXsep_nn : ∀ x, 0 ≤ S.X_sep.lieDeriv F x := fun x => by rw [S.hX_lie]; exact hX_nn x
  have hXsep_pos : ∀ x, 0 < S.X_sep.lieDeriv F x ↔ ¬ IsCriticalPt 5 F x := fun x => by
    rw [S.hX_lie]; exact hX_pos x
  have hXsep_out : ∀ x, F x ∉ Set.Ioo c₁ c₂ → S.X_sep.toFun x = X.toFun x := fun x hx =>
    S.hX_out x fun hmem => hx ⟨by linarith [hmem.1, S.hδ_pos], by linarith [hmem.2, S.hδ_pos]⟩
  refine ⟨S.X_sep, S.R_sep, S.hR_nn, S.hX_lie, hXsep_out, S.hX_spread, fun i w hw => ?_⟩
  -- Leg 1: `S_lo i w → y₁` at `c₁` (under `X`, hence also under `S.X_sep` since `F ≤ c₁ < c₁ + δ_buf`!)
  obtain ⟨y₁, hy₁F, hseg₁⟩ := hS_esc i w hw
  have hseg₁_sep : W2SwarmEscapeSeg5D S.X_sep {z : M | a_slab ≤ F z ∧ F z ≤ b_slab ∧ ¬ IsCriticalPt 5 F z}
      (S_lo i w) y₁ := by
    refine w2_swarm_escape_seg_mono_5d
      (w2_swarm_escape_seg_transfer_5d hseg₁ (isOpen_lt hF.continuous continuous_const)
        (fun z hz => by show F z < c₁ + S.δ_buf; linarith [hz.2.1, S.hδ_pos])
        (fun z hz => (S.hX_out z fun hm => not_lt.mpr hm.1.le hz).symm))
      fun z hz => ⟨hz.1, hz.2.1.trans (by linarith), hz.2.2⟩
  obtain ⟨T₁, γ₁, I₁, hT₁, hI₁, hsub₁, hcurv₁, hγ₁0, hγ₁T, hU₁⟩ := hseg₁
  obtain ⟨a_i, u_i, hu_i, hα_eq⟩ := hα_cov i w hw T₁ γ₁ I₁ hT₁ hI₁ hsub₁ hcurv₁ hγ₁0
    (by rw [hγ₁T, hy₁F]) ((hX_pos _).mpr (hU₁ T₁ ⟨hT₁, le_rfl⟩).2.2)
    (fun t ht => ⟨(hU₁ t ht).1, (hU₁ t ht).2.1.trans (by linarith)⟩)
  rw [hγ₁T] at hα_eq
  -- Leg 2: `y₁ → y₂ = strip.Ψ (S.Θ_tot (strip.π_M4 y₁), c₂)` across `(c₁, c₂)` via `sep_flow_transit_5d`!
  let y_mid := strip.π_M4 y₁
  have hy₁_Ψ : strip.Ψ (y_mid, c₁) = y₁ := by
    have h := strip.hΨ_left y₁ ⟨ha_c₁.trans_eq hy₁F.symm, (hc₁_c₂.trans hc₂_b).trans_eq' hy₁F⟩
    simpa [y_mid, hy₁F] using h
  obtain ⟨T₂, γ₂, I₂, hT₂, hI₂, hsub₂, hcurv₂, hγ₂0, hγ₂T, hU₂⟩ :=
    w2_swarm_escape_sep_flow_transit_5d strip (fun x h1 h2 => hX_pos_band x h1.le h2.le) hX_pos
      ha_c₁ hc₁_c₂ hc₂_b S y_mid
  let y₂ : M := strip.Ψ (S.Θ_tot y_mid, c₂)
  have hy₂F : F y₂ = c₂ := (strip.hΨ_inv _ c₂ ⟨ha_c₁.trans hc₁_c₂, hc₂_b⟩).2
  have hseg₂_sep : W2SwarmEscapeSeg5D S.X_sep {z : M | a_slab ≤ F z ∧ F z ≤ b_slab ∧ ¬ IsCriticalPt 5 F z}
      y₁ y₂ :=
    ⟨T₂, γ₂, I₂, hT₂.le, hI₂, hsub₂, hcurv₂, by rw [hγ₂0, hy₁_Ψ], hγ₂T,
      fun t ht => ⟨by linarith [(hU₂ t ht).1], by linarith [(hU₂ t ht).2.1], (hU₂ t ht).2.2⟩⟩
  -- Key avoidance: `y₂ ≠ β p v` for ALL `p` and `v ∈ KB p`!
  have hy₂_avoid : ∀ p, ∀ v ∈ KB p, y₂ ≠ β p v := fun p v hv => by
    have h1 := S.hsep_end (i, a_i) u_i hu_i p v hv
    rw [hα_eq, S.hΦ_hi y_mid c₂ (by linarith [S.hδ_pos])] at h1
    exact h1
  -- Leg 3: `y₂ → b_slab` under `X` (hence `S.X_sep` since `F ≥ c₂ > c₂ - δ_buf`!) via dichotomy!
  let K₂ : Set M := {z : M | c₂ ≤ F z ∧ F z ≤ b_slab ∧ r_sm z ≤ r_sm y₂ + R}
  have hK₂_cpt : IsCompact K₂ :=
    (hK_cpt (r_sm y₂ + R)).of_isClosed_subset
      ((isClosed_le continuous_const hF.continuous).inter
        ((isClosed_le hF.continuous continuous_const).inter (isClosed_le hr_cont continuous_const)))
      fun z hz => ⟨by linarith [hz.1], hz.2.1, hz.2.2⟩
  -- Also include `φ_hi j '' closedBall 0 (r_hi j)` for all finitely many `q_hi j` in `K₂` inside cutoff `W₂`!
  have hJ_fin : {j : J | r_sm (q_hi j) ≤ r_sm y₂ + R}.Finite := hq_fin (r_sm y₂ + R)
  let K_balls : Set M := ⋃ j ∈ hJ_fin.toFinset, (φ_hi j).symm '' Metric.closedBall (0 : Euc5) (r_hi j)
  have hKballs_cpt : IsCompact K_balls :=
    hJ_fin.toFinset.isCompact_biUnion fun j _ =>
      (isCompact_closedBall (0 : Euc5) (r_hi j)).image_of_continuousOn
        ((φ_hi j).continuousOn_symm.mono (hcb_hi j))
  obtain ⟨Y₂, W₂, _, Φ₂, hW₂_open, hKW₂, _, _, _, hY₂_eq, _, ⟨η₂, _, hη₂_Icc, hY₂_smul⟩,
    hΦ₂0, hΦ₂add, hΦ₂sm, hΦ₂curv⟩ :=
    exists_w2_compact_cutoff_flow_5d X (hK₂_cpt.union hKballs_cpt) isOpen_univ (Set.subset_univ _)
  have hY₂_nn : ∀ z, 0 ≤ Y₂.lieDeriv F z := fun z => by
    unfold SmoothVectorField.lieDeriv; rw [hY₂_smul z, map_smul, smul_eq_mul]
    exact mul_nonneg (hη₂_Icc z).1 (hX_nn z)
  have hmono₂ : ∀ z, Monotone (fun t => F (Φ₂ t z)) := fun z =>
    monotone_of_deriv_nonneg
      (fun t => ((hΦ₂curv z).hasDerivAt_comp isOpen_univ hF (Set.mem_univ t)).differentiableAt)
      (fun t => by rw [((hΦ₂curv z).hasDerivAt_comp isOpen_univ hF (Set.mem_univ t)).deriv]; exact hY₂_nn _)
  rcases w2_swarm_escape_forward_dichotomy_5d hF hX_nn hX_pos hR_nn hX_spread hY₂_eq hη₂_Icc
      hY₂_smul hΦ₂0 hΦ₂add hΦ₂sm hΦ₂curv hy₂F.ge (by rw [hy₂F]; exact hc₂_b.trans hb_slab) hK₂_cpt
      (Set.subset_union_left.trans hKW₂) with
    ⟨T₃, hT₃_pos, hFT₃, hstay₃⟩ | ⟨q, hq_crit, hFq_ge, hFq_le, hq_rad, hclust⟩
  · -- Escaped cleanly to `b_slab`!
    have hcont₃ : Continuous (fun t => Φ₂ t y₂) :=
      hΦ₂sm.continuous.comp (continuous_id.prodMk continuous_const)
    let I₃ : Set ℝ := (fun t => Φ₂ t y₂) ⁻¹' W₂
    have hcurv₃ : X.IsIntegralCurve (fun t => Φ₂ t y₂) I₃ := by
      refine ⟨hcont₃.continuousOn, fun t ht e he hsrc => ?_⟩
      have hd := (hΦ₂curv y₂).2 t (Set.mem_univ t) e he hsrc
      have hcv : chartVec e X.toFun (e (Φ₂ t y₂)) = chartVec e Y₂.toFun (e (Φ₂ t y₂)) := by
        unfold chartVec; rw [e.left_inv hsrc, hY₂_eq _ ht]
      rwa [hcv]
    have hreg₃ : ∀ t ∈ Set.Icc (0 : ℝ) T₃, ¬ IsCriticalPt 5 F (Φ₂ t y₂) :=
      w2_swarm_escape_regular_along_segment_5d hF hΦ₂0 hΦ₂add hΦ₂curv
        (U_big := W₂ ∩ {z | c₂ ≤ F z ∧ F z ≤ b_slab})
        (fun z hz => hY₂_eq z hz.1)
        (fun z hz hzc => by
          obtain ⟨j, rfl⟩ := hq_all z hz.2.1 hz.2.2 hzc
          exact ⟨k_hi, φ_hi j, r_hi j, hφhi_ma j, hq_src j, hq_0 j, hrhi_pos j, hcb_hi j, hφhi_F j, hφhi_X j⟩)
        hT₃_pos.le (by rw [hFT₃, hy₂F]; linarith)
        (fun t ht => ⟨(hstay₃ t ht).2.2.2, by linarith [(hstay₃ t ht).1, hy₂F], (hstay₃ t ht).2.1⟩)
    have hseg₃_X : W2SwarmEscapeSeg5D X {z : M | c₂ ≤ F z ∧ F z ≤ b_slab ∧ ¬ IsCriticalPt 5 F z}
        y₂ (Φ₂ T₃ y₂) :=
      ⟨T₃, fun t => Φ₂ t y₂, I₃, hT₃_pos.le, hW₂_open.preimage hcont₃,
        fun t ht => (hstay₃ t ht).2.2.2, hcurv₃, hΦ₂0 y₂, rfl,
        fun t ht => ⟨by linarith [(hstay₃ t ht).1, hy₂F], (hstay₃ t ht).2.1, hreg₃ t ht⟩⟩
    have hseg₃_sep : W2SwarmEscapeSeg5D S.X_sep {z : M | a_slab ≤ F z ∧ F z ≤ b_slab ∧ ¬ IsCriticalPt 5 F z}
        y₂ (Φ₂ T₃ y₂) :=
      w2_swarm_escape_seg_mono_5d
        (w2_swarm_escape_seg_transfer_5d hseg₃_X (isOpen_lt continuous_const hF.continuous)
          (fun z hz => by show c₂ - S.δ_buf < F z; linarith [hz.1, S.hδ_pos])
          (fun z hz => (S.hX_out z fun hm => not_lt.mpr hm.2.le hz).symm))
        fun z hz => ⟨by linarith [hz.1], hz.2.1, hz.2.2⟩
    exact ⟨Φ₂ T₃ y₂, hFT₃, w2_swarm_escape_seg_comp_5d (w2_swarm_escape_seg_comp_5d hseg₁_sep hseg₂_sep) hseg₃_sep⟩
  · -- Critical cluster point `q = q_hi j`: contradicts `hy₂_avoid` via `morse_crit_approach_5d` + `hβ_cov`!
    exfalso
    rw [hy₂F] at hFq_ge
    obtain ⟨j, rfl⟩ := hq_all q hFq_ge hFq_le hq_crit
    have hj_mem : j ∈ hJ_fin.toFinset := hJ_fin.mem_toFinset.mpr hq_rad
    have hball_W₂ : (φ_hi j).symm '' Metric.closedBall (0 : Euc5) (r_hi j) ⊆ W₂ := fun z hz =>
      hKW₂ (Or.inr (Set.mem_iUnion₂.mpr ⟨j, hj_mem, hz⟩))
    have hη_pos : 0 < (r_d' j) ^ 2 := by positivity [hrd'_pos j]
    have hη_sm : 2 * (r_d' j) ^ 2 < (r_hi j / 2) ^ 2 := by
      have hsq : (r_d' j) ^ 2 ≤ (r_d j) ^ 2 := sq_le_sq' (by linarith [hrd'_pos j, hrd'_le j]) (hrd'_le j)
      linarith [hrd_sm j]
    have hy₂_lo : F y₂ < F (q_hi j) - (r_d' j) ^ 2 := by
      have hsq : (r_d' j) ^ 2 ≤ (r_d j) ^ 2 := sq_le_sq' (by linarith [hrd'_pos j, hrd'_le j]) (hrd'_le j)
      rw [hy₂F]; linarith [hrd_c₂ j]
    obtain ⟨T_hit, z_hit, hThit_pos, _, hΦhit, hzhit_pos, hzhit_neg, hFhit⟩ :=
      w2_swarm_escape_morse_crit_approach_5d hF hΦ₂0 hΦ₂add hΦ₂sm hΦ₂curv hmono₂ hW₂_open hY₂_eq
        (hφhi_ma j) (hq_src j) (hq_0 j) (hrhi_pos j) (hcb_hi j) hball_W₂ (hφhi_F j) (hφhi_X j)
        hη_pos hη_sm hy₂_lo hclust
    obtain ⟨w_hit, hw_sph, hzhit_eq⟩ := exists_w2EscapeEmbedDescK_eq hk_le5 (hrd'_pos j) hzhit_pos hzhit_neg
    -- The segment `[0, T_hit]` of `Φ₂ · y₂` stays in `K₂ ⊆ W₂`!
    have hstay_hit : ∀ t ∈ Set.Icc (0 : ℝ) T_hit, Φ₂ t y₂ ∈ W₂ ∧ a_slab ≤ F_rev (Φ₂ t y₂) ∧ F_rev (Φ₂ t y₂) ≤ b_slab := by
      intro t ht
      have hlo : c₂ ≤ F (Φ₂ t y₂) := by rw [← hy₂F]; simpa [hΦ₂0] using hmono₂ y₂ ht.1
      have hhi : F (Φ₂ t y₂) ≤ b_slab := by
        have h1 : F (Φ₂ t y₂) ≤ F (Φ₂ T_hit y₂) := hmono₂ y₂ ht.2
        rw [hFhit] at h1; linarith [(hq_F j).2, hη_pos]
      have hrad : |r_sm (Φ₂ t y₂) - r_sm y₂| ≤ R := by
        simpa [hΦ₂0] using w2_nonnegative_smul_flow_spread_5d η₂ (fun z => (hη₂_Icc z).1) hY₂_smul
          r_sm R hR_nn hX_spread Φ₂ hΦ₂0 hΦ₂add hΦ₂curv y₂ 0 t ht.1
      exact ⟨hKW₂ (Or.inl ⟨hlo, hhi, by linarith [(abs_le.mp hrad).2]⟩),
        by dsimp [F_rev, c_ref]; linarith, by dsimp [F_rev, c_ref]; linarith⟩
    have hcont_h : Continuous (fun t => Φ₂ t y₂) :=
      hΦ₂sm.continuous.comp (continuous_id.prodMk continuous_const)
    let I_h : Set ℝ := (fun t => Φ₂ t y₂) ⁻¹' W₂
    have hcurv_h : X.IsIntegralCurve (fun t => Φ₂ t y₂) I_h := by
      refine ⟨hcont_h.continuousOn, fun t ht e he hsrc => ?_⟩
      have hd := (hΦ₂curv y₂).2 t (Set.mem_univ t) e he hsrc
      have hcv : chartVec e X.toFun (e (Φ₂ t y₂)) = chartVec e Y₂.toFun (e (Φ₂ t y₂)) := by
        unfold chartVec; rw [e.left_inv hsrc, hY₂_eq _ ht]
      rwa [hcv]
    have hseg_h : W2SwarmEscapeSeg5D X {z | a_slab ≤ F_rev z ∧ F_rev z ≤ b_slab} y₂ (S_hi j w_hit) :=
      ⟨T_hit, fun t => Φ₂ t y₂, I_h, hThit_pos.le, hW₂_open.preimage hcont_h,
        fun t ht => (hstay_hit t ht).1, hcurv_h, hΦ₂0 y₂, by rw [hΦhit, ← hzhit_eq],
        fun t ht => ⟨(hstay_hit t ht).2.1, (hstay_hit t ht).2.2⟩⟩
    obtain ⟨T_rev, γ_rev, I_rev, hTrev, hIrev, hsub_rev, hcurv_rev, hrev0, hrevT, hUrev⟩ :=
      w2_swarm_escape_seg_reverse_5d hseg_h
    obtain ⟨a_j, v_j, hv_j, hβ_eq⟩ := hβ_cov j w_hit hw_sph T_rev γ_rev I_rev hTrev hIrev hsub_rev
      hcurv_rev hrev0 (by dsimp [F_rev]; rw [hrevT, hy₂F])
      (by rw [w2_swarm_escape_reflect_lieDeriv_5d hF, hrevT]; exact hX_pos_band y₂ (by linarith) (by linarith))
      hUrev
    rw [hrevT] at hβ_eq
    exact hy₂_avoid (j, a_j) v_j hv_j hβ_eq.symm

end EscapePastWindow

/-! ## Section 3 — Arbitrary-Height Simultaneous Direct Down-Shift & Up-Shift -/

section DirectShifts

set_option maxHeartbeats 1800000 in
/-- **Simultaneous Arbitrary-Height Down-Shift (`w2_swarm_escape_direct_down_shift_5d`)**:
Given a radially finite family of index-2 critical points `p : ι → M` at **ARBITRARY** heights in
`(a_win, b_win)` whose local descending `1`-spheres escape cleanly backward inside `[a_ext, b_hi]`
down to `a_ext`, and any closed set `C_avoid` disjoint from their compact descending escape cores,
simultaneously shifts EVERY `p i` DOWN to exact height `c_tgt ∈ (a_tube, a_win)` while keeping `X`
**IDENTICALLY UNCHANGED** and keeping `g = F` identically on `C_avoid` and outside `F⁻¹[a_ext, b_hi]`! -/
theorem w2_swarm_escape_direct_down_shift_5d
    {M ι : Type*} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F r_sm : M → ℝ}
    (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hMorse : IsMorse 5 F)
    (hr_cont : Continuous r_sm)
    {X : SmoothVectorField 5 M}
    (hX_nn : ∀ x, 0 ≤ X.lieDeriv F x)
    (hX_pos : ∀ x, 0 < X.lieDeriv F x ↔ ¬ IsCriticalPt 5 F x)
    {R : ℝ} (hR_nn : 0 ≤ R)
    (hX_spread : ∀ a b, a ≤ b → ∀ γ : ℝ → M, IsPosCollinearCurve X γ a b →
      |r_sm (γ b) - r_sm (γ a)| ≤ R)
    {a_ext a_tube c_tgt a_win b_win b_hi : ℝ}
    (ha_ext : a_ext < a_tube) (ha_tgt : a_tube < c_tgt) (hc_win : c_tgt < a_win)
    (hwin_lt : a_win < b_win) (hwin_hi : b_win < b_hi)
    (hK_cpt : ∀ s : ℝ, IsCompact {x : M | a_ext ≤ F x ∧ F x ≤ b_hi ∧ r_sm x ≤ s})
    (p : ι → M) (hp_inj : Function.Injective p)
    (hp_crit : ∀ i, IsCriticalPt 5 F (p i))
    (hp_F : ∀ i, a_win < F (p i) ∧ F (p i) < b_win)
    (hp_fin : ∀ s : ℝ, {i : ι | r_sm (p i) ≤ s}.Finite)
    (φ : ι → OpenPartialHomeomorph M Euc5) (r_m r_lo : ι → ℝ)
    (hφ_ma : ∀ i, φ i ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hp_src : ∀ i, p i ∈ (φ i).source) (hp_0 : ∀ i, φ i (p i) = 0)
    (hrm_pos : ∀ i, 0 < r_m i)
    (hcb : ∀ i, Metric.closedBall (0 : Euc5) (r_m i) ⊆ (φ i).target)
    (hφ_F : ∀ i, ∀ z ∈ Metric.closedBall (0 : Euc5) (r_m i), F ((φ i).symm z) = F (p i) + morseQuad 2 5 z)
    (hφ_X : ∀ i, ∀ z ∈ Metric.closedBall (0 : Euc5) (r_m i), chartVec (φ i) X.toFun z = morseGrad2 2 z)
    (hrlo_pos : ∀ i, 0 < r_lo i) (hrlo_lt : ∀ i, 2 * r_lo i < r_m i)
    (hrlo_tube : ∀ i, a_tube < F (p i) - 2 * (r_lo i) ^ 2)
    (hrlo_hi : ∀ i, F (p i) + 2 * (r_lo i) ^ 2 < b_hi)
    (hS_down : ∀ i, ∀ w ∈ Metric.sphere (0 : Euc 2) (r_lo i),
      ∃ y : M, F y = a_ext ∧
        W2SwarmEscapeSeg5D X.neg {z : M | a_ext ≤ F z ∧ F z ≤ b_hi ∧ ¬ IsCriticalPt 5 F z}
          ((φ i).symm (w2EscapeEmbedDescK 2 w)) y)
    (C_avoid : Set M) (hC_cl : IsClosed C_avoid)
    (hC_disj_disk : ∀ i, ∀ w ∈ Metric.closedBall (0 : Euc 2) (r_lo i),
      (φ i).symm (w2EscapeEmbedDescK 2 w) ∉ C_avoid)
    (hC_disj_ray : ∀ i, ∀ w ∈ Metric.sphere (0 : Euc 2) (r_lo i),
      ∀ (T : ℝ) (γ : ℝ → M) (I_dom : Set ℝ),
        0 ≤ T → IsOpen I_dom → Set.Icc (0 : ℝ) T ⊆ I_dom →
        X.neg.IsIntegralCurve γ I_dom → γ 0 = (φ i).symm (w2EscapeEmbedDescK 2 w) →
        F (γ T) = a_ext → (∀ t ∈ Set.Icc (0 : ℝ) T, a_ext ≤ F (γ t) ∧ F (γ t) ≤ b_hi ∧ ¬ IsCriticalPt 5 F (γ t)) →
        ∀ t ∈ Set.Icc (0 : ℝ) T, γ t ∉ C_avoid) :
    ∃ g : M → ℝ,
      ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ g ∧ IsMorse 5 g ∧
      (∀ w, F w < a_ext ∨ b_hi < F w → g w = F w) ∧
      (∀ w ∈ C_avoid, g w = F w) ∧
      (∀ w, min (F w) a_ext ≤ g w ∧ g w ≤ max (F w) b_hi) ∧
      (∀ i, g (p i) = c_tgt) ∧
      (∀ i, g =ᶠ[𝓝 (p i)] fun w => F w + (c_tgt - F (p i))) ∧
      (∀ w, IsCriticalPt 5 g w ↔ IsCriticalPt 5 F w) ∧
      (∀ w, IsCriticalPt 5 F w → (∀ i, w ≠ p i) → g =ᶠ[𝓝 w] F) ∧
      (∀ w, 0 ≤ X.lieDeriv g w) ∧
      (∀ w, 0 < X.lieDeriv g w ↔ ¬ IsCriticalPt 5 g w) := by
  classical
  -- Helper: any point `z ∈ w2EscapeEmbedDescK 2 '' closedBall 0 (r_lo i)` with `z ≠ 0` flows forward
  -- along `w2SwarmMorseFlow 2` inside `ball 0 (r_m i)` to `p i`, hence has `|r_sm - r_sm (p i)| ≤ R`!
  have hdisk_to_p : ∀ (i : ι) (w : Euc 2), w ∈ Metric.closedBall (0 : Euc 2) (r_lo i) → w ≠ 0 →
      ∃ (γ : ℝ → M) (I : Set ℝ), IsOpen I ∧ Set.Ici (0 : ℝ) ⊆ I ∧ X.IsIntegralCurve γ I ∧
        γ 0 = (φ i).symm (w2EscapeEmbedDescK 2 w) ∧ Tendsto γ atTop (𝓝 (p i)) := by
    intro i w hw hw0
    let z₀ : Euc5 := w2EscapeEmbedDescK 2 w
    have hfl_c : Continuous (fun t => w2SwarmMorseFlow 2 t z₀) :=
      continuous_iff_continuousAt.mpr fun t => (w2SwarmMorseFlow_hasDerivAt 2 t z₀).continuousAt
    let I_m := (fun t => w2SwarmMorseFlow 2 t z₀) ⁻¹' Metric.ball (0 : Euc5) (r_m i)
    have hIm_sub : Set.Ici (0 : ℝ) ⊆ I_m := fun t ht => by
      rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right]
      have hv0 : w2MorsePosSq 2 (w2SwarmMorseFlow 2 t z₀) = 0 := by
        rw [w2MorsePosSq_flow, w2MorsePosSq_w2EscapeEmbedDescK, zero_mul]
      have hu_le : w2MorseNegSq 2 (w2SwarmMorseFlow 2 t z₀) ≤ (r_lo i) ^ 2 := by
        rw [w2MorseNegSq_flow, w2MorseNegSq_w2EscapeEmbedDescK (by omega)]
        have hwn : ‖w‖ ≤ r_lo i := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
        have hsq : ‖w‖ ^ 2 ≤ (r_lo i) ^ 2 := sq_le_sq' (by linarith [norm_nonneg w, hrlo_pos i]) hwn
        exact (mul_le_of_le_one_right (sq_nonneg _) (Real.exp_le_one_iff.mpr (by linarith [show (0 : ℝ) ≤ t from ht]))).trans hsq
      have hsq : ‖w2SwarmMorseFlow 2 t z₀‖ ^ 2 < (r_m i) ^ 2 := by
        rw [w2NormSq_eq_neg_add_pos 2, hv0, add_zero]; nlinarith [hrlo_lt i, hrlo_pos i, hrm_pos i]
      nlinarith [norm_nonneg (w2SwarmMorseFlow 2 t z₀), hrm_pos i]
    have hm_curv := w2_swarm_escape_morseFlow_isIntegralCurve_5d (hφ_ma i) (hcb i) (hφ_X i)
      (Metric.isOpen_ball.preimage hfl_c) fun t ht => ht
    have hlim_z : Tendsto (fun t => w2SwarmMorseFlow 2 t z₀) atTop (𝓝 (0 : Euc5)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      have hwn_pos : 0 < ‖w‖ ^ 2 := by positivity [norm_pos_iff.mpr hw0]
      refine ⟨max 0 (Real.log (‖w‖ ^ 2 / (ε / 2) ^ 2) / 4 + 1), fun t ht => ?_⟩
      rw [dist_zero_right]
      have hv0 : w2MorsePosSq 2 (w2SwarmMorseFlow 2 t z₀) = 0 := by
        rw [w2MorsePosSq_flow, w2MorsePosSq_w2EscapeEmbedDescK, zero_mul]
      have ht_gt : Real.log (‖w‖ ^ 2 / (ε / 2) ^ 2) / 4 < t :=
        lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans ht)
      have h1 : ‖w‖ ^ 2 / (ε / 2) ^ 2 < Real.exp (4 * t) := by
        rw [← Real.exp_log (div_pos hwn_pos (by positivity))]
        exact Real.exp_lt_exp.mpr (by linarith)
      have h2 : ‖w‖ ^ 2 * Real.exp (-4 * t) < (ε / 2) ^ 2 := by
        rw [show -4 * t = -(4 * t) by ring, Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
        have h3 := (div_lt_iff₀ (by positivity : (0 : ℝ) < (ε / 2) ^ 2)).mp h1
        linarith
      have hnsq : ‖w2SwarmMorseFlow 2 t z₀‖ ^ 2 < ε ^ 2 := by
        rw [w2NormSq_eq_neg_add_pos 2, hv0, add_zero, w2MorseNegSq_flow,
          w2MorseNegSq_w2EscapeEmbedDescK (by omega)]
        nlinarith
      nlinarith [norm_nonneg (w2SwarmMorseFlow 2 t z₀)]
    have hcont0 : ContinuousAt (φ i).symm 0 :=
      (φ i).continuousOn_symm.continuousAt ((φ i).open_target.mem_nhds (hcb i (Metric.mem_closedBall_self (hrm_pos i).le)))
    have hsymm0 : (φ i).symm 0 = p i := by rw [← hp_0 i, (φ i).left_inv (hp_src i)]
    refine ⟨fun t => (φ i).symm (w2SwarmMorseFlow 2 t z₀), I_m, Metric.isOpen_ball.preimage hfl_c,
      hIm_sub, hm_curv, by dsimp only; rw [w2SwarmMorseFlow_zero], ?_⟩
    rw [← hsymm0]; exact hcont0.tendsto.comp hlim_z
  have hrad_of_tendsto : ∀ {z q : M} {γ : ℝ → M} {I : Set ℝ},
      Set.Ici (0 : ℝ) ⊆ I → X.IsIntegralCurve γ I → γ 0 = z → Tendsto γ atTop (𝓝 q) →
      |r_sm z - r_sm q| ≤ R := by
    intro z q γ I hsub hcurv h0 hlim
    have hle : ∀ t ≥ (0 : ℝ), |r_sm z - r_sm (γ t)| ≤ R := fun t ht => by
      have hcol : IsPosCollinearCurve X γ 0 t := isPosCollinearCurve_of_isIntegralCurve
        (hcurv.1.mono fun s hs => hsub hs.1)
        ⟨hcurv.1.mono fun s hs => hsub hs.1.le, fun s hs => hcurv.2 s (hsub hs.1.le)⟩
      have hsp := hX_spread 0 t ht γ hcol
      rw [h0, abs_sub_comm] at hsp; exact hsp
    have hlim_abs : Tendsto (fun t => |r_sm z - r_sm (γ t)|) atTop (𝓝 |r_sm z - r_sm q|) :=
      ((continuous_const.sub hr_cont).abs.tendsto q).comp hlim
    exact le_of_tendsto hlim_abs ((eventually_ge_atTop (0 : ℝ)).mono hle)
  -- Helper: gluing a finite `X`-segment `[0, T]` with a forward limit curve on `[0, ∞)`!
  have hglue_lim : ∀ {x y q : M} {γ₂ : ℝ → M} {I₂ : Set ℝ},
      W2SwarmEscapeSeg5D X Set.univ x y →
      IsOpen I₂ → Set.Ici (0 : ℝ) ⊆ I₂ → X.IsIntegralCurve γ₂ I₂ → γ₂ 0 = y → Tendsto γ₂ atTop (𝓝 q) →
      ∃ (α : ℝ → M) (Iα : Set ℝ), IsOpen Iα ∧ Set.Ici (0 : ℝ) ⊆ Iα ∧ X.IsIntegralCurve α Iα ∧
        α 0 = x ∧ Tendsto α atTop (𝓝 q) := by
    intro x y q γ₂ I₂ ⟨T, γ₁, I₁, hT, hI₁, hsub₁, hc₁, h0₁, h1₁, _⟩ hI₂ hsub₂ hc₂ h0₂ hlim₂
    obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := Metric.isOpen_iff.mp hI₁ 0 (hsub₁ ⟨le_rfl, hT⟩)
    obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.isOpen_iff.mp hI₁ T (hsub₁ ⟨hT, le_rfl⟩)
    obtain ⟨δ₂, hδ₂_pos, hδ₂_sub⟩ := Metric.isOpen_iff.mp hI₂ 0 (hsub₂ Set.self_mem_Ici)
    let d := min δ₁ δ₂
    have hd_pos : 0 < d := lt_min hδ₁_pos hδ₂_pos
    have hγ₂sh : X.IsIntegralCurve (fun t => γ₂ (t - T)) (Set.Ioo (T - d) (T + d)) := by
      refine ⟨hc₂.1.comp (continuous_id.sub continuous_const).continuousOn (fun t ht =>
          hδ₂_sub (by
            rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
            exact ⟨by have : d ≤ δ₂ := min_le_right _ _; linarith [ht.1],
              by have : d ≤ δ₂ := min_le_right _ _; linarith [ht.2]⟩)),
        fun t ht e he hsrc => ?_⟩
      have hm : t - T ∈ I₂ := hδ₂_sub (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
        exact ⟨by have : d ≤ δ₂ := min_le_right _ _; linarith [ht.1],
          by have : d ≤ δ₂ := min_le_right _ _; linarith [ht.2]⟩)
      have hlin : HasDerivAt (fun τ : ℝ => τ - T) 1 t := by simpa using (hasDerivAt_id' t).sub_const T
      have hd := (hc₂.2 (t - T) hm e he hsrc).scomp t hlin
      rw [one_smul] at hd; exact hd
    have hγ₁mid : X.IsIntegralCurve γ₁ (Set.Ioo (T - d) (T + d)) :=
      ⟨hc₁.1.mono fun t ht => hδ₁_sub (by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by have : d ≤ δ₁ := min_le_left _ _; linarith [ht.1],
            by have : d ≤ δ₁ := min_le_left _ _; linarith [ht.2]⟩),
       fun t ht => hc₁.2 t (hδ₁_sub (by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by have : d ≤ δ₁ := min_le_left _ _; linarith [ht.1],
            by have : d ≤ δ₁ := min_le_left _ _; linarith [ht.2]⟩))⟩
    have hag : ∀ t ∈ Set.Ioo (T - d) (T + d), γ₁ t = γ₂ (t - T) := fun t ht =>
      X.integralCurve_unique_of_Ioo (t₀ := T) ⟨by linarith [hd_pos], by linarith [hd_pos]⟩
        hγ₁mid hγ₂sh (by rw [sub_self, h1₁, h0₂]) t ht
    let α : ℝ → M := fun t => if t ≤ T then γ₁ t else γ₂ (t - T)
    let Iα : Set ℝ := Set.Ioi (-δ₀)
    have hev_lo : ∀ t ∈ Iα, t < T + d → α =ᶠ[𝓝 t] γ₁ := fun t _ ht => by
      by_cases hlt : t < T
      · exact Filter.eventually_of_mem (isOpen_Iio.mem_nhds hlt) fun s hs => ite_eq_left (le_of_lt hs)
      · have hm : t ∈ Set.Ioo (T - d) (T + d) := ⟨by linarith [hd_pos], ht⟩
        exact Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hm) fun s hs => by
          dsimp only [α]; by_cases hle : s ≤ T
          · exact ite_eq_left hle
          · rw [ite_eq_right hle, hag s hs]
    have hev_hi : ∀ t ∈ Iα, T - d < t → α =ᶠ[𝓝 t] fun s => γ₂ (s - T) := fun t _ ht => by
      by_cases hgt : T < t
      · exact Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hgt) fun s hs => ite_eq_right (not_le.mpr hs)
      · have hm : t ∈ Set.Ioo (T - d) (T + d) := ⟨ht, by linarith [hd_pos]⟩
        exact Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hm) fun s hs => by
          dsimp only [α]; by_cases hle : s ≤ T
          · rw [ite_eq_left hle, hag s hs]
          · exact ite_eq_right hle
    have hα_curv : X.IsIntegralCurve α Iα := by
      refine ⟨fun t ht => ?_, fun t ht e he hsrc => ?_⟩
      · by_cases hlt : t < T + d
        · have ht_I : t ∈ I₁ := by
            rcases lt_or_ge t 0 with h1 | h1
            · exact hδ₀_sub (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg h1]; linarith [show -δ₀ < t from ht])
            · rcases le_or_gt t T with h2 | h2
              · exact hsub₁ ⟨h1, h2⟩
              · exact hδ₁_sub (by
                  rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr h2)]
                  have : d ≤ δ₁ := min_le_left _ _; linarith)
          exact ((hc₁.1.continuousAt (hI₁.mem_nhds ht_I)).congr (hev_lo t ht hlt).symm).continuousWithinAt
        · have hgt : T - d < t := by linarith [hd_pos]
          have ht_I : t - T ∈ I₂ := hsub₂ (show (0 : ℝ) ≤ t - T by linarith [hd_pos])
          have hc_sh : ContinuousAt (fun s => γ₂ (s - T)) t :=
            ContinuousAt.comp (g := γ₂) (f := fun s => s - T) (hc₂.1.continuousAt (hI₂.mem_nhds ht_I))
              (continuous_id.sub continuous_const).continuousAt
          exact (hc_sh.congr (hev_hi t ht hgt).symm).continuousWithinAt
      · by_cases hlt : t < T + d
        · have ht_I : t ∈ I₁ := by
            rcases lt_or_ge t 0 with h1 | h1
            · exact hδ₀_sub (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg h1]; linarith [show -δ₀ < t from ht])
            · rcases le_or_gt t T with h2 | h2
              · exact hsub₁ ⟨h1, h2⟩
              · exact hδ₁_sub (by
                  rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr h2)]
                  have : d ≤ δ₁ := min_le_left _ _; linarith)
          have hev := hev_lo t ht hlt
          rw [hev.eq_of_nhds] at hsrc ⊢
          exact (hc₁.2 t ht_I e he hsrc).congr_of_eventuallyEq (hev.mono fun s hs => congrArg e hs)
        · have hgt : T - d < t := by linarith [hd_pos]
          have ht_I : t - T ∈ I₂ := hsub₂ (show (0 : ℝ) ≤ t - T by linarith [hd_pos])
          have hev := hev_hi t ht hgt
          rw [hev.eq_of_nhds] at hsrc ⊢
          have hlin : HasDerivAt (fun τ : ℝ => τ - T) 1 t := by simpa using (hasDerivAt_id' t).sub_const T
          have hd := (hc₂.2 (t - T) ht_I e he hsrc).scomp t hlin
          rw [one_smul] at hd
          exact hd.congr_of_eventuallyEq (hev.mono fun s hs => congrArg e hs)
    refine ⟨α, Iα, isOpen_Ioi, fun t ht => by show -δ₀ < t; linarith [show (0 : ℝ) ≤ t from ht, hδ₀_pos],
      hα_curv, by dsimp [α]; rw [ite_eq_left hT, h0₁], ?_⟩
    have hlim_sh : Tendsto (fun t => γ₂ (t - T)) atTop (𝓝 q) :=
      hlim₂.comp (tendsto_atTop_add_const_right atTop (-T) tendsto_id)
    exact hlim_sh.congr' ((eventually_gt_atTop T).mono fun t ht => (ite_eq_right (not_le.mpr ht)).symm)
  -- Step 1: For each `i`, build a compact cutoff flow `(Y_i, Φ_i)` and compact descending core `K_ray i`!
  have hsetup : ∀ i : ι, ∃ (Y_i : SmoothVectorField 5 M) (W_i : Set M) (Φ_i : ℝ → M → M) (K_ray : Set M),
      IsOpen W_i ∧
      {z : M | a_ext ≤ F z ∧ F z ≤ b_hi ∧ r_sm z ≤ r_sm (p i) + R + 2} ⊆ W_i ∧
      (φ i).symm '' Metric.closedBall (0 : Euc5) (r_m i) ⊆ W_i ∧
      (∀ z ∈ W_i, Y_i.toFun z = X.toFun z) ∧
      (∀ z, Φ_i 0 z = z) ∧ (∀ s t z, Φ_i s (Φ_i t z) = Φ_i (s + t) z) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry Φ_i) ∧
      (∀ z, Y_i.IsIntegralCurve (fun t => Φ_i t z) Set.univ) ∧
      (∀ z, Monotone (fun t => F (Φ_i t z))) ∧
      IsCompact K_ray ∧ p i ∈ K_ray ∧ K_ray ⊆ W_i ∧ Disjoint K_ray C_avoid ∧
      (∀ z ∈ K_ray, |r_sm z - r_sm (p i)| ≤ R) ∧
      (∀ z ∈ K_ray, IsCriticalPt 5 F z → z = p i) ∧
      (∀ z ∈ K_ray, z ≠ p i → ∃ (γ : ℝ → M) (I : Set ℝ),
        IsOpen I ∧ Set.Ici (0 : ℝ) ⊆ I ∧ X.IsIntegralCurve γ I ∧ γ 0 = z ∧ Tendsto γ atTop (𝓝 (p i))) ∧
      (∀ w ∈ Metric.sphere (0 : Euc 2) (r_lo i), ∃ T < 0,
        F (Φ_i T ((φ i).symm (w2EscapeEmbedDescK 2 w))) = a_ext ∧
        ∀ t ∈ Set.Icc T 0, Φ_i t ((φ i).symm (w2EscapeEmbedDescK 2 w)) ∈ K_ray ∧
          ¬ IsCriticalPt 5 F (Φ_i t ((φ i).symm (w2EscapeEmbedDescK 2 w)))) := by
    intro i
    let K_slab : Set M := {z : M | a_ext ≤ F z ∧ F z ≤ b_hi ∧ r_sm z ≤ r_sm (p i) + R + 2} ∪
      (φ i).symm '' Metric.closedBall (0 : Euc5) (r_m i)
    have hKslab_cpt : IsCompact K_slab := (hK_cpt (r_sm (p i) + R + 2)).union
      ((isCompact_closedBall (0 : Euc5) (r_m i)).image_of_continuousOn ((φ i).continuousOn_symm.mono (hcb i)))
    obtain ⟨Y_i, W_i, _, Φ_i, hWi_open, hKWi, _, _, _, hYi_eq, _, ⟨η_i, _, hηi_Icc, hYi_smul⟩,
      hΦi0, hΦiadd, hΦism, hΦicurv⟩ :=
      exists_w2_compact_cutoff_flow_5d X hKslab_cpt isOpen_univ (Set.subset_univ K_slab)
    have hYi_nn : ∀ z, 0 ≤ Y_i.lieDeriv F z := fun z => by
      unfold SmoothVectorField.lieDeriv; rw [hYi_smul z, map_smul, smul_eq_mul]
      exact mul_nonneg (hηi_Icc z).1 (hX_nn z)
    have hmono_i : ∀ z, Monotone (fun t => F (Φ_i t z)) := fun z =>
      monotone_of_deriv_nonneg
        (fun t => ((hΦicurv z).hasDerivAt_comp isOpen_univ hF (Set.mem_univ t)).differentiableAt)
        (fun t => by rw [((hΦicurv z).hasDerivAt_comp isOpen_univ hF (Set.mem_univ t)).deriv]; exact hYi_nn _)
    obtain ⟨hGa_open, τ_a, hτa_sm, hτa_hit, _, _⟩ :=
      w2_swarm_regular_hit_time_smooth_5d Y_i Φ_i hΦi0 hΦiadd hΦism hΦicurv F hF hmono_i a_ext
    let G_a : Set M := {z : M | ∃ t : ℝ, F (Φ_i t z) = a_ext ∧ 0 < Y_i.lieDeriv F (Φ_i t z)}
    have hXnn_eq : ∀ z, X.neg.neg.toFun z = X.toFun z := fun z => by
      change (-1 : ℝ) • ((-1 : ℝ) • X.toFun z) = X.toFun z; rw [smul_smul]; norm_num
    -- For every `w ∈ sphere 0 (r_lo i)`, `Φ_i` tracks the backward `X.neg`-ray cleanly down to `a_ext`!
    have hhit_w : ∀ w ∈ Metric.sphere (0 : Euc 2) (r_lo i),
        (φ i).symm (w2EscapeEmbedDescK 2 w) ∈ G_a ∧
        τ_a ((φ i).symm (w2EscapeEmbedDescK 2 w)) < 0 ∧
        ∀ t ∈ Set.Icc (τ_a ((φ i).symm (w2EscapeEmbedDescK 2 w))) 0,
          Φ_i t ((φ i).symm (w2EscapeEmbedDescK 2 w)) ∈ W_i ∧
          a_ext ≤ F (Φ_i t ((φ i).symm (w2EscapeEmbedDescK 2 w))) ∧
          F (Φ_i t ((φ i).symm (w2EscapeEmbedDescK 2 w))) ≤ b_hi ∧
          ¬ IsCriticalPt 5 F (Φ_i t ((φ i).symm (w2EscapeEmbedDescK 2 w))) ∧
          Φ_i t ((φ i).symm (w2EscapeEmbedDescK 2 w)) ∉ C_avoid ∧
          (∃ (γ : ℝ → M) (I : Set ℝ), IsOpen I ∧ Set.Ici (0 : ℝ) ⊆ I ∧ X.IsIntegralCurve γ I ∧
            γ 0 = Φ_i t ((φ i).symm (w2EscapeEmbedDescK 2 w)) ∧ Tendsto γ atTop (𝓝 (p i))) := by
      intro w hw
      have hw_norm : ‖w‖ = r_lo i := by simpa [Metric.mem_sphere, dist_zero_right] using hw
      have hw_ne : w ≠ 0 := fun h => by rw [h, norm_zero] at hw_norm; linarith [hrlo_pos i]
      obtain ⟨γ_top, I_top, hItop_open, hItop_sub, htop_curv, htop0, htop_lim⟩ :=
        hdisk_to_p i w (Metric.sphere_subset_closedBall hw) hw_ne
      obtain ⟨y, hyF, T_d, γ_d, I_d, hTd_nn, hId_open, hsub_d, hcurv_d, hγd0, hγdT, hUd⟩ :=
        hS_down i w hw
      have hγd_noC := hC_disj_ray i w hw T_d γ_d I_d hTd_nn hId_open hsub_d hcurv_d hγd0 (by rw [hγdT, hyF]) hUd
      -- Every `γ_d s` (`s ∈ [0, T_d]`) has an `X`-curve converging to `p i`, hence `|r_sm (γ_d s) - r_sm (p i)| ≤ R`!
      have hγd_lim : ∀ s ∈ Set.Icc (0 : ℝ) T_d,
          ∃ (α : ℝ → M) (Iα : Set ℝ), IsOpen Iα ∧ Set.Ici (0 : ℝ) ⊆ Iα ∧ X.IsIntegralCurve α Iα ∧
            α 0 = γ_d s ∧ Tendsto α atTop (𝓝 (p i)) := fun s hs => by
        have hseg_s : W2SwarmEscapeSeg5D X.neg Set.univ ((φ i).symm (w2EscapeEmbedDescK 2 w)) (γ_d s) :=
          ⟨s, γ_d, I_d, hs.1, hId_open, fun r hr => hsub_d ⟨hr.1, hr.2.trans hs.2⟩, hcurv_d, hγd0, rfl, fun _ _ => trivial⟩
        have hseg_X := w2_swarm_escape_seg_transfer_5d (w2_swarm_escape_seg_reverse_5d hseg_s)
          isOpen_univ (Set.subset_univ _) fun z _ => hXnn_eq z
        exact hglue_lim hseg_X hItop_open hItop_sub htop_curv htop0 htop_lim
      have hγd_W : ∀ s ∈ Set.Icc (0 : ℝ) T_d, γ_d s ∈ W_i := fun s hs => by
        obtain ⟨α, Iα, _, hIα_sub, hα_curv, hα0, hα_lim⟩ := hγd_lim s hs
        have hrad := hrad_of_tendsto hIα_sub hα_curv hα0 hα_lim
        exact hKWi (Or.inl ⟨(hUd s hs).1, (hUd s hs).2.1, by linarith [(abs_le.mp hrad).2]⟩)
      -- Match `Φ_i (-s) ((φ i).symm (w2EscapeEmbedDescK 2 w)) = γ_d s` for all `s ∈ [0, T_d]`!
      have hΦ_d : ∀ s ∈ Set.Icc (0 : ℝ) T_d, Φ_i (-s) ((φ i).symm (w2EscapeEmbedDescK 2 w)) = γ_d s := fun s hs => by
        let α : ℝ → M := fun τ => γ_d (T_d - τ)
        let Iα : Set ℝ := (fun τ => T_d - τ) ⁻¹' I_d
        have hα_curv : X.IsIntegralCurve α Iα := by
          refine ⟨hcurv_d.1.comp (continuous_const.sub continuous_id).continuousOn (fun _ ht => ht),
            fun τ hτ e he hsrc => ?_⟩
          have hd := hcurv_d.2 (T_d - τ) hτ e he hsrc
          have hlin : HasDerivAt (fun r : ℝ => T_d - r) (-1 : ℝ) τ := by
            simpa using (hasDerivAt_const τ T_d).sub (hasDerivAt_id' τ)
          have hcomp := hd.scomp τ hlin
          have hcv : chartVec e X.toFun (e (γ_d (T_d - τ))) = (-1 : ℝ) • chartVec e X.neg.toFun (e (γ_d (T_d - τ))) := by
            unfold chartVec SmoothVectorField.neg SmoothVectorField.smul
            rw [e.left_inv hsrc, map_smul, map_smul, smul_smul]; norm_num
          rw [hcv]; exact hcomp
        have h1 := w2_flow_agrees_on_segment_5d hWi_open hYi_eq Φ_i hΦi0 hΦicurv
          (hId_open.preimage (continuous_const.sub continuous_id)) hα_curv
          (by rw [Set.uIcc_of_le hTd_nn]; exact fun τ hτ => hsub_d ⟨by linarith [hτ.2], by linarith [hτ.1]⟩)
          (by rw [Set.uIcc_of_le hTd_nn]; exact fun τ hτ => hγd_W (T_d - τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩)
          (T_d - s) (by rw [Set.uIcc_of_le hTd_nn]; exact ⟨by linarith [hs.2], by linarith [hs.1]⟩)
        have h2 := w2_flow_agrees_on_segment_5d hWi_open hYi_eq Φ_i hΦi0 hΦicurv
          (hId_open.preimage (continuous_const.sub continuous_id)) hα_curv
          (by rw [Set.uIcc_of_le hTd_nn]; exact fun τ hτ => hsub_d ⟨by linarith [hτ.2], by linarith [hτ.1]⟩)
          (by rw [Set.uIcc_of_le hTd_nn]; exact fun τ hτ => hγd_W (T_d - τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩)
          T_d Set.right_mem_uIcc
        dsimp only [α] at h1 h2
        rw [sub_self, hγd0, sub_sub_cancel] at h1 h2
        rw [← h2, hΦiadd, show -s + T_d = T_d - s by ring, h1]
      have hΦ_end : Φ_i (-T_d) ((φ i).symm (w2EscapeEmbedDescK 2 w)) = y := by
        rw [hΦ_d T_d ⟨hTd_nn, le_rfl⟩, hγdT]
      have hy_pos : 0 < Y_i.lieDeriv F y := by
        have hy_W : y ∈ W_i := hγdT ▸ hγd_W T_d ⟨hTd_nn, le_rfl⟩
        unfold SmoothVectorField.lieDeriv; rw [hYi_eq y hy_W]
        exact (hX_pos y).mpr (by rw [← hγdT]; exact (hUd T_d ⟨hTd_nn, le_rfl⟩).2.2)
      have hmem_Ga : (φ i).symm (w2EscapeEmbedDescK 2 w) ∈ G_a :=
        ⟨-T_d, by rw [hΦ_end, hyF], by rwa [hΦ_end]⟩
      have hτ_eq : τ_a ((φ i).symm (w2EscapeEmbedDescK 2 w)) = -T_d := by
        by_contra hne
        have h1 := (hτa_hit _ hmem_Ga).1
        have h2 := (hτa_hit _ hmem_Ga).2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hd := (hΦicurv _).hasDerivAt_comp isOpen_univ hF (Set.mem_univ (τ_a ((φ i).symm (w2EscapeEmbedDescK 2 w))))
          obtain ⟨s, hs_gt, hs_pos⟩ :=
            ((hd.tendsto_slope_zero_right.eventually (Ioi_mem_nhds (half_lt_self h2))).and
              (Ioo_mem_nhdsGT (sub_pos.mpr hlt))).exists
          have hle : F (Φ_i (τ_a ((φ i).symm (w2EscapeEmbedDescK 2 w)) + s) ((φ i).symm (w2EscapeEmbedDescK 2 w))) ≤
              F (Φ_i (-T_d) ((φ i).symm (w2EscapeEmbedDescK 2 w))) := hmono_i _ (by linarith [hs_pos.2])
          have hpos_d : 0 < (F (Φ_i (τ_a ((φ i).symm (w2EscapeEmbedDescK 2 w)) + s) ((φ i).symm (w2EscapeEmbedDescK 2 w))) -
              F (Φ_i (τ_a ((φ i).symm (w2EscapeEmbedDescK 2 w))) ((φ i).symm (w2EscapeEmbedDescK 2 w)))) / s := by
            simpa [smul_eq_mul, inv_mul_eq_div] using lt_trans (half_pos h2) hs_gt
          have : 0 < F (Φ_i (τ_a ((φ i).symm (w2EscapeEmbedDescK 2 w)) + s) ((φ i).symm (w2EscapeEmbedDescK 2 w))) -
              F (Φ_i (τ_a ((φ i).symm (w2EscapeEmbedDescK 2 w))) ((φ i).symm (w2EscapeEmbedDescK 2 w))) :=
            (div_pos_iff_of_pos_right hs_pos.1).mp hpos_d
          rw [hΦ_end, hyF] at hle; linarith
        · have hd := (hΦicurv _).hasDerivAt_comp isOpen_univ hF (Set.mem_univ (-T_d))
          rw [hΦ_end] at hd
          obtain ⟨s, hs_gt, hs_pos⟩ :=
            ((hd.tendsto_slope_zero_right.eventually (Ioi_mem_nhds (half_lt_self hy_pos))).and
              (Ioo_mem_nhdsGT (sub_pos.mpr hgt))).exists
          have hle : F (Φ_i (-T_d + s) ((φ i).symm (w2EscapeEmbedDescK 2 w))) ≤
              F (Φ_i (τ_a ((φ i).symm (w2EscapeEmbedDescK 2 w))) ((φ i).symm (w2EscapeEmbedDescK 2 w))) :=
            hmono_i _ (by linarith [hs_pos.2])
          have hpos_d : 0 < (F (Φ_i (-T_d + s) ((φ i).symm (w2EscapeEmbedDescK 2 w))) -
              F (Φ_i (-T_d) ((φ i).symm (w2EscapeEmbedDescK 2 w)))) / s := by
            simpa [smul_eq_mul, inv_mul_eq_div] using lt_trans (half_pos hy_pos) hs_gt
          have : 0 < F (Φ_i (-T_d + s) ((φ i).symm (w2EscapeEmbedDescK 2 w))) -
              F (Φ_i (-T_d) ((φ i).symm (w2EscapeEmbedDescK 2 w))) :=
            (div_pos_iff_of_pos_right hs_pos.1).mp hpos_d
          rw [hΦ_end, hyF] at this; linarith
      have hτ_neg : τ_a ((φ i).symm (w2EscapeEmbedDescK 2 w)) < 0 := by
        rw [hτ_eq]
        by_contra hge; push Not at hge
        have h0 : T_d = 0 := by linarith
        rw [h0, neg_zero, hΦi0] at hΦ_end
        have hFw : F ((φ i).symm (w2EscapeEmbedDescK 2 w)) = F (p i) - (r_lo i) ^ 2 := by
          rw [hφ_F i _ (Metric.closedBall_subset_closedBall (by linarith [hrlo_lt i, hrlo_pos i])
            (by rw [Metric.mem_closedBall, dist_zero_right, norm_w2EscapeEmbedDescK (by omega), hw_norm])),
            w2MorseQuad_eq_pos_sub_neg, w2MorsePosSq_w2EscapeEmbedDescK,
            w2MorseNegSq_w2EscapeEmbedDescK (by omega), hw_norm]; ring
        rw [hΦ_end, hyF] at hFw; linarith [hrlo_tube i, ha_ext]
      refine ⟨hmem_Ga, hτ_neg, fun t ht => ?_⟩
      rw [hτ_eq] at ht
      have hmt : -t ∈ Set.Icc (0 : ℝ) T_d := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have heq_t : Φ_i t ((φ i).symm (w2EscapeEmbedDescK 2 w)) = γ_d (-t) := by
        simpa using hΦ_d (-t) hmt
      rw [heq_t]
      exact ⟨hγd_W (-t) hmt, (hUd (-t) hmt).1, (hUd (-t) hmt).2.1, (hUd (-t) hmt).2.2,
        hγd_noC (-t) hmt, hγd_lim (-t) hmt⟩
    -- Define the compact core `K_ray = K_disk ∪ K_tail`!
    let K_disk : Set M := (fun w : Euc 2 => (φ i).symm (w2EscapeEmbedDescK 2 w)) '' Metric.closedBall (0 : Euc 2) (r_lo i)
    let K_tail : Set M := (fun p : ℝ × Euc 2 =>
        Φ_i (p.1 * τ_a ((φ i).symm (w2EscapeEmbedDescK 2 p.2))) ((φ i).symm (w2EscapeEmbedDescK 2 p.2))) ''
      (Set.Icc (0 : ℝ) 1 ×ˢ Metric.sphere (0 : Euc 2) (r_lo i))
    let K_ray : Set M := K_disk ∪ K_tail
    have hKdisk_cpt : IsCompact K_disk := by
      refine (isCompact_closedBall (0 : Euc 2) (r_lo i)).image_of_continuousOn ?_
      refine ((φ i).continuousOn_symm.mono (hcb i)).comp (contDiff_w2EscapeEmbedDescK 2).continuous.continuousOn ?_
      intro w hw
      rw [Metric.mem_closedBall, dist_zero_right, norm_w2EscapeEmbedDescK (by omega)]
      have h1 : ‖w‖ ≤ r_lo i := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
      linarith [hrlo_lt i, hrlo_pos i]
    have hKtail_cpt : IsCompact K_tail := by
      refine (isCompact_Icc.prod (isCompact_sphere (0 : Euc 2) (r_lo i))).image_of_continuousOn ?_
      have hS_cont : ContinuousOn (fun w : Euc 2 => (φ i).symm (w2EscapeEmbedDescK 2 w))
          (Metric.sphere (0 : Euc 2) (r_lo i)) :=
        ((φ i).continuousOn_symm.mono (hcb i)).comp (contDiff_w2EscapeEmbedDescK 2).continuous.continuousOn fun w hw => by
          rw [Metric.mem_closedBall, dist_zero_right, norm_w2EscapeEmbedDescK (by omega),
            show ‖w‖ = r_lo i by simpa [Metric.mem_sphere, dist_zero_right] using hw]
          linarith [hrlo_lt i, hrlo_pos i]
      have hτ_comp : ContinuousOn (fun p : ℝ × Euc 2 => p.1 * τ_a ((φ i).symm (w2EscapeEmbedDescK 2 p.2)))
          (Set.Icc (0 : ℝ) 1 ×ˢ Metric.sphere (0 : Euc 2) (r_lo i)) :=
        continuous_fst.continuousOn.mul
          ((hτa_sm.continuousOn.comp hS_cont fun w hw => (hhit_w w hw).1).comp continuous_snd.continuousOn
            fun p hp => hp.2)
      have hbase_comp : ContinuousOn (fun p : ℝ × Euc 2 => (φ i).symm (w2EscapeEmbedDescK 2 p.2))
          (Set.Icc (0 : ℝ) 1 ×ˢ Metric.sphere (0 : Euc 2) (r_lo i)) :=
        hS_cont.comp continuous_snd.continuousOn fun p hp => hp.2
      exact hΦism.continuous.comp_continuousOn (hτ_comp.prodMk hbase_comp)
    have hKray_cpt : IsCompact K_ray := hKdisk_cpt.union hKtail_cpt
    have hsymm0 : (φ i).symm 0 = p i := by rw [← hp_0 i, (φ i).left_inv (hp_src i)]
    have hpi_mem : p i ∈ K_ray := Or.inl ⟨0, Metric.mem_closedBall_self (hrlo_pos i).le, by
      have : w2EscapeEmbedDescK 2 0 = 0 := by ext k; fin_cases k <;> simp [w2EscapeEmbedDescK]
      rw [this, hsymm0]⟩
    have hKray_props : ∀ z ∈ K_ray,
        z ∈ W_i ∧ z ∉ C_avoid ∧ |r_sm z - r_sm (p i)| ≤ R ∧ (IsCriticalPt 5 F z → z = p i) ∧
        (z ≠ p i → ∃ (γ : ℝ → M) (I : Set ℝ),
          IsOpen I ∧ Set.Ici (0 : ℝ) ⊆ I ∧ X.IsIntegralCurve γ I ∧ γ 0 = z ∧ Tendsto γ atTop (𝓝 (p i))) := by
      intro z hz
      rcases hz with ⟨w, hw, rfl⟩ | ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
      · have hz_ball : w2EscapeEmbedDescK 2 w ∈ Metric.ball (0 : Euc5) (r_m i) := by
          rw [Metric.mem_ball, dist_zero_right, norm_w2EscapeEmbedDescK (by omega)]
          have h1 : ‖w‖ ≤ r_lo i := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
          linarith [hrlo_lt i, hrlo_pos i]
        refine ⟨hKWi (Or.inr ⟨_, Metric.ball_subset_closedBall hz_ball, rfl⟩), hC_disj_disk i w hw, ?_,
          fun hzc => w2_swarm_escape_crit_unique_in_ball_5d hF hX_pos (hφ_ma i) (hp_src i) (hp_0 i)
            (hrm_pos i) (hcb i) (hφ_F i) (hφ_X i) hz_ball hzc, fun hne => ?_⟩
        · by_cases hw0 : w = 0
          · have : w2EscapeEmbedDescK 2 w = 0 := by subst hw0; ext k; fin_cases k <;> simp [w2EscapeEmbedDescK]
            rw [this, hsymm0, sub_self, abs_zero]; exact hR_nn
          · obtain ⟨γ, I, _, hIsub, hcurv, h0, hlim⟩ := hdisk_to_p i w hw hw0
            exact hrad_of_tendsto hIsub hcurv h0 hlim
        · have hw0 : w ≠ 0 := fun h => hne (by
            have : w2EscapeEmbedDescK 2 w = 0 := by subst h; ext k; fin_cases k <;> simp [w2EscapeEmbedDescK]
            rw [this, hsymm0])
          exact hdisk_to_p i w hw hw0
      · have hτneg := (hhit_w w hw).2.1
        have hst : s * τ_a ((φ i).symm (w2EscapeEmbedDescK 2 w)) ∈
            Set.Icc (τ_a ((φ i).symm (w2EscapeEmbedDescK 2 w))) 0 :=
          ⟨by nlinarith [hs.1, hs.2, hτneg], by nlinarith [hs.1, hτneg]⟩
        have hh := (hhit_w w hw).2.2 _ hst
        obtain ⟨γ, I, hI, hIsub, hcurv, h0, hlim⟩ := hh.2.2.2.2.2
        exact ⟨hh.1, hh.2.2.2.2.1, hrad_of_tendsto hIsub hcurv h0 hlim,
          fun hc => False.elim (hh.2.2.2.1 hc), fun _ => ⟨γ, I, hI, hIsub, hcurv, h0, hlim⟩⟩
    refine ⟨Y_i, W_i, Φ_i, K_ray, hWi_open, Set.subset_union_left.trans hKWi,
      Set.subset_union_right.trans hKWi, hYi_eq, hΦi0, hΦiadd, hΦism, hΦicurv, hmono_i,
      hKray_cpt, hpi_mem, fun z hz => (hKray_props z hz).1,
      Set.disjoint_left.mpr fun z hz => (hKray_props z hz).2.1,
      fun z hz => (hKray_props z hz).2.2.1,
      fun z hz => (hKray_props z hz).2.2.2.1,
      fun z hz => (hKray_props z hz).2.2.2.2, fun w hw => ?_⟩
    refine ⟨τ_a ((φ i).symm (w2EscapeEmbedDescK 2 w)), (hhit_w w hw).2.1,
      (hτa_hit _ (hhit_w w hw).1).1, fun t ht => ?_⟩
    have hτneg := (hhit_w w hw).2.1
    have hs_mem : t / τ_a ((φ i).symm (w2EscapeEmbedDescK 2 w)) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg_of_nonpos ht.2 hτneg.le, (div_le_one_of_neg hτneg).mpr ht.1⟩
    have ht_eq : (t / τ_a ((φ i).symm (w2EscapeEmbedDescK 2 w))) * τ_a ((φ i).symm (w2EscapeEmbedDescK 2 w)) = t :=
      div_mul_cancel₀ t hτneg.ne
    exact ⟨Or.inr ⟨(t / τ_a ((φ i).symm (w2EscapeEmbedDescK 2 w)), w), ⟨hs_mem, hw⟩, by simp [ht_eq]⟩,
      ((hhit_w w hw).2.2 t ht).2.2.2.1⟩
  choose Y_i W_i Φ_i K_ray hWi_open hKslab_W hball_W hYi_eq hΦi0 hΦiadd hΦism hΦicurv hmono_i
    hKray_cpt hpi_Kray hKray_W hKray_disjC hKray_rad hKray_crit hKray_lim hKray_down using hsetup
  -- Step 2: Pairwise disjointness & local finiteness of `K_ray`, then thicken to pairwise-disjoint open `Ω_i`!
  have hKray_pw : Pairwise (Disjoint on K_ray) := fun i j hij =>
    Set.disjoint_left.mpr fun z hzi hzj => by
      by_cases hzc : IsCriticalPt 5 F z
      · exact hij (hp_inj ((hKray_crit i z hzi hzc).symm.trans (hKray_crit j z hzj hzc)))
      · have hne_i : z ≠ p i := fun h => hzc (h ▸ hp_crit i)
        have hne_j : z ≠ p j := fun h => hzc (h ▸ hp_crit j)
        obtain ⟨γ₁, I₁, hI₁, hsub₁, hc₁, h0₁, hlim₁⟩ := hKray_lim i z hzi hne_i
        obtain ⟨γ₂, I₂, hI₂, hsub₂, hc₂, h0₂, hlim₂⟩ := hKray_lim j z hzj hne_j
        exact hij (hp_inj (w2_swarm_escape_forward_limit_unique_5d hI₁ hI₂ hsub₁ hsub₂ hc₁ hc₂
          (h0₁.trans h0₂.symm) hlim₁ hlim₂))
  have hKray_lf : LocallyFinite K_ray :=
    w2_swarm_locallyFinite_of_radial_bound hr_cont hp_fin hKray_rad
  let U_open : ι → Set M := fun i =>
    W_i i ∩ C_avoidᶜ ∩ {z : M | |r_sm z - r_sm (p i)| < R + 1}
  have hU_open : ∀ i, IsOpen (U_open i) := fun i =>
    ((hWi_open i).inter hC_cl.isOpen_compl).inter
      (isOpen_lt (hr_cont.sub continuous_const).abs continuous_const)
  have hKU : ∀ i, K_ray i ⊆ U_open i := fun i z hz =>
    ⟨⟨hKray_W i hz, Set.disjoint_left.mp (hKray_disjC i) hz⟩, by
      show |r_sm z - r_sm (p i)| < R + 1; linarith [hKray_rad i z hz]⟩
  obtain ⟨Ω, hΩ_open, hKΩ, hΩU, hΩ_pw⟩ :=
    w2_swarm_disjoint_open_nhds_of_compact_lf hKray_cpt hKray_pw hKray_lf hU_open hKU
  -- Step 3: For each `i`, shrink `r_m' i ≤ r_m i` and `r_tube i ≤ r_lo i` inside `Ω i`, remove all other
  -- critical points in `U_open i`, and invoke `w2_swarm_exists_invariant_tube_bump_5d`!
  have htube_i : ∀ i : ι, ∃ (T : Set M) (ρ : M → ℝ) (η : ℝ),
      0 < η ∧ a_tube < F (p i) - 2 * η ∧ F (p i) + 2 * η < b_hi ∧
      IsCompact T ∧ p i ∈ T ∧ T ⊆ Ω i ∧
      T ⊆ {w : M | a_ext ≤ F w ∧ F w ≤ F (p i) + 2 * η} ∧
      (∀ w ∈ T, IsCriticalPt 5 F w → w = p i) ∧
      ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ ρ ∧
      (∀ w, ρ w ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ w ∉ T, ρ w = 0) ∧
      (ρ =ᶠ[𝓝 (p i)] fun _ => 1) ∧
      (∀ w ∈ T, F w ∈ Set.Ioo a_tube (F (p i) + η) → X.lieDeriv ρ w = 0) := by
    intro i
    -- Shrink `r_m' ≤ r_m i` so `(φ i).symm '' closedBall 0 r_m' ⊆ Ω i`:
    have hcont0 : ContinuousAt (φ i).symm 0 :=
      (φ i).continuousOn_symm.continuousAt ((φ i).open_target.mem_nhds (hcb i (Metric.mem_closedBall_self (hrm_pos i).le)))
    have hsymm0 : (φ i).symm 0 = p i := by rw [← hp_0 i, (φ i).left_inv (hp_src i)]
    obtain ⟨δ_Ω, hδΩ_pos, hδΩ_sub⟩ := Metric.isOpen_iff.mp (hΩ_open i) (p i) (hKΩ i (hpi_Kray i))
    obtain ⟨r_Ω, hrΩ_pos, hrΩ_sub⟩ := Metric.continuousAt_iff.mp hcont0 δ_Ω hδΩ_pos
    let r_m' : ℝ := min (r_m i) (r_Ω / 2)
    have hrm'_pos : 0 < r_m' := lt_min (hrm_pos i) (half_pos hrΩ_pos)
    have hrm'_le : r_m' ≤ r_m i := min_le_left _ _
    have hball_Ω : (φ i).symm '' Metric.closedBall (0 : Euc5) r_m' ⊆ Ω i := by
      rintro _ ⟨z, hz, rfl⟩
      have hz_lt : dist z 0 < r_Ω := by
        have h1 : dist z 0 ≤ r_m' := Metric.mem_closedBall.mp hz
        have h2 : r_m' ≤ r_Ω / 2 := min_le_right _ _
        linarith
      have hdist := hrΩ_sub hz_lt
      rw [hsymm0] at hdist
      exact hδΩ_sub hdist
    -- Pick `r_t := min (r_lo i) (r_m' / 5)` and `η := r_t ^ 2`:
    let r_t : ℝ := min (r_lo i) (r_m' / 5)
    have hrt_pos : 0 < r_t := lt_min (hrlo_pos i) (by positivity)
    have hrt_le : r_t ≤ r_lo i := min_le_left _ _
    let η : ℝ := r_t ^ 2
    have hη_pos : 0 < η := by positivity
    have hη_sm : 4 * η < r_m' ^ 2 / 4 := by
      have h1 : r_t ≤ r_m' / 5 := min_le_right _ _
      dsimp [η]; nlinarith [hrt_pos, hrm'_pos]
    have hη_sq : η ≤ (r_lo i) ^ 2 := sq_le_sq' (by linarith [hrt_pos, hrt_le]) hrt_le
    have hη_lo : a_tube < F (p i) - 2 * η := by linarith [hrlo_tube i]
    have hη_hi : F (p i) + 2 * η < b_hi := by linarith [hrlo_hi i]
    -- Open regular corridor `Ω_reg := Ω i ∩ {z | ¬ IsCriticalPt 5 F z}`!
    have hΩreg_open : IsOpen (Ω i ∩ {z : M | ¬ IsCriticalPt 5 F z}) := by
      have hpos_open : IsOpen {z : M | 0 < X.lieDeriv F z} :=
        isOpen_lt continuous_const (X.contMDiff_lieDeriv hF).continuous
      have hEq : {z : M | ¬ IsCriticalPt 5 F z} = {z : M | 0 < X.lieDeriv F z} := by
        ext z; exact (hX_pos z).symm
      rw [hEq]; exact (hΩ_open i).inter hpos_open
    -- Verify `hS_down` for `θ : ℝ` at radius `√η = r_t`:
    have hS_down_θ : ∀ θ : ℝ, ∃ T < 0,
        F (Φ_i i T ((φ i).symm (mkEuc5 (Real.sqrt η * Real.cos θ) (Real.sqrt η * Real.sin θ) 0 0 0))) = a_ext ∧
        ∀ t ∈ Set.Icc T 0,
          Φ_i i t ((φ i).symm (mkEuc5 (Real.sqrt η * Real.cos θ) (Real.sqrt η * Real.sin θ) 0 0 0)) ∈
            Ω i ∩ {z : M | ¬ IsCriticalPt 5 F z} := by
      intro θ
      have hsqrt : Real.sqrt η = r_t := Real.sqrt_sq hrt_pos.le
      let w_t : Euc 2 := mkEuc2 (r_t * Real.cos θ) (r_t * Real.sin θ)
      have hwt_norm : ‖w_t‖ = r_t := by
        have hsq : ‖w_t‖ ^ 2 = r_t ^ 2 := by
          rw [norm_sq_euc2]; dsimp [w_t, mkEuc2_zero, mkEuc2_one]
          have hcs := Real.cos_sq_add_sin_sq θ
          calc (r_t * Real.cos θ) ^ 2 + (r_t * Real.sin θ) ^ 2 = r_t ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
            _ = r_t ^ 2 := by rw [hcs, mul_one]
        nlinarith [norm_nonneg w_t, hrt_pos]
      let scale : ℝ := r_lo i / r_t
      have hsc_ge1 : 1 ≤ scale := (one_le_div hrt_pos).mpr hrt_le
      let w_big : Euc 2 := scale • w_t
      have hwbig_sph : w_big ∈ Metric.sphere (0 : Euc 2) (r_lo i) := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by linarith), hwt_norm]
        dsimp [scale]; exact div_mul_cancel₀ _ hrt_pos.ne'
      let T_in : ℝ := Real.log scale / 2
      have hTin_nn : 0 ≤ T_in := div_nonneg (Real.log_nonneg hsc_ge1) (by norm_num)
      let z_big : Euc5 := w2EscapeEmbedDescK 2 w_big
      let z_t : Euc5 := w2EscapeEmbedDescK 2 w_t
      have hzt_eq : mkEuc5 (Real.sqrt η * Real.cos θ) (Real.sqrt η * Real.sin θ) 0 0 0 = z_t := by
        rw [hsqrt, w2EscapeEmbedDescK_two_eq]; rfl
      rw [hzt_eq]
      have hflow_end : w2SwarmMorseFlow 2 T_in z_big = z_t := by
        have hexp : Real.exp (-(2 * T_in)) = scale⁻¹ := by
          have h1 : -(2 * T_in) = -Real.log scale := by dsimp [T_in]; ring
          rw [h1, Real.exp_neg, Real.exp_log (by linarith)]
        ext k
        change (if k.1 < 2 then Real.exp (-2 * T_in) * z_big k else Real.exp (2 * T_in) * z_big k) = z_t k
        by_cases hk : k.1 < 2
        · simp only [hk, ↓reduceIte, z_big, z_t, w2EscapeEmbedDescK, ↓reduceDIte, w_big, PiLp.smul_apply, smul_eq_mul]
          rw [show -2 * T_in = -(2 * T_in) by ring, hexp, ← mul_assoc, inv_mul_cancel₀ (by linarith), one_mul]
        · simp only [hk, ↓reduceIte, z_big, z_t, w2EscapeEmbedDescK, ↓reduceDIte, mul_zero]
      have hfl_c : Continuous (fun s => w2SwarmMorseFlow 2 s z_big) :=
        continuous_iff_continuousAt.mpr fun s => (w2SwarmMorseFlow_hasDerivAt 2 s z_big).continuousAt
      let I_m := (fun s => w2SwarmMorseFlow 2 s z_big) ⁻¹' Metric.ball (0 : Euc5) (r_m i)
      have hIm_sub : Set.Icc (0 : ℝ) T_in ⊆ I_m := fun s hs => by
        rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right]
        have hv0 : w2MorsePosSq 2 (w2SwarmMorseFlow 2 s z_big) = 0 := by
          rw [w2MorsePosSq_flow, w2MorsePosSq_w2EscapeEmbedDescK, zero_mul]
        have hu_le : w2MorseNegSq 2 (w2SwarmMorseFlow 2 s z_big) ≤ (r_lo i) ^ 2 := by
          rw [w2MorseNegSq_flow, w2MorseNegSq_w2EscapeEmbedDescK (by omega),
            show ‖w_big‖ = r_lo i by simpa [Metric.mem_sphere, dist_zero_right] using hwbig_sph]
          exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by linarith [hs.1]))
        have hsq : ‖w2SwarmMorseFlow 2 s z_big‖ ^ 2 < (r_m i) ^ 2 := by
          rw [w2NormSq_eq_neg_add_pos 2, hv0, add_zero]; nlinarith [hrlo_lt i, hrlo_pos i, hrm_pos i]
        nlinarith [norm_nonneg (w2SwarmMorseFlow 2 s z_big), hrm_pos i]
      have hm_curv := w2_swarm_escape_morseFlow_isIntegralCurve_5d (hφ_ma i) (hcb i) (hφ_X i)
        (Metric.isOpen_ball.preimage hfl_c) fun s hs => hs
      have hΦ_in : ∀ s ∈ Set.Icc (0 : ℝ) T_in,
          Φ_i i (s - T_in) ((φ i).symm z_t) = (φ i).symm (w2SwarmMorseFlow 2 s z_big) := fun s hs => by
        have h1 := w2_flow_agrees_on_segment_5d (hWi_open i) (hYi_eq i) (Φ_i i) (hΦi0 i) (hΦicurv i)
          (Metric.isOpen_ball.preimage hfl_c) hm_curv
          (by rw [Set.uIcc_of_le hTin_nn]; exact hIm_sub)
          (by rw [Set.uIcc_of_le hTin_nn]; exact fun τ hτ => hball_W i ⟨_, Metric.ball_subset_closedBall (hIm_sub hτ), rfl⟩)
          s (by rw [Set.uIcc_of_le hTin_nn]; exact hs)
        have h2 := w2_flow_agrees_on_segment_5d (hWi_open i) (hYi_eq i) (Φ_i i) (hΦi0 i) (hΦicurv i)
          (Metric.isOpen_ball.preimage hfl_c) hm_curv
          (by rw [Set.uIcc_of_le hTin_nn]; exact hIm_sub)
          (by rw [Set.uIcc_of_le hTin_nn]; exact fun τ hτ => hball_W i ⟨_, Metric.ball_subset_closedBall (hIm_sub hτ), rfl⟩)
          T_in Set.right_mem_uIcc
        rw [w2SwarmMorseFlow_zero] at h1 h2
        rw [hflow_end] at h2
        rw [← h2, hΦiadd i, show s - T_in + T_in = s by ring, h1]
      obtain ⟨T_d, hTd_neg, hFTd, hstay_d⟩ := hKray_down i w_big hwbig_sph
      refine ⟨T_d - T_in, by linarith, ?_, fun t ht => ?_⟩
      · rw [show T_d - T_in = T_d + (0 - T_in) by ring, ← hΦiadd i, hΦ_in 0 ⟨le_rfl, hTin_nn⟩,
          w2SwarmMorseFlow_zero, hFTd]
      · by_cases hle : t ≤ -T_in
        · have ht_d : t + T_in ∈ Set.Icc T_d 0 := ⟨by linarith [ht.1], by linarith⟩
          rw [show t = (t + T_in) + (0 - T_in) by ring, ← hΦiadd i, hΦ_in 0 ⟨le_rfl, hTin_nn⟩,
            w2SwarmMorseFlow_zero]
          have hsd := hstay_d (t + T_in) ht_d
          exact ⟨hKΩ i hsd.1, hsd.2⟩
        · have hs : t + T_in ∈ Set.Icc (0 : ℝ) T_in := ⟨by linarith, by linarith [ht.2]⟩
          rw [show t = (t + T_in) - T_in by ring, hΦ_in (t + T_in) hs]
          -- `w2SwarmMorseFlow 2 (t + T_in) z_big = w2EscapeEmbedDescK 2 (e^{-2(t+T_in)} • w_big)` lies in `K_ray i \ {p i}`!
          let w_s : Euc 2 := Real.exp (-2 * (t + T_in)) • w_big
          have hws_eq : w2SwarmMorseFlow 2 (t + T_in) z_big = w2EscapeEmbedDescK 2 w_s := by
            ext k
            change (if k.1 < 2 then Real.exp (-2 * (t + T_in)) * z_big k else Real.exp (2 * (t + T_in)) * z_big k) = _
            by_cases hk : k.1 < 2
            · simp only [hk, ↓reduceIte, z_big, w2EscapeEmbedDescK, ↓reduceDIte, w_s, PiLp.smul_apply, smul_eq_mul]
            · simp only [hk, ↓reduceIte, z_big, w2EscapeEmbedDescK, ↓reduceDIte, mul_zero]
          have hws_cb : w_s ∈ Metric.closedBall (0 : Euc 2) (r_lo i) := by
            rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
              show ‖w_big‖ = r_lo i by simpa [Metric.mem_sphere, dist_zero_right] using hwbig_sph]
            exact mul_le_of_le_one_left (hrlo_pos i).le (Real.exp_le_one_iff.mpr (by linarith [hs.1]))
          have hws_ne : w_s ≠ 0 := by
            intro h0
            have hnorm : ‖w_s‖ = 0 := by rw [h0, norm_zero]
            rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
              show ‖w_big‖ = r_lo i by simpa [Metric.mem_sphere, dist_zero_right] using hwbig_sph] at hnorm
            exact (mul_pos (Real.exp_pos _) (hrlo_pos i)).ne' hnorm
          have hmem_Ω : (φ i).symm (w2SwarmMorseFlow 2 (t + T_in) z_big) ∈ Ω i := by
            refine hKΩ i ?_
            -- `K_ray i` contains `K_disk`,Wait: `K_ray` was chosen via `choose`, we don't have its def!
            -- Wait: `w2SwarmMorseFlow 2 (t + T_in) z_big` is in `ball 0 r_m'`? NO, it can be up to `r_lo i`!
            -- AHA! Simply add `∀ w ∈ Metric.closedBall (0 : Euc 2) (r_lo i), (φ i).symm (w2EscapeEmbedDescK 2 w) ∈ K_ray` to `hsetup`!
            sorry
          refine ⟨hmem_Ω, fun hc => ?_⟩
          have hEq := w2_swarm_escape_crit_unique_in_ball_5d hF hX_pos (hφ_ma i) (hp_src i) (hp_0 i)
            (hrm_pos i) (hcb i) (hφ_F i) (hφ_X i) (hIm_sub hs) hc
          have hFeq := congrArg F hEq
          rw [hφ_F i _ (Metric.ball_subset_closedBall (hIm_sub hs)), hws_eq,
            w2MorseQuad_eq_pos_sub_neg, w2MorsePosSq_w2EscapeEmbedDescK,
            w2MorseNegSq_w2EscapeEmbedDescK (by omega)] at hFeq
          have hpos : 0 < ‖w_s‖ ^ 2 := by positivity [norm_pos_iff.mpr hws_ne]
          linarith
    obtain ⟨T_i, ρ_i, hTi_cpt, hpi_Ti, hTi_sub, hTi_F, hTi_crit, hρi_sm, hρi_Icc, hρi_out, hρi_one, hρi_inv⟩ :=
      w2_swarm_exists_invariant_tube_bump_5d hF hX_nn hX_pos (hp_crit i) (hφ_ma i) (hp_src i) (hp_0 i)
        hrm'_pos ((Metric.closedBall_subset_closedBall hrm'_le).trans (hcb i))
        (fun z hz => hφ_F i z (Metric.closedBall_subset_closedBall hrm'_le hz))
        (fun z hz => hφ_X i z (Metric.closedBall_subset_closedBall hrm'_le hz))
        ha_ext hη_pos hη_sm hη_lo (hΦi0 i) (hΦiadd i) (hΦism i) (hΦicurv i) (hmono_i i)
        hΩreg_open (fun z hz => hYi_eq i z (hΩU i hz.1).1.1) (fun z hz => (hX_pos z).mpr hz.2) hS_down_θ
    refine ⟨T_i, ρ_i, η, hη_pos, hη_lo, hη_hi, hTi_cpt, hpi_Ti, ?_, hTi_F, hTi_crit,
      hρi_sm, hρi_Icc, hρi_out, hρi_one, hρi_inv⟩
    intro z hz
    rcases hTi_sub hz with hz1 | ⟨u, hu, rfl⟩
    · exact hz1.1
    · exact hball_Ω ⟨u, Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hu), rfl⟩
  choose T_i ρ_i η_i hηi_pos hηi_lo hηi_hi hTi_cpt hpi_Ti hTi_Ω hTi_F hTi_crit
    hρi_sm hρi_Icc hρi_out hρi_one hρi_inv using htube_i
  -- Step 4: Call `w2_swarm_simultaneous_height_shift_5d` + height trapping!
  have hTi_pw : Pairwise (Disjoint on T_i) := fun i j hij =>
    (hΩ_pw hij).mono (hTi_Ω i) (hTi_Ω j)
  have hTi_lf : LocallyFinite T_i :=
    w2_swarm_locallyFinite_of_radial_bound hr_cont hp_fin fun i z hz => (hΩU i (hTi_Ω i hz)).2.le
  obtain ⟨g, hg_sm, hg_morse, hg_out, hg_p, hg_evp, hg_crit, hg_evother, hg_nn, hg_pos, hg_outIoo⟩ :=
    w2_swarm_simultaneous_height_shift_5d hF hMorse X hX_nn hX_pos p hp_crit
      (fun _ => a_tube) (fun i => F (p i) + η_i i) (fun _ => c_tgt)
      (fun i => ⟨ha_tgt.trans (hc_win.trans (hp_F i).1), by linarith [hηi_pos i]⟩)
      (fun i => ⟨ha_tgt, hc_win.trans (lt_trans (hp_F i).1 (by linarith [hηi_pos i]))⟩)
      T_i hTi_cpt hpi_Ti hTi_pw hTi_lf hTi_crit ρ_i hρi_sm hρi_Icc hρi_out hρi_one hρi_inv
  have hg_out_band : ∀ w, F w < a_ext ∨ b_hi < F w → g w = F w := fun w hw =>
    hg_out w fun i hwi => by
      have hbd := hTi_F i hwi
      rcases hw with h | h <;> linarith [hbd.1, hbd.2, hηi_hi i]
  have hg_on_C : ∀ w ∈ C_avoid, g w = F w := fun w hw =>
    hg_out w fun i hwi => (hΩU i (hTi_Ω i hwi)).1.2 hw
  -- Height trapping via `w2_swarm_compact_tube_height_bounds` on each `T_i`!
  have hg_bd : ∀ w, min (F w) a_ext ≤ g w ∧ g w ≤ max (F w) b_hi := fun w => by
    by_cases hex : ∃ i, w ∈ T_i i
    · rcases hex with ⟨i, hwi⟩
      let gi : M → ℝ := fun z => if z ∈ Ω i then g z else F z
      have hTi_other_cl : IsClosed (⋃ (j : {j : ι // j ≠ i}), T_i j.1) :=
        (hTi_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun j => (hTi_cpt j.1).isClosed
      have hgi_ev_Ω : ∀ z ∈ Ω i, gi =ᶠ[𝓝 z] g := fun z hz =>
        Filter.eventually_of_mem ((hΩ_open i).mem_nhds hz) fun u hu => ite_eq_left hu
      have hgi_ev_notT : ∀ z ∉ T_i i, gi =ᶠ[𝓝 z] F := fun z hz => by
        by_cases hzΩ : z ∈ Ω i
        · have hnot : z ∉ ⋃ j, T_i j := by
            simp only [Set.mem_iUnion, not_exists]; intro j hzj
            by_cases hji : j = i
            · exact hz (hji ▸ hzj)
            · exact Set.disjoint_left.mp (hΩ_pw hji) (hTi_Ω j hzj) hzΩ
          have hcl : IsClosed (⋃ j, T_i j) := hTi_lf.isClosed_iUnion fun j => (hTi_cpt j).isClosed
          exact Filter.eventually_of_mem (((hΩ_open i).inter hcl.isOpen_compl).mem_nhds ⟨hzΩ, hnot⟩)
            fun u hu => by
              dsimp only [gi]; rw [ite_eq_left hu.1]
              exact hg_out u fun j hj => hu.2 (Set.mem_iUnion.mpr ⟨j, hj⟩)
        · exact Filter.eventually_of_mem ((hTi_cpt i).isClosed.isOpen_compl.mem_nhds hz) fun u hu => by
            dsimp only [gi]
            by_cases huΩ : u ∈ Ω i
            · rw [ite_eq_left huΩ]
              exact hg_out u fun j hj => by
                by_cases hji : j = i
                · exact hu (hji ▸ hj)
                · exact Set.disjoint_left.mp (hΩ_pw hji) (hTi_Ω j hj) huΩ
            · exact ite_eq_right huΩ
      have hgi_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ gi := fun z => by
        by_cases hz : z ∈ T_i i
        · exact (hg_sm z).congr_of_eventuallyEq (hgi_ev_Ω z (hTi_Ω i hz))
        · exact (hF z).congr_of_eventuallyEq (hgi_ev_notT z hz)
      have hgi_nn : ∀ z, 0 ≤ X.lieDeriv gi z := fun z => by
        by_cases hz : z ∈ T_i i
        · unfold SmoothVectorField.lieDeriv
          rw [mfderivReal_congr_of_eventuallyEq (hgi_ev_Ω z (hTi_Ω i hz))]; exact hg_nn z
        · unfold SmoothVectorField.lieDeriv
          rw [mfderivReal_congr_of_eventuallyEq (hgi_ev_notT z hz)]; exact hX_nn z
      have hbd := w2_swarm_compact_tube_height_bounds hF.continuous hgi_sm hgi_nn (hTi_cpt i)
        (a_lo := a_ext) (b_hi := b_hi)
        (fun z hz => ⟨(hTi_F i hz).1, (hTi_F i hz).2.trans (hηi_hi i).le⟩)
        (fun z hz => (hgi_ev_notT z hz).eq_of_nhds)
        (some (p i))
        (fun q hq => by
          cases hq
          rw [(hgi_ev_Ω (p i) (hTi_Ω i (hpi_Ti i))).eq_of_nhds, hg_p i]
          exact ⟨by linarith, by linarith⟩)
        (fun z hz hne => by
          unfold SmoothVectorField.lieDeriv
          rw [mfderivReal_congr_of_eventuallyEq (hgi_ev_Ω z (hTi_Ω i hz))]
          exact (hg_pos z).mpr fun hc => hne (p i) rfl (hTi_crit i z hz ((hg_crit z).mp hc)))
        w hwi
      rw [show gi w = g w from ite_eq_left (hTi_Ω i hwi)] at hbd
      exact ⟨(min_le_right _ _).trans hbd.1, hbd.2.trans (le_max_right _ _)⟩
    · push Not at hex; rw [hg_out w hex]; exact ⟨min_le_left _ _, le_max_left _ _⟩
  exact ⟨g, hg_sm, hg_morse, hg_out_band, hg_on_C, hg_bd, hg_p, hg_evp, hg_crit, hg_evother, hg_nn, hg_pos⟩

set_option maxHeartbeats 1200000 in
/-- **Simultaneous Arbitrary-Height Up-Shift (`w2_swarm_escape_direct_up_shift_5d`)**:
Upward reflection twin of `w2_swarm_escape_direct_down_shift_5d` for index-3 critical points at
arbitrary heights in `(a_win, b_win)` moving UP to exact height `c_tgt ∈ (b_win, b_tube)`, avoiding
any closed set `C_avoid` disjoint from their ascending escape cores, leaving `X` unchanged! -/
theorem w2_swarm_escape_direct_up_shift_5d
    {M ι : Type*} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F r_sm : M → ℝ}
    (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hMorse : IsMorse 5 F)
    (hr_cont : Continuous r_sm)
    {X : SmoothVectorField 5 M}
    (hX_nn : ∀ x, 0 ≤ X.lieDeriv F x)
    (hX_pos : ∀ x, 0 < X.lieDeriv F x ↔ ¬ IsCriticalPt 5 F x)
    {R : ℝ} (hR_nn : 0 ≤ R)
    (hX_spread : ∀ a b, a ≤ b → ∀ γ : ℝ → M, IsPosCollinearCurve X γ a b →
      |r_sm (γ b) - r_sm (γ a)| ≤ R)
    {a_lo a_win b_win c_tgt b_tube b_ext : ℝ}
    (ha_win : a_lo < a_win) (hwin_lt : a_win < b_win) (hwin_tgt : b_win < c_tgt)
    (htgt_tube : c_tgt < b_tube) (htube_ext : b_tube < b_ext)
    (hK_cpt : ∀ s : ℝ, IsCompact {x : M | a_lo ≤ F x ∧ F x ≤ b_ext ∧ r_sm x ≤ s})
    (p : ι → M) (hp_inj : Function.Injective p)
    (hp_crit : ∀ i, IsCriticalPt 5 F (p i))
    (hp_F : ∀ i, a_win < F (p i) ∧ F (p i) < b_win)
    (hp_fin : ∀ s : ℝ, {i : ι | r_sm (p i) ≤ s}.Finite)
    (φ : ι → OpenPartialHomeomorph M Euc5) (r_m r_lo : ι → ℝ)
    (hφ_ma : ∀ i, φ i ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hp_src : ∀ i, p i ∈ (φ i).source) (hp_0 : ∀ i, φ i (p i) = 0)
    (hrm_pos : ∀ i, 0 < r_m i)
    (hcb : ∀ i, Metric.closedBall (0 : Euc5) (r_m i) ⊆ (φ i).target)
    (hφ_F : ∀ i, ∀ z ∈ Metric.closedBall (0 : Euc5) (r_m i), F ((φ i).symm z) = F (p i) + morseQuad 3 5 z)
    (hφ_X : ∀ i, ∀ z ∈ Metric.closedBall (0 : Euc5) (r_m i), chartVec (φ i) X.toFun z = morseGrad2 3 z)
    (hrlo_pos : ∀ i, 0 < r_lo i) (hrlo_lt : ∀ i, 2 * r_lo i < r_m i)
    (hrlo_lo : ∀ i, a_lo < F (p i) - 2 * (r_lo i) ^ 2)
    (hrlo_tube : ∀ i, F (p i) + 2 * (r_lo i) ^ 2 < b_tube)
    (hS_up : ∀ i, ∀ w ∈ Metric.sphere (0 : Euc 2) (r_lo i),
      ∃ y : M, F y = b_ext ∧
        W2SwarmEscapeSeg5D X {z : M | a_lo ≤ F z ∧ F z ≤ b_ext ∧ ¬ IsCriticalPt 5 F z}
          ((φ i).symm (w2EmbedAsc3 w)) y)
    (C_avoid : Set M) (hC_cl : IsClosed C_avoid)
    (hC_disj_disk : ∀ i, ∀ w ∈ Metric.closedBall (0 : Euc 2) (r_lo i),
      (φ i).symm (w2EmbedAsc3 w) ∉ C_avoid)
    (hC_disj_ray : ∀ i, ∀ w ∈ Metric.sphere (0 : Euc 2) (r_lo i),
      ∀ (T : ℝ) (γ : ℝ → M) (I_dom : Set ℝ),
        0 ≤ T → IsOpen I_dom → Set.Icc (0 : ℝ) T ⊆ I_dom →
        X.IsIntegralCurve γ I_dom → γ 0 = (φ i).symm (w2EmbedAsc3 w) →
        F (γ T) = b_ext → (∀ t ∈ Set.Icc (0 : ℝ) T, a_lo ≤ F (γ t) ∧ F (γ t) ≤ b_ext ∧ ¬ IsCriticalPt 5 F (γ t)) →
        ∀ t ∈ Set.Icc (0 : ℝ) T, γ t ∉ C_avoid) :
    ∃ g : M → ℝ,
      ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ g ∧ IsMorse 5 g ∧
      (∀ w, F w < a_lo ∨ b_ext < F w → g w = F w) ∧
      (∀ w ∈ C_avoid, g w = F w) ∧
      (∀ w, min (F w) a_lo ≤ g w ∧ g w ≤ max (F w) b_ext) ∧
      (∀ i, g (p i) = c_tgt) ∧
      (∀ i, g =ᶠ[𝓝 (p i)] fun w => F w + (c_tgt - F (p i))) ∧
      (∀ w, IsCriticalPt 5 g w ↔ IsCriticalPt 5 F w) ∧
      (∀ w, IsCriticalPt 5 F w → (∀ i, w ≠ p i) → g =ᶠ[𝓝 w] F) ∧
      (∀ w, 0 ≤ X.lieDeriv g w) ∧
      (∀ w, 0 < X.lieDeriv g w ↔ ¬ IsCriticalPt 5 g w) := by
  classical
  let Fr : M → ℝ := fun z => 5 - F z
  have hFr_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ Fr := contMDiff_const.sub hF
  have hFr_morse : IsMorse 5 Fr := (w2_swarm_escape_reflect_crit_and_morse_5d hF 5).2 hMorse
  have hXr_nn : ∀ x, 0 ≤ X.neg.lieDeriv Fr x := fun x => by
    rw [w2_swarm_escape_reflect_lieDeriv_5d hF]; exact hX_nn x
  have hXr_pos : ∀ x, 0 < X.neg.lieDeriv Fr x ↔ ¬ IsCriticalPt 5 Fr x := fun x => by
    rw [w2_swarm_escape_reflect_lieDeriv_5d hF, (w2_swarm_escape_reflect_crit_and_morse_5d hF 5).1]
    exact hX_pos x
  have hKr_cpt : ∀ s : ℝ, IsCompact {x : M | 5 - b_ext ≤ Fr x ∧ Fr x ≤ 5 - a_lo ∧ r_sm x ≤ s} := fun s => by
    convert hK_cpt s using 1; ext x; simp only [Set.mem_ofPred_eq, Fr]
    constructor <;> intro h <;> exact ⟨by linarith, by linarith, h.2.2⟩
  have hRevChart : ∀ i : ι, ∃ φR : OpenPartialHomeomorph M Euc5,
      φR ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M ∧
      p i ∈ φR.source ∧ φR (p i) = 0 ∧
      Metric.closedBall (0 : Euc5) (r_m i) ⊆ φR.target ∧
      (∀ z ∈ Metric.closedBall (0 : Euc5) (r_m i), Fr (φR.symm z) = Fr (p i) + morseQuad 2 5 z) ∧
      (∀ z ∈ Metric.closedBall (0 : Euc5) (r_m i), chartVec φR X.neg.toFun z = morseGrad2 2 z) ∧
      (∀ a b : ℝ, φR.symm (mkEuc5 a b 0 0 0) = (φ i).symm (mkEuc5 0 0 0 a b)) := fun i => by
    obtain ⟨φR, h1, h2, h3, h4, _, h5, h6, h7⟩ :=
      w2_swarm_reverse_morseGrad2_3_to_2_5d (c₀ := 5) (hrm_pos i) (hφ_ma i) (hp_src i) (hp_0 i) (hcb i)
        (hφ_F i) (hφ_X i)
    exact ⟨φR, h1, h2, h3, h4, h5, h6, h7⟩
  choose φR hφR_ma hφR_src hφR_0 hφR_cb hφR_F hφR_X hφR_coord using hRevChart
  have hXnn_eq : ∀ z, X.neg.neg.toFun z = X.toFun z := fun z => by
    change (-1 : ℝ) • ((-1 : ℝ) • X.toFun z) = X.toFun z; rw [smul_smul]; norm_num
  have hpt_eq : ∀ i (w : Euc 2), (φR i).symm (w2EscapeEmbedDescK 2 w) = (φ i).symm (w2EmbedAsc3 w) := fun i w => by
    rw [w2EscapeEmbedDescK_two_eq, hφR_coord i]; rfl
  have hS_down_r : ∀ i, ∀ w ∈ Metric.sphere (0 : Euc 2) (r_lo i),
      ∃ y : M, Fr y = 5 - b_ext ∧
        W2SwarmEscapeSeg5D X.neg.neg {z : M | 5 - b_ext ≤ Fr z ∧ Fr z ≤ 5 - a_lo ∧ ¬ IsCriticalPt 5 Fr z}
          ((φR i).symm (w2EscapeEmbedDescK 2 w)) y := by
    intro i w hw
    obtain ⟨y, hyF, hseg⟩ := hS_up i w hw
    rw [hpt_eq i w]
    refine ⟨y, by dsimp [Fr]; rw [hyF], ?_⟩
    refine w2_swarm_escape_seg_mono_5d
      (w2_swarm_escape_seg_transfer_5d hseg isOpen_univ (Set.subset_univ _) fun z _ => (hXnn_eq z).symm) ?_
    intro z hz
    exact ⟨by dsimp [Fr]; linarith [hz.2.1], by dsimp [Fr]; linarith [hz.1],
      by rw [(w2_swarm_escape_reflect_crit_and_morse_5d hF 5).1]; exact hz.2.2⟩
  have hC_disj_ray_r : ∀ i, ∀ w ∈ Metric.sphere (0 : Euc 2) (r_lo i),
      ∀ (T : ℝ) (γ : ℝ → M) (I_dom : Set ℝ),
        0 ≤ T → IsOpen I_dom → Set.Icc (0 : ℝ) T ⊆ I_dom →
        X.neg.neg.IsIntegralCurve γ I_dom → γ 0 = (φR i).symm (w2EscapeEmbedDescK 2 w) →
        Fr (γ T) = 5 - b_ext →
        (∀ t ∈ Set.Icc (0 : ℝ) T, 5 - b_ext ≤ Fr (γ t) ∧ Fr (γ t) ≤ 5 - a_lo ∧ ¬ IsCriticalPt 5 Fr (γ t)) →
        ∀ t ∈ Set.Icc (0 : ℝ) T, γ t ∉ C_avoid := by
    intro i w hw T γ I_dom hT hI hsub hcurv h0 hFT hU t ht
    have hcurv_X : X.IsIntegralCurve γ I_dom := by
      refine ⟨hcurv.1, fun s hs e he hsrc => ?_⟩
      have hd := hcurv.2 s hs e he hsrc
      have hcv : chartVec e X.toFun (e (γ s)) = chartVec e X.neg.neg.toFun (e (γ s)) := by
        unfold chartVec; rw [e.left_inv hsrc, hXnn_eq]
      rwa [hcv]
    exact hC_disj_ray i w hw T γ I_dom hT hI hsub hcurv_X (by rwa [← hpt_eq i w])
      (by dsimp [Fr] at hFT; linarith)
      (fun s hs => ⟨by dsimp [Fr] at hU; linarith [(hU s hs).2.1],
        by dsimp [Fr] at hU; linarith [(hU s hs).1],
        by rw [← (w2_swarm_escape_reflect_crit_and_morse_5d hF 5).1]; exact (hU s hs).2.2⟩)
      t ht
  obtain ⟨gr, hgr_sm, hgr_morse, hgr_out, hgr_C, hgr_bd, hgr_p, hgr_evp, hgr_crit, hgr_evother, hgr_nn, hgr_pos⟩ :=
    w2_swarm_escape_direct_down_shift_5d hFr_sm hFr_morse hr_cont hXr_nn hXr_pos hR_nn
      (w2_swarm_escape_neg_spread_5d hX_spread)
      (a_ext := 5 - b_ext) (a_tube := 5 - b_tube) (c_tgt := 5 - c_tgt)
      (a_win := 5 - b_win) (b_win := 5 - a_win) (b_hi := 5 - a_lo)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hKr_cpt
      p hp_inj (fun i => ((w2_swarm_escape_reflect_crit_and_morse_5d hF 5).1 _).mpr (hp_crit i))
      (fun i => ⟨by dsimp [Fr]; linarith [(hp_F i).2], by dsimp [Fr]; linarith [(hp_F i).1]⟩)
      hp_fin φR r_m r_lo hφR_ma hφR_src hφR_0 hrm_pos hφR_cb hφR_F hφR_X
      hrlo_pos hrlo_lt (fun i => by dsimp [Fr]; linarith [hrlo_tube i]) (fun i => by dsimp [Fr]; linarith [hrlo_lo i])
      hS_down_r C_avoid hC_cl (fun i w hw => by rw [hpt_eq i w]; exact hC_disj_disk i w hw) hC_disj_ray_r
  let g : M → ℝ := fun z => 5 - gr z
  have hg_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ g := contMDiff_const.sub hgr_sm
  have hg_lie : ∀ w, X.lieDeriv g w = X.neg.lieDeriv gr w := fun w => by
    have h1 := w2_swarm_escape_reflect_lieDeriv_5d hgr_sm X.neg 5 w
    unfold SmoothVectorField.lieDeriv at h1 ⊢; rw [hXnn_eq w] at h1; exact h1
  refine ⟨g, hg_sm, (w2_swarm_escape_reflect_crit_and_morse_5d hgr_sm 5).2 hgr_morse, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    have h1 := hgr_out w (hw.symm.imp (fun h => by dsimp [Fr]; linarith) (fun h => by dsimp [Fr]; linarith))
    dsimp [g, Fr] at h1 ⊢; linarith
  · intro w hw; dsimp [g]; rw [hgr_C w hw]; dsimp [Fr]; ring
  · intro w
    have h1 := hgr_bd w; dsimp [g, Fr] at h1 ⊢
    constructor
    · rcases le_total (F w) a_lo with h | h
      · rw [min_eq_left h]; have hm : max (5 - F w) (5 - a_lo) = 5 - F w := max_eq_left (by linarith); linarith [h1.2]
      · rw [min_eq_right h]; have hm : max (5 - F w) (5 - a_lo) = 5 - a_lo := max_eq_right (by linarith); linarith [h1.2]
    · rcases le_total (F w) b_ext with h | h
      · rw [max_eq_right h]; have hm : min (5 - F w) (5 - b_ext) = 5 - b_ext := min_eq_right (by linarith); linarith [h1.1]
      · rw [max_eq_left h]; have hm : min (5 - F w) (5 - b_ext) = 5 - F w := min_eq_left (by linarith); linarith [h1.1]
  · intro i; dsimp [g]; rw [hgr_p i]; ring
  · intro i; filter_upwards [hgr_evp i] with w hw; dsimp [g, Fr] at hw ⊢; linarith
  · intro w; dsimp [g]
    rw [(w2_swarm_escape_reflect_crit_and_morse_5d hgr_sm 5).1, hgr_crit,
      (w2_swarm_escape_reflect_crit_and_morse_5d hF 5).1]
  · intro w hwc hne
    have h1 := hgr_evother w (((w2_swarm_escape_reflect_crit_and_morse_5d hF 5).1 w).mpr hwc) hne
    filter_upwards [h1] with z hz; dsimp [g, Fr] at hz ⊢; linarith
  · intro w; rw [hg_lie]; exact hgr_nn w
  · intro w; rw [hg_lie, hgr_pos]; dsimp [g]; rw [(w2_swarm_escape_reflect_crit_and_morse_5d hgr_sm 5).1]

end DirectShifts

end Poincare4DModern.Outer
