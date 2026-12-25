import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_SwarmEscape_Core5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_SwarmTrade05G_RegularTransits

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #6 Final Seal — Level-Shift & Equi-Height Separation Engine (`05J_LevelShiftEngine`)

Pure 5-manifold engines built solely on already-compiled `SwarmEscape_Codim2Sep5D`,
`SwarmEscape_Core5D`, `SwarmTrade02B_HeightShift5D`, `SwarmTrade04A_CancelCore`, and
`SwarmTrade05G_TransitComposition`:

1. `w2_swarm_05j_regular_hit_transit_5d`: forward regular hitting transit across a critical-free band.
2. `w2_swarm_05j_sep_escape_past_level_5d`: 3-color codimension-2 separation separating a radially
   finite family of smooth 1-spheres from an equi-height critical level of index 2 or 3, yielding
   clean regular escape past that level with bounded spread.
3. `w2_swarm_05j_equi_down_shift_5d`: simultaneous equi-height down-shift of index-2 critical points
   with escaping descending 1-spheres, leaving `X` identically unchanged.
4. `w2_swarm_05j_equi_up_shift_5d`: simultaneous equi-height up-shift of index-3 critical points
   with escaping ascending 1-spheres, via height/field reversal.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical

private abbrev Euc5 := Euc 5

/-! ## Section 1 — Descending-Coordinate Embeddings and Regular Hitting Transits -/

section BasicHelpers

/-- Embed `Euc k` (`k ≤ 5`) into the first `k` (negative/descending) coordinates of `Euc 5`. -/
def w2EmbedDescK (k : ℕ) (w : Euc k) : Euc5 :=
  WithLp.toLp 2 fun i : Fin 5 => if h : i.1 < k then w ⟨i.1, h⟩ else 0

lemma contDiff_w2EmbedDescK (k : ℕ) : ContDiff ℝ ∞ (w2EmbedDescK k) := by
  let toEuc : (Fin 5 → ℝ) ≃L[ℝ] Euc5 :=
    (WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)).symm.toContinuousLinearEquiv
  refine toEuc.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  by_cases h : i.1 < k
  · simp only [h, ↓reduceDIte]
    exact (EuclideanSpace.proj (𝕜 := ℝ) (⟨i.1, h⟩ : Fin k)).contDiff
  · simp only [h, ↓reduceDIte]
    exact contDiff_const

lemma w2MorsePosSq_w2EmbedDescK {k : ℕ} (w : Euc k) :
    w2MorsePosSq k (w2EmbedDescK k w) = 0 := by
  rw [w2MorsePosSq_eq_zero_iff]
  intro i hi
  have hnot : ¬ i.1 < k := not_lt.mpr hi
  simp [w2EmbedDescK, hnot]

lemma w2MorseNegSq_w2EmbedDescK {k : ℕ} (hk : k ≤ 5) (w : Euc k) :
    w2MorseNegSq k (w2EmbedDescK k w) = ‖w‖ ^ 2 := by
  unfold w2MorseNegSq
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_bij (fun (i : Fin 5) (hi : i ∈ Finset.univ.filter (fun j : Fin 5 => j.1 < k)) =>
      (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin k))
    (fun _ _ => Finset.mem_univ _)
    (fun i₁ _ i₂ _ h => Fin.ext (Fin.mk.inj h))
    (fun j _ => ⟨⟨j.1, lt_of_lt_of_le j.2 hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
    (fun i hi => by
      have hlt : i.1 < k := (Finset.mem_filter.mp hi).2
      simp [w2EmbedDescK, hlt, Real.norm_eq_abs, sq_abs])

lemma norm_w2EmbedDescK {k : ℕ} (hk : k ≤ 5) (w : Euc k) :
    ‖w2EmbedDescK k w‖ = ‖w‖ := by
  have hsq : ‖w2EmbedDescK k w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [w2NormSq_eq_neg_add_pos k, w2MorseNegSq_w2EmbedDescK hk, w2MorsePosSq_w2EmbedDescK, add_zero]
  nlinarith [norm_nonneg (w2EmbedDescK k w), norm_nonneg w]

lemma exists_w2EmbedDescK_eq {k : ℕ} (hk : k ≤ 5) {z : Euc5} {r : ℝ} (hr : 0 < r)
    (hpos : w2MorsePosSq k z = 0) (hneg : w2MorseNegSq k z = r ^ 2) :
    ∃ w ∈ Metric.sphere (0 : Euc k) r, w2EmbedDescK k w = z := by
  let w : Euc k := WithLp.toLp 2 fun j : Fin k => z ⟨j.1, lt_of_lt_of_le j.2 hk⟩
  have heq : w2EmbedDescK k w = z := by
    ext i
    change (if h : i.1 < k then w ⟨i.1, h⟩ else 0) = z i
    by_cases h : i.1 < k
    · simp only [h, ↓reduceDIte]; rfl
    · simp only [h, ↓reduceDIte]
      exact ((w2MorsePosSq_eq_zero_iff k z).mp hpos i (not_lt.mp h)).symm
  refine ⟨w, ?_, heq⟩
  rw [Metric.mem_sphere, dist_zero_right]
  have hsq : ‖w‖ ^ 2 = r ^ 2 := by rw [← w2MorseNegSq_w2EmbedDescK hk, heq, hneg]
  nlinarith [norm_nonneg w, hr]

/-- Forward regular hitting transit across a critical-free compact radial slab. -/
theorem w2_swarm_05j_regular_hit_transit_5d
    {M : Type} [MetricSpace M] [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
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
      W2SwarmTransit5D X {z : M | a_lo ≤ F z ∧ F z ≤ b_hi ∧ ¬ IsCriticalPt 5 F z} x₀ y := by
  let K : Set M := {x : M | a_lo ≤ F x ∧ F x ≤ b_hi ∧ r_sm x ≤ r_sm x₀ + R}
  obtain ⟨Y, W, _, Φ, hW_open, hKW, _, _, _, hY_eq, _, ⟨η, _, hη_Icc, hY_smul⟩,
    hΦ0, hΦadd, hΦsm, hΦcurv⟩ :=
    exists_w2_compact_cutoff_flow_5d X hK_cpt isOpen_univ (Set.subset_univ K)
  obtain ⟨T, hT_pos, hFT, hstay⟩ :=
    w2_swarm_escape_forward_regular_hit_5d hF hX_nn hX_pos hR_nn hX_spread hY_eq hη_Icc hY_smul
      hΦ0 hΦadd hΦsm hΦcurv ha_x₀ hx₀_b hK_cpt hKW hnocrit
  refine ⟨Φ T x₀, hFT, w2_swarm_transit_of_cutoff_5d hW_open hY_eq Φ hΦ0 hΦcurv x₀ hT_pos fun t ht => ?_⟩
  have hs := hstay t ht
  exact ⟨hs.2.2.2, ha_x₀.trans hs.1, hs.2.1,
    hnocrit _ hs.1 hs.2.1 (by linarith [(abs_le.mp hs.2.2.1).2])⟩

/-- Two forward `X`-integral curves starting at the same point on open domains containing `[0, ∞)`
agree for all `t ≥ 0`, hence cannot converge to distinct limits. -/
lemma w2_swarm_05j_forward_limit_unique_5d
    {M : Type} [MetricSpace M] [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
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

end BasicHelpers

/-! ## Section 2 — Clean Escape Past One Equi-Height Critical Level via Codim-2 Separation -/

section SepEscapePastLevel

set_option maxHeartbeats 1800000 in
/-- **Clean Escape Past One Equi-Height Critical Level (`w2_swarm_05j_sep_escape_past_level_5d`)**:
Given a bounded-spread gradient-like field `(F, X, R)`, a critical-free band `[a_lo, b_hi]`
containing `c₁ < c₂`, an upper critical level `c_hi ∈ (b_hi, b_slab)` where EVERY critical point
in `[c₂, b_slab]` has exact height `c_hi` and index `k_hi ∈ {2, 3}` with an adapted Morse germ, and
a radially finite family of smooth 1-spheres `S_lo i` (`i : I`) escaping forward to `c₁`, constructs
a 3-color codimension-2 separating perturbation `X_sep` (unchanged outside `F⁻¹(c₁, c₂)`,
preserving `X.lieDeriv F` identically, with uniform global radial spread `R_sep`) such that EVERY
point of EVERY `S_lo i` escapes cleanly forward past `c_hi` all the way to `b_slab`! -/
theorem w2_swarm_05j_sep_escape_past_level_5d
    {M I J : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F r_sm : M → ℝ}
    (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hr_cont : Continuous r_sm)
    {F_min F_max a_slab a_lo c₁ c₂ b_hi c_hi b_slab : ℝ}
    (hF_bounds : ∀ x : M, F_min ≤ F x ∧ F x ≤ F_max)
    (hF_lo : F_min ≤ a_slab) (ha_slab : a_slab < a_lo) (ha_c₁ : a_lo < c₁)
    (hc₁_c₂ : c₁ < c₂) (hc₂_b : c₂ < b_hi) (hb_chi : b_hi < c_hi)
    (hchi_b : c_hi < b_slab) (hF_hi : b_slab ≤ F_max)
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
    (hq_F : ∀ j : J, F (q_hi j) = c_hi)
    (hq_germ : ∀ j : J, W2SwarmEscapeGerm5D F X (q_hi j) k_hi)
    (hq_fin : ∀ s : ℝ, {j : J | r_sm (q_hi j) ≤ s}.Finite)
    {r_lo : I → ℝ} (hr_lo : ∀ i, 0 < r_lo i)
    {S_lo : I → Euc 2 → M}
    (hS_sm : ∀ i, ∃ U_s : Set (Euc 2), IsOpen U_s ∧ Metric.sphere (0 : Euc 2) (r_lo i) ⊆ U_s ∧
      ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc5)) ∞ (S_lo i) U_s)
    (hS_fin : ∀ s : ℝ, {i : I | ∃ w ∈ Metric.sphere (0 : Euc 2) (r_lo i), r_sm (S_lo i w) ≤ s}.Finite)
    (hS_esc : ∀ i, ∀ w ∈ Metric.sphere (0 : Euc 2) (r_lo i),
      ∃ y : M, F y = c₁ ∧
        W2SwarmTransit5D X {z : M | a_slab ≤ F z ∧ F z ≤ c₁ ∧ ¬ IsCriticalPt 5 F z} (S_lo i w) y) :
    ∃ (X_sep : SmoothVectorField 5 M) (R_sep : ℝ),
      0 ≤ R_sep ∧
      (∀ x, X_sep.lieDeriv F x = X.lieDeriv F x) ∧
      (∀ x, F x ∉ Set.Ioo c₁ c₂ → X_sep.toFun x = X.toFun x) ∧
      (∀ a b, a ≤ b → ∀ γ : ℝ → M, IsPosCollinearCurve X_sep γ a b →
        |r_sm (γ b) - r_sm (γ a)| ≤ R_sep) ∧
      (∀ i, ∀ w ∈ Metric.sphere (0 : Euc 2) (r_lo i),
        ∃ y : M, F y = b_slab ∧
          W2SwarmTransit5D X_sep {z : M | a_slab ≤ F z ∧ F z ≤ b_slab ∧ ¬ IsCriticalPt 5 F z}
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
      fun x hx => ⟨ha_slab.le.trans hx.1, hx.2.1.trans (hb_chi.le.trans hchi_b.le), hx.2.2⟩
  have hX_pos_band : ∀ x : M, a_lo ≤ F x → F x ≤ b_hi → 0 < X.lieDeriv F x := fun x h1 h2 =>
    (hX_pos x).mpr (hreg_band x h1 h2)
  have hreg_mid : ∀ x : M, F x = (c₁ + c₂) / 2 → ¬ IsCriticalPt 5 F x := fun x hx =>
    hreg_band x (by linarith) (by linarith)
  obtain ⟨strip⟩ := w2_swarm_escape_boundedSpread_strip_product_5d hF hr_cont hR_nn hX_spread
    (a_lo := a_lo) (c_mid := (c₁ + c₂) / 2) (b_hi := b_hi)
    (by linarith) (by linarith) hK_band hX_pos_band hreg_mid hx_mid
  -- Step 2: Push `S_lo` forward to `c₁` via `w2_swarm_escape_smooth_sphere_pushforward_5d`.
  have hS_esc' : ∀ i, ∀ w ∈ Metric.sphere (0 : Euc 2) (r_lo i),
      ∃ (T : ℝ) (γ : ℝ → M) (I_dom : Set ℝ),
        0 ≤ T ∧ IsOpen I_dom ∧ Set.Icc (0 : ℝ) T ⊆ I_dom ∧
        X.IsIntegralCurve γ I_dom ∧ γ 0 = S_lo i w ∧ F (γ T) = c₁ ∧
        0 < X.lieDeriv F (γ T) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) T, a_slab ≤ F (γ t) ∧ F (γ t) ≤ b_slab := by
    intro i w hw
    obtain ⟨y, hyF, T, γ, I_dom, hT, hI, hsub, hcurv, hγ0, hγT, hK⟩ := hS_esc i w hw
    refine ⟨T, γ, I_dom, hT.le, hI, hsub, hcurv, hγ0, by rw [hγT, hyF], ?_, fun t ht => ?_⟩
    · exact (hX_pos _).mpr (hK T ⟨hT.le, le_rfl⟩).2.2
    · exact ⟨(hK t ht).1, (hK t ht).2.1.trans (by linarith)⟩
  obtain ⟨α, KA, UA, hKA_cpt, hUA_open, hKA_sub, hα_sm, hα_lvl, hα_fin, hα_cov⟩ :=
    w2_swarm_escape_smooth_sphere_pushforward_5d hF hr_cont hX_nn hR_nn hX_spread
      (a_lo := a_slab) (c_tgt := c₁) (b_hi := b_slab)
      (by linarith) (by linarith) hK_cpt (d := 2) (by omega) hr_lo hS_sm hS_fin hS_esc'
  -- Step 3: Choose adapted charts and small local descending spheres `S_hi j` for each `q_hi j`,
  -- then pull `S_hi` backward to `c₂` via `(c_hi + c₂ - F, X.neg)`.
  have hq_chart : ∀ j : J, ∃ (φ : OpenPartialHomeomorph M Euc5) (r_m r_d : ℝ),
      φ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M ∧
      q_hi j ∈ φ.source ∧ φ (q_hi j) = 0 ∧
      0 < r_m ∧ Metric.closedBall (0 : Euc5) r_m ⊆ φ.target ∧
      (∀ z ∈ Metric.closedBall (0 : Euc5) r_m, F (φ.symm z) = c_hi + morseQuad k_hi 5 z) ∧
      (∀ z ∈ Metric.closedBall (0 : Euc5) r_m, chartVec φ X.toFun z = morseGrad2 k_hi z) ∧
      0 < r_d ∧ 2 * r_d ^ 2 < (r_m / 2) ^ 2 ∧ r_d < r_m / 2 ∧
      c₂ < c_hi - r_d ^ 2 ∧ r_m ^ 2 ≤ c_hi - c₂ ∧
      (∀ z ∈ Metric.closedBall (0 : Euc5) r_d, |r_sm (φ.symm z) - r_sm (q_hi j)| ≤ 1) := by
    intro j
    obtain ⟨φ, r_m, hφ_ma, hq_src, hq_0, hrm_pos, hcb, hφ_F, hφ_X⟩ := hq_germ j
    have h0t : (0 : Euc5) ∈ φ.target := hcb (Metric.mem_closedBall_self hrm_pos.le)
    have hq_symm0 : φ.symm 0 = q_hi j := by rw [← hq_0, φ.left_inv hq_src]
    have hcont : ContinuousAt (fun z => r_sm (φ.symm z)) 0 :=
      (hr_cont.continuousAt.comp (φ.continuousOn_symm.continuousAt (φ.open_target.mem_nhds h0t)))
    obtain ⟨ρ_r, hρr_pos, hρr_ball⟩ := Metric.mem_nhds_iff.mp
      (hcont.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1))))
    let r_m' : ℝ := min r_m (Real.sqrt (c_hi - c₂))
    have hrm'_pos : 0 < r_m' := lt_min hrm_pos (Real.sqrt_pos.mpr (by linarith))
    have hrm'_le : r_m' ≤ r_m := min_le_left _ _
    have hrm'_sq : r_m' ^ 2 ≤ c_hi - c₂ := by
      have h1 : r_m' ≤ Real.sqrt (c_hi - c₂) := min_le_right _ _
      nlinarith [Real.sq_sqrt (show 0 ≤ c_hi - c₂ by linarith), hrm'_pos]
    let r_d : ℝ := min (r_m' / 4) (min (Real.sqrt ((c_hi - c₂) / 2)) (ρ_r / 2))
    have hrd_pos : 0 < r_d := lt_min (by positivity) (lt_min (Real.sqrt_pos.mpr (by linarith)) (by positivity))
    have hrd_rm4 : r_d ≤ r_m' / 4 := min_le_left _ _
    have hrd_sq_hi : r_d ^ 2 ≤ (c_hi - c₂) / 2 := by
      have h1 : r_d ≤ Real.sqrt ((c_hi - c₂) / 2) := (min_le_right _ _).trans (min_le_left _ _)
      nlinarith [Real.sq_sqrt (show 0 ≤ (c_hi - c₂) / 2 by linarith), hrd_pos]
    have hrd_ρ : r_d < ρ_r := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (half_lt_self hρr_pos)
    refine ⟨φ, r_m', r_d, hφ_ma, hq_src, hq_0, hrm'_pos,
      (Metric.closedBall_subset_closedBall hrm'_le).trans hcb,
      fun z hz => by rw [← hq_F j]; exact hφ_F z (Metric.closedBall_subset_closedBall hrm'_le hz),
      fun z hz => hφ_X z (Metric.closedBall_subset_closedBall hrm'_le hz),
      hrd_pos, by nlinarith, by linarith, by linarith, hrm'_sq, fun z hz => ?_⟩
    have hz_b : z ∈ Metric.ball (0 : Euc5) ρ_r := Metric.closedBall_subset_ball hrd_ρ hz
    have hdist : dist (r_sm (φ.symm z)) (r_sm (φ.symm 0)) < 1 := hρr_ball hz_b
    rw [Real.dist_eq, hq_symm0] at hdist
    exact hdist.le
  choose φ_q r_mq r_dq hφq_ma hq_src hq_0 hrmq_pos hcb_q hφq_F hφq_X hrdq_pos hrdq_η hrdq_half
    hrdq_c₂ hrmq_sq hrdq_rad using hq_chart
  let F_rev : M → ℝ := fun z => (c_hi + c₂) - F z
  have hFrev_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F_rev := contMDiff_const.sub hF
  have hXneg_nn : ∀ x, 0 ≤ X.neg.lieDeriv F_rev x := fun x => by
    rw [w2_swarm_escape_reflect_lieDeriv_5d hF]; exact hX_nn x
  have hXneg_pos : ∀ x, 0 < X.neg.lieDeriv F_rev x ↔ ¬ IsCriticalPt 5 F_rev x := fun x => by
    rw [w2_swarm_escape_reflect_lieDeriv_5d hF, (w2_swarm_escape_reflect_crit_and_morse_5d hF _).1]
    exact hX_pos x
  have hXneg_spread := w2_swarm_escape_neg_spread_5d hX_spread
  have hKrev_cpt : ∀ s : ℝ, IsCompact {x : M | c₂ ≤ F_rev x ∧ F_rev x ≤ c_hi ∧ r_sm x ≤ s} := fun s =>
    (hK_cpt s).of_isClosed_subset
      ((isClosed_le continuous_const hFrev_sm.continuous).inter
        ((isClosed_le hFrev_sm.continuous continuous_const).inter (isClosed_le hr_cont continuous_const)))
      fun x hx => ⟨by dsimp [F_rev] at hx; linarith, by dsimp [F_rev] at hx; linarith, hx.2.2⟩
  let S_hi : J → Euc k_hi → M := fun j w => (φ_q j).symm (w2EmbedDescK k_hi w)
  have hShi_sm : ∀ j, ∃ U_s : Set (Euc k_hi), IsOpen U_s ∧
      Metric.sphere (0 : Euc k_hi) (r_dq j) ⊆ U_s ∧
      ContMDiffOn (𝓘(ℝ, Euc k_hi)) (𝓘(ℝ, Euc5)) ∞ (S_hi j) U_s := fun j => by
    let U_s : Set (Euc k_hi) := Metric.ball (0 : Euc k_hi) (r_mq j)
    refine ⟨U_s, Metric.isOpen_ball, fun w hw => ?_, ?_⟩
    · rw [Metric.mem_sphere, dist_zero_right] at hw
      rw [Metric.mem_ball, dist_zero_right, hw]; linarith [hrdq_half j, hrmq_pos j]
    · exact (contMDiffOn_symm_of_mem_maximalAtlas (hφq_ma j)).comp
        (contDiff_w2EmbedDescK k_hi).contMDiff.contMDiffOn fun w hw =>
        hcb_q j (Metric.ball_subset_closedBall (by
          rw [Metric.mem_ball, dist_zero_right, norm_w2EmbedDescK hk_le5]
          simpa [U_s, Metric.mem_ball, dist_zero_right] using hw))
  have hShi_fin : ∀ s : ℝ, {j : J | ∃ w ∈ Metric.sphere (0 : Euc k_hi) (r_dq j), r_sm (S_hi j w) ≤ s}.Finite := fun s =>
    (hq_fin (s + 1)).subset fun j ⟨w, hw, hrw⟩ => by
      have hcb_w : w2EmbedDescK k_hi w ∈ Metric.closedBall (0 : Euc5) (r_dq j) := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_w2EmbedDescK hk_le5]
        rw [Metric.mem_sphere, dist_zero_right] at hw; exact hw.le
      have hrad := hrdq_rad j _ hcb_w
      change r_sm (q_hi j) ≤ s + 1
      linarith [(abs_le.mp hrad).1]
  have hShi_F : ∀ j, ∀ w ∈ Metric.sphere (0 : Euc k_hi) (r_dq j), F (S_hi j w) = c_hi - (r_dq j) ^ 2 := by
    intro j w hw
    have hw_n : ‖w‖ = r_dq j := by simpa [Metric.mem_sphere, dist_zero_right] using hw
    have hcb_w : w2EmbedDescK k_hi w ∈ Metric.closedBall (0 : Euc5) (r_mq j) := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_w2EmbedDescK hk_le5, hw_n]
      linarith [hrdq_half j, hrmq_pos j]
    dsimp only [S_hi]
    rw [hφq_F j _ hcb_w, w2MorseQuad_eq_pos_sub_neg k_hi, w2MorsePosSq_w2EmbedDescK,
      w2MorseNegSq_w2EmbedDescK hk_le5, hw_n]; ring
  have hShi_esc : ∀ j, ∀ w ∈ Metric.sphere (0 : Euc k_hi) (r_dq j),
      ∃ (T : ℝ) (γ : ℝ → M) (I_dom : Set ℝ),
        0 ≤ T ∧ IsOpen I_dom ∧ Set.Icc (0 : ℝ) T ⊆ I_dom ∧
        X.neg.IsIntegralCurve γ I_dom ∧ γ 0 = S_hi j w ∧ F_rev (γ T) = c_hi ∧
        0 < X.neg.lieDeriv F_rev (γ T) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) T, c₂ ≤ F_rev (γ t) ∧ F_rev (γ t) ≤ c_hi := by
    intro j w hw
    have hFw := hShi_F j w hw
    have hFrev_w : F_rev (S_hi j w) = c₂ + (r_dq j) ^ 2 := by dsimp [F_rev]; rw [hFw]; ring
    have hnocrit : ∀ x, F_rev (S_hi j w) ≤ F_rev x → F_rev x ≤ c_hi →
        r_sm x ≤ r_sm (S_hi j w) + R → ¬ IsCriticalPt 5 F_rev x := by
      intro x h1 h2 _ hc
      have hxc : IsCriticalPt 5 F x := ((w2_swarm_escape_reflect_crit_and_morse_5d hF _).1 x).mp hc
      obtain ⟨j', rfl⟩ := hq_all x (by dsimp [F_rev] at h2; linarith) (by dsimp [F_rev] at h1; linarith [sq_pos_of_pos (hrdq_pos j)]) hxc
      rw [hFrev_w] at h1
      have hqF' : F_rev (q_hi j') = c₂ := by dsimp [F_rev]; rw [hq_F j']; ring
      linarith [sq_pos_of_pos (hrdq_pos j)]
    obtain ⟨y, hyF, T, γ, I_dom, hT, hI, hsub, hcurv, hγ0, hγT, hK⟩ :=
      w2_swarm_05j_regular_hit_transit_5d hFrev_sm hXneg_nn hXneg_pos hR_nn hXneg_spread
        (a_lo := c₂) (b_hi := c_hi) (x₀ := S_hi j w)
        (by rw [hFrev_w]; linarith [sq_pos_of_pos (hrdq_pos j)])
        (by rw [hFrev_w]; linarith [hrdq_c₂ j])
        (hKrev_cpt _) hnocrit
    refine ⟨T, γ, I_dom, hT.le, hI, hsub, hcurv, hγ0, by rw [hγT, hyF],
      (hXneg_pos _).mpr (hK T ⟨hT.le, le_rfl⟩).2.2, fun t ht => ⟨(hK t ht).1, (hK t ht).2.1⟩⟩
  obtain ⟨β, KB, UB, hKB_cpt, hUB_open, hKB_sub, hβ_sm, hβ_lvl_rev, hβ_fin, hβ_cov⟩ :=
    w2_swarm_escape_smooth_sphere_pushforward_5d hFrev_sm hr_cont hXneg_nn hR_nn hXneg_spread
      (a_lo := c₂) (c_tgt := c_hi) (b_hi := c_hi)
      (by linarith) le_rfl hKrev_cpt hk_ge1 hrdq_pos hShi_sm hShi_fin hShi_esc
  have hβ_lvl : ∀ p, ∀ v ∈ UB p, F (β p v) = c₂ := fun p v hv => by
    have h1 := hβ_lvl_rev p v hv; dsimp [F_rev] at h1; linarith
  -- Step 4: Apply `w2_swarm_escape_global_codim2_sep_5d` on `(a_lo, c₁, c₂, b_hi)`!
  obtain ⟨S⟩ := w2_swarm_escape_global_codim2_sep_5d hF hr_cont hF_bounds
    (hF_lo.trans ha_slab.le) ha_c₁ hc₁_c₂ hc₂_b (hb_chi.le.trans (hchi_b.le.trans hF_hi))
    hX_nn hR_nn hX_spread hK_band hX_pos_band hreg_mid strip hdim_lt
    hKA_cpt hUA_open hKA_sub hα_sm hα_lvl hα_fin
    hKB_cpt hUB_open hKB_sub hβ_sm hβ_lvl hβ_fin
  -- Step 5: Certify clean forward escape of every `S_lo i w` under `S.X_sep` to `b_slab`!
  have hXsep_nn : ∀ x, 0 ≤ S.X_sep.lieDeriv F x := fun x => by rw [S.hX_lie]; exact hX_nn x
  have hXsep_pos : ∀ x, 0 < S.X_sep.lieDeriv F x ↔ ¬ IsCriticalPt 5 F x := fun x => by
    rw [S.hX_lie]; exact hX_pos x
  refine ⟨S.X_sep, S.R_sep, S.hR_nn, S.hX_lie,
    fun x hx => S.hX_out x fun h => hx ⟨lt_trans (by linarith [S.hδ_pos]) h.1, lt_trans h.2 (by linarith [S.hδ_pos])⟩,
    S.hX_spread, ?_⟩
  intro i w hw
  -- Leg 1: `S_lo i w → y₁` at level `c₁` (since `S.X_sep = X` on `{F ≤ c₁}`)!
  obtain ⟨y₁, hy₁F, htr₁⟩ := hS_esc i w hw
  have htr₁_sep : W2SwarmTransit5D S.X_sep {z | a_slab ≤ F z ∧ F z ≤ b_slab ∧ ¬ IsCriticalPt 5 F z}
      (S_lo i w) y₁ :=
    w2_swarm_transit_mono_5d
      (w2_swarm_transit_transfer_5d htr₁ fun z hz =>
        (S.hX_out z fun h => by linarith [hz.2.1, h.1, S.hδ_pos]).symm)
      fun z hz => ⟨hz.1, hz.2.1.trans (by linarith), hz.2.2⟩
  -- Certify `y₁ = α (i, a_h) u_h` for some `u_h ∈ KA (i, a_h)`:
  obtain ⟨T₁, γ₁, I₁, hT₁, hI₁, hsub₁, hcurv₁, hγ0₁, hγT₁, hK₁⟩ := htr₁
  obtain ⟨a_h, u_h, hu_KA, hα_y₁⟩ := hα_cov i w hw T₁ γ₁ I₁ hT₁.le hI₁ hsub₁ hcurv₁ hγ0₁
    (by rw [hγT₁, hy₁F]) ((hX_pos _).mpr (hK₁ T₁ ⟨hT₁.le, le_rfl⟩).2.2)
    fun t ht => ⟨(hK₁ t ht).1, (hK₁ t ht).2.1.trans (by linarith)⟩
  rw [hγT₁] at hα_y₁
  -- Leg 2: `y₁ → y₂` across `[c₁, c₂]` via `w2_swarm_escape_sep_flow_transit_5d`!
  let m₁ := strip.π_M4 y₁
  have hy₁_Ψ : strip.Ψ (m₁, c₁) = y₁ := by
    have h := strip.hUcol_inv y₁ (by rw [hy₁F]; exact ha_c₁) (by rw [hy₁F]; linarith)
    simpa [m₁, hy₁F] using h
  obtain ⟨T₂, γ₂, I₂, hT₂, hI₂, hsub₂, hcurv₂, hγ0₂, hγT₂, hK₂⟩ :=
    w2_swarm_escape_sep_flow_transit_5d strip (fun x h1 h2 => hX_pos_band x h1.le h2.le) hX_pos
      ha_c₁ hc₁_c₂ hc₂_b S m₁
  let y₂ : M := strip.Ψ (S.Θ_tot m₁, c₂)
  have hy₂F : F y₂ = c₂ := (strip.hΨ_inv (S.Θ_tot m₁) c₂ ⟨ha_c₁.trans hc₁_c₂, hc₂_b⟩).2
  have htr₂_sep : W2SwarmTransit5D S.X_sep {z | a_slab ≤ F z ∧ F z ≤ b_slab ∧ ¬ IsCriticalPt 5 F z} y₁ y₂ :=
    ⟨T₂, γ₂, I₂, hT₂, hI₂, hsub₂, hcurv₂, by rw [hγ0₂, hy₁_Ψ], hγT₂,
      fun t ht => ⟨by linarith [(hK₂ t ht).1], by linarith [(hK₂ t ht).2.1], (hK₂ t ht).2.2⟩⟩
  have hy₂_ne_β : ∀ (p : J × (Fin k_hi × Bool)) (v : Euc (k_hi - 1)), v ∈ KB p → y₂ ≠ β p v := by
    intro p v hv
    have h := S.hsep_end (i, a_h) u_h hu_KA p v hv
    rw [S.hΦ_hi _ c₂ (by linarith [S.hδ_pos]), hα_y₁] at h
    exact h
  -- Leg 3: `y₂ → y₃` at level `b_slab` via forward dichotomy + `morse_crit_approach` contradiction!
  let K_slab : Set M := {z : M | c₂ ≤ F z ∧ F z ≤ b_slab ∧ r_sm z ≤ r_sm y₂ + S.R_sep}
  have hKslab_cpt : IsCompact K_slab :=
    (hK_cpt (r_sm y₂ + S.R_sep)).of_isClosed_subset
      ((isClosed_le continuous_const hF.continuous).inter
        ((isClosed_le hF.continuous continuous_const).inter (isClosed_le hr_cont continuous_const)))
      fun z hz => ⟨by linarith [hz.1], hz.2.1, hz.2.2⟩
  let J_near : Set J := {j : J | r_sm (q_hi j) ≤ r_sm y₂ + S.R_sep}
  have hJnear_fin : J_near.Finite := hq_fin (r_sm y₂ + S.R_sep)
  let K_big : Set M := K_slab ∪ ⋃ j ∈ J_near, (φ_q j).symm '' Metric.closedBall (0 : Euc5) (r_mq j)
  have hKbig_cpt : IsCompact K_big :=
    hKslab_cpt.union (hJnear_fin.isCompact_biUnion fun j _ =>
      (isCompact_closedBall 0 (r_mq j)).image_of_continuousOn
        ((φ_q j).continuousOn_symm.mono (hcb_q j)))
  obtain ⟨Y_c, W_c, _, Φ_c, hWc_open, hKWc, _, _, _, hYc_eq, _, ⟨η_c, _, hηc_Icc, hYc_smul⟩,
    hΦc0, hΦcadd, hΦcsm, hΦccurv⟩ :=
    exists_w2_compact_cutoff_flow_5d S.X_sep hKbig_cpt isOpen_univ (Set.subset_univ K_big)
  rcases w2_swarm_escape_forward_dichotomy_5d hF hXsep_nn hXsep_pos S.hR_nn S.hX_spread
      hYc_eq hηc_Icc hYc_smul hΦc0 hΦcadd hΦcsm hΦccurv
      (a_lo := c₂) (b_hi := b_slab) (x₀ := y₂)
      (by rw [hy₂F]) (by rw [hy₂F]; linarith) hKslab_cpt (Set.subset_union_left.trans hKWc) with
    ⟨T₃, hT₃_pos, hFT₃, hstay₃⟩ | ⟨q, hq_crit, hFq_lo, hFq_hi, hq_rad, hclust⟩
  · -- Clean forward escape to `b_slab`!
    have hreg₃ : ∀ t ∈ Set.Icc (0 : ℝ) T₃, ¬ IsCriticalPt 5 F (Φ_c t y₂) := by
      have hne : F (Φ_c T₃ y₂) ≠ F y₂ := by rw [hFT₃, hy₂F]; linarith
      refine w2_swarm_escape_regular_along_segment_5d hF hΦc0 hΦcadd hΦccurv
        (U_big := W_c ∩ {z | c₂ ≤ F z ∧ F z ≤ b_slab})
        (fun z hz => hYc_eq z hz.1)
        (fun z hz hzc => by
          obtain ⟨j, rfl⟩ := hq_all z hz.2.1 hz.2.2 hzc
          refine ⟨k_hi, w2_swarm_escape_germ_congr_5d (hq_germ j) Filter.EventuallyEq.rfl ?_⟩
          have ho : IsOpen {x : M | c₂ < F x} := isOpen_lt continuous_const hF.continuous
          have hmem : q_hi j ∈ {x : M | c₂ < F x} := by change c₂ < F (q_hi j); rw [hq_F j]; linarith
          exact Filter.eventually_of_mem (ho.mem_nhds hmem) fun x hx =>
            S.hX_out x fun h => by have hx' : c₂ < F x := hx; linarith [h.2, S.hδ_pos])
        hT₃_pos.le hne
        fun t ht => ⟨(hstay₃ t ht).2.2.2, by rw [hy₂F] at hstay₃; exact (hstay₃ t ht).1, (hstay₃ t ht).2.1⟩
    have htr₃_sep : W2SwarmTransit5D S.X_sep {z | a_slab ≤ F z ∧ F z ≤ b_slab ∧ ¬ IsCriticalPt 5 F z}
        y₂ (Φ_c T₃ y₂) :=
      w2_swarm_transit_of_cutoff_5d hWc_open hYc_eq Φ_c hΦc0 hΦccurv y₂ hT₃_pos fun t ht =>
        ⟨(hstay₃ t ht).2.2.2, by linarith [hy₂F, (hstay₃ t ht).1], (hstay₃ t ht).2.1, hreg₃ t ht⟩
    exact ⟨Φ_c T₃ y₂, hFT₃, w2_swarm_transit_trans_5d htr₁_sep (w2_swarm_transit_trans_5d htr₂_sep htr₃_sep)⟩
  · -- Contradiction: clustering at `q = q_hi j` forces `y₂ ∈ β`!
    rw [hy₂F] at hFq_lo
    obtain ⟨j, rfl⟩ := hq_all q hFq_lo hFq_hi hq_crit
    have hj_near : j ∈ J_near := hq_rad
    have hYc_nn : ∀ z, 0 ≤ Y_c.lieDeriv F z := fun z => by
      unfold SmoothVectorField.lieDeriv; rw [hYc_smul z, map_smul, smul_eq_mul]
      exact mul_nonneg (hηc_Icc z).1 (hXsep_nn z)
    have hmono_c : ∀ z, Monotone (fun t => F (Φ_c t z)) := fun z =>
      monotone_of_deriv_nonneg
        (fun t => ((hΦccurv z).hasDerivAt_comp isOpen_univ hF (Set.mem_univ t)).differentiableAt)
        (fun t => by rw [((hΦccurv z).hasDerivAt_comp isOpen_univ hF (Set.mem_univ t)).deriv]; exact hYc_nn _)
    have hXsep_ball : ∀ z ∈ Metric.closedBall (0 : Euc5) (r_mq j),
        chartVec (φ_q j) S.X_sep.toFun z = morseGrad2 k_hi z := by
      intro z hz
      have hFz : c₂ ≤ F ((φ_q j).symm z) := by
        rw [hφq_F j z hz, w2MorseQuad_eq_pos_sub_neg]
        have h1 : w2MorseNegSq k_hi z ≤ ‖z‖ ^ 2 := by
          linarith [w2NormSq_eq_neg_add_pos k_hi z, w2MorsePosSq_nonneg k_hi z]
        have h2 : ‖z‖ ≤ r_mq j := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
        have h3 : ‖z‖ ^ 2 ≤ (r_mq j) ^ 2 := by nlinarith [norm_nonneg z, hrmq_pos j]
        linarith [w2MorsePosSq_nonneg k_hi z, hrmq_sq j]
      unfold chartVec
      rw [S.hX_out _ (fun h => by linarith [h.2, S.hδ_pos])]
      exact hφq_X j z hz
    obtain ⟨T_h, z_hit, hTh_pos, hzhit_cb, hΦTh, hzhit_pos, hzhit_neg, hFTh⟩ :=
      w2_swarm_escape_morse_crit_approach_5d hF hΦc0 hΦcadd hΦcsm hΦccurv hmono_c hWc_open hYc_eq
        (hφq_ma j) (hq_src j) (hq_0 j) (hrmq_pos j) (hcb_q j)
        (fun x hx => hKWc (Or.inr (Set.mem_biUnion hj_near hx)))
        (fun z hz => by rw [hq_F j]; exact hφq_F j z hz)
        hXsep_ball (sq_pos_of_pos (hrdq_pos j)) (hrdq_η j)
        (by rw [hy₂F, hq_F j]; exact hrdq_c₂ j) hclust
    obtain ⟨w_hit, hw_sph, hw_eq⟩ := exists_w2EmbedDescK_eq hk_le5 (hrdq_pos j) hzhit_pos hzhit_neg
    -- The reversed curve `t ↦ Φ_c (T_h - t) y₂` is an `X.neg`-integral curve from `S_hi j w_hit` to `y₂`!
    have hstay_h : ∀ t ∈ Set.Icc (0 : ℝ) T_h, Φ_c t y₂ ∈ W_c ∧ c₂ ≤ F (Φ_c t y₂) ∧ F (Φ_c t y₂) ≤ c_hi := by
      intro t ht
      have hlo : c₂ ≤ F (Φ_c t y₂) := by
        have h0 : F y₂ ≤ F (Φ_c t y₂) := by simpa [hΦc0] using hmono_c y₂ ht.1
        linarith
      have hhi : F (Φ_c t y₂) ≤ c_hi := by
        have h1 : F (Φ_c t y₂) ≤ F (Φ_c T_h y₂) := hmono_c y₂ ht.2
        rw [hFTh, hq_F j] at h1; linarith [sq_pos_of_pos (hrdq_pos j)]
      have hsp : |r_sm (Φ_c t y₂) - r_sm y₂| ≤ S.R_sep := by
        simpa [hΦc0] using w2_nonnegative_smul_flow_spread_5d η_c (fun z => (hηc_Icc z).1) hYc_smul
          r_sm S.R_sep S.hR_nn S.hX_spread Φ_c hΦc0 hΦcadd hΦccurv y₂ 0 t ht.1
      exact ⟨hKWc (Or.inl ⟨hlo, hhi.trans hchi_b.le, by linarith [(abs_le.mp hsp).2]⟩), hlo, hhi⟩
    let γ_back : ℝ → M := fun t => Φ_c (T_h - t) y₂
    have hγb_cont : Continuous γ_back :=
      hΦcsm.continuous.comp ((continuous_const.sub continuous_id).prodMk continuous_const)
    let I_b : Set ℝ := γ_back ⁻¹' (W_c ∩ {z : M | c₂ - S.δ_buf < F z})
    have hIb_open : IsOpen I_b := (hWc_open.inter (isOpen_lt continuous_const hF.continuous)).preimage hγb_cont
    have hIb_sub : Set.Icc (0 : ℝ) T_h ⊆ I_b := fun t ht => by
      have hs := hstay_h (T_h - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      exact ⟨hs.1, by change c₂ - S.δ_buf < F (Φ_c (T_h - t) y₂); linarith [hs.2.1, S.hδ_pos]⟩
    have hγb_curv : X.neg.IsIntegralCurve γ_back I_b := by
      refine ⟨hγb_cont.continuousOn, fun t ht e he hsrc => ?_⟩
      have hlin : HasDerivAt (fun τ : ℝ => T_h - τ) (-1 : ℝ) t := by
        simpa using (hasDerivAt_id' t).const_sub T_h
      have hd := ((hΦccurv y₂).2 (T_h - t) (Set.mem_univ _) e he hsrc).scomp t hlin
      have hcv : (-1 : ℝ) • chartVec e Y_c.toFun (e (γ_back t)) = chartVec e X.neg.toFun (e (γ_back t)) := by
        have hlt : c₂ - S.δ_buf < F (γ_back t) := ht.2
        unfold chartVec SmoothVectorField.neg SmoothVectorField.smul
        rw [e.left_inv hsrc, hYc_eq _ ht.1, S.hX_out _ (fun h => by linarith [h.2, hlt]),
          map_smul, map_smul]
      rwa [hcv] at hd
    have hγb0 : γ_back 0 = S_hi j w_hit := by
      dsimp [γ_back, S_hi]; rw [sub_zero, hΦTh, hw_eq]
    have hγbT : γ_back T_h = y₂ := by dsimp [γ_back]; rw [sub_self, hΦc0]
    obtain ⟨a_b, v_b, hv_KB, hβ_eq⟩ := hβ_cov j w_hit hw_sph T_h γ_back I_b hTh_pos.le hIb_open
      hIb_sub hγb_curv hγb0 (by rw [hγbT]; dsimp [F_rev]; rw [hy₂F]; ring)
      (by rw [hγbT, hXneg_pos, (w2_swarm_escape_reflect_crit_and_morse_5d hF _).1]
          exact hreg_band y₂ (by rw [hy₂F]; linarith) (by rw [hy₂F]; exact hc₂_b.le))
      (fun t ht => by
        have hs := hstay_h (T_h - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
        dsimp [F_rev, γ_back]; exact ⟨by linarith [hs.2.2], by linarith [hs.2.1]⟩)
    rw [hγbT] at hβ_eq
    exact False.elim (hy₂_ne_β (j, a_b) v_b hv_KB hβ_eq.symm)

end SepEscapePastLevel

/-! ## Section 3 — Simultaneous Equi-Height Down-Shift (Index 2) and Up-Shift (Index 3) -/

section EquiHeightShifts

lemma w2EmbedDescK_two_eq (w : Euc 2) :
    w2EmbedDescK 2 w = mkEuc5 (w 0) (w 1) 0 0 0 := by
  apply euc5_ext <;> simp [w2EmbedDescK]

set_option maxHeartbeats 1800000 in
/-- **Simultaneous Equi-Height Down-Shift (`w2_swarm_05j_equi_down_shift_5d`)**:
Moves a radially finite family `p : ι → M` of index-2 critical points ALL at exact height `c_src`
simultaneously DOWN to exact height `c_tgt ∈ (a_tube, c_src)` without changing `X`, given backward
escaping transits from each local descending 1-sphere `S¹_desc(p i; r_lo i)` down to `a_ext`.
The compact descending cylinders `C_i ∪ D²_desc(p i)` are automatically pairwise disjoint by forward
uniqueness of `X`-integral curves! -/
theorem w2_swarm_05j_equi_down_shift_5d
    {M ι : Type} [MetricSpace M] [SecondCountableTopology M]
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
    {a_ext a_tube c_tgt c_src b_hi : ℝ}
    (ha_tube : a_ext < a_tube) (htube_tgt : a_tube < c_tgt)
    (htgt_src : c_tgt < c_src) (hsrc_b : c_src < b_hi)
    (hK_cpt : ∀ s : ℝ, IsCompact {x : M | a_ext ≤ F x ∧ F x ≤ b_hi ∧ r_sm x ≤ s})
    (p : ι → M) (hp_inj : Function.Injective p)
    (hp_crit : ∀ i, IsCriticalPt 5 F (p i))
    (hp_F : ∀ i, F (p i) = c_src)
    (hp_fin : ∀ s : ℝ, {i : ι | r_sm (p i) ≤ s}.Finite)
    (φ : ι → OpenPartialHomeomorph M Euc5) (r_m r_lo : ι → ℝ)
    (hφ_ma : ∀ i, φ i ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hp_src : ∀ i, p i ∈ (φ i).source) (hp_0 : ∀ i, φ i (p i) = 0)
    (hrm_pos : ∀ i, 0 < r_m i)
    (hcb : ∀ i, Metric.closedBall (0 : Euc5) (r_m i) ⊆ (φ i).target)
    (hφ_F : ∀ i, ∀ z ∈ Metric.closedBall (0 : Euc5) (r_m i), F ((φ i).symm z) = c_src + morseQuad 2 5 z)
    (hφ_X : ∀ i, ∀ z ∈ Metric.closedBall (0 : Euc5) (r_m i), chartVec (φ i) X.toFun z = morseGrad2 2 z)
    (hrlo_pos : ∀ i, 0 < r_lo i) (hrlo_lt : ∀ i, 2 * r_lo i < r_m i)
    (hrlo_tube : ∀ i, a_tube < c_src - 2 * (r_lo i) ^ 2)
    (hrlo_hi : ∀ i, c_src + 2 * (r_lo i) ^ 2 < b_hi)
    (hS_down : ∀ i, ∀ w ∈ Metric.sphere (0 : Euc 2) (r_lo i),
      ∃ y : M, F y = a_ext ∧
        W2SwarmTransit5D X.neg {z : M | a_ext ≤ F z ∧ F z ≤ c_src ∧ ¬ IsCriticalPt 5 F z}
          ((φ i).symm (w2EmbedDescK 2 w)) y) :
    ∃ g : M → ℝ,
      ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ g ∧ IsMorse 5 g ∧
      (∀ w, F w < a_ext ∨ b_hi < F w → g w = F w) ∧
      (∀ w, min (F w) a_ext ≤ g w ∧ g w ≤ max (F w) b_hi) ∧
      (∀ i, g (p i) = c_tgt) ∧
      (∀ i, g =ᶠ[𝓝 (p i)] fun w => F w + (c_tgt - c_src)) ∧
      (∀ w, IsCriticalPt 5 g w ↔ IsCriticalPt 5 F w) ∧
      (∀ w, IsCriticalPt 5 F w → (∀ i, w ≠ p i) → g =ᶠ[𝓝 w] F) ∧
      (∀ w, 0 ≤ X.lieDeriv g w) ∧
      (∀ w, 0 < X.lieDeriv g w ↔ ¬ IsCriticalPt 5 g w) := by
  classical
  -- Step 1: For each `i`, build a complete cutoff flow `(Y_i, W_i, Φ_i)` and compact descending
  -- cylinder `K_i = C_i ∪ D_i` whose points all flow forward under `Φ_i` (= `X` on `W_i`) to `p i`.
  have hcyl : ∀ i : ι,
      ∃ (Y_i : SmoothVectorField 5 M) (W_i : Set M) (Φ_i : ℝ → M → M)
        (τ_i : M → ℝ) (K_i C_i D_i : Set M),
        IsOpen W_i ∧
        (∀ x ∈ W_i, Y_i.toFun x = X.toFun x) ∧
        (∀ x, Φ_i 0 x = x) ∧
        (∀ s t x, Φ_i s (Φ_i t x) = Φ_i (s + t) x) ∧
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry Φ_i) ∧
        (∀ x, Y_i.IsIntegralCurve (fun t => Φ_i t x) Set.univ) ∧
        (∀ x, Monotone (fun t => F (Φ_i t x))) ∧
        ((φ i).symm '' Metric.closedBall (0 : Euc5) (r_m i) ⊆ W_i) ∧
        IsCompact K_i ∧ K_i = C_i ∪ D_i ∧ K_i ⊆ W_i ∧
        (∀ z ∈ K_i, |r_sm (p i) - r_sm z| ≤ R) ∧
        (∀ z ∈ K_i, ∀ t ≥ (0 : ℝ), Φ_i t z ∈ W_i) ∧
        (∀ z ∈ K_i, Tendsto (fun t => Φ_i t z) atTop (𝓝 (p i))) ∧
        (∀ w ∈ Metric.closedBall (0 : Euc 2) (r_lo i), (φ i).symm (w2EmbedDescK 2 w) ∈ D_i) ∧
        (∀ w ∈ Metric.sphere (0 : Euc 2) (r_lo i),
          τ_i ((φ i).symm (w2EmbedDescK 2 w)) < 0 ∧
          F (Φ_i (τ_i ((φ i).symm (w2EmbedDescK 2 w))) ((φ i).symm (w2EmbedDescK 2 w))) = a_ext ∧
          ∀ t ∈ Set.Icc (τ_i ((φ i).symm (w2EmbedDescK 2 w))) 0,
            Φ_i t ((φ i).symm (w2EmbedDescK 2 w)) ∈ C_i ∧
            0 < X.lieDeriv F (Φ_i t ((φ i).symm (w2EmbedDescK 2 w)))) := by
    intro i
    let B_i : Set M := (φ i).symm '' Metric.closedBall (0 : Euc5) (r_m i)
    have hBi_cpt : IsCompact B_i :=
      (isCompact_closedBall (0 : Euc5) (r_m i)).image_of_continuousOn
        ((φ i).continuousOn_symm.mono (hcb i))
    have hBi_ne : B_i.Nonempty := ⟨(φ i).symm 0, 0, Metric.mem_closedBall_self (hrm_pos i).le, rfl⟩
    obtain ⟨x_max, _, hxmax⟩ := hBi_cpt.exists_isMaxOn hBi_ne hr_cont.continuousOn
    let M_rad : ℝ := r_sm x_max + R + 1
    let K_cut : Set M := {z : M | a_ext ≤ F z ∧ F z ≤ b_hi ∧ r_sm z ≤ M_rad} ∪ B_i
    have hKcut_cpt : IsCompact K_cut := (hK_cpt M_rad).union hBi_cpt
    obtain ⟨Y_i, W_i, _, Φ_i, hWi_open, hKWi, _, _, _, hYi_eq, _, ⟨η_i, _, hηi_Icc, hYi_smul⟩,
      hΦ0, hΦadd, hΦsm, hΦcurv⟩ :=
      exists_w2_compact_cutoff_flow_5d X hKcut_cpt isOpen_univ (Set.subset_univ K_cut)
    have hYi_nn : ∀ z, 0 ≤ Y_i.lieDeriv F z := fun z => by
      unfold SmoothVectorField.lieDeriv; rw [hYi_smul z, map_smul, smul_eq_mul]
      exact mul_nonneg (hηi_Icc z).1 (hX_nn z)
    have hmono : ∀ z, Monotone (fun t => F (Φ_i t z)) := fun z =>
      monotone_of_deriv_nonneg
        (fun t => ((hΦcurv z).hasDerivAt_comp isOpen_univ hF (Set.mem_univ t)).differentiableAt)
        (fun t => by rw [((hΦcurv z).hasDerivAt_comp isOpen_univ hF (Set.mem_univ t)).deriv]; exact hYi_nn _)
    obtain ⟨hGi_open, τ_i, hτi_sm, hτi_hit, hτi_uniq, _⟩ :=
      w2_swarm_regular_hit_time_smooth_5d Y_i Φ_i hΦ0 hΦadd hΦsm hΦcurv F hF hmono a_ext
    let G_i : Set M := {z : M | ∃ t : ℝ, F (Φ_i t z) = a_ext ∧ 0 < Y_i.lieDeriv F (Φ_i t z)}
    have hBi_Wi : B_i ⊆ W_i := Set.subset_union_right.trans hKWi
    -- Backward escape on `sphere 0 (r_lo i)` matches `Φ_i` and lands in `G_i`:
    have hsph_hit : ∀ w ∈ Metric.sphere (0 : Euc 2) (r_lo i),
        let xw := (φ i).symm (w2EmbedDescK 2 w)
        xw ∈ G_i ∧ τ_i xw < 0 ∧ F (Φ_i (τ_i xw) xw) = a_ext ∧
        ∀ t ∈ Set.Icc (τ_i xw) 0, Φ_i t xw ∈ W_i ∧ 0 < X.lieDeriv F (Φ_i t xw) := by
      intro w hw
      dsimp only
      let xw := (φ i).symm (w2EmbedDescK 2 w)
      have hxw_Bi : xw ∈ B_i := ⟨w2EmbedDescK 2 w, by
        rw [Metric.mem_closedBall, dist_zero_right, norm_w2EmbedDescK (by omega)]
        rw [Metric.mem_sphere, dist_zero_right] at hw; linarith [hrlo_lt i, hrlo_pos i], rfl⟩
      obtain ⟨y, hyF, T, γ, I_dom, hT, hI, hsub, hcurv, hγ0, hγT, hK⟩ := hS_down i w hw
      -- Reverse `γ`: `β t := γ (-t)` is an `X`-integral curve on `-I_dom ⊇ [-T, 0]` with `β 0 = xw`!
      let β : ℝ → M := fun t => γ (-t)
      have hβ_curv : X.IsIntegralCurve β ((fun t => -t) ⁻¹' I_dom) := by
        have hrev := w2_swarm_escape_isIntegralCurve_neg_reverse_5d hcurv
        have hnn_eq : X.neg.neg.toFun = X.toFun := funext fun z => by
          change (-1 : ℝ) • ((-1 : ℝ) • X.toFun z) = X.toFun z; rw [smul_smul]; norm_num
        refine ⟨hrev.1, fun t ht e he hsrc => ?_⟩
        have hd := hrev.2 t ht e he hsrc
        have hcv : chartVec e X.neg.neg.toFun (e (β t)) = chartVec e X.toFun (e (β t)) := by
          unfold chartVec; rw [hnn_eq]
        rwa [hcv] at hd
      have hβ_Wi : ∀ t ∈ Set.Icc (-T) (0 : ℝ), β t ∈ W_i := fun t ht => by
        have hmt : -t ∈ Set.Icc (0 : ℝ) T := ⟨by linarith [ht.2], by linarith [ht.1]⟩
        have hcol : IsPosCollinearCurve X.neg γ 0 (-t) :=
          isPosCollinearCurve_of_isIntegralCurve
            (hcurv.1.mono fun s hs => hsub ⟨hs.1, hs.2.trans hmt.2⟩)
            ⟨hcurv.1.mono fun s hs => hsub ⟨hs.1.le, hs.2.le.trans hmt.2⟩,
             fun s hs => hcurv.2 s (hsub ⟨hs.1.le, hs.2.le.trans hmt.2⟩)⟩
        have hsp := w2_swarm_escape_neg_spread_5d hX_spread 0 (-t) hmt.1 γ hcol
        rw [hγ0] at hsp
        have hrm : r_sm (β t) ≤ M_rad := by
          have hle : r_sm xw ≤ r_sm x_max := hxmax hxw_Bi
          dsimp [β, M_rad]; linarith [(abs_le.mp hsp).2]
        exact hKWi (Or.inl ⟨(hK (-t) hmt).1, (hK (-t) hmt).2.1.trans hsrc_b.le, hrm⟩)
      have hag := w2_flow_agrees_on_segment_5d hWi_open hYi_eq Φ_i hΦ0 hΦcurv
        (hI.preimage continuous_neg) hβ_curv
        (by rw [Set.uIcc_of_ge (by linarith : -T ≤ 0)]; exact fun t ht => hsub ⟨by linarith [ht.2], by linarith [ht.1]⟩)
        (by rw [Set.uIcc_of_ge (by linarith : -T ≤ 0)]; exact hβ_Wi)
      have hβ0 : β 0 = xw := by dsimp [β]; rw [neg_zero]; exact hγ0
      have hΦeq : ∀ t ∈ Set.Icc (-T) (0 : ℝ), Φ_i t xw = β t := fun t ht => by
        have h1 := hag t (by rw [Set.uIcc_of_ge (by linarith : -T ≤ 0)]; exact ht)
        rwa [hβ0] at h1
      have hΦmT : Φ_i (-T) xw = y := by
        rw [hΦeq (-T) ⟨le_rfl, by linarith⟩]; dsimp [β]; rw [neg_neg]; exact hγT
      have hmemG : xw ∈ G_i := by
        refine ⟨-T, by rw [hΦmT]; exact hyF, ?_⟩
        rw [hΦmT]; unfold SmoothVectorField.lieDeriv
        rw [hYi_eq y (by rw [← hΦmT, hΦeq (-T) ⟨le_rfl, by linarith⟩]; exact hβ_Wi (-T) ⟨le_rfl, by linarith⟩)]
        exact (hX_pos y).mpr (by rw [← hγT]; exact (hK T ⟨hT.le, le_rfl⟩).2.2)
      have hτ_eq : τ_i xw = -T := (hτi_uniq xw hmemG (-T) (by rw [hΦmT]; exact hyF)).symm
      refine ⟨hmemG, by rw [hτ_eq]; linarith, by rw [hτ_eq, hΦmT]; exact hyF, fun t ht => ?_⟩
      rw [hτ_eq] at ht
      rw [hΦeq t ht]
      exact ⟨hβ_Wi t ht, (hX_pos _).mpr (hK (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).2.2⟩
    let D_i : Set M := (φ i).symm '' (w2EmbedDescK 2 '' Metric.closedBall (0 : Euc 2) (r_lo i))
    let C_i : Set M :=
      (fun q : Euc 2 × ℝ =>
        Φ_i (q.2 * τ_i ((φ i).symm (w2EmbedDescK 2 q.1))) ((φ i).symm (w2EmbedDescK 2 q.1))) ''
      (Metric.sphere (0 : Euc 2) (r_lo i) ×ˢ Set.Icc (0 : ℝ) 1)
    let K_i : Set M := C_i ∪ D_i
    have hDi_Bi : D_i ⊆ B_i := by
      rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      refine ⟨w2EmbedDescK 2 w, ?_, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, norm_w2EmbedDescK (by omega)]
      rw [Metric.mem_closedBall, dist_zero_right] at hw; linarith [hrlo_lt i, hrlo_pos i]
    have hDi_cpt : IsCompact D_i :=
      ((isCompact_closedBall (0 : Euc 2) (r_lo i)).image (contDiff_w2EmbedDescK 2).continuous).image_of_continuousOn
        ((φ i).continuousOn_symm.mono fun z ⟨w, hw, hz⟩ => by
          subst hz; apply hcb i
          rw [Metric.mem_closedBall, dist_zero_right, norm_w2EmbedDescK (by omega)]
          rw [Metric.mem_closedBall, dist_zero_right] at hw; linarith [hrlo_lt i, hrlo_pos i])
    have hCi_cpt : IsCompact C_i := by
      let S_map : Euc 2 → M := fun w => (φ i).symm (w2EmbedDescK 2 w)
      have hS_cont : ContinuousOn S_map (Metric.sphere (0 : Euc 2) (r_lo i)) :=
        (φ i).continuousOn_symm.comp (contDiff_w2EmbedDescK 2).continuous.continuousOn fun w hw => by
          apply hcb i; rw [Metric.mem_closedBall, dist_zero_right, norm_w2EmbedDescK (by omega)]
          rw [Metric.mem_sphere, dist_zero_right] at hw; linarith [hrlo_lt i, hrlo_pos i]
      have hτS_cont : ContinuousOn (fun w => τ_i (S_map w)) (Metric.sphere (0 : Euc 2) (r_lo i)) :=
        hτi_sm.continuousOn.comp hS_cont fun w hw => (hsph_hit w hw).1
      have hpair_cont : ContinuousOn
          (fun q : Euc 2 × ℝ => Φ_i (q.2 * τ_i (S_map q.1)) (S_map q.1))
          (Metric.sphere (0 : Euc 2) (r_lo i) ×ˢ Set.Icc (0 : ℝ) 1) :=
        hΦsm.continuous.comp_continuousOn
          ((continuous_snd.continuousOn.mul (hτS_cont.comp continuous_fst.continuousOn fun _ h => (by exact h.1))).prodMk
            (hS_cont.comp continuous_fst.continuousOn fun _ h => (by exact h.1)))
      exact ((isCompact_sphere (0 : Euc 2) (r_lo i)).prod isCompact_Icc).image_of_continuousOn hpair_cont
    have hKi_cpt : IsCompact K_i := hCi_cpt.union hDi_cpt
    -- Forward flow of any `z ∈ D_i` stays in `B_i ⊆ W_i` and converges to `p i`:
    have hDi_flow : ∀ z ∈ D_i, (∀ t ≥ (0 : ℝ), Φ_i t z ∈ W_i) ∧ Tendsto (fun t => Φ_i t z) atTop (𝓝 (p i)) := by
      rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      let z0 : Euc5 := w2EmbedDescK 2 w
      have hwn : ‖w‖ ≤ r_lo i := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
      have hfl_c : Continuous (fun t => w2SwarmMorseFlow 2 t z0) :=
        continuous_iff_continuousAt.mpr fun t => (w2SwarmMorseFlow_hasDerivAt 2 t z0).continuousAt
      let Im : Set ℝ := (fun t => w2SwarmMorseFlow 2 t z0) ⁻¹' Metric.ball (0 : Euc5) (r_m i)
      have hIm_open : IsOpen Im := Metric.isOpen_ball.preimage hfl_c
      have hIm_sub : Set.Ici (0 : ℝ) ⊆ Im := fun t ht => by
        rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right]
        have hpos0 : w2MorsePosSq 2 (w2SwarmMorseFlow 2 t z0) = 0 := by
          rw [w2MorsePosSq_flow, w2MorsePosSq_w2EmbedDescK, zero_mul]
        have hneg_le : w2MorseNegSq 2 (w2SwarmMorseFlow 2 t z0) ≤ (r_lo i) ^ 2 := by
          rw [w2MorseNegSq_flow, w2MorseNegSq_w2EmbedDescK (by omega)]
          have hexp : Real.exp (-4 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [show (0 : ℝ) ≤ t from ht])
          nlinarith [sq_nonneg ‖w‖, norm_nonneg w, hrlo_pos i]
        have hnsq : ‖w2SwarmMorseFlow 2 t z0‖ ^ 2 < (r_m i) ^ 2 := by
          rw [w2NormSq_eq_neg_add_pos 2, hpos0, add_zero]; nlinarith [hrlo_lt i, hrlo_pos i]
        nlinarith [norm_nonneg (w2SwarmMorseFlow 2 t z0), hrm_pos i]
      have hm_curv := w2_swarm_escape_morseFlow_isIntegralCurve_5d (hφ_ma i) (hcb i) (hφ_X i) hIm_open fun _ h => h
      have hΦ_eq : ∀ t ≥ (0 : ℝ), Φ_i t ((φ i).symm z0) = (φ i).symm (w2SwarmMorseFlow 2 t z0) := fun t ht => by
        have hag := w2_flow_agrees_on_segment_5d hWi_open hYi_eq Φ_i hΦ0 hΦcurv hIm_open hm_curv
          (by rw [Set.uIcc_of_le ht]; exact fun s hs => hIm_sub hs.1)
          (fun s hs => hBi_Wi ⟨w2SwarmMorseFlow 2 s z0,
            Metric.ball_subset_closedBall (hIm_sub (by rw [Set.uIcc_of_le ht] at hs; exact hs.1)), rfl⟩)
          t Set.right_mem_uIcc
        rwa [w2SwarmMorseFlow_zero] at hag
      refine ⟨fun t ht => by
        rw [hΦ_eq t ht]; exact hBi_Wi ⟨w2SwarmMorseFlow 2 t z0, Metric.ball_subset_closedBall (hIm_sub ht), rfl⟩, ?_⟩
      have hlim_euc : Tendsto (fun t => w2SwarmMorseFlow 2 t z0) atTop (𝓝 (0 : Euc5)) := by
        rw [Metric.tendsto_atTop]; intro ε hε
        refine ⟨max 0 (Real.log (((r_lo i) ^ 2 + 1) / (ε / 2) ^ 2) / 4 + 1), fun t ht => ?_⟩
        rw [dist_zero_right]
        have ht0 : 0 ≤ t := (le_max_left _ _).trans ht
        have ht_gt : Real.log (((r_lo i) ^ 2 + 1) / (ε / 2) ^ 2) / 4 < t :=
          lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans ht)
        have hpos0 : w2MorsePosSq 2 (w2SwarmMorseFlow 2 t z0) = 0 := by
          rw [w2MorsePosSq_flow, w2MorsePosSq_w2EmbedDescK, zero_mul]
        have h1 : ((r_lo i) ^ 2 + 1) / (ε / 2) ^ 2 < Real.exp (4 * t) := by
          rw [← Real.exp_log (div_pos (by positivity) (by positivity))]
          exact Real.exp_lt_exp.mpr (by linarith)
        have h2 : ((r_lo i) ^ 2 + 1) * Real.exp (-4 * t) < (ε / 2) ^ 2 := by
          rw [show -4 * t = -(4 * t) by ring, Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
          have h3 := (div_lt_iff₀ (by positivity : (0 : ℝ) < (ε / 2) ^ 2)).mp h1
          linarith
        have hnsq : ‖w2SwarmMorseFlow 2 t z0‖ ^ 2 < ε ^ 2 := by
          rw [w2NormSq_eq_neg_add_pos 2, hpos0, add_zero, w2MorseNegSq_flow, w2MorseNegSq_w2EmbedDescK (by omega)]
          have hle : ‖w‖ ^ 2 ≤ (r_lo i) ^ 2 + 1 := by nlinarith [norm_nonneg w, hrlo_pos i]
          have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-4 * t)).le
          nlinarith
        nlinarith [norm_nonneg (w2SwarmMorseFlow 2 t z0)]
      have hc0 : ContinuousAt (φ i).symm 0 :=
        (φ i).continuousOn_symm.continuousAt ((φ i).open_target.mem_nhds (hcb i (Metric.mem_closedBall_self (hrm_pos i).le)))
      have hp_eq : (φ i).symm 0 = p i := by rw [← hp_0 i, (φ i).left_inv (hp_src i)]
      have hlim_m : Tendsto (fun t => (φ i).symm (w2SwarmMorseFlow 2 t z0)) atTop (𝓝 (p i)) := by
        rw [← hp_eq]; exact hc0.tendsto.comp hlim_euc
      exact hlim_m.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => (hΦ_eq t ht).symm)
    -- Forward flow of any `z ∈ K_i` stays in `W_i` and converges to `p i`:
    have hKi_flow : ∀ z ∈ K_i, (∀ t ≥ (0 : ℝ), Φ_i t z ∈ W_i) ∧ Tendsto (fun t => Φ_i t z) atTop (𝓝 (p i)) := by
      intro z hz
      rcases hz with ⟨⟨w, s⟩, ⟨hw, hs⟩, rfl⟩ | hzD
      · let xw := (φ i).symm (w2EmbedDescK 2 w)
        have hxwD : xw ∈ D_i := ⟨w2EmbedDescK 2 w, ⟨w, Metric.sphere_subset_closedBall hw, rfl⟩, rfl⟩
        have hhit := hsph_hit w hw
        have hst_Icc : s * τ_i xw ∈ Set.Icc (τ_i xw) 0 :=
          ⟨by nlinarith [hs.2, hhit.2.1], by nlinarith [hs.1, hhit.2.1]⟩
        refine ⟨fun t ht => ?_, ?_⟩
        · rw [hΦadd]
          rcases le_or_gt (t + s * τ_i xw) 0 with hle | hgt
          · exact (hhit.2.2.2 (t + s * τ_i xw) ⟨by linarith [hst_Icc.1, ht], hle⟩).1
          · exact (hDi_flow xw hxwD).1 (t + s * τ_i xw) hgt.le
        · have hsh : Tendsto (fun t => Φ_i (t + s * τ_i xw) xw) atTop (𝓝 (p i)) :=
            (hDi_flow xw hxwD).2.comp (tendsto_atTop_add_const_right atTop (s * τ_i xw) tendsto_id)
          exact hsh.congr fun t => (hΦadd t (s * τ_i xw) xw).symm
      · exact hDi_flow z hzD
    have hKi_rad : ∀ z ∈ K_i, |r_sm (p i) - r_sm z| ≤ R := fun z hz => by
      have hsp : ∀ t ≥ (0 : ℝ), |r_sm (Φ_i t z) - r_sm z| ≤ R := fun t ht => by
        simpa [hΦ0] using w2_nonnegative_smul_flow_spread_5d η_i (fun x => (hηi_Icc x).1) hYi_smul
          r_sm R hR_nn hX_spread Φ_i hΦ0 hΦadd hΦcurv z 0 t ht
      have hlim : Tendsto (fun t => |r_sm (Φ_i t z) - r_sm z|) atTop (𝓝 |r_sm (p i) - r_sm z|) :=
        ((hr_cont.continuousAt.tendsto.comp (hKi_flow z hz).2).sub tendsto_const_nhds).abs
      exact le_of_tendsto hlim ((eventually_ge_atTop (0 : ℝ)).mono hsp)
    refine ⟨Y_i, W_i, Φ_i, τ_i, K_i, C_i, D_i, hWi_open, hYi_eq, hΦ0, hΦadd, hΦsm, hΦcurv, hmono,
      hBi_Wi, hKi_cpt, rfl, fun z hz => by simpa [hΦ0] using (hKi_flow z hz).1 0 le_rfl,
      hKi_rad, fun z hz => (hKi_flow z hz).1, fun z hz => (hKi_flow z hz).2,
      fun w hw => ⟨w2EmbedDescK 2 w, ⟨w, hw, rfl⟩, rfl⟩,
      fun w hw => ⟨(hsph_hit w hw).2.1, (hsph_hit w hw).2.2.1, fun t ht => ?_⟩⟩
    have hneg : τ_i ((φ i).symm (w2EmbedDescK 2 w)) < 0 := (hsph_hit w hw).2.1
    refine ⟨⟨(w, t / τ_i ((φ i).symm (w2EmbedDescK 2 w))),
      ⟨hw, div_nonneg_of_nonpos ht.2 hneg.le, (div_le_one_of_neg hneg).mpr ht.1⟩, ?_⟩,
      ((hsph_hit w hw).2.2.2 t ht).2⟩
    dsimp only; rw [div_mul_cancel₀ _ hneg.ne]
  choose Y_i W_i Φ_i τ_i K_i C_i D_i hWi_open hYi_eq hΦ0 hΦadd hΦsm hΦcurv hmono hBi_Wi
    hKi_cpt hKi_eq hKi_Wi hKi_rad hKi_stay hKi_lim hDi_mem hCi_hit using hcyl
  -- Step 2: Pairwise disjointness and local finiteness of `K_i`, then disjoint open `U_i ⊇ K_i`!
  have hK_pw : Pairwise (Disjoint on K_i) := fun i j hij => Set.disjoint_left.mpr fun z hzi hzj => by
    have hcurv : ∀ k, z ∈ K_i k →
        let Ik := (fun t => Φ_i k t z) ⁻¹' W_i k
        IsOpen Ik ∧ Set.Ici (0 : ℝ) ⊆ Ik ∧ X.IsIntegralCurve (fun t => Φ_i k t z) Ik := by
      intro k hzk
      have hc : Continuous (fun t => Φ_i k t z) :=
        (hΦsm k).continuous.comp (continuous_id.prodMk continuous_const)
      refine ⟨(hWi_open k).preimage hc, fun t ht => hKi_stay k z hzk t ht, ⟨hc.continuousOn, fun t ht e he hsrc => ?_⟩⟩
      have hd := (hΦcurv k z).2 t (Set.mem_univ t) e he hsrc
      have hcv : chartVec e (Y_i k).toFun (e (Φ_i k t z)) = chartVec e X.toFun (e (Φ_i k t z)) := by
        unfold chartVec; rw [e.left_inv hsrc, hYi_eq k _ ht]
      rwa [hcv] at hd
    have hc1 := hcurv i hzi
    have hc2 := hcurv j hzj
    have hpeq := w2_swarm_05j_forward_limit_unique_5d hc1.1 hc2.1 hc1.2.1 hc2.2.1 hc1.2.2 hc2.2.2
      (by rw [hΦ0 i, hΦ0 j]) (hKi_lim i z hzi) (hKi_lim j z hzj)
    exact hij (hp_inj hpeq)
  let U_rad : ι → Set M := fun i =>
    W_i i ∩ {z : M | r_sm (p i) - R - 1 < r_sm z ∧ r_sm z < r_sm (p i) + R + 1}
  have hUrad_open : ∀ i, IsOpen (U_rad i) := fun i =>
    (hWi_open i).inter ((isOpen_lt continuous_const hr_cont).inter (isOpen_lt hr_cont continuous_const))
  have hKUrad : ∀ i, K_i i ⊆ U_rad i := fun i z hz =>
    ⟨hKi_Wi i hz, by linarith [(abs_le.mp (hKi_rad i z hz)).2], by linarith [(abs_le.mp (hKi_rad i z hz)).1]⟩
  have hUrad_lf : LocallyFinite U_rad := fun x => by
    refine ⟨{z : M | r_sm z < r_sm x + 1},
      (isOpen_lt hr_cont continuous_const).mem_nhds (by change r_sm x < r_sm x + 1; linarith), ?_⟩
    exact (hp_fin (r_sm x + R + 2)).subset fun i ⟨z, hzU, hzx⟩ => by
      change r_sm z < r_sm x + 1 at hzx
      change r_sm (p i) ≤ r_sm x + R + 2
      linarith [hzU.2.1]
  have hK_lf : LocallyFinite K_i := hUrad_lf.subset hKUrad
  obtain ⟨U_i, hUi_open, hKUi, hUi_rad, hUi_pw⟩ :=
    w2_swarm_disjoint_open_nhds_of_compact_lf hKi_cpt hK_pw hK_lf hUrad_open hKUrad
  -- Step 3: For each `i`, shrink chart radius `r'_i` into `U_i`, pick `η'_i ≤ (r_lo i)^2`,
  -- and apply `w2_swarm_exists_invariant_tube_bump_5d`!
  have htube : ∀ i : ι, ∃ (T_i : Set M) (ρ_i : M → ℝ) (η'_i : ℝ),
      0 < η'_i ∧ a_tube < c_src - 2 * η'_i ∧ c_src + 2 * η'_i < b_hi ∧
      IsCompact T_i ∧ p i ∈ T_i ∧ T_i ⊆ U_i i ∧
      T_i ⊆ {w : M | a_ext ≤ F w ∧ F w ≤ b_hi} ∧
      (∀ w ∈ T_i, IsCriticalPt 5 F w → w = p i) ∧
      ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ ρ_i ∧
      (∀ w, ρ_i w ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ w ∉ T_i, ρ_i w = 0) ∧
      (ρ_i =ᶠ[𝓝 (p i)] fun _ => 1) ∧
      (∀ w ∈ T_i, F w ∈ Set.Ioo a_tube (c_src + η'_i) → X.lieDeriv ρ_i w = 0) := by
    intro i
    have hp_Ui : p i ∈ U_i i := hKUi i (hKi_eq i ▸ Or.inr (by
      have h0 : (0 : Euc 2) ∈ Metric.closedBall (0 : Euc 2) (r_lo i) := Metric.mem_closedBall_self (hrlo_pos i).le
      have h1 := hDi_mem i 0 h0
      have hz0 : w2EmbedDescK 2 (0 : Euc 2) = 0 := by ext j; simp [w2EmbedDescK]
      rw [hz0, ← hp_0 i, (φ i).left_inv (hp_src i)] at h1; exact h1))
    have h0t : (0 : Euc5) ∈ (φ i).target := hcb i (Metric.mem_closedBall_self (hrm_pos i).le)
    have hcont : ContinuousAt (φ i).symm 0 :=
      (φ i).continuousOn_symm.continuousAt ((φ i).open_target.mem_nhds h0t)
    have hpre_nhds : (φ i).symm ⁻¹' U_i i ∈ 𝓝 (0 : Euc5) :=
      hcont.preimage_mem_nhds (by rw [← hp_0 i, (φ i).left_inv (hp_src i)]; exact (hUi_open i).mem_nhds hp_Ui)
    obtain ⟨r_u, hru_pos, hru_sub⟩ := Metric.mem_nhds_iff.mp hpre_nhds
    let r'_i : ℝ := min (r_m i) (r_u / 2)
    have hr'_pos : 0 < r'_i := lt_min (hrm_pos i) (half_pos hru_pos)
    have hr'_le : r'_i ≤ r_m i := min_le_left _ _
    have hr'_Ui : (φ i).symm '' Metric.closedBall (0 : Euc5) r'_i ⊆ U_i i := by
      rintro _ ⟨z, hz, rfl⟩
      exact hru_sub (Metric.closedBall_subset_ball (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hru_pos)) hz)
    let η'_i : ℝ := min ((r_lo i) ^ 2) ((r'_i) ^ 2 / 32)
    have hη'_pos : 0 < η'_i := lt_min (sq_pos_of_pos (hrlo_pos i)) (by positivity)
    have hη'_le : η'_i ≤ (r_lo i) ^ 2 := min_le_left _ _
    have hη'_sm : 4 * η'_i < r'_i ^ 2 / 4 := by
      have h1 : η'_i ≤ r'_i ^ 2 / 32 := min_le_right _ _
      nlinarith [sq_pos_of_pos hr'_pos]
    let Ω_i : Set M := U_i i ∩ {z : M | 0 < X.lieDeriv F z}
    have hΩ_open : IsOpen Ω_i :=
      (hUi_open i).inter (isOpen_lt continuous_const (X.contMDiff_lieDeriv hF).continuous)
    have hΩ_eq : ∀ z ∈ Ω_i, (Y_i i).toFun z = X.toFun z := fun z hz => hYi_eq i z (hUi_rad i hz.1).1
    have hS_down_i : ∀ θ : ℝ, ∃ T < 0,
        F (Φ_i i T ((φ i).symm (mkEuc5 (Real.sqrt η'_i * Real.cos θ) (Real.sqrt η'_i * Real.sin θ) 0 0 0))) = a_ext ∧
        ∀ t ∈ Set.Icc T 0,
          Φ_i i t ((φ i).symm (mkEuc5 (Real.sqrt η'_i * Real.cos θ) (Real.sqrt η'_i * Real.sin θ) 0 0 0)) ∈ Ω_i := by
      intro θ
      let w_in : Euc 2 := WithLp.toLp 2 ![Real.sqrt η'_i * Real.cos θ, Real.sqrt η'_i * Real.sin θ]
      let w_out : Euc 2 := WithLp.toLp 2 ![r_lo i * Real.cos θ, r_lo i * Real.sin θ]
      have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
      have hwin_n : ‖w_in‖ = Real.sqrt η'_i := by
        have hsq : ‖w_in‖ ^ 2 = (Real.sqrt η'_i) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp only [w_in, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
          calc _ = (Real.sqrt η'_i) ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
               _ = _ := by rw [hcs, mul_one]
        nlinarith [norm_nonneg w_in, Real.sqrt_nonneg η'_i]
      have hwout_sph : w_out ∈ Metric.sphere (0 : Euc 2) (r_lo i) := by
        rw [Metric.mem_sphere, dist_zero_right]
        have hsq : ‖w_out‖ ^ 2 = (r_lo i) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp only [w_out, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
          calc _ = (r_lo i) ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
               _ = _ := by rw [hcs, mul_one]
        nlinarith [norm_nonneg w_out, hrlo_pos i]
      have hsq_le : Real.sqrt η'_i ≤ r_lo i := by
        rw [← Real.sqrt_sq (hrlo_pos i).le]; exact Real.sqrt_le_sqrt hη'_le
      let s0 : ℝ := Real.log (r_lo i / Real.sqrt η'_i) / 2
      have hs0_nn : 0 ≤ s0 := div_nonneg (Real.log_nonneg ((one_le_div (Real.sqrt_pos.mpr hη'_pos)).mpr hsq_le)) (by norm_num)
      let z_in : Euc5 := mkEuc5 (Real.sqrt η'_i * Real.cos θ) (Real.sqrt η'_i * Real.sin θ) 0 0 0
      have hzin_eq : z_in = w2EmbedDescK 2 w_in := (w2EmbedDescK_two_eq w_in).symm
      have hexp_s0 : Real.sqrt η'_i * Real.exp (-2 * (-s0)) = r_lo i := by
        have h2 : -2 * (-s0) = Real.log (r_lo i / Real.sqrt η'_i) := by dsimp [s0]; ring
        rw [h2, Real.exp_log (div_pos (hrlo_pos i) (Real.sqrt_pos.mpr hη'_pos)),
          mul_div_cancel₀ _ (Real.sqrt_pos.mpr hη'_pos).ne']
      have hexp_s0' : Real.sqrt η'_i * Real.exp (2 * s0) = r_lo i := by
        simpa [mul_neg, neg_neg] using hexp_s0
      have hfl_out : w2SwarmMorseFlow 2 (-s0) z_in = w2EmbedDescK 2 w_out := by
        rw [w2EmbedDescK_two_eq]; apply euc5_ext
        · simp only [w2SwarmMorseFlow, z_in, w_out, mkEuc5_zero]
          have h1 : -2 * -s0 = 2 * s0 := by ring
          rw [h1]; calc Real.sqrt η'_i * Real.cos θ * Real.exp (2 * s0)
              = (Real.sqrt η'_i * Real.exp (2 * s0)) * Real.cos θ := by ring
            _ = r_lo i * Real.cos θ := by rw [hexp_s0']
        · simp only [w2SwarmMorseFlow, z_in, w_out, mkEuc5_one]
          have h1 : -2 * -s0 = 2 * s0 := by ring
          rw [h1]; calc Real.sqrt η'_i * Real.sin θ * Real.exp (2 * s0)
              = (Real.sqrt η'_i * Real.exp (2 * s0)) * Real.sin θ := by ring
            _ = r_lo i * Real.sin θ := by rw [hexp_s0']
        · simp [w2SwarmMorseFlow, z_in]
        · simp [w2SwarmMorseFlow, z_in]
        · simp [w2SwarmMorseFlow, z_in]
      -- On `[-s0, 0]`, `w2SwarmMorseFlow 2 t z_in` stays in `D_i \ {p i} ⊆ Ω_i`:
      have hfl_c : Continuous (fun t => w2SwarmMorseFlow 2 t z_in) :=
        continuous_iff_continuousAt.mpr fun t => (w2SwarmMorseFlow_hasDerivAt 2 t z_in).continuousAt
      let Im : Set ℝ := (fun t => w2SwarmMorseFlow 2 t z_in) ⁻¹' Metric.ball (0 : Euc5) (r_m i)
      have hIm_open : IsOpen Im := Metric.isOpen_ball.preimage hfl_c
      have hfl_in : ∀ t ∈ Set.Icc (-s0) (0 : ℝ),
          w2SwarmMorseFlow 2 t z_in ∈ Metric.ball (0 : Euc5) (r_m i) ∧
          (φ i).symm (w2SwarmMorseFlow 2 t z_in) ∈ Ω_i := fun t ht => by
        let r_t : ℝ := Real.sqrt η'_i * Real.exp (-2 * t)
        have hrt_pos : 0 < r_t := mul_pos (Real.sqrt_pos.mpr hη'_pos) (Real.exp_pos _)
        have hrt_le : r_t ≤ r_lo i := by
          dsimp [r_t]; rw [← hexp_s0]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [ht.1])) (Real.sqrt_nonneg _)
        let w_t : Euc 2 := WithLp.toLp 2 ![r_t * Real.cos θ, r_t * Real.sin θ]
        have hwt_eq : w2SwarmMorseFlow 2 t z_in = w2EmbedDescK 2 w_t := by
          rw [w2EmbedDescK_two_eq]; apply euc5_ext <;>
            simp [w2SwarmMorseFlow, z_in, w_t, r_t, mul_left_comm, mul_comm]
        have hwt_n : ‖w_t‖ = r_t := by
          have hsq : ‖w_t‖ ^ 2 = r_t ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
            simp only [w_t, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
            calc _ = r_t ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
                 _ = _ := by rw [hcs, mul_one]
          nlinarith [norm_nonneg w_t, hrt_pos]
        have hball : w2SwarmMorseFlow 2 t z_in ∈ Metric.ball (0 : Euc5) (r_m i) := by
          rw [hwt_eq, Metric.mem_ball, dist_zero_right, norm_w2EmbedDescK (by omega), hwt_n]
          linarith [hrlo_lt i, hrlo_pos i]
        have hD : (φ i).symm (w2SwarmMorseFlow 2 t z_in) ∈ D_i i := by
          rw [hwt_eq]; exact hDi_mem i w_t (by rw [Metric.mem_closedBall, dist_zero_right, hwt_n]; exact hrt_le)
        have hlie : 0 < X.lieDeriv F ((φ i).symm (w2SwarmMorseFlow 2 t z_in)) := by
          rw [w2_swarm_escape_germ_lieDeriv_eq_5d hF (hφ_ma i) (hrm_pos i) (hcb i)
            (fun z hz => by rw [hp_F i]; exact hφ_F i z hz) (hφ_X i) hball]
          rw [hwt_eq, norm_w2EmbedDescK (by omega), hwt_n]; positivity
        exact ⟨hball, hKUi i (hKi_eq i ▸ Or.inr hD), hlie⟩
      have hm_curv := w2_swarm_escape_morseFlow_isIntegralCurve_5d (hφ_ma i) (hcb i) (hφ_X i) hIm_open fun _ h => h
      have hag := w2_flow_agrees_on_segment_5d (hWi_open i) (hYi_eq i) (Φ_i i) (hΦ0 i) (hΦcurv i)
        hIm_open hm_curv
        (by rw [Set.uIcc_of_ge (by linarith : -s0 ≤ 0)]; exact fun t ht => (hfl_in t ht).1)
        (fun t ht => by
          rw [Set.uIcc_of_ge (by linarith : -s0 ≤ 0)] at ht
          exact hBi_Wi i ⟨w2SwarmMorseFlow 2 t z_in, Metric.ball_subset_closedBall (hfl_in t ht).1, rfl⟩)
      have hΦ_seg1 : ∀ t ∈ Set.Icc (-s0) (0 : ℝ), Φ_i i t ((φ i).symm z_in) = (φ i).symm (w2SwarmMorseFlow 2 t z_in) := by
        intro t ht
        have h1 := hag t (by rw [Set.uIcc_of_ge (by linarith : -s0 ≤ 0)]; exact ht)
        rwa [w2SwarmMorseFlow_zero] at h1
      have hhit := hCi_hit i w_out hwout_sph
      let T_tot : ℝ := τ_i i ((φ i).symm (w2EmbedDescK 2 w_out)) - s0
      refine ⟨T_tot, by dsimp [T_tot]; linarith [hhit.1, hs0_nn], ?_, fun t ht => ?_⟩
      · have h1 : Φ_i i T_tot ((φ i).symm z_in) =
            Φ_i i (τ_i i ((φ i).symm (w2EmbedDescK 2 w_out))) (Φ_i i (-s0) ((φ i).symm z_in)) := by
          rw [hΦadd i, ← sub_eq_add_neg]
        rw [h1, hΦ_seg1 (-s0) ⟨le_rfl, by linarith⟩, hfl_out]; exact hhit.2.1
      · rcases le_or_gt (-s0) t with h1 | h2
        · rw [hΦ_seg1 t ⟨h1, ht.2⟩]; exact (hfl_in t ⟨h1, ht.2⟩).2
        · have h1 : Φ_i i t ((φ i).symm z_in) = Φ_i i (t + s0) (Φ_i i (-s0) ((φ i).symm z_in)) := by
            rw [hΦadd i]; congr 1; ring
          rw [h1, hΦ_seg1 (-s0) ⟨le_rfl, by linarith⟩, hfl_out]
          have hmem := hhit.2.2 (t + s0) ⟨by dsimp [T_tot] at ht; linarith [ht.1], by linarith⟩
          exact ⟨hKUi i (hKi_eq i ▸ Or.inl hmem.1), hmem.2⟩
    obtain ⟨T_i, ρ_i, hTi_cpt, hpi_Ti, hTi_sub, hTi_F, hTi_crit, hρ_sm, hρ_Icc, hρ_van, hρ_one, hρ_inv⟩ :=
      w2_swarm_exists_invariant_tube_bump_5d hF hX_nn hX_pos (hp_crit i) (hφ_ma i) (hp_src i) (hp_0 i)
        hr'_pos ((Metric.closedBall_subset_closedBall hr'_le).trans (hcb i))
        (fun z hz => by rw [hp_F i]; exact hφ_F i z (Metric.closedBall_subset_closedBall hr'_le hz))
        (fun z hz => hφ_X i z (Metric.closedBall_subset_closedBall hr'_le hz))
        ha_tube hη'_pos hη'_sm (by rw [hp_F i]; linarith [hrlo_tube i, hη'_le])
        (hΦ0 i) (hΦadd i) (hΦsm i) (hΦcurv i) (hmono i)
        hΩ_open hΩ_eq (fun _ hz => hz.2) hS_down_i
    refine ⟨T_i, ρ_i, η'_i, hη'_pos, by linarith [hrlo_tube i, hη'_le], by linarith [hrlo_hi i, hη'_le],
      hTi_cpt, hpi_Ti, hTi_sub.trans (Set.union_subset Set.inter_subset_left
        ((Set.image_mono (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith)))).trans hr'_Ui)),
      hTi_F.trans fun w hw => ⟨hw.1, by rw [hp_F i] at hw; linarith [hw.2, hrlo_hi i, hη'_le]⟩,
      hTi_crit, hρ_sm, hρ_Icc, hρ_van, hρ_one, by simpa [hp_F i] using hρ_inv⟩
  choose T_i ρ_i η'_i hη'_pos hη'_tube hη'_hi hTi_cpt hpi_Ti hTi_Ui hTi_F hTi_crit
    hρ_sm hρ_Icc hρ_van hρ_one hρ_inv using htube
  have hT_pw : Pairwise (Disjoint on T_i) := fun i j hij =>
    (hUi_pw hij).mono (hTi_Ui i) (hTi_Ui j)
  have hT_lf : LocallyFinite T_i := hUrad_lf.subset fun i => (hTi_Ui i).trans (hUi_rad i)
  -- Step 4: Apply `w2_swarm_simultaneous_height_shift_5d`!
  obtain ⟨g, hg_sm, hg_morse, hg_out, hg_p, hg_evp, hg_crit, hg_evother, hg_nn, hg_pos, _⟩ :=
    w2_swarm_simultaneous_height_shift_5d hF hMorse X hX_nn hX_pos p hp_crit
      (fun _ => a_tube) (fun i => c_src + η'_i i) (fun _ => c_tgt)
      (fun i => by rw [hp_F i]; exact ⟨by linarith [hη'_tube i, hη'_pos i], by linarith [hη'_pos i]⟩)
      (fun i => ⟨htube_tgt, by linarith [htgt_src, hη'_pos i]⟩)
      T_i hTi_cpt hpi_Ti hT_pw hT_lf hTi_crit ρ_i hρ_sm hρ_Icc hρ_van hρ_one hρ_inv
  refine ⟨g, hg_sm, hg_morse, ?_, ?_, hg_p, fun i => by simpa [hp_F i] using hg_evp i,
    hg_crit, hg_evother, hg_nn, hg_pos⟩
  · intro w hw
    refine hg_out w fun i hi => ?_
    have hF := hTi_F i hi
    rcases hw with h | h <;> linarith [hF.1, hF.2]
  · intro w
    by_cases hex : ∃ i, w ∈ T_i i
    · rcases hex with ⟨i, hwi⟩
      -- Isolate the single-tube edit `gi` equal to `g` on `T_i i` and `F` outside `T_i i`!
      let gi : M → ℝ := fun z => if z ∈ U_i i then g z else F z
      have hgi_out : ∀ z ∉ T_i i, gi z = F z := fun z hz => by
        dsimp only [gi]; split_ifs with hzu
        · refine hg_out z fun j hj => ?_
          by_cases hji : j = i
          · subst hji; exact hz hj
          · exact Set.disjoint_left.mp (hUi_pw hji) (hTi_Ui j hj) hzu
        · rfl
      have hgi_ev_Ui : ∀ z ∈ U_i i, gi =ᶠ[𝓝 z] g := fun z hz =>
        Filter.eventually_of_mem ((hUi_open i).mem_nhds hz) fun x hx => ite_eq_left hx
      have hgi_ev_out : ∀ z ∉ T_i i, gi =ᶠ[𝓝 z] F := fun z hz =>
        Filter.eventually_of_mem ((hTi_cpt i).isClosed.isOpen_compl.mem_nhds hz) fun x hx => hgi_out x hx
      have hgi_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ gi := fun z => by
        by_cases hz : z ∈ T_i i
        · exact (hg_sm z).congr_of_eventuallyEq (hgi_ev_Ui z (hTi_Ui i hz))
        · exact (hF z).congr_of_eventuallyEq (hgi_ev_out z hz)
      have hgi_nn : ∀ z, 0 ≤ X.lieDeriv gi z := fun z => by
        by_cases hz : z ∈ T_i i
        · unfold SmoothVectorField.lieDeriv
          rw [mfderivReal_congr_of_eventuallyEq (hgi_ev_Ui z (hTi_Ui i hz))]; exact hg_nn z
        · unfold SmoothVectorField.lieDeriv
          rw [mfderivReal_congr_of_eventuallyEq (hgi_ev_out z hz)]; exact hX_nn z
      have hbd := w2_swarm_compact_tube_height_bounds hF.continuous hgi_sm hgi_nn (hTi_cpt i)
        (a_lo := a_ext) (b_hi := b_hi) (hTi_F i) hgi_out (some (p i))
        (fun q hq => by
          have hqe : q = p i := Option.some.inj hq.symm; subst hqe
          rw [show gi (p i) = g (p i) from ite_eq_left (hTi_Ui i (hpi_Ti i)), hg_p i]
          exact ⟨by linarith, by linarith⟩)
        (fun z hz hne => by
          unfold SmoothVectorField.lieDeriv
          rw [mfderivReal_congr_of_eventuallyEq (hgi_ev_Ui z (hTi_Ui i hz))]
          exact (hg_pos z).mpr fun hc => hne (p i) rfl (hTi_crit i z hz ((hg_crit z).mp hc)))
        w hwi
      rw [show gi w = g w from ite_eq_left (hTi_Ui i hwi)] at hbd
      exact ⟨(min_le_right _ _).trans hbd.1, hbd.2.trans (le_max_right _ _)⟩
    · push Not at hex; rw [hg_out w hex]; exact ⟨min_le_left _ _, le_max_left _ _⟩

set_option maxHeartbeats 1200000 in
/-- **Simultaneous Equi-Height Up-Shift (`w2_swarm_05j_equi_up_shift_5d`)**:
Upward twin of `w2_swarm_05j_equi_down_shift_5d` for index-3 critical points all at exact height
`c_src` moving UP to `c_tgt ∈ (c_src, b_tube)` with escaping ascending 1-spheres up to `b_ext`,
proved by height/field reflection `(5 - F, X.neg)`. -/
theorem w2_swarm_05j_equi_up_shift_5d
    {M ι : Type} [MetricSpace M] [SecondCountableTopology M]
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
    {a_lo c_src c_tgt b_tube b_ext : ℝ}
    (ha_src : a_lo < c_src) (hsrc_tgt : c_src < c_tgt)
    (htgt_tube : c_tgt < b_tube) (htube_ext : b_tube < b_ext)
    (hK_cpt : ∀ s : ℝ, IsCompact {x : M | a_lo ≤ F x ∧ F x ≤ b_ext ∧ r_sm x ≤ s})
    (p : ι → M) (hp_inj : Function.Injective p)
    (hp_crit : ∀ i, IsCriticalPt 5 F (p i))
    (hp_F : ∀ i, F (p i) = c_src)
    (hp_fin : ∀ s : ℝ, {i : ι | r_sm (p i) ≤ s}.Finite)
    (φ : ι → OpenPartialHomeomorph M Euc5) (r_m r_lo : ι → ℝ)
    (hφ_ma : ∀ i, φ i ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hp_src : ∀ i, p i ∈ (φ i).source) (hp_0 : ∀ i, φ i (p i) = 0)
    (hrm_pos : ∀ i, 0 < r_m i)
    (hcb : ∀ i, Metric.closedBall (0 : Euc5) (r_m i) ⊆ (φ i).target)
    (hφ_F : ∀ i, ∀ z ∈ Metric.closedBall (0 : Euc5) (r_m i), F ((φ i).symm z) = c_src + morseQuad 3 5 z)
    (hφ_X : ∀ i, ∀ z ∈ Metric.closedBall (0 : Euc5) (r_m i), chartVec (φ i) X.toFun z = morseGrad2 3 z)
    (hrlo_pos : ∀ i, 0 < r_lo i) (hrlo_lt : ∀ i, 2 * r_lo i < r_m i)
    (hrlo_lo : ∀ i, a_lo < c_src - 2 * (r_lo i) ^ 2)
    (hrlo_tube : ∀ i, c_src + 2 * (r_lo i) ^ 2 < b_tube)
    (hS_up : ∀ i, ∀ w ∈ Metric.sphere (0 : Euc 2) (r_lo i),
      ∃ y : M, F y = b_ext ∧
        W2SwarmTransit5D X {z : M | c_src ≤ F z ∧ F z ≤ b_ext ∧ ¬ IsCriticalPt 5 F z}
          ((φ i).symm (w2EmbedAsc3 w)) y) :
    ∃ g : M → ℝ,
      ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ g ∧ IsMorse 5 g ∧
      (∀ w, F w < a_lo ∨ b_ext < F w → g w = F w) ∧
      (∀ w, min (F w) a_lo ≤ g w ∧ g w ≤ max (F w) b_ext) ∧
      (∀ i, g (p i) = c_tgt) ∧
      (∀ i, g =ᶠ[𝓝 (p i)] fun w => F w + (c_tgt - c_src)) ∧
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
    convert hK_cpt s using 1; ext x; simp only [Set.mem_ofPred_eq, Fr]; constructor <;> intro h <;> exact ⟨by linarith, by linarith, h.2.2⟩
  have hRevChart : ∀ i : ι, ∃ φR : OpenPartialHomeomorph M Euc5,
      φR ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M ∧
      p i ∈ φR.source ∧ φR (p i) = 0 ∧
      Metric.closedBall (0 : Euc5) (r_m i) ⊆ φR.target ∧
      (∀ z ∈ Metric.closedBall (0 : Euc5) (r_m i), Fr (φR.symm z) = (5 - c_src) + morseQuad 2 5 z) ∧
      (∀ z ∈ Metric.closedBall (0 : Euc5) (r_m i), chartVec φR X.neg.toFun z = morseGrad2 2 z) ∧
      (∀ a b : ℝ, φR.symm (mkEuc5 a b 0 0 0) = (φ i).symm (mkEuc5 0 0 0 a b)) := fun i => by
    have hF_i : ∀ z ∈ Metric.closedBall (0 : Euc5) (r_m i),
        F ((φ i).symm z) = F (p i) + morseQuad 3 5 z := fun z hz => by
      rw [hp_F i]; exact hφ_F i z hz
    obtain ⟨φR, h1, h2, h3, h4, _, h5, h6, h7⟩ :=
      w2_swarm_reverse_morseGrad2_3_to_2_5d (c₀ := 5) (hrm_pos i) (hφ_ma i) (hp_src i) (hp_0 i) (hcb i)
        hF_i (hφ_X i)
    exact ⟨φR, h1, h2, h3, h4, fun z hz => by have := h5 z hz; dsimp [Fr] at this ⊢; rw [hp_F i] at this; exact this, h6, h7⟩
  choose φR hφR_ma hφR_src hφR_0 hφR_cb hφR_F hφR_X hφR_coord using hRevChart
  have hS_down_r : ∀ i, ∀ w ∈ Metric.sphere (0 : Euc 2) (r_lo i),
      ∃ y : M, Fr y = 5 - b_ext ∧
        W2SwarmTransit5D X.neg.neg {z : M | 5 - b_ext ≤ Fr z ∧ Fr z ≤ 5 - c_src ∧ ¬ IsCriticalPt 5 Fr z}
          ((φR i).symm (w2EmbedDescK 2 w)) y := by
    intro i w hw
    obtain ⟨y, hyF, htr⟩ := hS_up i w hw
    have hpt : (φR i).symm (w2EmbedDescK 2 w) = (φ i).symm (w2EmbedAsc3 w) := by
      rw [w2EmbedDescK_two_eq, hφR_coord i]; rfl
    rw [hpt]
    refine ⟨y, by dsimp [Fr]; rw [hyF], ?_⟩
    refine w2_swarm_transit_mono_5d
      (w2_swarm_transit_transfer_5d htr fun z _ => by
        change X.toFun z = (-1 : ℝ) • ((-1 : ℝ) • X.toFun z); rw [smul_smul]; norm_num) ?_
    intro z hz
    refine ⟨by dsimp [Fr]; linarith [hz.2.1], by dsimp [Fr]; linarith [hz.1], ?_⟩
    rw [(w2_swarm_escape_reflect_crit_and_morse_5d hF 5).1]; exact hz.2.2
  obtain ⟨gr, hgr_sm, hgr_morse, hgr_out, hgr_bd, hgr_p, hgr_evp, hgr_crit, hgr_evother, hgr_nn, hgr_pos⟩ :=
    w2_swarm_05j_equi_down_shift_5d hFr_sm hFr_morse hr_cont hXr_nn hXr_pos hR_nn
      (w2_swarm_escape_neg_spread_5d hX_spread)
      (a_ext := 5 - b_ext) (a_tube := 5 - b_tube) (c_tgt := 5 - c_tgt) (c_src := 5 - c_src) (b_hi := 5 - a_lo)
      (by linarith) (by linarith) (by linarith) (by linarith) hKr_cpt
      p hp_inj (fun i => ((w2_swarm_escape_reflect_crit_and_morse_5d hF 5).1 _).mpr (hp_crit i))
      (fun i => by dsimp [Fr]; rw [hp_F i]) hp_fin φR r_m r_lo hφR_ma hφR_src hφR_0 hrm_pos hφR_cb
      hφR_F hφR_X hrlo_pos hrlo_lt (fun i => by linarith [hrlo_tube i]) (fun i => by linarith [hrlo_lo i]) hS_down_r
  let g : M → ℝ := fun z => 5 - gr z
  have hg_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ g := contMDiff_const.sub hgr_sm
  have hg_lie : ∀ w, X.lieDeriv g w = X.neg.lieDeriv gr w := fun w => by
    have h1 := w2_swarm_escape_reflect_lieDeriv_5d hgr_sm X.neg 5 w
    have hnn_eq : X.neg.neg.toFun w = X.toFun w := by
      change (-1 : ℝ) • ((-1 : ℝ) • X.toFun w) = X.toFun w; rw [smul_smul]; norm_num
    unfold SmoothVectorField.lieDeriv at h1 ⊢; rw [hnn_eq] at h1; exact h1
  refine ⟨g, hg_sm, (w2_swarm_escape_reflect_crit_and_morse_5d hgr_sm 5).2 hgr_morse, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    have h1 := hgr_out w (hw.symm.imp (fun h => by dsimp [Fr]; linarith) (fun h => by dsimp [Fr]; linarith))
    dsimp [g, Fr] at h1 ⊢; linarith
  · intro w
    have h1 := hgr_bd w
    dsimp [g, Fr] at h1 ⊢
    constructor
    · rcases le_total (F w) a_lo with h | h
      · rw [min_eq_left h]
        have hm : max (5 - F w) (5 - a_lo) = 5 - F w := max_eq_left (by linarith)
        linarith [h1.2]
      · rw [min_eq_right h]
        have hm : max (5 - F w) (5 - a_lo) = 5 - a_lo := max_eq_right (by linarith)
        linarith [h1.2]
    · rcases le_total (F w) b_ext with h | h
      · rw [max_eq_right h]
        have hm : min (5 - F w) (5 - b_ext) = 5 - b_ext := min_eq_right (by linarith)
        linarith [h1.1]
      · rw [max_eq_left h]
        have hm : min (5 - F w) (5 - b_ext) = 5 - F w := min_eq_left (by linarith)
        linarith [h1.1]
  · intro i; dsimp [g]; rw [hgr_p i]; ring
  · intro i
    filter_upwards [hgr_evp i] with w hw
    dsimp [g, Fr] at hw ⊢; linarith
  · intro w
    dsimp [g]
    rw [(w2_swarm_escape_reflect_crit_and_morse_5d hgr_sm 5).1, hgr_crit,
      (w2_swarm_escape_reflect_crit_and_morse_5d hF 5).1]
  · intro w hwc hne
    have h1 := hgr_evother w (((w2_swarm_escape_reflect_crit_and_morse_5d hF 5).1 w).mpr hwc) hne
    filter_upwards [h1] with z hz
    dsimp [g, Fr] at hz ⊢; linarith
  · intro w; rw [hg_lie]; exact hgr_nn w
  · intro w
    rw [hg_lie, hgr_pos]
    dsimp [g]; rw [(w2_swarm_escape_reflect_crit_and_morse_5d hgr_sm 5).1]

end EquiHeightShifts

#print axioms w2_swarm_05j_regular_hit_transit_5d
#print axioms w2_swarm_05j_sep_escape_past_level_5d
#print axioms w2_swarm_05j_equi_down_shift_5d
#print axioms w2_swarm_05j_equi_up_shift_5d

end Poincare4DModern.Outer
