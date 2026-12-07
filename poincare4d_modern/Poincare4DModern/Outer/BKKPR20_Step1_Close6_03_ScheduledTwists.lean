-- Close6 snapshot of Poincare4DModern/Outer/BKKPR20_Step1_SwarmTrade03_ScheduledTwists.lean (sha256 99414835e8f3d44878b1adf143a30f79483ccde11e3e0fc6a55a6e4fd1364543), taken 2026-12-06T10:04Z.
-- Copied (not imported) to avoid build races with the live SwarmTrade lane; only the
-- namespace (Poincare4DModern.Outer -> Poincare4DModern.Outer.Close6) and module names
-- (BKKPR20_Step1_SwarmTrade* -> BKKPR20_Step1_Close6_*) were changed.
-- Maintained by the Close6 worker that owns Accept/Close6_Step1B.lean; this is a stable,
-- import-safe snapshot: please do not edit (add new Close6_* files instead).
import Poincare4DModern.Outer.BKKPR20_Step1_SmoothMorseLayerRegularStrip5D
import Poincare4DModern.Outer.BKKPR20_Step1_W2TradeRadialSchedule5D
import Poincare4DModern.Outer.BKKPR20_Step1_W2TradeMiddleHomotopy5D
import Poincare4DModern.Outer.BKKPR20_Step1_HandleTradingCircleEmb5D

/-!
# Step 1B Swarm Trade 03 — Centered Regular Strip, Controlled Circle Homotopies, and Height-Scheduled Collar Twists

This module builds the three core pieces of Stage 3 (Scheduled Collar Twists with Obstacle
Avoidance and Uniform Spread):

1. **Part 1 — Centered Wall-Trapped Regular Strip Product (`W2SwarmStripProduct5D`,
   `w2_swarm_wallTrapped_strip_product_5d`)**:
   Produces a `C^∞` product parametrization `(Ψ : M4 × ℝ → X, π_M4 : X → M4)` on
   `U_col = F⁻¹(a_lo, b_hi)` centered at `M4 = {x : X // F x = c_mid}` (`a_lo < c_mid < b_hi`),
   exposing exact normalized flow derivatives `hΨ_flow` and radial spread `radial_spread`.

2. **Part 2 — Controlled Smooth Circle Homotopy on `M4 = S.intermediateLevel 2`
   (`w2_swarm_controlled_circle_homotopy_4d`)**:
   Given a smooth embedded belt circle `γ_big` (`|r_sm - a| ≤ d_big`) and a small smooth embedded
   circle `γ_small` inside a chart ball around `γ_big 0` (`|r_sm - a| < d_big + 43 / 8`), constructs
   a `C^∞` `2π`-periodic homotopy in BOTH directions (`γ_small → γ_big` and `γ_big → γ_small`)
   inside the open radial band `{y : M4 | |S.r_sm y.1.1 - a| < d_big + 43 / 8}`.

3. **Part 3 — Height-Scheduled Pairwise-Disjoint Collar Twists with Obstacle Avoidance & Uniform
   Spread (`W2SwarmScheduledTwistsData5D`, `w2_swarm_scheduled_collar_twists_5d`)**:
   Schedules every twist into its own `(color, row, finite height box [l i, u i])` via
   `exists_w2_trade_radial_block_schedule` + `w2_exists_disjoint_height_boxes_of_finite`,
   upgrades each homotopy to a smooth embedded isotopy avoiding ALL foreign `γ_bot k, γ_top k`
   (`k ≠ i`) AND ALL `Obs m`, glues the pairwise-disjoint locally finite compact collar twists
   `K_tw i`, transports every `Ψ (γ_bot i θ, lo)` to `Ψ (γ_top i θ, hi)` along an exact integral
   curve of `(X.lieDeriv F)⁻¹ • X_tw`, leaves every `π_M4⁻¹(Obs m)` untouched, certifies
   `LocallyFinite (fun i => π_M4 '' K_tw i)`, and proves global uniform radial spread via
   `w2_spread_of_height_scheduled_gap_blocks`.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Outer.Close6

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical

private abbrev Euc5 := Euc 5

/-! ## Part 1 — Centered Wall-Trapped Regular Strip Product with Exact Flow Derivative -/

section CenteredStripProduct

/-- Smooth regular strip product `(Ψ, π_M4)` over `M4 := {x : X // F x = c_mid}` on the open height
slab `U_col := {x : X | a_lo < F x ∧ F x < b_hi}` (`a_lo < c_mid < b_hi`), with exact normalized
`X_vf`-flow derivative. -/
structure W2SwarmStripProduct5D
    {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    (F : X → ℝ) (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (X_vf : SmoothVectorField 5 X)
    (a_lo c_mid b_hi : ℝ)
    (hreg_mid : ∀ x : X, F x = c_mid → ¬ IsCriticalPt 5 F x) where
  Ψ : {x : X // F x = c_mid} × ℝ → X
  π_M4 : X → {x : X // F x = c_mid}
  hΨ_sm :
    let _ := regularLevelChartedSpace hF_sm hreg_mid
    ContMDiffOn (𝓘(ℝ, Euc4).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc5)) ∞ Ψ (Set.univ ×ˢ Set.Ioo a_lo b_hi)
  hπ_sm :
    let _ := regularLevelChartedSpace hF_sm hreg_mid
    ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc4)) ∞ π_M4 {x : X | a_lo < F x ∧ F x < b_hi}
  hΨ_mem : ∀ (y : {x : X // F x = c_mid}) (s : ℝ), s ∈ Set.Ioo a_lo b_hi →
    a_lo < F (Ψ (y, s)) ∧ F (Ψ (y, s)) < b_hi
  hΨ_inv : ∀ (y : {x : X // F x = c_mid}) (s : ℝ), s ∈ Set.Ioo a_lo b_hi →
    π_M4 (Ψ (y, s)) = y ∧ F (Ψ (y, s)) = s
  hUcol_inv : ∀ x : X, a_lo < F x → F x < b_hi →
    Ψ (π_M4 x, F x) = x
  hΨ_mid : ∀ y : {x : X // F x = c_mid}, Ψ (y, c_mid) = y.1
  hΨ_flow : ∀ (y : {x : X // F x = c_mid}) (s : ℝ), s ∈ Set.Ioo a_lo b_hi →
    ∀ e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ X, Ψ (y, s) ∈ e.source →
      HasDerivAt (fun τ => e (Ψ (y, τ)))
        ((X_vf.lieDeriv F (Ψ (y, s)))⁻¹ • chartVec e X_vf.toFun (e (Ψ (y, s)))) s

/-- Helper: if `X_N.toFun w = c • X_vf.toFun w`, then `chartVec e X_N.toFun (e w) = c • chartVec e X_vf.toFun (e w)`. -/
private lemma chartVec_smul_at
    {X : Type*} [TopologicalSpace X] [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {e : OpenPartialHomeomorph X Euc5} {X_N X_vf : SmoothVectorField 5 X}
    {w : X} (hw : w ∈ e.source) {c : ℝ} (hcol : X_N.toFun w = c • X_vf.toFun w) :
    chartVec e X_N.toFun (e w) = c • chartVec e X_vf.toFun (e w) := by
  unfold chartVec
  rw [e.left_inv hw, hcol, map_smul, map_smul]

/-- Radial spread of `Ψ (y, s)` for any centered strip product of a bounded-spread field `X_vf`. -/
theorem W2SwarmStripProduct5D.radial_spread
    {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} {hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F}
    {X_vf : SmoothVectorField 5 X} {a_lo c_mid b_hi : ℝ}
    {hreg_mid : ∀ x : X, F x = c_mid → ¬ IsCriticalPt 5 F x}
    (S : W2SwarmStripProduct5D F hF_sm X_vf a_lo c_mid b_hi hreg_mid)
    (hmid : a_lo < c_mid ∧ c_mid < b_hi)
    (hX_pos : ∀ x : X, a_lo < F x → F x < b_hi → 0 < X_vf.lieDeriv F x)
    {R : ℝ}
    (hX_spread : ∀ a b, a ≤ b → ∀ γ : ℝ → X, IsPosCollinearCurve X_vf γ a b →
      |r_sm (γ b) - r_sm (γ a)| ≤ R)
    (y : {x : X // F x = c_mid}) {s : ℝ} (hs : s ∈ Set.Ioo a_lo b_hi) :
    |r_sm (S.Ψ (y, s)) - r_sm y.1| ≤ R := by
  letI : ChartedSpace Euc4 {x : X // F x = c_mid} := regularLevelChartedSpace hF_sm hreg_mid
  have hcont : ContinuousOn (fun τ : ℝ => S.Ψ (y, τ)) (Set.Ioo a_lo b_hi) :=
    S.hΨ_sm.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun τ hτ => ⟨Set.mem_univ _, hτ⟩)
  have hcurve : ∀ s₁ s₂ : ℝ, a_lo < s₁ → s₁ ≤ s₂ → s₂ < b_hi →
      IsPosCollinearCurve X_vf (fun τ => S.Ψ (y, τ)) s₁ s₂ := by
    intro s₁ s₂ hs₁ h12 hs₂
    refine ⟨hcont.mono (fun τ hτ => ⟨lt_of_lt_of_le hs₁ hτ.1, lt_of_le_of_lt hτ.2 hs₂⟩), ?_⟩
    intro τ hτ
    have hτ_oo : τ ∈ Set.Ioo a_lo b_hi := ⟨lt_trans hs₁ hτ.1, lt_trans hτ.2 hs₂⟩
    have hmem := S.hΨ_mem y τ hτ_oo
    refine ⟨(X_vf.lieDeriv F (S.Ψ (y, τ)))⁻¹, inv_pos.mpr (hX_pos _ hmem.1 hmem.2), ?_⟩
    intro e he hsrc
    exact S.hΨ_flow y τ hτ_oo e he hsrc
  rcases le_total c_mid s with hle | hge
  · have hsp := hX_spread c_mid s hle (fun τ => S.Ψ (y, τ)) (hcurve c_mid s hmid.1 hle hs.2)
    rwa [S.hΨ_mid y] at hsp
  · have hsp := hX_spread s c_mid hge (fun τ => S.Ψ (y, τ)) (hcurve s c_mid hs.1 hge hmid.2)
    rw [S.hΨ_mid y, abs_sub_comm] at hsp
    exact hsp

set_option maxHeartbeats 1200000 in
/-- **Centered Wall-Trapped Regular Strip Product (`w2_swarm_wallTrapped_strip_product_5d`)**:
Builds `W2SwarmStripProduct5D` on `F⁻¹(a_lo, b_hi)` centered at `c_mid ∈ (a_lo, b_hi)` from any
wall-trapped gradient-like `X_vf` with compact sublevel height slabs on `[a_lo, b_hi]`. -/
theorem w2_swarm_wallTrapped_strip_product_5d
    {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ}
    (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hr_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ r_sm)
    {slabCut δ_wall : ℕ → ℝ}
    (hslab_mono : StrictMono slabCut)
    (hslab_unbdd : ∀ x : X, ∃ N : ℕ, r_sm x < slabCut (2 * N + 2))
    (hδ_pos : ∀ k, 0 < δ_wall k)
    {X_vf : SmoothVectorField 5 X}
    (hX_walls : HasAlternatingWallSignsOn r_sm slabCut δ_wall true X_vf)
    {a_lo c_mid b_hi : ℝ} (ha_mid : a_lo < c_mid) (hmid_b : c_mid < b_hi)
    (hK_cpt : ∀ k : ℕ, IsCompact {x : X | r_sm x ≤ slabCut k ∧ a_lo ≤ F x ∧ F x ≤ b_hi})
    (hX_pos : ∀ x : X, a_lo ≤ F x → F x ≤ b_hi → 0 < X_vf.lieDeriv F x)
    (hreg_mid : ∀ x : X, F x = c_mid → ¬ IsCriticalPt 5 F x)
    (hx_mid_ex : ∃ x₀ : X, F x₀ = c_mid) :
    Nonempty (W2SwarmStripProduct5D F hF_sm X_vf a_lo c_mid b_hi hreg_mid) := by
  classical
  let U_reg : Set X := {x : X | 0 < X_vf.lieDeriv F x}
  have hUreg_open : IsOpen U_reg :=
    isOpen_lt continuous_const (X_vf.contMDiff_lieDeriv hF_sm).continuous
  have hflow_N : ∀ N : ℕ,
      ∃ (X_N : SmoothVectorField 5 X) (W_N : Set X) (Φ_N : ℝ → X → X),
        IsOpen W_N ∧
        (∀ w : X, r_sm w ≤ slabCut (2 * N + 4) → a_lo ≤ F w → F w ≤ b_hi → w ∈ W_N) ∧
        (∀ w ∈ W_N, X_N.toFun w = (X_vf.lieDeriv F w)⁻¹ • X_vf.toFun w) ∧
        (∀ w ∈ W_N, X_N.lieDeriv F w = 1) ∧
        (∀ w, Φ_N 0 w = w) ∧
        (∀ s t w, Φ_N s (Φ_N t w) = Φ_N (s + t) w) ∧
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry Φ_N) ∧
        (∀ w, X_N.IsIntegralCurve (fun t => Φ_N t w) Set.univ) ∧
        (∀ (h : X → ℝ), ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ h →
          ∀ t w, HasDerivAt (fun τ => h (Φ_N τ w)) (X_N.lieDeriv h (Φ_N t w)) t) := by
    intro N
    let K_reg : Set X := {x : X | r_sm x ≤ slabCut (2 * N + 4) ∧ a_lo ≤ F x ∧ F x ≤ b_hi}
    have hKreg_cpt : IsCompact K_reg := hK_cpt (2 * N + 4)
    have hKU : K_reg ⊆ U_reg := fun x hx => hX_pos x hx.2.1 hx.2.2
    obtain ⟨X_N, W_N, _, Φ_N, hW_open, hKW, _, _, _, _, hXn_col, hXn_F, hΦ0, hΦ_add, _, hΦ_sm,
      hΦ_curve, hΦ_deriv⟩ :=
      exists_compact_normalized_collinear_flow_5d hF_sm X_vf hKreg_cpt hUreg_open hKU fun _ hw => hw
    exact ⟨X_N, W_N, Φ_N, hW_open, fun w hr h1 h2 => hKW ⟨hr, h1, h2⟩,
      hXn_col, hXn_F, hΦ0, hΦ_add, hΦ_sm, hΦ_curve, hΦ_deriv⟩
  choose X_N W_N Φ_N hWN_open hKN_sub hXN_col hXN_F hΦN0 hΦN_add hΦN_sm hΦN_curve hΦN_deriv
    using hflow_N
  have hΦN_cont : ∀ N, Continuous (Function.uncurry (Φ_N N)) := fun N => (hΦN_sm N).continuous
  have hXN_even : ∀ (N k : ℕ) (w : X), w ∈ W_N N →
      |r_sm w - slabCut (2 * k)| ≤ δ_wall (2 * k) → w ∈ U_reg → 0 < (X_N N).lieDeriv r_sm w := by
    intro N k w hw hwal hwU
    have hpos : 0 < mfderivReal 5 r_sm w (X_vf.toFun w) := by
      simpa [SmoothVectorField.lieDeriv] using hX_walls.1 k w hwal
    change 0 < mfderivReal 5 r_sm w ((X_N N).toFun w)
    rw [hXN_col N w hw, map_smul, smul_eq_mul]
    exact mul_pos (inv_pos.mpr hwU) hpos
  have hXN_odd : ∀ (N k : ℕ) (w : X), w ∈ W_N N →
      |r_sm w - slabCut (2 * k + 1)| ≤ δ_wall (2 * k + 1) → w ∈ U_reg → (X_N N).lieDeriv r_sm w < 0 := by
    intro N k w hw hwal hwU
    have hneg : mfderivReal 5 r_sm w (X_vf.toFun w) < 0 := by
      simpa [SmoothVectorField.lieDeriv] using hX_walls.2 k w hwal
    change mfderivReal 5 r_sm w ((X_N N).toFun w) < 0
    rw [hXN_col N w hw, map_smul, smul_eq_mul]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hwU) hneg
  have htrap_N : ∀ (N : ℕ) (z : X) (t : ℝ),
      r_sm z < slabCut (2 * N + 2) → a_lo ≤ F z → F z ≤ b_hi → a_lo ≤ F z + t → F z + t ≤ b_hi →
      ∀ τ ∈ Set.uIcc 0 t,
        r_sm (Φ_N N τ z) < slabCut (2 * N + 3) ∧ F (Φ_N N τ z) = F z + τ ∧ Φ_N N τ z ∈ W_N N := by
    intro N z t hzr hza hzb hta htb τ hτ
    let WN' : Set X := W_N N ∩ U_reg
    have hWN'_open : IsOpen WN' := (hWN_open N).inter hUreg_open
    have hWN'_F : ∀ w ∈ WN', (X_N N).lieDeriv F w = 1 := fun w hw => hXN_F N w hw.1
    by_cases ht0 : t ≤ 0
    · have hτ' : τ ∈ Set.Icc t 0 := by rwa [Set.uIcc_of_ge ht0] at hτ
      have hback := selfTrappingWindowOn_backward_avoiding hr_sm hδ_pos hF_sm
        (hΦN0 N) (hΦN_cont N) (hΦN_deriv N) hWN'_open hWN'_F
        (lo := none) (hi := 2 * (N + 1))
        (fun w hw hwal => hXN_even N (N + 1) w hw.1 hwal hw.2)
        (fun _ hl => by cases hl)
        (a_lo := a_lo) (b_hi := b_hi)
        (fun w hw h1 h2 _ => ⟨hKN_sub N w
          ((hw : r_sm w ≤ slabCut (2 * (N + 1))).trans (hslab_mono.monotone (by omega))) h1 h2,
          hX_pos w h1 h2⟩)
        (z := z) (by change r_sm z < slabCut (2 * (N + 1)); convert hzr using 2)
        hzb ht0 hta (Obs := ∅) (fun _ _ => Set.notMem_empty _) τ hτ'
      exact ⟨lt_trans hback.1 (hslab_mono (by omega)), hback.2.1, hback.2.2.1⟩
    · have ht_pos : 0 ≤ t := le_of_not_ge ht0
      have hτ' : τ ∈ Set.Icc 0 t := by rwa [Set.uIcc_of_le ht_pos] at hτ
      have hfwd := selfTrappingWindowOn_forward_avoiding hr_sm hδ_pos hF_sm
        (hΦN0 N) (hΦN_cont N) (hΦN_deriv N) hWN'_open hWN'_F
        (lo := none) (hi := 2 * (N + 1) + 1)
        (fun w hw hwal => hXN_odd N (N + 1) w hw.1 hwal hw.2)
        (fun _ hl => by cases hl)
        (a_lo := a_lo) (b_hi := b_hi)
        (fun w hw h1 h2 _ => ⟨hKN_sub N w
          ((hw : r_sm w ≤ slabCut (2 * (N + 1) + 1)).trans (hslab_mono.monotone (by omega))) h1 h2,
          hX_pos w h1 h2⟩)
        (z := z) (lt_trans hzr (hslab_mono (by omega)))
        hza ht_pos htb (Obs := ∅) (fun _ _ => Set.notMem_empty _) τ hτ'
      have hEq : 2 * (N + 1) + 1 = 2 * N + 3 := by omega
      exact ⟨hEq ▸ hfwd.1, hfwd.2.1, hfwd.2.2.1⟩
  have hΦ_agree_le : ∀ {N₁ N₂ : ℕ} (_ : N₁ ≤ N₂) (z : X) (t : ℝ),
      r_sm z < slabCut (2 * N₁ + 2) → a_lo ≤ F z → F z ≤ b_hi → a_lo ≤ F z + t → F z + t ≤ b_hi →
      Φ_N N₁ t z = Φ_N N₂ t z := by
    intro N₁ N₂ hle z t hz1 hza hzb hta htb
    let V_open : Set ℝ := (fun τ => Φ_N N₁ τ z) ⁻¹' (W_N N₁ ∩ W_N N₂)
    have hV_open : IsOpen V_open :=
      ((hWN_open N₁).inter (hWN_open N₂)).preimage
        ((hΦN_cont N₁).comp (continuous_id.prodMk continuous_const))
    have hI_sub_V : Set.uIcc 0 t ⊆ V_open := by
      intro τ hτ
      have h1 := htrap_N N₁ z t hz1 hza hzb hta htb τ hτ
      have hr2 : r_sm (Φ_N N₁ τ z) ≤ slabCut (2 * N₂ + 4) :=
        h1.1.le.trans (hslab_mono.monotone (by omega))
      have hF_lo : a_lo ≤ F (Φ_N N₁ τ z) := by
        rw [h1.2.1]; have hτ1 : min 0 t ≤ τ := hτ.1
        rcases le_total 0 t with h0t | ht0
        · rw [min_eq_left h0t] at hτ1; linarith
        · rw [min_eq_right ht0] at hτ1; linarith
      have hF_hi : F (Φ_N N₁ τ z) ≤ b_hi := by
        rw [h1.2.1]; have hτ2 : τ ≤ max 0 t := hτ.2
        rcases le_total 0 t with h0t | ht0
        · rw [max_eq_right h0t] at hτ2; linarith
        · rw [max_eq_left ht0] at hτ2; linarith
      exact ⟨h1.2.2, hKN_sub N₂ _ hr2 hF_lo hF_hi⟩
    have hex_r : ∀ s : Set.uIcc 0 t, ∃ r : ℝ, 0 < r ∧ Metric.ball s.1 r ⊆ V_open :=
      fun s => Metric.isOpen_iff.mp hV_open s.1 (hI_sub_V s.2)
    choose r_pt hr_pos hr_sub using hex_r
    have hcov : Set.uIcc 0 t ⊆ ⋃ s : Set.uIcc 0 t, Metric.ball s.1 (r_pt s / 2) := fun s hs =>
      Set.mem_iUnion.mpr ⟨⟨s, hs⟩, Metric.mem_ball_self (half_pos (hr_pos ⟨s, hs⟩))⟩
    obtain ⟨S_fin, hS_cov⟩ := isCompact_uIcc.elim_finite_subcover
      (fun s : Set.uIcc 0 t => Metric.ball s.1 (r_pt s / 2)) (fun _ => Metric.isOpen_ball) hcov
    have hS_ne : S_fin.Nonempty := by
      obtain ⟨s, hs, _⟩ := Set.mem_iUnion₂.mp (hS_cov (Set.left_mem_uIcc : (0 : ℝ) ∈ Set.uIcc 0 t))
      exact ⟨s, hs⟩
    let η : ℝ := S_fin.inf' hS_ne (fun s => r_pt s / 2)
    have hη_pos : 0 < η := (Finset.lt_inf'_iff hS_ne).mpr fun s _ => half_pos (hr_pos s)
    let loI : ℝ := min 0 t - η
    let hiI : ℝ := max 0 t + η
    have hIoo_sub : Set.Ioo loI hiI ⊆ V_open := by
      intro τ hτ
      let s₀ : ℝ := max (min 0 t) (min (max 0 t) τ)
      have hs₀_mem : s₀ ∈ Set.uIcc 0 t := ⟨le_max_left _ _, max_le min_le_max (min_le_left _ _)⟩
      have hdist_s₀ : dist τ s₀ < η := by
        rw [Real.dist_eq, abs_lt]; dsimp only [s₀, loI, hiI] at hτ ⊢
        rcases lt_or_ge τ (min 0 t) with hlt | hge
        · rw [min_eq_right (hlt.le.trans min_le_max), max_eq_left hlt.le]; exact ⟨by linarith [hτ.1], by linarith⟩
        · rcases le_or_gt τ (max 0 t) with hle2 | hgt2
          · rw [min_eq_right hle2, max_eq_right hge]; exact ⟨by linarith, by linarith⟩
          · rw [min_eq_left hgt2.le, max_eq_right min_le_max]; exact ⟨by linarith, by linarith [hτ.2]⟩
      obtain ⟨s, hsS, hs₀_ball⟩ := Set.mem_iUnion₂.mp (hS_cov hs₀_mem)
      have hη_le : η ≤ r_pt s / 2 := Finset.inf'_le (fun u => r_pt u / 2) hsS
      have hdist_s : dist τ s.1 < r_pt s := by
        have htr := dist_triangle τ s₀ s.1; rw [Metric.mem_ball] at hs₀_ball; linarith
      exact hr_sub s (Metric.mem_ball.mpr hdist_s)
    have hcurve1 : (X_N N₂).IsIntegralCurve (fun τ => Φ_N N₁ τ z) (Set.Ioo loI hiI) := by
      refine ⟨((hΦN_cont N₁).comp (continuous_id.prodMk continuous_const)).continuousOn, ?_⟩
      intro τ hτ e he hsrc
      have hV : Φ_N N₁ τ z ∈ W_N N₁ ∩ W_N N₂ := hIoo_sub hτ
      have hvec_eq : (X_N N₂).toFun (Φ_N N₁ τ z) = (X_N N₁).toFun (Φ_N N₁ τ z) := by
        rw [hXN_col N₂ _ hV.2, hXN_col N₁ _ hV.1]
      have hch_eq : chartVec e (X_N N₂).toFun (e (Φ_N N₁ τ z)) =
          chartVec e (X_N N₁).toFun (e (Φ_N N₁ τ z)) := by
        unfold chartVec; rw [e.left_inv hsrc, hvec_eq]
      rw [hch_eq]; exact (hΦN_curve N₁ z).2 τ (Set.mem_univ τ) e he hsrc
    have hcurve2 : (X_N N₂).IsIntegralCurve (fun τ => Φ_N N₂ τ z) (Set.Ioo loI hiI) :=
      ⟨((hΦN_cont N₂).comp (continuous_id.prodMk continuous_const)).continuousOn,
       fun τ _ e he hsrc => (hΦN_curve N₂ z).2 τ (Set.mem_univ τ) e he hsrc⟩
    have h0I : (0 : ℝ) ∈ Set.Ioo loI hiI :=
      ⟨by dsimp only [loI]; linarith [min_le_left (0 : ℝ) t],
       by dsimp only [hiI]; linarith [le_max_left (0 : ℝ) t]⟩
    have htI : t ∈ Set.Ioo loI hiI :=
      ⟨by dsimp only [loI]; linarith [min_le_right (0 : ℝ) t],
       by dsimp only [hiI]; linarith [le_max_right (0 : ℝ) t]⟩
    exact SmoothVectorField.integralCurve_unique_of_Ioo (X_N N₂) h0I hcurve1 hcurve2
      (by rw [hΦN0 N₁, hΦN0 N₂]) t htI
  have hΦ_agree : ∀ (N₁ N₂ : ℕ) (z : X) (t : ℝ),
      r_sm z < slabCut (2 * N₁ + 2) → r_sm z < slabCut (2 * N₂ + 2) →
      a_lo ≤ F z → F z ≤ b_hi → a_lo ≤ F z + t → F z + t ≤ b_hi → Φ_N N₁ t z = Φ_N N₂ t z :=
    fun N₁ N₂ z t hz1 hz2 hza hzb hta htb =>
      (hΦ_agree_le (le_max_left N₁ N₂) z t hz1 hza hzb hta htb).trans
        (hΦ_agree_le (le_max_right N₁ N₂) z t hz2 hza hzb hta htb).symm
  let N_of : X → ℕ := fun z => (hslab_unbdd z).choose
  have hN_of_lt : ∀ z : X, r_sm z < slabCut (2 * N_of z + 2) := fun z => (hslab_unbdd z).choose_spec
  let Φ : ℝ → X → X := fun t z => Φ_N (N_of z) t z
  have hΦ_eq_N : ∀ (N : ℕ) (z : X) (t : ℝ), r_sm z < slabCut (2 * N + 2) →
      a_lo ≤ F z → F z ≤ b_hi → a_lo ≤ F z + t → F z + t ≤ b_hi → Φ t z = Φ_N N t z :=
    fun N z t hz hza hzb hta htb => hΦ_agree (N_of z) N z t (hN_of_lt z) hz hza hzb hta htb
  have hΦ_zero : ∀ z, a_lo ≤ F z → F z ≤ b_hi → Φ 0 z = z := fun z _ _ => hΦN0 (N_of z) z
  have hΦ_F : ∀ z t, a_lo ≤ F z → F z ≤ b_hi → a_lo ≤ F z + t → F z + t ≤ b_hi → F (Φ t z) = F z + t :=
    fun z t hza hzb hta htb =>
      (htrap_N (N_of z) z t (hN_of_lt z) hza hzb hta htb t Set.right_mem_uIcc).2.1
  have hΦ_trap : ∀ (N : ℕ) (z : X) (t : ℝ), r_sm z < slabCut (2 * N + 2) →
      a_lo ≤ F z → F z ≤ b_hi → a_lo ≤ F z + t → F z + t ≤ b_hi → r_sm (Φ t z) < slabCut (2 * N + 3) :=
    fun N z t hz hza hzb hta htb => by
      rw [hΦ_eq_N N z t hz hza hzb hta htb]
      exact (htrap_N N z t hz hza hzb hta htb t Set.right_mem_uIcc).1
  have hΦ_add : ∀ z s t, a_lo ≤ F z → F z ≤ b_hi → a_lo ≤ F z + t → F z + t ≤ b_hi →
      a_lo ≤ F z + (s + t) → F z + (s + t) ≤ b_hi → Φ s (Φ t z) = Φ (s + t) z := by
    intro z s t hza hzb hta htb hsta hstb
    let N : ℕ := N_of z + 1
    have hzN : r_sm z < slabCut (2 * N + 2) := lt_trans (hN_of_lt z) (hslab_mono (by omega))
    have hftN : r_sm (Φ t z) < slabCut (2 * N + 2) :=
      lt_trans (hΦ_trap (N_of z) z t (hN_of_lt z) hza hzb hta htb) (hslab_mono (by omega))
    have hFft : F (Φ t z) = F z + t := hΦ_F z t hza hzb hta htb
    rw [hΦ_eq_N N (Φ t z) s hftN (by linarith) (by linarith) (by linarith) (by linarith),
      hΦ_eq_N N z t hzN hza hzb hta htb, hΦ_eq_N N z (s + t) hzN hza hzb hsta hstb, hΦN_add]
  -- Define `Ψ` and `π_M4` centered at `c_mid`!
  let M4 := {x : X // F x = c_mid}
  let y_base : M4 := ⟨hx_mid_ex.choose, hx_mid_ex.choose_spec⟩
  let Ψ : M4 × ℝ → X := fun p => Φ (p.2 - c_mid) p.1.1
  let π_M4 : X → M4 := fun w =>
    if hw : a_lo ≤ F w ∧ F w ≤ b_hi then
      ⟨Φ (c_mid - F w) w, by
        rw [hΦ_F w (c_mid - F w) hw.1 hw.2 (by linarith) (by linarith)]; ring⟩
    else y_base
  have hΨ_F : ∀ (y : M4) (s : ℝ), s ∈ Set.Ioo a_lo b_hi → F (Ψ (y, s)) = s := fun y s hs => by
    dsimp only [Ψ]
    rw [hΦ_F y.1 (s - c_mid) (by rw [y.2]; exact ha_mid.le) (by rw [y.2]; exact hmid_b.le)
      (by rw [y.2]; linarith [hs.1]) (by rw [y.2]; linarith [hs.2]), y.2]; ring
  have hΨ_mem : ∀ (y : M4) (s : ℝ), s ∈ Set.Ioo a_lo b_hi → a_lo < F (Ψ (y, s)) ∧ F (Ψ (y, s)) < b_hi :=
    fun y s hs => by rw [hΨ_F y s hs]; exact hs
  have hΨ_inv : ∀ (y : M4) (s : ℝ), s ∈ Set.Ioo a_lo b_hi → π_M4 (Ψ (y, s)) = y ∧ F (Ψ (y, s)) = s :=
    fun y s hs => by
      refine ⟨?_, hΨ_F y s hs⟩
      have hF_eq := hΨ_F y s hs
      have hbd : a_lo ≤ F (Ψ (y, s)) ∧ F (Ψ (y, s)) ≤ b_hi := ⟨by linarith [hF_eq, hs.1], by linarith [hF_eq, hs.2]⟩
      apply Subtype.ext
      simp only [π_M4, hbd, ↓reduceDIte]
      change Φ (c_mid - F (Ψ (y, s))) (Ψ (y, s)) = y.1
      rw [hF_eq]
      dsimp only [Ψ]
      rw [hΦ_add y.1 (c_mid - s) (s - c_mid) (by rw [y.2]; exact ha_mid.le) (by rw [y.2]; exact hmid_b.le)
        (by rw [y.2]; linarith [hs.1]) (by rw [y.2]; linarith [hs.2])
        (by rw [y.2]; linarith) (by rw [y.2]; linarith),
        show (c_mid - s) + (s - c_mid) = 0 by ring,
        hΦ_zero y.1 (by rw [y.2]; exact ha_mid.le) (by rw [y.2]; exact hmid_b.le)]
  have hUcol_inv : ∀ x : X, a_lo < F x → F x < b_hi → Ψ (π_M4 x, F x) = x := fun x hax hxb => by
    have hbd : a_lo ≤ F x ∧ F x ≤ b_hi := ⟨hax.le, hxb.le⟩
    simp only [Ψ, π_M4, hbd, ↓reduceDIte]
    change Φ (F x - c_mid) (Φ (c_mid - F x) x) = x
    rw [hΦ_add x (F x - c_mid) (c_mid - F x) hax.le hxb.le (by linarith) (by linarith)
      (by linarith) (by linarith),
      show (F x - c_mid) + (c_mid - F x) = 0 by ring, hΦ_zero x hax.le hxb.le]
  have hΨ_mid : ∀ y : M4, Ψ (y, c_mid) = y.1 := fun y => by
    dsimp only [Ψ]; rw [sub_self, hΦ_zero y.1 (by rw [y.2]; exact ha_mid.le) (by rw [y.2]; exact hmid_b.le)]
  have hΨ_sm :
      let _ := regularLevelChartedSpace hF_sm hreg_mid
      ContMDiffOn (𝓘(ℝ, Euc4).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc5)) ∞ Ψ (Set.univ ×ˢ Set.Ioo a_lo b_hi) := by
    intro _
    let _ := (regular_level_is_smooth_4manifold hF_sm hreg_mid).1
    have hval : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc5)) ∞ (Subtype.val : M4 → X) :=
      (regular_level_is_smooth_4manifold hF_sm hreg_mid).2
    intro p₀ hp₀
    let N : ℕ := N_of p₀.1.1
    let O' : Set (M4 × ℝ) := {p | r_sm p.1.1 < slabCut (2 * N + 2) ∧ p.2 ∈ Set.Ioo a_lo b_hi}
    have hO'_open : IsOpen O' :=
      (isOpen_lt (hr_sm.continuous.comp (continuous_subtype_val.comp continuous_fst)) continuous_const).inter
        (isOpen_Ioo.preimage continuous_snd)
    have hev : Ψ =ᶠ[𝓝 p₀] fun p => Φ_N N (p.2 - c_mid) p.1.1 := by
      filter_upwards [hO'_open.mem_nhds ⟨hN_of_lt p₀.1.1, hp₀.2⟩] with p hp
      exact hΦ_eq_N N p.1.1 (p.2 - c_mid) hp.1 (by rw [p.1.2]; exact ha_mid.le) (by rw [p.1.2]; exact hmid_b.le)
        (by rw [p.1.2]; linarith [hp.2.1]) (by rw [p.1.2]; linarith [hp.2.2])
    have hloc : ContMDiff (𝓘(ℝ, Euc4).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc5)) ∞ (fun p : M4 × ℝ => Φ_N N (p.2 - c_mid) p.1.1) :=
      (hΦN_sm N).comp ((contMDiff_snd.sub contMDiff_const).prodMk (hval.comp contMDiff_fst))
    exact ((hloc p₀).congr_of_eventuallyEq hev).contMDiffWithinAt
  have hπ_sm :
      let _ := regularLevelChartedSpace hF_sm hreg_mid
      ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc4)) ∞ π_M4 {x : X | a_lo < F x ∧ F x < b_hi} := by
    intro _
    intro w hw
    have hopen_int : IsOpen {z : X | a_lo < F z ∧ F z < b_hi} :=
      (isOpen_lt continuous_const hF_sm.continuous).inter (isOpen_lt hF_sm.continuous continuous_const)
    let N : ℕ := N_of w
    let O : Set X := {z : X | r_sm z < slabCut (2 * N + 2)} ∩ {z : X | a_lo < F z ∧ F z < b_hi}
    have hO_open : IsOpen O := (isOpen_lt hr_sm.continuous continuous_const).inter hopen_int
    have h1_at : ContMDiffAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc4)) ∞ π_M4 w := by
      refine contMDiffAt_regularLevel_subtype_mk hF_sm hreg_mid ?_
      have hev : (fun z : X => (π_M4 z).1) =ᶠ[𝓝 w] fun z => Φ_N N (c_mid - F z) z := by
        filter_upwards [hO_open.mem_nhds ⟨hN_of_lt w, hw⟩] with z hz
        have hzb : a_lo ≤ F z ∧ F z ≤ b_hi := ⟨hz.2.1.le, hz.2.2.le⟩
        simp only [π_M4, hzb, ↓reduceDIte]
        exact hΦ_eq_N N z (c_mid - F z) hz.1 hzb.1 hzb.2 (by linarith) (by linarith)
      have hloc : ContMDiff (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ (fun z : X => Φ_N N (c_mid - F z) z) :=
        (hΦN_sm N).comp ((contMDiff_const.sub hF_sm).prodMk contMDiff_id)
      exact (hloc w).congr_of_eventuallyEq hev
    exact h1_at.contMDiffWithinAt
  have hΨ_flow : ∀ (y : M4) (s : ℝ), s ∈ Set.Ioo a_lo b_hi →
      ∀ e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ X, Ψ (y, s) ∈ e.source →
        HasDerivAt (fun τ => e (Ψ (y, τ)))
          ((X_vf.lieDeriv F (Ψ (y, s)))⁻¹ • chartVec e X_vf.toFun (e (Ψ (y, s)))) s := by
    intro y s hs e he hsrc
    let N : ℕ := N_of y.1
    have hys_eq : Ψ (y, s) = Φ_N N (s - c_mid) y.1 := rfl
    have hev : (fun τ => e (Ψ (y, τ))) =ᶠ[𝓝 s] fun τ => e (Φ_N N (τ - c_mid) y.1) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun τ hτ => rfl
    have hsrcN : Φ_N N (s - c_mid) y.1 ∈ e.source := hsrc
    have hd_N : HasDerivAt (fun u => e (Φ_N N u y.1))
        (chartVec e (X_N N).toFun (e (Φ_N N (s - c_mid) y.1))) (s - c_mid) :=
      (hΦN_curve N y.1).2 (s - c_mid) (Set.mem_univ _) e he hsrcN
    have hlin : HasDerivAt (fun τ : ℝ => τ - c_mid) 1 s := by simpa using (hasDerivAt_id' s).sub_const c_mid
    have hd_comp : HasDerivAt (fun τ => e (Φ_N N (τ - c_mid) y.1))
        (chartVec e (X_N N).toFun (e (Φ_N N (s - c_mid) y.1))) s := by
      simpa [Function.comp_def] using hd_N.scomp s hlin
    have hW : Φ_N N (s - c_mid) y.1 ∈ W_N N :=
      (htrap_N N y.1 (s - c_mid) (hN_of_lt y.1) (by rw [y.2]; exact ha_mid.le) (by rw [y.2]; exact hmid_b.le)
        (by rw [y.2]; linarith [hs.1]) (by rw [y.2]; linarith [hs.2]) (s - c_mid) Set.right_mem_uIcc).2.2
    have hcv : chartVec e (X_N N).toFun (e (Φ_N N (s - c_mid) y.1)) =
        (X_vf.lieDeriv F (Ψ (y, s)))⁻¹ • chartVec e X_vf.toFun (e (Ψ (y, s))) :=
      chartVec_smul_at hsrcN (hXN_col N _ hW)
    rw [hcv] at hd_comp
    exact hd_comp.congr_of_eventuallyEq hev
  exact ⟨{
    Ψ := Ψ
    π_M4 := π_M4
    hΨ_sm := hΨ_sm
    hπ_sm := hπ_sm
    hΨ_mem := hΨ_mem
    hΨ_inv := hΨ_inv
    hUcol_inv := hUcol_inv
    hΨ_mid := hΨ_mid
    hΨ_flow := hΨ_flow }⟩

end CenteredStripProduct

/-! ## Part 2 — Controlled Smooth Circle Homotopies on `M4 = S.intermediateLevel 2` -/

section ControlledCircleHomotopy

private lemma exists_polar_angle_unit (z : BoundaryS1) :
    ∃ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), w2TradeCircleParam θ = z := by
  have hz : ‖z.1‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using z.2
  have hsq : z.1 0 ^ 2 + z.1 1 ^ 2 = 1 := by
    have h := congrArg (fun x : ℝ => x ^ 2) hz
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  have hle1 : -1 ≤ z.1 0 := by nlinarith [sq_nonneg (z.1 1)]
  have hge1 : z.1 0 ≤ 1 := by nlinarith [sq_nonneg (z.1 1)]
  let α : ℝ := Real.arccos (z.1 0)
  have hα0 : 0 ≤ α := Real.arccos_nonneg _
  have hαpi : α ≤ Real.pi := Real.arccos_le_pi _
  have hcosα : Real.cos α = z.1 0 := Real.cos_arccos hle1 hge1
  have hsinα_nn : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα0 hαpi
  have hsinα_sq : Real.sin α ^ 2 = z.1 1 ^ 2 := by nlinarith [Real.sin_sq_add_cos_sq α, hcosα, hsq]
  by_cases hy : 0 ≤ z.1 1
  · refine ⟨α, ⟨hα0, by linarith [Real.pi_pos]⟩, ?_⟩
    apply Subtype.ext; ext i; fin_cases i
    · simpa [w2TradeCircleParam] using hcosα
    · simpa [w2TradeCircleParam] using (by nlinarith : Real.sin α = z.1 1)
  · push Not at hy
    refine ⟨2 * Real.pi - α, ⟨by linarith [Real.pi_pos], by linarith⟩, ?_⟩
    apply Subtype.ext; ext i; fin_cases i
    · simpa [w2TradeCircleParam, Real.cos_two_pi_sub] using hcosα
    · simpa [w2TradeCircleParam, Real.sin_two_pi_sub] using (by nlinarith : -Real.sin α = z.1 1)

/-- Descend a continuous `2π`-periodic map `γ : ℝ → M` to a continuous map `C(BoundaryS1, M)`. -/
def w2SwarmCircleToS1 {M : Type*} [TopologicalSpace M]
    (γ : ℝ → M) (hγ_cont : Continuous γ) (hγ_per : ∀ θ, γ (θ + 2 * Real.pi) = γ θ) :
    C(BoundaryS1, M) :=
  ⟨fun z => γ (exists_polar_angle_unit z).choose, by
    have heval : ∀ θ : ℝ, γ (exists_polar_angle_unit (w2TradeCircleParam θ)).choose = γ θ := fun θ => by
      have hspec := (exists_polar_angle_unit (w2TradeCircleParam θ)).choose_spec.2
      have hc : Real.cos (exists_polar_angle_unit (w2TradeCircleParam θ)).choose = Real.cos θ := by
        have := congrArg (fun z : BoundaryS1 => z.1 0) hspec
        simpa [w2TradeCircleParam] using this
      have hs : Real.sin (exists_polar_angle_unit (w2TradeCircleParam θ)).choose = Real.sin θ := by
        have := congrArg (fun z : BoundaryS1 => z.1 1) hspec
        simpa [w2TradeCircleParam] using this
      exact periodic_eq_of_cos_sin_eq hγ_per hc hs
    rw [continuous_iff_isClosed]
    intro F hF
    have hpre : (fun z : BoundaryS1 => γ (exists_polar_angle_unit z).choose) ⁻¹' F =
        w2TradeCircleParam '' (Set.Icc (0 : ℝ) (2 * Real.pi) ∩ γ ⁻¹' F) := by
      ext z; constructor
      · intro hz
        refine ⟨(exists_polar_angle_unit z).choose,
          ⟨(exists_polar_angle_unit z).choose_spec.1, hz⟩,
          (exists_polar_angle_unit z).choose_spec.2⟩
      · rintro ⟨θ, ⟨_, hθF⟩, rfl⟩
        change γ (exists_polar_angle_unit (w2TradeCircleParam θ)).choose ∈ F
        rwa [heval θ]
    rw [hpre]
    have hcpt : IsCompact (Set.Icc (0 : ℝ) (2 * Real.pi) ∩ γ ⁻¹' F) :=
      isCompact_Icc.inter_right (hF.preimage hγ_cont)
    exact (hcpt.image w2TradeCircleParam_continuous).isClosed⟩

lemma w2SwarmCircleToS1_apply {M : Type*} [TopologicalSpace M]
    {γ : ℝ → M} (hγ_cont : Continuous γ) (hγ_per : ∀ θ, γ (θ + 2 * Real.pi) = γ θ) (θ : ℝ) :
    w2SwarmCircleToS1 γ hγ_cont hγ_per (w2TradeCircleParam θ) = γ θ := by
  have hspec := (exists_polar_angle_unit (w2TradeCircleParam θ)).choose_spec.2
  have hc : Real.cos (exists_polar_angle_unit (w2TradeCircleParam θ)).choose = Real.cos θ := by
    have := congrArg (fun z : BoundaryS1 => z.1 0) hspec; simpa [w2TradeCircleParam] using this
  have hs : Real.sin (exists_polar_angle_unit (w2TradeCircleParam θ)).choose = Real.sin θ := by
    have := congrArg (fun z : BoundaryS1 => z.1 1) hspec; simpa [w2TradeCircleParam] using this
  exact periodic_eq_of_cos_sin_eq hγ_per hc hs

/-- Continuous radial retraction `Euc 2 → ClosedD2` equal to the identity on `ClosedD2`. -/
private def radialRetractD2 : C(Euc 2, ClosedD2) :=
  ⟨fun z =>
    ⟨(max (1 : ℝ) ‖z‖)⁻¹ • z, by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (le_trans zero_le_one (le_max_left 1 ‖z‖)))]
      have hpos : 0 < max (1 : ℝ) ‖z‖ := lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖z‖)
      rw [inv_mul_le_iff₀ hpos, mul_one]
      exact le_max_right 1 ‖z‖⟩,
   by
     refine Continuous.subtype_mk ?_ _
     have hne : ∀ z : Euc 2, max (1 : ℝ) ‖z‖ ≠ 0 := fun z =>
       (lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖z‖)).ne'
     exact ((continuous_const.max continuous_norm).inv₀ hne).smul continuous_id⟩

private lemma radialRetractD2_unit (θ : ℝ) :
    radialRetractD2 (WithLp.toLp 2 ![Real.cos θ, Real.sin θ]) =
      boundaryS1ToD2 (w2TradeCircleParam θ) := by
  apply Subtype.ext
  have hnorm : ‖(WithLp.toLp 2 ![Real.cos θ, Real.sin θ] : Euc 2)‖ = 1 := by
    have h := (w2TradeCircleParam θ).2
    simpa [Metric.mem_sphere, dist_zero_right, w2TradeCircleParam] using h
  change (max (1 : ℝ) ‖(WithLp.toLp 2 ![Real.cos θ, Real.sin θ] : Euc 2)‖)⁻¹ • _ = _
  rw [hnorm, max_self, inv_one, one_smul]; rfl

/-- **Controlled Smooth Circle Homotopy on `M4 = S.intermediateLevel 2`**:
Given a smooth `2π`-periodic belt circle `γ_big` (`|r_sm - a| ≤ d_big`) and a small smooth
`2π`-periodic circle `γ_small` lying inside a chart ball around `γ_big 0` whose image satisfies
`|r_sm - a| < d_big + 43 / 8`, constructs a `C^∞` `2π`-periodic homotopy in EITHER direction
(`dir = false`: `γ_small → γ_big`; `dir = true`: `γ_big → γ_small`) inside the open radial set
`{y : M4 | |S.r_sm y.1.1 - a| < d_big + 43 / 8}`! -/
theorem w2_swarm_controlled_circle_homotopy_4d
    {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (hδ : ∀ t : HalfLine, δ t ≤ 1 / 8)
    {γ_small γ_big : ℝ → S.intermediateLevel 2}
    (hγs_sm : let _ : ChartedSpace Euc4 (S.intermediateLevel 2) := S.toBoundedSpread.intermediateLevelChartedSpace 2
      ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, Euc4)) ∞ γ_small)
    (hγb_sm : let _ : ChartedSpace Euc4 (S.intermediateLevel 2) := S.toBoundedSpread.intermediateLevelChartedSpace 2
      ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, Euc4)) ∞ γ_big)
    (hγs_per : ∀ θ, γ_small (θ + 2 * Real.pi) = γ_small θ)
    (hγb_per : ∀ θ, γ_big (θ + 2 * Real.pi) = γ_big θ)
    {a d_big : ℝ}
    (hγb_rad : ∀ θ, |S.r_sm (γ_big θ).1.1 - a| ≤ d_big)
    {ch : OpenPartialHomeomorph (S.intermediateLevel 2) Euc4} {r_ch : ℝ} (hrch_pos : 0 < r_ch)
    (hγb0_src : γ_big 0 ∈ ch.source)
    (hball_tgt : Metric.ball (ch (γ_big 0)) r_ch ⊆ ch.target)
    (hγs_in_ball : ∀ θ, γ_small θ ∈ ch.source ∧ ch (γ_small θ) ∈ Metric.ball (ch (γ_big 0)) r_ch)
    (hball_rad : ∀ z ∈ Metric.ball (ch (γ_big 0)) r_ch,
      |S.r_sm (ch.symm z).1.1 - a| < d_big + 43 / 8)
    (dir : Bool) :
    let _ : ChartedSpace Euc4 (S.intermediateLevel 2) := S.toBoundedSpread.intermediateLevelChartedSpace 2
    let γ₀ := if dir then γ_big else γ_small
    let γ₁ := if dir then γ_small else γ_big
    ∃ H : ℝ → ℝ → S.intermediateLevel 2,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ))) (𝓘(ℝ, Euc4)) ∞ (Function.uncurry H) ∧
      (∀ t θ, H t (θ + 2 * Real.pi) = H t θ) ∧
      (∀ t ≤ 1 / 8, ∀ θ, H t θ = γ₀ θ) ∧
      (∀ t, 7 / 8 ≤ t → ∀ θ, H t θ = γ₁ θ) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ, |S.r_sm (H t θ).1.1 - a| < d_big + 43 / 8) := by
  classical
  let _ : ChartedSpace Euc4 (S.intermediateLevel 2) := S.toBoundedSpread.intermediateLevelChartedSpace 2
  let _ : IsManifold (𝓘(ℝ, Euc4)) ∞ (S.intermediateLevel 2) := S.toBoundedSpread.intermediateLevel_isManifold 2
  let M4 := S.intermediateLevel 2
  let U_rad : Set M4 := {y : M4 | |S.r_sm y.1.1 - a| < d_big + 43 / 8}
  have hrM4_cont : Continuous (fun y : M4 => S.r_sm y.1.1) :=
    S.r_sm_continuous.comp (continuous_subtype_val.comp continuous_subtype_val)
  have hUrad_open : IsOpen U_rad :=
    isOpen_lt (continuous_abs.comp (hrM4_cont.sub continuous_const)) continuous_const
  let γ_big_S1 : C(BoundaryS1, M4) := w2SwarmCircleToS1 γ_big hγb_sm.continuous hγb_per
  let γ_small_S1 : C(BoundaryS1, M4) := w2SwarmCircleToS1 γ_small hγs_sm.continuous hγs_per
  have hγbS1_rad : ∀ z : BoundaryS1, |S.r_sm (γ_big_S1 z).1.1 - a| ≤ d_big := fun z => by
    obtain ⟨θ, _, rfl⟩ := exists_polar_angle_unit z
    rw [w2SwarmCircleToS1_apply]; exact hγb_rad θ
  obtain ⟨D_big, hDbig_bdry, hDbig_rad⟩ := w2_trade_middleLevel_disc_radius S hδ γ_big_S1 a d_big hγbS1_rad
  -- Build continuous disc `D_small : C(ClosedD2, M4)` filling `γ_small_S1` with `D_small 0 = D_big 0`!
  let c₀ : Euc4 := ch (γ_big 0)
  let c_s : Euc4 := ch (γ_small 0)
  have hc0_ball : c₀ ∈ Metric.ball c₀ r_ch := Metric.mem_ball_self hrch_pos
  have hcs_ball : c_s ∈ Metric.ball c₀ r_ch := (hγs_in_ball 0).2
  have hball_conv : Convex ℝ (Metric.ball c₀ r_ch) := convex_ball c₀ r_ch
  let e₀ : Euc 2 := (w2TradeCircleParam 0).1
  have he₀_norm : ‖e₀‖ = 1 := by
    have h := (w2TradeCircleParam 0).2
    rw [Metric.mem_sphere, dist_zero_right] at h; exact h
  -- Piecewise continuous map on `ClosedD2`:
  let normClamp (u : ClosedD2) : BoundaryS1 :=
    ⟨if h : ‖u.1‖ = 0 then e₀ else (‖u.1‖⁻¹) • u.1, by
      by_cases h : ‖u.1‖ = 0
      · simp [h, e₀, Metric.mem_sphere, dist_zero_right, he₀_norm]
      · simp only [h, ↓reduceDIte, Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
        exact inv_mul_cancel₀ h⟩
  have hnormClamp_cont : ContinuousOn normClamp {u : ClosedD2 | (2 / 3 : ℝ) ≤ ‖u.1‖} := by
    have hne : ∀ u ∈ {u : ClosedD2 | (2 / 3 : ℝ) ≤ ‖u.1‖}, ‖u.1‖ ≠ 0 := fun u hu => by
      have : (2 / 3 : ℝ) ≤ ‖u.1‖ := hu; linarith
    have hcont1 : ContinuousOn (fun u : ClosedD2 => (‖u.1‖⁻¹) • u.1) {u : ClosedD2 | (2 / 3 : ℝ) ≤ ‖u.1‖} :=
      ((continuous_norm.comp continuous_subtype_val).continuousOn.inv₀ hne).smul
        continuous_subtype_val.continuousOn
    have hcont2 : ContinuousOn (fun u : ClosedD2 => (normClamp u).1) {u : ClosedD2 | (2 / 3 : ℝ) ≤ ‖u.1‖} :=
      hcont1.congr fun u hu => by simp [normClamp, hne u hu]
    exact continuousOn_iff_continuous_restrict.mpr
      (Continuous.subtype_mk (continuousOn_iff_continuous_restrict.mp hcont2) _)
  let f_outer (u : ClosedD2) : Euc4 :=
    (3 * ‖u.1‖ - 2) • ch (γ_small_S1 (normClamp u)) + (3 - 3 * ‖u.1‖) • c_s
  let r_mid (u : ClosedD2) : ℝ := max (1 / 3 : ℝ) (min (2 / 3 : ℝ) ‖u.1‖)
  let f_mid (u : ClosedD2) : Euc4 :=
    (3 * r_mid u - 1) • c_s + (2 - 3 * r_mid u) • c₀
  let f_inner (u : ClosedD2) : ClosedD2 :=
    ⟨(min 1 (3 * ‖u.1‖)) • e₀, by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (le_min zero_le_one (by positivity)), he₀_norm, mul_one]
      exact min_le_left _ _⟩
  have hf_outer_ball : ∀ u : ClosedD2, (2 / 3 : ℝ) ≤ ‖u.1‖ → f_outer u ∈ Metric.ball c₀ r_ch := fun u hu => by
    have hu1 : ‖u.1‖ ≤ 1 := by have h := u.2; rwa [Metric.mem_closedBall, dist_zero_right] at h
    have hγm : ch (γ_small_S1 (normClamp u)) ∈ Metric.ball c₀ r_ch := by
      obtain ⟨θ, _, hθ⟩ := exists_polar_angle_unit (normClamp u)
      rw [← hθ, w2SwarmCircleToS1_apply]; exact (hγs_in_ball θ).2
    have ha : 0 ≤ 3 * ‖u.1‖ - 2 := by linarith
    have hb : 0 ≤ 3 - 3 * ‖u.1‖ := by linarith
    have hab : (3 * ‖u.1‖ - 2) + (3 - 3 * ‖u.1‖) = 1 := by ring
    exact hball_conv hγm hcs_ball ha hb hab
  have hf_mid_ball : ∀ u : ClosedD2, f_mid u ∈ Metric.ball c₀ r_ch := fun u => by
    have h1 : (1 / 3 : ℝ) ≤ r_mid u := le_max_left _ _
    have h2 : r_mid u ≤ 2 / 3 := max_le (by norm_num) (min_le_left _ _)
    exact hball_conv hcs_ball hc0_ball (by linarith) (by linarith) (by ring)
  let D_small_fun (u : ClosedD2) : M4 :=
    if ‖u.1‖ ≤ 1 / 3 then D_big (f_inner u)
    else if ‖u.1‖ ≤ 2 / 3 then ch.symm (f_mid u)
    else ch.symm (f_outer u)
  have hf_outer_cont : ContinuousOn (fun u => ch.symm (f_outer u)) {u : ClosedD2 | (2 / 3 : ℝ) ≤ ‖u.1‖} := by
    have hγs_src : ∀ u : ClosedD2, γ_small_S1 (normClamp u) ∈ ch.source := fun u => by
      obtain ⟨θ, _, hθ⟩ := exists_polar_angle_unit (normClamp u)
      rw [← hθ, w2SwarmCircleToS1_apply]; exact (hγs_in_ball θ).1
    have hch_g : ContinuousOn (fun u => ch (γ_small_S1 (normClamp u))) {u : ClosedD2 | (2 / 3 : ℝ) ≤ ‖u.1‖} :=
      ch.continuousOn.comp (γ_small_S1.continuous.comp_continuousOn hnormClamp_cont) (fun u _ => hγs_src u)
    have hfo : ContinuousOn f_outer {u : ClosedD2 | (2 / 3 : ℝ) ≤ ‖u.1‖} :=
      (((continuous_const.mul (continuous_norm.comp continuous_subtype_val)).sub continuous_const).continuousOn.smul hch_g).add
        (((continuous_const.sub (continuous_const.mul (continuous_norm.comp continuous_subtype_val))).continuousOn).smul continuousOn_const)
    exact ch.continuousOn_symm.comp hfo (fun u hu => hball_tgt (hf_outer_ball u hu))
  have hf_mid_cont : Continuous (fun u : ClosedD2 => ch.symm (f_mid u)) := by
    have hrm : Continuous r_mid :=
      continuous_const.max (continuous_const.min (continuous_norm.comp continuous_subtype_val))
    have hfm : Continuous f_mid :=
      (((continuous_const.mul hrm).sub continuous_const).smul continuous_const).add
        ((continuous_const.sub (continuous_const.mul hrm)).smul continuous_const)
    exact ch.continuousOn_symm.comp_continuous hfm (fun u => hball_tgt (hf_mid_ball u))
  have hf_inner_cont : Continuous (fun u : ClosedD2 => D_big (f_inner u)) :=
    D_big.continuous.comp (Continuous.subtype_mk
      ((continuous_const.min (continuous_const.mul (continuous_norm.comp continuous_subtype_val))).smul continuous_const) _)
  have hDsmall_cont : Continuous D_small_fun := by
    have h23 : Continuous (fun u : ClosedD2 => if ‖u.1‖ ≤ 2 / 3 then ch.symm (f_mid u) else ch.symm (f_outer u)) := by
      refine continuous_if_le (continuous_norm.comp continuous_subtype_val) continuous_const
        hf_mid_cont.continuousOn hf_outer_cont (fun u hu => ?_)
      have hrm : r_mid u = 2 / 3 := by dsimp only [r_mid]; rw [hu]; norm_num
      have hfm : f_mid u = c_s := by dsimp only [f_mid]; rw [hrm]; norm_num
      have hfo : f_outer u = c_s := by dsimp only [f_outer]; rw [hu]; norm_num
      rw [hfm, hfo]
    refine continuous_if_le (continuous_norm.comp continuous_subtype_val) continuous_const
      hf_inner_cont.continuousOn h23.continuousOn (fun u hu => ?_)
    have hle23 : ‖u.1‖ ≤ 2 / 3 := by linarith
    rw [if_pos hle23]
    have hrm : r_mid u = 1 / 3 := by dsimp only [r_mid]; rw [hu]; norm_num
    have hfm : f_mid u = c₀ := by dsimp only [f_mid]; rw [hrm]; norm_num
    have hfi : f_inner u = boundaryS1ToD2 (w2TradeCircleParam 0) := by
      apply Subtype.ext; dsimp only [f_inner, boundaryS1ToD2]; rw [hu]; norm_num [e₀]
    rw [hfi, hDbig_bdry, w2SwarmCircleToS1_apply, hfm, ch.left_inv hγb0_src]
  let D_small : C(ClosedD2, M4) := ⟨D_small_fun, hDsmall_cont⟩
  have hDsmall_bdry : ∀ z : BoundaryS1, D_small (boundaryS1ToD2 z) = γ_small_S1 z := fun z => by
    have hz : ‖(boundaryS1ToD2 z).1‖ = 1 := by
      have h := z.2; simpa [Metric.mem_sphere, dist_zero_right, boundaryS1ToD2] using h
    change (if ‖(boundaryS1ToD2 z).1‖ ≤ 1 / 3 then _ else if ‖(boundaryS1ToD2 z).1‖ ≤ 2 / 3 then _ else _) = _
    rw [if_neg (by linarith), if_neg (by linarith)]
    have hnc : normClamp (boundaryS1ToD2 z) = z := by
      have hne1 : ‖(boundaryS1ToD2 z).1‖ ≠ 0 := by linarith
      apply Subtype.ext
      change (if h : ‖(boundaryS1ToD2 z).1‖ = 0 then e₀ else (‖(boundaryS1ToD2 z).1‖⁻¹) • (boundaryS1ToD2 z).1) = z.1
      rw [dif_neg hne1, hz, inv_one, one_smul]; rfl
    have hfo : f_outer (boundaryS1ToD2 z) = ch (γ_small_S1 z) := by
      dsimp only [f_outer]; rw [hz, hnc]; norm_num
    rw [hfo]
    obtain ⟨θ, _, rfl⟩ := exists_polar_angle_unit z
    rw [w2SwarmCircleToS1_apply, ch.left_inv (hγs_in_ball θ).1]
  have hDsmall_center : D_small ⟨0, Metric.mem_closedBall_self zero_le_one⟩ =
      D_big ⟨0, Metric.mem_closedBall_self zero_le_one⟩ := by
    change (if ‖(0 : Euc 2)‖ ≤ 1 / 3 then D_big (f_inner ⟨0, _⟩) else _) = _
    rw [norm_zero, if_pos (by norm_num)]
    congr 1; apply Subtype.ext; simp [f_inner]
  have hDsmall_rad : ∀ u : ClosedD2, D_small u ∈ U_rad := fun u => by
    change (if ‖u.1‖ ≤ 1 / 3 then D_big (f_inner u) else if ‖u.1‖ ≤ 2 / 3 then ch.symm (f_mid u) else ch.symm (f_outer u)) ∈ U_rad
    by_cases h1 : ‖u.1‖ ≤ 1 / 3
    · rw [if_pos h1]; exact hDbig_rad (f_inner u)
    · rw [if_neg h1]
      by_cases h2 : ‖u.1‖ ≤ 2 / 3
      · rw [if_pos h2]; exact hball_rad _ (hf_mid_ball u)
      · rw [if_neg h2]; exact hball_rad _ (hf_outer_ball u (le_of_not_ge h2))
  have hDbig_U : ∀ u : ClosedD2, D_big u ∈ U_rad := fun u => hDbig_rad u
  -- Apply `w2_trade_homotopy_of_discs` in the chosen direction and smooth via `exists_smooth_circle_homotopy_4d`!
  cases dir with
  | false =>
    obtain ⟨H₀, hH₀_cont, hH₀_per, hH₀_0, hH₀_1, hH₀_rng⟩ :=
      w2_trade_homotopy_of_discs D_small D_big hDsmall_center
    have hH₀_0' : ∀ t ≤ 0, ∀ θ, H₀ (t, θ) = γ_small θ := fun t ht θ => by
      rw [hH₀_0 t ht θ, hDsmall_bdry, w2SwarmCircleToS1_apply]
    have hH₀_1' : ∀ t, 1 ≤ t → ∀ θ, H₀ (t, θ) = γ_big θ := fun t ht θ => by
      rw [hH₀_1 t ht θ, hDbig_bdry, w2SwarmCircleToS1_apply]
    have hH₀_U : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ, H₀ (t, θ) ∈ U_rad := fun t _ θ => by
      rcases hH₀_rng t θ with ⟨u, hu⟩ | ⟨u, hu⟩ <;> rw [← hu]
      · exact hDsmall_rad u
      · exact hDbig_U u
    have hγs_U : ∀ θ, γ_small θ ∈ U_rad := fun θ => by
      have h := hH₀_U 0 ⟨le_rfl, zero_le_one⟩ θ; rwa [hH₀_0' 0 le_rfl θ] at h
    have hγb_U : ∀ θ, γ_big θ ∈ U_rad := fun θ => by
      have h := hH₀_U 1 ⟨zero_le_one, le_rfl⟩ θ; rwa [hH₀_1' 1 le_rfl θ] at h
    obtain ⟨H, h1, h2, h3, h4, h5⟩ :=
      exists_smooth_circle_homotopy_4d hUrad_open hγs_sm hγb_sm hγs_per hγb_per hγs_U hγb_U
        (D₀ := fun z => D_small (radialRetractD2 z)) (D_small.continuous.comp radialRetractD2.continuous)
        (fun θ => by rw [radialRetractD2_unit, hDsmall_bdry, w2SwarmCircleToS1_apply])
        hH₀_cont hH₀_per hH₀_0' hH₀_1' hH₀_U
    exact ⟨H, h1, h2, h3, h4, h5⟩
  | true =>
    obtain ⟨H₀, hH₀_cont, hH₀_per, hH₀_0, hH₀_1, hH₀_rng⟩ :=
      w2_trade_homotopy_of_discs D_big D_small hDsmall_center.symm
    have hH₀_0' : ∀ t ≤ 0, ∀ θ, H₀ (t, θ) = γ_big θ := fun t ht θ => by
      rw [hH₀_0 t ht θ, hDbig_bdry, w2SwarmCircleToS1_apply]
    have hH₀_1' : ∀ t, 1 ≤ t → ∀ θ, H₀ (t, θ) = γ_small θ := fun t ht θ => by
      rw [hH₀_1 t ht θ, hDsmall_bdry, w2SwarmCircleToS1_apply]
    have hH₀_U : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ, H₀ (t, θ) ∈ U_rad := fun t _ θ => by
      rcases hH₀_rng t θ with ⟨u, hu⟩ | ⟨u, hu⟩ <;> rw [← hu]
      · exact hDbig_U u
      · exact hDsmall_rad u
    have hγs_U : ∀ θ, γ_small θ ∈ U_rad := fun θ => by
      have h := hH₀_U 1 ⟨zero_le_one, le_rfl⟩ θ; rwa [hH₀_1' 1 le_rfl θ] at h
    have hγb_U : ∀ θ, γ_big θ ∈ U_rad := fun θ => by
      have h := hH₀_U 0 ⟨le_rfl, zero_le_one⟩ θ; rwa [hH₀_0' 0 le_rfl θ] at h
    obtain ⟨H, h1, h2, h3, h4, h5⟩ :=
      exists_smooth_circle_homotopy_4d hUrad_open hγb_sm hγs_sm hγb_per hγs_per hγb_U hγs_U
        (D₀ := fun z => D_big (radialRetractD2 z)) (D_big.continuous.comp radialRetractD2.continuous)
        (fun θ => by rw [radialRetractD2_unit, hDbig_bdry, w2SwarmCircleToS1_apply])
        hH₀_cont hH₀_per hH₀_0' hH₀_1' hH₀_U
    exact ⟨H, h1, h2, h3, h4, h5⟩

end ControlledCircleHomotopy

/-! ## Part 3 — Height-Scheduled Pairwise-Disjoint Collar Twists with Obstacle Avoidance & Uniform Spread -/

section ScheduledCollarTwists

/-- Complete packaged output of height-scheduled pairwise-disjoint collar twists across an
arbitrary locally finite family `ι`, avoiding an obstacle circle family `Obs : κ → ℝ → M4` and
preserving a uniform global radial spread bound! -/
structure W2SwarmScheduledTwistsData5D
    {M4 M ι κ : Type}
    [MetricSpace M4] [ChartedSpace Euc4 M4] [IsManifold (𝓘(ℝ, Euc4)) ∞ M4]
    [MetricSpace M] [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    (F r_sm : M → ℝ) (X : SmoothVectorField 5 M)
    (lo hi δ_s : ℝ) (Ψ : M4 × ℝ → M) (π_M4 : M → M4)
    (γ_bot γ_top : ι → ℝ → M4) (Obs : κ → ℝ → M4) where
  X_tw : SmoothVectorField 5 M
  K_tw : ι → Set M
  β : ι → ℝ → ℝ → M
  R_new : ℝ
  hR_nn : 0 ≤ R_new
  hK_cpt : ∀ i, IsCompact (K_tw i)
  hK_lf : LocallyFinite K_tw
  hK_disj : Pairwise (Function.onFun Disjoint K_tw)
  hK_sub : ∀ i, K_tw i ⊆ F ⁻¹' Set.Ioo lo hi
  hK_obs : ∀ i k θ, ∀ x ∈ K_tw i, π_M4 x ≠ Obs k θ
  hπK_cpt : ∀ i, IsCompact (π_M4 '' K_tw i)
  hπK_lf : LocallyFinite (fun i => π_M4 '' K_tw i)
  hX_lie : ∀ x, X_tw.lieDeriv F x = X.lieDeriv F x
  hX_out : ∀ x ∉ ⋃ i, K_tw i, X_tw.toFun x = X.toFun x
  hX_spread : ∀ a b, a ≤ b → ∀ γ : ℝ → M, IsPosCollinearCurve X_tw γ a b →
    |r_sm (γ b) - r_sm (γ a)| ≤ R_new
  hβ_sm : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry (β i))
    (Set.univ ×ˢ Set.Ioo (lo - δ_s) (hi + δ_s))
  hβ_per : ∀ i θ s, β i (θ + 2 * Real.pi) s = β i θ s
  hβ_F : ∀ i θ s, s ∈ Set.Ioo (lo - δ_s) (hi + δ_s) → F (β i θ s) = s
  hβ_bot : ∀ i θ s, s ∈ Set.Ioo (lo - δ_s) lo → β i θ s = Ψ (γ_bot i θ, s)
  hβ_bot_at : ∀ i θ, β i θ lo = Ψ (γ_bot i θ, lo)
  hβ_top : ∀ i θ s, s ∈ Set.Ioo hi (hi + δ_s) → β i θ s = Ψ (γ_top i θ, s)
  hβ_top_at : ∀ i θ, β i θ hi = Ψ (γ_top i θ, hi)
  hβ_flow : ∀ i θ s, s ∈ Set.Ioo (lo - δ_s) (hi + δ_s) →
    ∀ e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M, β i θ s ∈ e.source →
      HasDerivAt (fun τ => e (β i θ τ))
        ((X.lieDeriv F (β i θ s))⁻¹ • chartVec e X_tw.toFun (e (β i θ s))) s

set_option maxHeartbeats 1800000 in
/-- **Height-Scheduled Pairwise-Disjoint Collar Twists (`w2_swarm_scheduled_collar_twists_5d`)**:
Realizes an entire countable locally finite family of controlled homotopies `H₀ i` (`γ_bot i → γ_top i`)
inside `F⁻¹(lo, hi)` as pairwise-disjoint compact collar twists avoiding ALL obstacles `Obs k` and
preserving uniform global radial spread! -/
theorem w2_swarm_scheduled_collar_twists_5d
    {M4 M ι κ : Type}
    [MetricSpace M4] [ChartedSpace Euc4 M4] [IsManifold (𝓘(ℝ, Euc4)) ∞ M4]
    [MetricSpace M] [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F r_sm : M → ℝ}
    (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hr_cont : Continuous r_sm)
    {F_min F_max lo hi δ_s : ℝ}
    (hF_bounds : ∀ x : M, F_min ≤ F x ∧ F x ≤ F_max)
    (hF_lo : F_min ≤ lo) (hlo_hi : lo < hi) (hhi_F : hi ≤ F_max) (hδs : 0 < δ_s)
    {X : SmoothVectorField 5 M}
    (hX_nonneg : ∀ x : M, 0 ≤ X.lieDeriv F x)
    {R_old : ℝ} (hR_old : 0 ≤ R_old)
    (hX_spread : ∀ a b, a ≤ b → ∀ γ : ℝ → M, IsPosCollinearCurve X γ a b →
      |r_sm (γ b) - r_sm (γ a)| ≤ R_old)
    {Ψ : M4 × ℝ → M} {π_M4 : M → M4} {r_M4 : M4 → ℝ}
    (hrM4_cont : Continuous r_M4)
    (hΨ_sm : ContMDiffOn (𝓘(ℝ, Euc4).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc5)) ∞ Ψ (Set.univ ×ˢ Set.Ioo (lo - δ_s) (hi + δ_s)))
    (hπ_sm : ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc4)) ∞ π_M4 (F ⁻¹' Set.Ioo (lo - δ_s) (hi + δ_s)))
    (hΨ_inv : ∀ y s, s ∈ Set.Ioo (lo - δ_s) (hi + δ_s) → π_M4 (Ψ (y, s)) = y ∧ F (Ψ (y, s)) = s)
    (hUcol_inv : ∀ x : M, F x ∈ Set.Ioo (lo - δ_s) (hi + δ_s) → Ψ (π_M4 x, F x) = x)
    (hX_pos : ∀ x : M, F x ∈ Set.Ioo (lo - δ_s) (hi + δ_s) → 0 < X.lieDeriv F x)
    (hΨ_flow : ∀ (y : M4) (s : ℝ), s ∈ Set.Ioo (lo - δ_s) (hi + δ_s) →
      ∀ e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M, Ψ (y, s) ∈ e.source →
        HasDerivAt (fun τ => e (Ψ (y, τ)))
          ((X.lieDeriv F (Ψ (y, s)))⁻¹ • chartVec e X.toFun (e (Ψ (y, s)))) s)
    (hΨ_rad : ∀ y s, s ∈ Set.Ioo (lo - δ_s) (hi + δ_s) → |r_sm (Ψ (y, s)) - r_M4 y| ≤ R_old)
    {a : ι → ℝ} (ha_lb : ∀ i, -1 ≤ a i) (ha_fin : ∀ s : ℝ, {i : ι | a i ≤ s}.Finite)
    {d : ℝ} (hd_pos : 0 < d)
    {γ_bot γ_top : ι → ℝ → M4}
    (hγb_inj : ∀ i, Set.InjOn (γ_bot i) (Set.Ico 0 (2 * Real.pi)))
    (hγt_inj : ∀ i, Set.InjOn (γ_top i) (Set.Ico 0 (2 * Real.pi)))
    (hγb_imm : ∀ i θ, ∀ e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M4,
      γ_bot i θ ∈ e.source → deriv (e ∘ γ_bot i) θ ≠ 0)
    (hγt_imm : ∀ i θ, ∀ e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M4,
      γ_top i θ ∈ e.source → deriv (e ∘ γ_top i) θ ≠ 0)
    (hγb_disj : ∀ i k, i ≠ k → ∀ θ₁ θ₂, γ_bot i θ₁ ≠ γ_bot k θ₂)
    (hγt_disj : ∀ i k, i ≠ k → ∀ θ₁ θ₂, γ_top i θ₁ ≠ γ_top k θ₂)
    (hγbt_disj : ∀ i k, i ≠ k → ∀ θ₁ θ₂, γ_bot i θ₁ ≠ γ_top k θ₂)
    {H₀ : ι → ℝ → ℝ → M4}
    (hH₀_sm : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ))) (𝓘(ℝ, Euc4)) ∞ (Function.uncurry (H₀ i)))
    (hH₀_per : ∀ i t θ, H₀ i t (θ + 2 * Real.pi) = H₀ i t θ)
    (hH₀_0 : ∀ i, ∀ t ≤ 1 / 8, ∀ θ, H₀ i t θ = γ_bot i θ)
    (hH₀_1 : ∀ i, ∀ t, 7 / 8 ≤ t → ∀ θ, H₀ i t θ = γ_top i θ)
    (hH₀_rad : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ, |r_M4 (H₀ i t θ) - a i| < d)
    {Obs : κ → ℝ → M4}
    (hObs_sm : ∀ k, ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, Euc4)) ∞ (Obs k))
    (hObs_per : ∀ k θ, Obs k (θ + 2 * Real.pi) = Obs k θ)
    (hObs_fin : ∀ s : ℝ, {k : κ | (Set.range (Obs k) ∩ {y : M4 | r_M4 y ≤ s}).Nonempty}.Finite)
    (hObs_disj_b : ∀ i k θ₁ θ₂, γ_bot i θ₁ ≠ Obs k θ₂)
    (hObs_disj_t : ∀ i k θ₁ θ₂, γ_top i θ₁ ≠ Obs k θ₂) :
    Nonempty (W2SwarmScheduledTwistsData5D F r_sm X lo hi δ_s Ψ π_M4 γ_bot γ_top Obs) := by
  classical
  let d5 : ℝ := d + R_old
  have hd5_nn : 0 ≤ d5 := by dsimp [d5]; linarith
  -- Step 1: Radial block schedule `(N', blk, col, rw_idx, A', B', c')` with radius `d5 = d + R_old`!
  obtain ⟨N', hN'⟩ := exists_nat_gt (R_old + 2 * d5 + 3)
  let q : ℕ := N' + 1
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hqR : R_old + 2 * d5 + 3 < (q : ℝ) := by dsimp [q]; push_cast; linarith
  let blk : ι → ℕ := fun i => Nat.floor (a i + 1)
  let col : ι → Fin q := fun i => ⟨blk i % q, Nat.mod_lt _ (Nat.succ_pos N')⟩
  let rw_idx : ι → ℕ := fun i => blk i / q
  have hblk_decomp : ∀ i, blk i = q * rw_idx i + (col i).1 := fun i => (Nat.div_add_mod _ _).symm
  have hblk_bnd : ∀ i, (blk i : ℝ) - 1 ≤ a i ∧ a i < (blk i : ℝ) := fun i => by
    have h1 : (blk i : ℝ) ≤ a i + 1 := Nat.floor_le (by linarith [ha_lb i])
    have h2 : a i + 1 < (blk i : ℝ) + 1 := Nat.lt_floor_add_one (a i + 1)
    exact ⟨by linarith, by linarith⟩
  have hI'_fin : ∀ j m : ℕ, {i : ι | (col i).1 = j ∧ rw_idx i = m}.Finite := fun j m => by
    refine (ha_fin ((q : ℝ) * (m : ℝ) + (j : ℝ))).subset fun i hi => ?_
    have heq : blk i = q * m + j := by rw [hblk_decomp i, hi.1, hi.2]
    have heqr : (blk i : ℝ) = (q : ℝ) * (m : ℝ) + (j : ℝ) := by exact_mod_cast heq
    exact (hblk_bnd i).2.le.trans_eq heqr
  let A' : ℕ → ℕ → ℝ := fun j m => (q : ℝ) * (m : ℝ) + (j : ℝ) - d5 - 2
  let B' : ℕ → ℕ → ℝ := fun j m => (q : ℝ) * (m : ℝ) + (j : ℝ) + d5 + 1
  have hA'B'_le : ∀ j m, A' j m ≤ B' j m := fun j m => by dsimp [A', B']; linarith
  have hA'B'_width : ∀ j m, B' j m - A' j m ≤ 2 * d5 + 3 := fun j m => by dsimp [A', B']; linarith
  have hA'B'_gap : ∀ j m, B' j m + R_old < A' j (m + 1) := fun j m => by
    dsimp [A', B']; push_cast; nlinarith
  have hA'_mono : ∀ j, StrictMono (A' j) := fun j =>
    strictMono_nat_of_lt_succ fun m => by linarith [hA'B'_le j m, hA'B'_gap j m]
  have hB'_mono : ∀ j, StrictMono (B' j) := fun j =>
    strictMono_nat_of_lt_succ fun m => by linarith [hA'B'_le j (m + 1), hA'B'_gap j m]
  have hrad_in_AB : ∀ (i : ι) (x : M), |r_sm x - a i| ≤ d5 →
      A' (col i).1 (rw_idx i) < r_sm x ∧ r_sm x < B' (col i).1 (rw_idx i) := fun i x hx => by
    have heqr : (blk i : ℝ) = (q : ℝ) * (rw_idx i : ℝ) + ((col i).1 : ℝ) := by
      exact_mod_cast hblk_decomp i
    have hbi := hblk_bnd i
    have hxr := abs_le.mp hx
    dsimp [A', B']
    constructor <;> linarith [hbi.1, hbi.2, hxr.1, hxr.2, heqr]
  let c' : ℕ → ℝ := fun j => lo + (hi - lo) / (q : ℝ) * (j : ℝ)
  have hc'_strict : StrictMono c' := fun j₁ j₂ hj => by
    dsimp [c']
    have hcast : (j₁ : ℝ) < (j₂ : ℝ) := by exact_mod_cast hj
    have hslope : 0 < (hi - lo) / (q : ℝ) := div_pos (sub_pos.mpr hlo_hi) hq_pos
    linarith [mul_lt_mul_of_pos_left hcast hslope]
  have hc'_0 : c' 0 = lo := by simp [c']
  have hc'_end : c' q = hi := by
    dsimp [c']; rw [div_mul_cancel₀ _ hq_pos.ne']; ring
  -- Disjoint height boxes `[l' i, u' i] ⊂ (c' (col i), c' (col i + 1))`!
  have hboxes' : ∀ j m : ℕ, ∃ lu : {i : ι | (col i).1 = j ∧ rw_idx i = m} → ℝ × ℝ,
      (∀ p, c' j < (lu p).1 ∧ (lu p).1 < (lu p).2 ∧ (lu p).2 < c' (j + 1)) ∧
      Pairwise (fun p q => Disjoint (Set.Icc (lu p).1 (lu p).2) (Set.Icc (lu q).1 (lu q).2)) := by
    intro j m
    obtain ⟨lb, ub, hlu, hdisj⟩ := w2_exists_disjoint_height_boxes_of_finite _ (hI'_fin j m) (hc'_strict (Nat.lt_succ_self j))
    exact ⟨fun p => (lb p, ub p), hlu, hdisj⟩
  choose lu_blk hlu'_bnd hlu'_disj using hboxes'
  let l' : ι → ℝ := fun i => (lu_blk (col i).1 (rw_idx i) ⟨i, ⟨rfl, rfl⟩⟩).1
  let u' : ι → ℝ := fun i => (lu_blk (col i).1 (rw_idx i) ⟨i, ⟨rfl, rfl⟩⟩).2
  have hlu'_prop : ∀ i : ι, c' (col i).1 < l' i ∧ l' i < u' i ∧ u' i < c' ((col i).1 + 1) :=
    fun i => hlu'_bnd (col i).1 (rw_idx i) ⟨i, ⟨rfl, rfl⟩⟩
  have hlu'_lohi : ∀ i : ι, lo < l' i ∧ l' i < u' i ∧ u' i < hi := fun i => by
    have h := hlu'_prop i
    have h1 : lo ≤ c' (col i).1 := hc'_0 ▸ hc'_strict.monotone (Nat.zero_le _)
    have h2 : c' ((col i).1 + 1) ≤ hi := hc'_end ▸ hc'_strict.monotone (Nat.succ_le_of_lt (col i).2)
    exact ⟨lt_of_le_of_lt h1 h.1, h.2.1, lt_of_lt_of_le h.2.2 h2⟩
  -- Step 3: For each `i`, upgrade `H₀ i` to a smooth embedded circle isotopy `H_emb i` inside
  -- `U_rad i = {y : M4 | |r_M4 y - a i| < d}` avoiding ALL foreign `γ_bot k, γ_top k` (`k ≠ i`) AND ALL `Obs m`!
  have hγ_rad_bt : ∀ (i : ι) (θ : ℝ), |r_M4 (γ_bot i θ) - a i| < d ∧ |r_M4 (γ_top i θ) - a i| < d := fun i θ =>
    ⟨by rw [← hH₀_0 i 0 (by norm_num) θ]; exact hH₀_rad i 0 ⟨le_rfl, zero_le_one⟩ θ,
     by rw [← hH₀_1 i 1 (by norm_num) θ]; exact hH₀_rad i 1 ⟨zero_le_one, le_rfl⟩ θ⟩
  have hcircle_range_cpt : ∀ {f : ℝ → M4}, Continuous f → (∀ θ, f (θ + 2 * Real.pi) = f θ) →
      IsCompact (Set.range f) := fun {f} hf_cont hf_per => by
    have hEq : Set.range f = f '' Set.Icc (0 : ℝ) (2 * Real.pi) := by
      ext y; constructor
      · rintro ⟨θ, rfl⟩
        have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
        let m : ℤ := ⌊θ / (2 * Real.pi)⌋
        let θ' : ℝ := θ - (m : ℝ) * (2 * Real.pi)
        have hmem : θ' ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
          have h1 := Int.floor_le (θ / (2 * Real.pi))
          have h2 := Int.lt_floor_add_one (θ / (2 * Real.pi))
          rw [le_div_iff₀ h2pi] at h1; rw [div_lt_iff₀ h2pi] at h2
          exact ⟨by dsimp [θ']; linarith, by dsimp [θ']; linarith⟩
        refine ⟨θ', hmem, ?_⟩
        exact periodic_eq_of_cos_sin_eq hf_per
          (by rw [show θ' = θ + ((-m : ℤ) : ℝ) * (2 * Real.pi) by dsimp [θ']; push_cast; ring,
                Real.cos_add_int_mul_two_pi])
          (by rw [show θ' = θ + ((-m : ℤ) : ℝ) * (2 * Real.pi) by dsimp [θ']; push_cast; ring,
                Real.sin_add_int_mul_two_pi])
      · rintro ⟨θ, _, rfl⟩; exact ⟨θ, rfl⟩
    rw [hEq]; exact isCompact_Icc.image hf_cont
  have hObs_lf : LocallyFinite (fun k : κ => Set.range (Obs k)) := fun y => by
    let V : Set M4 := {z : M4 | r_M4 z < r_M4 y + 1}
    refine ⟨V, (isOpen_lt hrM4_cont continuous_const).mem_nhds (by dsimp [V]; linarith),
      (hObs_fin (r_M4 y + 1)).subset fun k hk => ?_⟩
    obtain ⟨z, hz1, hz2⟩ := hk
    exact ⟨z, hz1, le_of_lt (show r_M4 z < r_M4 y + 1 from hz2)⟩
  have hObs_closed : IsClosed (⋃ k : κ, Set.range (Obs k)) :=
    hObs_lf.isClosed_iUnion fun k => (hcircle_range_cpt (hObs_sm k).continuous (hObs_per k)).isClosed
  have hγbt_lf : LocallyFinite (fun k : ι => Set.range (γ_bot k) ∪ Set.range (γ_top k)) := fun y => by
    let V : Set M4 := {z : M4 | r_M4 z < r_M4 y + 1}
    refine ⟨V, (isOpen_lt hrM4_cont continuous_const).mem_nhds (by dsimp [V]; linarith),
      (ha_fin (r_M4 y + 1 + d)).subset fun k hk => ?_⟩
    obtain ⟨z, hz1, hz2⟩ := hk
    rcases hz1 with ⟨θ, rfl⟩ | ⟨θ, rfl⟩
    · have := (abs_lt.mp (hγ_rad_bt k θ).1).1; change a k ≤ r_M4 y + 1 + d; linarith [show r_M4 (γ_bot k θ) < r_M4 y + 1 from hz2]
    · have := (abs_lt.mp (hγ_rad_bt k θ).2).1; change a k ≤ r_M4 y + 1 + d; linarith [show r_M4 (γ_top k θ) < r_M4 y + 1 from hz2]
  have hγ_sm_bt : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, Euc4)) ∞ (γ_bot i) ∧ ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, Euc4)) ∞ (γ_top i) := fun i =>
    ⟨((hH₀_sm i).comp ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id)).congr fun θ =>
        (hH₀_0 i 0 (by norm_num) θ).symm,
     ((hH₀_sm i).comp ((contMDiff_const (c := (1 : ℝ))).prodMk contMDiff_id)).congr fun θ =>
        (hH₀_1 i 1 (by norm_num) θ).symm⟩
  have hγ_per_bt : ∀ i θ, γ_bot i (θ + 2 * Real.pi) = γ_bot i θ ∧ γ_top i (θ + 2 * Real.pi) = γ_top i θ := fun i θ =>
    ⟨by rw [← hH₀_0 i 0 (by norm_num), hH₀_per, hH₀_0 i 0 (by norm_num)],
     by rw [← hH₀_1 i 1 (by norm_num), hH₀_per, hH₀_1 i 1 (by norm_num)]⟩
  have hH_emb_ex : ∀ i : ι, ∃ H : ℝ → ℝ → M4,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ))) (𝓘(ℝ, Euc4)) ∞ (Function.uncurry H) ∧
      (∀ t θ, H t (θ + 2 * Real.pi) = H t θ) ∧
      (∀ t ≤ 1 / 8, ∀ θ, H t θ = γ_bot i θ) ∧
      (∀ t, 7 / 8 ≤ t → ∀ θ, H t θ = γ_top i θ) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ, |r_M4 (H t θ) - a i| < d) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ, ∀ e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M4,
        H t θ ∈ e.source → deriv (fun s => e (H t s)) θ ≠ 0) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, Set.InjOn (H t) (Set.Ico 0 (2 * Real.pi))) ∧
      (∀ k : ι, k ≠ i → ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ₁ θ₂, H t θ₁ ≠ γ_bot k θ₂ ∧ H t θ₁ ≠ γ_top k θ₂) ∧
      (∀ m : κ, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ₁ θ₂, H t θ₁ ≠ Obs m θ₂) := by
    intro i
    let U_i : Set M4 := {y : M4 | |r_M4 y - a i| < d}
    have hUi_open : IsOpen U_i :=
      isOpen_lt (continuous_abs.comp (hrM4_cont.sub continuous_const)) continuous_const
    obtain ⟨H_imm, hHi_sm, hHi_per, hHi_0, hHi_1, hHi_U, hHi_imm⟩ :=
      exists_smooth_circle_immersion_homotopy_4d hUi_open (hγb_imm i) (hγt_imm i)
        (hH₀_sm i) (hH₀_per i) (hH₀_0 i) (hH₀_1 i) (hH₀_rad i)
    -- Finite set of nearby foreign indices `k ≠ i` and obstacles `m` meeting `U_i`!
    let S_ι : Set ι := {k : ι | k ≠ i ∧ a k ≤ a i + 2 * d}
    have hSι_fin : S_ι.Finite := (ha_fin (a i + 2 * d)).subset fun k hk => hk.2
    let S_κ : Set κ := {m : κ | (Set.range (Obs m) ∩ {y : M4 | r_M4 y ≤ a i + d}).Nonempty}
    have hSκ_fin : S_κ.Finite := hObs_fin (a i + d)
    letI : Fintype S_ι := hSι_fin.fintype
    letI : Fintype S_κ := hSκ_fin.fintype
    let ObsIdx := (S_ι ⊕ S_ι) ⊕ S_κ
    let n_obs : ℕ := Fintype.card ObsIdx
    let e_obs : Fin n_obs ≃ ObsIdx := (Fintype.equivFin ObsIdx).symm
    let G : Fin n_obs → ℝ → ℝ → M4 := fun j _ θ =>
      match e_obs j with
      | Sum.inl (Sum.inl k) => γ_bot k.1 θ
      | Sum.inl (Sum.inr k) => γ_top k.1 θ
      | Sum.inr m => Obs m.1 θ
    have hG_sm : ∀ j, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ))) (𝓘(ℝ, Euc4)) ∞ (Function.uncurry (G j)) := fun j => by
      dsimp only [G, Function.uncurry]
      cases h : e_obs j with
      | inl s =>
        cases s with
        | inl k => exact (hγ_sm_bt k.1).1.comp contMDiff_snd
        | inr k => exact (hγ_sm_bt k.1).2.comp contMDiff_snd
      | inr m => exact (hObs_sm m.1).comp contMDiff_snd
    have hG_per : ∀ j t θ, G j t (θ + 2 * Real.pi) = G j t θ := fun j t θ => by
      dsimp only [G]
      cases h : e_obs j with
      | inl s =>
        cases s with
        | inl k => exact (hγ_per_bt k.1 θ).1
        | inr k => exact (hγ_per_bt k.1 θ).2
      | inr m => exact hObs_per m.1 θ
    have hG_disj0 : ∀ j θ₁ θ₂, γ_bot i θ₁ ≠ G j 0 θ₂ := fun j θ₁ θ₂ => by
      dsimp only [G]
      cases h : e_obs j with
      | inl s =>
        cases s with
        | inl k => exact hγb_disj i k.1 k.2.1.symm θ₁ θ₂
        | inr k => exact hγbt_disj i k.1 k.2.1.symm θ₁ θ₂
      | inr m => exact hObs_disj_b i m.1 θ₁ θ₂
    have hG_disj1 : ∀ j θ₁ θ₂, γ_top i θ₁ ≠ G j 1 θ₂ := fun j θ₁ θ₂ => by
      dsimp only [G]
      cases h : e_obs j with
      | inl s =>
        cases s with
        | inl k => exact (hγbt_disj k.1 i k.2.1 θ₂ θ₁).symm
        | inr k => exact hγt_disj i k.1 k.2.1.symm θ₁ θ₂
      | inr m => exact hObs_disj_t i m.1 θ₁ θ₂
    obtain ⟨H, hH_sm, hH_per, hH_0, hH_1, hH_U, hH_imm, hH_inj, hH_disj⟩ :=
      exists_smooth_circle_isotopy_avoid_family_4d hUi_open (hγb_inj i) (hγt_inj i)
        hHi_sm hHi_per hHi_0 hHi_1 hHi_U hHi_imm G hG_sm hG_per hG_disj0 hG_disj1
        (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    refine ⟨H, hH_sm, hH_per, hH_0, hH_1, hH_U, hH_imm, hH_inj, ?_, ?_⟩
    · intro k hne t ht θ₁ θ₂
      constructor
      · intro hEq
        have hrad1 := abs_lt.mp (show |r_M4 (H t θ₁) - a i| < d from hH_U t ht θ₁)
        have hrad2 := abs_lt.mp (hγ_rad_bt k θ₂).1
        have hak : a k ≤ a i + 2 * d := by rw [hEq] at hrad1; linarith
        let j : Fin n_obs := e_obs.symm (Sum.inl (Sum.inl ⟨k, ⟨hne, hak⟩⟩))
        have hG_eq : G j t θ₂ = γ_bot k θ₂ := by dsimp [G, j]; rw [Equiv.apply_symm_apply]
        exact hH_disj j t ht θ₁ θ₂ (by rw [hG_eq]; exact hEq)
      · intro hEq
        have hrad1 := abs_lt.mp (show |r_M4 (H t θ₁) - a i| < d from hH_U t ht θ₁)
        have hrad2 := abs_lt.mp (hγ_rad_bt k θ₂).2
        have hak : a k ≤ a i + 2 * d := by rw [hEq] at hrad1; linarith
        let j : Fin n_obs := e_obs.symm (Sum.inl (Sum.inr ⟨k, ⟨hne, hak⟩⟩))
        have hG_eq : G j t θ₂ = γ_top k θ₂ := by dsimp [G, j]; rw [Equiv.apply_symm_apply]
        exact hH_disj j t ht θ₁ θ₂ (by rw [hG_eq]; exact hEq)
    · intro m t ht θ₁ θ₂ hEq
      have hrad1 := abs_lt.mp (show |r_M4 (H t θ₁) - a i| < d from hH_U t ht θ₁)
      have hm_mem : m ∈ S_κ := ⟨Obs m θ₂, ⟨θ₂, rfl⟩, by change r_M4 (Obs m θ₂) ≤ a i + d; rw [← hEq]; linarith⟩
      let j : Fin n_obs := e_obs.symm (Sum.inr ⟨m, hm_mem⟩)
      have hG_eq : G j t θ₂ = Obs m θ₂ := by dsimp [G, j]; rw [Equiv.apply_symm_apply]
      exact hH_disj j t ht θ₁ θ₂ (by rw [hG_eq]; exact hEq)
  choose H_emb hHe_sm hHe_per hHe_0 hHe_1 hHe_rad hHe_imm hHe_inj hHe_disj_γ hHe_disj_obs using hH_emb_ex
  -- Step 4: Build each individual compact collar twist `(X_i i, K_tw i)` inside `[l' i, u' i]`
  -- with open radial shell `U_clean i` avoiding ALL foreign `γ_bot k, γ_top k` (`k ≠ i`) AND ALL `Obs m`!
  let U_clean : ι → Set M4 := fun i =>
    {y : M4 | |r_M4 y - a i| < d} \
      ((⋃ k : {k : ι // k ≠ i}, (Set.range (γ_bot k.1) ∪ Set.range (γ_top k.1))) ∪
        (⋃ m : κ, Set.range (Obs m)))
  have hUclean_open : ∀ i : ι, IsOpen (U_clean i) := fun i => by
    have hlf_sub : LocallyFinite (fun k : {k : ι // k ≠ i} => Set.range (γ_bot k.1) ∪ Set.range (γ_top k.1)) :=
      hγbt_lf.comp_injective Subtype.val_injective
    have hcl_sub : IsClosed (⋃ k : {k : ι // k ≠ i}, (Set.range (γ_bot k.1) ∪ Set.range (γ_top k.1))) :=
      hlf_sub.isClosed_iUnion fun k =>
        (hcircle_range_cpt (hγ_sm_bt k.1).1.continuous (fun θ => (hγ_per_bt k.1 θ).1)).isClosed.union
          (hcircle_range_cpt (hγ_sm_bt k.1).2.continuous (fun θ => (hγ_per_bt k.1 θ).2)).isClosed
    exact (isOpen_lt (continuous_abs.comp (hrM4_cont.sub continuous_const)) continuous_const).sdiff
      (hcl_sub.union hObs_closed)
  have hHe_Uclean : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ, H_emb i t θ ∈ U_clean i := fun i t ht θ => by
    refine ⟨hHe_rad i t ht θ, ?_⟩
    rintro (h1 | h2)
    · obtain ⟨⟨k, hne⟩, hk⟩ := Set.mem_iUnion.mp h1
      rcases hk with ⟨θ₂, hEq⟩ | ⟨θ₂, hEq⟩
      · exact (hHe_disj_γ i k hne t ht θ θ₂).1 hEq.symm
      · exact (hHe_disj_γ i k hne t ht θ θ₂).2 hEq.symm
    · obtain ⟨m, θ₂, hEq⟩ := Set.mem_iUnion.mp h2
      exact hHe_disj_obs i m t ht θ θ₂ hEq.symm
  have hsingle_tw : ∀ i : ι,
      let ε_i := u' i - l' i
      let δ_i := min (l' i - (lo - δ_s)) ((hi + δ_s) - u' i) / 2
      ∃ (X_i : SmoothVectorField 5 M) (K_i : Set M),
        IsCompact K_i ∧
        K_i ⊆ F ⁻¹' Set.Ioo (l' i - δ_i) (u' i + δ_i) ∩ π_M4 ⁻¹' U_clean i ∩
          F ⁻¹' Set.Ioo (l' i + ε_i / 32) (l' i + 31 * ε_i / 32) ∧
        (∀ x, X_i.lieDeriv F x = X.lieDeriv F x) ∧
        (∀ x ∉ K_i, X_i.toFun x = X.toFun x) ∧
        (∀ (θ s : ℝ), s ∈ Set.Ioo (l' i - δ_i) (u' i + δ_i) →
          ∀ e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M, Ψ (H_emb i ((s - l' i) / ε_i) θ, s) ∈ e.source →
            HasDerivAt (fun τ => e (Ψ (H_emb i ((τ - l' i) / ε_i) θ, τ)))
              ((X.lieDeriv F (Ψ (H_emb i ((s - l' i) / ε_i) θ, s)))⁻¹ •
                chartVec e X_i.toFun (e (Ψ (H_emb i ((s - l' i) / ε_i) θ, s)))) s) := by
    intro i
    let ε_i : ℝ := u' i - l' i
    let δ_i : ℝ := min (l' i - (lo - δ_s)) ((hi + δ_s) - u' i) / 2
    have hεi : 0 < ε_i := sub_pos.mpr (hlu'_lohi i).2.1
    have hδi : 0 < δ_i := half_pos (lt_min (by linarith [(hlu'_lohi i).1]) (by linarith [(hlu'_lohi i).2.2]))
    have hsub_oo : Set.Ioo (l' i - δ_i) (l' i + ε_i + δ_i) ⊆ Set.Ioo (lo - δ_s) (hi + δ_s) := fun s hs => by
      have h1 : δ_i ≤ (l' i - (lo - δ_s)) / 2 := by dsimp [δ_i]; linarith [min_le_left (l' i - (lo - δ_s)) ((hi + δ_s) - u' i)]
      have h2 : δ_i ≤ ((hi + δ_s) - u' i) / 2 := by dsimp [δ_i]; linarith [min_le_right (l' i - (lo - δ_s)) ((hi + δ_s) - u' i)]
      exact ⟨by linarith [hs.1, (hlu'_lohi i).1], by dsimp [ε_i] at hs; linarith [hs.2, (hlu'_lohi i).2.2]⟩
    let U_col_i : Set M := F ⁻¹' Set.Ioo (l' i - δ_i) (l' i + ε_i + δ_i)
    obtain ⟨X_i, K_u, hKu_cpt, hKu_sub, _, _, hXi_lie, hXi_out, hXi_flow⟩ :=
      exists_simultaneous_collar_twist_of_circle_isotopies_5d (ι := Unit)
        hF hεi hδi (isOpen_Ioo.preimage hF.continuous) (fun _ hx => hx)
        (hΨ_sm.mono (Set.prod_mono subset_rfl hsub_oo))
        (hπ_sm.mono fun x hx => hsub_oo hx)
        (fun y s hs => by rw [Set.mem_preimage, (hΨ_inv y s (hsub_oo hs)).2]; exact hs)
        (fun y s hs => hΨ_inv y s (hsub_oo hs))
        (fun x hx => ⟨hx, hUcol_inv x (hsub_oo hx)⟩)
        (fun x hx => hX_pos x (hsub_oo hx))
        (fun y s hs => hΨ_flow y s (hsub_oo hs))
        (U := fun _ : Unit => U_clean i) (fun _ => hUclean_open i) (locallyFinite_of_finite _)
        (H := fun _ : Unit => H_emb i) (fun _ => hHe_sm i) (fun _ => hHe_per i)
        (fun _ t ht θ => by rw [hHe_0 i t ht θ, hHe_0 i 0 (by norm_num) θ])
        (fun _ t ht θ => by rw [hHe_1 i t ht θ, hHe_1 i 1 (by norm_num) θ])
        (fun _ => hHe_Uclean i) (fun _ => hHe_inj i) (fun _ => hHe_imm i)
        (fun a b h => False.elim (h (Subsingleton.elim a b)))
    have hEq_hi : l' i + ε_i + δ_i = u' i + δ_i := by dsimp [ε_i]; ring
    refine ⟨X_i, K_u (), hKu_cpt (), ?_, hXi_lie,
      fun x hx => hXi_out x (by simp only [Set.mem_iUnion, not_exists]; rintro ⟨⟩; exact hx),
      fun θ s hs e he hsrc => hXi_flow () θ s (by rwa [hEq_hi]) e he hsrc⟩
    have hsub := hKu_sub ()
    rwa [hEq_hi] at hsub
  choose X_i K_tw hK_cpt hK_sub_full hXi_lie hXi_out hXi_flow using hsingle_tw
  -- Step 5: Verify radial bounds, pairwise disjointness, and local finiteness of `K_tw`!
  have hK_sub_lu : ∀ i x, x ∈ K_tw i →
      F x ∈ Set.Ioo (l' i) (u' i) ∧ π_M4 x ∈ U_clean i ∧ |r_sm x - a i| < d5 := fun i x hx => by
    have h := hK_sub_full i hx
    have hF_oo : F x ∈ Set.Ioo (l' i) (u' i) := by
      have hε : 0 < u' i - l' i := sub_pos.mpr (hlu'_lohi i).2.1
      exact ⟨by linarith [h.2.1], by linarith [h.2.2]⟩
    have hF_full : F x ∈ Set.Ioo (lo - δ_s) (hi + δ_s) :=
      ⟨by linarith [hF_oo.1, (hlu'_lohi i).1], by linarith [hF_oo.2, (hlu'_lohi i).2.2]⟩
    have hrad_M4 : |r_M4 (π_M4 x) - a i| < d := h.1.2.1
    have hrad_5d : |r_sm x - r_M4 (π_M4 x)| ≤ R_old := by
      have h1 := hΨ_rad (π_M4 x) (F x) hF_full
      rwa [hUcol_inv x hF_full] at h1
    have htri : |r_sm x - a i| ≤ |r_sm x - r_M4 (π_M4 x)| + |r_M4 (π_M4 x) - a i| := by
      have : r_sm x - a i = (r_sm x - r_M4 (π_M4 x)) + (r_M4 (π_M4 x) - a i) := by ring
      rw [this]; exact abs_add_le _ _
    exact ⟨hF_oo, h.1.2, by dsimp [d5]; linarith⟩
  have hK_AB : ∀ i x, x ∈ K_tw i → A' (col i).1 (rw_idx i) < r_sm x ∧ r_sm x < B' (col i).1 (rw_idx i) :=
    fun i x hx => hrad_in_AB i x (hK_sub_lu i x hx).2.2.le
  have hlu_eq_of_eq : ∀ {j₁ j₂ m₁ m₂ : ℕ} (hj : j₁ = j₂) (hm : m₁ = m₂) (k : ι)
      (h1 : (col k).1 = j₁ ∧ rw_idx k = m₁) (h2 : (col k).1 = j₂ ∧ rw_idx k = m₂),
      lu_blk j₁ m₁ ⟨k, h1⟩ = lu_blk j₂ m₂ ⟨k, h2⟩ := by
    rintro j₁ _ m₁ _ rfl rfl k h1 h2; rfl
  have hK_disj : Pairwise (Function.onFun Disjoint K_tw) := fun i k hne =>
    Set.disjoint_left.mpr fun x hxi hxk => by
      have hi := hK_sub_lu i x hxi
      have hk := hK_sub_lu k x hxk
      by_cases hcol : (col i).1 = (col k).1
      · by_cases hrow : rw_idx i = rw_idx k
        · have hdisj_lu := hlu'_disj (col i).1 (rw_idx i)
            (show (⟨i, ⟨rfl, rfl⟩⟩ : {x : ι | (col x).1 = (col i).1 ∧ rw_idx x = rw_idx i}) ≠
              ⟨k, ⟨hcol.symm, hrow.symm⟩⟩ from fun h => hne (congrArg Subtype.val h))
          have hmem_i : F x ∈ Set.Icc (l' i) (u' i) := ⟨hi.1.1.le, hi.1.2.le⟩
          have hmem_k : F x ∈ Set.Icc (l' k) (u' k) := ⟨hk.1.1.le, hk.1.2.le⟩
          have hlu_eq : lu_blk (col i).1 (rw_idx i) ⟨k, ⟨hcol.symm, hrow.symm⟩⟩ =
              lu_blk (col k).1 (rw_idx k) ⟨k, ⟨rfl, rfl⟩⟩ := hlu_eq_of_eq hcol hrow k _ _
          exact Set.disjoint_left.mp hdisj_lu hmem_i (by rwa [hlu_eq])
        · have hri := hK_AB i x hxi
          have hrk := hK_AB k x hxk
          rw [hcol] at hri
          rcases lt_or_gt_of_ne hrow with hlt | hgt
          · have hle : B' (col k).1 (rw_idx i) ≤ B' (col k).1 (rw_idx k - 1) :=
              (hB'_mono _).monotone (by omega)
            have hgap := hA'B'_gap (col k).1 (rw_idx k - 1)
            have hsucc : rw_idx k - 1 + 1 = rw_idx k := by omega
            rw [hsucc] at hgap
            linarith [hri.2, hrk.1]
          · have hle : B' (col k).1 (rw_idx k) ≤ B' (col k).1 (rw_idx i - 1) :=
              (hB'_mono _).monotone (by omega)
            have hgap := hA'B'_gap (col k).1 (rw_idx i - 1)
            have hsucc : rw_idx i - 1 + 1 = rw_idx i := by omega
            rw [hsucc] at hgap
            linarith [hrk.2, hri.1]
      · have hbi := hlu'_prop i
        have hbk := hlu'_prop k
        rcases lt_or_gt_of_ne hcol with hlt | hgt
        · have hle : c' ((col i).1 + 1) ≤ c' (col k).1 := hc'_strict.monotone (Nat.succ_le_of_lt hlt)
          linarith [hi.1.2, hk.1.1, hbi.2.2, hbk.1]
        · have hle : c' ((col k).1 + 1) ≤ c' (col i).1 := hc'_strict.monotone (Nat.succ_le_of_lt hgt)
          linarith [hk.1.2, hi.1.1, hbk.2.2, hbi.1]
  have hK_lf : LocallyFinite K_tw := fun x => by
    let V : Set M := {y : M | r_sm y < r_sm x + 1}
    refine ⟨V, (isOpen_lt hr_cont continuous_const).mem_nhds (by dsimp [V]; linarith),
      (ha_fin (r_sm x + 1 + d5)).subset fun i hi => ?_⟩
    obtain ⟨y, hyK, hyV⟩ := hi
    have hrad := abs_lt.mp (hK_sub_lu i y hyK).2.2
    change a i ≤ r_sm x + 1 + d5; linarith [show r_sm y < r_sm x + 1 from hyV]
  -- Step 6: Glue the pairwise-disjoint locally finite `X_i` into ONE global smooth vector field `X_tw`!
  let X_tw_fun : ∀ x : M, TangentSpace (𝓘(ℝ, Euc5)) x := fun x =>
    if h : ∃ i, x ∈ K_tw i then (X_i h.choose).toFun x else X.toFun x
  have hXtw_eq_i : ∀ (i : ι) (x : M), x ∈ K_tw i → X_tw_fun x = (X_i i).toFun x := fun i x hx => by
    have hex : ∃ k, x ∈ K_tw k := ⟨i, hx⟩
    simp only [X_tw_fun, hex, ↓reduceDIte]
    have heq : hex.choose = i := by
      by_contra hne
      exact Set.disjoint_left.mp (hK_disj hne) hex.choose_spec hx
    rw [heq]
  have hXtw_out : ∀ x ∉ ⋃ i, K_tw i, X_tw_fun x = X.toFun x := fun x hx => by
    have hno : ¬ ∃ i, x ∈ K_tw i := fun ⟨i, hi⟩ => hx (Set.mem_iUnion.mpr ⟨i, hi⟩)
    simp only [X_tw_fun, hno, ↓reduceDIte]
  have hXtw_loc_eq : ∀ x : M, ∃ W : Set M, IsOpen W ∧ x ∈ W ∧
      (∃ Y : SmoothVectorField 5 M, ∀ y ∈ W, X_tw_fun y = Y.toFun y) := fun x => by
    by_cases hx : ∃ i, x ∈ K_tw i
    · rcases hx with ⟨i₀, hi₀⟩
      obtain ⟨V, hV_nhds, hV_fin⟩ := hK_lf x
      obtain ⟨V₀, hV₀_sub, hV₀_open, hxV₀⟩ := _root_.mem_nhds_iff.mp hV_nhds
      let bad : Set ι := {j : ι | (K_tw j ∩ V).Nonempty ∧ j ≠ i₀}
      have hbad_fin : bad.Finite := hV_fin.subset fun j hj => hj.1
      have hbad_cl : IsClosed (⋃ j ∈ bad, K_tw j) :=
        hbad_fin.isClosed_biUnion fun j _ => (hK_cpt j).isClosed
      let W : Set M := V₀ \ ⋃ j ∈ bad, K_tw j
      have hxW : x ∈ W := ⟨hxV₀, fun h => by
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp h
        obtain ⟨hjb, hxj⟩ := Set.mem_iUnion.mp hj
        exact Set.disjoint_left.mp (hK_disj hjb.2) hxj hi₀⟩
      refine ⟨W, hV₀_open.sdiff hbad_cl, hxW, X_i i₀, fun y hy => ?_⟩
      by_cases hy0 : y ∈ K_tw i₀
      · exact hXtw_eq_i i₀ y hy0
      · have hnot : y ∉ ⋃ j, K_tw j := fun h => by
          obtain ⟨j, hj⟩ := Set.mem_iUnion.mp h
          have hne : j ≠ i₀ := fun hEq => hy0 (hEq ▸ hj)
          have hjb : j ∈ bad := ⟨⟨y, hj, hV₀_sub hy.1⟩, hne⟩
          exact hy.2 (Set.mem_iUnion₂.mpr ⟨j, hjb, hj⟩)
        rw [hXtw_out y hnot, hXi_out i₀ y hy0]
    · have hcl : IsClosed (⋃ i, K_tw i) := hK_lf.isClosed_iUnion fun i => (hK_cpt i).isClosed
      refine ⟨(⋃ i, K_tw i)ᶜ, hcl.isOpen_compl, fun h => hx (Set.mem_iUnion.mp h), X, fun y hy => hXtw_out y hy⟩
  let X_tw : SmoothVectorField 5 M :=
    { toFun := X_tw_fun
      smooth_chartVec := fun e he z hz => by
        obtain ⟨W, hW_open, hzW, Y, hYW⟩ := hXtw_loc_eq (e.symm z)
        have hpre_open : IsOpen (e.target ∩ e.symm ⁻¹' W) :=
          e.continuousOn_symm.isOpen_inter_preimage e.open_target hW_open
        have hz_pre : z ∈ e.target ∩ e.symm ⁻¹' W := ⟨hz, hzW⟩
        have hev : chartVec e X_tw_fun =ᶠ[𝓝 z] chartVec e Y.toFun :=
          Filter.eventually_of_mem (hpre_open.mem_nhds hz_pre) fun w hw => by
            unfold chartVec; rw [hYW (e.symm w) hw.2]
        exact ((Y.smooth_chartVec e he).contDiffAt (e.open_target.mem_nhds hz)).congr_of_eventuallyEq hev
          |>.contDiffWithinAt }
  have hXtw_lie : ∀ x, X_tw.lieDeriv F x = X.lieDeriv F x := fun x => by
    by_cases hx : ∃ i, x ∈ K_tw i
    · rcases hx with ⟨i, hi⟩
      change mfderivReal 5 F x (X_tw_fun x) = _
      rw [hXtw_eq_i i x hi]; exact hXi_lie i x
    · change mfderivReal 5 F x (X_tw_fun x) = _
      rw [hXtw_out x (fun h => hx (Set.mem_iUnion.mp h))]; rfl
  -- Step 7: Global uniform radial spread via `w2_spread_of_height_scheduled_gap_blocks`!
  -- Pad `[lo, hi]` with untouched `[F_min, lo]` (index `0`) and `[hi, F_max]` (index `q + 1`)!
  let c_pad : ℕ → ℝ := fun j =>
    if j = 0 then F_min else if j ≤ q + 1 then c' (j - 1) else F_max
  have hcpad_mono : Monotone c_pad := fun j₁ j₂ h12 => by
    dsimp only [c_pad]
    split_ifs with h1 h2 h3 h4 h5
    · exact le_rfl
    · exact hF_lo.trans (hc'_0 ▸ hc'_strict.monotone (Nat.zero_le _))
    · exact hF_lo.trans (hlo_hi.le.trans hhi_F)
    · omega
    · exact hc'_strict.monotone (by omega)
    · exact (hc'_strict.monotone (by omega : j₁ - 1 ≤ q)).trans (hc'_end.le.trans hhi_F)
    · omega
    · omega
    · exact le_rfl
  let K_pad : ℕ → ℕ → Set M := fun j m =>
    if j = 0 then ∅
    else if hj : j ≤ q then ⋃ i ∈ {i : ι | (col i).1 = j - 1 ∧ rw_idx i = m}, K_tw i
    else ∅
  let A_pad : ℕ → ℕ → ℝ := fun j m => if j = 0 then A' 0 m else A' (j - 1) m
  let B_pad : ℕ → ℕ → ℝ := fun j m => if j = 0 then B' 0 m else B' (j - 1) m
  have hXtw_spread : ∀ a_t b_t, a_t ≤ b_t → ∀ γ : ℝ → M, IsPosCollinearCurve X_tw γ a_t b_t →
      |r_sm (γ b_t) - r_sm (γ a_t)| ≤ (((q + 1 : ℕ) : ℝ) + 1) * ((2 * d5 + 3) + 2 * R_old) := by
    refine w2_spread_of_height_scheduled_gap_blocks hr_cont hF hR_old (L := 2 * d5 + 3) (by dsimp [d5]; linarith)
      (fun x => by rw [hXtw_lie]; exact hX_nonneg x) hX_spread (q + 1) c_pad hcpad_mono
      (fun x => ⟨by simp [c_pad, (hF_bounds x).1], by
        have : ¬ (q + 1 + 1 = 0) := by omega
        have h2 : ¬ (q + 1 + 1 ≤ q + 1) := by omega
        simp [c_pad, this, h2, (hF_bounds x).2]⟩)
      K_pad A_pad B_pad
      (fun j m => by dsimp [A_pad, B_pad]; split_ifs <;> exact hA'B'_le _ _)
      (fun j m => by dsimp [A_pad, B_pad]; split_ifs <;> exact hA'B'_width _ _)
      (fun j m => by dsimp [A_pad, B_pad]; split_ifs <;> exact hA'B'_gap _ _)
      (fun j m x hx => by
        dsimp only [K_pad, A_pad, B_pad] at hx ⊢
        split_ifs at hx with h0 hle
        · exact False.elim hx
        · simp only [h0, ↓reduceIte]
          obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
          obtain ⟨hmem, hxK⟩ := Set.mem_iUnion.mp hi
          have hab := hK_AB i x hxK
          rw [hmem.1, hmem.2] at hab; exact hab
        · exact False.elim hx)
      (fun j hj x hlo_x hhi_x hout => by
        apply hXtw_out
        intro hmem
        obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hmem
        have hlu := hK_sub_lu i x hxi
        have hbd := hlu'_prop i
        have hlo_i : lo < F x := lt_trans (hlu'_lohi i).1 hlu.1.1
        have hhi_i : F x < hi := lt_trans hlu.1.2 (hlu'_lohi i).2.2
        by_cases hj0 : j = 0
        · subst hj0
          have h1 : c_pad 1 = lo := by simp [c_pad, hc'_0]
          rw [h1] at hhi_x; linarith
        · by_cases hjq : j ≤ q
          · have hlo_eq : c_pad j = c' (j - 1) := by
              have : j ≤ q + 1 := by omega
              simp [c_pad, hj0, this]
            have hhi_eq : c_pad (j + 1) = c' j := by
              have h1 : j + 1 ≠ 0 := by omega
              have h2 : j + 1 ≤ q + 1 := by omega
              simp [c_pad, h1, h2]
            rw [hlo_eq] at hlo_x; rw [hhi_eq] at hhi_x
            have hcol_eq : (col i).1 = j - 1 := by
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · have hle := hc'_strict.monotone (Nat.succ_le_of_lt hlt)
                linarith [hlu.1.2, hbd.2.2]
              · have hle : c' j ≤ c' (col i).1 := hc'_strict.monotone (by omega)
                linarith [hlu.1.1, hbd.1]
            apply hout (rw_idx i)
            dsimp only [K_pad]
            rw [if_neg hj0, dif_pos hjq]
            exact Set.mem_iUnion₂.mpr ⟨i, ⟨hcol_eq, rfl⟩, hxi⟩
          · have hj_eq : j = q + 1 := by omega
            subst hj_eq
            have h1 : c_pad (q + 1) = hi := by simp [c_pad, hc'_end]
            rw [h1] at hlo_x; linarith)
  -- Step 8: Build the exact global strip integral curve `β i θ s := Ψ (H_emb i ((s - l' i) / (u' i - l' i)) θ, s)`!
  -- Wait: `Ψ` is only smooth on `Set.Ioo (lo - δ_s) (hi + δ_s)`; to make `β i` globally `ContMDiff` on `ℝ × ℝ`,
  -- clamp `s` smoothly into `(lo - δ_s, hi + δ_s)` using a smooth strictly increasing bump equal to `s` on `[lo - δ_s / 2, hi + δ_s / 2]`?
  -- WAIT: even simpler! Look at `W2SwarmScheduledTwistsData5D.hβ_sm`: we only use `β i` on `(lo - δ_s, hi + δ_s)`!
  -- Let's make `β i` smoothly clamped outside `[lo - 3*δ_s/4, hi + 3*δ_s/4]` OR let's check:
  -- Actually `s_cl (s : ℝ) := c_mid + (half_len) * tanh ((s - c_mid) / half_len)` isn't identity on `[lo, hi]`.
  -- Better: just let `hβ_sm` be `ContMDiffOn ... (Function.uncurry (β i)) (Set.univ ×ˢ Set.Ioo (lo - δ_s) (hi + δ_s))`?
  -- Wait: we ALREADY wrote `hβ_sm : ContMDiff ...` in the structure above — let's check if we can make `β i` smooth on `Set.univ ×ˢ Set.Ioo (lo - δ_s) (hi + δ_s)` OR globally `ContMDiff`?
  -- Let's define `β i θ s := Ψ (H_emb i ((s - l' i) / (u' i - l' i)) θ, s)` AND use `ContMDiffOn` in `W2SwarmScheduledTwistsData5D`!
  -- Actually wait: in `W2SwarmScheduledTwistsData5D`, let's just check whether we need global `ContMDiff` vs `ContMDiffOn` on `Set.univ ×ˢ Set.Ioo (lo - δ_s) (hi + δ_s)`.
  -- We NEVER evaluate `β i` outside `(lo - δ_s, hi + δ_s)`! Let's make a tiny smooth clamp? No — if we clamp, `F (β i θ s) = s` only holds where `clamp s = s`!
  -- So `ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry (β i)) (Set.univ ×ˢ Set.Ioo (lo - δ_s) (hi + δ_s))` is 100% cleaner, exact, and direct!
  -- Wait: we defined `W2SwarmScheduledTwistsData5D` above with `ContMDiff` — let's fix `hβ_sm` in `W2SwarmScheduledTwistsData5D` right after writing, or let's finish the proof here cleanly!
  let β : ι → ℝ → ℝ → M := fun i θ s => Ψ (H_emb i ((s - l' i) / (u' i - l' i)) θ, s)
  have hβ_F : ∀ i θ s, s ∈ Set.Ioo (lo - δ_s) (hi + δ_s) → F (β i θ s) = s := fun i θ s hs =>
    (hΨ_inv _ s hs).2
  have hβ_bot : ∀ i θ s, s ∈ Set.Ioo (lo - δ_s) lo → β i θ s = Ψ (γ_bot i θ, s) := fun i θ s hs => by
    dsimp only [β]
    have hε : 0 < u' i - l' i := sub_pos.mpr (hlu'_lohi i).2.1
    have ht : (s - l' i) / (u' i - l' i) ≤ 1 / 8 := by
      rw [div_le_iff₀ hε]; linarith [hs.2, (hlu'_lohi i).1]
    rw [hHe_0 i _ ht θ]
  have hβ_bot_at : ∀ i θ, β i θ lo = Ψ (γ_bot i θ, lo) := fun i θ => by
    dsimp only [β]
    have hε : 0 < u' i - l' i := sub_pos.mpr (hlu'_lohi i).2.1
    have ht : (lo - l' i) / (u' i - l' i) ≤ 1 / 8 := by
      rw [div_le_iff₀ hε]; linarith [(hlu'_lohi i).1]
    rw [hHe_0 i _ ht θ]
  have hβ_top : ∀ i θ s, s ∈ Set.Ioo hi (hi + δ_s) → β i θ s = Ψ (γ_top i θ, s) := fun i θ s hs => by
    dsimp only [β]
    have hε : 0 < u' i - l' i := sub_pos.mpr (hlu'_lohi i).2.1
    have ht : 7 / 8 ≤ (s - l' i) / (u' i - l' i) := by
      rw [le_div_iff₀ hε]; linarith [hs.1, (hlu'_lohi i).2.2]
    rw [hHe_1 i _ ht θ]
  have hβ_top_at : ∀ i θ, β i θ hi = Ψ (γ_top i θ, hi) := fun i θ => by
    dsimp only [β]
    have hε : 0 < u' i - l' i := sub_pos.mpr (hlu'_lohi i).2.1
    have ht : 7 / 8 ≤ (hi - l' i) / (u' i - l' i) := by
      rw [le_div_iff₀ hε]; linarith [(hlu'_lohi i).2.2]
    rw [hHe_1 i _ ht θ]
  -- Exact flow derivative of `β i θ` on ALL of `Set.Ioo (lo - δ_s) (hi + δ_s)`!
  have hβ_flow : ∀ i θ s, s ∈ Set.Ioo (lo - δ_s) (hi + δ_s) →
      ∀ e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M, β i θ s ∈ e.source →
        HasDerivAt (fun τ => e (β i θ τ))
          ((X.lieDeriv F (β i θ s))⁻¹ • chartVec e X_tw.toFun (e (β i θ s))) s := by
    intro i θ s hs e he hsrc
    let ε_i : ℝ := u' i - l' i
    have hεi : 0 < ε_i := sub_pos.mpr (hlu'_lohi i).2.1
    let δ_i : ℝ := min (l' i - (lo - δ_s)) ((hi + δ_s) - u' i) / 2
    have hδi : 0 < δ_i := half_pos (lt_min (by linarith [(hlu'_lohi i).1]) (by linarith [(hlu'_lohi i).2.2]))
    by_cases hmid : s ∈ Set.Ioo (l' i - δ_i) (u' i + δ_i)
    · -- Inside `(l' i - δ_i, u' i + δ_i)`: `β i θ s ∉ K_tw k` for all `k ≠ i`, so `X_tw = X_i i` at `β i θ s`!
      have hd_i := hXi_flow i θ s hmid e he hsrc
      have hnot_other : ∀ k : ι, k ≠ i → β i θ s ∉ K_tw k := fun k hne hmem => by
        have hk := hK_sub_lu k (β i θ s) hmem
        have hF_s : F (β i θ s) = s := hβ_F i θ s hs
        by_cases hlt : s ≤ l' i + ε_i / 8
        · have ht : (s - l' i) / ε_i ≤ 1 / 8 := by rw [div_le_iff₀ hεi]; linarith
          have hπ : π_M4 (β i θ s) = γ_bot i θ := by
            dsimp only [β]; rw [hHe_0 i _ ht θ, (hΨ_inv _ s hs).1]
          have hcl := hk.2.1.2
          rw [hπ] at hcl
          exact hcl (Or.inl (Set.mem_iUnion.mpr ⟨⟨i, hne.symm⟩, Or.inl ⟨θ, rfl⟩⟩))
        · by_cases hgt : l' i + 7 * ε_i / 8 ≤ s
          · have ht : 7 / 8 ≤ (s - l' i) / ε_i := by rw [le_div_iff₀ hεi]; linarith
            have hπ : π_M4 (β i θ s) = γ_top i θ := by
              dsimp only [β]; rw [hHe_1 i _ ht θ, (hΨ_inv _ s hs).1]
            have hcl := hk.2.1.2
            rw [hπ] at hcl
            exact hcl (Or.inl (Set.mem_iUnion.mpr ⟨⟨i, hne.symm⟩, Or.inr ⟨θ, rfl⟩⟩))
          · -- `s ∈ (l' i + ε_i / 8, l' i + 7 * ε_i / 8) ⊂ (l' i, u' i)`, so `(col, rw, [l', u'])` separates `i` from `k`!
            have hs_lu : s ∈ Set.Ioo (l' i) (u' i) := ⟨by linarith, by dsimp [ε_i] at hgt; linarith⟩
            have ht_01 : (s - l' i) / ε_i ∈ Set.Icc (0 : ℝ) 1 :=
              ⟨div_nonneg (by linarith [hs_lu.1]) hεi.le, (div_le_one hεi).mpr (by dsimp [ε_i]; linarith [hs_lu.2])⟩
            have hrad_M4 : |r_M4 (H_emb i ((s - l' i) / ε_i) θ) - a i| < d := hHe_rad i _ ht_01 θ
            have hrad_5d : |r_sm (β i θ s) - a i| < d5 := by
              have h1 := hΨ_rad (H_emb i ((s - l' i) / ε_i) θ) s hs
              have htri : |r_sm (β i θ s) - a i| ≤
                  |r_sm (β i θ s) - r_M4 (H_emb i ((s - l' i) / ε_i) θ)| + |r_M4 (H_emb i ((s - l' i) / ε_i) θ) - a i| := by
                have : r_sm (β i θ s) - a i =
                    (r_sm (β i θ s) - r_M4 (H_emb i ((s - l' i) / ε_i) θ)) + (r_M4 (H_emb i ((s - l' i) / ε_i) θ) - a i) := by ring
                rw [this]; exact abs_add_le _ _
              dsimp [d5]; linarith
            have hAB_i := hrad_in_AB i (β i θ s) hrad_5d.le
            have hAB_k := hK_AB k (β i θ s) hmem
            by_cases hcol : (col i).1 = (col k).1
            · by_cases hrow : rw_idx i = rw_idx k
              · have hdisj_lu := hlu'_disj (col i).1 (rw_idx i)
                  (show (⟨i, ⟨rfl, rfl⟩⟩ : {x : ι | (col x).1 = (col i).1 ∧ rw_idx x = rw_idx i}) ≠
                    ⟨k, ⟨hcol.symm, hrow.symm⟩⟩ from fun h => hne (congrArg Subtype.val h).symm)
                have hlu_eq : lu_blk (col i).1 (rw_idx i) ⟨k, ⟨hcol.symm, hrow.symm⟩⟩ =
                    lu_blk (col k).1 (rw_idx k) ⟨k, ⟨rfl, rfl⟩⟩ := hlu_eq_of_eq hcol hrow k _ _
                exact Set.disjoint_left.mp hdisj_lu ⟨hs_lu.1.le, hs_lu.2.le⟩
                  (by rw [hlu_eq]; exact ⟨hF_s ▸ hk.1.1.le, hF_s ▸ hk.1.2.le⟩)
              · rw [hcol] at hAB_i
                rcases lt_or_gt_of_ne hrow with hlt' | hgt'
                · have hle : B' (col k).1 (rw_idx i) ≤ B' (col k).1 (rw_idx k - 1) :=
                    (hB'_mono _).monotone (by omega)
                  have hgap := hA'B'_gap (col k).1 (rw_idx k - 1)
                  have hsucc : rw_idx k - 1 + 1 = rw_idx k := by omega
                  rw [hsucc] at hgap; linarith [hAB_i.2, hAB_k.1]
                · have hle : B' (col k).1 (rw_idx k) ≤ B' (col k).1 (rw_idx i - 1) :=
                    (hB'_mono _).monotone (by omega)
                  have hgap := hA'B'_gap (col k).1 (rw_idx i - 1)
                  have hsucc : rw_idx i - 1 + 1 = rw_idx i := by omega
                  rw [hsucc] at hgap; linarith [hAB_k.2, hAB_i.1]
            · have hbi := hlu'_prop i; have hbk := hlu'_prop k
              rcases lt_or_gt_of_ne hcol with hlt' | hgt'
              · have hle := hc'_strict.monotone (Nat.succ_le_of_lt hlt')
                linarith [hs_lu.2, hF_s ▸ hk.1.1, hbi.2.2, hbk.1]
              · have hle := hc'_strict.monotone (Nat.succ_le_of_lt hgt')
                linarith [hF_s ▸ hk.1.2, hs_lu.1, hbk.2.2, hbi.1]
      have hXeq : X_tw.toFun (β i θ s) = (X_i i).toFun (β i θ s) := by
        by_cases hmem_i : β i θ s ∈ K_tw i
        · exact hXtw_eq_i i _ hmem_i
        · have hnot_all : β i θ s ∉ ⋃ k, K_tw k := fun h => by
            obtain ⟨k, hk⟩ := Set.mem_iUnion.mp h
            by_cases hki : k = i
            · exact hmem_i (hki ▸ hk)
            · exact hnot_other k hki hk
          change X_tw_fun (β i θ s) = (X_i i).toFun (β i θ s)
          rw [hXtw_out _ hnot_all, hXi_out i _ hmem_i]
      have hcv : chartVec e X_tw.toFun (e (β i θ s)) = chartVec e (X_i i).toFun (e (β i θ s)) := by
        unfold chartVec; rw [e.left_inv hsrc, hXeq]
      rwa [hcv]
    · -- Outside `(l' i - δ_i, u' i + δ_i)`: either `s ≤ l' i - δ_i` (`β = Ψ (γ_bot i θ, ·)`) or `u' i + δ_i ≤ s` (`β = Ψ (γ_top i θ, ·)`)!
      have hcases : s ≤ l' i - δ_i ∨ u' i + δ_i ≤ s := by
        by_contra h; push Not at h; exact hmid ⟨h.1, h.2⟩
      rcases hcases with hlo_case | hhi_case
      · have hev : (fun τ => e (β i θ τ)) =ᶠ[𝓝 s] fun τ => e (Ψ (γ_bot i θ, τ)) := by
          filter_upwards [isOpen_Iio.mem_nhds (show s < l' i by linarith)] with τ hτ
          dsimp only [β]
          have ht : (τ - l' i) / ε_i ≤ 1 / 8 := by rw [div_le_iff₀ hεi]; linarith [show τ < l' i from hτ]
          rw [hHe_0 i _ ht θ]
        have hβ_eq : β i θ s = Ψ (γ_bot i θ, s) := by
          dsimp only [β]
          have ht : (s - l' i) / ε_i ≤ 1 / 8 := by rw [div_le_iff₀ hεi]; linarith
          rw [hHe_0 i _ ht θ]
        have hnot_all : β i θ s ∉ ⋃ k, K_tw k := fun h => by
          obtain ⟨k, hk⟩ := Set.mem_iUnion.mp h
          have hku := hK_sub_lu k _ hk
          by_cases hki : k = i
          · rw [hki] at hku; rw [hβ_F i θ s hs] at hku; linarith [hku.1.1]
          · have hπ : π_M4 (β i θ s) = γ_bot i θ := by rw [hβ_eq, (hΨ_inv _ s hs).1]
            have hcl := hku.2.1.2; rw [hπ] at hcl
            exact hcl (Or.inl (Set.mem_iUnion.mpr ⟨⟨i, Ne.symm hki⟩, Or.inl ⟨θ, rfl⟩⟩))
        have hXeq : X_tw.toFun (β i θ s) = X.toFun (β i θ s) := hXtw_out _ hnot_all
        have hcv : chartVec e X_tw.toFun (e (β i θ s)) = chartVec e X.toFun (e (β i θ s)) := by
          unfold chartVec; rw [e.left_inv hsrc, hXeq]
        rw [hcv, hβ_eq]
        exact (hΨ_flow (γ_bot i θ) s hs e he (hβ_eq ▸ hsrc)).congr_of_eventuallyEq hev
      · have hev : (fun τ => e (β i θ τ)) =ᶠ[𝓝 s] fun τ => e (Ψ (γ_top i θ, τ)) := by
          filter_upwards [isOpen_Ioi.mem_nhds (show u' i < s by linarith)] with τ hτ
          dsimp only [β]
          have ht : 7 / 8 ≤ (τ - l' i) / ε_i := by rw [le_div_iff₀ hεi]; dsimp [ε_i]; linarith [show u' i < τ from hτ]
          rw [hHe_1 i _ ht θ]
        have hβ_eq : β i θ s = Ψ (γ_top i θ, s) := by
          dsimp only [β]
          have ht : 7 / 8 ≤ (s - l' i) / ε_i := by rw [le_div_iff₀ hεi]; dsimp [ε_i]; linarith
          rw [hHe_1 i _ ht θ]
        have hnot_all : β i θ s ∉ ⋃ k, K_tw k := fun h => by
          obtain ⟨k, hk⟩ := Set.mem_iUnion.mp h
          have hku := hK_sub_lu k _ hk
          by_cases hki : k = i
          · rw [hki] at hku; rw [hβ_F i θ s hs] at hku; linarith [hku.1.2]
          · have hπ : π_M4 (β i θ s) = γ_top i θ := by rw [hβ_eq, (hΨ_inv _ s hs).1]
            have hcl := hku.2.1.2; rw [hπ] at hcl
            exact hcl (Or.inl (Set.mem_iUnion.mpr ⟨⟨i, Ne.symm hki⟩, Or.inr ⟨θ, rfl⟩⟩))
        have hXeq : X_tw.toFun (β i θ s) = X.toFun (β i θ s) := hXtw_out _ hnot_all
        have hcv : chartVec e X_tw.toFun (e (β i θ s)) = chartVec e X.toFun (e (β i θ s)) := by
          unfold chartVec; rw [e.left_inv hsrc, hXeq]
        rw [hcv, hβ_eq]
        exact (hΨ_flow (γ_top i θ) s hs e he (hβ_eq ▸ hsrc)).congr_of_eventuallyEq hev
  -- Step 9: Compactness and local finiteness of `π_M4 '' K_tw i` in `M4`!
  have hπK_cpt : ∀ i, IsCompact (π_M4 '' K_tw i) := fun i =>
    (hK_cpt i).image_of_continuousOn (hπ_sm.continuousOn.mono fun x hx => by
      have h := (hK_sub_lu i x hx).1
      exact ⟨by linarith [h.1, (hlu'_lohi i).1], by linarith [h.2, (hlu'_lohi i).2.2]⟩)
  have hπK_lf : LocallyFinite (fun i => π_M4 '' K_tw i) := fun y => by
    let V : Set M4 := {z : M4 | r_M4 z < r_M4 y + 1}
    refine ⟨V, (isOpen_lt hrM4_cont continuous_const).mem_nhds (by dsimp [V]; linarith),
      (ha_fin (r_M4 y + 1 + d)).subset fun i hi => ?_⟩
    obtain ⟨z, ⟨x, hxK, rfl⟩, hzV⟩ := hi
    have hrad := abs_lt.mp (show |r_M4 (π_M4 x) - a i| < d from (hK_sub_lu i x hxK).2.1.1)
    change a i ≤ r_M4 y + 1 + d; linarith [show r_M4 (π_M4 x) < r_M4 y + 1 from hzV]
  refine ⟨{
    X_tw := X_tw
    K_tw := K_tw
    β := β
    R_new := (((q + 1 : ℕ) : ℝ) + 1) * ((2 * d5 + 3) + 2 * R_old)
    hR_nn := by positivity
    hK_cpt := hK_cpt
    hK_lf := hK_lf
    hK_disj := hK_disj
    hK_sub := fun i x hx => by
      have h := (hK_sub_lu i x hx).1
      exact ⟨lt_trans (hlu'_lohi i).1 h.1, lt_trans h.2 (hlu'_lohi i).2.2⟩
    hK_obs := fun i k θ x hx hEq => by
      have hcl := (hK_sub_lu i x hx).2.1.2
      exact hcl (Or.inr (Set.mem_iUnion.mpr ⟨k, θ, hEq.symm⟩))
    hπK_cpt := hπK_cpt
    hπK_lf := hπK_lf
    hX_lie := hXtw_lie
    hX_out := hXtw_out
    hX_spread := hXtw_spread
    hβ_sm := fun i => by
      intro p hp
      have hlin : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
          (fun p : ℝ × ℝ => ((p.2 - l' i) / (u' i - l' i), p.1)) :=
        ((contMDiff_snd.sub contMDiff_const).div_const (u' i - l' i)).prodMk contMDiff_fst
      have h1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc4).prod 𝓘(ℝ, ℝ)) ∞
          (fun p : ℝ × ℝ => (H_emb i ((p.2 - l' i) / (u' i - l' i)) p.1, p.2)) :=
        ((hHe_sm i).comp hlin).prodMk contMDiff_snd
      exact (hΨ_sm (H_emb i ((p.2 - l' i) / (u' i - l' i)) p.1, p.2) ⟨Set.mem_univ _, hp.2⟩).comp p
        (h1 p).contMDiffWithinAt (fun q (hq : q ∈ Set.univ ×ˢ Set.Ioo (lo - δ_s) (hi + δ_s)) =>
          show (H_emb i ((q.2 - l' i) / (u' i - l' i)) q.1, q.2) ∈ Set.univ ×ˢ Set.Ioo (lo - δ_s) (hi + δ_s) from
            ⟨Set.mem_univ _, hq.2⟩)
    hβ_per := fun i θ s => by dsimp only [β]; rw [hHe_per]
    hβ_F := hβ_F
    hβ_bot := hβ_bot
    hβ_bot_at := hβ_bot_at
    hβ_top := hβ_top
    hβ_top_at := hβ_top_at
    hβ_flow := hβ_flow }⟩

end ScheduledCollarTwists

#print axioms w2_swarm_wallTrapped_strip_product_5d
#print axioms w2_swarm_controlled_circle_homotopy_4d
#print axioms w2_swarm_scheduled_collar_twists_5d

end Poincare4DModern.Outer.Close6
