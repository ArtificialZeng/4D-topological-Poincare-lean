import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_SwarmTrade03_ScheduledTwists
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2ExtremalFiniteTrap5D
import Submission.P4D.Poincare4DModern.DiffTop.MilnorCollarTwist5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2TradeHeightSchedule5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Step 1B Swarm Escape — 5D Codimension-2 Separating Flow Perturbation in a Regular Height Band

Standalone codimension-2 separation engine for any bounded-spread gradient-like vector field
`(F, X, R)` on a 5-manifold `M` across a regular height band `[a_lo, b_hi]` (`a_lo < c₁ < c₂ < b_hi`):

1. **Part 1 — Bounded-Spread Regular Strip Product (`w2_swarm_escape_boundedSpread_strip_product_5d`)**:
   Constructs a global `C^∞` product parametrization `W2SwarmStripProduct5D F hF X a_lo c_mid b_hi`
   purely from uniform global radial spread `R` and compact radial-height sublevel slabs (NO wall
   signs required!), plus constancy of `strip.π_M4` on positive-collinear curves of `X`
   (`w2_swarm_escape_strip_collinear_proj`).
2. **Part 2 — Single-Ball Horizontal Collar Twist (`w2_swarm_escape_single_ball_twist_5d`)**:
   Lifts any Euclidean bump-translation flow on a chart ball of the 4-manifold `M4 = F⁻¹(c_mid)`
   into a compactly-supported horizontal perturbation `Y_tw` (`Y_tw.lieDeriv F = 0`) supported in
   `Ψ(K_4 × [c_ht - r_ht, c_ht + r_ht])`, giving an exact closed-form normalized flow and global
   `C^∞` diffeomorphism `Θ : M4 → M4`.
3. **Part 3 — Finite-Cover Shell Separation (`w2_swarm_escape_finite_shell_sep_5d`)**:
   Iterates single-ball twists in disjoint height sub-layers inside an open shell `U_shell ⊆ M4`
   to separate finitely many `m₁`-dimensional smooth compact pieces from finitely many
   `m₂`-dimensional smooth compact pieces (`m₁ + m₂ < 4`) on a compact target `K_tgt ⊆ U_shell`
   while preserving disjointness from a compact already-cleared obstacle set `P_avoid`.
4. **Part 4 — 3-Color Global Locally-Finite Codimension-2 Separation (`w2_swarm_escape_global_codim2_sep_5d`)**:
   Applies Part 3 across three disjoint radial-shell color classes (`n % 3 = 0, 1, 2`) in three
   disjoint height sub-bands inside `(c₁, c₂)`, producing a smooth vector field `X_sep` with:
   - `X_sep.lieDeriv F = X.lieDeriv F` identically everywhere (ZERO new critical points!),
   - `X_sep = X` outside a strict sub-band `F⁻¹(c₁ + δ_buf, c₂ - δ_buf)`,
   - uniform global radial spread `R_sep`, and
   - exact global separation of ALL `α i '' KA i` (at height `c₁`) from ALL `β j '' KB j`
     (at height `c₂`) along exact closed-form normalized `X_sep`-integral curves!
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical

private abbrev Euc5 := Euc 5

/-! ## Part 1 — Bounded-Spread Regular Strip Product & Collinear Projection Constancy -/

section BoundedSpreadStrip

/-- Chart-vector scaling identity for collinear smooth vector fields. -/
private lemma chartVec_smul_eq_at
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {e : OpenPartialHomeomorph M Euc5} {X₁ X₂ : SmoothVectorField 5 M}
    {w : M} (hw : w ∈ e.source) {c : ℝ} (hcol : X₁.toFun w = c • X₂.toFun w) :
    chartVec e X₁.toFun (e w) = c • chartVec e X₂.toFun (e w) := by
  unfold chartVec
  rw [e.left_inv hw, hcol, map_smul, map_smul]

set_option maxHeartbeats 1200000 in
/-- **Bounded-Spread Regular Strip Product (`w2_swarm_escape_boundedSpread_strip_product_5d`)**:
Builds `W2SwarmStripProduct5D` on `F⁻¹(a_lo, b_hi)` centered at `c_mid ∈ (a_lo, b_hi)` from any
gradient-like `X_vf` with uniform global radial spread `R` and compact sublevel height slabs on
`[a_lo, b_hi]`. Requires NO wall signs! -/
theorem w2_swarm_escape_boundedSpread_strip_product_5d
    {M : Type*} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F r_sm : M → ℝ}
    (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hr_cont : Continuous r_sm)
    {X_vf : SmoothVectorField 5 M}
    {R : ℝ} (hR_nn : 0 ≤ R)
    (hX_spread : ∀ a b, a ≤ b → ∀ γ : ℝ → M, IsPosCollinearCurve X_vf γ a b →
      |r_sm (γ b) - r_sm (γ a)| ≤ R)
    {a_lo c_mid b_hi : ℝ} (ha_mid : a_lo < c_mid) (hmid_b : c_mid < b_hi)
    (hK_cpt : ∀ s : ℝ, IsCompact {x : M | a_lo ≤ F x ∧ F x ≤ b_hi ∧ r_sm x ≤ s})
    (hX_pos : ∀ x : M, a_lo ≤ F x → F x ≤ b_hi → 0 < X_vf.lieDeriv F x)
    (hreg_mid : ∀ x : M, F x = c_mid → ¬ IsCriticalPt 5 F x)
    (hx_mid_ex : ∃ x₀ : M, F x₀ = c_mid) :
    Nonempty (W2SwarmStripProduct5D F hF_sm X_vf a_lo c_mid b_hi hreg_mid) := by
  classical
  let U_reg : Set M := {x : M | 0 < X_vf.lieDeriv F x}
  have hUreg_open : IsOpen U_reg :=
    isOpen_lt continuous_const (X_vf.contMDiff_lieDeriv hF_sm).continuous
  let stepR : ℝ := R + 2
  have hstepR_pos : 0 < stepR := by dsimp [stepR]; linarith
  let radCut : ℕ → ℝ := fun N => (N : ℝ) * stepR
  have hflow_N : ∀ N : ℕ,
      ∃ (X_N : SmoothVectorField 5 M) (W_N : Set M) (Φ_N : ℝ → M → M),
        IsOpen W_N ∧
        (∀ w : M, r_sm w ≤ radCut (N + 2) → a_lo ≤ F w → F w ≤ b_hi → w ∈ W_N) ∧
        (∀ w ∈ W_N, X_N.toFun w = (X_vf.lieDeriv F w)⁻¹ • X_vf.toFun w) ∧
        (∀ w ∈ W_N, X_N.lieDeriv F w = 1) ∧
        (∀ w, Φ_N 0 w = w) ∧
        (∀ s t w, Φ_N s (Φ_N t w) = Φ_N (s + t) w) ∧
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry Φ_N) ∧
        (∀ w, X_N.IsIntegralCurve (fun t => Φ_N t w) Set.univ) ∧
        (∀ (h : M → ℝ), ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ h →
          ∀ t w, HasDerivAt (fun τ => h (Φ_N τ w)) (X_N.lieDeriv h (Φ_N t w)) t) := by
    intro N
    let K_reg : Set M := {x : M | a_lo ≤ F x ∧ F x ≤ b_hi ∧ r_sm x ≤ radCut (N + 2)}
    have hKreg_cpt : IsCompact K_reg := hK_cpt (radCut (N + 2))
    have hKU : K_reg ⊆ U_reg := fun x hx => hX_pos x hx.1 hx.2.1
    obtain ⟨X_N, W_N, _, Φ_N, hW_open, hKW, _, _, _, _, hXn_col, hXn_F, hΦ0, hΦ_add, _, hΦ_sm,
      hΦ_curve, hΦ_deriv⟩ :=
      exists_compact_normalized_collinear_flow_5d hF_sm X_vf hKreg_cpt hUreg_open hKU fun _ hw => hw
    exact ⟨X_N, W_N, Φ_N, hW_open, fun w hr h1 h2 => hKW ⟨h1, h2, hr⟩,
      hXn_col, hXn_F, hΦ0, hΦ_add, hΦ_sm, hΦ_curve, hΦ_deriv⟩
  choose X_N W_N Φ_N hWN_open hKN_sub hXN_col hXN_F hΦN0 hΦN_add hΦN_sm hΦN_curve hΦN_deriv
    using hflow_N
  have hΦN_cont : ∀ N, Continuous (Function.uncurry (Φ_N N)) := fun N => (hΦN_sm N).continuous
  -- Bounded-spread trapping: starting at `r_sm z < radCut N`, `Φ_N N` stays in `r_sm < radCut (N + 1)`
  -- and inside `W_N N` with `F (Φ_N N τ z) = F z + τ` for all `τ ∈ uIcc 0 t`!
  have htrap_N : ∀ (N : ℕ) (z : M) (t : ℝ),
      r_sm z < radCut N → a_lo ≤ F z → F z ≤ b_hi → a_lo ≤ F z + t → F z + t ≤ b_hi →
      ∀ τ ∈ Set.uIcc 0 t,
        r_sm (Φ_N N τ z) < radCut (N + 1) ∧ F (Φ_N N τ z) = F z + τ ∧ Φ_N N τ z ∈ W_N N := by
    intro N z t hzr hza hzb hta htb
    have hcont_z : Continuous (fun τ => Φ_N N τ z) :=
      (hΦN_cont N).comp (continuous_id.prodMk continuous_const)
    have hcont_F : Continuous (fun τ => F (Φ_N N τ z)) := hF_sm.continuous.comp hcont_z
    have hcont_r : Continuous (fun τ => r_sm (Φ_N N τ z)) := hr_cont.comp hcont_z
    have hcut_lt : radCut N + R < radCut (N + 1) := by
      dsimp [radCut, stepR]; push_cast; linarith
    have hcut_le : radCut (N + 1) ≤ radCut (N + 2) := by
      dsimp [radCut, stepR]; push_cast; linarith
    -- Helper: if `r_sm (Φ_N N τ z) ≤ radCut (N + 1)` on `[u₁, u₂]` (with `0 ∈ [u₁, u₂] ⊆ uIcc 0 t`),
    -- then `F (Φ_N N τ z) = F z + τ` and `Φ_N N τ z ∈ W_N N` on `[u₁, u₂]`!
    have hlin_on : ∀ {u₁ u₂ : ℝ}, u₁ ≤ 0 → 0 ≤ u₂ → Set.Icc u₁ u₂ ⊆ Set.uIcc 0 t →
        (∀ τ ∈ Set.Icc u₁ u₂, r_sm (Φ_N N τ z) ≤ radCut (N + 1)) →
        ∀ τ ∈ Set.Icc u₁ u₂, F (Φ_N N τ z) = F z + τ ∧ Φ_N N τ z ∈ W_N N := by
      intro u₁ u₂ hu₁ hu₂ hsub hr_bd
      -- First check `F (Φ_N N τ z) ∈ [a_lo, b_hi]` and `F (Φ_N N τ z) = F z + τ` by connectedness on `Icc u₁ u₂`!
      have hbad : ¬ ∃ τ ∈ Set.Icc u₁ u₂, F (Φ_N N τ z) ≠ F z + τ := by
        rintro ⟨τ₀, hτ₀, hne⟩
        let S_bad : Set ℝ := {s ∈ Set.Icc u₁ u₂ | F (Φ_N N s z) ≠ F z + s}
        -- Split into `τ₀ ≥ 0` or `τ₀ ≤ 0` and take inf/sup of bad times!
        rcases le_total 0 τ₀ with h0τ | hτ0
        · let E : Set ℝ := {s ∈ Set.Icc 0 τ₀ | ∀ u ∈ Set.Icc 0 s, F (Φ_N N u z) = F z + u}
          have hE_cl : IsClosed E := by
            rw [isClosed_iff_forall_filter]
            intro s l hl hle hlim
            have hE_mem : E ∈ l := hle (Filter.mem_principal_self E)
            have hs_cc : s ∈ Set.Icc 0 τ₀ := isClosed_Icc.mem_of_tendsto hlim (Filter.eventually_of_mem hE_mem fun u hu => hu.1)
            refine ⟨hs_cc, fun u hu => ?_⟩
            by_cases hus : u < s
            · obtain ⟨v, hvu, hvE⟩ := hl.nonempty_of_mem (Filter.inter_mem (hlim (Ioi_mem_nhds hus)) hE_mem)
              exact hvE.2 u ⟨hu.1, le_of_lt hvu⟩
            · have hueq : u = s := le_antisymm hu.2 (not_lt.mp hus)
              subst hueq
              have hF_lim : Tendsto (fun v => F (Φ_N N v z)) l (𝓝 (F (Φ_N N u z))) :=
                hcont_F.continuousAt.tendsto.comp hlim
              have hlin_lim : Tendsto (fun v => F z + v) l (𝓝 (F z + u)) :=
                (continuous_const.add continuous_id).continuousAt.tendsto.comp hlim
              have hev : (fun v => F (Φ_N N v z)) =ᶠ[l] (fun v => F z + v) :=
                Filter.eventually_of_mem hE_mem fun v hv => hv.2 v ⟨hv.1.1, le_rfl⟩
              exact tendsto_nhds_unique (hF_lim.congr' hev) hlin_lim
          have hE_cpt : IsCompact E := isCompact_Icc.of_isClosed_subset hE_cl fun _ hx => hx.1
          have h0E : (0 : ℝ) ∈ E := ⟨⟨le_rfl, h0τ⟩, fun u hu => by
            have hu0 : u = 0 := le_antisymm hu.2 hu.1
            rw [hu0, hΦN0, add_zero]⟩
          obtain ⟨s_m, hsmE, hsm_max⟩ := hE_cpt.exists_isMaxOn ⟨0, h0E⟩ continuousOn_id
          have hsm_lt : s_m < τ₀ := lt_of_le_of_ne hsmE.1.2 fun hEq => hne (hEq ▸ hsmE.2 τ₀ ⟨h0τ, hEq.ge⟩)
          -- At `s_m`, `F (Φ_N N s_m z) = F z + s_m ∈ [a_lo, b_hi]` and `r_sm ≤ radCut (N + 1) ≤ radCut (N + 2)`,
          -- so `Φ_N N s_m z ∈ W_N N` (open!), hence `Φ_N N s z ∈ W_N N` for `s` slightly past `s_m`,
          -- giving `F (Φ_N N s z) = F z + s` past `s_m`, contradicting maximality of `s_m`!
          have hsm_sub : s_m ∈ Set.Icc u₁ u₂ := ⟨hu₁.trans hsmE.1.1, hsmE.1.2.trans hτ₀.2⟩
          have hsm_uIcc : s_m ∈ Set.uIcc 0 t := hsub hsm_sub
          have hsm_F : F (Φ_N N s_m z) = F z + s_m := hsmE.2 s_m ⟨hsmE.1.1, le_rfl⟩
          have hsm_band : a_lo ≤ F (Φ_N N s_m z) ∧ F (Φ_N N s_m z) ≤ b_hi := by
            rw [hsm_F]
            rcases le_total 0 t with h0t | ht0
            · rw [Set.uIcc_of_le h0t] at hsm_uIcc; exact ⟨by linarith [hsm_uIcc.1], by linarith [hsm_uIcc.2]⟩
            · rw [Set.uIcc_of_ge ht0] at hsm_uIcc; exact ⟨by linarith [hsm_uIcc.1], by linarith [hsm_uIcc.2]⟩
          have hsm_W : Φ_N N s_m z ∈ W_N N :=
            hKN_sub N _ ((hr_bd s_m hsm_sub).trans hcut_le) hsm_band.1 hsm_band.2
          obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp ((hWN_open N).preimage hcont_z) s_m hsm_W
          let s_next : ℝ := min τ₀ (s_m + δ / 2)
          have hsn_gt : s_m < s_next := lt_min hsm_lt (by linarith)
          have hsn_E : s_next ∈ E := by
            refine ⟨⟨hsmE.1.1.trans hsn_gt.le, min_le_left _ _⟩, fun u hu => ?_⟩
            by_cases hus : u ≤ s_m
            · exact hsmE.2 u ⟨hu.1, hus⟩
            · push Not at hus
              have hd_on : ∀ v ∈ Set.Icc s_m u, HasDerivAt (fun w => F (Φ_N N w z) - (F z + w)) 0 v := by
                intro v hv
                have hv_ball : v ∈ Metric.ball s_m δ := by
                  rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hv.1)]
                  have : u ≤ s_m + δ / 2 := hu.2.trans (min_le_right _ _)
                  linarith [hv.2]
                have h1 := hΦN_deriv N F hF_sm v z
                rw [hXN_F N _ (hδ_sub hv_ball)] at h1
                have h2 : HasDerivAt (fun w => F z + w) 1 v := by simpa using (hasDerivAt_id' v).const_add (F z)
                have h3 : HasDerivAt (fun w => F (Φ_N N w z) - (F z + w)) (1 - 1) v := h1.sub h2
                rwa [sub_self] at h3
              have hdiff0 : (F (Φ_N N u z) - (F z + u)) - (F (Φ_N N s_m z) - (F z + s_m)) = 0 := by
                obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun w => F (Φ_N N w z) - (F z + w)) (fun _ => 0) hus
                  (fun v hv => (hd_on v hv).continuousAt.continuousWithinAt)
                  (fun v hv => hd_on v (Set.Ioo_subset_Icc_self hv))
                exact (div_eq_zero_iff.mp hslope.symm).resolve_right (by linarith)
              linarith [hsm_F]
          exact not_lt.mpr (hsm_max hsn_E) hsn_gt
        · let E : Set ℝ := {s ∈ Set.Icc τ₀ 0 | ∀ u ∈ Set.Icc s 0, F (Φ_N N u z) = F z + u}
          have hE_cl : IsClosed E := by
            rw [isClosed_iff_forall_filter]
            intro s l hl hle hlim
            have hE_mem : E ∈ l := hle (Filter.mem_principal_self E)
            have hs_cc : s ∈ Set.Icc τ₀ 0 := isClosed_Icc.mem_of_tendsto hlim (Filter.eventually_of_mem hE_mem fun u hu => hu.1)
            refine ⟨hs_cc, fun u hu => ?_⟩
            by_cases hsu : s < u
            · obtain ⟨v, hvu, hvE⟩ := hl.nonempty_of_mem (Filter.inter_mem (hlim (Iio_mem_nhds hsu)) hE_mem)
              exact hvE.2 u ⟨le_of_lt hvu, hu.2⟩
            · have hueq : u = s := le_antisymm (not_lt.mp hsu) hu.1
              subst hueq
              have hF_lim : Tendsto (fun v => F (Φ_N N v z)) l (𝓝 (F (Φ_N N u z))) :=
                hcont_F.continuousAt.tendsto.comp hlim
              have hlin_lim : Tendsto (fun v => F z + v) l (𝓝 (F z + u)) :=
                (continuous_const.add continuous_id).continuousAt.tendsto.comp hlim
              have hev : (fun v => F (Φ_N N v z)) =ᶠ[l] (fun v => F z + v) :=
                Filter.eventually_of_mem hE_mem fun v hv => hv.2 v ⟨le_rfl, hv.1.2⟩
              exact tendsto_nhds_unique (hF_lim.congr' hev) hlin_lim
          have hE_cpt : IsCompact E := isCompact_Icc.of_isClosed_subset hE_cl fun _ hx => hx.1
          have h0E : (0 : ℝ) ∈ E := ⟨⟨hτ0, le_rfl⟩, fun u hu => by
            have hu0 : u = 0 := le_antisymm hu.2 hu.1
            rw [hu0, hΦN0, add_zero]⟩
          obtain ⟨s_m, hsmE, hsm_min⟩ := hE_cpt.exists_isMinOn ⟨0, h0E⟩ continuousOn_id
          have hsm_gt : τ₀ < s_m := lt_of_le_of_ne hsmE.1.1 fun hEq => hne (hEq.symm ▸ hsmE.2 τ₀ ⟨hEq.symm.le, hτ0⟩)
          have hsm_sub : s_m ∈ Set.Icc u₁ u₂ := ⟨hτ₀.1.trans hsmE.1.1, hsmE.1.2.trans hu₂⟩
          have hsm_uIcc : s_m ∈ Set.uIcc 0 t := hsub hsm_sub
          have hsm_F : F (Φ_N N s_m z) = F z + s_m := hsmE.2 s_m ⟨le_rfl, hsmE.1.2⟩
          have hsm_band : a_lo ≤ F (Φ_N N s_m z) ∧ F (Φ_N N s_m z) ≤ b_hi := by
            rw [hsm_F]
            rcases le_total 0 t with h0t | ht0
            · rw [Set.uIcc_of_le h0t] at hsm_uIcc; exact ⟨by linarith [hsm_uIcc.1], by linarith [hsm_uIcc.2]⟩
            · rw [Set.uIcc_of_ge ht0] at hsm_uIcc; exact ⟨by linarith [hsm_uIcc.1], by linarith [hsm_uIcc.2]⟩
          have hsm_W : Φ_N N s_m z ∈ W_N N :=
            hKN_sub N _ ((hr_bd s_m hsm_sub).trans hcut_le) hsm_band.1 hsm_band.2
          obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp ((hWN_open N).preimage hcont_z) s_m hsm_W
          let s_prev : ℝ := max τ₀ (s_m - δ / 2)
          have hsp_lt : s_prev < s_m := max_lt hsm_gt (by linarith)
          have hsp_E : s_prev ∈ E := by
            refine ⟨⟨le_max_left _ _, hsp_lt.le.trans hsmE.1.2⟩, fun u hu => ?_⟩
            by_cases hsu : s_m ≤ u
            · exact hsmE.2 u ⟨hsu, hu.2⟩
            · push Not at hsu
              have hd_on : ∀ v ∈ Set.Icc u s_m, HasDerivAt (fun w => F (Φ_N N w z) - (F z + w)) 0 v := by
                intro v hv
                have hv_ball : v ∈ Metric.ball s_m δ := by
                  rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hv.2)]
                  have : s_m - δ / 2 ≤ u := (le_max_right _ _).trans hu.1
                  linarith [hv.1]
                have h1 := hΦN_deriv N F hF_sm v z
                rw [hXN_F N _ (hδ_sub hv_ball)] at h1
                have h2 : HasDerivAt (fun w => F z + w) 1 v := by simpa using (hasDerivAt_id' v).const_add (F z)
                have h3 : HasDerivAt (fun w => F (Φ_N N w z) - (F z + w)) (1 - 1) v := h1.sub h2
                rwa [sub_self] at h3
              have hdiff0 : (F (Φ_N N s_m z) - (F z + s_m)) - (F (Φ_N N u z) - (F z + u)) = 0 := by
                obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun w => F (Φ_N N w z) - (F z + w)) (fun _ => 0) hsu
                  (fun v hv => (hd_on v hv).continuousAt.continuousWithinAt)
                  (fun v hv => hd_on v (Set.Ioo_subset_Icc_self hv))
                exact (div_eq_zero_iff.mp hslope.symm).resolve_right (by linarith)
              linarith [hsm_F]
          exact not_lt.mpr (hsm_min hsp_E) hsp_lt
      intro τ hτ
      have hFeq : F (Φ_N N τ z) = F z + τ := by
        by_contra hne; exact hbad ⟨τ, hτ, hne⟩
      have hτu : τ ∈ Set.uIcc 0 t := hsub hτ
      have hband : a_lo ≤ F (Φ_N N τ z) ∧ F (Φ_N N τ z) ≤ b_hi := by
        rw [hFeq]
        rcases le_total 0 t with h0t | ht0
        · rw [Set.uIcc_of_le h0t] at hτu; exact ⟨by linarith [hτu.1], by linarith [hτu.2]⟩
        · rw [Set.uIcc_of_ge ht0] at hτu; exact ⟨by linarith [hτu.1], by linarith [hτu.2]⟩
      exact ⟨hFeq, hKN_sub N _ ((hr_bd τ hτ).trans hcut_le) hband.1 hband.2⟩
    -- Now prove `∀ τ ∈ uIcc 0 t, r_sm (Φ_N N τ z) < radCut (N + 1)` by contradiction on the first hit!
    have hr_strict : ∀ τ ∈ Set.uIcc 0 t, r_sm (Φ_N N τ z) < radCut (N + 1) := by
      by_contra hnot; push Not at hnot
      obtain ⟨τ₀, hτ₀, hge⟩ := hnot
      rcases le_total 0 t with h0t | ht0
      · rw [Set.uIcc_of_le h0t] at hτ₀
        let B : Set ℝ := Set.Icc 0 t ∩ (fun s => r_sm (Φ_N N s z)) ⁻¹' Set.Ici (radCut (N + 1))
        have hB_cpt : IsCompact B :=
          isCompact_Icc.of_isClosed_subset (isClosed_Icc.inter (isClosed_Ici.preimage hcont_r)) Set.inter_subset_left
        obtain ⟨t₁, ht₁B, ht₁_min⟩ := hB_cpt.exists_isMinOn ⟨τ₀, hτ₀, hge⟩ continuousOn_id
        have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁B.1.1 fun hEq => by
          have h1 : radCut (N + 1) ≤ r_sm (Φ_N N t₁ z) := ht₁B.2
          rw [← hEq, hΦN0] at h1; linarith
        have hr_le : ∀ τ ∈ Set.Icc 0 t₁, r_sm (Φ_N N τ z) ≤ radCut (N + 1) := fun τ hτ => by
          by_cases hlt : τ < t₁
          · by_contra hgt; push Not at hgt
            exact not_lt.mpr (ht₁_min ⟨⟨hτ.1, hτ.2.trans ht₁B.1.2⟩, hgt.le⟩) hlt
          · have hEq : τ = t₁ := le_antisymm hτ.2 (not_lt.mp hlt)
            -- By continuity at `t₁`, since `r_sm < radCut (N + 1)` on `[0, t₁)`, we get `r_sm ≤ radCut (N + 1)` at `t₁`!
            have hlim : Tendsto (fun s => r_sm (Φ_N N s z)) (𝓝[<] t₁) (𝓝 (r_sm (Φ_N N t₁ z))) :=
              hcont_r.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
            have hev : ∀ᶠ s in 𝓝[<] t₁, r_sm (Φ_N N s z) ≤ radCut (N + 1) := by
              filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht₁_pos), self_mem_nhdsWithin] with s hs0 hslt
              have hslt' : s < t₁ := hslt
              by_contra hgt; push Not at hgt
              exact not_lt.mpr (ht₁_min ⟨⟨hs0.le, hslt'.le.trans ht₁B.1.2⟩, hgt.le⟩) hslt'
            rw [hEq]; exact le_of_tendsto hlim hev
        have hlin := hlin_on le_rfl ht₁_pos.le (by rw [Set.uIcc_of_le h0t]; exact Set.Icc_subset_Icc_right ht₁B.1.2) hr_le
        have hcol : IsPosCollinearCurve X_vf (fun s => Φ_N N s z) 0 t₁ := by
          refine ⟨hcont_z.continuousOn, fun s hs => ?_⟩
          have hs_cc : s ∈ Set.Icc 0 t₁ := Set.Ioo_subset_Icc_self hs
          have hW := (hlin s hs_cc).2
          have hFs := (hlin s hs_cc).1
          have hpos : 0 < X_vf.lieDeriv F (Φ_N N s z) :=
            hX_pos _ (by rw [hFs]; linarith [hs.1]) (by rw [hFs]; linarith [hs.2, ht₁B.1.2])
          refine ⟨(X_vf.lieDeriv F (Φ_N N s z))⁻¹, inv_pos.mpr hpos, fun e he hsrc => ?_⟩
          have hd := (hΦN_curve N z).2 s (Set.mem_univ s) e he hsrc
          rwa [chartVec_smul_eq_at hsrc (hXN_col N _ hW)] at hd
        have hsp := hX_spread 0 t₁ ht₁_pos.le (fun s => Φ_N N s z) hcol
        rw [hΦN0] at hsp
        have hge_t1 : radCut (N + 1) ≤ r_sm (Φ_N N t₁ z) := ht₁B.2
        linarith [le_abs_self (r_sm (Φ_N N t₁ z) - r_sm z)]
      · rw [Set.uIcc_of_ge ht0] at hτ₀
        let B : Set ℝ := Set.Icc t 0 ∩ (fun s => r_sm (Φ_N N s z)) ⁻¹' Set.Ici (radCut (N + 1))
        have hB_cpt : IsCompact B :=
          isCompact_Icc.of_isClosed_subset (isClosed_Icc.inter (isClosed_Ici.preimage hcont_r)) Set.inter_subset_left
        obtain ⟨t₁, ht₁B, ht₁_max⟩ := hB_cpt.exists_isMaxOn ⟨τ₀, hτ₀, hge⟩ continuousOn_id
        have ht₁_neg : t₁ < 0 := lt_of_le_of_ne ht₁B.1.2 fun hEq => by
          have h1 : radCut (N + 1) ≤ r_sm (Φ_N N t₁ z) := ht₁B.2
          rw [hEq, hΦN0] at h1; linarith
        have hr_le : ∀ τ ∈ Set.Icc t₁ 0, r_sm (Φ_N N τ z) ≤ radCut (N + 1) := fun τ hτ => by
          by_cases hgt : t₁ < τ
          · by_contra hgt2; push Not at hgt2
            exact not_lt.mpr (ht₁_max ⟨⟨ht₁B.1.1.trans hτ.1, hτ.2⟩, hgt2.le⟩) hgt
          · have hEq : τ = t₁ := le_antisymm (not_lt.mp hgt) hτ.1
            have hlim : Tendsto (fun s => r_sm (Φ_N N s z)) (𝓝[>] t₁) (𝓝 (r_sm (Φ_N N t₁ z))) :=
              hcont_r.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
            have hev : ∀ᶠ s in 𝓝[>] t₁, r_sm (Φ_N N s z) ≤ radCut (N + 1) := by
              filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ht₁_neg), self_mem_nhdsWithin] with s hs0 hsgt
              have hsgt' : t₁ < s := hsgt
              by_contra hgt2; push Not at hgt2
              exact not_lt.mpr (ht₁_max ⟨⟨ht₁B.1.1.trans hsgt'.le, hs0.le⟩, hgt2.le⟩) hsgt'
            rw [hEq]; exact le_of_tendsto hlim hev
        have hlin := hlin_on ht₁_neg.le le_rfl (by rw [Set.uIcc_of_ge ht0]; exact Set.Icc_subset_Icc_left ht₁B.1.1) hr_le
        have hcol : IsPosCollinearCurve X_vf (fun s => Φ_N N s z) t₁ 0 := by
          refine ⟨hcont_z.continuousOn, fun s hs => ?_⟩
          have hs_cc : s ∈ Set.Icc t₁ 0 := Set.Ioo_subset_Icc_self hs
          have hW := (hlin s hs_cc).2
          have hFs := (hlin s hs_cc).1
          have hpos : 0 < X_vf.lieDeriv F (Φ_N N s z) :=
            hX_pos _ (by rw [hFs]; linarith [hs.1, ht₁B.1.1]) (by rw [hFs]; linarith [hs.2])
          refine ⟨(X_vf.lieDeriv F (Φ_N N s z))⁻¹, inv_pos.mpr hpos, fun e he hsrc => ?_⟩
          have hd := (hΦN_curve N z).2 s (Set.mem_univ s) e he hsrc
          rwa [chartVec_smul_eq_at hsrc (hXN_col N _ hW)] at hd
        have hsp := hX_spread t₁ 0 ht₁_neg.le (fun s => Φ_N N s z) hcol
        rw [hΦN0] at hsp
        have hge_t1 : radCut (N + 1) ≤ r_sm (Φ_N N t₁ z) := ht₁B.2
        linarith [neg_le_abs (r_sm z - r_sm (Φ_N N t₁ z))]
    intro τ hτ
    rcases le_total 0 t with h0t | ht0
    · have hlin := hlin_on le_rfl h0t (by rw [Set.uIcc_of_le h0t]) fun s hs =>
        (hr_strict s (by rwa [Set.uIcc_of_le h0t])).le
      rw [Set.uIcc_of_le h0t] at hτ
      exact ⟨hr_strict τ (by rwa [Set.uIcc_of_le h0t]), (hlin τ hτ).1, (hlin τ hτ).2⟩
    · have hlin := hlin_on ht0 le_rfl (by rw [Set.uIcc_of_ge ht0]) fun s hs =>
        (hr_strict s (by rwa [Set.uIcc_of_ge ht0])).le
      rw [Set.uIcc_of_ge ht0] at hτ
      exact ⟨hr_strict τ (by rwa [Set.uIcc_of_ge ht0]), (hlin τ hτ).1, (hlin τ hτ).2⟩
  -- Agreement of `Φ_N N₁` and `Φ_N N₂` for `N₁ ≤ N₂`:
  have hΦ_agree_le : ∀ {N₁ N₂ : ℕ} (_ : N₁ ≤ N₂) (z : M) (t : ℝ),
      r_sm z < radCut N₁ → a_lo ≤ F z → F z ≤ b_hi → a_lo ≤ F z + t → F z + t ≤ b_hi →
      Φ_N N₁ t z = Φ_N N₂ t z := by
    intro N₁ N₂ hle z t hz1 hza hzb hta htb
    let V_open : Set ℝ := (fun τ => Φ_N N₁ τ z) ⁻¹' (W_N N₁ ∩ W_N N₂)
    have hV_open : IsOpen V_open :=
      ((hWN_open N₁).inter (hWN_open N₂)).preimage
        ((hΦN_cont N₁).comp (continuous_id.prodMk continuous_const))
    have hI_sub_V : Set.uIcc 0 t ⊆ V_open := by
      intro τ hτ
      have h1 := htrap_N N₁ z t hz1 hza hzb hta htb τ hτ
      have hr2 : r_sm (Φ_N N₁ τ z) ≤ radCut (N₂ + 2) := by
        have hm : radCut (N₁ + 1) ≤ radCut (N₂ + 2) := by
          dsimp [radCut]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show N₁ + 1 ≤ N₂ + 2 by omega)) hstepR_pos.le
        exact h1.1.le.trans hm
      have hF_lo : a_lo ≤ F (Φ_N N₁ τ z) := by
        rw [h1.2.1]; rcases le_total 0 t with h0t | ht0
        · rw [Set.uIcc_of_le h0t] at hτ; linarith [hτ.1]
        · rw [Set.uIcc_of_ge ht0] at hτ; linarith [hτ.1]
      have hF_hi : F (Φ_N N₁ τ z) ≤ b_hi := by
        rw [h1.2.1]; rcases le_total 0 t with h0t | ht0
        · rw [Set.uIcc_of_le h0t] at hτ; linarith [hτ.2]
        · rw [Set.uIcc_of_ge ht0] at hτ; linarith [hτ.2]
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
  have hΦ_agree : ∀ (N₁ N₂ : ℕ) (z : M) (t : ℝ),
      r_sm z < radCut N₁ → r_sm z < radCut N₂ →
      a_lo ≤ F z → F z ≤ b_hi → a_lo ≤ F z + t → F z + t ≤ b_hi → Φ_N N₁ t z = Φ_N N₂ t z :=
    fun N₁ N₂ z t hz1 hz2 hza hzb hta htb =>
      (hΦ_agree_le (le_max_left N₁ N₂) z t hz1 hza hzb hta htb).trans
        (hΦ_agree_le (le_max_right N₁ N₂) z t hz2 hza hzb hta htb).symm
  have hex_N : ∀ z : M, ∃ N : ℕ, r_sm z < radCut N := fun z => by
    obtain ⟨N, hN⟩ := exists_nat_gt (r_sm z / stepR)
    exact ⟨N, (div_lt_iff₀ hstepR_pos).mp hN⟩
  let N_of : M → ℕ := fun z => (hex_N z).choose
  have hN_of_lt : ∀ z : M, r_sm z < radCut (N_of z) := fun z => (hex_N z).choose_spec
  let Φ : ℝ → M → M := fun t z => Φ_N (N_of z) t z
  have hΦ_eq_N : ∀ (N : ℕ) (z : M) (t : ℝ), r_sm z < radCut N →
      a_lo ≤ F z → F z ≤ b_hi → a_lo ≤ F z + t → F z + t ≤ b_hi → Φ t z = Φ_N N t z :=
    fun N z t hz hza hzb hta htb => hΦ_agree (N_of z) N z t (hN_of_lt z) hz hza hzb hta htb
  have hΦ_zero : ∀ z, a_lo ≤ F z → F z ≤ b_hi → Φ 0 z = z := fun z _ _ => hΦN0 (N_of z) z
  have hΦ_F : ∀ z t, a_lo ≤ F z → F z ≤ b_hi → a_lo ≤ F z + t → F z + t ≤ b_hi → F (Φ t z) = F z + t :=
    fun z t hza hzb hta htb =>
      (htrap_N (N_of z) z t (hN_of_lt z) hza hzb hta htb t Set.right_mem_uIcc).2.1
  have hΦ_trap : ∀ (N : ℕ) (z : M) (t : ℝ), r_sm z < radCut N →
      a_lo ≤ F z → F z ≤ b_hi → a_lo ≤ F z + t → F z + t ≤ b_hi → r_sm (Φ t z) < radCut (N + 1) :=
    fun N z t hz hza hzb hta htb => by
      rw [hΦ_eq_N N z t hz hza hzb hta htb]
      exact (htrap_N N z t hz hza hzb hta htb t Set.right_mem_uIcc).1
  have hΦ_add : ∀ z s t, a_lo ≤ F z → F z ≤ b_hi → a_lo ≤ F z + t → F z + t ≤ b_hi →
      a_lo ≤ F z + (s + t) → F z + (s + t) ≤ b_hi → Φ s (Φ t z) = Φ (s + t) z := by
    intro z s t hza hzb hta htb hsta hstb
    let N : ℕ := N_of z + 1
    have hzN : r_sm z < radCut N := lt_trans (hN_of_lt z) (by dsimp [N, radCut]; push_cast; linarith)
    have hftN : r_sm (Φ t z) < radCut N := hΦ_trap (N_of z) z t (hN_of_lt z) hza hzb hta htb
    have hFft : F (Φ t z) = F z + t := hΦ_F z t hza hzb hta htb
    rw [hΦ_eq_N N (Φ t z) s hftN (by linarith) (by linarith) (by linarith) (by linarith),
      hΦ_eq_N N z t hzN hza hzb hta htb, hΦ_eq_N N z (s + t) hzN hza hzb hsta hstb, hΦN_add]
  let M4 := {x : M // F x = c_mid}
  let y_base : M4 := ⟨hx_mid_ex.choose, hx_mid_ex.choose_spec⟩
  let Ψ : M4 × ℝ → M := fun p => Φ (p.2 - c_mid) p.1.1
  let π_M4 : M → M4 := fun w =>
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
      simp only [π_M4, hbd]
      change Φ (c_mid - F (Ψ (y, s))) (Ψ (y, s)) = y.1
      rw [hF_eq]
      dsimp only [Ψ]
      rw [hΦ_add y.1 (c_mid - s) (s - c_mid) (by rw [y.2]; exact ha_mid.le) (by rw [y.2]; exact hmid_b.le)
        (by rw [y.2]; linarith [hs.1]) (by rw [y.2]; linarith [hs.2])
        (by rw [y.2]; linarith) (by rw [y.2]; linarith),
        show (c_mid - s) + (s - c_mid) = 0 by ring,
        hΦ_zero y.1 (by rw [y.2]; exact ha_mid.le) (by rw [y.2]; exact hmid_b.le)]
  have hUcol_inv : ∀ x : M, a_lo < F x → F x < b_hi → Ψ (π_M4 x, F x) = x := fun x hax hxb => by
    have hbd : a_lo ≤ F x ∧ F x ≤ b_hi := ⟨hax.le, hxb.le⟩
    simp only [Ψ, π_M4, hbd]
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
    have hval : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc5)) ∞ (Subtype.val : M4 → M) :=
      (regular_level_is_smooth_4manifold hF_sm hreg_mid).2
    intro p₀ hp₀
    let N : ℕ := N_of p₀.1.1
    let O' : Set (M4 × ℝ) := {p | r_sm p.1.1 < radCut N ∧ p.2 ∈ Set.Ioo a_lo b_hi}
    have hO'_open : IsOpen O' :=
      (isOpen_lt (hr_cont.comp (continuous_subtype_val.comp continuous_fst)) continuous_const).inter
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
      ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc4)) ∞ π_M4 {x : M | a_lo < F x ∧ F x < b_hi} := by
    intro _ w hw
    have hopen_int : IsOpen {z : M | a_lo < F z ∧ F z < b_hi} :=
      (isOpen_lt continuous_const hF_sm.continuous).inter (isOpen_lt hF_sm.continuous continuous_const)
    let N : ℕ := N_of w
    let O : Set M := {z : M | r_sm z < radCut N} ∩ {z : M | a_lo < F z ∧ F z < b_hi}
    have hO_open : IsOpen O := (isOpen_lt hr_cont continuous_const).inter hopen_int
    have h1_at : ContMDiffAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc4)) ∞ π_M4 w := by
      refine contMDiffAt_regularLevel_subtype_mk hF_sm hreg_mid ?_
      have hev : (fun z : M => (π_M4 z).1) =ᶠ[𝓝 w] fun z => Φ_N N (c_mid - F z) z := by
        filter_upwards [hO_open.mem_nhds ⟨hN_of_lt w, hw⟩] with z hz
        have hzb : a_lo ≤ F z ∧ F z ≤ b_hi := ⟨hz.2.1.le, hz.2.2.le⟩
        simp only [π_M4, hzb]
        exact hΦ_eq_N N z (c_mid - F z) hz.1 hzb.1 hzb.2 (by linarith) (by linarith)
      have hloc : ContMDiff (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ (fun z : M => Φ_N N (c_mid - F z) z) :=
        (hΦN_sm N).comp ((contMDiff_const.sub hF_sm).prodMk contMDiff_id)
      exact (hloc w).congr_of_eventuallyEq hev
    exact h1_at.contMDiffWithinAt
  have hΨ_flow : ∀ (y : M4) (s : ℝ), s ∈ Set.Ioo a_lo b_hi →
      ∀ e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M, Ψ (y, s) ∈ e.source →
        HasDerivAt (fun τ => e (Ψ (y, τ)))
          ((X_vf.lieDeriv F (Ψ (y, s)))⁻¹ • chartVec e X_vf.toFun (e (Ψ (y, s)))) s := by
    intro y s hs e he hsrc
    let N : ℕ := N_of y.1
    have hev : (fun τ => e (Ψ (y, τ))) =ᶠ[𝓝 s] fun τ => e (Φ_N N (τ - c_mid) y.1) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun τ _ => rfl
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
      chartVec_smul_eq_at hsrcN (hXN_col N _ hW)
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

/-- Product chart `e_box : OpenPartialHomeomorph M Euc5` lifted from a 4D chart `e` on `M4`
through a centered strip product `strip : W2SwarmStripProduct5D`. -/
def w2SwarmEscapeProductChart
    {M : Type*} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} {hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F}
    {X : SmoothVectorField 5 M} {a_lo c_mid b_hi : ℝ}
    {hreg : ∀ x : M, F x = c_mid → ¬ IsCriticalPt 5 F x}
    (strip : W2SwarmStripProduct5D F hF X a_lo c_mid b_hi hreg)
    (e : OpenPartialHomeomorph {x : M // F x = c_mid} Euc4)
    (_he_ma :
      let _ := regularLevelChartedSpace hF hreg
      let _ := (regular_level_is_smooth_4manifold hF hreg).1
      e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ {x : M // F x = c_mid}) :
    OpenPartialHomeomorph M Euc5 := by
  let _ := regularLevelChartedSpace hF hreg
  let _ := (regular_level_is_smooth_4manifold hF hreg).1
  let U_col : Set M := {x : M | a_lo < F x ∧ F x < b_hi}
  have hUcol_open : IsOpen U_col :=
    (isOpen_lt continuous_const hF.continuous).inter (isOpen_lt hF.continuous continuous_const)
  let src : Set M := U_col ∩ strip.π_M4 ⁻¹' e.source
  let tgt : Set Euc5 := splitLastEuc 4 ⁻¹' (e.target ×ˢ Set.Ioo a_lo b_hi)
  have hsrc_open : IsOpen src := strip.hπ_sm.continuousOn.isOpen_inter_preimage hUcol_open e.open_source
  have htgt_open : IsOpen tgt := (e.open_target.prod isOpen_Ioo).preimage (splitLastEuc 4).continuous
  let toF : M → Euc5 := fun x => joinLastEuc 4 (e (strip.π_M4 x), F x)
  let invF : Euc5 → M := fun z => strip.Ψ (e.symm (splitLastEuc 4 z).1, (splitLastEuc 4 z).2)
  have hto_cont : ContinuousOn toF src :=
    (joinLastEuc 4).continuous.comp_continuousOn
      ((e.continuousOn.comp (strip.hπ_sm.continuousOn.mono Set.inter_subset_left) fun _ hx => hx.2).prodMk
        hF.continuous.continuousOn)
  have hinv_cont : ContinuousOn invF tgt :=
    strip.hΨ_sm.continuousOn.comp
      ((e.continuousOn_symm.comp (continuous_fst.comp (splitLastEuc 4).continuous).continuousOn
          fun _ hz => hz.1).prodMk (continuous_snd.comp (splitLastEuc 4).continuous).continuousOn)
      fun _ hz => ⟨Set.mem_univ _, hz.2⟩
  exact {
    toFun := toF
    invFun := invF
    source := src
    target := tgt
    map_source' := fun x hx => by
      change splitLastEuc 4 (joinLastEuc 4 (e (strip.π_M4 x), F x)) ∈ e.target ×ˢ Set.Ioo a_lo b_hi
      rw [splitLastEuc_joinLastEuc]
      exact ⟨e.map_source hx.2, hx.1⟩
    map_target' := fun z hz => by
      have hinv := strip.hΨ_inv (e.symm (splitLastEuc 4 z).1) (splitLastEuc 4 z).2 hz.2
      refine ⟨strip.hΨ_mem _ _ hz.2, ?_⟩
      change strip.π_M4 (strip.Ψ (e.symm (splitLastEuc 4 z).1, (splitLastEuc 4 z).2)) ∈ e.source
      rw [hinv.1]
      exact e.map_target hz.1
    left_inv' := fun x hx => by
      dsimp only [toF, invF]
      rw [splitLastEuc_joinLastEuc, e.left_inv hx.2, strip.hUcol_inv x hx.1.1 hx.1.2]
    right_inv' := fun z hz => by
      dsimp only [toF, invF]
      have hinv := strip.hΨ_inv (e.symm (splitLastEuc 4 z).1) (splitLastEuc 4 z).2 hz.2
      rw [hinv.1, hinv.2, e.right_inv hz.1, joinLastEuc_splitLastEuc]
    open_source := hsrc_open
    open_target := htgt_open
    continuousOn_toFun := hto_cont
    continuousOn_invFun := hinv_cont }

/-- Smoothness, atlas membership, and exact `chartVec` formula (`(0, 1)`) for `w2SwarmEscapeProductChart`. -/
lemma w2SwarmEscapeProductChart_props
    {M : Type*} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} {hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F}
    {X : SmoothVectorField 5 M} {a_lo c_mid b_hi : ℝ}
    {hreg : ∀ x : M, F x = c_mid → ¬ IsCriticalPt 5 F x}
    (strip : W2SwarmStripProduct5D F hF X a_lo c_mid b_hi hreg)
    (hX_pos : ∀ x : M, a_lo < F x → F x < b_hi → 0 < X.lieDeriv F x)
    (e : OpenPartialHomeomorph {x : M // F x = c_mid} Euc4)
    (he_ma :
      let _ := regularLevelChartedSpace hF hreg
      let _ := (regular_level_is_smooth_4manifold hF hreg).1
      e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ {x : M // F x = c_mid}) :
    let e_box := w2SwarmEscapeProductChart strip e he_ma
    ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ e_box e_box.source ∧
    ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ e_box.symm e_box.target ∧
    e_box ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M ∧
    (∀ z ∈ e_box.target, F (e_box.symm z) = (splitLastEuc 4 z).2) ∧
    (∀ z ∈ e_box.target, chartVec e_box X.toFun z =
      X.lieDeriv F (e_box.symm z) • joinLastEuc 4 (0, 1)) := by
  let _ := regularLevelChartedSpace hF hreg
  let _ := (regular_level_is_smooth_4manifold hF hreg).1
  let e_box := w2SwarmEscapeProductChart strip e he_ma
  have he_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e e.source :=
    contMDiffOn_of_mem_maximalAtlas he_ma
  have hes_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e.symm e.target :=
    contMDiffOn_symm_of_mem_maximalAtlas he_ma
  have hto_sm : ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ e_box e_box.source := by
    let inl5 : Euc4 →L[ℝ] Euc5 := (joinLastEuc 4).toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ Euc4 ℝ)
    let inr5 : ℝ →L[ℝ] Euc5 := (joinLastEuc 4).toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ Euc4 ℝ)
    have hEq : (e_box : M → Euc5) = fun x => inl5 (e (strip.π_M4 x)) + inr5 (F x) := by
      funext x
      change joinLastEuc 4 (e (strip.π_M4 x), F x) = joinLastEuc 4 (e (strip.π_M4 x), 0) + joinLastEuc 4 (0, F x)
      rw [← map_add]; congr 1; ext <;> simp
    rw [hEq]
    exact (inl5.contDiff.contMDiff.comp_contMDiffOn
      (he_sm.comp (strip.hπ_sm.mono Set.inter_subset_left) fun _ hx => hx.2)).add
      (inr5.contDiff.contMDiff.comp hF).contMDiffOn
  have hinv_sm : ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ e_box.symm e_box.target := by
    let fst5 : Euc5 →L[ℝ] Euc4 := (ContinuousLinearMap.fst ℝ Euc4 ℝ).comp (splitLastEuc 4).toContinuousLinearMap
    let snd5 : Euc5 →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ Euc4 ℝ).comp (splitLastEuc 4).toContinuousLinearMap
    exact strip.hΨ_sm.comp
      ((hes_sm.comp fst5.contDiff.contMDiff.contMDiffOn fun _ hz => hz.1).prodMk
        snd5.contDiff.contMDiff.contMDiffOn)
      fun _ hz => ⟨Set.mem_univ _, hz.2⟩
  have hma : e_box ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M :=
    mem_maximalAtlas_of_contMDiffOn e_box hto_sm hinv_sm
  have hF_eq : ∀ z ∈ e_box.target, F (e_box.symm z) = (splitLastEuc 4 z).2 := fun z hz =>
    (strip.hΨ_inv (e.symm (splitLastEuc 4 z).1) (splitLastEuc 4 z).2 hz.2).2
  have hcv : ∀ z ∈ e_box.target, chartVec e_box X.toFun z =
      X.lieDeriv F (e_box.symm z) • joinLastEuc 4 (0, 1) := by
    intro z hz
    let u := (splitLastEuc 4 z).1
    let s := (splitLastEuc 4 z).2
    let y : {x : M // F x = c_mid} := e.symm u
    have hys : strip.Ψ (y, s) = e_box.symm z := rfl
    have hsrc : strip.Ψ (y, s) ∈ e_box.source := e_box.map_target hz
    have hd_flow := strip.hΨ_flow y s hz.2 e_box hma hsrc
    have hev : (fun τ => e_box (strip.Ψ (y, τ))) =ᶠ[𝓝 s] fun τ => joinLastEuc 4 (u, τ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hz.2] with τ hτ
      have hinv := strip.hΨ_inv y τ hτ
      change joinLastEuc 4 (e (strip.π_M4 (strip.Ψ (y, τ))), F (strip.Ψ (y, τ))) = joinLastEuc 4 (u, τ)
      rw [hinv.1, hinv.2, e.right_inv hz.1]
    have hd_lin : HasDerivAt (fun τ : ℝ => joinLastEuc 4 (u, τ)) (joinLastEuc 4 (0, 1)) s := by
      have h1 : HasDerivAt (fun τ : ℝ => (u, τ)) ((0 : Euc4), (1 : ℝ)) s :=
        (hasDerivAt_const s u).prodMk (hasDerivAt_id' s)
      exact (joinLastEuc 4).hasFDerivAt.comp_hasDerivAt s h1
    have huniq := (hd_lin.congr_of_eventuallyEq hev).unique hd_flow
    rw [hys, e_box.right_inv hz] at huniq
    have hpos : 0 < X.lieDeriv F (e_box.symm z) := by
      have hm := strip.hΨ_mem y s hz.2; exact hX_pos _ hm.1 hm.2
    have hmul := congrArg (fun w : Euc5 => X.lieDeriv F (e_box.symm z) • w) huniq.symm
    change X.lieDeriv F (e_box.symm z) • ((X.lieDeriv F (e_box.symm z))⁻¹ • chartVec e_box X.toFun z) =
        X.lieDeriv F (e_box.symm z) • joinLastEuc 4 (0, 1) at hmul
    rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul] at hmul
    exact hmul
  exact ⟨hto_sm, hinv_sm, hma, hF_eq, hcv⟩

/-- Along any positive-collinear curve of `X` strictly inside `(a_lo, b_hi)`, the strip projection
`strip.π_M4` is constant. -/
theorem w2_swarm_escape_strip_collinear_proj
    {M : Type*} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} {hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F}
    {X : SmoothVectorField 5 M} (hnn : ∀ x, 0 ≤ X.lieDeriv F x)
    {a_lo c_mid b_hi : ℝ} {hreg : ∀ x : M, F x = c_mid → ¬ IsCriticalPt 5 F x}
    (strip : W2SwarmStripProduct5D F hF X a_lo c_mid b_hi hreg)
    (hX_pos : ∀ x : M, a_lo < F x → F x < b_hi → 0 < X.lieDeriv F x)
    {a b : ℝ} (hab : a ≤ b) {γ : ℝ → M} (hγ : IsPosCollinearCurve X γ a b)
    (ha : a_lo < F (γ a)) (hb : F (γ b) < b_hi) :
    strip.π_M4 (γ a) = strip.π_M4 (γ b) := by
  let _ := regularLevelChartedSpace hF hreg
  let _ := (regular_level_is_smooth_4manifold hF hreg).1
  have hmono := isPosCollinearCurve_monotoneOn hγ hF hnn
  have hmem : ∀ t ∈ Set.Icc a b, a_lo < F (γ t) ∧ F (γ t) < b_hi := fun t ht =>
    ⟨lt_of_lt_of_le ha (hmono ⟨le_rfl, hab⟩ ht ht.1),
     lt_of_le_of_lt (hmono ht ⟨hab, le_rfl⟩ ht.2) hb⟩
  have hπ_cont : ContinuousOn (fun t => strip.π_M4 (γ t)) (Set.Icc a b) :=
    strip.hπ_sm.continuousOn.comp hγ.1 hmem
  -- Show `E := {t ∈ Icc a b | strip.π_M4 (γ t) = strip.π_M4 (γ a)}` is clopen in `Icc a b` (or max-time)!
  by_contra hne
  let E : Set ℝ := {t ∈ Set.Icc a b | strip.π_M4 (γ t) = strip.π_M4 (γ a)}
  have hE_cl : IsClosed E :=
    hπ_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hE_cpt : IsCompact E := isCompact_Icc.of_isClosed_subset hE_cl fun _ hx => hx.1
  obtain ⟨t₀, ht₀E, ht₀_max⟩ := hE_cpt.exists_isMaxOn ⟨a, ⟨le_rfl, hab⟩, rfl⟩ continuousOn_id
  have ht₀_lt : t₀ < b := lt_of_le_of_ne ht₀E.1.2 fun hEq => hne (by rw [← hEq]; exact ht₀E.2.symm)
  -- Pick a chart `e` of `M4` at `strip.π_M4 (γ t₀)` and lift to `e_box`:
  let y₀ := strip.π_M4 (γ t₀)
  let e := chartAt Euc4 y₀
  have he_ma : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ {x : M // F x = c_mid} :=
    IsManifold.chart_mem_maximalAtlas y₀
  let e_box := w2SwarmEscapeProductChart strip e he_ma
  obtain ⟨_, _, hbox_ma, _, hbox_cv⟩ := w2SwarmEscapeProductChart_props strip hX_pos e he_ma
  have ht₀_src : γ t₀ ∈ e_box.source := ⟨hmem t₀ ht₀E.1, mem_chart_source Euc4 y₀⟩
  obtain ⟨r_o, hr_o_pos, hr_o_sub⟩ := Metric.isOpen_iff.mp e_box.open_source (γ t₀) ht₀_src
  obtain ⟨δ_raw, hδraw_pos, hδraw_sub⟩ := Metric.continuousWithinAt_iff.mp (hγ.1 t₀ ht₀E.1) r_o hr_o_pos
  let δ : ℝ := δ_raw / 2
  have hδ_pos : 0 < δ := half_pos hδraw_pos
  have hδ_src : ∀ t ∈ Set.Icc t₀ (min b (t₀ + δ)), γ t ∈ e_box.source := fun t ht => by
    have ht_cc : t ∈ Set.Icc a b := ⟨ht₀E.1.1.trans ht.1, ht.2.trans (min_le_left _ _)⟩
    have hdist : dist t t₀ < δ_raw := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      have : t ≤ t₀ + δ := ht.2.trans (min_le_right _ _)
      dsimp [δ] at this; linarith
    exact hr_o_sub (Metric.mem_ball.mpr (hδraw_sub ht_cc hdist))
  let t₁ : ℝ := min b (t₀ + δ)
  have ht₁_gt : t₀ < t₁ := lt_min ht₀_lt (by linarith)
  have hd_zero : ∀ t ∈ Set.Ioo t₀ t₁, HasDerivAt (fun s => e (strip.π_M4 (γ s))) 0 t := by
    intro t ht
    have ht_ab : t ∈ Set.Ioo a b := ⟨lt_of_le_of_lt ht₀E.1.1 ht.1, lt_of_lt_of_le ht.2 (min_le_left _ _)⟩
    have ht_src : γ t ∈ e_box.source := hδ_src t ⟨ht.1.le, ht.2.le⟩
    obtain ⟨c, _, hc_d⟩ := hγ.2 t ht_ab
    have hd_box := hc_d e_box hbox_ma ht_src
    rw [hbox_cv (e_box (γ t)) (e_box.map_source ht_src), smul_smul] at hd_box
    have h1 := ((ContinuousLinearMap.fst ℝ Euc4 ℝ).comp (splitLastEuc 4).toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt t hd_box
    have hzero_v : ((ContinuousLinearMap.fst ℝ Euc4 ℝ).comp (splitLastEuc 4).toContinuousLinearMap)
        ((c * X.lieDeriv F (e_box.symm (e_box (γ t)))) • joinLastEuc 4 (0, 1)) = 0 := by
      simp [splitLastEuc_joinLastEuc]
    rw [hzero_v] at h1
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s _
    change e (strip.π_M4 (γ s)) = (splitLastEuc 4 (joinLastEuc 4 (e (strip.π_M4 (γ s)), F (γ s)))).1
    rw [splitLastEuc_joinLastEuc]
  have hcont_e : ContinuousOn (fun s => e (strip.π_M4 (γ s))) (Set.Icc t₀ t₁) :=
    e.continuousOn.comp (hπ_cont.mono fun s hs => ⟨ht₀E.1.1.trans hs.1, hs.2.trans (min_le_left _ _)⟩)
      fun s hs => (hδ_src s hs).2
  have he_eq : e (strip.π_M4 (γ t₁)) = e (strip.π_M4 (γ t₀)) := by
    ext j
    have hcont_j : ContinuousOn (fun s => (e (strip.π_M4 (γ s))) j) (Set.Icc t₀ t₁) :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_continuousOn hcont_e
    have hd_j : ∀ s ∈ Set.Ioo t₀ t₁, HasDerivAt (fun u => (e (strip.π_M4 (γ u))) j) 0 s := fun s hs => by
      have h := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt s (hd_zero s hs)
      rw [map_zero] at h
      exact h
    obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope (fun u => (e (strip.π_M4 (γ u))) j)
      (fun _ => 0) ht₁_gt hcont_j hd_j
    have hsub0 : (e (strip.π_M4 (γ t₁))) j - (e (strip.π_M4 (γ t₀))) j = 0 :=
      (div_eq_zero_iff.mp hslope.symm).resolve_right (by linarith)
    linarith
  have hπ_eq : strip.π_M4 (γ t₁) = strip.π_M4 (γ a) := by
    have h1 : strip.π_M4 (γ t₁) = strip.π_M4 (γ t₀) :=
      e.injOn (hδ_src t₁ ⟨ht₁_gt.le, le_rfl⟩).2 (hδ_src t₀ ⟨le_rfl, ht₁_gt.le⟩).2 he_eq
    exact h1.trans ht₀E.2
  have ht₁E : t₁ ∈ E := ⟨⟨ht₀E.1.1.trans ht₁_gt.le, min_le_left _ _⟩, hπ_eq⟩
  exact not_lt.mpr (ht₀_max ht₁E) ht₁_gt

end BoundedSpreadStrip

/-! ## Part 2 — Single-Ball Horizontal Collar Twist in Product Coordinates -/

section SingleBallTwist

/-- Packaged output of a single chart-ball horizontal collar twist on `M4 × (c_ht - r_ht, c_ht + r_ht)`. -/
structure W2SwarmEscapeSingleTwist5D
    {M : Type*} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} {hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F}
    {X : SmoothVectorField 5 M} {a_lo c_mid b_hi : ℝ}
    {hreg : ∀ x : M, F x = c_mid → ¬ IsCriticalPt 5 F x}
    (strip : W2SwarmStripProduct5D F hF X a_lo c_mid b_hi hreg)
    (e : OpenPartialHomeomorph {x : M // F x = c_mid} Euc4)
    (u₀ : Euc4) (ρ c_ht r_ht : ℝ) (v : Euc4) where
  Y_tw : SmoothVectorField 5 M
  Θ_s : ℝ → {x : M // F x = c_mid} → {x : M // F x = c_mid}
  Θ : {x : M // F x = c_mid} → {x : M // F x = c_mid}
  Θ_inv : {x : M // F x = c_mid} → {x : M // F x = c_mid}
  W_sp : SmoothCompactVF 4
  hY_lie : ∀ x, Y_tw.lieDeriv F x = 0
  hY_out_h : ∀ x, F x ∉ Set.Ioo (c_ht - r_ht) (c_ht + r_ht) → Y_tw.toFun x = 0
  hY_out_ball : ∀ x, a_lo < F x → F x < b_hi →
    strip.π_M4 x ∉ e.symm '' Metric.closedBall u₀ (3 * ρ / 2) → Y_tw.toFun x = 0
  hΘ_sm :
    let _ := regularLevelChartedSpace hF hreg
    ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Θ
  hΘinv_sm :
    let _ := regularLevelChartedSpace hF hreg
    ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Θ_inv
  hΘ_left : ∀ y, Θ_inv (Θ y) = y
  hΘ_right : ∀ y, Θ (Θ_inv y) = y
  hΘs_lo : ∀ s ≤ c_ht - r_ht, ∀ y, Θ_s s y = y
  hΘs_hi : ∀ s, c_ht + r_ht ≤ s → ∀ y, Θ_s s y = Θ y
  hΘs_out : ∀ s, ∀ y ∉ e.symm '' Metric.closedBall u₀ (3 * ρ / 2), Θ_s s y = y
  hΘs_in : ∀ s, ∀ u ∈ Metric.closedBall u₀ (3 * ρ / 2),
    Θ_s s (e.symm u) ∈ e.symm '' Metric.closedBall u₀ (3 * ρ / 2)
  hΘ_in_eq : ∀ u ∈ Metric.closedBall u₀ (3 * ρ / 2),
    Θ (e.symm u) = e.symm (W_sp.flow 1 u)
  hWsp_disp : ∀ u, ‖W_sp.flow 1 u - u‖ ≤ ‖v‖
  hWsp_in : ∀ u ∈ Metric.closedBall u₀ (3 * ρ / 2), W_sp.flow 1 u ∈ Metric.closedBall u₀ (3 * ρ / 2)
  hWsp_trans : ‖v‖ < ρ / 2 → ∀ u ∈ Metric.closedBall u₀ (ρ / 2), W_sp.flow 1 u = u + v
  hflow_deriv : ∀ (y : {x : M // F x = c_mid}) (s : ℝ), s ∈ Set.Ioo a_lo b_hi →
    ∀ e' ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M, strip.Ψ (Θ_s s y, s) ∈ e'.source →
      let X_new := X.add (Y_tw.smul (X.lieDeriv F) (X.contMDiff_lieDeriv hF))
      HasDerivAt (fun τ => e' (strip.Ψ (Θ_s τ y, τ)))
        ((X.lieDeriv F (strip.Ψ (Θ_s s y, s)))⁻¹ • chartVec e' X_new.toFun (e' (strip.Ψ (Θ_s s y, s)))) s

set_option maxHeartbeats 1200000 in
/-- **Single-Ball Horizontal Collar Twist (`w2_swarm_escape_single_ball_twist_5d`)**:
Lifts a Euclidean bump-translation flow on `closedBall u₀ (3*ρ/2) ⊆ e.target` into a compactly
supported horizontal perturbation `Y_tw` on `F⁻¹(c_ht - r_ht, c_ht + r_ht)` with exact closed-form
normalized integral curves `s ↦ strip.Ψ (Θ_s s y, s)`. -/
theorem w2_swarm_escape_single_ball_twist_5d
    {M : Type*} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} {hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F}
    {X : SmoothVectorField 5 M} {a_lo c_mid b_hi : ℝ}
    {hreg : ∀ x : M, F x = c_mid → ¬ IsCriticalPt 5 F x}
    (strip : W2SwarmStripProduct5D F hF X a_lo c_mid b_hi hreg)
    (hX_pos : ∀ x : M, a_lo < F x → F x < b_hi → 0 < X.lieDeriv F x)
    (e : OpenPartialHomeomorph {x : M // F x = c_mid} Euc4)
    (he_ma :
      let _ := regularLevelChartedSpace hF hreg
      let _ := (regular_level_is_smooth_4manifold hF hreg).1
      e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ {x : M // F x = c_mid})
    (u₀ : Euc4) {ρ : ℝ} (hρ : 0 < ρ)
    (hcb_2ρ : Metric.closedBall u₀ (2 * ρ) ⊆ e.target)
    {c_ht r_ht : ℝ} (hr_ht : 0 < r_ht)
    (hlo_ht : a_lo < c_ht - r_ht) (hhi_ht : c_ht + r_ht < b_hi)
    (v : Euc4) :
    Nonempty (W2SwarmEscapeSingleTwist5D strip e u₀ ρ c_ht r_ht v) := by
  classical
  let M4 := {x : M // F x = c_mid}
  let _ : ChartedSpace Euc4 M4 := regularLevelChartedSpace hF hreg
  let _ : IsManifold (𝓘(ℝ, Euc4)) ∞ M4 := (regular_level_is_smooth_4manifold hF hreg).1
  have he_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e e.source :=
    contMDiffOn_of_mem_maximalAtlas he_ma
  have hes_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e.symm e.target :=
    contMDiffOn_symm_of_mem_maximalAtlas he_ma
  obtain ⟨φ_ht, A_ht, hφ_cd, _, hφ_van, hA_deriv, hA_le, hA_ge, _⟩ :=
    exists_unit_integral_bump c_ht hr_ht
  obtain ⟨W_sp, _, hW_supp, hW_out, hW_in, hW_disp, hW_trans⟩ :=
    exists_bump_translation_flow_euc u₀ hρ v
  let e_box := w2SwarmEscapeProductChart strip e he_ma
  obtain ⟨hbox_sm, hboxs_sm, hbox_ma, hbox_F, hbox_cv⟩ :=
    w2SwarmEscapeProductChart_props strip hX_pos e he_ma
  -- Compact inner support `K_in ⊆ e_box.source`:
  let K_euc : Set Euc5 :=
    splitLastEuc 4 ⁻¹' (Metric.closedBall u₀ (3 * ρ / 2) ×ˢ Set.Icc (c_ht - r_ht) (c_ht + r_ht))
  have hKeuc_sub : K_euc ⊆ e_box.target := fun z hz =>
    ⟨hcb_2ρ (Metric.closedBall_subset_closedBall (by linarith) hz.1),
     ⟨lt_of_lt_of_le hlo_ht hz.2.1, lt_of_le_of_lt hz.2.2 hhi_ht⟩⟩
  have hKeuc_cpt : IsCompact K_euc := by
    have hEq : K_euc = joinLastEuc 4 '' (Metric.closedBall u₀ (3 * ρ / 2) ×ˢ Set.Icc (c_ht - r_ht) (c_ht + r_ht)) := by
      ext z; constructor
      · intro hz; exact ⟨splitLastEuc 4 z, hz, joinLastEuc_splitLastEuc 4 z⟩
      · rintro ⟨p, hp, rfl⟩
        show splitLastEuc 4 (joinLastEuc 4 p) ∈ Metric.closedBall u₀ (3 * ρ / 2) ×ˢ Set.Icc (c_ht - r_ht) (c_ht + r_ht)
        rwa [splitLastEuc_joinLastEuc]
    rw [hEq]
    exact ((isCompact_closedBall _ _).prod isCompact_Icc).image (joinLastEuc 4).continuous
  let K_in : Set M := e_box.symm '' K_euc
  have hKin_cpt : IsCompact K_in := hKeuc_cpt.image_of_continuousOn (hboxs_sm.continuousOn.mono hKeuc_sub)
  have hKin_sub : K_in ⊆ e_box.source := by
    rintro _ ⟨z, hz, rfl⟩; exact e_box.map_target (hKeuc_sub hz)
  obtain ⟨χ, W_χ, K_χ, hWχ_open, hKin_Wχ, _, hKχ_cpt, hKχ_sub, hχ_sm, _, hχ_one, hχ_zero⟩ :=
    exists_smooth_bump_on_compact_in_open (n := 5) hKin_cpt e_box.open_source hKin_sub
  -- Euclidean horizontal vector field `V_euc (u, s) = (φ_ht s • W_sp.V u, 0)`:
  let V_euc : Euc5 → Euc5 := fun z =>
    joinLastEuc 4 (φ_ht (splitLastEuc 4 z).2 • W_sp.V (splitLastEuc 4 z).1, 0)
  have hVeuc_cd : ContDiff ℝ ∞ V_euc :=
    (joinLastEuc 4).contDiff.comp
      (((hφ_cd.comp (contDiff_snd.comp (splitLastEuc 4).contDiff)).smul
        (W_sp.contDiff_V.comp (contDiff_fst.comp (splitLastEuc 4).contDiff))).prodMk contDiff_const)
  have hVeuc_zero_out : ∀ z, z ∉ K_euc → V_euc z = 0 := by
    intro z hz
    have hz' : ¬ ((splitLastEuc 4 z).1 ∈ Metric.closedBall u₀ (3 * ρ / 2) ∧
        (splitLastEuc 4 z).2 ∈ Set.Icc (c_ht - r_ht) (c_ht + r_ht)) := hz
    rw [not_and_or] at hz'
    have h0 : φ_ht (splitLastEuc 4 z).2 • W_sp.V (splitLastEuc 4 z).1 = 0 := by
      rcases hz' with hu | hs
      · rw [W_sp.vanish_outside _ (by rwa [hW_supp]), smul_zero]
      · have hs' : (splitLastEuc 4 z).2 ∉ Set.Ioo (c_ht - r_ht) (c_ht + r_ht) :=
          fun h => hs (Set.Ioo_subset_Icc_self h)
        rw [hφ_van _ hs', zero_smul]
    dsimp only [V_euc]; rw [h0]; exact map_zero (joinLastEuc 4)
  let Y_tw : SmoothVectorField 5 M :=
    SmoothVectorField.pushforwardChart e_box hbox_sm hboxs_sm V_euc hVeuc_cd χ hχ_sm K_χ
      hKχ_cpt.isClosed hKχ_sub hχ_zero
  -- Pointwise vanishing of `Y_tw` outside `K_in`:
  have hY_zero_out_Kin : ∀ x ∉ K_in, Y_tw.toFun x = 0 := by
    intro x hx
    by_cases hxe : x ∈ e_box.source
    · have hex : e_box x ∉ K_euc := fun h => hx ⟨e_box x, h, e_box.left_inv hxe⟩
      change (if h : x ∈ e_box.source then
        χ x • (e_box.left_inv h ▸
          (mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e_box.symm (e_box x) (V_euc (e_box x)) :
            TangentSpace (𝓘(ℝ, Euc5)) (e_box.symm (e_box x))))
        else 0) = 0
      simp only [hxe, ↓reduceDIte, hVeuc_zero_out _ hex]
      have hmf0 : mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e_box.symm (e_box x) (0 : TangentSpace (𝓘(ℝ, Euc5)) (e_box x)) = 0 :=
        map_zero _
      have hcast0 : ∀ {w₁ w₂ : M} (heq : w₁ = w₂),
          (heq ▸ (0 : TangentSpace (𝓘(ℝ, Euc5)) w₁) : TangentSpace (𝓘(ℝ, Euc5)) w₂) = 0 := by
        intro w₁ w₂ heq; subst heq; rfl
      rw [show (0 : Euc5) = (0 : TangentSpace (𝓘(ℝ, Euc5)) (e_box x)) from rfl, hmf0, hcast0, smul_zero]
    · exact SmoothVectorField.pushforwardChart_eq_zero_of_not_mem _ _ _ _ _ _ _ _ _ _ _
        fun h => hxe (hKχ_sub h)
  -- `Y_tw.lieDeriv F x = 0` everywhere!
  have hY_lie : ∀ x : M, Y_tw.lieDeriv F x = 0 := by
    intro x
    by_cases hxe : x ∈ e_box.source
    · rw [SmoothVectorField.lieDeriv_pushforwardChart _ _ _ _ _ _ _ _ _ _ _ hF hxe]
      have hfd_eq : fderiv ℝ (F ∘ e_box.symm) (e_box x) =
          (ContinuousLinearMap.snd ℝ Euc4 ℝ).comp (splitLastEuc 4).toContinuousLinearMap := by
        have hev : (F ∘ e_box.symm) =ᶠ[𝓝 (e_box x)] fun z => (splitLastEuc 4 z).2 :=
          Filter.eventually_of_mem (e_box.open_target.mem_nhds (e_box.map_source hxe)) fun z hz => hbox_F z hz
        rw [hev.fderiv_eq]
        exact ((ContinuousLinearMap.snd ℝ Euc4 ℝ).comp (splitLastEuc 4).toContinuousLinearMap).hasFDerivAt.fderiv
      rw [hfd_eq]
      change χ x * (splitLastEuc 4 (joinLastEuc 4 (φ_ht (splitLastEuc 4 (e_box x)).2 • W_sp.V (splitLastEuc 4 (e_box x)).1, 0))).2 = 0
      rw [splitLastEuc_joinLastEuc, mul_zero]
    · unfold SmoothVectorField.lieDeriv
      rw [hY_zero_out_Kin x fun h => hxe (hKin_sub h), map_zero]
  -- Exact `chartVec e_box Y_tw.toFun z = V_euc z` on `e_box.target`:
  have hY_cv : ∀ z ∈ e_box.target, chartVec e_box Y_tw.toFun z = V_euc z := by
    intro z hz
    by_cases hzK : z ∈ K_euc
    · have hx : e_box.symm z ∈ e_box.source := e_box.map_target hz
      have hxK : e_box.symm z ∈ K_in := ⟨z, hzK, rfl⟩
      have hχ1 : χ (e_box.symm z) = 1 := hχ_one _ (hKin_Wχ hxK)
      -- Compute `chartVec e_box Y_tw.toFun z` directly from `pushforwardChart`:
      have hcast : ∀ {w₁ w₂ : M} (heq : w₁ = w₂) (u : TangentSpace (𝓘(ℝ, Euc5)) w₁),
          mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e_box w₂ (heq ▸ u) =
            mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e_box w₁ u := by
        intro w₁ w₂ heq; subst heq; intro u; rfl
      change mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e_box (e_box.symm z) (Y_tw.toFun (e_box.symm z)) = V_euc z
      have hraw : Y_tw.toFun (e_box.symm z) =
          χ (e_box.symm z) • (e_box.left_inv hx ▸
            (mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e_box.symm (e_box (e_box.symm z)) (V_euc (e_box (e_box.symm z))) :
              TangentSpace (𝓘(ℝ, Euc5)) (e_box.symm (e_box (e_box.symm z))))) := by
        change (if h : e_box.symm z ∈ e_box.source then _ else 0) = _
        simp only [hx, ↓reduceDIte]
      rw [hraw, hχ1, one_smul, hcast (e_box.left_inv hx), e_box.right_inv hz]
      have hes_diff : MDifferentiableAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e_box.symm z :=
        (hboxs_sm.contMDiffAt (e_box.open_target.mem_nhds hz)).mdifferentiableAt (by simp)
      have he_diff : MDifferentiableAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e_box (e_box.symm z) :=
        (hbox_sm.contMDiffAt (e_box.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
      have hcomp := mfderiv_comp z he_diff hes_diff
      have h1 : (mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e_box (e_box.symm z)
          (mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e_box.symm z (V_euc z)) : Euc5) =
          (mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) (e_box ∘ e_box.symm) z (V_euc z) : Euc5) :=
        (congrArg (fun L => L (V_euc z)) hcomp).symm
      rw [h1]
      have hev_id : (e_box ∘ e_box.symm) =ᶠ[𝓝 z] id :=
        Filter.eventually_of_mem (e_box.open_target.mem_nhds hz) fun w hw => e_box.right_inv hw
      have hmf_id : mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) (e_box ∘ e_box.symm) z =
          ContinuousLinearMap.id ℝ Euc5 := by
        rw [hev_id.mfderiv_eq]; exact mfderiv_id
      rw [hmf_id]; rfl
    · have hx_out : e_box.symm z ∉ K_in := by
        rintro ⟨w, hw, hEq⟩
        have hzw := e_box.symm.injOn (hKeuc_sub hw) hz hEq
        exact hzK (hzw ▸ hw)
      unfold chartVec
      rw [hY_zero_out_Kin _ hx_out, map_zero, map_zero, hVeuc_zero_out z hzK]
  -- Define `Θ_s`, `Θ`, `Θ_inv` on `M4`:
  let K4 : Set M4 := e.symm '' Metric.closedBall u₀ (3 * ρ / 2)
  have hK4_cpt : IsCompact K4 :=
    (isCompact_closedBall _ _).image_of_continuousOn
      (hes_sm.continuousOn.mono fun _ hu => hcb_2ρ (Metric.closedBall_subset_closedBall (by linarith) hu))
  let flowM4 : ℝ → M4 → M4 := fun t y =>
    if hy : y ∈ e.source ∧ e y ∈ Metric.closedBall u₀ (3 * ρ / 2) then
      e.symm (W_sp.flow t (e y))
    else y
  have hflowM4_in : ∀ t, ∀ u ∈ Metric.closedBall u₀ (3 * ρ / 2),
      flowM4 t (e.symm u) = e.symm (W_sp.flow t u) := fun t u hu => by
    have hut : u ∈ e.target := hcb_2ρ (Metric.closedBall_subset_closedBall (by linarith) hu)
    have hcond : e.symm u ∈ e.source ∧ e (e.symm u) ∈ Metric.closedBall u₀ (3 * ρ / 2) :=
      ⟨e.map_target hut, by rwa [e.right_inv hut]⟩
    dsimp only [flowM4]
    rw [dite_eq_left hcond, e.right_inv hut]
  have hflowM4_out : ∀ t, ∀ y ∉ K4, flowM4 t y = y := fun t y hy => by
    have hnot : ¬ (y ∈ e.source ∧ e y ∈ Metric.closedBall u₀ (3 * ρ / 2)) := fun h =>
      hy ⟨e y, h.2, e.left_inv h.1⟩
    dsimp only [flowM4]
    exact dite_eq_right hnot
  have hflowM4_sm : ∀ t : ℝ, ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (flowM4 t) := by
    intro t y
    by_cases hyK : y ∈ K4
    · rcases hyK with ⟨u, hu, rfl⟩
      have hu2 : u ∈ Metric.ball u₀ (2 * ρ) :=
        Metric.closedBall_subset_ball (by linarith) hu
      let U4 : Set M4 := e.source ∩ e ⁻¹' Metric.ball u₀ (2 * ρ)
      have hU4_open : IsOpen U4 := e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
      have hyU4 : e.symm u ∈ U4 := by
        have hut := hcb_2ρ (Metric.ball_subset_closedBall hu2)
        refine ⟨e.map_target hut, ?_⟩
        show e (e.symm u) ∈ Metric.ball u₀ (2 * ρ)
        rwa [e.right_inv hut]
      have hev : flowM4 t =ᶠ[𝓝 (e.symm u)] fun w => e.symm (W_sp.flow t (e w)) := by
        filter_upwards [hU4_open.mem_nhds hyU4] with w hw
        by_cases hwc : e w ∈ Metric.closedBall u₀ (3 * ρ / 2)
        · simp only [flowM4, hw.1, hwc, and_self, ↓reduceDIte]
        · simp only [flowM4, hw.1, hwc, and_false, ↓reduceDIte]
          rw [hW_out t (e w) hwc, e.left_inv hw.1]
      refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
      have hfl_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (fun z : Euc4 => W_sp.flow t z) :=
        (W_sp.contDiff_flow t).contMDiff
      have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (fun w => W_sp.flow t (e w)) (e.symm u) :=
        (hfl_sm (e (e.symm u))).comp (e.symm u) (he_sm.contMDiffAt (e.open_source.mem_nhds hyU4.1))
      have hwt : W_sp.flow t (e (e.symm u)) ∈ e.target := by
        rw [e.right_inv (hcb_2ρ (Metric.ball_subset_closedBall hu2))]
        exact hcb_2ρ (Metric.closedBall_subset_closedBall (by linarith) (hW_in t u hu))
      exact (hes_sm.contMDiffAt (e.open_target.mem_nhds hwt)).comp (e.symm u) h1
    · refine contMDiffAt_id.congr_of_eventuallyEq ?_
      filter_upwards [hK4_cpt.isClosed.isOpen_compl.mem_nhds hyK] with w hw
      exact hflowM4_out t w hw
  have hflowM4_add : ∀ s t y, flowM4 s (flowM4 t y) = flowM4 (s + t) y := fun s t y => by
    by_cases hyK : y ∈ K4
    · rcases hyK with ⟨u, hu, rfl⟩
      rw [hflowM4_in t u hu, hflowM4_in s (W_sp.flow t u) (hW_in t u hu),
        hflowM4_in (s + t) u hu, W_sp.flow_add]
    · rw [hflowM4_out t y hyK, hflowM4_out s y hyK, hflowM4_out (s + t) y hyK]
  have hflowM4_zero : ∀ y, flowM4 0 y = y := fun y => by
    by_cases hyK : y ∈ K4
    · rcases hyK with ⟨u, hu, rfl⟩
      rw [hflowM4_in 0 u hu, W_sp.flow_zero]
    · exact hflowM4_out 0 y hyK
  let Θ_s : ℝ → M4 → M4 := fun s y => flowM4 (A_ht s) y
  let Θ : M4 → M4 := flowM4 1
  let Θ_inv : M4 → M4 := flowM4 (-1)
  -- Check `hY_out_h` and `hY_out_ball`:
  have hY_out_h : ∀ x, F x ∉ Set.Ioo (c_ht - r_ht) (c_ht + r_ht) → Y_tw.toFun x = 0 := by
    intro x hx
    by_cases hxe : x ∈ e_box.source
    · have hF_val : (splitLastEuc 4 (e_box x)).2 = F x := by
        have := hbox_F (e_box x) (e_box.map_source hxe); rwa [e_box.left_inv hxe] at this
      have hV0 : V_euc (e_box x) = 0 := by
        dsimp only [V_euc]; rw [hF_val, hφ_van _ hx, zero_smul]; exact map_zero (joinLastEuc 4)
      change (if h : x ∈ e_box.source then
        χ x • (e_box.left_inv h ▸
          (mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e_box.symm (e_box x) (V_euc (e_box x)) :
            TangentSpace (𝓘(ℝ, Euc5)) (e_box.symm (e_box x))))
        else 0) = 0
      simp only [hxe, ↓reduceDIte, hV0]
      have hmf0 : mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e_box.symm (e_box x) (0 : TangentSpace (𝓘(ℝ, Euc5)) (e_box x)) = 0 :=
        map_zero _
      have hcast0 : ∀ {w₁ w₂ : M} (heq : w₁ = w₂),
          (heq ▸ (0 : TangentSpace (𝓘(ℝ, Euc5)) w₁) : TangentSpace (𝓘(ℝ, Euc5)) w₂) = 0 := by
        intro w₁ w₂ heq; subst heq; rfl
      rw [show (0 : Euc5) = (0 : TangentSpace (𝓘(ℝ, Euc5)) (e_box x)) from rfl, hmf0, hcast0, smul_zero]
    · exact hY_zero_out_Kin x fun h => hxe (hKin_sub h)
  have hY_out_ball : ∀ x, a_lo < F x → F x < b_hi → strip.π_M4 x ∉ K4 → Y_tw.toFun x = 0 := by
    intro x hlo hhi hnot
    refine hY_zero_out_Kin x ?_
    rintro ⟨z, hz, rfl⟩
    apply hnot
    have hinv := strip.hΨ_inv (e.symm (splitLastEuc 4 z).1) (splitLastEuc 4 z).2 (hKeuc_sub hz).2
    change strip.π_M4 (strip.Ψ (e.symm (splitLastEuc 4 z).1, (splitLastEuc 4 z).2)) ∈ K4
    rw [hinv.1]
    exact ⟨(splitLastEuc 4 z).1, hz.1, rfl⟩
  -- Exact flow derivative `hflow_deriv`:
  have hflow_deriv : ∀ (y : M4) (s : ℝ), s ∈ Set.Ioo a_lo b_hi →
      ∀ e' ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M, strip.Ψ (Θ_s s y, s) ∈ e'.source →
        let X_new := X.add (Y_tw.smul (X.lieDeriv F) (X.contMDiff_lieDeriv hF))
        HasDerivAt (fun τ => e' (strip.Ψ (Θ_s τ y, τ)))
          ((X.lieDeriv F (strip.Ψ (Θ_s s y, s)))⁻¹ • chartVec e' X_new.toFun (e' (strip.Ψ (Θ_s s y, s)))) s := by
    intro y s hs e' he' hsrc' X_new
    by_cases hyK : y ∈ K4
    · rcases hyK with ⟨u, hu, rfl⟩
      have hΘ_eq : ∀ τ, Θ_s τ (e.symm u) = e.symm (W_sp.flow (A_ht τ) u) := fun τ =>
        hflowM4_in (A_ht τ) u hu
      let γ : ℝ → M := fun τ => strip.Ψ (Θ_s τ (e.symm u), τ)
      let z_c : ℝ → Euc5 := fun τ => joinLastEuc 4 (W_sp.flow (A_ht τ) u, τ)
      have hz_tgt : ∀ τ ∈ Set.Ioo a_lo b_hi, z_c τ ∈ e_box.target := fun τ hτ => by
        change splitLastEuc 4 (joinLastEuc 4 (W_sp.flow (A_ht τ) u, τ)) ∈ e.target ×ˢ Set.Ioo a_lo b_hi
        rw [splitLastEuc_joinLastEuc]
        exact ⟨hcb_2ρ (Metric.closedBall_subset_closedBall (by linarith) (hW_in (A_ht τ) u hu)), hτ⟩
      have hγ_eq : ∀ τ ∈ Set.Ioo a_lo b_hi, γ τ = e_box.symm (z_c τ) := fun τ _ => by
        change strip.Ψ (Θ_s τ (e.symm u), τ) = strip.Ψ (e.symm (splitLastEuc 4 (z_c τ)).1, (splitLastEuc 4 (z_c τ)).2)
        rw [hΘ_eq τ]; dsimp only [z_c]; rw [splitLastEuc_joinLastEuc]
      have hzc_deriv : HasDerivAt z_c
          (joinLastEuc 4 (φ_ht s • W_sp.V (W_sp.flow (A_ht s) u), 1)) s := by
        have hd_w : HasDerivAt (fun τ => W_sp.flow (A_ht τ) u) (φ_ht s • W_sp.V (W_sp.flow (A_ht s) u)) s :=
          (W_sp.flow_hasDerivAt (A_ht s) u).scomp s (hA_deriv s)
        exact (joinLastEuc 4).hasFDerivAt.comp_hasDerivAt s (hd_w.prodMk (hasDerivAt_id' s))
      have hpos_s : 0 < X.lieDeriv F (γ s) := by
        have hm := strip.hΨ_mem (Θ_s s (e.symm u)) s hs
        exact hX_pos _ hm.1 hm.2
      have hvec_box : joinLastEuc 4 (φ_ht s • W_sp.V (W_sp.flow (A_ht s) u), 1) =
          (X.lieDeriv F (γ s))⁻¹ • chartVec e_box X_new.toFun (z_c s) := by
        have hcv_new : chartVec e_box X_new.toFun (z_c s) =
            chartVec e_box X.toFun (z_c s) + X.lieDeriv F (γ s) • chartVec e_box Y_tw.toFun (z_c s) := by
          unfold chartVec
          change mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e_box (e_box.symm (z_c s))
            (X.toFun (e_box.symm (z_c s)) + X.lieDeriv F (e_box.symm (z_c s)) • Y_tw.toFun (e_box.symm (z_c s))) = _
          rw [map_add, map_smul, ← hγ_eq s hs]
          rfl
        rw [hcv_new, hbox_cv (z_c s) (hz_tgt s hs), hY_cv (z_c s) (hz_tgt s hs), ← hγ_eq s hs,
          smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hpos_s.ne', one_smul, one_smul]
        dsimp only [V_euc, z_c]
        rw [splitLastEuc_joinLastEuc, ← map_add]
        congr 1; ext <;> simp [add_comm]
      rw [hvec_box] at hzc_deriv
      -- Push derivative through smooth transition `e' ∘ e_box.symm` at `z_c s`:
      have hγs_box : γ s ∈ e_box.source := hγ_eq s hs ▸ e_box.map_target (hz_tgt s hs)
      have he's_diff : MDifferentiableAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e' (e_box.symm (z_c s)) := by
        rw [← hγ_eq s hs]
        exact ((contMDiffOn_of_mem_maximalAtlas he').contMDiffAt (e'.open_source.mem_nhds hsrc')).mdifferentiableAt (by simp)
      have hboxs_diff : MDifferentiableAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e_box.symm (z_c s) :=
        (hboxs_sm.contMDiffAt (e_box.open_target.mem_nhds (hz_tgt s hs))).mdifferentiableAt (by simp)
      have htr_diff : DifferentiableAt ℝ (e' ∘ e_box.symm) (z_c s) :=
        mdifferentiableAt_iff_differentiableAt.mp (he's_diff.comp (z_c s) hboxs_diff)
      have hchain := htr_diff.hasFDerivAt.comp_hasDerivAt s hzc_deriv
      have hev_tr : ((e' ∘ e_box.symm) ∘ z_c) =ᶠ[𝓝 s] fun τ => e' (γ τ) := by
        filter_upwards [isOpen_Ioo.mem_nhds hs] with τ hτ
        change e' (e_box.symm (z_c τ)) = e' (γ τ); rw [hγ_eq τ hτ]
      have hchain' := hchain.congr_of_eventuallyEq hev_tr.symm
      have htr_vec : fderiv ℝ (e' ∘ e_box.symm) (z_c s) (chartVec e_box X_new.toFun (z_c s)) =
          chartVec e' X_new.toFun (e' (γ s)) := by
        have hbox_diff : MDifferentiableAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e_box (γ s) :=
          (hbox_sm.contMDiffAt (e_box.open_source.mem_nhds hγs_box)).mdifferentiableAt (by simp)
        have htr_mdiff : MDifferentiableAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) (e' ∘ e_box.symm) (e_box (γ s)) := by
          rw [hγ_eq s hs, e_box.right_inv (hz_tgt s hs)]; exact he's_diff.comp (z_c s) hboxs_diff
        have hzc_eq : z_c s = e_box (γ s) := by rw [hγ_eq s hs, e_box.right_inv (hz_tgt s hs)]
        have h1 : (fderiv ℝ (e' ∘ e_box.symm) (z_c s) (chartVec e_box X_new.toFun (z_c s)) : Euc5) =
            (mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) (e' ∘ e_box.symm) (e_box (γ s))
              (mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e_box (γ s) (X_new.toFun (γ s))) : Euc5) := by
          rw [hzc_eq, mfderiv_model_eq_fderiv]; unfold chartVec; rw [e_box.left_inv hγs_box]; rfl
        rw [h1]
        have hcomp_eq := mfderiv_comp (γ s) htr_mdiff hbox_diff
        have h2 : (mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) (e' ∘ e_box.symm) (e_box (γ s))
            (mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e_box (γ s) (X_new.toFun (γ s))) : Euc5) =
            (mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ((e' ∘ e_box.symm) ∘ e_box) (γ s) (X_new.toFun (γ s)) : Euc5) :=
          (congrArg (fun L => L (X_new.toFun (γ s))) hcomp_eq).symm
        rw [h2]
        have hev_e' : ((e' ∘ e_box.symm) ∘ e_box) =ᶠ[𝓝 (γ s)] e' :=
          Filter.eventually_of_mem (e_box.open_source.mem_nhds hγs_box) fun w hw => by
            change e' (e_box.symm (e_box w)) = e' w; rw [e_box.left_inv hw]
        rw [hev_e'.mfderiv_eq]
        unfold chartVec; rw [e'.left_inv hsrc']; rfl
      rw [map_smul, htr_vec] at hchain'
      exact hchain'
    · have hΘ_const : ∀ τ, Θ_s τ y = y := fun τ => hflowM4_out (A_ht τ) y hyK
      have hsrc_y : strip.Ψ (y, s) ∈ e'.source := by rwa [hΘ_const s] at hsrc'
      have hd_base := strip.hΨ_flow y s hs e' he' hsrc_y
      have hY0 : Y_tw.toFun (strip.Ψ (y, s)) = 0 := by
        have hm := strip.hΨ_mem y s hs
        have hinv := (strip.hΨ_inv y s hs).1
        exact hY_out_ball _ hm.1 hm.2 (by rwa [hinv])
      have hXnew_eq : chartVec e' X_new.toFun (e' (strip.Ψ (y, s))) =
          chartVec e' X.toFun (e' (strip.Ψ (y, s))) := by
        unfold chartVec
        rw [e'.left_inv hsrc_y]
        change tangentSpaceCastModel (𝓘(ℝ, Euc5)) _ (mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e' (strip.Ψ (y, s))
          (X.toFun (strip.Ψ (y, s)) + X.lieDeriv F (strip.Ψ (y, s)) • Y_tw.toFun (strip.Ψ (y, s)))) = _
        rw [hY0, smul_zero, add_zero]
      have hfn_eq : (fun τ => e' (strip.Ψ (Θ_s τ y, τ))) = fun τ => e' (strip.Ψ (y, τ)) := by
        funext τ; rw [hΘ_const τ]
      rw [hfn_eq, hΘ_const s, hXnew_eq]
      exact hd_base
  exact ⟨{
    Y_tw := Y_tw
    Θ_s := Θ_s
    Θ := Θ
    Θ_inv := Θ_inv
    W_sp := W_sp
    hY_lie := hY_lie
    hY_out_h := hY_out_h
    hY_out_ball := hY_out_ball
    hΘ_sm := hflowM4_sm 1
    hΘinv_sm := hflowM4_sm (-1)
    hΘ_left := fun y => by change flowM4 (-1) (flowM4 1 y) = y; rw [hflowM4_add, neg_add_cancel, hflowM4_zero]
    hΘ_right := fun y => by change flowM4 1 (flowM4 (-1) y) = y; rw [hflowM4_add, add_neg_cancel, hflowM4_zero]
    hΘs_lo := fun s hs y => by dsimp only [Θ_s]; rw [hA_le s hs, hflowM4_zero]
    hΘs_hi := fun s hs y => by dsimp only [Θ_s]; rw [hA_ge s hs]
    hΘs_out := fun s y hy => hflowM4_out (A_ht s) y hy
    hΘs_in := fun s u hu => by dsimp only [Θ_s]; rw [hflowM4_in _ u hu]; exact ⟨_, hW_in _ u hu, rfl⟩
    hΘ_in_eq := fun u hu => hflowM4_in 1 u hu
    hWsp_disp := fun u => by simpa using hW_disp 1 u
    hWsp_in := fun u hu => hW_in 1 u hu
    hWsp_trans := fun hv u hu => by simpa using hW_trans hv 1 ⟨zero_le_one, le_rfl⟩ u hu
    hflow_deriv := hflow_deriv }⟩

end SingleBallTwist

/-! ## Part 3 — Finite-Cover Shell Codimension-2 Separation in `M4 × (h_lo, h_hi)` -/

section FiniteShellSeparation

/-- Positive separation distance between two disjoint compact sets in any metric space. -/
private lemma exists_pos_dist_of_disjoint_compact {α : Type*} [MetricSpace α] {K₁ K₂ : Set α}
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) (hdisj : Disjoint K₁ K₂) :
    ∃ δ > 0, ∀ u ∈ K₁, ∀ w ∈ K₂, δ ≤ dist u w := by
  by_cases h1 : K₁.Nonempty
  · by_cases h2 : K₂.Nonempty
    · have hcont : Continuous (fun p : α × α => dist p.1 p.2) :=
        continuous_fst.dist continuous_snd
      obtain ⟨p₀, hp₀, hmin⟩ := (hK₁.prod hK₂).exists_isMinOn (h1.prod h2) hcont.continuousOn
      have hne : p₀.1 ≠ p₀.2 := fun hEq => Set.disjoint_left.mp hdisj hp₀.1 (hEq ▸ hp₀.2)
      exact ⟨dist p₀.1 p₀.2, dist_pos.mpr hne, fun u hu w hw => hmin (show (u, w) ∈ K₁ ×ˢ K₂ from ⟨hu, hw⟩)⟩
    · rw [Set.not_nonempty_iff_eq_empty] at h2
      exact ⟨1, zero_lt_one, fun _ _ w hw => (h2 ▸ hw).elim⟩
  · rw [Set.not_nonempty_iff_eq_empty] at h1
    exact ⟨1, zero_lt_one, fun u hu => (h1 ▸ hu).elim⟩

/-- Packaged output of finite-cover codimension-2 separation inside an open shell `U_shell ⊆ M4`
and height layer `(h_lo, h_hi)`. -/
structure W2SwarmEscapeFiniteShellSep5D
    {M : Type*} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} {hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F}
    {X : SmoothVectorField 5 M} {a_lo c_mid b_hi : ℝ}
    {hreg : ∀ x : M, F x = c_mid → ¬ IsCriticalPt 5 F x}
    (strip : W2SwarmStripProduct5D F hF X a_lo c_mid b_hi hreg)
    (U_shell K_tgt P_avoid : Set {x : M // F x = c_mid})
    {m₁ m₂ A B : ℕ}
    (α : Fin A → Euc m₁ → {x : M // F x = c_mid}) (KA : Fin A → Set (Euc m₁))
    (β : Fin B → Euc m₂ → {x : M // F x = c_mid}) (KB : Fin B → Set (Euc m₂))
    (h_lo h_hi : ℝ) where
  Y_shell : SmoothVectorField 5 M
  C_shell : Set {x : M // F x = c_mid}
  Θ_shell : {x : M // F x = c_mid} → {x : M // F x = c_mid}
  Θ_inv : {x : M // F x = c_mid} → {x : M // F x = c_mid}
  Φ_shell : ℝ → {x : M // F x = c_mid} → {x : M // F x = c_mid}
  δ_b : ℝ
  hδb_pos : 0 < δ_b
  hδb_lt : h_lo + δ_b < h_hi - δ_b
  hC_cpt : IsCompact C_shell
  hC_sub : C_shell ⊆ U_shell
  hY_lie : ∀ x, Y_shell.lieDeriv F x = 0
  hY_out_h : ∀ x, F x ∉ Set.Ioo (h_lo + δ_b) (h_hi - δ_b) → Y_shell.toFun x = 0
  hY_out_C : ∀ x, a_lo < F x → F x < b_hi → strip.π_M4 x ∉ C_shell → Y_shell.toFun x = 0
  hΘ_sm :
    let _ := regularLevelChartedSpace hF hreg
    ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Θ_shell
  hΘinv_sm :
    let _ := regularLevelChartedSpace hF hreg
    ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Θ_inv
  hΘ_left : ∀ y, Θ_inv (Θ_shell y) = y
  hΘ_right : ∀ y, Θ_shell (Θ_inv y) = y
  hΘ_out : ∀ y ∉ C_shell, Θ_shell y = y
  hΘ_in : ∀ y ∈ C_shell, Θ_shell y ∈ C_shell
  hΦ_lo : ∀ s ≤ h_lo + δ_b, ∀ y, Φ_shell s y = y
  hΦ_hi : ∀ s, h_hi - δ_b ≤ s → ∀ y, Φ_shell s y = Θ_shell y
  hΦ_out : ∀ s, ∀ y ∉ C_shell, Φ_shell s y = y
  hΦ_in : ∀ s, ∀ y ∈ C_shell, Φ_shell s y ∈ C_shell
  hflow_deriv : ∀ (y : {x : M // F x = c_mid}) (s : ℝ), s ∈ Set.Ioo a_lo b_hi →
    ∀ e' ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M, strip.Ψ (Φ_shell s y, s) ∈ e'.source →
      let X_new := X.add (Y_shell.smul (X.lieDeriv F) (X.contMDiff_lieDeriv hF))
      HasDerivAt (fun τ => e' (strip.Ψ (Φ_shell τ y, τ)))
        ((X.lieDeriv F (strip.Ψ (Φ_shell s y, s)))⁻¹ • chartVec e' X_new.toFun (e' (strip.Ψ (Φ_shell s y, s)))) s
  hdisj : Disjoint (Θ_shell '' (⋃ i : Fin A, α i '' KA i))
    (P_avoid ∪ (K_tgt ∩ ⋃ j : Fin B, β j '' KB j))

set_option maxHeartbeats 1800000 in
/-- **Finite-Cover Shell Codimension-2 Separation (`w2_swarm_escape_finite_shell_sep_5d`)**:
Separates finitely many `m₁`-dimensional smooth compact pieces `α i '' KA i` from finitely many
`m₂`-dimensional smooth compact pieces `β j '' KB j` (`m₁ + m₂ < 4`) inside a compact target
`K_tgt ⊆ U_shell` while keeping `α i '' KA i` disjoint from a compact already-cleared set `P_avoid`,
via a horizontal perturbation supported in `strip.Ψ '' (C_shell ×ˢ [h_lo + δ_b, h_hi - δ_b])` with
`C_shell ⊆ U_shell` compact! -/
theorem w2_swarm_escape_finite_shell_sep_5d
    {M : Type*} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} {hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F}
    {X : SmoothVectorField 5 M} {a_lo c_mid b_hi : ℝ}
    {hreg : ∀ x : M, F x = c_mid → ¬ IsCriticalPt 5 F x}
    (strip : W2SwarmStripProduct5D F hF X a_lo c_mid b_hi hreg)
    (hX_pos : ∀ x : M, a_lo < F x → F x < b_hi → 0 < X.lieDeriv F x)
    {U_shell K_tgt P_avoid : Set {x : M // F x = c_mid}}
    (hUshell_open : IsOpen U_shell) (hKtgt_cpt : IsCompact K_tgt) (hKtgt_sub : K_tgt ⊆ U_shell)
    (hP_cpt : IsCompact P_avoid)
    {m₁ m₂ A B : ℕ} (hdim : m₁ + m₂ < 4)
    {α : Fin A → Euc m₁ → {x : M // F x = c_mid}} {KA UA : Fin A → Set (Euc m₁)}
    (hKA_cpt : ∀ i, IsCompact (KA i)) (hUA_open : ∀ i, IsOpen (UA i)) (hKA_sub : ∀ i, KA i ⊆ UA i)
    (hα_sm :
      let _ := regularLevelChartedSpace hF hreg
      ∀ i, ContMDiffOn (𝓘(ℝ, Euc m₁)) (𝓘(ℝ, Euc4)) ∞ (α i) (UA i))
    {β : Fin B → Euc m₂ → {x : M // F x = c_mid}} {KB UB : Fin B → Set (Euc m₂)}
    (hKB_cpt : ∀ j, IsCompact (KB j)) (hUB_open : ∀ j, IsOpen (UB j)) (hKB_sub : ∀ j, KB j ⊆ UB j)
    (hβ_sm :
      let _ := regularLevelChartedSpace hF hreg
      ∀ j, ContMDiffOn (𝓘(ℝ, Euc m₂)) (𝓘(ℝ, Euc4)) ∞ (β j) (UB j))
    (hdisj_init : Disjoint (⋃ i : Fin A, α i '' KA i) P_avoid)
    {h_lo h_hi : ℝ} (ha_lo : a_lo < h_lo) (hlo_hi : h_lo < h_hi) (hhi_b : h_hi < b_hi) :
    Nonempty (W2SwarmEscapeFiniteShellSep5D strip U_shell K_tgt P_avoid α KA β KB h_lo h_hi) := by
  classical
  let M4 := {x : M // F x = c_mid}
  let _ : ChartedSpace Euc4 M4 := regularLevelChartedSpace hF hreg
  let _ : IsManifold (𝓘(ℝ, Euc4)) ∞ M4 := (regular_level_is_smooth_4manifold hF hreg).1
  -- Step 1: Cover each `S_j := KB j ∩ (β j)⁻¹' K_tgt` by finitely many small 4D chart balls inside `U_shell`!
  have hloc_cov : ∀ (j : Fin B) (y : Euc m₂), y ∈ KB j → β j y ∈ K_tgt →
      ∃ (e : OpenPartialHomeomorph M4 Euc4) (u₀ : Euc4) (ρ r_y : ℝ),
        0 < ρ ∧ 0 < r_y ∧
        e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M4 ∧
        Metric.closedBall u₀ (2 * ρ) ⊆ e.target ∧
        e.symm '' Metric.closedBall u₀ (2 * ρ) ⊆ U_shell ∧
        Metric.closedBall y r_y ⊆ UB j ∧
        (∀ y' ∈ Metric.closedBall y r_y, β j y' ∈ e.source ∧ dist (e (β j y')) u₀ ≤ ρ / 4) := by
    intro j y hyKB hyK
    have hyUB : y ∈ UB j := hKB_sub j hyKB
    let e := chartAt Euc4 (β j y)
    have he_ma : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M4 := IsManifold.chart_mem_maximalAtlas _
    have hβ_src : β j y ∈ e.source := mem_chart_source Euc4 (β j y)
    let u₀ : Euc4 := e (β j y)
    have hopen_u : IsOpen (e.target ∩ e.symm ⁻¹' U_shell) :=
      e.continuousOn_symm.isOpen_inter_preimage e.open_target hUshell_open
    have hu₀_mem : u₀ ∈ e.target ∩ e.symm ⁻¹' U_shell := by
      refine ⟨e.map_source hβ_src, ?_⟩
      change e.symm (e (β j y)) ∈ U_shell
      rw [e.left_inv hβ_src]
      exact hKtgt_sub hyK
    obtain ⟨ρ_big, hρbig_pos, hρbig_sub⟩ := Metric.isOpen_iff.mp hopen_u u₀ hu₀_mem
    let ρ : ℝ := ρ_big / 3
    have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
    have hcb_2ρ : Metric.closedBall u₀ (2 * ρ) ⊆ e.target ∩ e.symm ⁻¹' U_shell :=
      (Metric.closedBall_subset_ball (by dsimp [ρ]; linarith)).trans hρbig_sub
    let V_y : Set (Euc m₂) := UB j ∩ (β j) ⁻¹' (e.source ∩ e ⁻¹' Metric.ball u₀ (ρ / 4))
    have hVy_open : IsOpen V_y :=
      (hβ_sm j).continuousOn.isOpen_inter_preimage (hUB_open j)
        (e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball)
    have hy_Vy : y ∈ V_y := ⟨hyUB, hβ_src, by change e (β j y) ∈ Metric.ball u₀ (ρ / 4); exact Metric.mem_ball_self (by positivity)⟩
    obtain ⟨r_big, hrbig_pos, hrbig_sub⟩ := Metric.isOpen_iff.mp hVy_open y hy_Vy
    let r_y : ℝ := r_big / 2
    have hry_pos : 0 < r_y := half_pos hrbig_pos
    have hcb_ry : Metric.closedBall y r_y ⊆ V_y :=
      (Metric.closedBall_subset_ball (by dsimp [r_y]; linarith)).trans hrbig_sub
    refine ⟨e, u₀, ρ, r_y, hρ_pos, hry_pos, he_ma, hcb_2ρ.trans Set.inter_subset_left,
      ?_, hcb_ry.trans Set.inter_subset_left, fun y' hy' => ⟨(hcb_ry hy').2.1, (Metric.mem_ball.mp (hcb_ry hy').2.2).le⟩⟩
    rintro _ ⟨u, hu, rfl⟩; exact (hcb_2ρ hu).2
  have hfin_cov_j : ∀ j : Fin B,
      ∃ (N_j : ℕ) (e_j : Fin N_j → OpenPartialHomeomorph M4 Euc4)
        (u₀_j : Fin N_j → Euc4) (ρ_j : Fin N_j → ℝ) (D_j : Fin N_j → Set (Euc m₂)),
        (∀ l, 0 < ρ_j l) ∧
        (∀ l, IsCompact (D_j l)) ∧
        (∀ l, D_j l ⊆ UB j) ∧
        (KB j ∩ (β j) ⁻¹' K_tgt ⊆ ⋃ l : Fin N_j, D_j l) ∧
        (∀ l, e_j l ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M4) ∧
        (∀ l, Metric.closedBall (u₀_j l) (2 * ρ_j l) ⊆ (e_j l).target) ∧
        (∀ l, (e_j l).symm '' Metric.closedBall (u₀_j l) (2 * ρ_j l) ⊆ U_shell) ∧
        (∀ l, ∀ y' ∈ D_j l, β j y' ∈ (e_j l).source ∧ dist (e_j l (β j y')) (u₀_j l) ≤ ρ_j l / 4) := by
    intro j
    let S_j : Set (Euc m₂) := KB j ∩ (β j) ⁻¹' K_tgt
    have hSj_cl : IsClosed S_j := by
      have hEq : S_j = KB j ∩ (KB j ∩ (β j) ⁻¹' K_tgt) := by ext y; simp [S_j]
      have hcont : ContinuousOn (β j) (KB j) := (hβ_sm j).continuousOn.mono (hKB_sub j)
      exact hcont.preimage_isClosed_of_isClosed (hKB_cpt j).isClosed hKtgt_cpt.isClosed
    have hSj_cpt : IsCompact S_j := (hKB_cpt j).of_isClosed_subset hSj_cl Set.inter_subset_left
    have hcov_ball : S_j ⊆ ⋃ y : S_j,
        Metric.ball y.1 (Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hloc_cov j y.1 y.2.1 y.2.2))))) := by
      intro y hy
      refine Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self ?_⟩
      exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hloc_cov j y hy.1 hy.2))))).2.1
    obtain ⟨S_fin, hSfin_cov⟩ := hSj_cpt.elim_finite_subcover
      (fun y : S_j => Metric.ball y.1 (Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hloc_cov j y.1 y.2.1 y.2.2))))))
      (fun _ => Metric.isOpen_ball) hcov_ball
    let eS := S_fin.equivFin
    let pick : Fin S_fin.card → S_j := fun l => (eS.symm l).1
    refine ⟨S_fin.card,
      fun l => Classical.choose (hloc_cov j (pick l).1 (pick l).2.1 (pick l).2.2),
      fun l => Classical.choose (Classical.choose_spec (hloc_cov j (pick l).1 (pick l).2.1 (pick l).2.2)),
      fun l => Classical.choose (Classical.choose_spec (Classical.choose_spec (hloc_cov j (pick l).1 (pick l).2.1 (pick l).2.2))),
      fun l => Metric.closedBall (pick l).1
        (Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hloc_cov j (pick l).1 (pick l).2.1 (pick l).2.2))))),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro l; exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hloc_cov j (pick l).1 (pick l).2.1 (pick l).2.2))))).1
    · intro l; exact isCompact_closedBall _ _
    · intro l; exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hloc_cov j (pick l).1 (pick l).2.1 (pick l).2.2))))).2.2.2.2.2.1
    · intro y hy
      rcases Set.mem_iUnion₂.mp (hSfin_cov hy) with ⟨y₀, hy₀S, hy_ball⟩
      refine Set.mem_iUnion.mpr ⟨eS ⟨y₀, hy₀S⟩, ?_⟩
      have hp : pick (eS ⟨y₀, hy₀S⟩) = y₀ := by simp [pick]
      rw [hp]; exact Metric.ball_subset_closedBall hy_ball
    · intro l; exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hloc_cov j (pick l).1 (pick l).2.1 (pick l).2.2))))).2.2.1
    · intro l; exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hloc_cov j (pick l).1 (pick l).2.1 (pick l).2.2))))).2.2.2.1
    · intro l; exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hloc_cov j (pick l).1 (pick l).2.1 (pick l).2.2))))).2.2.2.2.1
    · intro l; exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hloc_cov j (pick l).1 (pick l).2.1 (pick l).2.2))))).2.2.2.2.2.2
  choose N_j e_j u₀_j ρ_j D_j hρ_j hD_cpt_j hD_sub_j hS_cov_j he_ma_j hcb_2ρ_j hU_2ρ_j hD_map_j using hfin_cov_j
  -- Flatten `Σ j : Fin B, Fin (N_j j)` into `Fin N`:
  let idxEquiv : (Σ j : Fin B, Fin (N_j j)) ≃ Fin (Fintype.card (Σ j : Fin B, Fin (N_j j))) :=
    Fintype.equivFin (Σ j : Fin B, Fin (N_j j))
  let N : ℕ := Fintype.card (Σ j : Fin B, Fin (N_j j))
  let jOf : Fin N → Fin B := fun k => (idxEquiv.symm k).1
  let lOf : (k : Fin N) → Fin (N_j (jOf k)) := fun k => (idxEquiv.symm k).2
  let e_k : Fin N → OpenPartialHomeomorph M4 Euc4 := fun k => e_j (jOf k) (lOf k)
  let u₀_k : Fin N → Euc4 := fun k => u₀_j (jOf k) (lOf k)
  let ρ_k : Fin N → ℝ := fun k => ρ_j (jOf k) (lOf k)
  let D_k : Fin N → Set (Euc m₂) := fun k => D_j (jOf k) (lOf k)
  have hρk_pos : ∀ k : Fin N, 0 < ρ_k k := fun k => hρ_j (jOf k) (lOf k)
  have hDk_cpt : ∀ k : Fin N, IsCompact (D_k k) := fun k => hD_cpt_j (jOf k) (lOf k)
  have hDk_sub : ∀ k : Fin N, D_k k ⊆ UB (jOf k) := fun k => hD_sub_j (jOf k) (lOf k)
  have hek_ma : ∀ k : Fin N, e_k k ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M4 := fun k => he_ma_j (jOf k) (lOf k)
  have hcbk : ∀ k : Fin N, Metric.closedBall (u₀_k k) (2 * ρ_k k) ⊆ (e_k k).target := fun k => hcb_2ρ_j (jOf k) (lOf k)
  have hUk : ∀ k : Fin N, (e_k k).symm '' Metric.closedBall (u₀_k k) (2 * ρ_k k) ⊆ U_shell := fun k => hU_2ρ_j (jOf k) (lOf k)
  have hDk_map : ∀ k : Fin N, ∀ y' ∈ D_k k, β (jOf k) y' ∈ (e_k k).source ∧ dist (e_k k (β (jOf k) y')) (u₀_k k) ≤ ρ_k k / 4 :=
    fun k => hD_map_j (jOf k) (lOf k)
  have hcov_all : (K_tgt ∩ ⋃ j : Fin B, β j '' KB j) ⊆ ⋃ k : Fin N, β (jOf k) '' D_k k := by
    rintro x ⟨hxK, hxB⟩
    rcases Set.mem_iUnion.mp hxB with ⟨j, y, hyKB, rfl⟩
    rcases Set.mem_iUnion.mp (hS_cov_j j ⟨hyKB, hxK⟩) with ⟨l, hl⟩
    let k : Fin N := idxEquiv ⟨j, l⟩
    refine Set.mem_iUnion.mpr ⟨k, y, ?_, ?_⟩
    · have hk : idxEquiv.symm k = ⟨j, l⟩ := idxEquiv.symm_apply_apply ⟨j, l⟩
      change y ∈ D_j (idxEquiv.symm k).1 (idxEquiv.symm k).2; rw [hk]; exact hl
    · have hk : idxEquiv.symm k = ⟨j, l⟩ := idxEquiv.symm_apply_apply ⟨j, l⟩
      change β (idxEquiv.symm k).1 y = β j y; rw [hk]
  -- Step 2: Disjoint height sub-layers strictly inside `(h_lo, h_hi)`!
  let Δ : ℝ := h_hi - h_lo
  have hΔ_pos : 0 < Δ := sub_pos.mpr hlo_hi
  have hN1_pos : (0 : ℝ) < (N + 1 : ℝ) := by positivity
  let step : ℝ := Δ / (N + 1 : ℝ)
  have hstep_pos : 0 < step := div_pos hΔ_pos hN1_pos
  let δ_b : ℝ := step / 4
  have hδb_pos : 0 < δ_b := by dsimp [δ_b]; positivity
  have hδb_lt : h_lo + δ_b < h_hi - δ_b := by
    have h1 : (1 : ℝ) ≤ (N + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le N)
    have hle : step ≤ Δ := by dsimp [step]; rw [div_le_iff₀ hN1_pos]; nlinarith
    dsimp [δ_b, Δ] at *; linarith
  let cut_s : ℕ → ℝ := fun n => h_lo + step * ((n : ℝ) + 1 / 2)
  let c_k : Fin N → ℝ := fun k => h_lo + step * ((k.1 : ℝ) + 1)
  have hcut0_gt : h_lo + δ_b < cut_s 0 := by dsimp [cut_s, δ_b]; linarith
  have hcutN_lt : cut_s N < h_hi - δ_b := by
    have hsum : step * ((N : ℝ) + 1) = Δ := div_mul_cancel₀ Δ hN1_pos.ne'
    dsimp [cut_s, δ_b, Δ] at *; linarith
  let r_tw : ℝ := step / 6
  have hrtw_pos : 0 < r_tw := by dsimp [r_tw]; positivity
  have hck_lo' : ∀ k : Fin N, cut_s k.1 + r_tw < c_k k - r_tw := fun k => by
    dsimp [cut_s, c_k, r_tw]; linarith
  have hck_hi' : ∀ k : Fin N, c_k k + r_tw < cut_s (k.1 + 1) - r_tw := fun k => by
    dsimp [cut_s, c_k, r_tw]; push_cast; linarith
  have hcut_mono : StrictMono cut_s := fun n₁ n₂ h12 => by
    dsimp [cut_s]
    have hcast : (n₁ : ℝ) < (n₂ : ℝ) := by exact_mod_cast h12
    nlinarith
  -- Step 3: Finite induction over `n ≤ N`!
  have hind : ∀ n : ℕ, n ≤ N →
      ∃ (Y_n : SmoothVectorField 5 M) (C_n : Set M4) (Θ_n Θ_inv_n : M4 → M4) (Φ_n : ℝ → M4 → M4),
        IsCompact C_n ∧ C_n ⊆ U_shell ∧
        (∀ x, Y_n.lieDeriv F x = 0) ∧
        (∀ x, F x ∉ Set.Ioo (h_lo + δ_b) (cut_s n) → Y_n.toFun x = 0) ∧
        (∀ x, a_lo < F x → F x < b_hi → strip.π_M4 x ∉ C_n → Y_n.toFun x = 0) ∧
        ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Θ_n ∧
        ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Θ_inv_n ∧
        (∀ y, Θ_inv_n (Θ_n y) = y) ∧
        (∀ y, Θ_n (Θ_inv_n y) = y) ∧
        (∀ y ∉ C_n, Θ_n y = y) ∧
        (∀ y ∈ C_n, Θ_n y ∈ C_n) ∧
        (∀ s ≤ h_lo + δ_b, ∀ y, Φ_n s y = y) ∧
        (∀ s, cut_s n - r_tw ≤ s → ∀ y, Φ_n s y = Θ_n y) ∧
        (∀ s, ∀ y ∉ C_n, Φ_n s y = y) ∧
        (∀ s, ∀ y ∈ C_n, Φ_n s y ∈ C_n) ∧
        (∀ (y : M4) (s : ℝ), s ∈ Set.Ioo a_lo b_hi →
          ∀ e' ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M, strip.Ψ (Φ_n s y, s) ∈ e'.source →
            let X_new := X.add (Y_n.smul (X.lieDeriv F) (X.contMDiff_lieDeriv hF))
            HasDerivAt (fun τ => e' (strip.Ψ (Φ_n τ y, τ)))
              ((X.lieDeriv F (strip.Ψ (Φ_n s y, s)))⁻¹ • chartVec e' X_new.toFun (e' (strip.Ψ (Φ_n s y, s)))) s) ∧
        Disjoint (Θ_n '' (⋃ i : Fin A, α i '' KA i))
          (P_avoid ∪ ⋃ (l : Fin N) (_ : l.1 < n), β (jOf l) '' D_k l) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨SmoothVectorField.zero, ∅, id, id, fun _ y => y,
        isCompact_empty, Set.empty_subset _,
        fun x => by unfold SmoothVectorField.lieDeriv SmoothVectorField.zero; exact map_zero _,
        fun _ _ => rfl, fun _ _ _ _ => rfl,
        contMDiff_id, contMDiff_id, fun _ => rfl, fun _ => rfl,
        fun _ _ => rfl, fun _ h => h.elim,
        fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ h => h.elim,
        ?_, ?_⟩
      · intro y s hs e' he' hsrc' X_new
        have hXeq : chartVec e' X_new.toFun (e' (strip.Ψ (y, s))) = chartVec e' X.toFun (e' (strip.Ψ (y, s))) := by
          unfold chartVec; rw [e'.left_inv hsrc']
          change tangentSpaceCastModel (𝓘(ℝ, Euc5)) _ (mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e' (strip.Ψ (y, s))
            (X.toFun (strip.Ψ (y, s)) + X.lieDeriv F (strip.Ψ (y, s)) • (0 : TangentSpace (𝓘(ℝ, Euc5)) (strip.Ψ (y, s))))) = _
          rw [smul_zero, add_zero]
        rw [hXeq]; exact strip.hΨ_flow y s hs e' he' hsrc'
      · simp only [Set.image_id, Nat.not_lt_zero, Set.iUnion_of_empty, Set.iUnion_empty, Set.union_empty]
        exact hdisj_init
    | succ n ih =>
      intro hn_le
      have hn_lt : n < N := Nat.lt_of_succ_le hn_le
      let k : Fin N := ⟨n, hn_lt⟩
      obtain ⟨Y_n, C_n, Θ_n, Θ_inv_n, Φ_n, hCn_cpt, hCn_sub, hYn_lie, hYn_h, hYn_C,
        hΘn_sm, hΘn_inv_sm, hΘn_left, hΘn_right, hΘn_out, hΘn_in,
        hΦn_lo, hΦn_hi, hΦn_out, hΦn_in, hΦn_deriv, hdisj_n⟩ := ih (Nat.le_of_succ_le hn_le)
      -- Current compact sets `A_n` and `P_n`:
      let α_n : Fin A → Euc m₁ → M4 := fun i u => Θ_n (α i u)
      have hαn_sm : ∀ i, ContMDiffOn (𝓘(ℝ, Euc m₁)) (𝓘(ℝ, Euc4)) ∞ (α_n i) (UA i) := fun i =>
        hΘn_sm.comp_contMDiffOn (hα_sm i)
      let A_n : Set M4 := ⋃ i : Fin A, α_n i '' KA i
      have hAn_eq : A_n = Θ_n '' (⋃ i : Fin A, α i '' KA i) := by
        ext y; simp [A_n, α_n]
      have hAn_cpt : IsCompact A_n :=
        isCompact_iUnion fun i => (hKA_cpt i).image_of_continuousOn ((hαn_sm i).continuousOn.mono (hKA_sub i))
      let P_n : Set M4 := P_avoid ∪ ⋃ (l : Fin N) (_ : l.1 < n), β (jOf l) '' D_k l
      have hPn_cpt : IsCompact P_n :=
        hP_cpt.union (isCompact_iUnion fun l => isCompact_iUnion fun _ =>
          (hDk_cpt l).image_of_continuousOn ((hβ_sm (jOf l)).continuousOn.mono (hDk_sub l)))
      have hdisj_AP : Disjoint A_n P_n := by rw [hAn_eq]; exact hdisj_n
      -- Pull `A_n` and `P_n` into `e_k k`-coordinates to get positive distance margin `δ_margin`:
      let K_ball_32 : Set M4 := (e_k k).symm '' Metric.closedBall (u₀_k k) (3 * ρ_k k / 2)
      let K_ball_2 : Set M4 := (e_k k).symm '' Metric.closedBall (u₀_k k) (2 * ρ_k k)
      have hes_k : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (e_k k).symm (e_k k).target :=
        contMDiffOn_symm_of_mem_maximalAtlas (hek_ma k)
      have he_k_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (e_k k) (e_k k).source :=
        contMDiffOn_of_mem_maximalAtlas (hek_ma k)
      have hKb32_cpt : IsCompact K_ball_32 :=
        (isCompact_closedBall _ _).image_of_continuousOn
          (hes_k.continuousOn.mono fun _ hu => hcbk k (Metric.closedBall_subset_closedBall (by linarith [hρk_pos k]) hu))
      have hKb2_cpt : IsCompact K_ball_2 :=
        (isCompact_closedBall _ _).image_of_continuousOn (hes_k.continuousOn.mono (hcbk k))
      have hKb32_src : K_ball_32 ⊆ (e_k k).source := by
        rintro _ ⟨u, hu, rfl⟩; exact (e_k k).map_target (hcbk k (Metric.closedBall_subset_closedBall (by linarith [hρk_pos k]) hu))
      have hKb2_src : K_ball_2 ⊆ (e_k k).source := by
        rintro _ ⟨u, hu, rfl⟩; exact (e_k k).map_target (hcbk k hu)
      let A_in : Set Euc4 := (e_k k) '' (A_n ∩ K_ball_32)
      let P_in : Set Euc4 := (e_k k) '' (P_n ∩ K_ball_2)
      have hAin_cpt : IsCompact A_in :=
        (hAn_cpt.inter_right hKb32_cpt.isClosed).image_of_continuousOn
          (he_k_sm.continuousOn.mono (Set.inter_subset_right.trans hKb32_src))
      have hPin_cpt : IsCompact P_in :=
        (hPn_cpt.inter_right hKb2_cpt.isClosed).image_of_continuousOn
          (he_k_sm.continuousOn.mono (Set.inter_subset_right.trans hKb2_src))
      have hdisj_in : Disjoint A_in P_in := by
        rw [Set.disjoint_left]
        rintro u ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hEq⟩
        have hx_eq : x₁ = x₂ := (e_k k).injOn (hKb32_src hx₁.2) (hKb2_src hx₂.2) hEq.symm
        exact Set.disjoint_left.mp hdisj_AP hx₁.1 (hx_eq ▸ hx₂.1)
      obtain ⟨δ_m, hδm_pos, hδm_dist⟩ := exists_pos_dist_of_disjoint_compact hAin_cpt hPin_cpt hdisj_in
      -- Apply `exists_small_translation_disjoint_fin_of_sum_lt` with `ε := min (ρ_k k / 4) δ_m`!
      let ε_v : ℝ := min (ρ_k k / 4) δ_m
      have hεv_pos : 0 < ε_v := lt_min (by linarith [hρk_pos k]) hδm_pos
      let f₁ : Euc m₂ → Euc4 := fun y => e_k k (β (jOf k) y)
      let U₁ : Set (Euc m₂) := UB (jOf k) ∩ (β (jOf k)) ⁻¹' (e_k k).source
      have hU₁_open : IsOpen U₁ := (hβ_sm (jOf k)).continuousOn.isOpen_inter_preimage (hUB_open (jOf k)) (e_k k).open_source
      have hDk_U₁ : D_k k ⊆ U₁ := fun y hy => ⟨hDk_sub k hy, (hDk_map k y hy).1⟩
      have hf₁_diff : DifferentiableOn ℝ f₁ (D_k k) := by
        have hsm : ContMDiffOn (𝓘(ℝ, Euc m₂)) (𝓘(ℝ, Euc4)) ∞ f₁ U₁ :=
          he_k_sm.comp ((hβ_sm (jOf k)).mono Set.inter_subset_left) fun _ hy => hy.2
        exact ((contMDiffOn_iff_contDiffOn.mp hsm).differentiableOn (by simp)).mono hDk_U₁
      let f₂ : Fin A → Euc m₁ → Euc4 := fun i x => e_k k (α_n i x)
      let U₂ : Fin A → Set (Euc m₁) := fun i => UA i ∩ (α_n i) ⁻¹' (e_k k).source
      have hU₂_open : ∀ i, IsOpen (U₂ i) := fun i =>
        (hαn_sm i).continuousOn.isOpen_inter_preimage (hUA_open i) (e_k k).open_source
      have hf₂_diff : ∀ i : Fin A, DifferentiableOn ℝ (f₂ i) (U₂ i) := fun i => by
        have hsm : ContMDiffOn (𝓘(ℝ, Euc m₁)) (𝓘(ℝ, Euc4)) ∞ (f₂ i) (U₂ i) :=
          he_k_sm.comp ((hαn_sm i).mono Set.inter_subset_left) fun _ hx => hx.2
        exact (contMDiffOn_iff_contDiffOn.mp hsm).differentiableOn (by simp)
      obtain ⟨w, hw_norm, hw_disj⟩ := exists_small_translation_disjoint_fin_of_sum_lt
        (show m₂ + m₁ < 4 by omega) hf₁_diff hf₂_diff hεv_pos
      let v_k : Euc4 := -w
      have hvk_norm : ‖v_k‖ < ε_v := by simpa [v_k] using hw_norm
      have hvk_ρ4 : ‖v_k‖ < ρ_k k / 4 := lt_of_lt_of_le hvk_norm (min_le_left _ _)
      have hvk_δm : ‖v_k‖ < δ_m := lt_of_lt_of_le hvk_norm (min_le_right _ _)
      -- Build single-ball twist `tw` on `(c_k k - r_tw, c_k k + r_tw)`:
      have hck_a : a_lo < c_k k - r_tw := by
        have h0 : a_lo < h_lo + δ_b := by linarith
        have h1 : h_lo + δ_b < cut_s 0 := hcut0_gt
        have h2 : cut_s 0 ≤ cut_s k.1 := hcut_mono.monotone (Nat.zero_le _)
        linarith [hck_lo' k]
      have hck_b : c_k k + r_tw < b_hi := by
        have h1 : cut_s (k.1 + 1) ≤ cut_s N := hcut_mono.monotone (Nat.succ_le_of_lt k.2)
        linarith [hck_hi' k, hcutN_lt]
      obtain ⟨tw⟩ := w2_swarm_escape_single_ball_twist_5d strip hX_pos (e_k k) (hek_ma k)
        (u₀_k k) (hρk_pos k) (hcbk k) hrtw_pos hck_a hck_b v_k
      -- Glue `(Y_n, C_n, Θ_n, Φ_n)` with `tw`:
      let Y_next : SmoothVectorField 5 M := Y_n.add tw.Y_tw
      let C_next : Set M4 := C_n ∪ K_ball_32
      let Θ_next : M4 → M4 := tw.Θ ∘ Θ_n
      let Θ_inv_next : M4 → M4 := Θ_inv_n ∘ tw.Θ_inv
      let Φ_next : ℝ → M4 → M4 := fun s y => if s ≤ cut_s n then Φ_n s y else tw.Θ_s s (Θ_n y)
      have hCn_next_cpt : IsCompact C_next := hCn_cpt.union hKb32_cpt
      have hCn_next_sub : C_next ⊆ U_shell :=
        Set.union_subset hCn_sub ((Set.image_mono (Metric.closedBall_subset_closedBall (by linarith [hρk_pos k]))).trans (hUk k))
      have hYnext_lie : ∀ x, Y_next.lieDeriv F x = 0 := fun x => by
        dsimp only [Y_next]; rw [SmoothVectorField.lieDeriv_add, hYn_lie x, tw.hY_lie x, add_zero]
      have hYnext_h : ∀ x, F x ∉ Set.Ioo (h_lo + δ_b) (cut_s (n + 1)) → Y_next.toFun x = 0 := fun x hx => by
        have h1 : F x ∉ Set.Ioo (h_lo + δ_b) (cut_s n) := fun h =>
          hx ⟨h.1, lt_trans h.2 (hcut_mono (Nat.lt_succ_self n))⟩
        have h2 : F x ∉ Set.Ioo (c_k k - r_tw) (c_k k + r_tw) := fun h =>
          hx ⟨lt_trans (lt_of_lt_of_le hcut0_gt (hcut_mono.monotone (Nat.zero_le n))) (lt_trans (by linarith [hck_lo' k]) h.1),
              lt_trans h.2 (by linarith [hck_hi' k])⟩
        change Y_n.toFun x + tw.Y_tw.toFun x = 0
        rw [hYn_h x h1, tw.hY_out_h x h2, add_zero]
      have hYnext_C : ∀ x, a_lo < F x → F x < b_hi → strip.π_M4 x ∉ C_next → Y_next.toFun x = 0 := fun x h1 h2 hnot => by
        change Y_n.toFun x + tw.Y_tw.toFun x = 0
        rw [hYn_C x h1 h2 fun h => hnot (Or.inl h), tw.hY_out_ball x h1 h2 fun h => hnot (Or.inr h), add_zero]
      have hΘnext_out : ∀ y ∉ C_next, Θ_next y = y := fun y hy => by
        dsimp only [Θ_next, Function.comp_apply]
        rw [hΘn_out y fun h => hy (Or.inl h)]
        have htw_hi := tw.hΘs_hi (c_k k + r_tw) le_rfl y
        rw [← htw_hi]; exact tw.hΘs_out (c_k k + r_tw) y fun h => hy (Or.inr h)
      have hΘnext_in' : ∀ y ∈ C_next, Θ_next y ∈ C_next := fun y hy => by
        dsimp only [Θ_next, Function.comp_apply]
        by_cases h2 : Θ_n y ∈ K_ball_32
        · rcases h2 with ⟨u, hu, huEq⟩
          rw [← huEq, tw.hΘ_in_eq u hu]
          exact Or.inr ⟨tw.W_sp.flow 1 u, tw.hWsp_in u hu, rfl⟩
        · have htw_id : tw.Θ (Θ_n y) = Θ_n y := by
            rw [← tw.hΘs_hi (c_k k + r_tw) le_rfl (Θ_n y)]
            exact tw.hΘs_out (c_k k + r_tw) (Θ_n y) h2
          rw [htw_id]
          by_cases h1 : y ∈ C_n
          · exact Or.inl (hΘn_in y h1)
          · rw [hΘn_out y h1]; exact hy
      have hΦnext_lo : ∀ s ≤ h_lo + δ_b, ∀ y, Φ_next s y = y := fun s hs y => by
        have hle : s ≤ cut_s n := hs.trans (hcut0_gt.le.trans (hcut_mono.monotone (Nat.zero_le n)))
        dsimp only [Φ_next]; rw [ite_eq_left hle, hΦn_lo s hs y]
      have hΦnext_hi : ∀ s, cut_s (n + 1) - r_tw ≤ s → ∀ y, Φ_next s y = Θ_next y := fun s hs y => by
        have hgt : ¬ s ≤ cut_s n := by
          have : cut_s n < cut_s (n + 1) - r_tw := by dsimp [cut_s, r_tw]; push_cast; linarith
          linarith
        dsimp only [Φ_next, Θ_next, Function.comp_apply]
        rw [ite_eq_right hgt, tw.hΘs_hi s (by linarith [hck_hi' k]) (Θ_n y)]
      have hΦnext_out : ∀ s, ∀ y ∉ C_next, Φ_next s y = y := fun s y hy => by
        dsimp only [Φ_next]; split_ifs
        · exact hΦn_out s y fun h => hy (Or.inl h)
        · rw [hΘn_out y fun h => hy (Or.inl h)]
          exact tw.hΘs_out s y fun h => hy (Or.inr h)
      have hΦnext_in : ∀ s, ∀ y ∈ C_next, Φ_next s y ∈ C_next := fun s y hy => by
        dsimp only [Φ_next]; split_ifs
        · by_cases h1 : y ∈ C_n
          · exact Or.inl (hΦn_in s y h1)
          · rw [hΦn_out s y h1]; exact hy
        · by_cases h2 : Θ_n y ∈ K_ball_32
          · rcases h2 with ⟨u, hu, huEq⟩
            rw [← huEq]; exact Or.inr (tw.hΘs_in s u hu)
          · rw [tw.hΘs_out s (Θ_n y) h2]
            by_cases h1 : y ∈ C_n
            · exact Or.inl (hΘn_in y h1)
            · rw [hΘn_out y h1]; exact hy
      -- Flow derivative of `Φ_next` at all `s ∈ (a_lo, b_hi)`:
      have hΦnext_deriv : ∀ (y : M4) (s : ℝ), s ∈ Set.Ioo a_lo b_hi →
          ∀ e' ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M, strip.Ψ (Φ_next s y, s) ∈ e'.source →
            let X_new := X.add (Y_next.smul (X.lieDeriv F) (X.contMDiff_lieDeriv hF))
            HasDerivAt (fun τ => e' (strip.Ψ (Φ_next τ y, τ)))
              ((X.lieDeriv F (strip.Ψ (Φ_next s y, s)))⁻¹ • chartVec e' X_new.toFun (e' (strip.Ψ (Φ_next s y, s)))) s := by
        intro y s hs e' he' hsrc' X_new
        by_cases hlt : s < cut_s n
        · have hΦ_ev : (fun τ => e' (strip.Ψ (Φ_next τ y, τ))) =ᶠ[𝓝 s] fun τ => e' (strip.Ψ (Φ_n τ y, τ)) :=
            Filter.eventually_of_mem (isOpen_Iio.mem_nhds hlt) fun τ (hτ : τ < cut_s n) => by simp [Φ_next, hτ.le]
          have hΦs : Φ_next s y = Φ_n s y := by simp [Φ_next, hlt.le]
          have hsrc_n : strip.Ψ (Φ_n s y, s) ∈ e'.source := by rwa [← hΦs]
          have htw0 : tw.Y_tw.toFun (strip.Ψ (Φ_n s y, s)) = 0 := by
            apply tw.hY_out_h
            rw [(strip.hΨ_inv (Φ_n s y) s hs).2]
            intro hmem; linarith [hck_lo' k, hmem.1]
          have hcv_eq : chartVec e' X_new.toFun (e' (strip.Ψ (Φ_n s y, s))) =
              chartVec e' (X.add (Y_n.smul (X.lieDeriv F) (X.contMDiff_lieDeriv hF))).toFun (e' (strip.Ψ (Φ_n s y, s))) := by
            unfold chartVec; rw [e'.left_inv hsrc_n]
            change tangentSpaceCastModel (𝓘(ℝ, Euc5)) _ (mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e' (strip.Ψ (Φ_n s y, s))
              (X.toFun _ + X.lieDeriv F _ • (Y_n.toFun _ + tw.Y_tw.toFun _))) = _
            rw [htw0, add_zero]; rfl
          rw [hΦs, hcv_eq]
          exact (hΦn_deriv y s hs e' he' hsrc_n).congr_of_eventuallyEq hΦ_ev
        · by_cases hgt : cut_s n < s
          · have hΦ_ev : (fun τ => e' (strip.Ψ (Φ_next τ y, τ))) =ᶠ[𝓝 s] fun τ => e' (strip.Ψ (tw.Θ_s τ (Θ_n y), τ)) :=
              Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hgt) fun τ (hτ : cut_s n < τ) => by simp [Φ_next, not_le.mpr hτ]
            have hΦs : Φ_next s y = tw.Θ_s s (Θ_n y) := by simp [Φ_next, not_le.mpr hgt]
            have hsrc_tw : strip.Ψ (tw.Θ_s s (Θ_n y), s) ∈ e'.source := by rwa [← hΦs]
            have hYn0 : Y_n.toFun (strip.Ψ (tw.Θ_s s (Θ_n y), s)) = 0 := by
              apply hYn_h
              rw [(strip.hΨ_inv _ s hs).2]
              intro hmem; linarith [hmem.2]
            have hcv_eq : chartVec e' X_new.toFun (e' (strip.Ψ (tw.Θ_s s (Θ_n y), s))) =
                chartVec e' (X.add (tw.Y_tw.smul (X.lieDeriv F) (X.contMDiff_lieDeriv hF))).toFun
                  (e' (strip.Ψ (tw.Θ_s s (Θ_n y), s))) := by
              unfold chartVec; rw [e'.left_inv hsrc_tw]
              change tangentSpaceCastModel (𝓘(ℝ, Euc5)) _ (mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e' (strip.Ψ (tw.Θ_s s (Θ_n y), s))
                (X.toFun _ + X.lieDeriv F _ • (Y_n.toFun _ + tw.Y_tw.toFun _))) = _
              rw [hYn0, zero_add]; rfl
            rw [hΦs, hcv_eq]
            exact (tw.hflow_deriv (Θ_n y) s hs e' he' hsrc_tw).congr_of_eventuallyEq hΦ_ev
          · -- Seam `s = cut_s n`: on `(cut_s n - r_tw, cut_s n + r_tw)`, `Φ_next τ y = Θ_n y` and `Y_next = 0`!
            have hs_eq : s = cut_s n := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
            have hΦ_ev : (fun τ => e' (strip.Ψ (Φ_next τ y, τ))) =ᶠ[𝓝 s] fun τ => e' (strip.Ψ (Θ_n y, τ)) := by
              filter_upwards [Ioo_mem_nhds (show cut_s n - r_tw < s by linarith) (show s < cut_s n + r_tw by linarith)] with τ hτ
              dsimp only [Φ_next]
              by_cases hτle : τ ≤ cut_s n
              · rw [ite_eq_left hτle, hΦn_hi τ hτ.1.le y]
              · rw [ite_eq_right hτle, tw.hΘs_lo τ (by linarith [hck_lo' k, hτ.2]) (Θ_n y)]
            have hΦs : Φ_next s y = Θ_n y := by
              dsimp only [Φ_next]; rw [ite_eq_left hs_eq.le, hΦn_hi s (by linarith) y]
            have hsrc_seam : strip.Ψ (Θ_n y, s) ∈ e'.source := by rwa [← hΦs]
            have hYnext0 : Y_next.toFun (strip.Ψ (Θ_n y, s)) = 0 := by
              have hFs : F (strip.Ψ (Θ_n y, s)) = cut_s n := by rw [(strip.hΨ_inv _ s hs).2, hs_eq]
              change Y_n.toFun _ + tw.Y_tw.toFun _ = 0
              rw [hYn_h _ (by rw [hFs]; intro h; linarith [h.2]),
                tw.hY_out_h _ (by rw [hFs]; intro h; linarith [hck_lo' k, h.1]), add_zero]
            have hcv_eq : chartVec e' X_new.toFun (e' (strip.Ψ (Θ_n y, s))) =
                chartVec e' X.toFun (e' (strip.Ψ (Θ_n y, s))) := by
              unfold chartVec; rw [e'.left_inv hsrc_seam]
              change tangentSpaceCastModel (𝓘(ℝ, Euc5)) _ (mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e' (strip.Ψ (Θ_n y, s))
                (X.toFun _ + X.lieDeriv F _ • Y_next.toFun _)) = _
              rw [hYnext0, smul_zero, add_zero]
            rw [hΦs, hcv_eq]
            exact (strip.hΨ_flow (Θ_n y) s hs e' he' hsrc_seam).congr_of_eventuallyEq hΦ_ev
      -- Disjointness at step `n + 1`!
      have hdisj_next : Disjoint (Θ_next '' (⋃ i : Fin A, α i '' KA i))
          (P_avoid ∪ ⋃ (l : Fin N) (_ : l.1 < n + 1), β (jOf l) '' D_k l) := by
        rw [Set.disjoint_left]
        rintro z hzA hzP
        have hzA' : ∃ w ∈ A_n, tw.Θ w = z := by
          rcases hzA with ⟨x₀, hx₀, rfl⟩
          exact ⟨Θ_n x₀, by rw [hAn_eq]; exact ⟨x₀, hx₀, rfl⟩, rfl⟩
        rcases hzA' with ⟨x₁, hx₁A, rfl⟩
        -- Split `hzP` into `P_n` vs the new piece `β (jOf k) '' D_k k`:
        have hzP_split : tw.Θ x₁ ∈ P_n ∨ tw.Θ x₁ ∈ β (jOf k) '' D_k k := by
          rcases hzP with hP | hU
          · exact Or.inl (Or.inl hP)
          · rcases Set.mem_iUnion.mp hU with ⟨l, hl⟩
            rcases Set.mem_iUnion.mp hl with ⟨hl_lt, hl_mem⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hl_lt with hlt | hEq
            · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr ⟨hlt, hl_mem⟩⟩))
            · have hlk : l = k := Fin.ext hEq
              rw [hlk] at hl_mem; exact Or.inr hl_mem
        rcases hzP_split with hPn_hit | hDk_hit
        · -- Case 1: `tw.Θ x₁ ∈ P_n` — ruled out by `δ_m` margin!
          by_cases hx₁_in : x₁ ∈ K_ball_32
          · rcases hx₁_in with ⟨u, hu, rfl⟩
            rw [tw.hΘ_in_eq u hu] at hPn_hit
            have hu_Ain : u ∈ A_in := by
              refine ⟨(e_k k).symm u, ⟨hx₁A, ⟨u, hu, rfl⟩⟩, ?_⟩
              exact (e_k k).right_inv (hcbk k (Metric.closedBall_subset_closedBall (by linarith [hρk_pos k]) hu))
            have hwu_in : tw.W_sp.flow 1 u ∈ Metric.closedBall (u₀_k k) (3 * ρ_k k / 2) := tw.hWsp_in u hu
            have hwu_Pin : tw.W_sp.flow 1 u ∈ P_in := by
              refine ⟨(e_k k).symm (tw.W_sp.flow 1 u), ⟨hPn_hit, ⟨_, Metric.closedBall_subset_closedBall (by linarith [hρk_pos k]) hwu_in, rfl⟩⟩, ?_⟩
              exact (e_k k).right_inv (hcbk k (Metric.closedBall_subset_closedBall (by linarith [hρk_pos k]) hwu_in))
            have hdist_ge : δ_m ≤ dist u (tw.W_sp.flow 1 u) := hδm_dist u hu_Ain (tw.W_sp.flow 1 u) hwu_Pin
            have hdist_le : dist u (tw.W_sp.flow 1 u) ≤ ‖v_k‖ := by
              rw [dist_comm, dist_eq_norm]; exact tw.hWsp_disp u
            linarith [hvk_δm]
          · have htw_id : tw.Θ x₁ = x₁ := by
              rw [← tw.hΘs_hi (c_k k + r_tw) le_rfl x₁]; exact tw.hΘs_out (c_k k + r_tw) x₁ hx₁_in
            rw [htw_id] at hPn_hit
            exact Set.disjoint_left.mp hdisj_AP hx₁A hPn_hit
        · -- Case 2: `tw.Θ x₁ ∈ β (jOf k) '' D_k k` — ruled out by `v_k = -w` and `ρ_k k / 4`!
          rcases hDk_hit with ⟨y', hy'D, hβ_eq⟩
          have hβ_in := hDk_map k y' hy'D
          have hβ_cb4 : e_k k (β (jOf k) y') ∈ Metric.closedBall (u₀_k k) (ρ_k k / 4) :=
            Metric.mem_closedBall.mpr hβ_in.2
          by_cases hx₁_in : x₁ ∈ K_ball_32
          · rcases hx₁_in with ⟨u, hu, rfl⟩
            rw [tw.hΘ_in_eq u hu] at hβ_eq
            have hwu_in : tw.W_sp.flow 1 u ∈ Metric.closedBall (u₀_k k) (3 * ρ_k k / 2) := tw.hWsp_in u hu
            have hwu_tgt : tw.W_sp.flow 1 u ∈ (e_k k).target :=
              hcbk k (Metric.closedBall_subset_closedBall (by linarith [hρk_pos k]) hwu_in)
            have hwu_eq : tw.W_sp.flow 1 u = e_k k (β (jOf k) y') := by
              have h1 := congrArg (e_k k) hβ_eq
              rw [(e_k k).right_inv hwu_tgt] at h1; exact h1.symm
            -- Check `u ∈ closedBall (u₀_k k) (ρ_k k / 2)` by triangle inequality!
            have hu_cb2 : u ∈ Metric.closedBall (u₀_k k) (ρ_k k / 2) := by
              rw [Metric.mem_closedBall]
              have htr := dist_triangle u (tw.W_sp.flow 1 u) (u₀_k k)
              have hd1 : dist u (tw.W_sp.flow 1 u) ≤ ‖v_k‖ := by
                rw [dist_comm, dist_eq_norm]; exact tw.hWsp_disp u
              rw [hwu_eq] at htr hd1
              linarith [hβ_in.2, hvk_ρ4]
            have htrans : tw.W_sp.flow 1 u = u + v_k :=
              tw.hWsp_trans (lt_trans hvk_ρ4 (by linarith [hρk_pos k])) u hu_cb2
            rw [htrans] at hwu_eq
            -- Unpack `(e_k k).symm u ∈ A_n = ⋃ i, α_n i '' KA i`:
            rcases Set.mem_iUnion.mp hx₁A with ⟨i, x_a, hxa_KA, hxa_eq⟩
            have hxa_U2 : x_a ∈ U₂ i := ⟨hKA_sub i hxa_KA, by
              show α_n i x_a ∈ (e_k k).source; rw [hxa_eq]; exact hKb32_src ⟨u, hu, rfl⟩⟩
            have hf₂_eq : f₂ i x_a = u := by
              dsimp only [f₂]; rw [hxa_eq]
              exact (e_k k).right_inv (hcbk k (Metric.closedBall_subset_closedBall (by linarith [hρk_pos k]) hu))
            have hhit_w : f₁ y' + w = f₂ i x_a := by
              dsimp only [f₁, v_k] at hwu_eq ⊢
              rw [hf₂_eq, ← hwu_eq]; abel
            exact Set.disjoint_left.mp (hw_disj i) ⟨y', hy'D, rfl⟩ ⟨x_a, hxa_U2, hhit_w.symm⟩
          · -- Outside `K_ball_32`, `tw.Θ x₁ = x₁`, which cannot equal `β (jOf k) y' ∈ K_ball_32`!
            have htw_id : tw.Θ x₁ = x₁ := by
              rw [← tw.hΘs_hi (c_k k + r_tw) le_rfl x₁]; exact tw.hΘs_out (c_k k + r_tw) x₁ hx₁_in
            rw [htw_id] at hβ_eq
            apply hx₁_in
            refine ⟨e_k k (β (jOf k) y'), Metric.closedBall_subset_closedBall (by linarith [hρk_pos k]) hβ_cb4, ?_⟩
            rw [(e_k k).left_inv hβ_in.1, hβ_eq]
      refine ⟨Y_next, C_next, Θ_next, Θ_inv_next, Φ_next,
        hCn_next_cpt, hCn_next_sub, hYnext_lie, hYnext_h, hYnext_C,
        tw.hΘ_sm.comp hΘn_sm, hΘn_inv_sm.comp tw.hΘinv_sm,
        fun y => by dsimp [Θ_inv_next, Θ_next]; rw [tw.hΘ_left, hΘn_left],
        fun y => by dsimp [Θ_inv_next, Θ_next]; rw [hΘn_right, tw.hΘ_right],
        hΘnext_out, hΘnext_in', hΦnext_lo, hΦnext_hi, hΦnext_out, hΦnext_in,
        hΦnext_deriv, hdisj_next⟩
  obtain ⟨Y_N, C_N, Θ_N, Θ_inv_N, Φ_N, hCN_cpt, hCN_sub, hYN_lie, hYN_h, hYN_C,
    hΘN_sm, hΘN_inv_sm, hΘN_left, hΘN_right, hΘN_out, hΘN_in,
    hΦN_lo, hΦN_hi, hΦN_out, hΦN_in, hΦN_deriv, hdisj_N⟩ := hind N le_rfl
  refine ⟨{
    Y_shell := Y_N
    C_shell := C_N
    Θ_shell := Θ_N
    Θ_inv := Θ_inv_N
    Φ_shell := Φ_N
    δ_b := δ_b
    hδb_pos := hδb_pos
    hδb_lt := hδb_lt
    hC_cpt := hCN_cpt
    hC_sub := hCN_sub
    hY_lie := hYN_lie
    hY_out_h := fun x hx => hYN_h x fun h => hx ⟨h.1, lt_trans h.2 hcutN_lt⟩
    hY_out_C := hYN_C
    hΘ_sm := hΘN_sm
    hΘinv_sm := hΘN_inv_sm
    hΘ_left := hΘN_left
    hΘ_right := hΘN_right
    hΘ_out := hΘN_out
    hΘ_in := hΘN_in
    hΦ_lo := hΦN_lo
    hΦ_hi := fun s hs y => hΦN_hi s (by linarith [hcutN_lt]) y
    hΦ_out := hΦN_out
    hΦ_in := hΦN_in
    hflow_deriv := hΦN_deriv
    hdisj := hdisj_N.mono_right (Set.union_subset_union_right P_avoid
      (hcov_all.trans fun z hz => by
        rcases Set.mem_iUnion.mp hz with ⟨k, hk⟩
        exact Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨k.2, hk⟩⟩)) }⟩

end FiniteShellSeparation

/-! ## Part 4 — 3-Color Global Locally-Finite Codimension-2 Separation & Uniform Spread -/

section GlobalCodim2Separation

/-- Elementary zero-spread block confinement on a 1D continuous curve `u : ℝ → ℝ`:
if `u` is constant on every open subinterval disjoint from `⋃ m, Ioo (A m) (B m)` where
`A m ≤ B m`, `B m - A m ≤ L`, and `B m < A (m + 1)`, then `|u b - u a| ≤ L`! -/
private lemma w2_swarm_escape_zero_spread_blocks_on_curve
    {u : ℝ → ℝ} {a b L : ℝ} (hab : a ≤ b) (hL : 0 ≤ L)
    (hu_cont : ContinuousOn u (Set.Icc a b))
    {A B : ℕ → ℝ} (hAB_le : ∀ m, A m ≤ B m)
    (hAB_width : ∀ m, B m - A m ≤ L)
    (hAB_gap : ∀ m, B m < A (m + 1))
    (hconst_out : ∀ s₁ s₂, a ≤ s₁ → s₁ < s₂ → s₂ ≤ b →
      (∀ t ∈ Set.Ioo s₁ s₂, ∀ m : ℕ, ¬ (A m < u t ∧ u t < B m)) → u s₁ = u s₂) :
    |u b - u a| ≤ L := by
  have hA_mono : StrictMono A := strictMono_nat_of_lt_succ fun m => lt_of_le_of_lt (hAB_le m) (hAB_gap m)
  have hB_mono : StrictMono B := strictMono_nat_of_lt_succ fun m => lt_of_lt_of_le (hAB_gap m) (hAB_le (m + 1))
  have hgap_const : ∀ (m : ℕ) {s₁ s₂ : ℝ}, a ≤ s₁ → s₁ < s₂ → s₂ ≤ b →
      (∀ t ∈ Set.Ioo s₁ s₂, B m < u t ∧ u t < A (m + 1)) → u s₁ = u s₂ := by
    intro m s₁ s₂ ha1 h12 h2b hins
    refine hconst_out s₁ s₂ ha1 h12 h2b fun t ht j hj => ?_
    have hti := hins t ht
    by_cases hjm : j ≤ m
    · linarith [hB_mono.monotone hjm, hj.2, hti.1]
    · linarith [hA_mono.monotone (show m + 1 ≤ j by omega), hj.1, hti.2]
  have hno_lr : ∀ (m : ℕ) {s₁ s₂ : ℝ}, s₁ ∈ Set.Icc a b → s₂ ∈ Set.Icc a b → s₁ ≤ s₂ →
      u s₁ ≤ B m → A (m + 1) ≤ u s₂ → False := by
    intro m s₁ s₂ hs₁ hs₂ h12 hu₁ hu₂
    have hsub12 : Set.Icc s₁ s₂ ⊆ Set.Icc a b := Set.Icc_subset_Icc hs₁.1 hs₂.2
    let S₁ : Set ℝ := Set.Icc s₁ s₂ ∩ u ⁻¹' Set.Iic (B m)
    have hS₁_cpt : IsCompact S₁ :=
      isCompact_Icc.of_isClosed_subset
        ((hu_cont.mono hsub12).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) Set.inter_subset_left
    obtain ⟨t₁, ht₁S, ht₁_max⟩ := hS₁_cpt.exists_isMaxOn ⟨s₁, ⟨le_rfl, h12⟩, hu₁⟩ continuousOn_id
    have hsub_t12 : Set.Icc t₁ s₂ ⊆ Set.Icc a b := Set.Icc_subset_Icc (hs₁.1.trans ht₁S.1.1) hs₂.2
    let S₂ : Set ℝ := Set.Icc t₁ s₂ ∩ u ⁻¹' Set.Ici (A (m + 1))
    have hS₂_cpt : IsCompact S₂ :=
      isCompact_Icc.of_isClosed_subset
        ((hu_cont.mono hsub_t12).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) Set.inter_subset_left
    obtain ⟨t₂, ht₂S, ht₂_min⟩ := hS₂_cpt.exists_isMinOn ⟨s₂, ⟨ht₁S.1.2, le_rfl⟩, hu₂⟩ continuousOn_id
    have ht₁_lt_t₂ : t₁ < t₂ := lt_of_le_of_ne ht₂S.1.1 fun hEq => by
      have h1 : u t₁ ≤ B m := ht₁S.2
      have h2 : A (m + 1) ≤ u t₂ := ht₂S.2
      rw [hEq] at h1; linarith [hAB_gap m]
    have hins : ∀ t ∈ Set.Ioo t₁ t₂, B m < u t ∧ u t < A (m + 1) := fun t ht => by
      constructor
      · by_contra hle; push Not at hle
        exact not_lt.mpr (ht₁_max ⟨⟨ht₁S.1.1.trans ht.1.le, ht.2.le.trans ht₂S.1.2⟩, hle⟩) ht.1
      · by_contra hge; push Not at hge
        exact not_lt.mpr (ht₂_min ⟨⟨ht.1.le, ht.2.le.trans ht₂S.1.2⟩, hge⟩) ht.2
    have hEq := hgap_const m (hs₁.1.trans ht₁S.1.1) ht₁_lt_t₂ (ht₂S.1.2.trans hs₂.2) hins
    have h1 : u t₁ ≤ B m := ht₁S.2
    have h2 : A (m + 1) ≤ u t₂ := ht₂S.2
    linarith [hAB_gap m]
  have hno_rl : ∀ (m : ℕ) {s₁ s₂ : ℝ}, s₁ ∈ Set.Icc a b → s₂ ∈ Set.Icc a b → s₁ ≤ s₂ →
      A (m + 1) ≤ u s₁ → u s₂ ≤ B m → False := by
    intro m s₁ s₂ hs₁ hs₂ h12 hu₁ hu₂
    have hsub12 : Set.Icc s₁ s₂ ⊆ Set.Icc a b := Set.Icc_subset_Icc hs₁.1 hs₂.2
    let S₁ : Set ℝ := Set.Icc s₁ s₂ ∩ u ⁻¹' Set.Ici (A (m + 1))
    have hS₁_cpt : IsCompact S₁ :=
      isCompact_Icc.of_isClosed_subset
        ((hu_cont.mono hsub12).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) Set.inter_subset_left
    obtain ⟨t₁, ht₁S, ht₁_max⟩ := hS₁_cpt.exists_isMaxOn ⟨s₁, ⟨le_rfl, h12⟩, hu₁⟩ continuousOn_id
    have hsub_t12 : Set.Icc t₁ s₂ ⊆ Set.Icc a b := Set.Icc_subset_Icc (hs₁.1.trans ht₁S.1.1) hs₂.2
    let S₂ : Set ℝ := Set.Icc t₁ s₂ ∩ u ⁻¹' Set.Iic (B m)
    have hS₂_cpt : IsCompact S₂ :=
      isCompact_Icc.of_isClosed_subset
        ((hu_cont.mono hsub_t12).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) Set.inter_subset_left
    obtain ⟨t₂, ht₂S, ht₂_min⟩ := hS₂_cpt.exists_isMinOn ⟨s₂, ⟨ht₁S.1.2, le_rfl⟩, hu₂⟩ continuousOn_id
    have ht₁_lt_t₂ : t₁ < t₂ := lt_of_le_of_ne ht₂S.1.1 fun hEq => by
      have h1 : A (m + 1) ≤ u t₁ := ht₁S.2
      have h2 : u t₂ ≤ B m := ht₂S.2
      rw [hEq] at h1; linarith [hAB_gap m]
    have hins : ∀ t ∈ Set.Ioo t₁ t₂, B m < u t ∧ u t < A (m + 1) := fun t ht => by
      constructor
      · by_contra hle; push Not at hle
        exact not_lt.mpr (ht₂_min ⟨⟨ht.1.le, ht.2.le.trans ht₂S.1.2⟩, hle⟩) ht.2
      · by_contra hge; push Not at hge
        exact not_lt.mpr (ht₁_max ⟨⟨ht₁S.1.1.trans ht.1.le, ht.2.le.trans ht₂S.1.2⟩, hge⟩) ht.1
    have hEq := hgap_const m (hs₁.1.trans ht₁S.1.1) ht₁_lt_t₂ (ht₂S.1.2.trans hs₂.2) hins
    have h1 : A (m + 1) ≤ u t₁ := ht₁S.2
    have h2 : u t₂ ≤ B m := ht₂S.2
    linarith [hAB_gap m]
  by_cases hvis : ∃ m : ℕ, ∃ t₀ ∈ Set.Ioo a b, A m < u t₀ ∧ u t₀ < B m
  · rcases hvis with ⟨m, t₀, ht₀, hu₀⟩
    have honly_m : ∀ j : ℕ, ∀ t ∈ Set.Ioo a b, A j < u t ∧ u t < B j → j = m := by
      intro j t ht huj
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : u t ≤ B (m - 1) := huj.2.le.trans (hB_mono.monotone (by omega))
        have h2 : A (m - 1 + 1) ≤ u t₀ := by rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]; exact hu₀.1.le
        rcases le_total t t₀ with hle | hle
        · exact hno_lr (m - 1) (Set.Ioo_subset_Icc_self ht) (Set.Ioo_subset_Icc_self ht₀) hle h1 h2
        · exact hno_rl (m - 1) (Set.Ioo_subset_Icc_self ht₀) (Set.Ioo_subset_Icc_self ht) hle h2 h1
      · have h1 : u t₀ ≤ B m := hu₀.2.le
        have h2 : A (m + 1) ≤ u t := (hA_mono.monotone (by omega)).trans huj.1.le
        rcases le_total t₀ t with hle | hle
        · exact hno_lr m (Set.Ioo_subset_Icc_self ht₀) (Set.Ioo_subset_Icc_self ht) hle h1 h2
        · exact hno_rl m (Set.Ioo_subset_Icc_self ht) (Set.Ioo_subset_Icc_self ht₀) hle h2 h1
    let E : Set ℝ := Set.Icc a b ∩ u ⁻¹' Set.Icc (A m) (B m)
    have hE_cpt : IsCompact E :=
      isCompact_Icc.of_isClosed_subset
        (hu_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Icc) Set.inter_subset_left
    have ht₀E : t₀ ∈ E := ⟨Set.Ioo_subset_Icc_self ht₀, hu₀.1.le, hu₀.2.le⟩
    obtain ⟨t_lo, htloE, htlo_min⟩ := hE_cpt.exists_isMinOn ⟨t₀, ht₀E⟩ continuousOn_id
    obtain ⟨t_hi, hthiE, hthi_max⟩ := hE_cpt.exists_isMaxOn ⟨t₀, ht₀E⟩ continuousOn_id
    have hua : u a = u t_lo := by
      rcases eq_or_lt_of_le htloE.1.1 with hEq | hlt
      · rw [hEq]
      · refine hconst_out a t_lo le_rfl hlt htloE.1.2 fun t ht j hj => ?_
        have hjm := honly_m j t ⟨ht.1, lt_of_lt_of_le ht.2 htloE.1.2⟩ hj
        subst hjm
        exact not_lt.mpr (htlo_min ⟨⟨ht.1.le, ht.2.le.trans htloE.1.2⟩, hj.1.le, hj.2.le⟩) ht.2
    have hub : u t_hi = u b := by
      rcases eq_or_lt_of_le hthiE.1.2 with hEq | hlt
      · rw [hEq]
      · refine hconst_out t_hi b hthiE.1.1 hlt le_rfl fun t ht j hj => ?_
        have hjm := honly_m j t ⟨lt_of_le_of_lt hthiE.1.1 ht.1, ht.2⟩ hj
        subst hjm
        exact not_lt.mpr (hthi_max ⟨⟨hthiE.1.1.trans ht.1.le, ht.2.le⟩, hj.1.le, hj.2.le⟩) ht.1
    rw [hua, ← hub, abs_le]
    have h1 : A m ≤ u t_lo ∧ u t_lo ≤ B m := htloE.2
    have h2 : A m ≤ u t_hi ∧ u t_hi ≤ B m := hthiE.2
    exact ⟨by linarith [hAB_width m], by linarith [hAB_width m]⟩
  · push Not at hvis
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp [hL]
    · rw [hconst_out a b le_rfl hlt le_rfl fun t ht m hm => not_lt.mpr (hvis m t ht hm.1) hm.2, sub_self, abs_zero]
      exact hL

/-- Compact radial shells `shellSet`, open fattened shells `shellOpen`, and closed fattened shells
`shellCl` on a regular 4D level `M4` for 3-color global gluing. -/
private def shellSet {M4 : Type*} (r : M4 → ℝ) : ℕ → Set M4
  | 0 => {y | r y ≤ 1}
  | n + 1 => {y | (n + 1 : ℝ) ≤ r y ∧ r y ≤ (n + 1 : ℝ) + 1}

private def shellOpen {M4 : Type*} (r : M4 → ℝ) : ℕ → Set M4
  | 0 => {y | r y < 5 / 4}
  | n + 1 => {y | (n + 1 : ℝ) - 1 / 4 < r y ∧ r y < (n + 1 : ℝ) + 5 / 4}

private def shellCl {M4 : Type*} (r : M4 → ℝ) : ℕ → Set M4
  | 0 => {y | r y ≤ 5 / 4}
  | n + 1 => {y | (n + 1 : ℝ) - 1 / 4 ≤ r y ∧ r y ≤ (n + 1 : ℝ) + 5 / 4}

private lemma shellSet_subset_shellOpen {M4 : Type*} (r : M4 → ℝ) (n : ℕ) :
    shellSet r n ⊆ shellOpen r n := by
  cases n with
  | zero => intro y hy; change r y < 5 / 4; change r y ≤ 1 at hy; linarith
  | succ n => intro y hy; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩

private lemma shellOpen_subset_shellCl {M4 : Type*} (r : M4 → ℝ) (n : ℕ) :
    shellOpen r n ⊆ shellCl r n := by
  cases n with
  | zero => intro y hy; exact le_of_lt (show r y < 5 / 4 from hy)
  | succ n => intro y hy; exact ⟨le_of_lt hy.1, le_of_lt hy.2⟩

private lemma shellCl_r_le {M4 : Type*} (r : M4 → ℝ) (n : ℕ) {y : M4} (hy : y ∈ shellCl r n) :
    r y ≤ (n : ℝ) + 5 / 4 := by
  cases n with
  | zero => simpa [shellCl] using hy
  | succ n => simpa [Nat.cast_succ] using hy.2

private lemma shellCl_r_ge {M4 : Type*} (r : M4 → ℝ) {n : ℕ} (hn : 1 ≤ n) {y : M4} (hy : y ∈ shellCl r n) :
    (n : ℝ) - 1 / 4 ≤ r y := by
  cases n with
  | zero => omega
  | succ n => simpa [Nat.cast_succ] using hy.1

private lemma exists_mem_shellSet {M4 : Type*} (r : M4 → ℝ) (y : M4) :
    ∃ n : ℕ, y ∈ shellSet r n := by
  by_cases h1 : r y ≤ 1
  · exact ⟨0, h1⟩
  · push Not at h1
    let n : ℕ := Nat.floor (r y)
    have hn_ge : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr fun h0 => by
      change ⌊r y⌋₊ = 0 at h0
      have hlt := Nat.lt_floor_add_one (r y); rw [h0] at hlt; norm_num at hlt; linarith
    have hlo : (n : ℝ) ≤ r y := Nat.floor_le (by linarith)
    have hhi : r y ≤ (n : ℝ) + 1 := (Nat.lt_floor_add_one (r y)).le
    refine ⟨n, ?_⟩
    cases hne : n with
    | zero => omega
    | succ m =>
      rw [hne] at hlo hhi
      exact ⟨by push_cast at hlo ⊢; linarith, by push_cast at hhi ⊢; linarith⟩

private lemma shellCl_disjoint_of_mod3 {M4 : Type*} (r : M4 → ℝ) {n₁ n₂ : ℕ}
    (hne : n₁ ≠ n₂) (hmod : n₁ % 3 = n₂ % 3) :
    Disjoint (shellCl r n₁) (shellCl r n₂) := by
  rw [Set.disjoint_left]
  intro y hy₁ hy₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h3 : n₁ + 3 ≤ n₂ := by omega
    have h1 := shellCl_r_le r n₁ hy₁
    have h2 := shellCl_r_ge r (by omega : 1 ≤ n₂) hy₂
    have hcast : (n₁ : ℝ) + 3 ≤ (n₂ : ℝ) := by exact_mod_cast h3
    linarith
  · have h3 : n₂ + 3 ≤ n₁ := by omega
    have h1 := shellCl_r_le r n₂ hy₂
    have h2 := shellCl_r_ge r (by omega : 1 ≤ n₁) hy₁
    have hcast : (n₂ : ℝ) + 3 ≤ (n₁ : ℝ) := by exact_mod_cast h3
    linarith

private lemma isOpen_shellOpen {M4 : Type*} [TopologicalSpace M4] {r : M4 → ℝ} (hr : Continuous r) (n : ℕ) :
    IsOpen (shellOpen r n) := by
  cases n with
  | zero => exact isOpen_lt hr continuous_const
  | succ n => exact (isOpen_lt continuous_const hr).inter (isOpen_lt hr continuous_const)

private lemma isClosed_shellSet {M4 : Type*} [TopologicalSpace M4] {r : M4 → ℝ} (hr : Continuous r) (n : ℕ) :
    IsClosed (shellSet r n) := by
  cases n with
  | zero => exact isClosed_le hr continuous_const
  | succ n => exact (isClosed_le continuous_const hr).inter (isClosed_le hr continuous_const)

private lemma isClosed_shellCl {M4 : Type*} [TopologicalSpace M4] {r : M4 → ℝ} (hr : Continuous r) (n : ℕ) :
    IsClosed (shellCl r n) := by
  cases n with
  | zero => exact isClosed_le hr continuous_const
  | succ n => exact (isClosed_le continuous_const hr).inter (isClosed_le hr continuous_const)

private lemma isCompact_shellCl {M4 : Type*} [TopologicalSpace M4] {r : M4 → ℝ} (hr : Continuous r)
    (hsub : ∀ s : ℝ, IsCompact {y : M4 | r y ≤ s}) (n : ℕ) :
    IsCompact (shellCl r n) :=
  (hsub ((n : ℝ) + 5 / 4)).of_isClosed_subset (isClosed_shellCl hr n) fun _ hy => shellCl_r_le r n hy

private lemma isCompact_shellSet {M4 : Type*} [TopologicalSpace M4] {r : M4 → ℝ} (hr : Continuous r)
    (hsub : ∀ s : ℝ, IsCompact {y : M4 | r y ≤ s}) (n : ℕ) :
    IsCompact (shellSet r n) :=
  (isCompact_shellCl hr hsub n).of_isClosed_subset (isClosed_shellSet hr n)
    ((shellSet_subset_shellOpen r n).trans (shellOpen_subset_shellCl r n))

private lemma locallyFinite_shellCl {M4 : Type*} [TopologicalSpace M4] {r : M4 → ℝ} (hr : Continuous r) :
    LocallyFinite (shellCl r) := by
  intro y
  let V : Set M4 := {z | r z < r y + 1}
  have hV : V ∈ 𝓝 y := (isOpen_lt hr continuous_const).mem_nhds (by change r y < r y + 1; linarith)
  obtain ⟨N, hN⟩ := exists_nat_gt (r y + 2)
  refine ⟨V, hV, (Set.finite_lt_nat (N + 1)).subset ?_⟩
  rintro n ⟨z, hzC, hzV⟩
  change n < N + 1
  by_cases hn0 : n = 0
  · omega
  · have hge := shellCl_r_ge r (Nat.one_le_iff_ne_zero.mpr hn0) hzC
    have hlt : r z < r y + 1 := hzV
    have hnat : (n : ℝ) < (N : ℝ) + 1 := by linarith
    exact_mod_cast hnat

/-- Packaged output of ONE color class (`col : Fin 3`) glued across all shells `n = 3 * m + col.1`
inside `(h_lo, h_hi)`. -/
private structure W2SwarmEscapeColorLayer5D
    {M : Type*} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} {hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F}
    {X : SmoothVectorField 5 M} {a_lo c_mid b_hi : ℝ}
    {hreg : ∀ x : M, F x = c_mid → ¬ IsCriticalPt 5 F x}
    (strip : W2SwarmStripProduct5D F hF X a_lo c_mid b_hi hreg)
    (r_M4 : {x : M // F x = c_mid} → ℝ) (col : Fin 3) (h_lo h_hi : ℝ) where
  Y_col : SmoothVectorField 5 M
  Θ_col : {x : M // F x = c_mid} → {x : M // F x = c_mid}
  Θ_inv : {x : M // F x = c_mid} → {x : M // F x = c_mid}
  Φ_col : ℝ → {x : M // F x = c_mid} → {x : M // F x = c_mid}
  hY_lie : ∀ x, Y_col.lieDeriv F x = 0
  hY_out_h : ∀ x, F x ∉ Set.Ioo h_lo h_hi → Y_col.toFun x = 0
  hY_out_shells : ∀ x, a_lo < F x → F x < b_hi →
    (∀ m : ℕ, strip.π_M4 x ∉ shellOpen r_M4 (3 * m + col.1)) → Y_col.toFun x = 0
  hΘ_sm :
    let _ := regularLevelChartedSpace hF hreg
    ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Θ_col
  hΘinv_sm :
    let _ := regularLevelChartedSpace hF hreg
    ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Θ_inv
  hΘ_left : ∀ y, Θ_inv (Θ_col y) = y
  hΘ_right : ∀ y, Θ_col (Θ_inv y) = y
  hΘ_shell_in : ∀ m : ℕ, ∀ y ∈ shellOpen r_M4 (3 * m + col.1), Θ_col y ∈ shellOpen r_M4 (3 * m + col.1)
  hΘ_out : ∀ y, (∀ m : ℕ, y ∉ shellOpen r_M4 (3 * m + col.1)) → Θ_col y = y
  hΦ_lo_ev : ∀ y, ∃ δ > 0, ∀ s ≤ h_lo + δ, Φ_col s y = y
  hΦ_hi_ev : ∀ y, ∃ δ > 0, ∀ s, h_hi - δ ≤ s → Φ_col s y = Θ_col y
  hflow_deriv : ∀ (y : {x : M // F x = c_mid}) (s : ℝ), s ∈ Set.Ioo a_lo b_hi →
    ∀ e' ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M, strip.Ψ (Φ_col s y, s) ∈ e'.source →
      let X_new := X.add (Y_col.smul (X.lieDeriv F) (X.contMDiff_lieDeriv hF))
      HasDerivAt (fun τ => e' (strip.Ψ (Φ_col τ y, τ)))
        ((X.lieDeriv F (strip.Ψ (Φ_col s y, s)))⁻¹ • chartVec e' X_new.toFun (e' (strip.Ψ (Φ_col s y, s)))) s

set_option maxHeartbeats 1800000 in
/-- **One-Color Glued Shell Separation Layer (`w2_swarm_escape_one_color_layer_5d`)**:
Applies `w2_swarm_escape_finite_shell_sep_5d` simultaneously across all pairwise-disjoint shells
`n = 3 * m + col.1` (`m : ℕ`) inside `(h_lo, h_hi)`, gluing them into a single smooth horizontal
perturbation `Y_col` and global diffeomorphism `Θ_col` that separates ALL `α_cur i '' KA i` from
`⋃ m, shellSet r_M4 (3 * m + col.1) ∩ B_all` while preserving disjointness from `Prev_set ∩ B_all`! -/
private theorem w2_swarm_escape_one_color_layer_5d
    {M I J : Type*} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} {hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F}
    {X : SmoothVectorField 5 M} {a_lo c_mid b_hi : ℝ}
    {hreg : ∀ x : M, F x = c_mid → ¬ IsCriticalPt 5 F x}
    (strip : W2SwarmStripProduct5D F hF X a_lo c_mid b_hi hreg)
    (hX_pos : ∀ x : M, a_lo < F x → F x < b_hi → 0 < X.lieDeriv F x)
    {r_M4 : {x : M // F x = c_mid} → ℝ} (hr_cont : Continuous r_M4)
    (hr_sub_cpt : ∀ s : ℝ, IsCompact {y : {x : M // F x = c_mid} | r_M4 y ≤ s})
    {m₁ m₂ : ℕ} (hdim : m₁ + m₂ < 4)
    {α : I → Euc m₁ → {x : M // F x = c_mid}} {KA UA : I → Set (Euc m₁)}
    (hKA_cpt : ∀ i, IsCompact (KA i)) (hUA_open : ∀ i, IsOpen (UA i)) (hKA_sub : ∀ i, KA i ⊆ UA i)
    (hα_sm :
      let _ := regularLevelChartedSpace hF hreg
      ∀ i, ContMDiffOn (𝓘(ℝ, Euc m₁)) (𝓘(ℝ, Euc4)) ∞ (α i) (UA i))
    (hα_fin : ∀ s : ℝ, {i : I | ∃ u ∈ KA i, r_M4 (α i u) ≤ s}.Finite)
    {β : J → Euc m₂ → {x : M // F x = c_mid}} {KB UB : J → Set (Euc m₂)}
    (hKB_cpt : ∀ j, IsCompact (KB j)) (hUB_open : ∀ j, IsOpen (UB j)) (hKB_sub : ∀ j, KB j ⊆ UB j)
    (hβ_sm :
      let _ := regularLevelChartedSpace hF hreg
      ∀ j, ContMDiffOn (𝓘(ℝ, Euc m₂)) (𝓘(ℝ, Euc4)) ∞ (β j) (UB j))
    (hβ_fin : ∀ s : ℝ, {j : J | ∃ v ∈ KB j, r_M4 (β j v) ≤ s}.Finite)
    (col : Fin 3) (Prev_set : Set {x : M // F x = c_mid}) (hPrev_cl : IsClosed Prev_set)
    (hdisj_prev : ∀ i, ∀ u ∈ KA i, α i u ∉ Prev_set ∩ ⋃ j : J, β j '' KB j)
    {h_lo h_hi : ℝ} (ha_lo : a_lo < h_lo) (hlo_hi : h_lo < h_hi) (hhi_b : h_hi < b_hi) :
    ∃ L : W2SwarmEscapeColorLayer5D strip r_M4 col h_lo h_hi,
      ∀ i : I, ∀ u ∈ KA i,
        L.Θ_col (α i u) ∉ (Prev_set ∪ ⋃ m : ℕ, shellSet r_M4 (3 * m + col.1)) ∩ ⋃ j : J, β j '' KB j := by
  classical
  let M4 := {x : M // F x = c_mid}
  let _ : ChartedSpace Euc4 M4 := regularLevelChartedSpace hF hreg
  let _ : IsManifold (𝓘(ℝ, Euc4)) ∞ M4 := (regular_level_is_smooth_4manifold hF hreg).1
  let B_all : Set M4 := ⋃ j : J, β j '' KB j
  -- For each `m : ℕ`, solve the finite shell separation inside `shellOpen r_M4 (3 * m + col.1)`!
  have hpiece : ∀ m : ℕ,
      let n := 3 * m + col.1
      ∃ (Y_m : SmoothVectorField 5 M) (C_m : Set M4) (Θ_m Θ_inv_m : M4 → M4) (Φ_m : ℝ → M4 → M4) (δ_m : ℝ),
        0 < δ_m ∧ h_lo + δ_m < h_hi - δ_m ∧
        IsCompact C_m ∧ C_m ⊆ shellOpen r_M4 n ∧
        (∀ x, Y_m.lieDeriv F x = 0) ∧
        (∀ x, F x ∉ Set.Ioo (h_lo + δ_m) (h_hi - δ_m) → Y_m.toFun x = 0) ∧
        (∀ x, a_lo < F x → F x < b_hi → strip.π_M4 x ∉ C_m → Y_m.toFun x = 0) ∧
        ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Θ_m ∧
        ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Θ_inv_m ∧
        (∀ y, Θ_inv_m (Θ_m y) = y) ∧
        (∀ y, Θ_m (Θ_inv_m y) = y) ∧
        (∀ y ∉ C_m, Θ_m y = y) ∧
        (∀ y ∈ C_m, Θ_m y ∈ C_m) ∧
        (∀ s ≤ h_lo + δ_m, ∀ y, Φ_m s y = y) ∧
        (∀ s, h_hi - δ_m ≤ s → ∀ y, Φ_m s y = Θ_m y) ∧
        (∀ s, ∀ y ∉ C_m, Φ_m s y = y) ∧
        (∀ s, ∀ y ∈ C_m, Φ_m s y ∈ C_m) ∧
        (∀ (y : M4) (s : ℝ), s ∈ Set.Ioo a_lo b_hi →
          ∀ e' ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M, strip.Ψ (Φ_m s y, s) ∈ e'.source →
            let X_new := X.add (Y_m.smul (X.lieDeriv F) (X.contMDiff_lieDeriv hF))
            HasDerivAt (fun τ => e' (strip.Ψ (Φ_m τ y, τ)))
              ((X.lieDeriv F (strip.Ψ (Φ_m s y, s)))⁻¹ • chartVec e' X_new.toFun (e' (strip.Ψ (Φ_m s y, s)))) s) ∧
        (∀ i : I, ∀ u ∈ KA i, α i u ∈ shellOpen r_M4 n →
          Θ_m (α i u) ∉ (Prev_set ∩ shellCl r_M4 n ∩ B_all) ∪ (shellSet r_M4 n ∩ B_all)) := by
    intro m n
    let I_m : Set I := {i : I | ∃ u ∈ KA i, r_M4 (α i u) ≤ (n : ℝ) + 5 / 4}
    let J_m : Set J := {j : J | ∃ v ∈ KB j, r_M4 (β j v) ≤ (n : ℝ) + 5 / 4}
    have hIm_fin : I_m.Finite := hα_fin ((n : ℝ) + 5 / 4)
    have hJm_fin : J_m.Finite := hβ_fin ((n : ℝ) + 5 / 4)
    let _ : Fintype I_m := hIm_fin.fintype
    let _ : Fintype J_m := hJm_fin.fintype
    let eI : I_m ≃ Fin (Fintype.card I_m) := Fintype.equivFin I_m
    let eJ : J_m ≃ Fin (Fintype.card J_m) := Fintype.equivFin J_m
    let α_m : Fin (Fintype.card I_m) → Euc m₁ → M4 := fun k => α (eI.symm k).1
    let KA_m : Fin (Fintype.card I_m) → Set (Euc m₁) := fun k => KA (eI.symm k).1
    let UA_m : Fin (Fintype.card I_m) → Set (Euc m₁) := fun k => UA (eI.symm k).1
    let β_m : Fin (Fintype.card J_m) → Euc m₂ → M4 := fun l => β (eJ.symm l).1
    let KB_m : Fin (Fintype.card J_m) → Set (Euc m₂) := fun l => KB (eJ.symm l).1
    let UB_m : Fin (Fintype.card J_m) → Set (Euc m₂) := fun l => UB (eJ.symm l).1
    let Bm_all : Set M4 := ⋃ l : Fin (Fintype.card J_m), β_m l '' KB_m l
    have hBm_cpt : IsCompact Bm_all :=
      isCompact_iUnion fun l => (hKB_cpt (eJ.symm l).1).image_of_continuousOn
        ((hβ_sm (eJ.symm l).1).continuousOn.mono (hKB_sub (eJ.symm l).1))
    have hBm_eq_cl : Bm_all ∩ shellCl r_M4 n = B_all ∩ shellCl r_M4 n := by
      ext y; constructor
      · rintro ⟨hyB, hyC⟩
        rcases Set.mem_iUnion.mp hyB with ⟨l, v, hv, rfl⟩
        exact ⟨Set.mem_iUnion.mpr ⟨(eJ.symm l).1, v, hv, rfl⟩, hyC⟩
      · rintro ⟨hyB, hyC⟩
        rcases Set.mem_iUnion.mp hyB with ⟨j, v, hv, rfl⟩
        have hj_in : j ∈ J_m := ⟨v, hv, shellCl_r_le r_M4 n hyC⟩
        refine ⟨Set.mem_iUnion.mpr ⟨eJ ⟨j, hj_in⟩, v, ?_, ?_⟩, hyC⟩
        · change v ∈ KB (eJ.symm (eJ ⟨j, hj_in⟩)).1; rw [eJ.symm_apply_apply]; exact hv
        · change β (eJ.symm (eJ ⟨j, hj_in⟩)).1 v = β j v; rw [eJ.symm_apply_apply]
    let P_m : Set M4 := Prev_set ∩ shellCl r_M4 n ∩ Bm_all
    have hPm_cpt : IsCompact P_m :=
      (isCompact_shellCl hr_cont hr_sub_cpt n).of_isClosed_subset
        ((hPrev_cl.inter (isClosed_shellCl hr_cont n)).inter hBm_cpt.isClosed)
        (Set.inter_subset_left.trans Set.inter_subset_right)
    have hdisj_m : Disjoint (⋃ k : Fin (Fintype.card I_m), α_m k '' KA_m k) P_m := by
      rw [Set.disjoint_left]
      rintro y hyA ⟨⟨hyP, hyC⟩, hyB⟩
      rcases Set.mem_iUnion.mp hyA with ⟨k, u, hu, rfl⟩
      have hy_in : α_m k u ∈ Bm_all ∩ shellCl r_M4 n := ⟨hyB, hyC⟩
      rw [hBm_eq_cl] at hy_in
      exact hdisj_prev (eI.symm k).1 u hu ⟨hyP, hy_in.1⟩
    obtain ⟨S⟩ := w2_swarm_escape_finite_shell_sep_5d strip hX_pos
      (isOpen_shellOpen hr_cont n) (isCompact_shellSet hr_cont hr_sub_cpt n)
      (shellSet_subset_shellOpen r_M4 n) hPm_cpt hdim
      (α := α_m) (KA := KA_m) (UA := UA_m)
      (fun k => hKA_cpt (eI.symm k).1) (fun k => hUA_open (eI.symm k).1)
      (fun k => hKA_sub (eI.symm k).1) (fun k => hα_sm (eI.symm k).1)
      (β := β_m) (KB := KB_m) (UB := UB_m)
      (fun l => hKB_cpt (eJ.symm l).1) (fun l => hUB_open (eJ.symm l).1)
      (fun l => hKB_sub (eJ.symm l).1) (fun l => hβ_sm (eJ.symm l).1)
      hdisj_m ha_lo hlo_hi hhi_b
    refine ⟨S.Y_shell, S.C_shell, S.Θ_shell, S.Θ_inv, S.Φ_shell, S.δ_b,
      S.hδb_pos, S.hδb_lt, S.hC_cpt, S.hC_sub, S.hY_lie, S.hY_out_h, S.hY_out_C,
      S.hΘ_sm, S.hΘinv_sm, S.hΘ_left, S.hΘ_right, S.hΘ_out, S.hΘ_in,
      S.hΦ_lo, S.hΦ_hi, S.hΦ_out, S.hΦ_in, S.hflow_deriv, ?_⟩
    intro i u hu hα_open hhit
    have hi_in : i ∈ I_m := ⟨u, hu, shellCl_r_le r_M4 n (shellOpen_subset_shellCl r_M4 n hα_open)⟩
    have hα_mem : α i u ∈ ⋃ k : Fin (Fintype.card I_m), α_m k '' KA_m k := by
      refine Set.mem_iUnion.mpr ⟨eI ⟨i, hi_in⟩, u, ?_, ?_⟩
      · change u ∈ KA (eI.symm (eI ⟨i, hi_in⟩)).1; rw [eI.symm_apply_apply]; exact hu
      · change α (eI.symm (eI ⟨i, hi_in⟩)).1 u = α i u; rw [eI.symm_apply_apply]
    have hΘ_mem : S.Θ_shell (α i u) ∈ S.Θ_shell '' (⋃ k : Fin (Fintype.card I_m), α_m k '' KA_m k) :=
      ⟨α i u, hα_mem, rfl⟩
    refine Set.disjoint_left.mp S.hdisj hΘ_mem ?_
    rcases hhit with ⟨⟨hP, hC⟩, hB⟩ | ⟨hS, hB⟩
    · have hBC : S.Θ_shell (α i u) ∈ B_all ∩ shellCl r_M4 n := ⟨hB, hC⟩
      rw [← hBm_eq_cl] at hBC
      exact Or.inl ⟨⟨hP, hC⟩, hBC.1⟩
    · have hC : S.Θ_shell (α i u) ∈ shellCl r_M4 n :=
        shellOpen_subset_shellCl r_M4 n (shellSet_subset_shellOpen r_M4 n hS)
      have hBC : S.Θ_shell (α i u) ∈ B_all ∩ shellCl r_M4 n := ⟨hB, hC⟩
      rw [← hBm_eq_cl] at hBC
      exact Or.inr ⟨hS, hBC.1⟩
  choose Y_m C_m Θ_m Θ_inv_m Φ_m δ_m hδm_pos hδm_lt hCm_cpt hCm_sub hYm_lie hYm_h hYm_C
    hΘm_sm hΘm_inv_sm hΘm_left hΘm_right hΘm_out hΘm_in
    hΦm_lo hΦm_hi hΦm_out hΦm_in hΦm_deriv hdisj_m using hpiece
  -- Pairwise disjointness and local finiteness of `C_m` and `shellOpen r_M4 (3 * m + col.1)`!
  have hsh_disj : ∀ m₁ m₂ : ℕ, m₁ ≠ m₂ →
      Disjoint (shellOpen r_M4 (3 * m₁ + col.1)) (shellOpen r_M4 (3 * m₂ + col.1)) := fun m₁ m₂ hne =>
    (shellCl_disjoint_of_mod3 r_M4 (by omega) (by omega)).mono
      (shellOpen_subset_shellCl r_M4 _) (shellOpen_subset_shellCl r_M4 _)
  have hCm_lf : LocallyFinite C_m := by
    have hlf_cl : LocallyFinite (fun m : ℕ => shellCl r_M4 (3 * m + col.1)) :=
      (locallyFinite_shellCl hr_cont).comp_injective fun m₁ m₂ h => by omega
    intro y
    obtain ⟨V, hV, hfin⟩ := hlf_cl y
    exact ⟨V, hV, hfin.subset fun m ⟨z, hzC, hzV⟩ =>
      ⟨z, shellOpen_subset_shellCl r_M4 _ (hCm_sub m hzC), hzV⟩⟩
  have hCm_union_cl : IsClosed (⋃ m : ℕ, C_m m) := hCm_lf.isClosed_iUnion fun m => (hCm_cpt m).isClosed
  -- Glue `Y_col`, `Θ_col`, `Θ_inv`, `Φ_col`:
  let U_col : Set M := {x : M | a_lo < F x ∧ F x < b_hi}
  have hUcol_open : IsOpen U_col :=
    (isOpen_lt continuous_const hF.continuous).inter (isOpen_lt hF.continuous continuous_const)
  let rawY : ∀ x : M, TangentSpace (𝓘(ℝ, Euc5)) x := fun x =>
    if hx : x ∈ U_col ∧ ∃ m : ℕ, strip.π_M4 x ∈ shellOpen r_M4 (3 * m + col.1) then
      (Y_m hx.2.choose).toFun x
    else 0
  have hrawY_in : ∀ (m : ℕ) (x : M), x ∈ U_col → strip.π_M4 x ∈ shellOpen r_M4 (3 * m + col.1) →
      rawY x = (Y_m m).toFun x := fun m x hxU hxm => by
    have hcond : x ∈ U_col ∧ ∃ m' : ℕ, strip.π_M4 x ∈ shellOpen r_M4 (3 * m' + col.1) := ⟨hxU, m, hxm⟩
    dsimp only [rawY]; rw [dite_eq_left hcond]
    have heq : hcond.2.choose = m := by
      by_contra hne
      exact Set.disjoint_left.mp (hsh_disj _ _ hne) hcond.2.choose_spec hxm
    rw [heq]
  have hrawY_out_C : ∀ x : M, (x ∉ U_col ∨ strip.π_M4 x ∉ ⋃ m : ℕ, C_m m) → rawY x = 0 := fun x hx => by
    by_cases hcond : x ∈ U_col ∧ ∃ m : ℕ, strip.π_M4 x ∈ shellOpen r_M4 (3 * m + col.1)
    · dsimp only [rawY]; rw [dite_eq_left hcond]
      have hnotC : strip.π_M4 x ∉ ⋃ m : ℕ, C_m m := hx.resolve_left (not_not.mpr hcond.1)
      exact hYm_C hcond.2.choose x hcond.1.1 hcond.1.2 fun h => hnotC (Set.mem_iUnion.mpr ⟨_, h⟩)
    · dsimp only [rawY]; exact dite_eq_right hcond
  have hrawY_out_h : ∀ x : M, F x ∉ Set.Ioo h_lo h_hi → rawY x = 0 := fun x hx => by
    by_cases hcond : x ∈ U_col ∧ ∃ m : ℕ, strip.π_M4 x ∈ shellOpen r_M4 (3 * m + col.1)
    · dsimp only [rawY]; rw [dite_eq_left hcond]
      exact hYm_h hcond.2.choose x fun h => hx ⟨lt_trans (by linarith [hδm_pos hcond.2.choose]) h.1,
        lt_trans h.2 (by linarith [hδm_pos hcond.2.choose])⟩
    · dsimp only [rawY]; exact dite_eq_right hcond
  have hrawY_sm : ∀ e' ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M, ContDiffOn ℝ ∞ (chartVec e' rawY) e'.target := by
    intro e' he' z hz
    refine ContDiffAt.contDiffWithinAt ?_
    let x := e'.symm z
    have hcont_symm : ContinuousAt e'.symm z := e'.continuousOn_symm.continuousAt (e'.open_target.mem_nhds hz)
    by_cases hxU : x ∈ U_col
    · by_cases hxC : strip.π_M4 x ∈ ⋃ m : ℕ, C_m m
      · rcases Set.mem_iUnion.mp hxC with ⟨m, hxm⟩
        let O : Set M := U_col ∩ strip.π_M4 ⁻¹' shellOpen r_M4 (3 * m + col.1)
        have hO_open : IsOpen O := strip.hπ_sm.continuousOn.isOpen_inter_preimage hUcol_open (isOpen_shellOpen hr_cont _)
        have hxO : x ∈ O := ⟨hxU, hCm_sub m hxm⟩
        have hev : chartVec e' rawY =ᶠ[𝓝 z] chartVec e' (Y_m m).toFun := by
          filter_upwards [hcont_symm.eventually (hO_open.mem_nhds hxO)] with w hw
          unfold chartVec; rw [hrawY_in m (e'.symm w) hw.1 hw.2]
        exact (((Y_m m).smooth_chartVec e' he').contDiffAt (e'.open_target.mem_nhds hz)).congr_of_eventuallyEq hev
      · let O : Set M := U_col ∩ strip.π_M4 ⁻¹' (⋃ m : ℕ, C_m m)ᶜ
        have hO_open : IsOpen O := strip.hπ_sm.continuousOn.isOpen_inter_preimage hUcol_open hCm_union_cl.isOpen_compl
        have hev : chartVec e' rawY =ᶠ[𝓝 z] fun _ => (0 : Euc5) := by
          filter_upwards [hcont_symm.eventually (hO_open.mem_nhds ⟨hxU, hxC⟩)] with w hw
          unfold chartVec; rw [hrawY_out_C (e'.symm w) (Or.inr hw.2), map_zero, map_zero]
        exact contDiffAt_const.congr_of_eventuallyEq hev
    · -- Outside `U_col`: `F x ≤ a_lo` or `b_hi ≤ F x`, so `F` stays outside `(h_lo, h_hi)` near `x`!
      have hx_out : F x < h_lo ∨ h_hi < F x := by
        have hnot : ¬ (a_lo < F x ∧ F x < b_hi) := hxU
        rw [not_and_or, not_lt, not_lt] at hnot
        exact hnot.imp (fun h => lt_of_le_of_lt h ha_lo) (fun h => lt_of_lt_of_le hhi_b h)
      let O : Set M := {w : M | F w < h_lo ∨ h_hi < F w}
      have hO_open : IsOpen O :=
        (isOpen_lt hF.continuous continuous_const).union (isOpen_lt continuous_const hF.continuous)
      have hev : chartVec e' rawY =ᶠ[𝓝 z] fun _ => (0 : Euc5) := by
        filter_upwards [hcont_symm.eventually (hO_open.mem_nhds hx_out)] with w hw
        unfold chartVec
        rw [hrawY_out_h (e'.symm w) (fun h => hw.elim (fun h1 => by linarith [h.1]) (fun h2 => by linarith [h.2])),
          map_zero, map_zero]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  let Y_col : SmoothVectorField 5 M := ⟨rawY, hrawY_sm⟩
  let Θ_col : M4 → M4 := fun y =>
    if hy : ∃ m : ℕ, y ∈ shellOpen r_M4 (3 * m + col.1) then Θ_m hy.choose y else y
  let Θ_inv : M4 → M4 := fun y =>
    if hy : ∃ m : ℕ, y ∈ shellOpen r_M4 (3 * m + col.1) then Θ_inv_m hy.choose y else y
  let Φ_col : ℝ → M4 → M4 := fun s y =>
    if hy : ∃ m : ℕ, y ∈ shellOpen r_M4 (3 * m + col.1) then Φ_m hy.choose s y else y
  have hΘcol_in : ∀ (m : ℕ) (y : M4), y ∈ shellOpen r_M4 (3 * m + col.1) → Θ_col y = Θ_m m y := fun m y hy => by
    have hcond : ∃ m' : ℕ, y ∈ shellOpen r_M4 (3 * m' + col.1) := ⟨m, hy⟩
    dsimp only [Θ_col]; rw [dite_eq_left hcond]
    have heq : hcond.choose = m := by
      by_contra hne; exact Set.disjoint_left.mp (hsh_disj _ _ hne) hcond.choose_spec hy
    rw [heq]
  have hΘinv_in : ∀ (m : ℕ) (y : M4), y ∈ shellOpen r_M4 (3 * m + col.1) → Θ_inv y = Θ_inv_m m y := fun m y hy => by
    have hcond : ∃ m' : ℕ, y ∈ shellOpen r_M4 (3 * m' + col.1) := ⟨m, hy⟩
    dsimp only [Θ_inv]; rw [dite_eq_left hcond]
    have heq : hcond.choose = m := by
      by_contra hne; exact Set.disjoint_left.mp (hsh_disj _ _ hne) hcond.choose_spec hy
    rw [heq]
  have hΦcol_in : ∀ (m : ℕ) (s : ℝ) (y : M4), y ∈ shellOpen r_M4 (3 * m + col.1) → Φ_col s y = Φ_m m s y := fun m s y hy => by
    have hcond : ∃ m' : ℕ, y ∈ shellOpen r_M4 (3 * m' + col.1) := ⟨m, hy⟩
    dsimp only [Φ_col]; rw [dite_eq_left hcond]
    have heq : hcond.choose = m := by
      by_contra hne; exact Set.disjoint_left.mp (hsh_disj _ _ hne) hcond.choose_spec hy
    rw [heq]
  have hΘcol_out_C : ∀ y ∉ ⋃ m : ℕ, C_m m, Θ_col y = y := fun y hy => by
    by_cases hcond : ∃ m : ℕ, y ∈ shellOpen r_M4 (3 * m + col.1)
    · dsimp only [Θ_col]; rw [dite_eq_left hcond]
      exact hΘm_out hcond.choose y fun h => hy (Set.mem_iUnion.mpr ⟨_, h⟩)
    · dsimp only [Θ_col]; exact dite_eq_right hcond
  have hΘinv_out_C : ∀ y ∉ ⋃ m : ℕ, C_m m, Θ_inv y = y := fun y hy => by
    by_cases hcond : ∃ m : ℕ, y ∈ shellOpen r_M4 (3 * m + col.1)
    · dsimp only [Θ_inv]; rw [dite_eq_left hcond]
      have hnot : y ∉ C_m hcond.choose := fun h => hy (Set.mem_iUnion.mpr ⟨_, h⟩)
      have h1 := hΘm_out hcond.choose y hnot
      have h2 := congrArg (Θ_inv_m hcond.choose) h1
      rw [hΘm_left hcond.choose y] at h2
      exact h2.symm
    · dsimp only [Θ_inv]; exact dite_eq_right hcond
  have hΘcol_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Θ_col := fun y => by
    by_cases hyC : y ∈ ⋃ m : ℕ, C_m m
    · rcases Set.mem_iUnion.mp hyC with ⟨m, hmy⟩
      refine (hΘm_sm m y).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_shellOpen hr_cont _).mem_nhds (hCm_sub m hmy)] with z hz
      exact hΘcol_in m z hz
    · refine contMDiffAt_id.congr_of_eventuallyEq ?_
      filter_upwards [hCm_union_cl.isOpen_compl.mem_nhds hyC] with z hz
      exact hΘcol_out_C z hz
  have hΘinv_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Θ_inv := fun y => by
    by_cases hyC : y ∈ ⋃ m : ℕ, C_m m
    · rcases Set.mem_iUnion.mp hyC with ⟨m, hmy⟩
      refine (hΘm_inv_sm m y).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_shellOpen hr_cont _).mem_nhds (hCm_sub m hmy)] with z hz
      exact hΘinv_in m z hz
    · refine contMDiffAt_id.congr_of_eventuallyEq ?_
      filter_upwards [hCm_union_cl.isOpen_compl.mem_nhds hyC] with z hz
      exact hΘinv_out_C z hz
  have hΘm_sh_in : ∀ m : ℕ, ∀ y ∈ shellOpen r_M4 (3 * m + col.1), Θ_m m y ∈ shellOpen r_M4 (3 * m + col.1) := fun m y hy => by
    by_cases hC : y ∈ C_m m
    · exact hCm_sub m (hΘm_in m y hC)
    · rwa [hΘm_out m y hC]
  have hΘinvm_sh_in : ∀ m : ℕ, ∀ y ∈ shellOpen r_M4 (3 * m + col.1), Θ_inv_m m y ∈ shellOpen r_M4 (3 * m + col.1) := fun m y hy => by
    by_cases hC : Θ_inv_m m y ∈ C_m m
    · exact hCm_sub m hC
    · have h1 := hΘm_out m (Θ_inv_m m y) hC
      rw [hΘm_right m y] at h1; rwa [← h1]
  have hΦm_sh_in : ∀ m : ℕ, ∀ s, ∀ y ∈ shellOpen r_M4 (3 * m + col.1), Φ_m m s y ∈ shellOpen r_M4 (3 * m + col.1) := fun m s y hy => by
    by_cases hC : y ∈ C_m m
    · exact hCm_sub m (hΦm_in m s y hC)
    · rwa [hΦm_out m s y hC]
  refine ⟨{
    Y_col := Y_col
    Θ_col := Θ_col
    Θ_inv := Θ_inv
    Φ_col := Φ_col
    hY_lie := fun x => by
      by_cases hcond : x ∈ U_col ∧ ∃ m : ℕ, strip.π_M4 x ∈ shellOpen r_M4 (3 * m + col.1)
      · unfold SmoothVectorField.lieDeriv
        change mfderivReal 5 F x (rawY x) = 0
        rw [hrawY_in hcond.2.choose x hcond.1 hcond.2.choose_spec]
        exact hYm_lie hcond.2.choose x
      · unfold SmoothVectorField.lieDeriv
        change mfderivReal 5 F x (rawY x) = 0
        dsimp only [rawY]; rw [dite_eq_right hcond, map_zero]
    hY_out_h := hrawY_out_h
    hY_out_shells := fun x h1 h2 hnot => by
      have hnc : ¬ (x ∈ U_col ∧ ∃ m : ℕ, strip.π_M4 x ∈ shellOpen r_M4 (3 * m + col.1)) := fun h =>
        let ⟨m, hm⟩ := h.2; hnot m hm
      dsimp only [Y_col, rawY]; exact dite_eq_right hnc
    hΘ_sm := hΘcol_sm
    hΘinv_sm := hΘinv_sm
    hΘ_left := fun y => by
      by_cases hcond : ∃ m : ℕ, y ∈ shellOpen r_M4 (3 * m + col.1)
      · rcases hcond with ⟨m, hm⟩
        rw [hΘcol_in m y hm, hΘinv_in m _ (hΘm_sh_in m y hm), hΘm_left m y]
      · have h1 : Θ_col y = y := dite_eq_right hcond
        have h2 : Θ_inv y = y := dite_eq_right hcond
        rw [h1, h2]
    hΘ_right := fun y => by
      by_cases hcond : ∃ m : ℕ, y ∈ shellOpen r_M4 (3 * m + col.1)
      · rcases hcond with ⟨m, hm⟩
        rw [hΘinv_in m y hm, hΘcol_in m _ (hΘinvm_sh_in m y hm), hΘm_right m y]
      · have h1 : Θ_inv y = y := dite_eq_right hcond
        have h2 : Θ_col y = y := dite_eq_right hcond
        rw [h1, h2]
    hΘ_shell_in := fun m y hy => by rw [hΘcol_in m y hy]; exact hΘm_sh_in m y hy
    hΘ_out := fun y hnot => by
      have hnc : ¬ ∃ m : ℕ, y ∈ shellOpen r_M4 (3 * m + col.1) := fun ⟨m, hm⟩ => hnot m hm
      dsimp only [Θ_col]; exact dite_eq_right hnc
    hΦ_lo_ev := fun y => by
      by_cases hcond : ∃ m : ℕ, y ∈ shellOpen r_M4 (3 * m + col.1)
      · rcases hcond with ⟨m, hm⟩
        exact ⟨δ_m m, hδm_pos m, fun s hs => by rw [hΦcol_in m s y hm]; exact hΦm_lo m s hs y⟩
      · exact ⟨1, zero_lt_one, fun s _ => by dsimp only [Φ_col]; exact dite_eq_right hcond⟩
    hΦ_hi_ev := fun y => by
      by_cases hcond : ∃ m : ℕ, y ∈ shellOpen r_M4 (3 * m + col.1)
      · rcases hcond with ⟨m, hm⟩
        exact ⟨δ_m m, hδm_pos m, fun s hs => by rw [hΦcol_in m s y hm, hΘcol_in m y hm]; exact hΦm_hi m s hs y⟩
      · exact ⟨1, zero_lt_one, fun s _ => by dsimp only [Φ_col, Θ_col]; rw [dite_eq_right hcond, dite_eq_right hcond]⟩
    hflow_deriv := fun y s hs e' he' hsrc' => by
      let X_new := X.add (Y_col.smul (X.lieDeriv F) (X.contMDiff_lieDeriv hF))
      change HasDerivAt (fun τ => e' (strip.Ψ (Φ_col τ y, τ)))
        ((X.lieDeriv F (strip.Ψ (Φ_col s y, s)))⁻¹ • chartVec e' X_new.toFun (e' (strip.Ψ (Φ_col s y, s)))) s
      by_cases hcond : ∃ m : ℕ, y ∈ shellOpen r_M4 (3 * m + col.1)
      · rcases hcond with ⟨m, hm⟩
        have hΦeq : ∀ τ, Φ_col τ y = Φ_m m τ y := fun τ => hΦcol_in m τ y hm
        have hsrc_m : strip.Ψ (Φ_m m s y, s) ∈ e'.source := by rwa [← hΦeq s]
        have hmem_m : strip.Ψ (Φ_m m s y, s) ∈ U_col := strip.hΨ_mem _ s hs
        have hπ_m : strip.π_M4 (strip.Ψ (Φ_m m s y, s)) ∈ shellOpen r_M4 (3 * m + col.1) := by
          rw [(strip.hΨ_inv _ s hs).1]; exact hΦm_sh_in m s y hm
        have hYeq : Y_col.toFun (strip.Ψ (Φ_m m s y, s)) = (Y_m m).toFun (strip.Ψ (Φ_m m s y, s)) :=
          hrawY_in m _ hmem_m hπ_m
        have hcv_eq : chartVec e' X_new.toFun (e' (strip.Ψ (Φ_m m s y, s))) =
            chartVec e' (X.add ((Y_m m).smul (X.lieDeriv F) (X.contMDiff_lieDeriv hF))).toFun
              (e' (strip.Ψ (Φ_m m s y, s))) := by
          unfold chartVec; rw [e'.left_inv hsrc_m]
          change tangentSpaceCastModel (𝓘(ℝ, Euc5)) _ (mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e' (strip.Ψ (Φ_m m s y, s))
            (X.toFun _ + X.lieDeriv F _ • Y_col.toFun _)) = _
          rw [hYeq]; rfl
        have hfn_eq : (fun τ => e' (strip.Ψ (Φ_col τ y, τ))) = fun τ => e' (strip.Ψ (Φ_m m τ y, τ)) := by
          funext τ; rw [hΦeq τ]
        rw [hfn_eq, hΦeq s, hcv_eq]
        exact hΦm_deriv m y s hs e' he' hsrc_m
      · have hΦeq : ∀ τ, Φ_col τ y = y := fun τ => dite_eq_right hcond
        have hsrc_y : strip.Ψ (y, s) ∈ e'.source := by rwa [← hΦeq s]
        have hY0 : Y_col.toFun (strip.Ψ (y, s)) = 0 := by
          have hnc : ¬ (strip.Ψ (y, s) ∈ U_col ∧ ∃ m : ℕ, strip.π_M4 (strip.Ψ (y, s)) ∈ shellOpen r_M4 (3 * m + col.1)) := by
            rintro ⟨_, m, hm⟩
            rw [(strip.hΨ_inv y s hs).1] at hm
            exact hcond ⟨m, hm⟩
          dsimp only [Y_col, rawY]; exact dite_eq_right hnc
        have hcv_eq : chartVec e' X_new.toFun (e' (strip.Ψ (y, s))) =
            chartVec e' X.toFun (e' (strip.Ψ (y, s))) := by
          unfold chartVec; rw [e'.left_inv hsrc_y]
          change tangentSpaceCastModel (𝓘(ℝ, Euc5)) _ (mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e' (strip.Ψ (y, s))
            (X.toFun _ + X.lieDeriv F _ • Y_col.toFun _)) = _
          rw [hY0, smul_zero, add_zero]
        have hfn_eq : (fun τ => e' (strip.Ψ (Φ_col τ y, τ))) = fun τ => e' (strip.Ψ (y, τ)) := by
          funext τ; rw [hΦeq τ]
        rw [hfn_eq, hΦeq s, hcv_eq]
        exact strip.hΨ_flow y s hs e' he' hsrc_y }, ?_⟩
  -- Verify global disjointness of `Θ_col (α i u)` from `(Prev_set ∪ ⋃ m, shellSet r_M4 (3 * m + col.1)) ∩ B_all`!
  intro i u hu ⟨hPS, hB⟩
  dsimp only at hPS hB
  by_cases hcond : ∃ m : ℕ, α i u ∈ shellOpen r_M4 (3 * m + col.1)
  · rcases hcond with ⟨m, hm⟩
    have hΘeq : Θ_col (α i u) = Θ_m m (α i u) := hΘcol_in m (α i u) hm
    have hΘ_open : Θ_m m (α i u) ∈ shellOpen r_M4 (3 * m + col.1) := hΘm_sh_in m (α i u) hm
    rw [hΘeq] at hPS hB
    refine hdisj_m m i u hu hm ?_
    rcases hPS with hP | hU
    · exact Or.inl ⟨⟨hP, shellOpen_subset_shellCl r_M4 _ hΘ_open⟩, hB⟩
    · rcases Set.mem_iUnion.mp hU with ⟨m', hm'⟩
      have heqm : m' = m := by
        by_contra hne
        exact Set.disjoint_left.mp (hsh_disj m' m hne) (shellSet_subset_shellOpen r_M4 _ hm') hΘ_open
      subst heqm
      exact Or.inr ⟨hm', hB⟩
  · have hΘeq : Θ_col (α i u) = α i u := dite_eq_right hcond
    rw [hΘeq] at hPS hB
    rcases hPS with hP | hU
    · exact hdisj_prev i u hu ⟨hP, hB⟩
    · rcases Set.mem_iUnion.mp hU with ⟨m, hm⟩
      exact hcond ⟨m, shellSet_subset_shellOpen r_M4 _ hm⟩

/-- Packaged output of the **3-Color Global Locally-Finite Codimension-2 Separating Flow Perturbation**. -/
structure W2SwarmEscapeGlobalSep5D
    {M I J : Type*} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F r_sm : M → ℝ} {hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F}
    {X : SmoothVectorField 5 M} {a_lo c₁ c₂ b_hi : ℝ}
    {hreg : ∀ x : M, F x = (c₁ + c₂) / 2 → ¬ IsCriticalPt 5 F x}
    (strip : W2SwarmStripProduct5D F hF X a_lo ((c₁ + c₂) / 2) b_hi hreg)
    {m₁ m₂ : ℕ}
    (α : I → Euc m₁ → M) (KA : I → Set (Euc m₁))
    (β : J → Euc m₂ → M) (KB : J → Set (Euc m₂)) where
  X_sep : SmoothVectorField 5 M
  R_sep : ℝ
  δ_buf : ℝ
  Θ_tot : {x : M // F x = (c₁ + c₂) / 2} → {x : M // F x = (c₁ + c₂) / 2}
  Θ_tot_inv : {x : M // F x = (c₁ + c₂) / 2} → {x : M // F x = (c₁ + c₂) / 2}
  Φ_tot : ℝ → {x : M // F x = (c₁ + c₂) / 2} → {x : M // F x = (c₁ + c₂) / 2}
  hR_nn : 0 ≤ R_sep
  hδ_pos : 0 < δ_buf
  hδ_lt : c₁ + δ_buf < c₂ - δ_buf
  hX_lie : ∀ x, X_sep.lieDeriv F x = X.lieDeriv F x
  hX_out : ∀ x, F x ∉ Set.Ioo (c₁ + δ_buf) (c₂ - δ_buf) → X_sep.toFun x = X.toFun x
  hX_spread : ∀ a b, a ≤ b → ∀ γ : ℝ → M, IsPosCollinearCurve X_sep γ a b →
    |r_sm (γ b) - r_sm (γ a)| ≤ R_sep
  hΘ_sm :
    let _ := regularLevelChartedSpace hF hreg
    ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Θ_tot
  hΘinv_sm :
    let _ := regularLevelChartedSpace hF hreg
    ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Θ_tot_inv
  hΘ_left : ∀ y, Θ_tot_inv (Θ_tot y) = y
  hΘ_right : ∀ y, Θ_tot (Θ_tot_inv y) = y
  hΦ_lo : ∀ y, ∀ s ≤ c₁ + δ_buf, Φ_tot s y = y
  hΦ_hi : ∀ y, ∀ s, c₂ - δ_buf ≤ s → Φ_tot s y = Θ_tot y
  hflow_deriv : ∀ (y : {x : M // F x = (c₁ + c₂) / 2}) (s : ℝ), s ∈ Set.Ioo a_lo b_hi →
    ∀ e' ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M, strip.Ψ (Φ_tot s y, s) ∈ e'.source →
      HasDerivAt (fun τ => e' (strip.Ψ (Φ_tot τ y, τ)))
        ((X_sep.lieDeriv F (strip.Ψ (Φ_tot s y, s)))⁻¹ •
          chartVec e' X_sep.toFun (e' (strip.Ψ (Φ_tot s y, s)))) s
  hsep_M4 : ∀ i : I, ∀ u ∈ KA i, ∀ j : J, ∀ v ∈ KB j,
    Θ_tot (strip.π_M4 (α i u)) ≠ strip.π_M4 (β j v)
  hsep_end : ∀ i : I, ∀ u ∈ KA i, ∀ j : J, ∀ v ∈ KB j,
    strip.Ψ (Φ_tot c₂ (strip.π_M4 (α i u)), c₂) ≠ β j v

set_option maxHeartbeats 1800000 in
/-- **3-Color Global Locally-Finite Codimension-2 Separating Flow Perturbation (`w2_swarm_escape_global_codim2_sep_5d`)**:
Given ANY bounded-spread gradient-like field `(F, X, R)` on a 5-manifold `M` with regular band
`[a_lo, b_hi]` (`a_lo < c₁ < c₂ < b_hi`), compact radial-height sublevels, and radially finite
smooth families `α : I → Euc m₁ → M` (at level `c₁`) and `β : J → Euc m₂ → M` (at level `c₂`) with
`m₁ + m₂ < 4`, constructs a smooth field `X_sep` preserving `X.lieDeriv F` identically everywhere,
unchanged outside `F⁻¹(c₁ + δ_buf, c₂ - δ_buf)`, with uniform global radial spread `R_sep`, whose
exact closed-form normalized flow separates EVERY `α i '' KA i` from EVERY `β j '' KB j`! -/
theorem w2_swarm_escape_global_codim2_sep_5d
    {M I J : Type*} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F r_sm : M → ℝ}
    (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hr_cont : Continuous r_sm)
    {F_min F_max a_lo c₁ c₂ b_hi : ℝ}
    (hF_bounds : ∀ x : M, F_min ≤ F x ∧ F x ≤ F_max)
    (hF_lo : F_min ≤ a_lo) (ha_c₁ : a_lo < c₁) (hc₁_c₂ : c₁ < c₂) (hc₂_b : c₂ < b_hi) (hF_hi : b_hi ≤ F_max)
    {X : SmoothVectorField 5 M}
    (hX_nn : ∀ x : M, 0 ≤ X.lieDeriv F x)
    {R : ℝ} (hR_nn : 0 ≤ R)
    (hX_spread : ∀ a b, a ≤ b → ∀ γ : ℝ → M, IsPosCollinearCurve X γ a b →
      |r_sm (γ b) - r_sm (γ a)| ≤ R)
    (hK_cpt : ∀ s : ℝ, IsCompact {x : M | a_lo ≤ F x ∧ F x ≤ b_hi ∧ r_sm x ≤ s})
    (hX_pos : ∀ x : M, a_lo ≤ F x → F x ≤ b_hi → 0 < X.lieDeriv F x)
    (hreg : ∀ x : M, F x = (c₁ + c₂) / 2 → ¬ IsCriticalPt 5 F x)
    (strip : W2SwarmStripProduct5D F hF X a_lo ((c₁ + c₂) / 2) b_hi hreg)
    {m₁ m₂ : ℕ} (hdim : m₁ + m₂ < 4)
    {α : I → Euc m₁ → M} {KA UA : I → Set (Euc m₁)}
    (hKA_cpt : ∀ i, IsCompact (KA i)) (hUA_open : ∀ i, IsOpen (UA i)) (hKA_sub : ∀ i, KA i ⊆ UA i)
    (hα_sm : ∀ i, ContMDiffOn (𝓘(ℝ, Euc m₁)) (𝓘(ℝ, Euc5)) ∞ (α i) (UA i))
    (hα_lvl : ∀ i, ∀ u ∈ UA i, F (α i u) = c₁)
    (hα_fin : ∀ s : ℝ, {i : I | ∃ u ∈ KA i, r_sm (α i u) ≤ s}.Finite)
    {β : J → Euc m₂ → M} {KB UB : J → Set (Euc m₂)}
    (hKB_cpt : ∀ j, IsCompact (KB j)) (hUB_open : ∀ j, IsOpen (UB j)) (hKB_sub : ∀ j, KB j ⊆ UB j)
    (hβ_sm : ∀ j, ContMDiffOn (𝓘(ℝ, Euc m₂)) (𝓘(ℝ, Euc5)) ∞ (β j) (UB j))
    (hβ_lvl : ∀ j, ∀ v ∈ UB j, F (β j v) = c₂)
    (hβ_fin : ∀ s : ℝ, {j : J | ∃ v ∈ KB j, r_sm (β j v) ≤ s}.Finite) :
    Nonempty (W2SwarmEscapeGlobalSep5D (r_sm := r_sm) strip α KA β KB) := by
  classical
  let c_mid : ℝ := (c₁ + c₂) / 2
  let M4 := {x : M // F x = c_mid}
  let _ : ChartedSpace Euc4 M4 := regularLevelChartedSpace hF hreg
  let _ : IsManifold (𝓘(ℝ, Euc4)) ∞ M4 := (regular_level_is_smooth_4manifold hF hreg).1
  have hmid_oo : a_lo < c_mid ∧ c_mid < b_hi := ⟨by dsimp [c_mid]; linarith, by dsimp [c_mid]; linarith⟩
  have hX_pos_oo : ∀ x : M, a_lo < F x → F x < b_hi → 0 < X.lieDeriv F x :=
    fun x h1 h2 => hX_pos x h1.le h2.le
  let r_M4 : M4 → ℝ := fun y => r_sm y.1
  have hrM4_cont : Continuous r_M4 := hr_cont.comp continuous_subtype_val
  have hrM4_sub_cpt : ∀ s : ℝ, IsCompact {y : M4 | r_M4 y ≤ s} := fun s => by
    let K5 : Set M := {x : M | F x = c_mid ∧ r_sm x ≤ s}
    have hK5_cpt : IsCompact K5 :=
      (hK_cpt s).of_isClosed_subset
        ((isClosed_eq hF.continuous continuous_const).inter (isClosed_le hr_cont continuous_const))
        fun x hx => ⟨by rw [hx.1]; exact hmid_oo.1.le, by rw [hx.1]; exact hmid_oo.2.le, hx.2⟩
    have hEq : (Subtype.val : M4 → M) '' {y : M4 | r_M4 y ≤ s} = K5 := by
      ext x; constructor
      · rintro ⟨y, hy, rfl⟩; exact ⟨y.2, hy⟩
      · rintro ⟨hxF, hxr⟩; exact ⟨⟨x, hxF⟩, hxr, rfl⟩
    exact (Topology.IsInducing.subtypeVal'.isCompact_iff).mpr (hEq.symm ▸ hK5_cpt)
  have hstrip_rad : ∀ (y : M4) (s : ℝ), s ∈ Set.Ioo a_lo b_hi → |r_sm (strip.Ψ (y, s)) - r_M4 y| ≤ R :=
    fun y s hs => strip.radial_spread hmid_oo hX_pos_oo hX_spread y hs
  have hπ_rad : ∀ x : M, a_lo < F x → F x < b_hi → |r_sm x - r_M4 (strip.π_M4 x)| ≤ R := fun x h1 h2 => by
    have h := hstrip_rad (strip.π_M4 x) (F x) ⟨h1, h2⟩
    rwa [strip.hUcol_inv x h1 h2] at h
  -- Uniform lower bound `r_min` on `shellCl r_M4 0` and uniform width `W_shell`:
  have hex_rmin : ∃ r_min : ℝ, r_min ≤ 5 / 4 ∧ ∀ y ∈ shellCl r_M4 0, r_min ≤ r_M4 y := by
    by_cases hne : (shellCl r_M4 0).Nonempty
    · obtain ⟨y₀, hy₀, hmin⟩ := (isCompact_shellCl hrM4_cont hrM4_sub_cpt 0).exists_isMinOn hne hrM4_cont.continuousOn
      exact ⟨r_M4 y₀, hy₀, fun y hy => hmin hy⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨0, by norm_num, fun y hy => (hne ▸ hy).elim⟩
  obtain ⟨r_min, hrmin_le_54, hrmin_le⟩ := hex_rmin
  let W_shell : ℝ := max (3 / 2 : ℝ) (5 / 4 - r_min + 1)
  have hW_pos : 0 ≤ W_shell := le_trans (by norm_num) (le_max_left _ _)
  have hW_32 : (3 / 2 : ℝ) ≤ W_shell := le_max_left _ _
  have hW_0 : 5 / 4 - r_min + 1 ≤ W_shell := le_max_right _ _
  have hsh_width : ∀ (n : ℕ) (y₁ y₂ : M4), y₁ ∈ shellOpen r_M4 n → y₂ ∈ shellOpen r_M4 n →
      |r_M4 y₂ - r_M4 y₁| ≤ W_shell := fun n y₁ y₂ h1 h2 => by
    cases n with
    | zero =>
      have h1lo := hrmin_le y₁ (shellOpen_subset_shellCl r_M4 0 h1)
      have h2lo := hrmin_le y₂ (shellOpen_subset_shellCl r_M4 0 h2)
      have h1hi : r_M4 y₁ < 5 / 4 := h1
      have h2hi : r_M4 y₂ < 5 / 4 := h2
      rw [abs_le]; exact ⟨by linarith, by linarith⟩
    | succ n =>
      rw [abs_le]; exact ⟨by linarith [h1.1, h1.2, h2.1, h2.2], by linarith [h1.1, h1.2, h2.1, h2.2]⟩
  -- Project `α` and `β` into `M4`:
  let α₀ : I → Euc m₁ → M4 := fun i u => strip.π_M4 (α i u)
  let β₀ : J → Euc m₂ → M4 := fun j v => strip.π_M4 (β j v)
  have hα₀_sm : ∀ i, ContMDiffOn (𝓘(ℝ, Euc m₁)) (𝓘(ℝ, Euc4)) ∞ (α₀ i) (UA i) := fun i =>
    strip.hπ_sm.comp (hα_sm i) fun u hu => by
      change a_lo < F (α i u) ∧ F (α i u) < b_hi; rw [hα_lvl i u hu]; exact ⟨ha_c₁, hc₁_c₂.trans hc₂_b⟩
  have hβ₀_sm : ∀ j, ContMDiffOn (𝓘(ℝ, Euc m₂)) (𝓘(ℝ, Euc4)) ∞ (β₀ j) (UB j) := fun j =>
    strip.hπ_sm.comp (hβ_sm j) fun v hv => by
      change a_lo < F (β j v) ∧ F (β j v) < b_hi; rw [hβ_lvl j v hv]; exact ⟨ha_c₁.trans hc₁_c₂, hc₂_b⟩
  have hα₀_fin : ∀ s : ℝ, {i : I | ∃ u ∈ KA i, r_M4 (α₀ i u) ≤ s}.Finite := fun s =>
    (hα_fin (s + R)).subset fun i ⟨u, hu, hle⟩ => by
      have hrad := hπ_rad (α i u) (by rw [hα_lvl i u (hKA_sub i hu)]; exact ha_c₁)
        (by rw [hα_lvl i u (hKA_sub i hu)]; exact hc₁_c₂.trans hc₂_b)
      exact ⟨u, hu, by linarith [(abs_le.mp hrad).2]⟩
  have hβ₀_fin : ∀ s : ℝ, {j : J | ∃ v ∈ KB j, r_M4 (β₀ j v) ≤ s}.Finite := fun s =>
    (hβ_fin (s + R)).subset fun j ⟨v, hv, hle⟩ => by
      have hrad := hπ_rad (β j v) (by rw [hβ_lvl j v (hKB_sub j hv)]; exact ha_c₁.trans hc₁_c₂)
        (by rw [hβ_lvl j v (hKB_sub j hv)]; exact hc₂_b)
      exact ⟨v, hv, by linarith [(abs_le.mp hrad).2]⟩
  -- Three disjoint height sub-bands `(h0, h1)`, `(h1, h2)`, `(h2, h3)` strictly inside `(c₁, c₂)`:
  let δ_buf : ℝ := (c₂ - c₁) / 5
  have hδ_pos : 0 < δ_buf := by dsimp [δ_buf]; linarith
  let h0 : ℝ := c₁ + δ_buf
  let h1 : ℝ := c₁ + 2 * δ_buf
  let h2 : ℝ := c₁ + 3 * δ_buf
  let h3 : ℝ := c₁ + 4 * δ_buf
  have hh3_eq : h3 = c₂ - δ_buf := by dsimp [h3, δ_buf]; ring
  have hδ_lt : c₁ + δ_buf < c₂ - δ_buf := by dsimp [δ_buf]; linarith
  -- Color 0 layer on `(h0, h1)`:
  obtain ⟨L0, hL0_disj⟩ := w2_swarm_escape_one_color_layer_5d strip hX_pos_oo hrM4_cont hrM4_sub_cpt hdim
    hKA_cpt hUA_open hKA_sub hα₀_sm hα₀_fin hKB_cpt hUB_open hKB_sub hβ₀_sm hβ₀_fin
    (0 : Fin 3) ∅ isClosed_empty (fun _ _ _ h => h.1.elim)
    (h_lo := h0) (h_hi := h1)
    (by dsimp [h0]; linarith) (by dsimp [h0, h1]; linarith) (by dsimp [h1, δ_buf]; linarith)
  have hL0_disp : ∀ y : M4, |r_M4 (L0.Θ_col y) - r_M4 y| ≤ W_shell := fun y => by
    by_cases hcond : ∃ m : ℕ, y ∈ shellOpen r_M4 (3 * m + (0 : Fin 3).1)
    · rcases hcond with ⟨m, hm⟩
      exact hsh_width _ y (L0.Θ_col y) hm (L0.hΘ_shell_in m y hm)
    · push Not at hcond; rw [L0.hΘ_out y hcond, sub_self, abs_zero]; exact hW_pos
  -- Color 1 layer on `(h1, h2)` with `α₁ := L0.Θ_col ∘ α₀` and `Prev₁ := ⋃ m, shellSet r_M4 (3 * m)`:
  let α₁ : I → Euc m₁ → M4 := fun i u => L0.Θ_col (α₀ i u)
  have hα₁_sm : ∀ i, ContMDiffOn (𝓘(ℝ, Euc m₁)) (𝓘(ℝ, Euc4)) ∞ (α₁ i) (UA i) := fun i =>
    L0.hΘ_sm.comp_contMDiffOn (hα₀_sm i)
  have hα₁_fin : ∀ s : ℝ, {i : I | ∃ u ∈ KA i, r_M4 (α₁ i u) ≤ s}.Finite := fun s =>
    (hα₀_fin (s + W_shell)).subset fun i ⟨u, hu, hle⟩ =>
      ⟨u, hu, by linarith [(abs_le.mp (hL0_disp (α₀ i u))).1]⟩
  let Prev1 : Set M4 := ⋃ m : ℕ, shellSet r_M4 (3 * m + (0 : Fin 3).1)
  have hPrev1_cl : IsClosed Prev1 :=
    ((locallyFinite_shellCl hrM4_cont).comp_injective (fun m₁ m₂ (h : 3 * m₁ + 0 = 3 * m₂ + 0) => by omega)).subset
      (fun m => (shellSet_subset_shellOpen r_M4 _).trans (shellOpen_subset_shellCl r_M4 _))
      |>.isClosed_iUnion fun m => isClosed_shellSet hrM4_cont _
  obtain ⟨L1, hL1_disj⟩ := w2_swarm_escape_one_color_layer_5d strip hX_pos_oo hrM4_cont hrM4_sub_cpt hdim
    hKA_cpt hUA_open hKA_sub hα₁_sm hα₁_fin hKB_cpt hUB_open hKB_sub hβ₀_sm hβ₀_fin
    (1 : Fin 3) Prev1 hPrev1_cl (fun i u hu h => hL0_disj i u hu ⟨Or.inr h.1, h.2⟩)
    (h_lo := h1) (h_hi := h2)
    (by dsimp [h1]; linarith) (by dsimp [h1, h2]; linarith) (by dsimp [h2, δ_buf]; linarith)
  have hL1_disp : ∀ y : M4, |r_M4 (L1.Θ_col y) - r_M4 y| ≤ W_shell := fun y => by
    by_cases hcond : ∃ m : ℕ, y ∈ shellOpen r_M4 (3 * m + (1 : Fin 3).1)
    · rcases hcond with ⟨m, hm⟩
      exact hsh_width _ y (L1.Θ_col y) hm (L1.hΘ_shell_in m y hm)
    · push Not at hcond; rw [L1.hΘ_out y hcond, sub_self, abs_zero]; exact hW_pos
  -- Color 2 layer on `(h2, h3)` with `α₂ := L1.Θ_col ∘ α₁` and `Prev₂ := Prev1 ∪ ⋃ m, shellSet r_M4 (3 * m + 1)`:
  let α₂ : I → Euc m₁ → M4 := fun i u => L1.Θ_col (α₁ i u)
  have hα₂_sm : ∀ i, ContMDiffOn (𝓘(ℝ, Euc m₁)) (𝓘(ℝ, Euc4)) ∞ (α₂ i) (UA i) := fun i =>
    L1.hΘ_sm.comp_contMDiffOn (hα₁_sm i)
  have hα₂_fin : ∀ s : ℝ, {i : I | ∃ u ∈ KA i, r_M4 (α₂ i u) ≤ s}.Finite := fun s =>
    (hα₁_fin (s + W_shell)).subset fun i ⟨u, hu, hle⟩ =>
      ⟨u, hu, by linarith [(abs_le.mp (hL1_disp (α₁ i u))).1]⟩
  let Prev2 : Set M4 := Prev1 ∪ ⋃ m : ℕ, shellSet r_M4 (3 * m + (1 : Fin 3).1)
  have hPrev2_cl : IsClosed Prev2 :=
    hPrev1_cl.union
      (((locallyFinite_shellCl hrM4_cont).comp_injective (fun m₁ m₂ (h : 3 * m₁ + 1 = 3 * m₂ + 1) => by omega)).subset
        (fun m => (shellSet_subset_shellOpen r_M4 _).trans (shellOpen_subset_shellCl r_M4 _))
        |>.isClosed_iUnion fun m => isClosed_shellSet hrM4_cont _)
  obtain ⟨L2, hL2_disj⟩ := w2_swarm_escape_one_color_layer_5d strip hX_pos_oo hrM4_cont hrM4_sub_cpt hdim
    hKA_cpt hUA_open hKA_sub hα₂_sm hα₂_fin hKB_cpt hUB_open hKB_sub hβ₀_sm hβ₀_fin
    (2 : Fin 3) Prev2 hPrev2_cl hL1_disj
    (h_lo := h2) (h_hi := h3)
    (by dsimp [h2]; linarith) (by dsimp [h2, h3]; linarith) (by dsimp [h3, δ_buf]; linarith)
  -- Assemble total perturbation `Y_tot`, vector field `X_sep`, diffeomorphism `Θ_tot`, and flow `Φ_tot`!
  let Y_tot : SmoothVectorField 5 M := (L0.Y_col.add L1.Y_col).add L2.Y_col
  let X_sep : SmoothVectorField 5 M := X.add (Y_tot.smul (X.lieDeriv F) (X.contMDiff_lieDeriv hF))
  let Θ_tot : M4 → M4 := L2.Θ_col ∘ L1.Θ_col ∘ L0.Θ_col
  let Θ_tot_inv : M4 → M4 := L0.Θ_inv ∘ L1.Θ_inv ∘ L2.Θ_inv
  let Φ_tot : ℝ → M4 → M4 := fun s y =>
    if s ≤ h1 then L0.Φ_col s y
    else if s ≤ h2 then L1.Φ_col s (L0.Θ_col y)
    else L2.Φ_col s (L1.Θ_col (L0.Θ_col y))
  have hYtot_lie : ∀ x, Y_tot.lieDeriv F x = 0 := fun x => by
    dsimp only [Y_tot]
    rw [SmoothVectorField.lieDeriv_add, SmoothVectorField.lieDeriv_add, L0.hY_lie x, L1.hY_lie x, L2.hY_lie x]
    ring
  have hXsep_lie : ∀ x, X_sep.lieDeriv F x = X.lieDeriv F x := fun x => by
    dsimp only [X_sep]
    rw [SmoothVectorField.lieDeriv_add, SmoothVectorField.lieDeriv_smul, hYtot_lie x, mul_zero, add_zero]
  have hYtot_out : ∀ x, F x ∉ Set.Ioo (c₁ + δ_buf) (c₂ - δ_buf) → Y_tot.toFun x = 0 := fun x hx => by
    have h0' : F x ∉ Set.Ioo h0 h1 := fun h => hx ⟨h.1, by dsimp [h1, δ_buf] at h ⊢; linarith [h.2]⟩
    have h1' : F x ∉ Set.Ioo h1 h2 := fun h => hx ⟨by dsimp [h1, δ_buf] at h ⊢; linarith [h.1], by dsimp [h2, δ_buf] at h ⊢; linarith [h.2]⟩
    have h2' : F x ∉ Set.Ioo h2 h3 := fun h => hx ⟨by dsimp [h2, δ_buf] at h ⊢; linarith [h.1], by rw [← hh3_eq]; exact h.2⟩
    change (L0.Y_col.toFun x + L1.Y_col.toFun x) + L2.Y_col.toFun x = 0
    rw [L0.hY_out_h x h0', L1.hY_out_h x h1', L2.hY_out_h x h2', add_zero, add_zero]
  have hXsep_out : ∀ x, F x ∉ Set.Ioo (c₁ + δ_buf) (c₂ - δ_buf) → X_sep.toFun x = X.toFun x := fun x hx => by
    change X.toFun x + X.lieDeriv F x • Y_tot.toFun x = X.toFun x
    rw [hYtot_out x hx, smul_zero, add_zero]
  -- Global uniform radial spread of `X_sep` via 5-band partition `[F_min, h0, h1, h2, h3, F_max]`!
  let D_band : ℝ := W_shell + 2 * R
  have hDband_nn : 0 ≤ D_band := by dsimp [D_band]; linarith
  have hlayer_spread : ∀ (col : Fin 3) (L : W2SwarmEscapeColorLayer5D strip r_M4 col h0 h1 → Prop)
      {lo_b hi_b : ℝ} (hlo_a : a_lo < lo_b) (hhi_b : hi_b < b_hi)
      (L_c : W2SwarmEscapeColorLayer5D strip r_M4 col lo_b hi_b),
      (∀ x, lo_b ≤ F x → F x ≤ hi_b →
        (∀ m : ℕ, strip.π_M4 x ∉ shellOpen r_M4 (3 * m + col.1)) → X_sep.toFun x = X.toFun x) →
      ∀ s t, s ≤ t → ∀ γ : ℝ → M, IsPosCollinearCurve X_sep γ s t →
        lo_b ≤ F (γ s) → F (γ t) ≤ hi_b → |r_sm (γ t) - r_sm (γ s)| ≤ D_band := by
    intro col _ lo_b hi_b hlo_a hhi_b _ hX_out_sh s t hst γ hγ hFs hFt
    have hXsep_nn : ∀ x, 0 ≤ X_sep.lieDeriv F x := fun x => by rw [hXsep_lie]; exact hX_nn x
    have hmono := isPosCollinearCurve_monotoneOn hγ hF hXsep_nn
    have hF_in : ∀ τ ∈ Set.Icc s t, lo_b ≤ F (γ τ) ∧ F (γ τ) ≤ hi_b := fun τ hτ =>
      ⟨hFs.trans (hmono ⟨le_rfl, hst⟩ hτ hτ.1), (hmono hτ ⟨hst, le_rfl⟩ hτ.2).trans hFt⟩
    have hF_oo : ∀ τ ∈ Set.Icc s t, a_lo < F (γ τ) ∧ F (γ τ) < b_hi := fun τ hτ =>
      ⟨lt_of_lt_of_le hlo_a (hF_in τ hτ).1, lt_of_le_of_lt (hF_in τ hτ).2 hhi_b⟩
    let u : ℝ → ℝ := fun τ => r_M4 (strip.π_M4 (γ τ))
    have hu_cont : ContinuousOn u (Set.Icc s t) :=
      hrM4_cont.comp_continuousOn (strip.hπ_sm.continuousOn.comp hγ.1 hF_oo)
    let A_c : ℕ → ℝ := fun m =>
      if m = 0 ∧ col.1 = 0 then r_min - 1 else (3 * m + col.1 : ℝ) - 1 / 4
    let B_c : ℕ → ℝ := fun m => (3 * m + col.1 : ℝ) + 5 / 4
    have hAcBc_le : ∀ m, A_c m ≤ B_c m := fun m => by
      dsimp only [A_c, B_c]; split_ifs with hm
      · rcases hm with ⟨rfl, hc0⟩; rw [hc0]; simp; linarith [hrmin_le_54]
      · linarith
    have hAcBc_w : ∀ m, B_c m - A_c m ≤ W_shell := fun m => by
      dsimp only [A_c, B_c]; split_ifs with hm
      · rcases hm with ⟨rfl, hc0⟩; rw [hc0]; simp; linarith [hW_0]
      · linarith [hW_32]
    have hAcBc_gap : ∀ m, B_c m < A_c (m + 1) := fun m => by
      dsimp only [A_c, B_c]
      have hne : ¬ (m + 1 = 0 ∧ col.1 = 0) := fun h => Nat.succ_ne_zero m h.1
      rw [ite_eq_right hne]; push_cast; linarith
    have hsh_in_AB : ∀ (m : ℕ) (y : M4), y ∈ shellOpen r_M4 (3 * m + col.1) → A_c m < r_M4 y ∧ r_M4 y < B_c m := by
      intro m y hy
      by_cases hm : m = 0 ∧ col.1 = 0
      · rcases hm with ⟨rfl, hc0⟩
        have hy0 : y ∈ shellOpen r_M4 0 := by simpa [hc0] using hy
        have hlo0 := hrmin_le y (shellOpen_subset_shellCl r_M4 0 hy0)
        have hhi0 : r_M4 y < 5 / 4 := hy0
        dsimp only [A_c, B_c]; rw [ite_eq_left ⟨rfl, hc0⟩, hc0]; simp; exact ⟨by linarith, hhi0⟩
      · have hpos : 1 ≤ 3 * m + col.1 := by
          by_contra hlt; push Not at hlt
          exact hm ⟨by omega, by omega⟩
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 3 * m + col.1 ≠ 0)
        have hyk : y ∈ shellOpen r_M4 (k + 1) := by simpa [hk] using hy
        have hcast : ((k + 1 : ℕ) : ℝ) = (3 * m + col.1 : ℝ) := by exact_mod_cast hk.symm
        dsimp only [A_c, B_c]; rw [ite_eq_right hm]
        have h1 : ((k + 1 : ℕ) : ℝ) - 1 / 4 < r_M4 y := by push_cast at hyk ⊢; exact hyk.1
        have h2 : r_M4 y < ((k + 1 : ℕ) : ℝ) + 5 / 4 := by push_cast at hyk ⊢; exact hyk.2
        rw [hcast] at h1 h2; exact ⟨h1, h2⟩
    have hu_spread : |u t - u s| ≤ W_shell := by
      refine w2_swarm_escape_zero_spread_blocks_on_curve hst hW_pos hu_cont hAcBc_le hAcBc_w hAcBc_gap ?_
      intro s₁ s₂ hs₁ h12 hs₂ hout
      have hγ_X : IsPosCollinearCurve X γ s₁ s₂ :=
        isPosCollinearCurve_congr_eq (isPosCollinearCurve_mono hγ hs₁ hs₂) fun τ hτ => by
          have hτ_st : τ ∈ Set.Icc s t := ⟨hs₁.trans hτ.1.le, hτ.2.le.trans hs₂⟩
          exact hX_out_sh (γ τ) (hF_in τ hτ_st).1 (hF_in τ hτ_st).2 fun m hm =>
            hout τ hτ m (hsh_in_AB m (strip.π_M4 (γ τ)) hm)
      have hπeq := w2_swarm_escape_strip_collinear_proj hX_nn strip hX_pos_oo h12.le hγ_X
        (hF_oo s₁ ⟨hs₁, h12.le.trans hs₂⟩).1 (hF_oo s₂ ⟨hs₁.trans h12.le, hs₂⟩).2
      dsimp only [u]; rw [hπeq]
    have hrs := hπ_rad (γ s) (hF_oo s ⟨le_rfl, hst⟩).1 (hF_oo s ⟨le_rfl, hst⟩).2
    have hrt := hπ_rad (γ t) (hF_oo t ⟨hst, le_rfl⟩).1 (hF_oo t ⟨hst, le_rfl⟩).2
    have htri : r_sm (γ t) - r_sm (γ s) =
        (r_sm (γ t) - u t) + (u t - u s) + (u s - r_sm (γ s)) := by ring
    rw [htri]
    have h1 := abs_add_le ((r_sm (γ t) - u t) + (u t - u s)) (u s - r_sm (γ s))
    have h2 := abs_add_le (r_sm (γ t) - u t) (u t - u s)
    rw [abs_sub_comm (u s) (r_sm (γ s))] at h1
    dsimp only [D_band]; linarith
  -- Partition `[F_min, h0, h1, h2, h3, F_max]` (`N = 4`, 5 bands!):
  let c_part : ℕ → ℝ := fun k =>
    match k with
    | 0 => F_min
    | 1 => h0
    | 2 => h1
    | 3 => h2
    | 4 => h3
    | _ => F_max
  have hcpart_mono : Monotone c_part := monotone_nat_of_le_succ fun k => by
    rcases k with _ | _ | _ | _ | _ | k
    · change F_min ≤ h0; dsimp [h0, δ_buf]; linarith [hF_lo, ha_c₁, hc₁_c₂]
    · change h0 ≤ h1; dsimp [h0, h1, δ_buf]; linarith [hc₁_c₂]
    · change h1 ≤ h2; dsimp [h1, h2, δ_buf]; linarith [hc₁_c₂]
    · change h2 ≤ h3; dsimp [h2, h3, δ_buf]; linarith [hc₁_c₂]
    · change h3 ≤ F_max; dsimp [h3, δ_buf]; linarith [hc₁_c₂, hc₂_b, hF_hi]
    · change F_max ≤ F_max; exact le_rfl
  let R_sep : ℝ := (5 : ℝ) * D_band
  have hXsep_spread : ∀ a b, a ≤ b → ∀ γ : ℝ → M, IsPosCollinearCurve X_sep γ a b →
      |r_sm (γ b) - r_sm (γ a)| ≤ R_sep := by
    intro a b hab γ hγ
    have hXsep_nn : ∀ x, 0 ≤ X_sep.lieDeriv F x := fun x => by rw [hXsep_lie]; exact hX_nn x
    have hmono := isPosCollinearCurve_monotoneOn hγ hF hXsep_nn
    have hpart : |r_sm (γ b) - r_sm (γ a)| ≤ ((4 : ℕ) + 1 : ℝ) * D_band := by
      refine w2_spread_of_finite_height_partition 4 c_part hcpart_mono hab hDband_nn
        (F ∘ γ) (r_sm ∘ γ) (hF.continuous.comp_continuousOn hγ.1) hmono
        (hF_bounds (γ a)).1 (hF_bounds (γ b)).2 ?_
      intro j hj s t hs hst ht hFs hFt
      have hγ_st := isPosCollinearCurve_mono hγ hs ht
      have hmono_st := isPosCollinearCurve_monotoneOn hγ_st hF hXsep_nn
      have hFj_in : ∀ τ ∈ Set.Ioo s t, c_part j ≤ F (γ τ) ∧ F (γ τ) ≤ c_part (j + 1) := fun τ hτ =>
        ⟨hFs.trans (hmono_st ⟨le_rfl, hst⟩ (Set.Ioo_subset_Icc_self hτ) hτ.1.le),
         (hmono_st (Set.Ioo_subset_Icc_self hτ) ⟨hst, le_rfl⟩ hτ.2.le).trans hFt⟩
      rcases j with _ | _ | _ | _ | _ | j
      · have hγ_X : IsPosCollinearCurve X γ s t :=
          isPosCollinearCurve_congr_eq hγ_st fun τ hτ =>
            hXsep_out (γ τ) fun h => by
              have hle : F (γ τ) ≤ c₁ + δ_buf := (hFj_in τ hτ).2
              linarith [hle, h.1]
        exact (hX_spread s t hst γ hγ_X).trans (by dsimp [D_band]; linarith)
      · refine hlayer_spread (0 : Fin 3) (fun _ => True) (by dsimp [h0]; linarith) (by dsimp [h1, δ_buf]; linarith) L0 ?_ s t hst γ hγ_st hFs hFt
        intro x hlo hhi hnot
        have h1' : F x ∉ Set.Ioo h1 h2 := fun h => by linarith [hhi, h.1]
        have h2' : F x ∉ Set.Ioo h2 h3 := fun h => by dsimp [h1, h2] at hhi h; linarith [h.1]
        change X.toFun x + X.lieDeriv F x • ((L0.Y_col.toFun x + L1.Y_col.toFun x) + L2.Y_col.toFun x) = X.toFun x
        rw [L0.hY_out_shells x (by dsimp [h0] at hlo; linarith) (by dsimp [h1, δ_buf] at hhi; linarith) hnot,
          L1.hY_out_h x h1', L2.hY_out_h x h2', add_zero, add_zero, smul_zero, add_zero]
      · refine hlayer_spread (1 : Fin 3) (fun _ => True) (by dsimp [h1]; linarith) (by dsimp [h2, δ_buf]; linarith) L1 ?_ s t hst γ hγ_st hFs hFt
        intro x hlo hhi hnot
        have h0' : F x ∉ Set.Ioo h0 h1 := fun h => by linarith [hlo, h.2]
        have h2' : F x ∉ Set.Ioo h2 h3 := fun h => by linarith [hhi, h.1]
        change X.toFun x + X.lieDeriv F x • ((L0.Y_col.toFun x + L1.Y_col.toFun x) + L2.Y_col.toFun x) = X.toFun x
        rw [L0.hY_out_h x h0',
          L1.hY_out_shells x (by dsimp [h1] at hlo; linarith) (by dsimp [h2, δ_buf] at hhi; linarith) hnot,
          L2.hY_out_h x h2', add_zero, add_zero, smul_zero, add_zero]
      · refine hlayer_spread (2 : Fin 3) (fun _ => True) (by dsimp [h2]; linarith) (by dsimp [h3, δ_buf]; linarith) L2 ?_ s t hst γ hγ_st hFs hFt
        intro x hlo hhi hnot
        have h0' : F x ∉ Set.Ioo h0 h1 := fun h => by dsimp [h1, h2] at hlo h; linarith [h.2]
        have h1' : F x ∉ Set.Ioo h1 h2 := fun h => by linarith [hlo, h.2]
        change X.toFun x + X.lieDeriv F x • ((L0.Y_col.toFun x + L1.Y_col.toFun x) + L2.Y_col.toFun x) = X.toFun x
        rw [L0.hY_out_h x h0', L1.hY_out_h x h1',
          L2.hY_out_shells x (by dsimp [h2] at hlo; linarith) (by dsimp [h3, δ_buf] at hhi; linarith) hnot,
          add_zero, add_zero, smul_zero, add_zero]
      · have hγ_X : IsPosCollinearCurve X γ s t :=
          isPosCollinearCurve_congr_eq hγ_st fun τ hτ =>
            hXsep_out (γ τ) fun h => by
              have hge : h3 ≤ F (γ τ) := (hFj_in τ hτ).1
              rw [← hh3_eq] at h
              linarith [hge, h.2]
        exact (hX_spread s t hst γ hγ_X).trans (by dsimp [D_band]; linarith)
      · omega
    calc |r_sm (γ b) - r_sm (γ a)| ≤ ((4 : ℕ) + 1 : ℝ) * D_band := hpart
      _ = R_sep := by dsimp [R_sep]; norm_num
  -- Exact closed-form flow derivative `hflow_deriv` for `Φ_tot` (handling seams `h1` and `h2` cleanly!):
  have hΦtot_deriv : ∀ (y : M4) (s : ℝ), s ∈ Set.Ioo a_lo b_hi →
      ∀ e' ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M, strip.Ψ (Φ_tot s y, s) ∈ e'.source →
        HasDerivAt (fun τ => e' (strip.Ψ (Φ_tot τ y, τ)))
          ((X_sep.lieDeriv F (strip.Ψ (Φ_tot s y, s)))⁻¹ •
            chartVec e' X_sep.toFun (e' (strip.Ψ (Φ_tot s y, s)))) s := by
    intro y s hs e' he' hsrc'
    rw [hXsep_lie]
    by_cases hs1 : s < h1
    · have hΦev : (fun τ => e' (strip.Ψ (Φ_tot τ y, τ))) =ᶠ[𝓝 s] fun τ => e' (strip.Ψ (L0.Φ_col τ y, τ)) :=
        Filter.eventually_of_mem (isOpen_Iio.mem_nhds hs1) fun τ (hτ : τ < h1) => by
          dsimp only [Φ_tot]; rw [ite_eq_left hτ.le]
      have hΦs : Φ_tot s y = L0.Φ_col s y := by dsimp only [Φ_tot]; rw [ite_eq_left hs1.le]
      have hsrc0 : strip.Ψ (L0.Φ_col s y, s) ∈ e'.source := by rwa [← hΦs]
      have hFs : F (strip.Ψ (L0.Φ_col s y, s)) = s := (strip.hΨ_inv _ s hs).2
      have hcv : chartVec e' X_sep.toFun (e' (strip.Ψ (L0.Φ_col s y, s))) =
          chartVec e' (X.add (L0.Y_col.smul (X.lieDeriv F) (X.contMDiff_lieDeriv hF))).toFun
            (e' (strip.Ψ (L0.Φ_col s y, s))) := by
        unfold chartVec; rw [e'.left_inv hsrc0]
        change tangentSpaceCastModel (𝓘(ℝ, Euc5)) _ (mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e' _
          (X.toFun _ + X.lieDeriv F _ • ((L0.Y_col.toFun _ + L1.Y_col.toFun _) + L2.Y_col.toFun _))) = _
        rw [L1.hY_out_h _ (by rw [hFs]; intro h; linarith [h.1]),
          L2.hY_out_h _ (by rw [hFs]; intro h; dsimp [h1, h2] at hs1 h; linarith [h.1]),
          add_zero, add_zero]; rfl
      rw [hΦs, hcv]
      exact (L0.hflow_deriv y s hs e' he' hsrc0).congr_of_eventuallyEq hΦev
    · by_cases hs1_eq : s = h1
      · obtain ⟨d0, hd0, hL0_hi⟩ := L0.hΦ_hi_ev y
        obtain ⟨d1, hd1, hL1_lo⟩ := L1.hΦ_lo_ev (L0.Θ_col y)
        let d : ℝ := min (min d0 d1) ((h2 - h1) / 2)
        have hd_pos : 0 < d := lt_min (lt_min hd0 hd1) (by dsimp [h1, h2]; linarith)
        have hΦev : (fun τ => e' (strip.Ψ (Φ_tot τ y, τ))) =ᶠ[𝓝 s] fun τ => e' (strip.Ψ (L0.Θ_col y, τ)) := by
          filter_upwards [Ioo_mem_nhds (show h1 - d < s by linarith) (show s < h1 + d by linarith)] with τ hτ
          dsimp only [Φ_tot]
          by_cases hτ1 : τ ≤ h1
          · rw [ite_eq_left hτ1, hL0_hi τ (by have : d ≤ d0 := (min_le_left _ _).trans (min_le_left _ _); linarith [hτ.1])]
          · have hτ2 : τ ≤ h2 := by have : d ≤ (h2 - h1) / 2 := min_le_right _ _; linarith [hτ.2]
            rw [ite_eq_right hτ1, ite_eq_left hτ2,
              hL1_lo τ (by have : d ≤ d1 := (min_le_left _ _).trans (min_le_right _ _); linarith [hτ.2])]
        have hΦs : Φ_tot s y = L0.Θ_col y := by
          dsimp only [Φ_tot]; rw [ite_eq_left hs1_eq.le, hL0_hi s (by linarith)]
        have hsrc1 : strip.Ψ (L0.Θ_col y, s) ∈ e'.source := by rwa [← hΦs]
        have hFs : F (strip.Ψ (L0.Θ_col y, s)) = h1 := by rw [(strip.hΨ_inv _ s hs).2, hs1_eq]
        have hcv : chartVec e' X_sep.toFun (e' (strip.Ψ (L0.Θ_col y, s))) =
            chartVec e' X.toFun (e' (strip.Ψ (L0.Θ_col y, s))) := by
          unfold chartVec; rw [e'.left_inv hsrc1]
          change tangentSpaceCastModel (𝓘(ℝ, Euc5)) _ (mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e' _
            (X.toFun _ + X.lieDeriv F _ • ((L0.Y_col.toFun _ + L1.Y_col.toFun _) + L2.Y_col.toFun _))) = _
          rw [L0.hY_out_h _ (by rw [hFs]; intro h; linarith [h.2]),
            L1.hY_out_h _ (by rw [hFs]; intro h; linarith [h.1]),
            L2.hY_out_h _ (by rw [hFs]; intro h; dsimp [h1, h2] at h; linarith [h.1]),
            add_zero, add_zero, smul_zero, add_zero]
        rw [hΦs, hcv]
        exact (strip.hΨ_flow (L0.Θ_col y) s hs e' he' hsrc1).congr_of_eventuallyEq hΦev
      · have hs1_gt : h1 < s := lt_of_le_of_ne (not_lt.mp hs1) (Ne.symm hs1_eq)
        by_cases hs2 : s < h2
        · have hΦev : (fun τ => e' (strip.Ψ (Φ_tot τ y, τ))) =ᶠ[𝓝 s] fun τ => e' (strip.Ψ (L1.Φ_col τ (L0.Θ_col y), τ)) :=
            Filter.eventually_of_mem (Ioo_mem_nhds hs1_gt hs2) fun τ hτ => by
              dsimp only [Φ_tot]; rw [ite_eq_right (not_le.mpr hτ.1), ite_eq_left hτ.2.le]
          have hΦs : Φ_tot s y = L1.Φ_col s (L0.Θ_col y) := by
            dsimp only [Φ_tot]; rw [ite_eq_right (not_le.mpr hs1_gt), ite_eq_left hs2.le]
          have hsrc1 : strip.Ψ (L1.Φ_col s (L0.Θ_col y), s) ∈ e'.source := by rwa [← hΦs]
          have hFs : F (strip.Ψ (L1.Φ_col s (L0.Θ_col y), s)) = s := (strip.hΨ_inv _ s hs).2
          have hcv : chartVec e' X_sep.toFun (e' (strip.Ψ (L1.Φ_col s (L0.Θ_col y), s))) =
              chartVec e' (X.add (L1.Y_col.smul (X.lieDeriv F) (X.contMDiff_lieDeriv hF))).toFun
                (e' (strip.Ψ (L1.Φ_col s (L0.Θ_col y), s))) := by
            unfold chartVec; rw [e'.left_inv hsrc1]
            change tangentSpaceCastModel (𝓘(ℝ, Euc5)) _ (mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e' _
              (X.toFun _ + X.lieDeriv F _ • ((L0.Y_col.toFun _ + L1.Y_col.toFun _) + L2.Y_col.toFun _))) = _
            rw [L0.hY_out_h _ (by rw [hFs]; intro h; linarith [h.2]),
              L2.hY_out_h _ (by rw [hFs]; intro h; linarith [h.1]),
              zero_add, add_zero]; rfl
          rw [hΦs, hcv]
          exact (L1.hflow_deriv (L0.Θ_col y) s hs e' he' hsrc1).congr_of_eventuallyEq hΦev
        · by_cases hs2_eq : s = h2
          · obtain ⟨d1, hd1, hL1_hi⟩ := L1.hΦ_hi_ev (L0.Θ_col y)
            obtain ⟨d2, hd2, hL2_lo⟩ := L2.hΦ_lo_ev (L1.Θ_col (L0.Θ_col y))
            let d : ℝ := min (min d1 d2) ((h2 - h1) / 2)
            have hd_pos : 0 < d := lt_min (lt_min hd1 hd2) (by dsimp [h1, h2]; linarith)
            have hΦev : (fun τ => e' (strip.Ψ (Φ_tot τ y, τ))) =ᶠ[𝓝 s] fun τ => e' (strip.Ψ (L1.Θ_col (L0.Θ_col y), τ)) := by
              filter_upwards [Ioo_mem_nhds (show h2 - d < s by linarith) (show s < h2 + d by linarith)] with τ hτ
              dsimp only [Φ_tot]
              have hτ1 : ¬ τ ≤ h1 := not_le.mpr (by have : d ≤ (h2 - h1) / 2 := min_le_right _ _; linarith [hτ.1])
              by_cases hτ2 : τ ≤ h2
              · rw [ite_eq_right hτ1, ite_eq_left hτ2,
                  hL1_hi τ (by have : d ≤ d1 := (min_le_left _ _).trans (min_le_left _ _); linarith [hτ.1])]
              · rw [ite_eq_right hτ1, ite_eq_right hτ2,
                  hL2_lo τ (by have : d ≤ d2 := (min_le_left _ _).trans (min_le_right _ _); linarith [hτ.2])]
            have hΦs : Φ_tot s y = L1.Θ_col (L0.Θ_col y) := by
              dsimp only [Φ_tot]; rw [ite_eq_right (not_le.mpr hs1_gt), ite_eq_left hs2_eq.le, hL1_hi s (by linarith)]
            have hsrc2 : strip.Ψ (L1.Θ_col (L0.Θ_col y), s) ∈ e'.source := by rwa [← hΦs]
            have hFs : F (strip.Ψ (L1.Θ_col (L0.Θ_col y), s)) = h2 := by rw [(strip.hΨ_inv _ s hs).2, hs2_eq]
            have hcv : chartVec e' X_sep.toFun (e' (strip.Ψ (L1.Θ_col (L0.Θ_col y), s))) =
                chartVec e' X.toFun (e' (strip.Ψ (L1.Θ_col (L0.Θ_col y), s))) := by
              unfold chartVec; rw [e'.left_inv hsrc2]
              change tangentSpaceCastModel (𝓘(ℝ, Euc5)) _ (mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e' _
                (X.toFun _ + X.lieDeriv F _ • ((L0.Y_col.toFun _ + L1.Y_col.toFun _) + L2.Y_col.toFun _))) = _
              rw [L0.hY_out_h _ (by rw [hFs]; intro h; dsimp [h1, h2] at h; linarith [h.2]),
                L1.hY_out_h _ (by rw [hFs]; intro h; linarith [h.2]),
                L2.hY_out_h _ (by rw [hFs]; intro h; linarith [h.1]),
                add_zero, add_zero, smul_zero, add_zero]
            rw [hΦs, hcv]
            exact (strip.hΨ_flow (L1.Θ_col (L0.Θ_col y)) s hs e' he' hsrc2).congr_of_eventuallyEq hΦev
          · have hs2_gt : h2 < s := lt_of_le_of_ne (not_lt.mp hs2) (Ne.symm hs2_eq)
            have hΦev : (fun τ => e' (strip.Ψ (Φ_tot τ y, τ))) =ᶠ[𝓝 s] fun τ => e' (strip.Ψ (L2.Φ_col τ (L1.Θ_col (L0.Θ_col y)), τ)) :=
              Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hs2_gt) fun τ (hτ : h2 < τ) => by
                dsimp only [Φ_tot]
                rw [ite_eq_right (not_le.mpr (by dsimp [h1, h2] at hτ ⊢; linarith)), ite_eq_right (not_le.mpr hτ)]
            have hΦs : Φ_tot s y = L2.Φ_col s (L1.Θ_col (L0.Θ_col y)) := by
              dsimp only [Φ_tot]; rw [ite_eq_right (not_le.mpr hs1_gt), ite_eq_right (not_le.mpr hs2_gt)]
            have hsrc2 : strip.Ψ (L2.Φ_col s (L1.Θ_col (L0.Θ_col y)), s) ∈ e'.source := by rwa [← hΦs]
            have hFs : F (strip.Ψ (L2.Φ_col s (L1.Θ_col (L0.Θ_col y)), s)) = s := (strip.hΨ_inv _ s hs).2
            have hcv : chartVec e' X_sep.toFun (e' (strip.Ψ (L2.Φ_col s (L1.Θ_col (L0.Θ_col y)), s))) =
                chartVec e' (X.add (L2.Y_col.smul (X.lieDeriv F) (X.contMDiff_lieDeriv hF))).toFun
                  (e' (strip.Ψ (L2.Φ_col s (L1.Θ_col (L0.Θ_col y)), s))) := by
              unfold chartVec; rw [e'.left_inv hsrc2]
              change tangentSpaceCastModel (𝓘(ℝ, Euc5)) _ (mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e' _
                (X.toFun _ + X.lieDeriv F _ • ((L0.Y_col.toFun _ + L1.Y_col.toFun _) + L2.Y_col.toFun _))) = _
              rw [L0.hY_out_h _ (by rw [hFs]; intro h; linarith [hs1_gt, h.2]),
                L1.hY_out_h _ (by rw [hFs]; intro h; linarith [hs2_gt, h.2]),
                add_zero, zero_add]; rfl
            rw [hΦs, hcv]
            exact (L2.hflow_deriv (L1.Θ_col (L0.Θ_col y)) s hs e' he' hsrc2).congr_of_eventuallyEq hΦev
  -- Global separation: `∀ i u ∈ KA i, ∀ j v ∈ KB j, Θ_tot (α₀ i u) ≠ β₀ j v`!
  have hsep_M4 : ∀ i : I, ∀ u ∈ KA i, ∀ j : J, ∀ v ∈ KB j, Θ_tot (α₀ i u) ≠ β₀ j v := by
    intro i u hu j v hv hEq
    obtain ⟨n, hn⟩ := exists_mem_shellSet r_M4 (Θ_tot (α₀ i u))
    have hcov : Θ_tot (α₀ i u) ∈ Prev2 ∪ ⋃ m : ℕ, shellSet r_M4 (3 * m + (2 : Fin 3).1) := by
      have hdiv : n = 3 * (n / 3) + n % 3 := (Nat.div_add_mod n 3).symm
      have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
      rcases hmod with h0m | h1m | h2m
      · exact Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨n / 3, by
          show Θ_tot (α₀ i u) ∈ shellSet r_M4 (3 * (n / 3) + 0); rwa [← h0m, ← hdiv]⟩))
      · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨n / 3, by
          show Θ_tot (α₀ i u) ∈ shellSet r_M4 (3 * (n / 3) + 1); rwa [← h1m, ← hdiv]⟩))
      · exact Or.inr (Set.mem_iUnion.mpr ⟨n / 3, by
          show Θ_tot (α₀ i u) ∈ shellSet r_M4 (3 * (n / 3) + 2); rwa [← h2m, ← hdiv]⟩)
    have hB : Θ_tot (α₀ i u) ∈ ⋃ j' : J, β₀ j' '' KB j' :=
      Set.mem_iUnion.mpr ⟨j, v, hv, hEq.symm⟩
    exact hL2_disj i u hu ⟨hcov, hB⟩
  have hΦ_lo : ∀ y, ∀ s ≤ c₁ + δ_buf, Φ_tot s y = y := fun y s hs => by
    obtain ⟨d0, hd0, hlo0⟩ := L0.hΦ_lo_ev y
    dsimp only [Φ_tot]
    rw [ite_eq_left (by dsimp [h1] at *; linarith)]
    exact hlo0 s (by dsimp [h0]; linarith)
  have hΦ_hi : ∀ y, ∀ s, c₂ - δ_buf ≤ s → Φ_tot s y = Θ_tot y := fun y s hs => by
    obtain ⟨d2, hd2, hhi2⟩ := L2.hΦ_hi_ev (L1.Θ_col (L0.Θ_col y))
    dsimp only [Φ_tot, Θ_tot, Function.comp_apply]
    rw [ite_eq_right (not_le.mpr (by dsimp [h1, δ_buf] at *; linarith)),
      ite_eq_right (not_le.mpr (by dsimp [h2, δ_buf] at *; linarith))]
    exact hhi2 s (by rw [hh3_eq]; linarith)
  refine ⟨{
    X_sep := X_sep
    R_sep := R_sep
    δ_buf := δ_buf
    Θ_tot := Θ_tot
    Θ_tot_inv := Θ_tot_inv
    Φ_tot := Φ_tot
    hR_nn := by dsimp [R_sep]; positivity
    hδ_pos := hδ_pos
    hδ_lt := hδ_lt
    hX_lie := hXsep_lie
    hX_out := hXsep_out
    hX_spread := hXsep_spread
    hΘ_sm := L2.hΘ_sm.comp (L1.hΘ_sm.comp L0.hΘ_sm)
    hΘinv_sm := L0.hΘinv_sm.comp (L1.hΘinv_sm.comp L2.hΘinv_sm)
    hΘ_left := fun y => by dsimp [Θ_tot_inv, Θ_tot]; rw [L2.hΘ_left, L1.hΘ_left, L0.hΘ_left]
    hΘ_right := fun y => by dsimp [Θ_tot_inv, Θ_tot]; rw [L0.hΘ_right, L1.hΘ_right, L2.hΘ_right]
    hΦ_lo := hΦ_lo
    hΦ_hi := hΦ_hi
    hflow_deriv := hΦtot_deriv
    hsep_M4 := hsep_M4
    hsep_end := fun i u hu j v hv hEq => by
      rw [hΦ_hi _ c₂ (by linarith)] at hEq
      have h1 := congrArg strip.π_M4 hEq
      rw [(strip.hΨ_inv _ c₂ ⟨ha_c₁.trans hc₁_c₂, hc₂_b⟩).1] at h1
      exact hsep_M4 i u hu j v hv h1 }⟩

end GlobalCodim2Separation

#print axioms w2_swarm_escape_boundedSpread_strip_product_5d
#print axioms w2_swarm_escape_strip_collinear_proj
#print axioms w2_swarm_escape_single_ball_twist_5d
#print axioms w2_swarm_escape_finite_shell_sep_5d
#print axioms w2_swarm_escape_global_codim2_sep_5d

end Poincare4DModern.Outer
