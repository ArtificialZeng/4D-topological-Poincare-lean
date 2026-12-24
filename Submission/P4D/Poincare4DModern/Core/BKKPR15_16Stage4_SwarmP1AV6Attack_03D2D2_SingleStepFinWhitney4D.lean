import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AV6Attack_03D2D1_AmbientFinTransvPostcomp4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Stage 4 `Sub3.2` Step D (`FinWhitney`) — Single-Step Clean Rebase + Finite Whitney Transversality
(`BKKPR15_16Stage4_SwarmP1AV6Attack_03D2D2_SingleStepFinWhitney4D`)

Upgrades `v6attack_single_step_clean_rebase_4d` (`03D2B2`) with a two-pass compactly supported
ambient diffeomorphism `Φ_AB := Φ_A.trans Φ_B` (`03D2D1`) so that the rebased framed Whitney disc
`W_B` ALSO hits finitely many nearby smooth 2D surfaces `Q_surf : Fin N_Q → Euc 2 → M`
(the Stage-0 Whitney cores `Qv.Q.S.whitney l` whose deleted puncture interiors `D_punct°` are crossed
under Obstruction 12!) in **finitely many points**, while preserving EVERY clean general-position,
transversality, no-triple-point, collar-agreement, `(c, L)`-shell, and `c = 0` vertical-corridor
invariant of `03D2B2`:

1. Calls `v6attack_single_step_clean_rebase_4d` (`03D2B2`) against `K_full` (`K_noW`), obtaining
   `(ρ', Φ', W')` with collar inside `K_collar := Φ_col '' Metric.cthickening ρ_c parabLensBdry4D`
   (already disjoint from `Q_union`) and finite `M_B` hits with a compact `K_bB`-avoiding guiding-arc
   union `Γ_all` separated from `K_bB` by `δ_slope > 0`.
2. **Pass A (`v6attack_ambient_move_fin_off_surfaces_4d`)**: moves all free self-double points
   `Y_dp(W') \ K_fix_A` completely off `Q_union` with `C⁰` bound `< δ_slope / 2`, fixing
   `K_full, K_collar, P_bad, curve_ext, K_MB, B_union, T_union, W_prev_union` pointwise.
3. **Pass B (`v6attack_ambient_transverse_preserve_and_localize_4d`)**: fixes
   `K_full, K_collar, K_strip, P_bad, curve_ext, K_MB, B_union, W_prev_union, Y_dp(W_A)` pointwise
   with `C⁰` bound `< δ_slope / 2`, preserving transversality to ALL `T_surf t` on compact
   `KA := parabLens2D \ thickening (ε_in / 2) parabLensBdry2D ⊆ parabLensInt2D` while achieving
   manifold transversality to ALL `Q_surf q` on `KA × closedBall 0 1`!
4. Postcomposes `W'` with `Φ_AB := Φ_A.trans Φ_B` via `FramedWhitneyDiscOnCollar4D.postcompose_supported`
   and deduces finiteness of `T_surf` and `Q_surf` hits via `finite_manifold_transverse_intersections`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section SingleStepFinWhitney

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma v6_isManifoldTransverseAt_congr_left
    {f₁ f₂ g : Euc 2 → M} {p q : Euc 2}
    (hf₁ : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f₁ p)
    (hg : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ g q)
    (hev : f₁ =ᶠ[𝓝 p] f₂)
    (htr : IsManifoldTransverseAt 4 f₁ g p q) :
    IsManifoldTransverseAt 4 f₂ g p q := by
  intro hEq
  have hval : f₁ p = f₂ p := hev.self_of_nhds
  have hf₂ : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f₂ p := hf₁.congr_of_eventuallyEq hev.symm
  let e := chartAt Euc4 (f₂ p)
  have he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M := IsManifold.chart_mem_maximalAtlas (f₂ p)
  have hf₂_src : f₂ p ∈ e.source := mem_chart_source Euc4 (f₂ p)
  have hf₁_src : f₁ p ∈ e.source := hval.symm ▸ hf₂_src
  have hg_src : g q ∈ e.source := hEq.symm ▸ hf₂_src
  have h1 : IsTransverseAt (e ∘ f₁) (e ∘ g) p q :=
    (isManifoldTransverseAt_iff_chart hf₁ hg he hf₁_src hg_src).mp htr
  have hev_e : e ∘ f₁ =ᶠ[𝓝 p] e ∘ f₂ := hev.mono fun _ h => congrArg e h
  have h2 : IsTransverseAt (e ∘ f₂) (e ∘ g) p q := by
    intro hEq_e
    rw [← hev_e.fderiv_eq]
    exact h1 (by simpa [Function.comp_apply, hval] using hEq_e)
  exact ((isManifoldTransverseAt_iff_chart hf₂ hg he hf₂_src hg_src).mpr h2) hEq

private lemma v6_diffeo_comp_eventuallyEq_of_not_mem_support
    {Φ : SmoothDiffeo4D M} {K_supp : Set M}
    (hK_cpt : IsCompact K_supp) (hfix : ∀ x ∉ K_supp, Φ x = x)
    {f : Euc 2 → M} {p : Euc 2} (hf : ContinuousAt f p) (hnot : f p ∉ K_supp) :
    (Φ ∘ f) =ᶠ[𝓝 p] f :=
  Filter.eventually_of_mem (hf.preimage_mem_nhds (hK_cpt.isClosed.isOpen_compl.mem_nhds hnot))
    fun z hz => hfix (f z) hz

private lemma v6_parabLens2D_sdiff_bdry_subset_int {p : Euc 2}
    (hp : p ∈ parabLens2D) (hnb : p ∉ parabLensBdry2D) : p ∈ parabLensInt2D := by
  have hnor : p 1 ≠ p 0 ^ 2 - 1 ∧ p 1 ≠ 1 - p 0 ^ 2 := by
    constructor <;> intro heq
    · exact hnb ⟨hp.1, Or.inl heq⟩
    · exact hnb ⟨hp.1, Or.inr heq⟩
  have hs1 : |p 0| < 1 := lt_of_le_of_ne hp.1 fun heq1 => by
    have hsq : p 0 ^ 2 = 1 := by rw [← sq_abs, heq1]; norm_num
    exact hnor.1 (by linarith [hp.2.1, hp.2.2])
  exact ⟨hs1, lt_of_le_of_ne hp.2.1 (Ne.symm hnor.1), lt_of_le_of_ne hp.2.2 hnor.2⟩

private lemma v6_isCompact_parabLensBdry2D : IsCompact parabLensBdry2D := by
  have hEq : parabLensBdry2D = parabLens2D \ parabLensInt2D := by
    ext p; constructor
    · intro hb
      have hsq : p 0 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (p 0), hb.1]
      refine ⟨⟨hb.1, ?_, ?_⟩, fun hi => ?_⟩
      · rcases hb.2 with h | h <;> linarith
      · rcases hb.2 with h | h <;> linarith
      · rcases hb.2 with h | h <;> linarith [hi.2.1, hi.2.2]
    · rintro ⟨hp, hni⟩
      by_contra hnb
      exact hni (v6_parabLens2D_sdiff_bdry_subset_int hp hnb)
  rw [hEq]
  exact isCompact_parabLens2D.diff isOpen_parabLensInt2D

private lemma v6_parabGuiding0_mem_lens_2 {p : Euc 2} (hp : p ∈ parabLens2D)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    parabGuidingArcDiffeo (p 0) (p 1) 0 (WithLp.toLp 2 ![(0 : ℝ), τ]) ∈ parabLens2D := by
  have hq : parabGuidingArcDiffeo (p 0) (p 1) 0 (WithLp.toLp 2 ![(0 : ℝ), τ]) =
      WithLp.toLp 2 ![p 0, (p 0 ^ 2 - 1) + τ * (p 1 - (p 0 ^ 2 - 1))] := by
    ext i; fin_cases i <;> simp [parabGuidingArcDiffeo]
  rw [hq]
  have hL : 0 ≤ p 1 - (p 0 ^ 2 - 1) := by linarith [hp.2.1]
  refine ⟨by simpa using hp.1, ?_, ?_⟩
  · change p 0 ^ 2 - 1 ≤ (p 0 ^ 2 - 1) + τ * (p 1 - (p 0 ^ 2 - 1)); nlinarith [hτ.1]
  · change (p 0 ^ 2 - 1) + τ * (p 1 - (p 0 ^ 2 - 1)) ≤ 1 - p 0 ^ 2; nlinarith [hτ.2, hp.2.2]

private lemma v6_parabGuiding0_cont_tau (p : Euc 2) :
    Continuous (fun τ : ℝ => parabGuidingArcDiffeo (p 0) (p 1) 0 (WithLp.toLp 2 ![(0 : ℝ), τ])) := by
  have hmap : Continuous (fun τ : ℝ => (WithLp.toLp 2 ![(0 : ℝ), τ] : Euc 2)) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
      (continuous_pi fun k => by fin_cases k; exact continuous_const; exact continuous_id)
  exact (parabGuidingArcDiffeo_contDiff (p 0) (p 1) 0).continuous.comp hmap

set_option maxHeartbeats 1600000 in
/-- **Single-Step Clean Re-Smooth, Corridor Triple-Clearance, Rebase & Finite Whitney Transversality
(`v6attack_single_step_finWhitney_4d`)**:
Identical to `v6attack_single_step_clean_rebase_4d` (`03D2B2`) PLUS achieves finiteness of hits against
finitely many smooth 2D target surfaces `Q_surf : Fin N_Q → Euc 2 → M` (the Stage-0 Whitney cores
whose deleted puncture interiors are crossed under Obstruction 12), needing ONLY collar clearance
`hQ_off_collar` and `M_B` disjointness `hQ_disj_KMB`/`hQ_disj_B`! -/
theorem v6attack_single_step_finWhitney_4d
    {r : M → HalfLine} (hr : Continuous r)
    {η_r2W : ControlRadius} {c L : ℝ}
    (hc : 0 < c) (hL : 0 ≤ L) (hcL : 2 * c + c * L ≤ 1)
    (hη_lip : ∀ x y : HalfLine, |η_r2W x - η_r2W y| ≤ L * dist x y)
    {p₀ : M}
    {K_full K_bB K_MB : Set M}
    (hK_full : IsClosed K_full) (hKbB_cl : IsClosed K_bB) (hKMB_cl : IsClosed K_MB)
    {ρ_c ρ_hi : ℝ} (hρc0 : 0 < ρ_c) (hρc_lt_hi : ρ_c < ρ_hi) (hρhi1 : ρ_hi < 1 / 4)
    {Φ_col : Euc4 → M}
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_hi parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_hi parabLensBdry4D))
    (hΦ_bij : ∀ z ∈ Metric.thickening ρ_hi parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z))
    {φ_F φ_G : Euc 2 ≃ₜ Euc 2}
    (hφF_cd : ContDiff ℝ ∞ φ_F) (hφG_cd : ContDiff ℝ ∞ φ_G) (hφG_inv : ContDiff ℝ ∞ φ_G.symm)
    {δ_strip : ℝ} (hδ0 : 0 < δ_strip) (hδ_lt : δ_strip < ρ_c / 4)
    (hφF_ball : φ_F '' {p : Euc 2 | |p 0| ≤ 1 + δ_strip ∧ |p 1| ≤ δ_strip} ⊆
      Metric.ball (0 : Euc 2) (1 / 2))
    (hφG_ball : φ_G '' {p : Euc 2 | |p 0| ≤ δ_strip ∧ |p 1| ≤ 1 + δ_strip} ⊆
      Metric.ball (0 : Euc 2) (1 / 2))
    {f_core : Euc 2 → M}
    (hf_cont : ContinuousOn f_core parabLens2D)
    (hf_bdry : ∀ p ∈ parabLensBdry2D, f_core p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
    (hf_disj : Disjoint (f_core '' parabLens2D) K_full)
    (hf_shell : ∀ p ∈ parabLens2D, dist (r p₀) (r (f_core p)) < c * η_r2W (r p₀))
    (hVert : ∀ p ∈ parabLens2D, f_core p ∈ K_MB →
      ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        f_core (parabGuidingArcDiffeo (p 0) (p 1) 0 (WithLp.toLp 2 ![(0 : ℝ), τ])) ∉ K_bB)
    {N_B : ℕ} {B_surf : Fin N_B → Euc 2 → M} (k_self : Fin N_B)
    (hB_sm : ∀ k, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (B_surf k))
    (hB_bdy_K : ∀ k (v : Euc 2), ‖v‖ = 1 → B_surf k v ∈ K_full)
    (hKMB_cov : K_MB ∩ {y : M | dist (r p₀) (r y) < c * η_r2W (r p₀)} ⊆
      ⋃ k : Fin N_B, B_surf k '' Metric.closedBall (0 : Euc 2) 1)
    (hΦ_sheetF : ∀ s t : ℝ, |s| ≤ 1 + δ_strip → |t| ≤ δ_strip →
      Φ_col (parabSheetF (WithLp.toLp 2 ![s, t])) = B_surf k_self (φ_F (WithLp.toLp 2 ![s, t])))
    (hF_strip_clean : ∀ k (v : Euc 2), v ∈ Metric.closedBall (0 : Euc 2) 1 →
      ∀ s t : ℝ, |s| ≤ 1 + δ_strip → |t| ≤ δ_strip →
      B_surf k v = Φ_col (parabSheetF (WithLp.toLp 2 ![s, t])) →
        k = k_self ∧ v = φ_F (WithLp.toLp 2 ![s, t]))
    (hG_arc_off_B : ∀ k (v : Euc 2), v ∈ Metric.closedBall (0 : Euc 2) 1 →
      ∀ s : ℝ, |s| < 1 → B_surf k v ≠ Φ_col (parabSheetG (WithLp.toLp 2 ![0, s])))
    {N_T : ℕ} {T_surf : Fin N_T → Euc 2 → M} (t_self : Fin N_T)
    (hT_sm : ∀ t, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (T_surf t))
    (hT_bdy_K : ∀ t (u : Euc 2), ‖u‖ = 1 → T_surf t u ∈ K_full)
    {K_G : Set M} {b_G : FramedDiskBoundary M K_G} (D_G : CInfFramedDisc b_G)
    (hT_self_eq : T_surf t_self = discCoreMap4D D_G)
    (hΦ_sheetG : ∀ t' s : ℝ, |s| ≤ 1 + δ_strip → |t'| ≤ δ_strip →
      Φ_col (parabSheetG (WithLp.toLp 2 ![t', s])) = T_surf t_self (φ_G (WithLp.toLp 2 ![t', s])))
    (hG_strip_clean : ∀ t (u : Euc 2), u ∈ Metric.closedBall (0 : Euc 2) 1 →
      ∀ t' s : ℝ, |s| ≤ 1 + δ_strip → |t'| ≤ δ_strip →
      T_surf t u = Φ_col (parabSheetG (WithLp.toLp 2 ![t', s])) →
        t = t_self ∧ u = φ_G (WithLp.toLp 2 ![t', s]))
    (hF_arc_off_T : ∀ t (u : Euc 2), u ∈ Metric.closedBall (0 : Euc 2) 1 →
      ∀ s : ℝ, |s| < 1 → T_surf t u ≠ Φ_col (parabSheetF (WithLp.toLp 2 ![s, 0])))
    {N_W : ℕ} {K_W : Set M} {ρ_W : Fin N_W → ℝ} {Φ_W : Fin N_W → Euc4 → M}
    (W_prev : ∀ a : Fin N_W, FramedWhitneyDiscOnCollar4D r η_r2W K_W (ρ_W a) (Φ_W a))
    (hW_off_bdry : ∀ a, Disjoint ((W_prev a).wCore '' parabLens2D) (Φ_col '' parabLensBdry4D))
    {C_ext : ℕ} {K_ext : Fin C_ext → Set (Euc 1)} {curve_ext : Fin C_ext → Euc 1 → M}
    (hKext_cpt : ∀ c_i, IsCompact (K_ext c_i))
    (hcext_sm : ∀ c_i, ContMDiff (𝓘(ℝ, Euc 1)) (𝓘(ℝ, Euc4)) ∞ (curve_ext c_i))
    (hcext_off_bdry : ∀ c_i, Disjoint (curve_ext c_i '' K_ext c_i) (Φ_col '' parabLensBdry4D))
    {N_Q : ℕ} {Q_surf : Fin N_Q → Euc 2 → M}
    (hQ_sm : ∀ q, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (Q_surf q))
    (hQ_off_collar : ∀ q, Disjoint (Q_surf q '' Metric.closedBall (0 : Euc 2) 1)
      (Φ_col '' Metric.cthickening ρ_c parabLensBdry4D))
    (hQ_disj_KMB : ∀ q, Disjoint (Q_surf q '' Metric.closedBall (0 : Euc 2) 1) K_MB)
    (hQ_disj_B : ∀ q k, Disjoint (Q_surf q '' Metric.closedBall (0 : Euc 2) 1)
      (B_surf k '' Metric.closedBall (0 : Euc 2) 1))
    {P_bad : Set M} (hPbad_fin : P_bad.Finite)
    (hPbad_B_dp : ∀ k, ∀ v₁ ∈ Metric.closedBall (0 : Euc 2) 1, ∀ v₂ ∈ Metric.closedBall (0 : Euc 2) 1,
      v₁ ≠ v₂ → B_surf k v₁ = B_surf k v₂ → B_surf k v₁ ∈ P_bad)
    (hPbad_B_cross : ∀ k₁ k₂, k₁ ≠ k₂ → ∀ v₁ ∈ Metric.closedBall (0 : Euc 2) 1,
      ∀ v₂ ∈ Metric.closedBall (0 : Euc 2) 1, B_surf k₁ v₁ = B_surf k₂ v₂ → B_surf k₁ v₁ ∈ P_bad)
    (hPbad_T_dp : ∀ t, ∀ u₁ ∈ Metric.closedBall (0 : Euc 2) 1, ∀ u₂ ∈ Metric.closedBall (0 : Euc 2) 1,
      u₁ ≠ u₂ → T_surf t u₁ = T_surf t u₂ → T_surf t u₁ ∈ P_bad)
    (hPbad_T_cross : ∀ t₁ t₂, t₁ ≠ t₂ → ∀ u₁ ∈ Metric.closedBall (0 : Euc 2) 1,
      ∀ u₂ ∈ Metric.closedBall (0 : Euc 2) 1, T_surf t₁ u₁ = T_surf t₂ u₂ → T_surf t₁ u₁ ∈ P_bad)
    (hPbad_BT : ∀ k t, ∀ v ∈ Metric.closedBall (0 : Euc 2) 1, ∀ u ∈ Metric.closedBall (0 : Euc 2) 1,
      B_surf k v = T_surf t u → B_surf k v ∈ P_bad)
    (hPbad_W_dp : ∀ a, ∀ q₁ ∈ parabLens2D, ∀ q₂ ∈ parabLens2D, q₁ ≠ q₂ →
      (W_prev a).wCore q₁ = (W_prev a).wCore q₂ → (W_prev a).wCore q₁ ∈ P_bad)
    (hPbad_W_cross : ∀ a₁ a₂, a₁ ≠ a₂ → ∀ q₁ ∈ parabLens2D, ∀ q₂ ∈ parabLens2D,
      (W_prev a₁).wCore q₁ = (W_prev a₂).wCore q₂ → (W_prev a₁).wCore q₁ ∈ P_bad)
    (hPbad_WB : ∀ a k, ∀ q ∈ parabLensInt2D, ∀ v ∈ Metric.closedBall (0 : Euc 2) 1,
      (W_prev a).wCore q = B_surf k v → (W_prev a).wCore q ∈ P_bad)
    (hPbad_WT : ∀ a t, ∀ q ∈ parabLensInt2D, ∀ u ∈ Metric.closedBall (0 : Euc 2) 1,
      (W_prev a).wCore q = T_surf t u → (W_prev a).wCore q ∈ P_bad)
    (hPbad_WQ : ∀ a q, ∀ p ∈ parabLens2D, ∀ w ∈ Metric.closedBall (0 : Euc 2) 1,
      (W_prev a).wCore p = Q_surf q w → (W_prev a).wCore p ∈ P_bad)
    (hPbad_only : ∀ y ∈ P_bad,
      (∃ k, ∃ v₁ ∈ Metric.closedBall (0 : Euc 2) 1, ∃ v₂ ∈ Metric.closedBall (0 : Euc 2) 1,
        v₁ ≠ v₂ ∧ B_surf k v₁ = y ∧ B_surf k v₂ = y) ∨
      (∃ k₁ k₂, k₁ ≠ k₂ ∧ ∃ v₁ ∈ Metric.closedBall (0 : Euc 2) 1, ∃ v₂ ∈ Metric.closedBall (0 : Euc 2) 1,
        B_surf k₁ v₁ = y ∧ B_surf k₂ v₂ = y) ∨
      (∃ t, ∃ u₁ ∈ Metric.closedBall (0 : Euc 2) 1, ∃ u₂ ∈ Metric.closedBall (0 : Euc 2) 1,
        u₁ ≠ u₂ ∧ T_surf t u₁ = y ∧ T_surf t u₂ = y) ∨
      (∃ t₁ t₂, t₁ ≠ t₂ ∧ ∃ u₁ ∈ Metric.closedBall (0 : Euc 2) 1, ∃ u₂ ∈ Metric.closedBall (0 : Euc 2) 1,
        T_surf t₁ u₁ = y ∧ T_surf t₂ u₂ = y) ∨
      (∃ k t, ∃ v ∈ Metric.closedBall (0 : Euc 2) 1, ∃ u ∈ Metric.closedBall (0 : Euc 2) 1,
        B_surf k v = y ∧ T_surf t u = y) ∨
      (∃ a, ∃ q ∈ parabLens2D, (W_prev a).wCore q = y)) :
    ∃ (ρ' : ℝ) (Φ'' : Euc4 → M) (W'' : FramedWhitneyDiscOnCollar4D r η_r2W K_full ρ' Φ''),
      0 < ρ' ∧ ρ' < 1 / 4 ∧
      Set.InjOn Φ'' (Metric.thickening ρ' parabLensBdry4D) ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ'' (Metric.thickening ρ' parabLensBdry4D) ∧
      (∀ z ∈ Metric.thickening ρ' parabLensBdry4D,
        Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ'' z) ∘ Φ'') z)) ∧
      Φ'' '' Metric.thickening ρ' parabLensBdry4D ⊆ Φ_col '' Metric.thickening ρ_c parabLensBdry4D ∧
      (∀ y ∈ W''.Ψ_W '' Metric.thickening W''.r_W parabLens4D,
        dist (r p₀) (r y) < c * η_r2W (r p₀)) ∧
      (∀ s t : ℝ, |s| ≤ 1 + W''.r_top / 8 → |t| ≤ W''.r_top / 8 →
        Φ'' (parabSheetF (WithLp.toLp 2 ![s, t])) = Φ_col (parabSheetF (WithLp.toLp 2 ![s, t]))) ∧
      (∀ t s : ℝ, |s| ≤ 1 + W''.r_top / 8 → |t| ≤ W''.r_top / 8 →
        Φ'' (parabSheetG (WithLp.toLp 2 ![t, s])) = Φ_col (parabSheetG (WithLp.toLp 2 ![t, s]))) ∧
      (∀ p_q ∈ parabLensInt2D, W''.wCore p_q ∈ K_MB →
        ∃ c_s : ℝ, |p_q 0 + c_s| < 1 ∧
          ∀ τ ∈ Set.Icc (0 : ℝ) 1,
            W''.wCore (parabGuidingArcDiffeo (p_q 0) (p_q 1) c_s (WithLp.toLp 2 ![(0 : ℝ), τ])) ∉ K_bB) ∧
      (∀ p ∈ parabLensInt2D, W''.wCore p ∉ P_bad) ∧
      (∀ c_i, ∀ p ∈ parabLensInt2D, ∀ s ∈ K_ext c_i, W''.wCore p ≠ curve_ext c_i s) ∧
      (∀ p ∈ parabLensInt2D, ∀ s : ℝ, |s| ≤ 1 + δ_strip →
        W''.wCore p ≠ Φ_col (parabSheetF (WithLp.toLp 2 ![s, 0]))) ∧
      (∀ p ∈ parabLensInt2D, ∀ s : ℝ, |s| ≤ 1 + δ_strip →
        W''.wCore p ≠ Φ_col (parabSheetG (WithLp.toLp 2 ![0, s]))) ∧
      (∀ k, {pv : Euc 2 × Euc 2 | pv.1 ∈ parabLensInt2D ∧ pv.2 ∈ Metric.closedBall (0 : Euc 2) 1 ∧
        W''.wCore pv.1 = B_surf k pv.2}.Finite) ∧
      (∀ k, ∀ p ∈ parabLensInt2D, ∀ v ∈ Metric.closedBall (0 : Euc 2) 1, W''.wCore p = B_surf k v →
        IsManifoldTransverseAt 4 W''.wCore (B_surf k) p v ∧
        ∀ p' ∈ parabLens2D, p' ≠ p → W''.wCore p' ≠ W''.wCore p) ∧
      (∀ t, {pu : Euc 2 × Euc 2 | pu.1 ∈ parabLensInt2D ∧ pu.2 ∈ Metric.closedBall (0 : Euc 2) 1 ∧
        W''.wCore pu.1 = T_surf t pu.2}.Finite) ∧
      (∀ t, ∀ p ∈ parabLensInt2D, ∀ u ∈ Metric.closedBall (0 : Euc 2) 1, W''.wCore p = T_surf t u →
        IsManifoldTransverseAt 4 W''.wCore (T_surf t) p u ∧
        ∀ p' ∈ parabLens2D, p' ≠ p → W''.wCore p' ≠ W''.wCore p) ∧
      (∀ a, {pq : Euc 2 × Euc 2 | pq.1 ∈ parabLens2D ∧ pq.2 ∈ parabLens2D ∧
        W''.wCore pq.1 = (W_prev a).wCore pq.2}.Finite) ∧
      (∀ a, ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D, W''.wCore p = (W_prev a).wCore q →
        p ∈ parabLensInt2D ∧ q ∈ parabLensInt2D ∧
        IsManifoldTransverseAt 4 W''.wCore (W_prev a).wCore p q ∧
        ∀ p' ∈ parabLens2D, p' ≠ p → W''.wCore p' ≠ W''.wCore p) ∧
      (∀ q : Fin N_Q, {p ∈ parabLens2D | W''.wCore p ∈ Q_surf q '' Metric.closedBall (0 : Euc 2) 1}.Finite) := by
  classical
  have hρc1 : ρ_c < 1 / 4 := lt_trans hρc_lt_hi hρhi1
  have hcth_sub : Metric.cthickening ρ_c parabLensBdry4D ⊆ Metric.thickening ρ_hi parabLensBdry4D :=
    Metric.cthickening_subset_thickening (δ₁ := ⟨ρ_c, hρc0.le⟩) hρc_lt_hi parabLensBdry4D
  have hth_sub : Metric.thickening ρ_c parabLensBdry4D ⊆ Metric.thickening ρ_hi parabLensBdry4D :=
    Metric.thickening_mono hρc_lt_hi.le _
  -- Stage 1: Base `03D2B2` clean re-smooth + corridor triple-clearance + rebase against `K_full`.
  obtain ⟨ρ', Φ', W', hρ'0, hρ'1, hΦ'_inj, hΦ'_sm, hΦ'_bij, hCol_sub', hShell', hF_eq', hG_eq',
      hSlope', hNo_Pbad', hNo_cext', hNo_selfF', hNo_selfG',
      hFin_B', hTr_B', hFin_T', hTr_T', hFin_W', hTr_W'⟩ :=
    v6attack_single_step_clean_rebase_4d hr hc hL hcL hη_lip hK_full hKbB_cl hKMB_cl
      hρc0 hρc1 (hΦ_sm.mono hth_sub) (hΦ_inj.mono hth_sub) (fun z hz => hΦ_bij z (hth_sub hz))
      hφF_cd hφG_cd hφG_inv hδ0 hδ_lt hφF_ball hφG_ball
      hf_cont hf_bdry hf_disj hf_shell hVert
      k_self hB_sm hB_bdy_K hΦ_sheetF hF_strip_clean hG_arc_off_B
      t_self hT_sm hT_bdy_K D_G hT_self_eq hΦ_sheetG hG_strip_clean hF_arc_off_T
      W_prev hW_off_bdry hKext_cpt hcext_sm hcext_off_bdry
      hPbad_fin hPbad_B_dp hPbad_B_cross hPbad_T_dp hPbad_T_cross hPbad_BT
      hPbad_W_dp hPbad_W_cross hPbad_WB hPbad_WT hPbad_only
  -- Smooth open neighborhood of `parabLens2D` for `W'.wCore` and `W_prev`:
  obtain ⟨U_W, hUW_open, hUW_sub, hW'_sm⟩ := W'.exists_open_smooth_core
  have hW'_cont_lens : ContinuousOn W'.wCore parabLens2D := hW'_sm.continuousOn.mono hUW_sub
  have hW'_mem_shell : ∀ p ∈ parabLens2D, dist (r p₀) (r (W'.wCore p)) < c * η_r2W (r p₀) := fun p hp =>
    hShell' (W'.wCore p) ⟨WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0],
      Metric.self_subset_thickening W'.hrW_pos _ ⟨rfl, rfl, hp⟩, rfl⟩
  have hW'_not_K : ∀ p ∈ parabLens2D, W'.wCore p ∉ K_full := fun p hp =>
    Set.disjoint_left.mp W'.disj_K ⟨WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0],
      Metric.self_subset_thickening W'.hrW_pos _ ⟨rfl, rfl, hp⟩, rfl⟩
  -- Compact/closed sets & open shell:
  let OpenShell : Set M := {y : M | dist (r p₀) (r y) < c * η_r2W (r p₀)}
  have hOpenShell_open : IsOpen OpenShell :=
    isOpen_lt (continuous_const.dist hr) continuous_const
  have hOpenShell_small : HasControlDiameter r η_r2W OpenShell :=
    v6attack_hasControlDiameter_of_shell_lip hc hL hcL hη_lip fun _ hy => hy
  let K_collar : Set M := Φ_col '' Metric.cthickening ρ_c parabLensBdry4D
  have hKcol_cpt : IsCompact K_collar :=
    isCompact_parabLensBdry4D.cthickening.image_of_continuousOn (hΦ_sm.continuousOn.mono hcth_sub)
  have hΦ'_in_Kcol : Φ' '' Metric.thickening ρ' parabLensBdry4D ⊆ K_collar :=
    hCol_sub'.trans (Set.image_mono (Metric.thickening_subset_cthickening _ _))
  let Q_union : Set M := ⋃ q : Fin N_Q, Q_surf q '' Metric.closedBall (0 : Euc 2) 1
  have hQunion_cpt : IsCompact Q_union :=
    isCompact_iUnion fun q => (isCompact_closedBall (0 : Euc 2) 1).image (hQ_sm q).continuous
  have hQ_disj_Kcol : Disjoint Q_union K_collar :=
    Set.disjoint_iUnion_left.mpr hQ_off_collar
  have hQ_disj_KMB_u : Disjoint Q_union K_MB :=
    Set.disjoint_iUnion_left.mpr hQ_disj_KMB
  let B_union : Set M := ⋃ k : Fin N_B, B_surf k '' Metric.closedBall (0 : Euc 2) 1
  have hBunion_cpt : IsCompact B_union :=
    isCompact_iUnion fun k => (isCompact_closedBall (0 : Euc 2) 1).image (hB_sm k).continuous
  have hQ_disj_B_u : Disjoint Q_union B_union :=
    Set.disjoint_iUnion_left.mpr fun q => Set.disjoint_iUnion_right.mpr fun k => hQ_disj_B q k
  let T_union : Set M := ⋃ t : Fin N_T, T_surf t '' Metric.closedBall (0 : Euc 2) 1
  have hTunion_cpt : IsCompact T_union :=
    isCompact_iUnion fun t => (isCompact_closedBall (0 : Euc 2) 1).image (hT_sm t).continuous
  let W_prev_union : Set M := ⋃ a : Fin N_W, (W_prev a).wCore '' parabLens2D
  have hWprev_cpt : IsCompact W_prev_union := isCompact_iUnion fun a => by
    obtain ⟨Ua, _, hsub, hsm⟩ := (W_prev a).exists_open_smooth_core
    exact isCompact_parabLens2D.image_of_continuousOn (hsm.continuousOn.mono hsub)
  let C_ext_union : Set M := ⋃ c_i : Fin C_ext, curve_ext c_i '' K_ext c_i
  have hCext_cpt : IsCompact C_ext_union :=
    isCompact_iUnion fun c_i => (hKext_cpt c_i).image (hcext_sm c_i).continuous
  -- Stage 2: Compute `δ_slope > 0` keeping ALL finite `M_B` vertical guiding arcs off `K_bB`!
  let Hits_MB : Set (Euc 2) := {p_q ∈ parabLensInt2D | W'.wCore p_q ∈ K_MB}
  have hHitsMB_fin : Hits_MB.Finite := by
    have hU : (⋃ k : Fin N_B, Prod.fst '' {pv : Euc 2 × Euc 2 | pv.1 ∈ parabLensInt2D ∧
        pv.2 ∈ Metric.closedBall (0 : Euc 2) 1 ∧ W'.wCore pv.1 = B_surf k pv.2}).Finite :=
      Set.finite_iUnion fun k => (hFin_B' k).image Prod.fst
    refine hU.subset fun p_q hpq => ?_
    have hsh : W'.wCore p_q ∈ OpenShell := hW'_mem_shell p_q (parabLensInt2D_subset_parabLens2D hpq.1)
    obtain ⟨k, v, hv, hEq⟩ := Set.mem_iUnion.mp (hKMB_cov ⟨hpq.2, hsh⟩)
    exact Set.mem_iUnion.mpr ⟨k, (p_q, v), ⟨hpq.1, hv, hEq.symm⟩, rfl⟩
  let Γ_all : Set M :=
    ⋃ p_q ∈ Hits_MB,
      (fun τ : ℝ => W'.wCore (parabGuidingArcDiffeo (p_q 0) (p_q 1) 0 (WithLp.toLp 2 ![(0 : ℝ), τ]))) ''
        Set.Icc (0 : ℝ) 1
  have hΓ_cpt : IsCompact Γ_all :=
    hHitsMB_fin.isCompact_biUnion fun p_q hpq =>
      isCompact_Icc.image_of_continuousOn
        (hW'_cont_lens.comp (v6_parabGuiding0_cont_tau p_q).continuousOn
          fun τ hτ => v6_parabGuiding0_mem_lens_2 (parabLensInt2D_subset_parabLens2D hpq.1) hτ)
  have hΓ_disj_KbB : Disjoint Γ_all K_bB := by
    rw [Set.disjoint_left]
    rintro _ hmem hKb
    rcases Set.mem_iUnion₂.mp hmem with ⟨p_q, hpq, τ, hτ, rfl⟩
    exact hSlope' p_q hpq.1 hpq.2 τ hτ hKb
  obtain ⟨δ_slope, hδslope0, hδslope⟩ :=
    hΓ_cpt.exists_thickening_subset_open hKbB_cl.isOpen_compl
      (Set.subset_compl_iff_disjoint_right.mpr hΓ_disj_KbB)
  -- Stage 3 (Pass A): Move ALL free self-double points `Y_dp(W') \ K_fix_A` off `Q_union`!
  let Y_dp : Set M :=
    W'.wCore '' {p ∈ parabLens2D | ∃ p' ∈ parabLens2D, p' ≠ p ∧ W'.wCore p = W'.wCore p'}
  have hYdp_fin : Y_dp.Finite := by
    have hsub : {p ∈ parabLens2D | ∃ p' ∈ parabLens2D, p' ≠ p ∧ W'.wCore p = W'.wCore p'} ⊆
        Prod.fst '' {pq : Euc 2 × Euc 2 | pq.1 ∈ parabLens2D ∧ pq.2 ∈ parabLens2D ∧
          pq.1 ≠ pq.2 ∧ W'.wCore pq.1 = W'.wCore pq.2} := by
      rintro p ⟨hp, p', hp', hne, hEq⟩
      exact ⟨(p, p'), ⟨hp, hp', hne.symm, hEq⟩, rfl⟩
    exact (W'.core_finite_dp.image Prod.fst |>.subset hsub).image W'.wCore
  let K_fix_A : Set M :=
    K_full ∪ K_collar ∪ P_bad ∪ C_ext_union ∪ K_MB ∪ B_union ∪ T_union ∪ W_prev_union
  have hKfixA_cl : IsClosed K_fix_A :=
    ((((((hK_full.union hKcol_cpt.isClosed).union hPbad_fin.isClosed).union hCext_cpt.isClosed).union
      hKMB_cl).union hBunion_cpt.isClosed).union hTunion_cpt.isClosed).union hWprev_cpt.isClosed
  let Ω_A : Set M := OpenShell \ K_fix_A
  have hΩA_open : IsOpen Ω_A := hOpenShell_open.sdiff hKfixA_cl
  let Y_A : Set M := Y_dp \ K_fix_A
  have hYA_fin : Y_A.Finite := hYdp_fin.sdiff
  have hYA_ΩA : Y_A ⊆ Ω_A := by
    rintro y ⟨⟨p, ⟨hp, _⟩, rfl⟩, hnotK⟩
    exact ⟨hW'_mem_shell p hp, hnotK⟩
  -- Key check: EVERY `y ∈ Y_dp ∩ Q_union` already lies outside `K_fix_A` (so it IS in `Y_A`!)
  have hYdp_Q_not_KfixA : ∀ y ∈ Y_dp, y ∈ Q_union → y ∉ K_fix_A := by
    rintro _ ⟨p, ⟨hp, p', hp', hne, hEq_dp⟩, rfl⟩ hyQ hfix
    have hp_int : p ∈ parabLensInt2D := (W'.core_dp_int p hp p' hp' hne.symm hEq_dp).1
    rcases hfix with (((((((hK | hcol) | hP) | hC) | hMB) | hB) | hT) | hW)
    · exact hW'_not_K p hp hK
    · exact Set.disjoint_left.mp hQ_disj_Kcol hyQ hcol
    · exact hNo_Pbad' p hp_int hP
    · rcases Set.mem_iUnion.mp hC with ⟨c_i, s, hs, hEq⟩
      exact hNo_cext' c_i p hp_int s hs hEq.symm
    · exact Set.disjoint_left.mp hQ_disj_KMB_u hyQ hMB
    · exact Set.disjoint_left.mp hQ_disj_B_u hyQ hB
    · rcases Set.mem_iUnion.mp hT with ⟨t, u, hu, hEq⟩
      exact (hTr_T' t p hp_int u hu hEq.symm).2 p' hp' hne hEq_dp.symm
    · rcases Set.mem_iUnion.mp hW with ⟨a, q, hq, hEq⟩
      exact (hTr_W' a p hp q hq hEq.symm).2.2.2 p' hp' hne hEq_dp.symm
  obtain ⟨K_A, Φ_A, hKA_cpt_supp, hKA_ΩA, hΦA_fix, hΦA_dist, hΦA_off⟩ :=
    v6attack_ambient_move_fin_off_surfaces_4d hYA_fin hΩA_open hYA_ΩA hQ_sm (half_pos hδslope0)
  have hKA_disj_fixA : Disjoint K_A K_fix_A :=
    Set.disjoint_left.mpr fun x hx => (hKA_ΩA hx).2
  have hKA_sub_shell : K_A ⊆ OpenShell := fun x hx => (hKA_ΩA hx).1
  let W_A_core : Euc 2 → M := Φ_A ∘ W'.wCore
  have hWA_sm : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ W_A_core U_W :=
    Φ_A.contMDiff_fwd.comp_contMDiffOn hW'_sm
  let Y_dp_A : Set M := Φ_A '' Y_dp
  have hYdpA_fin : Y_dp_A.Finite := hYdp_fin.image Φ_A
  have hYdpA_disj_Q : Disjoint Y_dp_A Q_union := by
    rw [Set.disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ hQ
    by_cases hK : y ∈ K_fix_A
    · have hnotKA : y ∉ K_A := fun h => Set.disjoint_left.mp hKA_disj_fixA h hK
      rw [hΦA_fix y hnotKA] at hQ
      exact hYdp_Q_not_KfixA y hy hQ hK
    · rcases Set.mem_iUnion.mp hQ with ⟨q, hq⟩
      exact hΦA_off y ⟨hy, hK⟩ q hq
  -- Check `W_A_core '' parabLensBdry2D ⊆ K_collar` (disjoint from `Q_union`!):
  have hW'_bdry_Kcol : ∀ p ∈ parabLensBdry2D, W'.wCore p ∈ K_collar := fun p hp => by
    have h4 : (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) ∈ parabLensBdry4D :=
      ⟨rfl, rfl, hp.1, hp.2⟩
    have hEq : W'.wCore p = Φ' (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) := by
      rcases hp.2 with h1 | h1
      · have hsh : (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) =
            parabSheetF (WithLp.toLp 2 ![p 0, (0 : ℝ)]) := by
          ext i; fin_cases i <;> simp [parabSheetF, h1]
        have hF := W'.eq_parabSheetF (p 0) 0 (by linarith [hp.1, W'.hrtop_pos]) (by linarith [W'.hrtop_pos])
        change W'.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) = _
        rw [hsh]; exact hF
      · have hsh : (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) =
            parabSheetG (WithLp.toLp 2 ![(0 : ℝ), p 0]) := by
          ext i; fin_cases i <;> simp [parabSheetG, h1]
        have hG := W'.eq_parabSheetG 0 (p 0) (by linarith [hp.1, W'.hrtop_pos]) (by linarith [W'.hrtop_pos])
        change W'.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) = _
        rw [hsh]; exact hG
    rw [hEq]
    exact hΦ'_in_Kcol ⟨_, Metric.self_subset_thickening hρ'0 _ h4, rfl⟩
  have hWA_bdry_Kcol : ∀ p ∈ parabLensBdry2D, W_A_core p ∈ K_collar := fun p hp => by
    have hcol := hW'_bdry_Kcol p hp
    have hnotKA : W'.wCore p ∉ K_A :=
      fun h => Set.disjoint_left.mp hKA_disj_fixA h (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hcol)))))))
    change Φ_A (W'.wCore p) ∈ K_collar
    rwa [hΦA_fix (W'.wCore p) hnotKA]
  -- Stage 4 (Pass B): Strip off boundary neighborhood `K_strip` disjoint from `Q_union`, then make
  -- `W_A_core` transverse to `Q_surf` on compact `KA ⊆ parabLensInt2D` while preserving `T_surf`!
  let U_off_Q : Set (Euc 2) := U_W ∩ W_A_core ⁻¹' Q_unionᶜ
  have hUoffQ_open : IsOpen U_off_Q :=
    hWA_sm.continuousOn.isOpen_inter_preimage hUW_open hQunion_cpt.isClosed.isOpen_compl
  have hbdry_sub_offQ : parabLensBdry2D ⊆ U_off_Q := fun p hp =>
    ⟨hUW_sub (by
        have hsq : p 0 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (p 0), hp.1]
        exact ⟨hp.1, by rcases hp.2 with h | h <;> linarith, by rcases hp.2 with h | h <;> linarith⟩),
      Set.disjoint_right.mp hQ_disj_Kcol (hWA_bdry_Kcol p hp)⟩
  obtain ⟨ε_strip, hεstrip0, hεstrip_sub⟩ :=
    v6_isCompact_parabLensBdry2D.exists_thickening_subset_open hUoffQ_open hbdry_sub_offQ
  let ε_in : ℝ := ε_strip / 2
  have hεin0 : 0 < ε_in := half_pos hεstrip0
  have hcth_strip_sub : Metric.cthickening ε_in parabLensBdry2D ⊆ U_off_Q :=
    (Metric.cthickening_subset_thickening (δ₁ := ⟨ε_in, hεin0.le⟩)
      (by show ε_in < ε_strip; dsimp only [ε_in]; linarith) parabLensBdry2D).trans hεstrip_sub
  let K_strip : Set M := W_A_core '' (parabLens2D ∩ Metric.cthickening ε_in parabLensBdry2D)
  have hKstrip_cpt : IsCompact K_strip :=
    (isCompact_parabLens2D.inter_right Metric.isClosed_cthickening).image_of_continuousOn
      (hWA_sm.continuousOn.mono (Set.inter_subset_left.trans hUW_sub))
  have hKstrip_disj_Q : Disjoint K_strip Q_union := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, ⟨_, hp_cth⟩, rfl⟩ hQ
    exact (hcth_strip_sub hp_cth).2 hQ
  let KA_dom : Set (Euc 2) := parabLens2D \ Metric.thickening (ε_in / 2) parabLensBdry2D
  have hKAdom_cpt : IsCompact KA_dom := isCompact_parabLens2D.diff Metric.isOpen_thickening
  have hKAdom_int : KA_dom ⊆ parabLensInt2D := fun p hp =>
    v6_parabLens2D_sdiff_bdry_subset_int hp.1 fun hpb =>
      hp.2 (Metric.self_subset_thickening (half_pos hεin0) _ hpb)
  have hWA_sm_int : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ W_A_core parabLensInt2D :=
    hWA_sm.mono (parabLensInt2D_subset_parabLens2D.trans hUW_sub)
  -- `W_A_core` preserves transversality to ALL `T_surf t` on ALL of `parabLensInt2D × closedBall 0 1`:
  have hWA_tr_T : ∀ t : Fin N_T, ∀ p ∈ parabLensInt2D, ∀ u ∈ Metric.closedBall (0 : Euc 2) 1,
      IsManifoldTransverseAt 4 W_A_core (T_surf t) p u := fun t p hp u hu hEq => by
    have hTu_fix : T_surf t u ∈ K_fix_A :=
      Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨t, u, hu, rfl⟩))
    have hnotKA : T_surf t u ∉ K_A := fun h => Set.disjoint_left.mp hKA_disj_fixA h hTu_fix
    have hEq' : W'.wCore p = T_surf t u := Φ_A.injective (hEq.trans (hΦA_fix _ hnotKA).symm)
    have hev : W_A_core =ᶠ[𝓝 p] W'.wCore :=
      v6_diffeo_comp_eventuallyEq_of_not_mem_support hKA_cpt_supp hΦA_fix
        (hW'_sm.continuousOn.continuousAt (hUW_open.mem_nhds (hUW_sub (parabLensInt2D_subset_parabLens2D hp))))
        (hEq'.symm ▸ hnotKA)
    exact v6_isManifoldTransverseAt_congr_left
      (hW'_sm.contMDiffAt (hUW_open.mem_nhds (hUW_sub (parabLensInt2D_subset_parabLens2D hp))))
      (hT_sm t).contMDiffAt hev.symm (hTr_T' t p hp u hu hEq').1 hEq
  let K_fix_B : Set M :=
    K_full ∪ K_collar ∪ K_strip ∪ P_bad ∪ C_ext_union ∪ K_MB ∪ B_union ∪ W_prev_union ∪ Y_dp_A
  have hKfixB_cl : IsClosed K_fix_B :=
    (((((((hK_full.union hKcol_cpt.isClosed).union hKstrip_cpt.isClosed).union hPbad_fin.isClosed).union
      hCext_cpt.isClosed).union hKMB_cl).union hBunion_cpt.isClosed).union hWprev_cpt.isClosed).union
      hYdpA_fin.isClosed
  let Ω_B : Set M := OpenShell \ K_fix_B
  have hΩB_open : IsOpen Ω_B := hOpenShell_open.sdiff hKfixB_cl
  have hHit_ΩB : W_A_core '' KA_dom ∩ Q_union ⊆ Ω_B := by
    rintro z ⟨⟨p, hpKA, rfl⟩, hzQ⟩
    have hp_int : p ∈ parabLensInt2D := hKAdom_int hpKA
    have hp_lens : p ∈ parabLens2D := hpKA.1
    refine ⟨Φ_A.image_subset_of_supported hΦA_fix hKA_sub_shell ⟨W'.wCore p, hW'_mem_shell p hp_lens, rfl⟩, ?_⟩
    rintro ((((((((hK | hcol) | hstr) | hP) | hC) | hMB) | hB) | hW) | hdp)
    · have hnotKA : W_A_core p ∉ K_A :=
        fun h => Set.disjoint_left.mp hKA_disj_fixA h (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hK)))))))
      have heq : W'.wCore p = W_A_core p := Φ_A.injective (hΦA_fix _ hnotKA).symm
      exact hW'_not_K p hp_lens (heq.symm ▸ hK)
    · exact Set.disjoint_left.mp hQ_disj_Kcol hzQ hcol
    · exact Set.disjoint_left.mp hKstrip_disj_Q hstr hzQ
    · have hnotKA : W_A_core p ∉ K_A :=
        fun h => Set.disjoint_left.mp hKA_disj_fixA h (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hP))))))
      have heq : W'.wCore p = W_A_core p := Φ_A.injective (hΦA_fix _ hnotKA).symm
      exact hNo_Pbad' p hp_int (heq.symm ▸ hP)
    · have hnotKA : W_A_core p ∉ K_A :=
        fun h => Set.disjoint_left.mp hKA_disj_fixA h (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hC)))))
      have heq : W'.wCore p = W_A_core p := Φ_A.injective (hΦA_fix _ hnotKA).symm
      rcases Set.mem_iUnion.mp hC with ⟨c_i, s, hs, hEq⟩
      exact hNo_cext' c_i p hp_int s hs (heq.trans hEq.symm)
    · exact Set.disjoint_left.mp hQ_disj_KMB_u hzQ hMB
    · exact Set.disjoint_left.mp hQ_disj_B_u hzQ hB
    · -- `W_A_core p ∈ W_prev_union ∩ Q_union` → `W_A_core p ∈ P_bad` (`hPbad_WQ`), contradiction!
      rcases Set.mem_iUnion.mp hW with ⟨a, q, hq, hEqW⟩
      rcases Set.mem_iUnion.mp hzQ with ⟨q_i, w, hw, hEqQ⟩
      have hP : W_A_core p ∈ P_bad := by
        rw [← hEqW]; exact hPbad_WQ a q_i q hq w hw (hEqW.trans hEqQ.symm)
      have hnotKA : W_A_core p ∉ K_A :=
        fun h => Set.disjoint_left.mp hKA_disj_fixA h (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hP))))))
      have heq : W'.wCore p = W_A_core p := Φ_A.injective (hΦA_fix _ hnotKA).symm
      exact hNo_Pbad' p hp_int (heq.symm ▸ hP)
    · exact Set.disjoint_left.mp hYdpA_disj_Q hdp hzQ
  obtain ⟨K_B, Φ_B, hKB_cpt_supp, hKB_ΩB, hΦB_fix, hΦB_dist, hΦB_T, hΦB_Q⟩ :=
    v6attack_ambient_transverse_preserve_and_localize_4d hKAdom_cpt isOpen_parabLensInt2D hKAdom_int
      hWA_sm_int hT_sm (fun t p hp => hWA_tr_T t p (hKAdom_int hp)) hQ_sm hΩB_open hHit_ΩB
      (half_pos hδslope0)
  have hKB_disj_fixB : Disjoint K_B K_fix_B :=
    Set.disjoint_left.mpr fun x hx => (hKB_ΩB hx).2
  have hKB_sub_shell : K_B ⊆ OpenShell := fun x hx => (hKB_ΩB hx).1
  -- Stage 5: Combine `Φ_AB := Φ_A.trans Φ_B` and postcompose `W'`!
  let Φ_AB : SmoothDiffeo4D M := Φ_A.trans Φ_B
  let K_AB : Set M := K_A ∪ K_B
  have hKAB_cpt : IsCompact K_AB := hKA_cpt_supp.union hKB_cpt_supp
  have hKAB_sub_shell : K_AB ⊆ OpenShell := Set.union_subset hKA_sub_shell hKB_sub_shell
  have hΦAB_fix : ∀ x ∉ K_AB, Φ_AB x = x := fun x hx => by
    change Φ_B (Φ_A x) = x
    rw [hΦA_fix x (fun h => hx (Or.inl h)), hΦB_fix x (fun h => hx (Or.inr h))]
  have hΦAB_dist : ∀ x : M, dist (Φ_AB x) x < δ_slope := fun x => by
    change dist (Φ_B (Φ_A x)) x < δ_slope
    have h1 := dist_triangle (Φ_B (Φ_A x)) (Φ_A x) x
    linarith [hΦB_dist (Φ_A x), hΦA_dist x]
  have hKAB_disj_K : Disjoint K_AB K_full :=
    Set.disjoint_union_left.mpr
      ⟨hKA_disj_fixA.mono_right (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))),
       hKB_disj_fixB.mono_right (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))))⟩
  have hKAB_disj_Kcol : Disjoint K_AB K_collar :=
    Set.disjoint_union_left.mpr
      ⟨hKA_disj_fixA.mono_right (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))),
       hKB_disj_fixB.mono_right (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))⟩
  have hKAB_disj_Pbad : Disjoint K_AB P_bad :=
    Set.disjoint_union_left.mpr
      ⟨hKA_disj_fixA.mono_right (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))),
       hKB_disj_fixB.mono_right (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))⟩
  have hKAB_disj_Cext : Disjoint K_AB C_ext_union :=
    Set.disjoint_union_left.mpr
      ⟨hKA_disj_fixA.mono_right (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))),
       hKB_disj_fixB.mono_right (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))⟩
  have hKAB_disj_KMB : Disjoint K_AB K_MB :=
    Set.disjoint_union_left.mpr
      ⟨hKA_disj_fixA.mono_right (fun _ h => Or.inl (Or.inl (Or.inl (Or.inr h)))),
       hKB_disj_fixB.mono_right (fun _ h => Or.inl (Or.inl (Or.inl (Or.inr h))))⟩
  have hKAB_disj_B : Disjoint K_AB B_union :=
    Set.disjoint_union_left.mpr
      ⟨hKA_disj_fixA.mono_right (fun _ h => Or.inl (Or.inl (Or.inr h))),
       hKB_disj_fixB.mono_right (fun _ h => Or.inl (Or.inl (Or.inr h)))⟩
  have hKAB_disj_W : Disjoint K_AB W_prev_union :=
    Set.disjoint_union_left.mpr
      ⟨hKA_disj_fixA.mono_right (fun _ h => Or.inr h),
       hKB_disj_fixB.mono_right (fun _ h => Or.inl (Or.inr h))⟩
  let W_B : FramedWhitneyDiscOnCollar4D r η_r2W K_full ρ' (Φ_AB ∘ Φ') :=
    W'.postcompose_supported Φ_AB hΦAB_fix hKAB_sub_shell hKAB_disj_K hOpenShell_small
      (fun y hy => hShell' y hy)
  have hWB_core_eq : ∀ p, W_B.wCore p = Φ_AB (W'.wCore p) := fun _ => rfl
  have hWB_core_B : W_B.wCore = Φ_B ∘ W_A_core := rfl
  have hWB_sm_int : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ W_B.wCore parabLensInt2D :=
    Φ_AB.contMDiff_fwd.comp_contMDiffOn (hW'_sm.mono (parabLensInt2D_subset_parabLens2D.trans hUW_sub))
  have hΦAB_col_eq : ∀ z ∈ Metric.thickening ρ' parabLensBdry4D, (Φ_AB ∘ Φ') z = Φ' z := fun z hz =>
    hΦAB_fix (Φ' z) (fun h => Set.disjoint_left.mp hKAB_disj_Kcol h (hΦ'_in_Kcol ⟨z, hz, rfl⟩))
  -- Helper: if `S` is disjoint from `K_AB`, then `Φ_AB y = s ↔ y = s` for `s ∈ S`:
  have hfix_iff : ∀ {S : Set M}, Disjoint K_AB S → ∀ {y s : M}, s ∈ S → (Φ_AB y = s ↔ y = s) :=
    fun hD y s hs =>
      let hnot : s ∉ K_AB := Set.disjoint_right.mp hD hs
      ⟨fun h => Φ_AB.injective (h.trans (hΦAB_fix s hnot).symm), fun h => h.symm ▸ hΦAB_fix s hnot⟩
  refine ⟨ρ', Φ_AB ∘ Φ', W_B, hρ'0, hρ'1,
    fun z₁ hz₁ z₂ hz₂ hEq => hΦ'_inj hz₁ hz₂ (Φ_AB.injective hEq),
    Φ_AB.contMDiff_fwd.comp_contMDiffOn hΦ'_sm,
    fun z hz => Φ_AB.bijective_fderiv_comp (hΦ'_sm.contMDiffAt (Metric.isOpen_thickening.mem_nhds hz))
      (hΦ'_bij z hz),
    ?_,
    FramedWhitneyDiscOnCollar4D.postcompose_supported_image_sub W' Φ_AB hΦAB_fix hKAB_sub_shell
      hKAB_disj_K hOpenShell_small (fun y hy => hShell' y hy),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- 1. `hCol_sub`:
  · rintro _ ⟨z, hz, rfl⟩
    rw [hΦAB_col_eq z hz]
    exact hCol_sub' ⟨z, hz, rfl⟩
  -- 2. `hF_eq`:
  · intro s t hs ht
    have hmem : parabSheetF (WithLp.toLp 2 ![s, t]) ∈ Metric.thickening ρ' parabLensBdry4D :=
      v6_parabSheetF_mem_thickening hρ'1
        (by change 0 < W'.r_top / 8; linarith [W'.hrtop_pos])
        (by change W'.r_top / 8 < ρ' / 4; linarith [W'.hrtop_le, W'.hrW_lt, hρ'0]) hs ht
    rw [hΦAB_col_eq _ hmem]
    exact hF_eq' s t hs ht
  -- 3. `hG_eq`:
  · intro t s hs ht
    have hmem : parabSheetG (WithLp.toLp 2 ![t, s]) ∈ Metric.thickening ρ' parabLensBdry4D :=
      v6_parabSheetG_mem_thickening hρ'1
        (by change 0 < W'.r_top / 8; linarith [W'.hrtop_pos])
        (by change W'.r_top / 8 < ρ' / 4; linarith [W'.hrtop_le, W'.hrW_lt, hρ'0]) hs ht
    rw [hΦAB_col_eq _ hmem]
    exact hG_eq' t s hs ht
  -- 4. `hSlope` (`c_s = 0` preserved unconditionally by `δ_slope`!):
  · intro p_q hpq hMB
    have hMB' : W'.wCore p_q ∈ K_MB := by
      have hnot : W_B.wCore p_q ∉ K_AB := Set.disjoint_right.mp hKAB_disj_KMB hMB
      have heq : W'.wCore p_q = W_B.wCore p_q := (hfix_iff hKAB_disj_KMB hMB).mp rfl
      rwa [heq]
    refine ⟨0, by simpa using hpq.1, fun τ hτ => ?_⟩
    have hmemΓ : W'.wCore (parabGuidingArcDiffeo (p_q 0) (p_q 1) 0 (WithLp.toLp 2 ![(0 : ℝ), τ])) ∈ Γ_all :=
      Set.mem_iUnion₂.mpr ⟨p_q, ⟨hpq, hMB'⟩, τ, hτ, rfl⟩
    exact hδslope (Metric.mem_thickening_iff.mpr
      ⟨_, hmemΓ, hΦAB_dist (W'.wCore (parabGuidingArcDiffeo (p_q 0) (p_q 1) 0 (WithLp.toLp 2 ![(0 : ℝ), τ])))⟩)
  -- 5. `hNo_Pbad`:
  · intro p hp hP
    have hEq := (hfix_iff hKAB_disj_Pbad hP).mp (hWB_core_eq p).symm
    exact hNo_Pbad' p hp (hEq.symm ▸ hP)
  -- 6. `hNo_cext`:
  · intro c_i p hp s hs hEq
    have hmem : curve_ext c_i s ∈ C_ext_union := Set.mem_iUnion.mpr ⟨c_i, s, hs, rfl⟩
    exact hNo_cext' c_i p hp s hs ((hfix_iff hKAB_disj_Cext hmem).mp hEq)
  -- 7. `hNo_selfF`:
  · intro p hp s hs hEq
    have hmem : Φ_col (parabSheetF (WithLp.toLp 2 ![s, (0 : ℝ)])) ∈ K_collar :=
      ⟨_, Metric.thickening_subset_cthickening _ _
        (v6_parabSheetF_mem_thickening hρc1 hδ0 hδ_lt hs (by simp [hδ0.le])), rfl⟩
    exact hNo_selfF' p hp s hs ((hfix_iff hKAB_disj_Kcol hmem).mp hEq)
  -- 8. `hNo_selfG`:
  · intro p hp s hs hEq
    have hmem : Φ_col (parabSheetG (WithLp.toLp 2 ![(0 : ℝ), s])) ∈ K_collar :=
      ⟨_, Metric.thickening_subset_cthickening _ _
        (v6_parabSheetG_mem_thickening hρc1 hδ0 hδ_lt hs (by simp [hδ0.le])), rfl⟩
    exact hNo_selfG' p hp s hs ((hfix_iff hKAB_disj_Kcol hmem).mp hEq)
  -- 9. `hFin_B`:
  · intro k
    refine (hFin_B' k).subset fun pv hpv => ⟨hpv.1, hpv.2.1, ?_⟩
    have hmem : B_surf k pv.2 ∈ B_union := Set.mem_iUnion.mpr ⟨k, pv.2, hpv.2.1, rfl⟩
    exact (hfix_iff hKAB_disj_B hmem).mp hpv.2.2
  -- 10. `hTr_B` + `hNoDP_W_B`:
  · intro k p hp v hv hEq
    have hmem : B_surf k v ∈ B_union := Set.mem_iUnion.mpr ⟨k, v, hv, rfl⟩
    have hEq' : W'.wCore p = B_surf k v := (hfix_iff hKAB_disj_B hmem).mp hEq
    have hnot : W'.wCore p ∉ K_AB := hEq'.symm ▸ Set.disjoint_right.mp hKAB_disj_B hmem
    have hev : W_B.wCore =ᶠ[𝓝 p] W'.wCore :=
      v6_diffeo_comp_eventuallyEq_of_not_mem_support hKAB_cpt hΦAB_fix
        (hW'_sm.continuousOn.continuousAt (hUW_open.mem_nhds (hUW_sub (parabLensInt2D_subset_parabLens2D hp)))) hnot
    refine ⟨v6_isManifoldTransverseAt_congr_left
      (hW'_sm.contMDiffAt (hUW_open.mem_nhds (hUW_sub (parabLensInt2D_subset_parabLens2D hp))))
      (hB_sm k).contMDiffAt hev.symm (hTr_B' k p hp v hv hEq').1,
      fun p' hp' hne hEq'dp => (hTr_B' k p hp v hv hEq').2 p' hp' hne (Φ_AB.injective hEq'dp)⟩
  -- 11. `hFin_T` (split into compact `KA_dom` via `finite_manifold_transverse_intersections` + strip `parabLensInt2D \ KA_dom` via `hFin_T'`!):
  · intro t
    have hfin_KA : {pu : Euc 2 × Euc 2 | pu.1 ∈ KA_dom ∧ pu.2 ∈ Metric.closedBall (0 : Euc 2) 1 ∧
        W_B.wCore pu.1 = T_surf t pu.2}.Finite :=
      finite_manifold_transverse_intersections (by norm_num : 2 + 2 = 4)
        hKAdom_cpt isOpen_parabLensInt2D hKAdom_int hWB_sm_int
        (isCompact_closedBall (0 : Euc 2) 1) isOpen_univ (Set.subset_univ _) (hT_sm t).contMDiffOn
        (fun p hp u hu => hΦB_T t p hp u hu)
    refine (hfin_KA.union (hFin_T' t)).subset fun pu hpu => ?_
    by_cases hpKA : pu.1 ∈ KA_dom
    · exact Or.inl ⟨hpKA, hpu.2.1, hpu.2.2⟩
    · refine Or.inr ⟨hpu.1, hpu.2.1, ?_⟩
      have hp_cth : pu.1 ∈ Metric.cthickening ε_in parabLensBdry2D := by
        have h1 : pu.1 ∈ Metric.thickening (ε_in / 2) parabLensBdry2D := by
          by_contra hnot; exact hpKA ⟨parabLensInt2D_subset_parabLens2D hpu.1, hnot⟩
        exact Metric.thickening_subset_cthickening _ _ (Metric.thickening_mono (by linarith) _ h1)
      have hstr : W_A_core pu.1 ∈ K_strip := ⟨pu.1, ⟨parabLensInt2D_subset_parabLens2D hpu.1, hp_cth⟩, rfl⟩
      have hnotKB : W_A_core pu.1 ∉ K_B :=
        fun h => Set.disjoint_left.mp hKB_disj_fixB h
          (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hstr)))))))
      have hEqA : W_A_core pu.1 = T_surf t pu.2 := by
        have h := hpu.2.2; change Φ_B (W_A_core pu.1) = _ at h; rwa [hΦB_fix _ hnotKB] at h
      have hnotKA : T_surf t pu.2 ∉ K_A :=
        fun h => Set.disjoint_left.mp hKA_disj_fixA h
          (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨t, pu.2, hpu.2.1, rfl⟩)))
      exact Φ_A.injective (hEqA.trans (hΦA_fix _ hnotKA).symm)
  -- 12. `hTr_T` + `hNoDP_W_T`:
  · intro t p hp u hu hEq
    refine ⟨?_, ?_⟩
    · by_cases hpKA : p ∈ KA_dom
      · exact hΦB_T t p hpKA u hu
      · have hp_cth : p ∈ Metric.cthickening ε_in parabLensBdry2D := by
          have h1 : p ∈ Metric.thickening (ε_in / 2) parabLensBdry2D := by
            by_contra hnot; exact hpKA ⟨parabLensInt2D_subset_parabLens2D hp, hnot⟩
          exact Metric.thickening_subset_cthickening _ _ (Metric.thickening_mono (by linarith) _ h1)
        have hstr : W_A_core p ∈ K_strip := ⟨p, ⟨parabLensInt2D_subset_parabLens2D hp, hp_cth⟩, rfl⟩
        have hnotKB : W_A_core p ∉ K_B :=
          fun h => Set.disjoint_left.mp hKB_disj_fixB h
            (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hstr)))))))
        have hevB : W_B.wCore =ᶠ[𝓝 p] W_A_core :=
          v6_diffeo_comp_eventuallyEq_of_not_mem_support hKB_cpt_supp hΦB_fix
            (hWA_sm.continuousOn.continuousAt (hUW_open.mem_nhds (hUW_sub (parabLensInt2D_subset_parabLens2D hp))))
            hnotKB
        exact v6_isManifoldTransverseAt_congr_left
          (hWA_sm.contMDiffAt (hUW_open.mem_nhds (hUW_sub (parabLensInt2D_subset_parabLens2D hp))))
          (hT_sm t).contMDiffAt hevB.symm (hWA_tr_T t p hp u hu)
    · intro p' hp' hne hEq_dp
      have hEq_dp' : W'.wCore p' = W'.wCore p := Φ_AB.injective hEq_dp
      have hdpA : W_A_core p ∈ Y_dp_A :=
        ⟨W'.wCore p, ⟨p, ⟨parabLensInt2D_subset_parabLens2D hp, p', hp', hne, hEq_dp'.symm⟩, rfl⟩, rfl⟩
      have hnotKB : W_A_core p ∉ K_B :=
        fun h => Set.disjoint_left.mp hKB_disj_fixB h (Or.inr hdpA)
      have hEqA : W_A_core p = T_surf t u := by
        have h := hEq; change Φ_B (W_A_core p) = _ at h; rwa [hΦB_fix _ hnotKB] at h
      have hnotKA : T_surf t u ∉ K_A :=
        fun h => Set.disjoint_left.mp hKA_disj_fixA h
          (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨t, u, hu, rfl⟩)))
      have hEq' : W'.wCore p = T_surf t u := Φ_A.injective (hEqA.trans (hΦA_fix _ hnotKA).symm)
      exact (hTr_T' t p hp u hu hEq').2 p' hp' hne hEq_dp'
  -- 13. `hFin_W`:
  · intro a
    refine (hFin_W' a).subset fun pq hpq => ⟨hpq.1, hpq.2.1, ?_⟩
    have hmem : (W_prev a).wCore pq.2 ∈ W_prev_union := Set.mem_iUnion.mpr ⟨a, pq.2, hpq.2.1, rfl⟩
    exact (hfix_iff hKAB_disj_W hmem).mp hpq.2.2
  -- 14. `hCross_int` + `hTr_W` + `hNoDP_W_W`:
  · intro a p hp q hq hEq
    have hmem : (W_prev a).wCore q ∈ W_prev_union := Set.mem_iUnion.mpr ⟨a, q, hq, rfl⟩
    have hEq' : W'.wCore p = (W_prev a).wCore q := (hfix_iff hKAB_disj_W hmem).mp hEq
    obtain ⟨hp_int, hq_int, htr', hnodp'⟩ := hTr_W' a p hp q hq hEq'
    have hnot : W'.wCore p ∉ K_AB := hEq'.symm ▸ Set.disjoint_right.mp hKAB_disj_W hmem
    have hev : W_B.wCore =ᶠ[𝓝 p] W'.wCore :=
      v6_diffeo_comp_eventuallyEq_of_not_mem_support hKAB_cpt hΦAB_fix
        (hW'_sm.continuousOn.continuousAt (hUW_open.mem_nhds (hUW_sub hp))) hnot
    obtain ⟨Ua, hUa_open, hUa_sub, hWa_sm⟩ := (W_prev a).exists_open_smooth_core
    exact ⟨hp_int, hq_int,
      v6_isManifoldTransverseAt_congr_left
        (hW'_sm.contMDiffAt (hUW_open.mem_nhds (hUW_sub hp)))
        (hWa_sm.contMDiffAt (hUa_open.mem_nhds (hUa_sub hq))) hev.symm htr',
      fun p' hp' hne hEq_dp => hnodp' p' hp' hne (Φ_AB.injective hEq_dp)⟩
  -- 15. NEW `hFin_Q` (`{p ∈ parabLens2D | W_B.wCore p ∈ Q_surf q '' closedBall 0 1}.Finite`)!
  · intro q
    have hfin_KA : {pw : Euc 2 × Euc 2 | pw.1 ∈ KA_dom ∧ pw.2 ∈ Metric.closedBall (0 : Euc 2) 1 ∧
        W_B.wCore pw.1 = Q_surf q pw.2}.Finite :=
      finite_manifold_transverse_intersections (by norm_num : 2 + 2 = 4)
        hKAdom_cpt isOpen_parabLensInt2D hKAdom_int hWB_sm_int
        (isCompact_closedBall (0 : Euc 2) 1) isOpen_univ (Set.subset_univ _) (hQ_sm q).contMDiffOn
        (fun p hp w hw => hΦB_Q q p hp w hw)
    refine (hfin_KA.image Prod.fst).subset ?_
    rintro p ⟨hp, w, hw, hEq⟩
    have hpKA : p ∈ KA_dom := by
      by_contra hnotKA
      have hp_cth : p ∈ Metric.cthickening ε_in parabLensBdry2D := by
        have h1 : p ∈ Metric.thickening (ε_in / 2) parabLensBdry2D := by
          by_contra hnot; exact hnotKA ⟨hp, hnot⟩
        exact Metric.thickening_subset_cthickening _ _ (Metric.thickening_mono (by linarith) _ h1)
      have hstr : W_A_core p ∈ K_strip := ⟨p, ⟨hp, hp_cth⟩, rfl⟩
      have hnotKB : W_A_core p ∉ K_B :=
        fun h => Set.disjoint_left.mp hKB_disj_fixB h
          (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hstr)))))))
      have hEqA : W_A_core p = Q_surf q w := by
        have h := hEq.symm; change Φ_B (W_A_core p) = _ at h; rwa [hΦB_fix _ hnotKB] at h
      exact Set.disjoint_left.mp hKstrip_disj_Q hstr (Set.mem_iUnion.mpr ⟨q, w, hw, hEqA.symm⟩)
    exact ⟨(p, w), ⟨hpKA, hw, hEq.symm⟩, rfl⟩

end SingleStepFinWhitney

#print axioms v6attack_single_step_finWhitney_4d

end Poincare4DModern.Core
