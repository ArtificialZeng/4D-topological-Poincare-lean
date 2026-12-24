import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AV6Attack_03D2B2A_CollarIsolationAndHitFin4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Stage 4 `Sub3.2` Step D — Single-Step Clean Re-Smooth, Corridor Triple-Clearance & Rebase
(`BKKPR15_16Stage4_SwarmP1AV6Attack_03D2B2_SingleStepCleanRebase4D`)

Combines the 4 compiled Step D primitives into ONE clean, self-contained single-disc step theorem
**`v6attack_single_step_clean_rebase_4d`** (completely independent of `V0_01B`):
1. `v6attack_collar_sheet_isolation_4d` (`03D2B2A`) — shrinks `ρ_c` to `ρ_1 ∈ (0, min ρ_c (8 * δ_strip)]`
   isolating `B_surf k_self` (`parabSheetF`), `T_surf t_self` (`parabSheetG`), `K_full`, `c`-shell,
   `W_prev`, and `curve_ext` on `thickening ρ_1 parabLensBdry4D`.
2. `v6attack_corridor_of_vertical_clear` (`03D2B1`) — turns the 1-line `c = 0` vertical corridor
   hypothesis on `f_core` into compact `(A_lo, A_hi)` and `C⁰`-margin `δ_cor > 0`.
3. `v6attack_resmooth_tubed_whitney_band_margin_shell_c0` (`03D1B`) — produces `(W_raw, τ)` in the
   strict `(c, L)`-shell, `δ_cor`-close to `f_core`, transverse on `K_in` to `B_surf`, `T_surf`,
   and the `v6attack_smooth_lens_cover` (`03D2A`) charts of `W_prev`, avoiding `P_bad`, `curve_ext`,
   self extended F/G arcs, and `W_prev` boundary arcs (via globally smooth `Real.sin` lifts!).
4. `v6attack_build_clean_state_of_raw_4d` (`03D2B2A`) + `v6attack_eliminate_triple_points_corridor_4d`
   (`03D2B1`) + `CleanWhitneyState.weakenObstacle` + `v6attack_rebase_and_shrink_collar_4d` (`03D2B1`) —
   eliminates all triple points while preserving `L_keep` germs and the `(A_lo, A_hi)` corridor,
   rebases with collar containment `Φ' '' thickening ρ' ⊆ Φ_col '' thickening ρ_c`, and recovers
   all general-position, finiteness, transversality, no-triple-point, and `c = 0` slope-barrier
   invariants!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section SingleStepCleanRebase

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma v6_sin_mem_Icc (t : ℝ) : |Real.sin t| ≤ 1 := Real.abs_sin_le_one t

private lemma v6_sin_surj_Icc {s : ℝ} (hs : |s| ≤ 1) :
    ∃ t : ℝ, |t| ≤ Real.pi / 2 ∧ Real.sin t = s := by
  refine ⟨Real.arcsin s, abs_le.mpr ⟨Real.neg_pi_div_two_le_arcsin s, Real.arcsin_le_pi_div_two s⟩,
    Real.sin_arcsin (abs_le.mp hs).1 (abs_le.mp hs).2⟩

private lemma v6_isCompact_euc1_abs_le (R : ℝ) :
    IsCompact ({s : Euc 1 | |s 0| ≤ R} : Set (Euc 1)) := by
  have hEq : ({s : Euc 1 | |s 0| ≤ R} : Set (Euc 1)) =
      (fun t : ℝ => WithLp.toLp 2 ![t]) '' Set.Icc (-R) R := by
    ext s; constructor
    · intro hs; refine ⟨s 0, abs_le.mp hs, ?_⟩; ext i; fin_cases i; rfl
    · rintro ⟨t, ht, rfl⟩; change |t| ≤ R; exact abs_le.mpr ht
  rw [hEq]
  exact isCompact_Icc.image ((EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp
    (continuous_pi fun k => by fin_cases k; exact continuous_id))

private lemma v6_wCore_sin_bdry_contMDiff
    {r : M → HalfLine} {δ_W : ControlRadius} {K_W : Set M} {ρ : ℝ} {Φ : Euc4 → M}
    (W : FramedWhitneyDiscOnCollar4D r δ_W K_W ρ Φ) (b : Bool) :
    ContMDiff (𝓘(ℝ, Euc 1)) (𝓘(ℝ, Euc4)) ∞ (fun s : Euc 1 =>
      W.wCore (WithLp.toLp 2 ![Real.sin (s 0), if b then 1 - Real.sin (s 0) ^ 2 else Real.sin (s 0) ^ 2 - 1])) := by
  let g : Euc 1 → Euc4 := fun s =>
    WithLp.toLp 2 ![(0 : ℝ), Real.sin (s 0),
      if b then 1 - Real.sin (s 0) ^ 2 else Real.sin (s 0) ^ 2 - 1, 0]
  have hg_cd : ContDiff ℝ ∞ g := by
    have hsin : ContDiff ℝ ∞ (fun s : Euc 1 => Real.sin (s 0)) :=
      Real.contDiff_sin.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
    fin_cases k
    · exact contDiff_const
    · exact hsin
    · cases b
      · exact (hsin.pow 2).sub contDiff_const
      · exact contDiff_const.sub (hsin.pow 2)
    · exact contDiff_const
  intro s
  have hmem : g s ∈ Metric.thickening W.r_W parabLens4D := by
    refine Metric.self_subset_thickening W.hrW_pos _ ?_
    refine ⟨rfl, rfl, v6_sin_mem_Icc (s 0), ?_, ?_⟩
    · cases b
      · change Real.sin (s 0) ^ 2 - 1 ≤ Real.sin (s 0) ^ 2 - 1; exact le_rfl
      · change Real.sin (s 0) ^ 2 - 1 ≤ 1 - Real.sin (s 0) ^ 2
        have hsq : Real.sin (s 0) ^ 2 ≤ 1 := by
          rw [← sq_abs]; nlinarith [abs_nonneg (Real.sin (s 0)), v6_sin_mem_Icc (s 0)]
        linarith
    · cases b
      · change Real.sin (s 0) ^ 2 - 1 ≤ 1 - Real.sin (s 0) ^ 2
        have hsq : Real.sin (s 0) ^ 2 ≤ 1 := by
          rw [← sq_abs]; nlinarith [abs_nonneg (Real.sin (s 0)), v6_sin_mem_Icc (s 0)]
        linarith
      · change 1 - Real.sin (s 0) ^ 2 ≤ 1 - Real.sin (s 0) ^ 2; exact le_rfl
  exact (W.contMDiffOn_Ψ.contMDiffAt (Metric.isOpen_thickening.mem_nhds hmem)).comp s
    hg_cd.contMDiff.contMDiffAt

set_option maxHeartbeats 1600000 in
/-- **Single-Step Clean Re-Smooth, Corridor Triple-Clearance & Rebase (`v6attack_single_step_clean_rebase_4d`)**:
Executes the complete 5-stage Step D transformation for ONE Whitney disc against finitely many
nearby `B_surf`, `T_surf`, already-built `W_prev`, external curves `curve_ext`, closed `K_full`,
and closed vertical-corridor sets `(K_bB, K_MB)`! -/
theorem v6attack_single_step_clean_rebase_4d
    {r : M → HalfLine} (hr : Continuous r)
    {η_r2W : ControlRadius} {c L : ℝ}
    (hc : 0 < c) (hL : 0 ≤ L) (hcL : 2 * c + c * L ≤ 1)
    (hη_lip : ∀ x y : HalfLine, |η_r2W x - η_r2W y| ≤ L * dist x y)
    {p₀ : M}
    {K_full K_bB K_MB : Set M}
    (hK_full : IsClosed K_full) (hKbB_cl : IsClosed K_bB) (hKMB_cl : IsClosed K_MB)
    {ρ_c : ℝ} (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    {Φ_col : Euc4 → M}
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_bij : ∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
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
    ∃ (ρ' : ℝ) (Φ' : Euc4 → M) (W' : FramedWhitneyDiscOnCollar4D r η_r2W K_full ρ' Φ'),
      0 < ρ' ∧ ρ' < 1 / 4 ∧
      Set.InjOn Φ' (Metric.thickening ρ' parabLensBdry4D) ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ' (Metric.thickening ρ' parabLensBdry4D) ∧
      (∀ z ∈ Metric.thickening ρ' parabLensBdry4D,
        Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ' z) ∘ Φ') z)) ∧
      Φ' '' Metric.thickening ρ' parabLensBdry4D ⊆ Φ_col '' Metric.thickening ρ_c parabLensBdry4D ∧
      (∀ y ∈ W'.Ψ_W '' Metric.thickening W'.r_W parabLens4D,
        dist (r p₀) (r y) < c * η_r2W (r p₀)) ∧
      (∀ s t : ℝ, |s| ≤ 1 + W'.r_top / 8 → |t| ≤ W'.r_top / 8 →
        Φ' (parabSheetF (WithLp.toLp 2 ![s, t])) = Φ_col (parabSheetF (WithLp.toLp 2 ![s, t]))) ∧
      (∀ t s : ℝ, |s| ≤ 1 + W'.r_top / 8 → |t| ≤ W'.r_top / 8 →
        Φ' (parabSheetG (WithLp.toLp 2 ![t, s])) = Φ_col (parabSheetG (WithLp.toLp 2 ![t, s]))) ∧
      (∀ p_q ∈ parabLensInt2D, W'.wCore p_q ∈ K_MB →
        ∀ τ ∈ Set.Icc (0 : ℝ) 1,
          W'.wCore (parabGuidingArcDiffeo (p_q 0) (p_q 1) 0 (WithLp.toLp 2 ![(0 : ℝ), τ])) ∉ K_bB) ∧
      (∀ p ∈ parabLensInt2D, W'.wCore p ∉ P_bad) ∧
      (∀ c_i, ∀ p ∈ parabLensInt2D, ∀ s ∈ K_ext c_i, W'.wCore p ≠ curve_ext c_i s) ∧
      (∀ p ∈ parabLensInt2D, ∀ s : ℝ, |s| ≤ 1 + δ_strip →
        W'.wCore p ≠ Φ_col (parabSheetF (WithLp.toLp 2 ![s, 0]))) ∧
      (∀ p ∈ parabLensInt2D, ∀ s : ℝ, |s| ≤ 1 + δ_strip →
        W'.wCore p ≠ Φ_col (parabSheetG (WithLp.toLp 2 ![0, s]))) ∧
      (∀ k, {pv : Euc 2 × Euc 2 | pv.1 ∈ parabLensInt2D ∧ pv.2 ∈ Metric.closedBall (0 : Euc 2) 1 ∧
        W'.wCore pv.1 = B_surf k pv.2}.Finite) ∧
      (∀ k, ∀ p ∈ parabLensInt2D, ∀ v ∈ Metric.closedBall (0 : Euc 2) 1, W'.wCore p = B_surf k v →
        IsManifoldTransverseAt 4 W'.wCore (B_surf k) p v ∧
        ∀ p' ∈ parabLens2D, p' ≠ p → W'.wCore p' ≠ W'.wCore p) ∧
      (∀ t, {pu : Euc 2 × Euc 2 | pu.1 ∈ parabLensInt2D ∧ pu.2 ∈ Metric.closedBall (0 : Euc 2) 1 ∧
        W'.wCore pu.1 = T_surf t pu.2}.Finite) ∧
      (∀ t, ∀ p ∈ parabLensInt2D, ∀ u ∈ Metric.closedBall (0 : Euc 2) 1, W'.wCore p = T_surf t u →
        IsManifoldTransverseAt 4 W'.wCore (T_surf t) p u ∧
        ∀ p' ∈ parabLens2D, p' ≠ p → W'.wCore p' ≠ W'.wCore p) ∧
      (∀ a, {pq : Euc 2 × Euc 2 | pq.1 ∈ parabLens2D ∧ pq.2 ∈ parabLens2D ∧
        W'.wCore pq.1 = (W_prev a).wCore pq.2}.Finite) ∧
      (∀ a, ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D, W'.wCore p = (W_prev a).wCore q →
        p ∈ parabLensInt2D ∧ q ∈ parabLensInt2D ∧
        IsManifoldTransverseAt 4 W'.wCore (W_prev a).wCore p q ∧
        ∀ p' ∈ parabLens2D, p' ≠ p → W'.wCore p' ≠ W'.wCore p) := by
  classical
  -- Stage 1: Collar sheet isolation (`ρ_1 ≤ min ρ_c (8 * δ_strip)`).
  have hW_cont : ∀ a, ContinuousOn (W_prev a).wCore parabLens2D := fun a => by
    obtain ⟨U, _, hsub, hsm⟩ := v6_wCore_contMDiffOn_open (W_prev a)
    exact hsm.continuousOn.mono hsub
  obtain ⟨ρ_1, hρ10, hρ1_le_ρc, hρ1_le_8δ, hΦ1_disj, hΦ1_shell, hW1_disj, hC1_disj, hCol_iso_B, hCol_iso_T⟩ :=
    v6attack_collar_sheet_isolation_4d hr hK_full hρc0 hρc1 hΦ_sm hΦ_inj hδ0 hδ_lt hf_bdry hf_disj hf_shell
      k_self (fun k => (hB_sm k).continuous) hΦ_sheetF hF_strip_clean hG_arc_off_B
      t_self (fun t => (hT_sm t).continuous) hΦ_sheetG hG_strip_clean hF_arc_off_T
      hW_cont hW_off_bdry hKext_cpt (fun c_i => (hcext_sm c_i).continuous) hcext_off_bdry
  have hρ11 : ρ_1 < 1 / 4 := lt_of_le_of_lt hρ1_le_ρc hρc1
  have hth1_sub : Metric.thickening ρ_1 parabLensBdry4D ⊆ Metric.thickening ρ_c parabLensBdry4D :=
    Metric.thickening_mono hρ1_le_ρc _
  -- Stage 2: Vertical-corridor `C⁰` stability margin `(A_lo, A_hi, δ_cor)`.
  obtain ⟨A_lo, A_hi, δ_cor, hAlo_cpt, hAlo_sub, hAlo_down, hAhi_cpt, hAhi_sub, hAhi_up, hUnion, hδcor0, hCor_close⟩ :=
    v6attack_corridor_of_vertical_clear hf_cont hKbB_cl hKMB_cl hVert
  -- Stage 3: Assemble finite probe surfaces (`B_surf`, `T_surf`, `v6attack_smooth_lens_cover (W_prev a)`)
  -- and finite probe curves (`curve_ext`, self extended F/G arcs, and `W_prev` boundary arcs), plus closed `Q`.
  have hCov : ∀ a : Fin N_W,
      ∃ (N : ℕ) (c_w : Fin N → Euc 2) (rad_w : Fin N → ℝ) (surf_w : Fin N → Euc 2 → M),
        (∀ b, 0 < rad_w b) ∧
        (∀ b, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (surf_w b)) ∧
        (∀ b (u : Euc 2), ‖u‖ ≤ 1 → surf_w b u = (W_prev a).wCore (c_w b + rad_w b • u)) ∧
        (parabLens2D ⊆ ⋃ b : Fin N, Metric.ball (c_w b) (rad_w b / 2)) ∧
        (∀ (f : Euc 2 → M) (p : Euc 2),
          (∀ b : Fin N, ∀ u ∈ Metric.closedBall (0 : Euc 2) 1,
            IsManifoldTransverseAt 4 f (surf_w b) p u) →
          ∀ q ∈ parabLens2D, IsManifoldTransverseAt 4 f (W_prev a).wCore p q) := fun a =>
    v6attack_smooth_lens_cover (W_prev a)
  choose Nw _ _ surfW _ hsurfW_sm _ _ hsurfW_tr using hCov
  let SurfIdx := Fin N_B ⊕ Fin N_T ⊕ (Σ a : Fin N_W, Fin (Nw a))
  letI : Fintype SurfIdx := inferInstance
  let eS : Fin (Fintype.card SurfIdx) ≃ SurfIdx := (Fintype.equivFin SurfIdx).symm
  let surfAll : Fin (Fintype.card SurfIdx) → Euc 2 → M := fun idx =>
    match eS idx with
    | Sum.inl k => B_surf k
    | Sum.inr (Sum.inl t) => T_surf t
    | Sum.inr (Sum.inr ⟨a, b⟩) => surfW a b
  have hsurfAll_sm : ∀ idx, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (surfAll idx) := fun idx => by
    dsimp only [surfAll]
    cases eS idx with
    | inl k => exact hB_sm k
    | inr x => cases x with
      | inl t => exact hT_sm t
      | inr ab => exact hsurfW_sm ab.1 ab.2
  -- Build probe curves: `curve_ext` ⊕ self-F ⊕ self-G ⊕ (Fin N_W × Bool) for `W_prev` boundaries.
  let CurvIdx := Fin C_ext ⊕ Unit ⊕ Unit ⊕ (Fin N_W × Bool)
  letI : Fintype CurvIdx := inferInstance
  let eC : Fin (Fintype.card CurvIdx) ≃ CurvIdx := (Fintype.equivFin CurvIdx).symm
  let K_c : Fin (Fintype.card CurvIdx) → Set (Euc 1) := fun idx =>
    match eC idx with
    | Sum.inl c_i => K_ext c_i
    | Sum.inr (Sum.inl ()) => {s : Euc 1 | |s 0| ≤ 1 + δ_strip}
    | Sum.inr (Sum.inr (Sum.inl ())) => {s : Euc 1 | |s 0| ≤ 1 + δ_strip}
    | Sum.inr (Sum.inr (Sum.inr _)) => {s : Euc 1 | |s 0| ≤ Real.pi / 2}
  let curveAll : Fin (Fintype.card CurvIdx) → Euc 1 → M := fun idx =>
    match eC idx with
    | Sum.inl c_i => curve_ext c_i
    | Sum.inr (Sum.inl ()) => fun s => B_surf k_self (φ_F (WithLp.toLp 2 ![s 0, 0]))
    | Sum.inr (Sum.inr (Sum.inl ())) => fun s => T_surf t_self (φ_G (WithLp.toLp 2 ![0, s 0]))
    | Sum.inr (Sum.inr (Sum.inr (a, b))) => fun s =>
        (W_prev a).wCore (WithLp.toLp 2 ![Real.sin (s 0), if b then 1 - Real.sin (s 0) ^ 2 else Real.sin (s 0) ^ 2 - 1])
  have hKc_cpt : ∀ idx, IsCompact (K_c idx) := fun idx => by
    dsimp only [K_c]
    cases eC idx with
    | inl c_i => exact hKext_cpt c_i
    | inr x => cases x with
      | inl _ => exact v6_isCompact_euc1_abs_le (1 + δ_strip)
      | inr y => cases y with
        | inl _ => exact v6_isCompact_euc1_abs_le (1 + δ_strip)
        | inr _ => exact v6_isCompact_euc1_abs_le (Real.pi / 2)
  have hcurveAll_sm : ∀ idx, ContMDiff (𝓘(ℝ, Euc 1)) (𝓘(ℝ, Euc4)) ∞ (curveAll idx) := fun idx => by
    dsimp only [curveAll]
    cases eC idx with
    | inl c_i => exact hcext_sm c_i
    | inr x => cases x with
      | inl _ =>
        have h1 : ContDiff ℝ ∞ (fun s : Euc 1 => (WithLp.toLp 2 ![s 0, (0 : ℝ)] : Euc 2)) :=
          (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => by
            fin_cases k <;> [exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff; exact contDiff_const])
        exact (hB_sm k_self).comp (hφF_cd.comp h1).contMDiff
      | inr y => cases y with
        | inl _ =>
          have h1 : ContDiff ℝ ∞ (fun s : Euc 1 => (WithLp.toLp 2 ![(0 : ℝ), s 0] : Euc 2)) :=
            (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => by
              fin_cases k <;> [exact contDiff_const; exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff])
          exact (hT_sm t_self).comp (hφG_cd.comp h1).contMDiff
        | inr ab => exact v6_wCore_sin_bdry_contMDiff (W_prev ab.1) ab.2
  let Q : Set M :=
    (⋃ k, B_surf k '' Metric.closedBall (0 : Euc 2) 1) ∪
    (⋃ t, T_surf t '' Metric.closedBall (0 : Euc 2) 1) ∪
    (⋃ a, (W_prev a).wCore '' parabLens2D) ∪
    (⋃ c_i, curve_ext c_i '' K_ext c_i)
  have hQ_cl : IsClosed Q :=
    (((isClosed_iUnion_of_finite fun k => ((isCompact_closedBall (0 : Euc 2) 1).image (hB_sm k).continuous).isClosed).union
      (isClosed_iUnion_of_finite fun t => ((isCompact_closedBall (0 : Euc 2) 1).image (hT_sm t).continuous).isClosed)).union
      (isClosed_iUnion_of_finite fun a => (isCompact_parabLens2D.image_of_continuousOn (hW_cont a)).isClosed)).union
      (isClosed_iUnion_of_finite fun c_i => ((hKext_cpt c_i).image (hcext_sm c_i).continuous).isClosed)
  have hQ_col_clear : ∀ p ∈ parabLensInt2D,
      (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) ∈ Metric.thickening ρ_1 parabLensBdry4D →
      Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) ∉ Q := by
    intro p hp hth hmem
    rcases hmem with ((hB | hT) | hW) | hC
    · obtain ⟨k, v, hv, hEq⟩ := Set.mem_iUnion.mp hB
      obtain ⟨_, s, t, _, _, hz_eq, _⟩ := hCol_iso_B _ hth k v hv hEq.symm
      have h1 : p 0 = s := by simpa [parabSheetF] using congrArg (fun z : Euc4 => z 1) hz_eq
      have h2 : p 1 = s ^ 2 - 1 := by simpa [parabSheetF] using congrArg (fun z : Euc4 => z 2) hz_eq
      rw [← h1] at h2; linarith [hp.2.1]
    · obtain ⟨t, u, hu, hEq⟩ := Set.mem_iUnion.mp hT
      obtain ⟨_, t', s, _, _, hz_eq, _⟩ := hCol_iso_T _ hth t u hu hEq.symm
      have h1 : p 0 = s := by simpa [parabSheetG] using congrArg (fun z : Euc4 => z 1) hz_eq
      have h2 : p 1 = 1 - s ^ 2 := by simpa [parabSheetG] using congrArg (fun z : Euc4 => z 2) hz_eq
      rw [← h1] at h2; linarith [hp.2.2]
    · obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hW
      exact Set.disjoint_left.mp (hW1_disj a) ha ⟨_, hth, rfl⟩
    · obtain ⟨c_i, hc_i⟩ := Set.mem_iUnion.mp hC
      exact Set.disjoint_left.mp (hC1_disj c_i) hc_i ⟨_, hth, rfl⟩
  -- Run `v6attack_resmooth_tubed_whitney_band_margin_shell_c0` (`03D1B`)!
  obtain ⟨W_raw, τ, hRaw_shell, hτ_lo, hτ_hi, hlam_ε, hlam_ρ, hRaw_tr, hRaw_P, hRaw_curv,
      hRaw_band, hRaw_outer, hRaw_c0⟩ :=
    v6attack_resmooth_tubed_whitney_band_margin_shell_c0 hr hc hL hcL hη_lip hK_full hρ10 hρ11
      (hΦ_sm.mono hth1_sub) (hΦ_inj.mono hth1_sub) (fun z hz => hΦ_bij z (hth1_sub hz))
      hΦ1_disj hΦ1_shell hf_cont hf_bdry hf_disj hf_shell hδcor0 hQ_cl hQ_col_clear
      hsurfAll_sm hPbad_fin hKc_cpt hcurveAll_sm
  have hRaw_cor := hCor_close W_raw.wCore hRaw_c0
  -- Stage 4: Build `CleanWhitneyState` via `v6attack_build_clean_state_of_raw_4d` (`03D2B2A`)!
  obtain ⟨r_top_C, K_disj, L_keep, N_ext, tag, extSurf, extDom, r_aff, C, hrtopC_le, hKdisj_cl,
      hKfull_sub, hPbad_sub, hLkeep_cl, hLkeep_tr, hInt_off_L, hBdry_sub_L, hCext_sub_L,
      hFarc_sub_L, hGarc_sub_L, hext_sm, hext_cpt, hCΨ, hCimg, hRecover⟩ :=
    v6attack_build_clean_state_of_raw_4d hK_full hρ10 hρ11 (hΦ_sm.mono hth1_sub)
      (fun z hz => hΦ_bij z (hth1_sub hz)) hφG_cd hφG_inv hδ0 hρ1_le_8δ hφF_ball hφG_ball
      k_self hB_sm hB_bdy_K hΦ_sheetF hCol_iso_B t_self hT_sm hT_bdy_K D_G hT_self_eq
      hΦ_sheetG hG_strip_clean hCol_iso_T W_prev hW1_disj hKext_cpt (fun c_i => (hcext_sm c_i).continuous)
      hC1_disj hPbad_fin hPbad_B_dp hPbad_B_cross hPbad_T_dp hPbad_T_cross hPbad_BT
      hPbad_W_dp hPbad_W_cross hPbad_WB hPbad_WT hPbad_only
      W_raw hτ_lo hτ_hi hlam_ε hlam_ρ
      (fun k p hp v hv => by
        have h := hRaw_tr (eS.symm (Sum.inl k)) p hp v hv
        simpa [surfAll] using h)
      (fun t p hp u hu => by
        have h := hRaw_tr (eS.symm (Sum.inr (Sum.inl t))) p hp u hu
        simpa [surfAll] using h)
      (fun a p hp q hq => hsurfW_tr a W_raw.wCore p (fun b u hu => by
        have h := hRaw_tr (eS.symm (Sum.inr (Sum.inr ⟨a, b⟩))) p hp u hu
        simpa [surfAll] using h) q hq)
      hRaw_P
      (fun c_i p hp s hs => by
        have h := hRaw_curv (eC.symm (Sum.inl c_i)) p hp s (by simpa [K_c] using hs)
        simpa [curveAll] using h)
      (fun p hp s hs => by
        have h := hRaw_curv (eC.symm (Sum.inr (Sum.inl ()))) p hp (WithLp.toLp 2 ![s]) (by simpa [K_c] using hs)
        have hΦ := hΦ_sheetF s 0 hs (by simp [hδ0.le])
        rw [hΦ]; simpa [curveAll] using h)
      (fun p hp s hs => by
        have h := hRaw_curv (eC.symm (Sum.inr (Sum.inr (Sum.inl ())))) p hp (WithLp.toLp 2 ![s]) (by simpa [K_c] using hs)
        have hΦ := hΦ_sheetG 0 s hs (by simp [hδ0.le])
        rw [hΦ]; simpa [curveAll] using h)
      (fun a p hp q hqb => by
        obtain ⟨t, ht, htsin⟩ := v6_sin_surj_Icc hqb.1
        rcases hqb.2 with hqlo | hqhi
        · have h := hRaw_curv (eC.symm (Sum.inr (Sum.inr (Sum.inr (a, false))))) p hp
            (WithLp.toLp 2 ![t]) (by simpa [K_c] using ht)
          have hq_eq : (WithLp.toLp 2 ![Real.sin t, Real.sin t ^ 2 - 1] : Euc 2) = q := by
            ext i; fin_cases i
            · exact htsin
            · change Real.sin t ^ 2 - 1 = q 1; rw [htsin, hqlo]
          simpa [curveAll, hq_eq] using h
        · have h := hRaw_curv (eC.symm (Sum.inr (Sum.inr (Sum.inr (a, true))))) p hp
            (WithLp.toLp 2 ![t]) (by simpa [K_c] using ht)
          have hq_eq : (WithLp.toLp 2 ![Real.sin t, 1 - Real.sin t ^ 2] : Euc 2) = q := by
            ext i; fin_cases i
            · exact htsin
            · change 1 - Real.sin t ^ 2 = q 1; rw [htsin, hqhi]
          simpa [curveAll, hq_eq] using h)
      (fun k p hpb hnin hm => hRaw_band p hpb hnin (Or.inl (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨k, hm⟩)))))
      (fun t p hpb hnin hm => hRaw_band p hpb hnin (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨t, hm⟩)))))
      (fun a p hpb hnin hm => hRaw_band p hpb hnin (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨a, hm⟩))))
      (fun c_i p hpb hnin hm => hRaw_band p hpb hnin (Or.inr (Set.mem_iUnion.mpr ⟨c_i, hm⟩)))
      hRaw_outer
  -- Stage 5: Corridor-preserving triple-point elimination (`03D2B1`)!
  obtain ⟨r_W', r_top', S', _, hS'img, hS'clean, hS'germ, hS'Lo, hS'Hi⟩ :=
    v6attack_eliminate_triple_points_corridor_4d hKdisj_cl hext_sm hext_cpt C hLkeep_cl hLkeep_tr
      hAlo_cpt hAlo_sub hAlo_down hAhi_cpt hAhi_sub hAhi_up hKbB_cl hKMB_cl
      (fun p hp => by
        have := hRaw_cor.1 p hp
        unfold FramedWhitneyDiscOnCollar4D.wCore at this
        rwa [hCΨ])
      (fun p hp => by
        have := hRaw_cor.2 p hp
        unfold FramedWhitneyDiscOnCollar4D.wCore at this
        rwa [hCΨ])
  -- Stage 6: Weaken `K_disj` → `K_full`, rebase & shrink collar (`03D2B1`)!
  have hS'small : HasControlDiameter r η_r2W S'.img_sub := by
    rw [hS'img, hCimg]
    exact v6attack_hasControlDiameter_of_shell_lip hc hL hcL hη_lip hRaw_shell
  let S'_weak := S'.weakenObstacle hKfull_sub
  obtain ⟨ρ', W', hρ'0, hρ'lt, hΦ'_inj, hΦ'_sm, hΦ'_bij, hCol_sub, hW'Ψ, hW'core, hW'img, hF_eq, hG_eq⟩ :=
    v6attack_rebase_and_shrink_collar_4d S'_weak hK_full hS'small hρ10 (hΦ_inj.mono hth1_sub)
  let W_out : FramedWhitneyDiscOnCollar4D r η_r2W K_full ρ' S'.Ψ_W := W'
  have hW'coreS : W_out.wCore = fun p : Euc 2 => S'.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) := hW'core
  have hW'core_eq : ∀ p, W_out.wCore p = S'.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) := fun p =>
    congrFun hW'coreS p
  have hS'int_off_L : ∀ p ∈ parabLensInt2D, W_out.wCore p ∉ L_keep := fun p hp hL => by
    have hev := hS'germ p (parabLensInt2D_subset_parabLens2D hp) (Or.inr (by rwa [← hW'core_eq p]))
    have heq := hev.self_of_nhds
    change S'.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) = C.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) at heq
    rw [hW'core_eq p, heq, hCΨ] at hL
    exact hInt_off_L p hp hL
  have hS'disj_K : ∀ p ∈ parabLens2D, W_out.wCore p ∉ K_disj := fun p hp => by
    rw [hW'core_eq p]; exact S'.disj_K p hp
  have hS'int_off_Pbad : ∀ p ∈ parabLensInt2D, W_out.wCore p ∉ P_bad := fun p hp hP => by
    by_cases hb : W_out.wCore p ∈ Φ_col '' parabLensBdry4D
    · exact hS'int_off_L p hp (hBdry_sub_L hb)
    · exact hS'disj_K p (parabLensInt2D_subset_parabLens2D hp) (hPbad_sub ⟨hP, hb⟩)
  -- Recover all clean outputs!
  refine ⟨ρ', S'.Ψ_W, W_out, hρ'0, hρ'lt, hΦ'_inj, hΦ'_sm, hΦ'_bij,
    hCol_sub.trans (Set.image_mono hth1_sub),
    fun y hy => hRaw_shell y (by rw [← hCimg, ← hS'img]; exact hW'img hy),
    hF_eq, hG_eq, ?_, hS'int_off_Pbad, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- 1. Zero-slope vertical corridor (`hDisc_open_slope_off_capBdy`):
  · intro p_q hpq hMB τ hτ
    have hpq_lens : p_q ∈ parabLens2D := parabLensInt2D_subset_parabLens2D hpq
    have hpq_Alo : p_q ∈ A_lo := by
      have hmem : p_q ∈ A_lo ∪ A_hi := by rw [hUnion]; exact hpq_lens
      rcases hmem with h1 | h2
      · exact h1
      · exact absurd (by rwa [← hW'core_eq p_q]) (hS'Hi p_q h2)
    let q := parabGuidingArcDiffeo (p_q 0) (p_q 1) 0 (WithLp.toLp 2 ![(0 : ℝ), τ])
    have hq_eq : q = WithLp.toLp 2 ![p_q 0, (p_q 0 ^ 2 - 1) + τ * (p_q 1 - (p_q 0 ^ 2 - 1))] := by
      ext i; fin_cases i <;> simp [q, parabGuidingArcDiffeo]
    have hL_nn : 0 ≤ p_q 1 - (p_q 0 ^ 2 - 1) := by linarith [hpq.2.1]
    have hq_lens : q ∈ parabLens2D := by
      rw [hq_eq]
      refine ⟨by simpa using hpq_lens.1, ?_, ?_⟩
      · change p_q 0 ^ 2 - 1 ≤ (p_q 0 ^ 2 - 1) + τ * (p_q 1 - (p_q 0 ^ 2 - 1)); nlinarith [hτ.1]
      · change (p_q 0 ^ 2 - 1) + τ * (p_q 1 - (p_q 0 ^ 2 - 1)) ≤ 1 - p_q 0 ^ 2; nlinarith [hτ.2, hpq_lens.2.2]
    have hq0 : q 0 = p_q 0 := by rw [hq_eq]; rfl
    have hq1 : q 1 ≤ p_q 1 := by
      rw [hq_eq]; change (p_q 0 ^ 2 - 1) + τ * (p_q 1 - (p_q 0 ^ 2 - 1)) ≤ p_q 1; nlinarith [hτ.2]
    rw [hW'core_eq q]
    exact hS'Lo q (hAlo_down p_q hpq_Alo q hq_lens hq0 hq1)
  -- 2. Avoid `curve_ext`, self extended F-arc, self extended G-arc:
  · intro c_i p hp s hs hEq
    exact hS'int_off_L p hp (hCext_sub_L c_i ⟨s, hs, hEq.symm⟩)
  · intro p hp s hs hEq
    exact hS'int_off_L p hp (hEq ▸ hFarc_sub_L s hs)
  · intro p hp s hs hEq
    exact hS'int_off_L p hp (hEq ▸ hGarc_sub_L s hs)
  -- 3. Finite `B_surf` hits:
  · intro k
    have hfinU : (⋃ j : Fin N_ext, {pv : Euc 2 × Euc 2 | pv.1 ∈ parabLens2D ∧ pv.2 ∈ extDom j ∧
        S'.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), pv.1 0, pv.1 1, 0]) = extSurf j pv.2}).Finite :=
      Set.finite_iUnion fun j => S'.ext_fin j
    refine hfinU.subset fun pv hpv => ?_
    have hnotK := hS'disj_K pv.1 (parabLensInt2D_subset_parabLens2D hpv.1)
    have hnotL := hS'int_off_L pv.1 hpv.1
    obtain ⟨j, _, hv_dom, hsurf_eq⟩ := (hRecover (W_out.wCore pv.1) hnotK hnotL).1 k pv.2 hpv.2.1 hpv.2.2
    refine Set.mem_iUnion.mpr ⟨j, parabLensInt2D_subset_parabLens2D hpv.1, hv_dom, ?_⟩
    rw [← hW'core_eq pv.1, hsurf_eq]; exact hpv.2.2
  -- 4. Transverse + no-dp `B_surf` hits:
  · intro k p hp v hv hEq
    have hp_l := parabLensInt2D_subset_parabLens2D hp
    obtain ⟨j, _, hv_dom, hsurf_eq⟩ :=
      (hRecover (W_out.wCore p) (hS'disj_K p hp_l) (hS'int_off_L p hp)).1 k v hv hEq
    refine ⟨?_, ?_⟩
    · have htr := S'.ext_tr j p hp_l v hv_dom
      rw [hsurf_eq] at htr; rwa [hW'coreS]
    · intro p' hp' hne hEq'
      exact S'.external_hit_unique_whitney_branch hS'clean p hp_l j v hv_dom
        (by rw [← hW'core_eq p, hsurf_eq]; exact hEq) p' hp' hne
        (by rw [← hW'core_eq p', ← hW'core_eq p]; exact hEq')
  -- 5. Finite `T_surf` hits:
  · intro t
    have hfinU : (⋃ j : Fin N_ext, {pu : Euc 2 × Euc 2 | pu.1 ∈ parabLens2D ∧ pu.2 ∈ extDom j ∧
        S'.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), pu.1 0, pu.1 1, 0]) = extSurf j pu.2}).Finite :=
      Set.finite_iUnion fun j => S'.ext_fin j
    refine hfinU.subset fun pu hpu => ?_
    have hnotK := hS'disj_K pu.1 (parabLensInt2D_subset_parabLens2D hpu.1)
    have hnotL := hS'int_off_L pu.1 hpu.1
    obtain ⟨j, _, hu_dom, hsurf_eq⟩ := (hRecover (W_out.wCore pu.1) hnotK hnotL).2.1 t pu.2 hpu.2.1 hpu.2.2
    refine Set.mem_iUnion.mpr ⟨j, parabLensInt2D_subset_parabLens2D hpu.1, hu_dom, ?_⟩
    rw [← hW'core_eq pu.1, hsurf_eq]; exact hpu.2.2
  -- 6. Transverse + no-dp `T_surf` hits:
  · intro t p hp u hu hEq
    have hp_l := parabLensInt2D_subset_parabLens2D hp
    obtain ⟨j, _, hu_dom, hsurf_eq⟩ :=
      (hRecover (W_out.wCore p) (hS'disj_K p hp_l) (hS'int_off_L p hp)).2.1 t u hu hEq
    refine ⟨?_, ?_⟩
    · have htr := S'.ext_tr j p hp_l u hu_dom
      rw [hsurf_eq] at htr; rwa [hW'coreS]
    · intro p' hp' hne hEq'
      exact S'.external_hit_unique_whitney_branch hS'clean p hp_l j u hu_dom
        (by rw [← hW'core_eq p, hsurf_eq]; exact hEq) p' hp' hne
        (by rw [← hW'core_eq p', ← hW'core_eq p]; exact hEq')
  -- 7. Finite `W_prev` cross hits:
  · intro a
    let patchMap (j : Fin N_ext) (pu : Euc 2 × Euc 2) : Euc 2 × Euc 2 :=
      match tag j with
      | Sum.inr (Sum.inr (_, q₀)) => (pu.1, q₀ + r_aff j • pu.2)
      | _ => pu
    have hfinU : (⋃ j : Fin N_ext, patchMap j ''
        {pu : Euc 2 × Euc 2 | pu.1 ∈ parabLens2D ∧ pu.2 ∈ extDom j ∧
          S'.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), pu.1 0, pu.1 1, 0]) = extSurf j pu.2}).Finite :=
      Set.finite_iUnion fun j => (S'.ext_fin j).image (patchMap j)
    refine hfinU.subset fun pq hpq => ?_
    have hp_int : pq.1 ∈ parabLensInt2D := by
      by_contra hni
      have hpb : pq.1 ∈ parabLensBdry2D := by
        refine ⟨hpq.1.1, ?_⟩
        by_contra hnor; push Not at hnor
        have hs1 : |pq.1 0| < 1 := lt_of_le_of_ne hpq.1.1 fun heq1 => by
          have hsq : pq.1 0 ^ 2 = 1 := by rw [← sq_abs, heq1]; norm_num
          exact hnor.1 (by linarith [hpq.1.2.1, hpq.1.2.2])
        exact hni ⟨hs1, lt_of_le_of_ne hpq.1.2.1 (Ne.symm hnor.1), lt_of_le_of_ne hpq.1.2.2 hnor.2⟩
      have h4 : (WithLp.toLp 2 ![(0 : ℝ), pq.1 0, pq.1 1, 0] : Euc4) ∈ parabLensBdry4D := ⟨rfl, rfl, hpb.1, hpb.2⟩
      have hbd : W_out.wCore pq.1 = Φ_col (WithLp.toLp 2 ![(0 : ℝ), pq.1 0, pq.1 1, 0]) := by
        rw [hW'core_eq pq.1, S'.eq_top _ (Metric.self_subset_thickening S'.rtop_pos _ h4),
          topTwistDiffeo_fixes_parabLensBdry4D _ h4]
      exact Set.disjoint_left.mp (hW1_disj a) ⟨pq.2, hpq.2.1, hpq.2.2.symm.trans hbd⟩
        ⟨_, Metric.self_subset_thickening hρ10 _ h4, rfl⟩
    obtain ⟨j, q₀, u, hu_dom, htj, _, _, hq_eq, hev⟩ :=
      (hRecover (W_out.wCore pq.1) (hS'disj_K pq.1 hpq.1) (hS'int_off_L pq.1 hp_int)).2.2 a pq.2 hpq.2.1 hpq.2.2
    refine Set.mem_iUnion.mpr ⟨j, (pq.1, u), ⟨hpq.1, hu_dom, ?_⟩, ?_⟩
    · rw [← hW'core_eq pq.1, hev.self_of_nhds]; dsimp only; rw [← hq_eq]; exact hpq.2.2
    · simp only [patchMap, htj]; exact Prod.ext rfl hq_eq.symm
  -- 8. Interior + transverse + no-dp `W_prev` cross hits:
  · intro a p hp q hq hEq
    have hp_int : p ∈ parabLensInt2D := by
      by_contra hni
      have hpb : p ∈ parabLensBdry2D := by
        refine ⟨hp.1, ?_⟩
        by_contra hnor; push Not at hnor
        have hs1 : |p 0| < 1 := lt_of_le_of_ne hp.1 fun heq1 => by
          have hsq : p 0 ^ 2 = 1 := by rw [← sq_abs, heq1]; norm_num
          exact hnor.1 (by linarith [hp.2.1, hp.2.2])
        exact hni ⟨hs1, lt_of_le_of_ne hp.2.1 (Ne.symm hnor.1), lt_of_le_of_ne hp.2.2 hnor.2⟩
      have h4 : (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) ∈ parabLensBdry4D := ⟨rfl, rfl, hpb.1, hpb.2⟩
      have hbd : W_out.wCore p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) := by
        rw [hW'core_eq p, S'.eq_top _ (Metric.self_subset_thickening S'.rtop_pos _ h4),
          topTwistDiffeo_fixes_parabLensBdry4D _ h4]
      exact Set.disjoint_left.mp (hW1_disj a) ⟨q, hq, hEq.symm.trans hbd⟩
        ⟨_, Metric.self_subset_thickening hρ10 _ h4, rfl⟩
    obtain ⟨j, q₀, u, hu_dom, _, hq_int, hra0, hq_eq, hev⟩ :=
      (hRecover (W_out.wCore p) (hS'disj_K p hp) (hS'int_off_L p hp_int)).2.2 a q hq hEq
    refine ⟨hp_int, hq_int, ?_, ?_⟩
    · let aff : Euc 2 → Euc 2 := fun v => q₀ + r_aff j • v
      have hfd : HasFDerivAt aff (r_aff j • ContinuousLinearMap.id ℝ (Euc 2)) u :=
        ((hasFDerivAt_id (𝕜 := ℝ) u).const_smul (r_aff j)).const_add q₀
      have hbij : Function.Bijective (fderiv ℝ aff u) := by
        rw [hfd.fderiv]
        exact ⟨fun v₁ v₂ h => smul_right_injective (Euc 2) hra0.ne' (by simpa using h),
          fun w => ⟨(r_aff j)⁻¹ • w, by
            simp only [smul_apply, ContinuousLinearMap.id_apply, smul_smul,
              mul_inv_cancel₀ hra0.ne', one_smul]⟩⟩
      obtain ⟨U_a, hUa_open, hUa_sub, hWa_sm⟩ := v6_wCore_contMDiffOn_open (W_prev a)
      have htr_j : IsManifoldTransverseAt 4 W_out.wCore (extSurf j) p u := by
        rw [hW'coreS]; exact S'.ext_tr j p hp u hu_dom
      exact stage3_transverse_transfer_right (h := aff) hq_eq.symm hfd.differentiableAt hbij
        (hWa_sm.contMDiffAt (hUa_open.mem_nhds (hUa_sub hq))) hev htr_j
    · intro p' hp' hne hEq'
      exact S'.external_hit_unique_whitney_branch hS'clean p hp j u hu_dom
        (by rw [← hW'core_eq p, hev.self_of_nhds]; dsimp only; rw [← hq_eq]; exact hEq) p' hp' hne
        (by rw [← hW'core_eq p', ← hW'core_eq p]; exact hEq')

end SingleStepCleanRebase

#print axioms v6attack_single_step_clean_rebase_4d

end Poincare4DModern.Core
