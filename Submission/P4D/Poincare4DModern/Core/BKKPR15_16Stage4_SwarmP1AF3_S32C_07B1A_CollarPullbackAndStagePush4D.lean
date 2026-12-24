import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub32Asm_03_Pass2AGAClose4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S32C_06B2_WingCollarAnd1DSardClear4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub3.2` Step C — Module S32C_07B1A: Collar `K_MB` Isolation, Smooth Local Pullback & Single-Stage Vertical-Corridor Push-Out
(`BKKPR15_16Stage4_SwarmP1AF3_S32C_07B1A_CollarPullbackAndStagePush4D`)

Provides the three core geometric building blocks for the one-pass simultaneous Stage-2 `GB`
vertical-corridor closer (`S32C_07B1B` & `S32C_07B2`), depending ONLY on already-compiled `.olean`s:

1. **`s32c_collar_isolate_KMB`**:
   Shrinks `ρ_c` to `ρ_MB ∈ (0, min (ρ_c / 2) (min (δ_strip / 2) (1 / 16)))` so that
   `Φ_col '' Metric.thickening ρ_MB parabLensBdry4D` meets `v6StepDKMB Qv M_B` ONLY on
   `parabSheetF '' {|s| ≤ 1 + δ_strip ∧ |t| ≤ δ_strip}`, certifying both:
   - `Φ_col (0, p 0, p 1, 0) ∉ v6StepDKMB Qv M_B` on `parabLensInt2D` near the boundary (`hQ_col_clear`), AND
   - `W.wCore p ∉ v6StepDKMB Qv M_B` on the entire outer collar `parabLensInt2D \ lensInnerMap W.ε '' ball (1 - W.ε^2 / 8)`.
2. **`s32c_local_transverse_pullback`**:
   Inverse-function-theorem extraction of local `C^∞` pullback coordinates `(a, b)` on `Metric.ball 0 r_dom`
   at any smooth transverse intersection `f p₀ = Ψ (euc2ProdToEuc4 (x₀, 0))`, ready for
   `BdyV2_06A.bdyV2_transverse_pullback_corridor_cap_sq`.
3. **`s32c_single_stage_pushout_and_corridor_caps`**:
   Given ONE `SmoothModelSurfaceStage4D` inside an open `V_stage ⊆ U_shell \ K_MB`, a smooth `K_bB`-free
   transverse disc `f_sh` avoiding the outer base rim guard and all 1D puncture seam circles, and the
   Stage-2 `HasCorData` vertical-corridor cap bundles (`BdyV2_06A.bdyV2_stage2_GB_all_corridor_data_str`),
   constructs a single globally continuous push-out `P_st : C(M, M)` (acting as `id` outside `V_stage`
   and mapping `V_stage` into `V_stage \ (K_keep ∪ K_bB ∪ K_MB)`) together with a finite list of
   vertical-corridor square caps `(p_sq, r_sq, G_sq)` clearing 100% of `st.toThickened.thickening`
   outside `⋃ k, r2bOpenSq (p_sq k) (r_sq k)`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop SwarmV5Geom
open scoped Manifold ContDiff InnerProductSpace Classical

/-! ## Section 1: Collar `K_MB` Isolation & Outer-Collar `collarTwistMap` Clearance -/

section CollarIsolateKMB

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

set_option maxHeartbeats 600000 in
/-- **Collar `K_MB` Isolation (`s32c_collar_isolate_KMB`)**:
From the Step-B clean strip hypotheses `(φ_F, δ_strip, hΦ_sheetF, hF_strip_clean, hG_arc_off_B)`
and local finiteness `hMB_lf`, produces `ρ_MB ∈ (0, min (ρ_c / 2) (min (δ_strip / 2) (1 / 16)))`
isolating `Φ_col '' thickening ρ_MB parabLensBdry4D ∩ v6StepDKMB Qv M_B` strictly to `parabSheetF`,
and proving BOTH `hQ_col_clear` AND outer-collar `W.wCore p ∉ v6StepDKMB Qv M_B`! -/
theorem s32c_collar_isolate_KMB
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (M_B : ∀ k : Qv.Q.S.κ,
      SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)))
    (hMB_lf : LocallyFinite fun k : Qv.Q.S.κ => Set.range (M_B k).disc.framing)
    (capBIdx : Qv.Q.S.κ) {ρ_c : ℝ} (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    {Φ_col : Euc4 → M}
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (φ_F : Euc 2 ≃ₜ Euc 2) {δ_strip : ℝ} (hδs0 : 0 < δ_strip) (hδs_lt : δ_strip < ρ_c / 4)
    (hΦ_sheetF : ∀ s t : ℝ, |s| ≤ 1 + δ_strip → |t| ≤ δ_strip →
      Φ_col (parabSheetF (WithLp.toLp 2 ![s, t])) =
        discCoreMap4D (M_B capBIdx).disc (φ_F (WithLp.toLp 2 ![s, t])))
    (hF_strip_clean : ∀ k (v : ClosedD2), ∀ s t : ℝ, |s| ≤ 1 + δ_strip → |t| ≤ δ_strip →
      (M_B k).disc.core v = Φ_col (parabSheetF (WithLp.toLp 2 ![s, t])) →
        k = capBIdx ∧ v.1 = φ_F (WithLp.toLp 2 ![s, t]))
    (hG_arc_off_B : ∀ k (v : ClosedD2), ∀ s : ℝ, |s| < 1 →
      (M_B k).disc.core v ≠ Φ_col (parabSheetG (WithLp.toLp 2 ![0, s]))) :
    ∃ ρ_MB : ℝ, 0 < ρ_MB ∧ ρ_MB ≤ ρ_c / 2 ∧ ρ_MB < δ_strip / 2 ∧ ρ_MB < 1 / 16 ∧
      (∀ z ∈ Metric.thickening ρ_MB parabLensBdry4D,
        Φ_col z ∈ v6StepDKMB Qv M_B →
        ∃ s t : ℝ, |s| ≤ 1 + δ_strip ∧ |t| ≤ δ_strip ∧ z = parabSheetF (WithLp.toLp 2 ![s, t])) ∧
      (∀ p ∈ parabLensInt2D,
        (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) ∈ Metric.thickening ρ_MB parabLensBdry4D →
        Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) ∉ v6StepDKMB Qv M_B) ∧
      (∀ {η_r2W : ControlRadius} {K_full : Set M}
        (W : FramedWhitneyDiscOnCollar4D r η_r2W K_full ρ_MB Φ_col) (p : Euc 2),
        p ∈ parabLensInt2D →
        p ∉ lensInnerMap W.ε '' Metric.ball (0 : Euc 2) (1 - W.ε ^ 2 / 8) →
        collarTwistMap W.m W.lam_box (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) ∈
          Metric.thickening ρ_MB parabLensBdry4D →
        W.wCore p ∉ v6StepDKMB Qv M_B) := by
  classical
  have hcth_sub : Metric.cthickening (ρ_c / 2) parabLensBdry4D ⊆ Metric.thickening ρ_c parabLensBdry4D :=
    Metric.cthickening_subset_thickening' hρc0 (half_lt_self hρc0) parabLensBdry4D
  let K_bd4 : Set M := Φ_col '' Metric.cthickening (ρ_c / 2) parabLensBdry4D
  have hKbd4_cpt : IsCompact K_bd4 :=
    isCompact_parabLensBdry4D.cthickening.image_of_continuousOn (hΦ_sm.continuousOn.mono hcth_sub)
  have hMB_core_lf : LocallyFinite fun k : Qv.Q.S.κ => Set.range (M_B k).disc.core :=
    hMB_lf.subset fun k => (M_B k).disc.range_core_subset
  have hFin_MB : {k : Qv.Q.S.κ | (Set.range (M_B k).disc.core ∩ K_bd4).Nonempty}.Finite :=
    hMB_core_lf.finite_nonempty_inter_compact hKbd4_cpt
  -- Any `z ∈ parabLensBdry4D` hitting `(M_B k).disc.core v` must satisfy `k = capBIdx` and `v.1 = φ_F (z 1, 0)`!
  have hBdry_hit : ∀ z ∈ parabLensBdry4D, ∀ k (v : ClosedD2),
      (M_B k).disc.core v = Φ_col z →
        k = capBIdx ∧ v.1 = φ_F (WithLp.toLp 2 ![z 1, (0 : ℝ)]) ∧ |z 1| ≤ 1 := by
    intro z hz k v hEq
    rcases hz with ⟨hz0, hz3, hz1, hlow | hhi⟩
    · have hz_eq : z = parabSheetF (WithLp.toLp 2 ![z 1, (0 : ℝ)]) := by
        ext i; fin_cases i <;> simp [parabSheetF, hz0, hz3, hlow]
      rw [hz_eq] at hEq
      have hcl := hF_strip_clean k v (z 1) 0 (by linarith) (by simp [hδs0.le]) hEq
      exact ⟨hcl.1, hcl.2, hz1⟩
    · by_cases hlt1 : |z 1| < 1
      · exfalso
        have hz_eq : z = parabSheetG (WithLp.toLp 2 ![(0 : ℝ), z 1]) := by
          ext i; fin_cases i <;> simp [parabSheetG, hz0, hz3, hhi]
        rw [hz_eq] at hEq
        exact hG_arc_off_B k v (z 1) hlt1 hEq
      · have habs1 : |z 1| = 1 := le_antisymm hz1 (not_lt.mp hlt1)
        have hsq1 : z 1 ^ 2 = 1 := by rw [← sq_abs, habs1]; norm_num
        have hz_eq : z = parabSheetF (WithLp.toLp 2 ![z 1, (0 : ℝ)]) := by
          ext i; fin_cases i <;> simp [parabSheetF, hz0, hz3, hhi, hsq1]
        rw [hz_eq] at hEq
        have hcl := hF_strip_clean k v (z 1) 0 (by linarith) (by simp [hδs0.le]) hEq
        exact ⟨hcl.1, hcl.2, hz1⟩
  -- Compact bad piece `K_bad_MB` disjoint from `Φ_col '' parabLensBdry4D`:
  let U_strip : Set (Euc 2) := {p : Euc 2 | |p 0| < 1 + δ_strip ∧ |p 1| < δ_strip}
  have hUstrip_open : IsOpen U_strip :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const)
  let V_strip : Set (Euc 2) := φ_F '' U_strip
  have hVstrip_open : IsOpen V_strip := φ_F.isOpenMap _ hUstrip_open
  let S_rest : Set ClosedD2 := {v : ClosedD2 | v.1 ∉ V_strip}
  have hSrest_cpt : IsCompact S_rest := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
    exact isCompact_univ.of_isClosed_subset
      (hVstrip_open.isClosed_compl.preimage continuous_subtype_val) (Set.subset_univ _)
  let K_rest_self : Set M := (M_B capBIdx).disc.core '' S_rest
  have hKrest_cl : IsClosed K_rest_self :=
    (hSrest_cpt.image (M_B capBIdx).disc.core.continuous).isClosed
  let F_other : Finset Qv.Q.S.κ := hFin_MB.toFinset.erase capBIdx
  let K_other : Set M := ⋃ k ∈ F_other, Set.range (M_B k).disc.core
  have hKother_cl : IsClosed K_other :=
    isClosed_biUnion_finset fun k _ => (isCompact_range (M_B k).disc.core.continuous).isClosed
  let K_bad_MB : Set M := K_rest_self ∪ K_other
  have hKbad_cl : IsClosed K_bad_MB := hKrest_cl.union hKother_cl
  have hBdry_sub_open : parabLensBdry4D ⊆
      Metric.thickening (ρ_c / 2) parabLensBdry4D ∩ Φ_col ⁻¹' K_bad_MBᶜ := by
    intro z hz
    refine ⟨Metric.self_subset_thickening (half_pos hρc0) parabLensBdry4D hz, ?_⟩
    rintro (⟨v, hv_rest, hEq⟩ | hOt)
    · obtain ⟨_, hv_eq, hz1⟩ := hBdry_hit z hz capBIdx v hEq
      apply hv_rest
      refine ⟨WithLp.toLp 2 ![z 1, (0 : ℝ)], ⟨?_, ?_⟩, hv_eq.symm⟩
      · change |z 1| < 1 + δ_strip; linarith
      · change |(0 : ℝ)| < δ_strip; simpa using hδs0
    · rcases Set.mem_iUnion₂.mp hOt with ⟨k, hkF, v, hEq⟩
      obtain ⟨hk_eq, _, _⟩ := hBdry_hit z hz k v hEq
      exact (Finset.mem_erase.mp hkF).1 hk_eq
  obtain ⟨δ_iso, hδiso0, hδiso_sub⟩ := isCompact_parabLensBdry4D.exists_thickening_subset_open
    ((hΦ_sm.continuousOn.mono (Metric.thickening_subset_cthickening (ρ_c / 2) parabLensBdry4D |>.trans hcth_sub)).isOpen_inter_preimage
      Metric.isOpen_thickening hKbad_cl.isOpen_compl) hBdry_sub_open
  let ρ_MB : ℝ := min (min (ρ_c / 2) (δ_iso / 2)) (min (δ_strip / 4) (1 / 32 : ℝ))
  have hρMB0 : 0 < ρ_MB := lt_min (lt_min (half_pos hρc0) (half_pos hδiso0)) (lt_min (by positivity) (by norm_num))
  have hρMB_rc : ρ_MB ≤ ρ_c / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hρMB_iso : ρ_MB < δ_iso := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hδiso0)
  have hρMB_ds : ρ_MB < δ_strip / 2 := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have hρMB_16 : ρ_MB < 1 / 16 := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by norm_num)
  -- Isolation property:
  have hIso : ∀ z ∈ Metric.thickening ρ_MB parabLensBdry4D, Φ_col z ∈ v6StepDKMB Qv M_B →
      ∃ s t : ℝ, |s| ≤ 1 + δ_strip ∧ |t| ≤ δ_strip ∧ z = parabSheetF (WithLp.toLp 2 ![s, t]) := by
    intro z hz hMB
    rcases Set.mem_iUnion.mp hMB with ⟨k, v, hEq⟩
    have hz_th_iso : z ∈ Metric.thickening δ_iso parabLensBdry4D :=
      Metric.thickening_mono hρMB_iso.le _ hz
    have hnotBad : Φ_col z ∉ K_bad_MB := (hδiso_sub hz_th_iso).2
    have hz_cth : z ∈ Metric.cthickening (ρ_c / 2) parabLensBdry4D :=
      Metric.thickening_subset_cthickening (ρ_c / 2) parabLensBdry4D
        (Metric.thickening_mono hρMB_rc _ hz)
    have hk_fin : k ∈ hFin_MB.toFinset :=
      hFin_MB.mem_toFinset.mpr ⟨Φ_col z, ⟨v, hEq⟩, z, hz_cth, rfl⟩
    have hk_eq : k = capBIdx := by
      by_contra hne
      exact hnotBad (Or.inr (Set.mem_iUnion₂.mpr ⟨k, Finset.mem_erase.mpr ⟨hne, hk_fin⟩, v, hEq⟩))
    subst hk_eq
    have hv_in : v.1 ∈ V_strip := by
      by_contra hnot
      exact hnotBad (Or.inl ⟨v, hnot, hEq⟩)
    rcases hv_in with ⟨q, ⟨hq0, hq1⟩, hvq⟩
    have hq_eq : q = WithLp.toLp 2 ![q 0, q 1] := by ext i; fin_cases i <;> rfl
    have hΦ_eq : Φ_col (parabSheetF (WithLp.toLp 2 ![q 0, q 1])) = Φ_col z := by
      rw [hΦ_sheetF (q 0) (q 1) hq0.le hq1.le, ← hq_eq, hvq, discCoreMap4D_eq_core]
      exact hEq
    -- Show `parabSheetF (q 0, q 1) ∈ thickening ρ_c parabLensBdry4D`:
    have hsh_th : parabSheetF (WithLp.toLp 2 ![q 0, q 1]) ∈ Metric.thickening ρ_c parabLensBdry4D := by
      let s' : ℝ := max (-1 : ℝ) (min 1 (q 0))
      have hs'1 : |s'| ≤ 1 := abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
      have hss' : |q 0 - s'| ≤ δ_strip := by
        have hq0b := abs_le.mp hq0.le
        dsimp only [s']
        by_cases h1 : q 0 ≤ -1
        · rw [min_eq_right (by linarith), max_eq_left h1, abs_of_nonpos (by linarith)]; linarith
        · by_cases h2 : 1 ≤ q 0
          · rw [min_eq_left h2, max_eq_right (by norm_num), abs_of_nonneg (by linarith)]; linarith
          · push Not at h1 h2
            rw [min_eq_right h2.le, max_eq_right h1.le, sub_self, abs_zero]; exact hδs0.le
      have hsum : |q 0 + s'| ≤ 2 + δ_strip := by
        have := abs_add_le (q 0) s'
        linarith [hq0.le, hs'1]
      have hsq_diff : |q 0 ^ 2 - s' ^ 2| ≤ (2 + δ_strip) * δ_strip := by
        have hfac : q 0 ^ 2 - s' ^ 2 = (q 0 + s') * (q 0 - s') := by ring
        rw [hfac, abs_mul]
        exact mul_le_mul hsum hss' (abs_nonneg _) (by linarith)
      let qb : Euc4 := WithLp.toLp 2 ![(0 : ℝ), s', s' ^ 2 - 1, (0 : ℝ)]
      have hqb_mem : qb ∈ parabLensBdry4D := ⟨rfl, rfl, hs'1, Or.inl rfl⟩
      refine Metric.mem_thickening_iff.mpr ⟨qb, hqb_mem, ?_⟩
      rw [dist_eq_norm]
      have hnsq : ‖parabSheetF (WithLp.toLp 2 ![q 0, q 1]) - qb‖ ^ 2 =
          (q 0 - s') ^ 2 + (q 0 ^ 2 - s' ^ 2) ^ 2 + (q 1) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        simp only [PiLp.sub_apply, parabSheetF, qb, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons, sub_self, norm_zero, Real.norm_eq_abs, sq_abs, sub_zero]
        ring
      have hd16 : δ_strip < 1 / 16 := by linarith
      have hlt : ‖parabSheetF (WithLp.toLp 2 ![q 0, q 1]) - qb‖ ^ 2 < ρ_c ^ 2 := by
        rw [hnsq]
        have h1 : (q 0 - s') ^ 2 ≤ δ_strip ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (q 0 - s')]
        have h2 : (q 1) ^ 2 ≤ δ_strip ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (q 1), hq1.le]
        have h3 : (q 0 ^ 2 - s' ^ 2) ^ 2 ≤ ((2 + δ_strip) * δ_strip) ^ 2 := by
          rw [← sq_abs]; nlinarith [abs_nonneg (q 0 ^ 2 - s' ^ 2)]
        have h3' : (q 0 ^ 2 - s' ^ 2) ^ 2 ≤ 5 * δ_strip ^ 2 := by
          have : (2 + δ_strip) ^ 2 ≤ 5 := by nlinarith [hd16, hδs0]
          have : ((2 + δ_strip) * δ_strip) ^ 2 = (2 + δ_strip) ^ 2 * δ_strip ^ 2 := by ring
          nlinarith [sq_nonneg δ_strip]
        have h4 : 4 * δ_strip < ρ_c := by linarith
        nlinarith [sq_pos_of_pos hδs0, h4, h1, h2, h3']
      nlinarith [norm_nonneg (parabSheetF (WithLp.toLp 2 ![q 0, q 1]) - qb)]
    have hz_th_rc : z ∈ Metric.thickening ρ_c parabLensBdry4D := hcth_sub hz_cth
    have hz_eq := hΦ_inj hsh_th hz_th_rc hΦ_eq
    exact ⟨q 0, q 1, hq0.le, hq1.le, hz_eq.symm⟩
  -- Consequence 1: `hQ_col_clear` for `p ∈ parabLensInt2D`:
  have hInt_clear : ∀ p ∈ parabLensInt2D,
      (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) ∈ Metric.thickening ρ_MB parabLensBdry4D →
      Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) ∉ v6StepDKMB Qv M_B := by
    intro p hpInt hth hMB
    obtain ⟨s, t, _, _, hEq⟩ := hIso _ hth hMB
    have h1 : p 0 = s := by simpa [parabSheetF] using congrArg (fun z : Euc4 => z 1) hEq
    have h2 : p 1 = s ^ 2 - 1 := by simpa [parabSheetF] using congrArg (fun z : Euc4 => z 2) hEq
    have hlt : p 0 ^ 2 - 1 < p 1 := hpInt.2.1
    rw [h1, h2] at hlt; linarith
  -- Consequence 2: outer collar `W.wCore p ∉ v6StepDKMB Qv M_B`:
  have hOuter_clear : ∀ {η_r2W : ControlRadius} {K_full : Set M}
      (W : FramedWhitneyDiscOnCollar4D r η_r2W K_full ρ_MB Φ_col) (p : Euc 2),
      p ∈ parabLensInt2D →
      p ∉ lensInnerMap W.ε '' Metric.ball (0 : Euc 2) (1 - W.ε ^ 2 / 8) →
      collarTwistMap W.m W.lam_box (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) ∈
        Metric.thickening ρ_MB parabLensBdry4D →
      W.wCore p ∉ v6StepDKMB Qv M_B := by
    intro η_r2W K_full W p hpInt hpOut hct_th hMB
    have hpL : p ∈ parabLens2D := parabLensInt2D_subset_parabLens2D hpInt
    have hce : W.wCore p = Φ_col (collarTwistMap W.m W.lam_box (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) :=
      W.core_outer_eq_collarTwist p hpL hpOut
    rw [hce] at hMB
    obtain ⟨s, t, hs_le, _, hEq⟩ := hIso _ hct_th hMB
    by_cases hcase : p 1 ≤ 0 ∨ (1 / 4 : ℝ) ≤ |p 0|
    · have hct_id : collarTwistMap W.m W.lam_box (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) =
          WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] := by
        rcases hcase with hp1 | hp0
        · unfold collarTwistMap; simp only [show ¬(0 < (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) 2) from by simpa using not_lt.mpr hp1, ↓reduceIte]
        · exact collarTwistMap_eq_self_of_abs_ge W.m W.hlam_pos.ne' (by simpa using hp0)
      rw [hct_id] at hEq
      have h1 : p 0 = s := by simpa [parabSheetF] using congrArg (fun z : Euc4 => z 1) hEq
      have h2 : p 1 = s ^ 2 - 1 := by simpa [parabSheetF] using congrArg (fun z : Euc4 => z 2) hEq
      have hlt : p 0 ^ 2 - 1 < p 1 := hpInt.2.1
      rw [h1, h2] at hlt; linarith
    · push Not at hcase
      have hε_lt8 : W.ε < 1 / 8 := lt_of_le_of_lt (W.hε_le.trans (min_le_right _ _)) (by norm_num)
      have hε_le : W.ε ≤ ρ_MB / 64 := W.hε_le.trans (min_le_left _ _)
      have hpOut1 : p ∉ lensInnerMap W.ε '' Metric.ball (0 : Euc 2) (1 - W.ε ^ 2) := fun hm =>
        hpOut (Set.image_mono (Metric.ball_subset_ball (by nlinarith [W.hε_pos])) hm)
      obtain ⟨qb, hqb, hdist_qb⟩ := lensInnerMap_compl_close_bdry W.hε_pos hε_lt8 hpL hpOut1
      have h15ε : 15 * W.ε < 1 / 16 := by linarith
      have hqb0_diff : |p 0 - qb 0| ≤ 15 * W.ε :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p - qb) 0).trans (dist_eq_norm p qb ▸ hdist_qb)
      have hqb1_diff : |p 1 - qb 1| ≤ 15 * W.ε :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p - qb) 1).trans (dist_eq_norm p qb ▸ hdist_qb)
      have hqb0_lt : |qb 0| < 5 / 16 := by
        have := abs_sub_abs_le_abs_sub (qb 0) (p 0)
        rw [abs_sub_comm] at this; linarith [hcase.2]
      have hqb1_gt : -1 / 16 < qb 1 := by linarith [(abs_le.mp hqb1_diff).2, hcase.1]
      have hqb_hi : qb 1 = 1 - qb 0 ^ 2 := by
        rcases hqb.2 with hlo | hhi
        · exfalso
          have hsq : qb 0 ^ 2 < (5 / 16 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (qb 0)]
          linarith
        · exact hhi
      have hp1_gt : (3 / 4 : ℝ) < p 1 := by
        have hsq : qb 0 ^ 2 < (5 / 16 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (qb 0)]
        linarith [(abs_le.mp hqb1_diff).1, hqb_hi]
      have hct_dist := v6attack_collarTwistMap_core_dist_le_all W.m W.hlam_pos hpL
      have hct2_diff : |(collarTwistMap W.m W.lam_box (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) 2 - p 1| ≤
          81 * W.lam_box := by
        have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le
          (collarTwistMap W.m W.lam_box (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) -
            WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) 2).trans
            (dist_eq_norm (collarTwistMap W.m W.lam_box (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
              (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) ▸ hct_dist)
        simpa using this
      have hct2_eq : (collarTwistMap W.m W.lam_box (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) 2 = s ^ 2 - 1 := by
        simpa [parabSheetF] using congrArg (fun z : Euc4 => z 2) hEq
      have hs_sq : s ^ 2 ≤ (1 + 1 / 16 : ℝ) ^ 2 := by
        have hs_lt : |s| ≤ 1 + 1 / 16 := by linarith [hs_le, hδs_lt, hρc1]
        rw [← sq_abs]; nlinarith [abs_nonneg s, hs_lt]
      linarith [(abs_le.mp hct2_diff).1, hct2_eq, W.hlam_lt]
  exact ⟨ρ_MB, hρMB0, hρMB_rc, hρMB_ds, hρMB_16, hIso, hInt_clear, hOuter_clear⟩

end CollarIsolateKMB

/-! ## Section 2: Smooth Local Transverse Pullback `(a, b)` Extraction -/

section LocalTransversePullback

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma s32c_transverse_normal_block_bij
    (L_Ψ : Euc4 ≃L[ℝ] Euc4) (Df : Euc 2 →L[ℝ] Euc4)
    (hspan : LinearMap.range ((L_Ψ : Euc4 →L[ℝ] Euc4).comp
        (euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2)))).toLinearMap ⊔
      LinearMap.range Df.toLinearMap = ⊤) :
    Function.Bijective (euc4SndCLM.comp ((L_Ψ.symm : Euc4 →L[ℝ] Euc4).comp Df)) := by
  let L_b : Euc 2 →L[ℝ] Euc 2 := euc4SndCLM.comp ((L_Ψ.symm : Euc4 →L[ℝ] Euc4).comp Df)
  suffices hinj : Function.Injective L_b.toLinearMap by
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let A : Submodule ℝ Euc4 := LinearMap.range ((L_Ψ : Euc4 →L[ℝ] Euc4).comp
    (euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2)))).toLinearMap
  let B : Submodule ℝ Euc4 := LinearMap.range Df.toLinearMap
  have hfin4 : Module.finrank ℝ Euc4 = 4 := by simp [Euc4]
  have hfin2 : Module.finrank ℝ (Euc 2) = 2 := by simp
  have hA_le : Module.finrank ℝ A ≤ 2 :=
    (LinearMap.finrank_range_le _).trans_eq hfin2
  have hB_le : Module.finrank ℝ B ≤ 2 :=
    (LinearMap.finrank_range_le _).trans_eq hfin2
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq A B
  rw [hspan, finrank_top, hfin4] at hsum
  have hinf0 : Module.finrank ℝ (A ⊓ B : Submodule ℝ Euc4) = 0 := by omega
  have hB2 : Module.finrank ℝ B = 2 := by omega
  have hDf_inj : Function.Injective Df.toLinearMap := by
    have hker := LinearMap.finrank_range_add_finrank_ker Df.toLinearMap
    rw [hfin2] at hker
    have hk0 : Module.finrank ℝ (LinearMap.ker Df.toLinearMap) = 0 := by
      change Module.finrank ℝ B + Module.finrank ℝ (LinearMap.ker Df.toLinearMap) = 2 at hker
      omega
    exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hk0)
  have hAB_bot : A ⊓ B = ⊥ := Submodule.finrank_eq_zero.mp hinf0
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro w hw
  have hLb0 : euc4SndCLM (L_Ψ.symm (Df w)) = 0 := hw
  let u : Euc 2 := euc4FstCLM (L_Ψ.symm (Df w))
  have hrecon : L_Ψ.symm (Df w) = euc2ProdToEuc4 (u, 0) := by
    have h1 := euc2ProdToEuc4_euc4ToEuc2Prod (L_Ψ.symm (Df w))
    rw [← h1]; congr 1; exact Prod.ext rfl hLb0
  have hDf_eq : Df w = L_Ψ (euc2ProdToEuc4 (u, 0)) := by rw [← hrecon, L_Ψ.apply_symm_apply]
  have hmem_bot : Df w ∈ (⊥ : Submodule ℝ Euc4) := hAB_bot ▸ ⟨⟨u, hDf_eq.symm⟩, ⟨w, rfl⟩⟩
  exact hDf_inj (by change Df w = Df 0; rw [show Df w = 0 from hmem_bot, map_zero])

/-- **Smooth Local Transverse Pullback (`s32c_local_transverse_pullback`)**:
At any transverse intersection `f p₀ = Ψ (euc2ProdToEuc4 (x₀, 0))`, extracts local `C^∞` pullback
coordinates `(a, b)` on `Metric.ball 0 r_dom` with `a 0 = x₀`, `b 0 = 0`, `ContDiffAt ℝ ∞ b 0`,
`Function.Bijective (fderiv ℝ b 0)`, and `f (p₀ + h) = Ψ (euc2ProdToEuc4 (a h, b h))`, ready
for `BdyV2_06A.bdyV2_transverse_pullback_corridor_cap_sq`! -/
theorem s32c_local_transverse_pullback
    {Ψ : Euc4 → M} {U_Ψ : Set Euc4}
    (hUΨ_open : IsOpen U_Ψ) {x₀ : Euc 2}
    (hz₀_mem : euc2ProdToEuc4 (x₀, 0) ∈ U_Ψ)
    (hΨ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ U_Ψ)
    (hΨ_bij : Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ (euc2ProdToEuc4 (x₀, 0))) ∘ Ψ)
      (euc2ProdToEuc4 (x₀, 0))))
    {f : Euc 2 → M} {U_f : Set (Euc 2)}
    (hUf_open : IsOpen U_f) {p₀ : Euc 2} (hp₀_mem : p₀ ∈ U_f)
    (hf_cd : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f U_f)
    (hhit : f p₀ = Ψ (euc2ProdToEuc4 (x₀, 0)))
    (htr : IsManifoldTransverseAt 4 (fun u : Euc 2 => Ψ (euc2ProdToEuc4 (u, 0))) f x₀ p₀) :
    ∃ (r_dom : ℝ) (a b : Euc 2 → Euc 2),
      0 < r_dom ∧
      ContinuousOn a (Metric.ball (0 : Euc 2) r_dom) ∧ a 0 = x₀ ∧
      ContinuousOn b (Metric.ball (0 : Euc 2) r_dom) ∧ b 0 = 0 ∧
      ContDiffAt ℝ ∞ b 0 ∧ Function.Bijective (fderiv ℝ b 0) ∧
      ∀ h ∈ Metric.ball (0 : Euc 2) r_dom,
        p₀ + h ∈ U_f ∧ euc2ProdToEuc4 (a h, b h) ∈ U_Ψ ∧
        f (p₀ + h) = Ψ (euc2ProdToEuc4 (a h, b h)) := by
  let z₀ : Euc4 := euc2ProdToEuc4 (x₀, 0)
  let e := chartAt Euc4 (Ψ z₀)
  have hΨz₀_src : Ψ z₀ ∈ e.source := mem_chart_source Euc4 (Ψ z₀)
  have he_on : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e e.source :=
    contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (Ψ z₀))
  have hfΨ_cd : ContDiffAt ℝ ∞ (e ∘ Ψ) z₀ := contMDiffAt_iff_contDiffAt.mp
    ((he_on.contMDiffAt (e.open_source.mem_nhds hΨz₀_src)).comp z₀ (hΨ_cd.contMDiffAt (hUΨ_open.mem_nhds hz₀_mem)))
  have hff_cd : ContDiffAt ℝ ∞ (e ∘ f) p₀ := contMDiffAt_iff_contDiffAt.mp
    ((he_on.contMDiffAt (e.open_source.mem_nhds (hhit.symm ▸ hΨz₀_src))).comp p₀
      (hf_cd.contMDiffAt (hUf_open.mem_nhds hp₀_mem)))
  let L_Ψ : Euc4 ≃L[ℝ] Euc4 :=
    (LinearEquiv.ofBijective (fderiv ℝ (e ∘ Ψ) z₀).toLinearMap hΨ_bij).toContinuousLinearEquiv
  have hLΨ_st : HasStrictFDerivAt (e ∘ Ψ) (L_Ψ : Euc4 →L[ℝ] Euc4) z₀ := by
    have : (L_Ψ : Euc4 →L[ℝ] Euc4) = fderiv ℝ (e ∘ Ψ) z₀ := by ext v; rfl
    rw [this]; exact hfΨ_cd.hasStrictFDerivAt_fderiv (by simp)
  let ph := hfΨ_cd.toOpenPartialHomeomorph (e ∘ Ψ) hLΨ_st.hasFDerivAt (by simp)
  have hz₀_ph : z₀ ∈ ph.source := hfΨ_cd.mem_toOpenPartialHomeomorph_source hLΨ_st.hasFDerivAt (by simp)
  let τ : Euc 2 → Euc4 := fun h => ph.symm (e (f (p₀ + h)))
  let a : Euc 2 → Euc 2 := fun h => (euc4ToEuc2Prod (τ h)).1
  let b : Euc 2 → Euc 2 := fun h => (euc4ToEuc2Prod (τ h)).2
  have hτ0 : τ 0 = z₀ := by
    dsimp only [τ]; rw [add_zero, hhit]; exact ph.left_inv hz₀_ph
  have ha0 : a 0 = x₀ := by dsimp only [a]; rw [hτ0]; exact congrArg Prod.fst (euc4ToEuc2Prod_euc2ProdToEuc4 (x₀, 0))
  have hb0 : b 0 = 0 := by dsimp only [b]; rw [hτ0]; exact congrArg Prod.snd (euc4ToEuc2Prod_euc2ProdToEuc4 (x₀, 0))
  have hph_symm_cd : ContDiffAt ℝ ∞ ph.symm (e (f p₀)) := by
    rw [hhit]; exact hfΨ_cd.to_localInverse hLΨ_st.hasFDerivAt (by simp)
  have hshift_cd : ContDiffAt ℝ ∞ (fun h : Euc 2 => (e ∘ f) (p₀ + h)) 0 :=
    ContDiffAt.comp (g := e ∘ f) (f := fun h => p₀ + h) (0 : Euc 2) (by simpa using hff_cd)
      (contDiff_const.add contDiff_id).contDiffAt
  have hτ_cd : ContDiffAt ℝ ∞ τ 0 :=
    ContDiffAt.comp (g := ph.symm) (f := fun h => e (f (p₀ + h))) (0 : Euc 2)
      (by simpa [add_zero] using hph_symm_cd) hshift_cd
  have hb_cd : ContDiffAt ℝ ∞ b 0 := euc4SndCLM.contDiff.contDiffAt.comp 0 hτ_cd
  have hinv_fd : HasFDerivAt ph.symm (L_Ψ.symm : Euc4 →L[ℝ] Euc4) (e (f p₀)) := by
    have hdiff_inv : DifferentiableAt ℝ ph.symm (e (Ψ z₀)) :=
      (hhit.symm ▸ hph_symm_cd).differentiableAt (by simp)
    have hev : (ph.symm ∘ e ∘ Ψ) =ᶠ[𝓝 z₀] id := by
      filter_upwards [ph.open_source.mem_nhds hz₀_ph] with z hz
      exact ph.left_inv hz
    have hcomp_id : (fderiv ℝ ph.symm (e (Ψ z₀))).comp (L_Ψ : Euc4 →L[ℝ] Euc4) =
        ContinuousLinearMap.id ℝ Euc4 := by
      have hc := (hdiff_inv.hasFDerivAt.comp z₀ hLΨ_st.hasFDerivAt).fderiv
      rw [hev.fderiv_eq, fderiv_id] at hc
      exact hc.symm
    have hfd_eq : fderiv ℝ ph.symm (e (Ψ z₀)) = (L_Ψ.symm : Euc4 →L[ℝ] Euc4) :=
      ContinuousLinearMap.ext fun v => by
        have h1 := congrArg (fun M : Euc4 →L[ℝ] Euc4 => M (L_Ψ.symm v)) hcomp_id
        simpa [ContinuousLinearMap.comp_apply] using h1
    rw [hhit, ← hfd_eq]
    exact hdiff_inv.hasFDerivAt
  have hτ_fd : fderiv ℝ τ 0 = (L_Ψ.symm : Euc4 →L[ℝ] Euc4).comp (fderiv ℝ (e ∘ f) p₀) := by
    have hadd_fd : HasFDerivAt (fun h : Euc 2 => p₀ + h) (ContinuousLinearMap.id ℝ (Euc 2)) 0 :=
      (hasFDerivAt_const p₀ (0 : Euc 2)).add (hasFDerivAt_id (0 : Euc 2)) |>.congr_fderiv (zero_add _)
    have hef_fd : HasFDerivAt (e ∘ f) (fderiv ℝ (e ∘ f) p₀) (p₀ + 0) := by
      rw [add_zero]; exact (hff_cd.differentiableAt (by simp)).hasFDerivAt
    have hinv_fd' : HasFDerivAt ph.symm (L_Ψ.symm : Euc4 →L[ℝ] Euc4) ((e ∘ f) (p₀ + 0)) := by
      simpa [add_zero] using hinv_fd
    exact (hinv_fd'.comp (0 : Euc 2) (hef_fd.comp (0 : Euc 2) hadd_fd)).fderiv.trans
      (by simp [ContinuousLinearMap.comp_id])
  have hb_fd : fderiv ℝ b 0 = euc4SndCLM.comp ((L_Ψ.symm : Euc4 →L[ℝ] Euc4).comp (fderiv ℝ (e ∘ f) p₀)) := by
    have hcomp := (euc4SndCLM.hasFDerivAt.comp (0 : Euc 2) (hτ_cd.differentiableAt (by simp)).hasFDerivAt).fderiv
    rw [hτ_fd] at hcomp; exact hcomp
  have hb_bij : Function.Bijective (fderiv ℝ b 0) := by
    rw [hb_fd]
    have hspan_raw := htr hhit.symm
    have hcore_fd : fderiv ℝ (e ∘ fun u : Euc 2 => Ψ (euc2ProdToEuc4 (u, 0))) x₀ =
        (L_Ψ : Euc4 →L[ℝ] Euc4).comp
          (euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))) := by
      have h1 : HasFDerivAt (fun u : Euc 2 => euc2ProdToEuc4 (u, 0))
          (euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))) x₀ :=
        euc2ProdToEuc4CLM.hasFDerivAt.comp x₀ ((hasFDerivAt_id x₀).prodMk (hasFDerivAt_const (0 : Euc 2) x₀))
      exact (hLΨ_st.hasFDerivAt.comp x₀ h1).fderiv
    have hspan : LinearMap.range ((L_Ψ : Euc4 →L[ℝ] Euc4).comp
        (euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2)))).toLinearMap ⊔
        LinearMap.range (fderiv ℝ (e ∘ f) p₀).toLinearMap = ⊤ := by
      rw [← hcore_fd]; exact hspan_raw
    exact s32c_transverse_normal_block_bij L_Ψ (fderiv ℝ (e ∘ f) p₀) hspan
  -- Open neighborhood of `0` where `p₀ + h ∈ U_f`, `f (p₀ + h) ∈ e.source`, `e (f (p₀ + h)) ∈ ph.target`, `τ h ∈ U_Ψ ∩ Ψ ⁻¹' e.source`:
  let W_z : Set Euc4 := U_Ψ ∩ ph.source ∩ Ψ ⁻¹' e.source
  have hWz_open : IsOpen W_z := by
    have hEq : W_z = (U_Ψ ∩ ph.source) ∩ (U_Ψ ∩ Ψ ⁻¹' e.source) := by
      ext z; simp only [W_z, mem_inter_iff]; tauto
    rw [hEq]
    exact (hUΨ_open.inter ph.open_source).inter (hΨ_cd.continuousOn.isOpen_inter_preimage hUΨ_open e.open_source)
  have hWz_0 : z₀ ∈ W_z := ⟨⟨hz₀_mem, hz₀_ph⟩, hΨz₀_src⟩
  let W_y : Set Euc4 := ph.target ∩ ph.symm ⁻¹' W_z
  have hWy_open : IsOpen W_y := ph.continuousOn_symm.isOpen_inter_preimage ph.open_target hWz_open
  have hWy_0 : e (f p₀) ∈ W_y := by
    rw [hhit]
    refine ⟨ph.map_source hz₀_ph, ?_⟩
    change ph.symm (ph z₀) ∈ W_z
    rwa [ph.left_inv hz₀_ph]
  let W_m : Set M := e.source ∩ e ⁻¹' W_y
  have hWm_open : IsOpen W_m := e.continuousOn.isOpen_inter_preimage e.open_source hWy_open
  have hWm_0 : f p₀ ∈ W_m := ⟨hhit.symm ▸ hΨz₀_src, hWy_0⟩
  let W_h : Set (Euc 2) := (fun h : Euc 2 => p₀ + h) ⁻¹' (U_f ∩ f ⁻¹' W_m)
  have hWh_open : IsOpen W_h :=
    (hf_cd.continuousOn.isOpen_inter_preimage hUf_open hWm_open).preimage (continuous_const.add continuous_id)
  have hWh_0 : (0 : Euc 2) ∈ W_h := by simpa [W_h] using ⟨hp₀_mem, hWm_0⟩
  obtain ⟨r_dom, hrdom0, hrdom_sub⟩ := Metric.isOpen_iff.mp hWh_open 0 hWh_0
  have hτ_cont : ContinuousOn τ (Metric.ball (0 : Euc 2) r_dom) := by
    have hf_sh : ContinuousOn (fun h : Euc 2 => f (p₀ + h)) (Metric.ball (0 : Euc 2) r_dom) :=
      hf_cd.continuousOn.comp (continuous_const.add continuous_id).continuousOn fun h hh => (hrdom_sub hh).1
    have hef_sh : ContinuousOn (fun h : Euc 2 => e (f (p₀ + h))) (Metric.ball (0 : Euc 2) r_dom) :=
      e.continuousOn.comp hf_sh fun h hh => (hrdom_sub hh).2.1
    exact ph.continuousOn_symm.comp hef_sh fun h hh => (hrdom_sub hh).2.2.1
  refine ⟨r_dom, a, b, hrdom0,
    euc4FstCLM.continuous.comp_continuousOn hτ_cont, ha0,
    euc4SndCLM.continuous.comp_continuousOn hτ_cont, hb0, hb_cd, hb_bij, fun h hh => ?_⟩
  have hWh := hrdom_sub hh
  have hτ_eq : euc2ProdToEuc4 (a h, b h) = τ h := euc2ProdToEuc4_euc4ToEuc2Prod (τ h)
  rw [hτ_eq]
  refine ⟨hWh.1, hWh.2.2.2.1.1, ?_⟩
  have he_eq : e (Ψ (τ h)) = e (f (p₀ + h)) := by
    have h1 := ph.right_inv hWh.2.2.1
    simpa [τ, ph, ContDiffAt.toOpenPartialHomeomorph_coe] using h1
  exact (e.injOn hWh.2.2.2.2 hWh.2.1 he_eq).symm

end LocalTransversePullback

/-! ## Section 3: Single-Stage Simultaneous Push-Out & Vertical-Corridor Square Caps -/

section SingleStagePushoutAndCorridorCaps

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma s32c_euc2Prod_dist_u (u₁ u₂ v : Euc 2) :
    dist (euc2ProdToEuc4 (u₁, v)) (euc2ProdToEuc4 (u₂, v)) = dist u₁ u₂ := by
  rw [dist_eq_norm, dist_eq_norm]
  have hsub : euc2ProdToEuc4 (u₁, v) - euc2ProdToEuc4 (u₂, v) = euc2ProdToEuc4 (u₁ - u₂, 0) := by
    ext i; fin_cases i <;> simp [euc2ProdToEuc4]
  rw [hsub]
  have hsq : ‖euc2ProdToEuc4 (u₁ - u₂, 0)‖ ^ 2 = ‖u₁ - u₂‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
    simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg (euc2ProdToEuc4 (u₁ - u₂, 0)), norm_nonneg (u₁ - u₂)]

private lemma s32c_euc2Prod_dist_v (u v₁ v₂ : Euc 2) :
    dist (euc2ProdToEuc4 (u, v₁)) (euc2ProdToEuc4 (u, v₂)) = dist v₁ v₂ := by
  rw [dist_eq_norm, dist_eq_norm]
  have hsub : euc2ProdToEuc4 (u, v₁) - euc2ProdToEuc4 (u, v₂) = euc2ProdToEuc4 (0, v₁ - v₂) := by
    ext i; fin_cases i <;> simp [euc2ProdToEuc4]
  rw [hsub]
  have hsq : ‖euc2ProdToEuc4 (0, v₁ - v₂)‖ ^ 2 = ‖v₁ - v₂‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
    simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg (euc2ProdToEuc4 (0, v₁ - v₂)), norm_nonneg (v₁ - v₂)]

private lemma s32c_radial_proj_unit_closedBall (v : Euc 2) (r : ℝ) (hr : 0 ≤ r) (hv : ‖v‖ ≤ 1 + r) :
    ∃ v0 : Euc 2, v0 ∈ ClosedD2 ∧ dist v v0 ≤ r := by
  by_cases h1 : ‖v‖ ≤ 1
  · exact ⟨v, mem_closedBall_zero_iff.mpr h1, by simpa using hr⟩
  · push Not at h1
    have hpos : 0 < ‖v‖ := by linarith
    let v0 : Euc 2 := ‖v‖⁻¹ • v
    refine ⟨v0, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']), ?_⟩
    rw [dist_eq_norm, show v - v0 = (1 - ‖v‖⁻¹) • v by dsimp only [v0]; module, norm_smul,
      Real.norm_of_nonneg (by rw [sub_nonneg]; exact inv_le_one_of_one_le₀ h1.le),
      sub_mul, one_mul, inv_mul_cancel₀ hpos.ne']
    linarith

set_option maxHeartbeats 1600000 in
/-- **Single-Stage Simultaneous Push-Out & Vertical-Corridor Square Caps
(`s32c_single_stage_pushout_and_corridor_caps`)**:
Given ONE `st : SmoothModelSurfaceStage4D b` inside an open `V_stage ⊆ U_shell \ K_MB`, a smooth
`K_bB`-free disc `f_sh` on `U_f ⊇ parabLens2D` avoiding `K_keep ∪ K_bB`, the outer base rim guard
`B_guard ×ˢ ClosedD2`, and all 1D puncture seam circles, transverse to `st`'s base & torus cores,
an upper radius bound `r_ceil` on the finite core hit set `P_hit_st`, and the `HasCorData` vertical-
corridor cap bundles for `st`'s open base points & torus points:
produces ONE globally continuous push-out `P_st : C(M, M)` (acting as `id` outside `V_stage`,
mapping `V_stage` into `V_stage \ (K_keep ∪ K_bB ∪ K_MB)`) AND a finite family of vertical-corridor
square caps `(p_sq, r_sq, G_sq)` clearing 100% of `st.toThickened.thickening` outside the open
squares `⋃ k, r2bOpenSq (p_sq k) (r_sq k)`! -/
theorem s32c_single_stage_pushout_and_corridor_caps
    {K' : Set M} {b : FramedDiskBoundary M K'} (st : SmoothModelSurfaceStage4D b)
    {K_keep K_bad_cap K_bB K_MB U_shell V_stage : Set M}
    (hKkeep_cl : IsClosed K_keep) (hKbB_cl : IsClosed K_bB) (hKMB_cl : IsClosed K_MB)
    (hUsh_open : IsOpen U_shell) (hVst_open : IsOpen V_stage)
    (hVst_sub_U : V_stage ⊆ U_shell)
    (hVst_disj_MB : Disjoint V_stage K_MB)
    (hSt_sub_V : st.toThickened.thickening ⊆ V_stage)
    (hBdry_sub_keep : Set.range b.map ⊆ K_keep)
    (hOpen_disj : Disjoint (st.toThickened.thickening \ Set.range b.map) (K_keep ∪ K_bB))
    (hVst_bad : V_stage ∩ K_bad_cap ⊆ K_keep ∪ st.toThickened.thickening)
    {η_rim : ℝ} (hηr0 : 0 < η_rim) (hηr_le : η_rim ≤ 1 / 4)
    {f_sh : Euc 2 → M} {U_f : Set (Euc 2)}
    (hUf_open : IsOpen U_f) (hLens_Uf : parabLens2D ⊆ U_f)
    (hf_cd : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f_sh U_f)
    (hf_disj : Disjoint (f_sh '' parabLens2D) (K_keep ∪ K_bB))
    (hf_bdry_miss : Disjoint (f_sh '' parabLensBdry2D) st.toThickened.thickening)
    (hf_miss_guard : Disjoint (f_sh '' parabLens2D)
      (st.baseMap '' (euc2ProdToEuc4 '' ({u : Euc 2 | 1 - η_rim ≤ ‖u‖ ∧ ‖u‖ ≤ 1} ×ˢ ClosedD2))))
    (hf_miss_seam : ∀ (j₂ : Fin st.toThickened.genus) (p : Euc 2) (u : Euc 2),
      p ∈ parabLens2D → ‖u - punctureCenter st.toThickened.genus j₂‖ = punctureRadius st.toThickened.genus →
      f_sh p ≠ st.baseMap (euc2ProdToEuc4 (u, 0)))
    (hf_base_tr : ∀ p ∈ parabLens2D, ∀ u : Euc 2,
      ‖u‖ ≤ 1 - η_rim / 2 → (∀ j₂ : Fin st.toThickened.genus, punctureRadius st.toThickened.genus ≤ ‖u - punctureCenter st.toThickened.genus j₂‖) →
      f_sh p = st.baseMap (euc2ProdToEuc4 (u, 0)) →
      IsManifoldTransverseAt 4 (fun w : Euc 2 => st.baseMap (euc2ProdToEuc4 (w, 0))) f_sh u p)
    (hf_tor_tr : ∀ (j₂ : Fin st.toThickened.genus), ∀ p ∈ parabLens2D, ∀ θ φ : BoundaryS1,
      (θ, φ) ∈ torusPunctured2D →
      f_sh p = st.torusMap j₂ (torusThickMap θ.1 φ.1 0) →
      IsManifoldTransverseAt 4
        (fun w : Euc 2 => st.torusMap j₂ (r2bTorusLocalMap θ φ (euc2ProdToEuc4 (w, 0)))) f_sh 0 p)
    (r_ceil : Euc 2 → ℝ)
    (hrceil_pos : ∀ p ∈ parabLensInt2D, 0 < r_ceil p)
    (hrceil_int : ∀ p ∈ parabLensInt2D, r2bClosedSq p (r_ceil p) ⊆ parabLensInt2D)
    (hBaseCor : ∀ u₀ : Euc 2, ‖u₀‖ < 1 →
      (∀ j₂ : Fin st.toThickened.genus,
        punctureRadius st.toThickened.genus < ‖u₀ - punctureCenter st.toThickened.genus j₂‖) →
      ∃ r_max > 0, ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_max →
        ∃ (H_all : C(unitInterval × BoundaryS1, M)) (D_outer : C(ClosedD2, M)) (θ₀ δ_arc : ℝ),
          0 < δ_arc ∧
          (∀ z : BoundaryS1, H_all (0, z) = st.baseMap (euc2ProdToEuc4 (u₀, (1 + r₀) • z.1))) ∧
          (∀ z : BoundaryS1, H_all (1, z) = D_outer (boundaryS1ToD2 z)) ∧
          Disjoint (Set.range H_all ∪ Set.range D_outer) K_bad_cap ∧
          Set.range H_all ∪ Set.range D_outer ⊆ U_shell ∧
          Disjoint (Set.range H_all) K_MB ∧
          Disjoint (Set.range D_outer) K_bB ∧
          (∀ θ : ℝ, |θ - θ₀| ≤ δ_arc → ∀ s : unitInterval, H_all (s, r2bUnitCircle θ) ∉ K_bB))
    (hTorCor : ∀ (j₂ : Fin st.toThickened.genus) (θ₀ φ₀ : BoundaryS1), (θ₀, φ₀) ∈ torusPunctured2D →
      ∃ r_max > 0, ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_max →
        ∃ (H_all : C(unitInterval × BoundaryS1, M)) (D_outer : C(ClosedD2, M)) (θ_c δ_arc : ℝ),
          0 < δ_arc ∧
          (∀ z : BoundaryS1, H_all (0, z) =
            st.torusMap j₂ (torusThickMap θ₀.1 φ₀.1 ((1 + r₀) • z.1))) ∧
          (∀ z : BoundaryS1, H_all (1, z) = D_outer (boundaryS1ToD2 z)) ∧
          Disjoint (Set.range H_all ∪ Set.range D_outer) K_bad_cap ∧
          Set.range H_all ∪ Set.range D_outer ⊆ U_shell ∧
          Disjoint (Set.range H_all) K_MB ∧
          Disjoint (Set.range D_outer) K_bB ∧
          (∀ θ : ℝ, |θ - θ_c| ≤ δ_arc → ∀ s : unitInterval, H_all (s, r2bUnitCircle θ) ∉ K_bB)) :
    let P_hit_st : Set (Euc 2) :=
      {p ∈ parabLens2D |
        (∃ u : Euc 2, ‖u‖ ≤ 1 - η_rim / 2 ∧
          (∀ j₂ : Fin st.toThickened.genus, punctureRadius st.toThickened.genus ≤ ‖u - punctureCenter st.toThickened.genus j₂‖) ∧
          f_sh p = st.baseMap (euc2ProdToEuc4 (u, 0))) ∨
        (∃ (j₂ : Fin st.toThickened.genus) (θ φ : BoundaryS1), (θ, φ) ∈ torusPunctured2D ∧
          f_sh p = st.torusMap j₂ (torusThickMap θ.1 φ.1 0))}
    ∃ (P_st : C(M, M)) (N_sq : ℕ) (p_sq : Fin N_sq → Euc 2) (r_sq : Fin N_sq → ℝ) (G_sq : Fin N_sq → Euc 2 → M),
      (∀ y : M, P_st y = y ∨ (y ∈ V_stage ∧ P_st y ∈ V_stage \ (K_keep ∪ K_bB ∪ K_MB))) ∧
      (∀ k : Fin N_sq, p_sq k ∈ P_hit_st ∧ p_sq k ∈ parabLensInt2D) ∧
      Function.Injective p_sq ∧
      (∀ k : Fin N_sq, 0 < r_sq k ∧ r_sq k ≤ r_ceil (p_sq k)) ∧
      (∀ k : Fin N_sq, f_sh '' r2bClosedSq (p_sq k) (r_sq k) ⊆ V_stage) ∧
      (∀ q ∈ parabLens2D, (∀ k : Fin N_sq, q ∉ r2bOpenSq (p_sq k) (r_sq k)) →
        P_st (f_sh q) ∉ st.toThickened.thickening) ∧
      (∀ k : Fin N_sq,
        ContinuousOn (G_sq k) r2bUnitSq ∧
        (∀ u ∈ r2bUnitSqBdry, G_sq k u = P_st (f_sh (p_sq k + r_sq k • u))) ∧
        Disjoint (G_sq k '' r2bUnitSq) K_bad_cap ∧
        G_sq k '' r2bUnitSq ⊆ U_shell ∧
        (∀ u ∈ r2bUnitSq, G_sq k u ∈ K_MB →
          ∀ v' ∈ Set.Icc (-1 : ℝ) (u 1), G_sq k (WithLp.toLp 2 ![u 0, v']) ∉ K_bB)) := by
  classical
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  let g := st.toThickened.genus
  have hgp : 1 ≤ g := st.genus_pos
  have hf_cont : ContinuousOn f_sh parabLens2D := hf_cd.continuousOn.mono hLens_Uf
  have hf_cpt : IsCompact (f_sh '' parabLens2D) := isCompact_parabLens2D.image_of_continuousOn hf_cont
  -- Base sets `A_full`, `B_guard`, `A`:
  let A_full : Set (Euc 2) :=
    {u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j₂ : Fin g, punctureRadius g ≤ ‖u - punctureCenter g j₂‖}
  let B_guard : Set (Euc 2) := {u : Euc 2 | 1 - η_rim ≤ ‖u‖ ∧ ‖u‖ ≤ 1}
  let A : Set (Euc 2) :=
    {u : Euc 2 | ‖u‖ ≤ 1 - η_rim / 2 ∧ ∀ j₂ : Fin g, punctureRadius g ≤ ‖u - punctureCenter g j₂‖}
  have hAfull_eq : euc2ProdToEuc4 '' (A_full ×ˢ ClosedD2) = handleToEuc4 '' puncturedDiscBase g hgp := by
    ext x; constructor
    · rintro ⟨⟨u, v⟩, ⟨⟨hu1, hup⟩, hv⟩, rfl⟩
      exact ⟨(⟨u, mem_closedBall_zero_iff.mpr hu1⟩, ⟨v, hv⟩), hup, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1.1, p.2.1), ⟨⟨mem_closedBall_zero_iff.mp p.1.2, hp⟩, p.2.2⟩, rfl⟩
  have hAfull_cl : IsClosed A_full := by
    have : A_full = {u : Euc 2 | ‖u‖ ≤ 1} ∩
        ⋂ j₂ : Fin g, {u : Euc 2 | punctureRadius g ≤ ‖u - punctureCenter g j₂‖} := by ext; simp [A_full]
    rw [this]; exact (isClosed_le continuous_norm continuous_const).inter <|
      isClosed_iInter fun _ => isClosed_le continuous_const (continuous_id.sub continuous_const).norm
  have hAfull_cpt : IsCompact A_full :=
    (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset hAfull_cl fun _ h => mem_closedBall_zero_iff.mpr h.1
  have hPB_cpt : IsCompact (handleToEuc4 '' puncturedDiscBase g hgp) := by
    rw [← hAfull_eq]; exact (hAfull_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
  have hA_sub_full : A ⊆ A_full := fun u hu => ⟨by linarith [hu.1], hu.2⟩
  have hRim_guard : A_full \ A ⊆ B_guard := fun u ⟨h1, h2⟩ =>
    ⟨by by_contra hlt; push Not at hlt; exact h2 ⟨by linarith, h1.2⟩, h1.1⟩
  have hA_cl : IsClosed A := by
    have : A = {u : Euc 2 | ‖u‖ ≤ 1 - η_rim / 2} ∩
        ⋂ j₂ : Fin g, {u : Euc 2 | punctureRadius g ≤ ‖u - punctureCenter g j₂‖} := by ext; simp [A]
    rw [this]; exact (isClosed_le continuous_norm continuous_const).inter <|
      isClosed_iInter fun _ => isClosed_le continuous_const (continuous_id.sub continuous_const).norm
  have hA_cpt : IsCompact A := hAfull_cpt.of_isClosed_subset hA_cl hA_sub_full
  have hA_ne : A.Nonempty := by
    refine ⟨WithLp.toLp 2 ![(1 / 2 : ℝ), 0], ?_, fun j₂ => ?_⟩
    · have hsq : ‖(WithLp.toLp 2 ![(1 / 2 : ℝ), 0] : Euc 2)‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
      have hn : ‖(WithLp.toLp 2 ![(1 / 2 : ℝ), 0] : Euc 2)‖ = 1 / 2 := by
        nlinarith [norm_nonneg (WithLp.toLp 2 ![(1 / 2 : ℝ), 0] : Euc 2)]
      linarith
    · by_contra hlt; push Not at hlt
      have hq := punctureBall_norm_lt_quarter hgp j₂ hlt.le
      have hsq : ‖(WithLp.toLp 2 ![(1 / 2 : ℝ), 0] : Euc 2)‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
      nlinarith [norm_nonneg (WithLp.toLp 2 ![(1 / 2 : ℝ), 0] : Euc 2)]
  have hBg_cpt : IsCompact B_guard :=
    (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      fun _ h => mem_closedBall_zero_iff.mpr h.2
  have hBg_sub_Afull : B_guard ⊆ A_full := fun u hu =>
    ⟨hu.2, fun j₂ => by by_contra hlt; push Not at hlt; linarith [punctureBall_norm_lt_quarter hgp j₂ hlt.le, hu.1, hηr_le]⟩
  let K_base : Set M := st.baseMap '' (handleToEuc4 '' puncturedDiscBase g hgp)
  have hKbase_cpt : IsCompact K_base :=
    hPB_cpt.image_of_continuousOn (st.contMDiffOn_baseMap.continuousOn.mono st.base_subset_dom)
  have hKbase_sub_st : K_base ⊆ st.toThickened.thickening := by rw [st.thickening_eq]; exact Set.subset_union_left
  -- Torus core union `K_tor_core` (compact!):
  let mkT : (BoundaryS1 × BoundaryS1) × Euc 2 → Euc4 := fun p => torusThickMap p.1.1.1 p.1.2.1 p.2
  have hmkT_c : Continuous mkT := s32c_torusThickMap_continuous.comp
    ((((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)).comp continuous_fst).prodMk continuous_snd)
  let Qfn : BoundaryS1 × BoundaryS1 → ℝ := fun q => ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2
  have hQfn_c : Continuous Qfn :=
    (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
      (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2)
  have hT2D_cpt : IsCompact torusPunctured2D :=
    isCompact_univ.of_isClosed_subset (isClosed_le continuous_const hQfn_c) (Set.subset_univ _)
  have hT0_cpt : IsCompact (mkT '' (torusPunctured2D ×ˢ ({(0 : Euc 2)} : Set (Euc 2)))) :=
    (hT2D_cpt.prod isCompact_singleton).image hmkT_c
  let K_tor_core : Set M := ⋃ j₂ : Fin g, st.torusMap j₂ '' (mkT '' (torusPunctured2D ×ˢ ({(0 : Euc 2)} : Set (Euc 2))))
  have hKtorCore_cpt : IsCompact K_tor_core :=
    isCompact_iUnion fun j₂ => hT0_cpt.image_of_continuousOn ((st.contMDiffOn_torusMap j₂).continuousOn.mono
      fun _ ⟨⟨q, v⟩, ⟨hq, hv⟩, hEq⟩ => st.torus_subset_dom j₂ ⟨(q, ⟨v, by have hv0 : v = 0 := mem_singleton_iff.mp hv; rw [hv0]; simp⟩), ⟨hq, trivial⟩, hEq⟩)
  -- Step 1: Enumerate finite base core hits `P_hit_base` & finite torus core hits `P_hit_tor j₂`!
  -- First get injectivity collar for `st.baseMap`:
  obtain ⟨r_inj_b, hrinjb0, hrinjb_dom, hrinjb⟩ := r2b_injOn_open_nhds_of_compact
    st.isOpen_baseOpenDom hPB_cpt st.base_subset_dom st.contMDiffOn_baseMap st.bij_fderiv_baseMap st.injOn_base
  -- Every base hit `p ∈ P_hit_base` lies in `parabLensInt2D` and has `u ∈ interior A`!
  let S_base : Set (Euc 2) := {p ∈ parabLens2D | ∃ u ∈ A, f_sh p = st.baseMap (euc2ProdToEuc4 (u, 0))}
  have hSbase_int_u : ∀ p ∈ parabLens2D, ∀ u ∈ A, f_sh p = st.baseMap (euc2ProdToEuc4 (u, 0)) →
      p ∈ parabLensInt2D ∧ ‖u‖ < 1 - η_rim / 2 ∧ ∀ j₂ : Fin g, punctureRadius g < ‖u - punctureCenter g j₂‖ := by
    intro p hpL u hu hfp
    have hpu_int : p ∈ parabLensInt2D := by
      by_cases hbd : p ∈ parabLensBdry2D
      · exfalso
        exact Set.disjoint_left.mp hf_bdry_miss ⟨p, hbd, rfl⟩
          (hfp ▸ hKbase_sub_st ⟨_, hAfull_eq ▸ ⟨(u, 0), ⟨hA_sub_full hu, mem_closedBall_zero_iff.mpr (by simp)⟩, rfl⟩, rfl⟩)
      · refine ⟨lt_of_le_of_ne hpL.1 ?_, lt_of_le_of_ne hpL.2.1 ?_, lt_of_le_of_ne hpL.2.2 ?_⟩
        · intro habs
          have hsq1 : p 0 ^ 2 = 1 := by rw [← sq_abs, habs]; norm_num
          exact hbd ⟨hpL.1, Or.inl (by linarith [hpL.2.1, hpL.2.2, hsq1])⟩
        · intro hlo; exact hbd ⟨hpL.1, Or.inl hlo.symm⟩
        · intro hhi; exact hbd ⟨hpL.1, Or.inr hhi⟩
    have hu_lt : ‖u‖ < 1 - η_rim / 2 := lt_of_le_of_ne hu.1 fun hEq =>
      Set.disjoint_left.mp hf_miss_guard ⟨p, hpL, rfl⟩
        ⟨_, ⟨(u, 0), ⟨⟨by linarith, by linarith⟩, mem_closedBall_zero_iff.mpr (by simp)⟩, rfl⟩, hfp.symm⟩
    have hu_seam : ∀ j₂ : Fin g, punctureRadius g < ‖u - punctureCenter g j₂‖ := fun j₂ =>
      lt_of_le_of_ne (hu.2 j₂) fun hEq => hf_miss_seam j₂ p u hpL hEq.symm hfp
    exact ⟨hpu_int, hu_lt, hu_seam⟩
  have hSbase_fin : S_base.Finite := by
    have hCore_cpt : IsCompact (st.baseMap '' (euc2ProdToEuc4 '' (A ×ˢ ({(0 : Euc 2)} : Set (Euc 2))))) :=
      ((hA_cpt.prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous).image_of_continuousOn
        (st.contMDiffOn_baseMap.continuousOn.mono fun _ ⟨p, hp, hpe⟩ =>
          st.base_subset_dom (hAfull_eq ▸ ⟨p, ⟨hA_sub_full hp.1, by rw [mem_singleton_iff.mp hp.2]; simp⟩, hpe⟩))
    have hSbase_cl : IsClosed S_base := by
      have hEq : S_base = parabLens2D ∩ f_sh ⁻¹' (st.baseMap '' (euc2ProdToEuc4 '' (A ×ˢ ({(0 : Euc 2)} : Set (Euc 2))))) := by
        ext p; simp only [S_base, mem_inter_iff, mem_preimage, mem_image, mem_prod, mem_singleton_iff]
        constructor
        · rintro ⟨hp, u, hu, hfp⟩; exact ⟨hp, _, ⟨(u, 0), ⟨hu, rfl⟩, rfl⟩, hfp.symm⟩
        · rintro ⟨hp, _, ⟨⟨u, v⟩, ⟨hu, rfl⟩, rfl⟩, hfp⟩; exact ⟨hp, u, hu, hfp.symm⟩
      rw [hEq]; exact hf_cont.preimage_isClosed_of_isClosed isCompact_parabLens2D.isClosed hCore_cpt.isClosed
    refine s32c_finite_of_compact_isolated (isCompact_parabLens2D.of_isClosed_subset hSbase_cl fun _ h => h.1) ?_
    intro p ⟨hpL, u, hu, hfp⟩
    have hz0 : euc2ProdToEuc4 (u, 0) ∈ st.baseOpenDom :=
      st.base_subset_dom (hAfull_eq ▸ ⟨(u, 0), ⟨hA_sub_full hu, mem_closedBall_zero_iff.mpr (by simp)⟩, rfl⟩)
    obtain ⟨r_dom, a, b, hrdom0, ha_c, ha0, hb_c, hb0, hb_cd, hb_bij, hfab⟩ :=
      s32c_local_transverse_pullback st.isOpen_baseOpenDom hz0 st.contMDiffOn_baseMap
        (st.bij_fderiv_baseMap _ hz0) hUf_open (hLens_Uf hpL) hf_cd hfp (hf_base_tr p hpL u hu.1 hu.2 hfp)
    -- `b` is locally injective at 0, so `b h ≠ 0` on a punctured ball `ball 0 r_iso`:
    let L : Euc 2 ≃L[ℝ] Euc 2 := (LinearEquiv.ofBijective (fderiv ℝ b 0).toLinearMap hb_bij).toContinuousLinearEquiv
    have hL_st : HasStrictFDerivAt b (L : Euc 2 →L[ℝ] Euc 2) 0 := by
      have : (L : Euc 2 →L[ℝ] Euc 2) = fderiv ℝ b 0 := by ext v; rfl
      rw [this]; exact hb_cd.hasStrictFDerivAt_fderiv (by simp)
    let phb := hb_cd.toOpenPartialHomeomorph b hL_st.hasFDerivAt (by simp)
    have h0_phb : (0 : Euc 2) ∈ phb.source := hb_cd.mem_toOpenPartialHomeomorph_source hL_st.hasFDerivAt (by simp)
    obtain ⟨δ_ph, hδph0, hδph_sub⟩ := Metric.isOpen_iff.mp phb.open_source 0 h0_phb
    have hdom_open : IsOpen (Metric.ball (0 : Euc 2) r_dom ∩
        (fun h => euc2ProdToEuc4 (a h, b h)) ⁻¹' Metric.thickening r_inj_b (handleToEuc4 '' puncturedDiscBase g hgp)) :=
      (euc2ProdToEuc4CLM.continuous.comp_continuousOn (ha_c.prodMk hb_c)).isOpen_inter_preimage
        Metric.isOpen_ball Metric.isOpen_thickening
    have h0_dom : (0 : Euc 2) ∈ Metric.ball (0 : Euc 2) r_dom ∩
        (fun h => euc2ProdToEuc4 (a h, b h)) ⁻¹' Metric.thickening r_inj_b (handleToEuc4 '' puncturedDiscBase g hgp) :=
      ⟨Metric.mem_ball_self hrdom0, by
        change euc2ProdToEuc4 (a 0, b 0) ∈ Metric.thickening r_inj_b (handleToEuc4 '' puncturedDiscBase g hgp)
        rw [ha0, hb0]; exact Metric.self_subset_thickening hrinjb0 _ (hAfull_eq ▸
        ⟨(u, 0), ⟨hA_sub_full hu, mem_closedBall_zero_iff.mpr (by simp)⟩, rfl⟩)⟩
    obtain ⟨δ_th, hδth0, hδth_sub⟩ := Metric.isOpen_iff.mp hdom_open 0 h0_dom
    refine ⟨min δ_ph δ_th, lt_min hδph0 hδth0, fun q ⟨hqB, _, u', hu', hfq⟩ => ?_⟩
    by_contra hqp
    have hdiff_ne : q - p ≠ 0 := sub_ne_zero.mpr hqp
    have hdiff_ph : q - p ∈ phb.source := hδph_sub (by
      rw [Metric.mem_ball, dist_zero_right, ← dist_eq_norm]; exact (Metric.mem_ball.mp hqB).trans_le (min_le_left _ _))
    have hdiff_th : q - p ∈ Metric.ball (0 : Euc 2) r_dom ∧
        euc2ProdToEuc4 (a (q - p), b (q - p)) ∈ Metric.thickening r_inj_b (handleToEuc4 '' puncturedDiscBase g hgp) :=
      hδth_sub (by
        rw [Metric.mem_ball, dist_zero_right, ← dist_eq_norm]; exact (Metric.mem_ball.mp hqB).trans_le (min_le_right _ _))
    have hfqp : f_sh q = st.baseMap (euc2ProdToEuc4 (a (q - p), b (q - p))) := by
      have := (hfab (q - p) hdiff_th.1).2.2; rwa [add_sub_cancel] at this
    have hz_eq := hrinjb hdiff_th.2
      (Metric.self_subset_thickening hrinjb0 _ (hAfull_eq ▸
        ⟨(u', 0), ⟨hA_sub_full hu', mem_closedBall_zero_iff.mpr (by simp)⟩, rfl⟩))
      (hfqp.symm.trans hfq)
    have hb_zero : b (q - p) = 0 := by
      simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun z => (euc4ToEuc2Prod z).2) hz_eq
    have : q - p = 0 := phb.injOn hdiff_ph h0_phb (by simpa [phb, ContDiffAt.toOpenPartialHomeomorph_coe, hb0] using hb_zero)
    exact hdiff_ne this
  -- Injectivity collar + finite torus hits `S_tor j₂` for each `j₂ : Fin g`:
  have hTor_inj_ex : ∀ j₂ : Fin g, ∃ r_inj_t > 0,
      Metric.thickening r_inj_t modelPuncturedTorus4D ⊆ st.torusOpenDom j₂ ∧
      Set.InjOn (st.torusMap j₂) (Metric.thickening r_inj_t modelPuncturedTorus4D) := fun j₂ =>
    r2b_injOn_open_nhds_of_compact (st.isOpen_torusOpenDom j₂) v0_isCompact_modelPuncturedTorus4D
      (st.torus_subset_dom j₂) (st.contMDiffOn_torusMap j₂) (st.bij_fderiv_torusMap j₂) (st.injOn_torus j₂)
  choose r_inj_t hrinjt0 hrinjt_dom hrinjt using hTor_inj_ex
  let S_tor (j₂ : Fin g) : Set (Euc 2) :=
    {p ∈ parabLens2D | ∃ θ φ : BoundaryS1, (θ, φ) ∈ torusPunctured2D ∧ f_sh p = st.torusMap j₂ (torusThickMap θ.1 φ.1 0)}
  have hStor_int_Q : ∀ j₂ p, p ∈ parabLens2D → ∀ θ φ : BoundaryS1, (θ, φ) ∈ torusPunctured2D →
      f_sh p = st.torusMap j₂ (torusThickMap θ.1 φ.1 0) →
      p ∈ parabLensInt2D ∧ (1 / 16 : ℝ) < Qfn (θ, φ) := by
    intro j₂ p hpL θ φ hq hfp
    have hpInt : p ∈ parabLensInt2D := by
      by_cases hbd : p ∈ parabLensBdry2D
      · exfalso
        exact Set.disjoint_left.mp hf_bdry_miss ⟨p, hbd, rfl⟩ (hfp ▸ by
          rw [st.thickening_eq]; exact Or.inr (Set.mem_iUnion.mpr ⟨j₂, _, ⟨((θ, φ), ⟨0, by simp⟩), ⟨hq, trivial⟩, rfl⟩, rfl⟩))
      · refine ⟨lt_of_le_of_ne hpL.1 ?_, lt_of_le_of_ne hpL.2.1 ?_, lt_of_le_of_ne hpL.2.2 ?_⟩
        · intro habs
          have hsq1 : p 0 ^ 2 = 1 := by rw [← sq_abs, habs]; norm_num
          exact hbd ⟨hpL.1, Or.inl (by linarith [hpL.2.1, hpL.2.2, hsq1])⟩
        · intro hlo; exact hbd ⟨hpL.1, Or.inl hlo.symm⟩
        · intro hhi; exact hbd ⟨hpL.1, Or.inr hhi⟩
    have hQgt : (1 / 16 : ℝ) < Qfn (θ, φ) := lt_of_le_of_ne hq fun hEq => by
      have hbd : (θ, φ) ∈ torusPuncturedBdry := hEq.symm
      obtain ⟨α, hα⟩ := (st.seamParam j₂).surjective ⟨(θ, φ), hbd⟩
      have hgl := st.seam_glue j₂ ⟨(boundaryS1ToD2 α, ⟨0, by simp⟩), α.2⟩
      have hparam : (st.seamParam j₂ α).1 = (θ, φ) := congrArg Subtype.val hα
      have h0eq : torusThickMap (st.seamParam j₂ α).1.1.1 (st.seamParam j₂ α).1.2.1 0 = torusThickMap θ.1 φ.1 0 := by
        rw [hparam]
      simp only [boundaryS1ToD2, Subtype.coe_eta] at hgl
      rw [h0eq] at hgl
      have hd : ‖(punctureCenter g j₂ + punctureRadius g • α.1) - punctureCenter g j₂‖ = punctureRadius g := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (punctureRadius_pos hgp).le,
          norm_eq_one_of_boundaryS1, mul_one]
      exact hf_miss_seam j₂ p (punctureCenter g j₂ + punctureRadius g • α.1) hpL hd (hfp.trans hgl.symm)
    exact ⟨hpInt, hQgt⟩
  have hStor_fin : ∀ j₂ : Fin g, (S_tor j₂).Finite := fun j₂ => by
    have hCore_cpt : IsCompact (st.torusMap j₂ '' (mkT '' (torusPunctured2D ×ˢ ({(0 : Euc 2)} : Set (Euc 2))))) :=
      hT0_cpt.image_of_continuousOn ((st.contMDiffOn_torusMap j₂).continuousOn.mono fun _ ⟨⟨q, v⟩, ⟨hq, hv⟩, hEq⟩ =>
        st.torus_subset_dom j₂ ⟨(q, ⟨v, by have hv0 : v = 0 := mem_singleton_iff.mp hv; rw [hv0]; simp⟩), ⟨hq, trivial⟩, hEq⟩)
    have hStor_cl : IsClosed (S_tor j₂) := by
      have hEq : S_tor j₂ = parabLens2D ∩ f_sh ⁻¹' (st.torusMap j₂ '' (mkT '' (torusPunctured2D ×ˢ ({(0 : Euc 2)} : Set (Euc 2))))) := by
        ext p; simp only [S_tor, mem_inter_iff, mem_preimage, mem_image, mem_prod, mem_singleton_iff]
        constructor
        · rintro ⟨hp, θ, φ, hq, hfp⟩; exact ⟨hp, _, ⟨((θ, φ), 0), ⟨hq, rfl⟩, rfl⟩, hfp.symm⟩
        · rintro ⟨hp, _, ⟨⟨⟨θ, φ⟩, v⟩, ⟨hq, rfl⟩, rfl⟩, hfp⟩; exact ⟨hp, θ, φ, hq, hfp.symm⟩
      rw [hEq]; exact hf_cont.preimage_isClosed_of_isClosed isCompact_parabLens2D.isClosed hCore_cpt.isClosed
    refine s32c_finite_of_compact_isolated (isCompact_parabLens2D.of_isClosed_subset hStor_cl fun _ h => h.1) ?_
    intro p ⟨hpL, θ, φ, hq, hfp⟩
    let U_loc : Set Euc4 := (r2bTorusLocalMap θ φ) ⁻¹' st.torusOpenDom j₂
    have hUloc_open : IsOpen U_loc := (st.isOpen_torusOpenDom j₂).preimage (contDiff_r2bTorusLocalMap θ φ).continuous
    have h0_loc : euc2ProdToEuc4 ((0 : Euc 2), 0) ∈ U_loc := by
      change r2bTorusLocalMap θ φ (euc2ProdToEuc4 (0, 0)) ∈ st.torusOpenDom j₂
      rw [r2bTorusLocalMap_zero_left]
      exact st.torus_subset_dom j₂ ⟨((θ, φ), ⟨0, by simp⟩), ⟨hq, trivial⟩, rfl⟩
    have hloc_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (st.torusMap j₂ ∘ r2bTorusLocalMap θ φ) U_loc :=
      (st.contMDiffOn_torusMap j₂).comp (contDiff_r2bTorusLocalMap θ φ).contMDiff.contMDiffOn fun _ hz => hz
    have hloc_bij : Function.Bijective (fderiv ℝ (chartAt Euc4 ((st.torusMap j₂ ∘ r2bTorusLocalMap θ φ)
        (euc2ProdToEuc4 ((0 : Euc 2), 0))) ∘ (st.torusMap j₂ ∘ r2bTorusLocalMap θ φ))
        (euc2ProdToEuc4 ((0 : Euc 2), 0))) := by
      have hz0_eq : euc2ProdToEuc4 ((0 : Euc 2), 0) = (0 : Euc4) := by ext i; fin_cases i <;> rfl
      rw [hz0_eq]
      set e := chartAt Euc4 (st.torusMap j₂ (r2bTorusLocalMap θ φ 0))
      have he_on : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e e.source :=
        contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _)
      have heG_diff : DifferentiableAt ℝ (e ∘ st.torusMap j₂) (r2bTorusLocalMap θ φ 0) :=
        (contMDiffAt_iff_contDiffAt.mp
          ((he_on.contMDiffAt (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
            ((st.contMDiffOn_torusMap j₂).contMDiffAt ((st.isOpen_torusOpenDom j₂).mem_nhds (hz0_eq ▸ h0_loc))))).differentiableAt (by simp)
      have hcomp : fderiv ℝ (e ∘ (st.torusMap j₂ ∘ r2bTorusLocalMap θ φ)) 0 =
          (fderiv ℝ (e ∘ st.torusMap j₂) (r2bTorusLocalMap θ φ 0)).comp (fderiv ℝ (r2bTorusLocalMap θ φ) 0) :=
        fderiv_comp (0 : Euc4) heG_diff ((contDiff_r2bTorusLocalMap θ φ).contDiffAt.differentiableAt (by simp))
      change Function.Bijective (fderiv ℝ (e ∘ (st.torusMap j₂ ∘ r2bTorusLocalMap θ φ)) 0)
      rw [hcomp]
      exact (st.bij_fderiv_torusMap j₂ _ (hz0_eq ▸ h0_loc)).comp (r2bTorusLocalMap_bij_fderiv_zero θ φ)
    have hfp_loc : f_sh p = (st.torusMap j₂ ∘ r2bTorusLocalMap θ φ) (euc2ProdToEuc4 (0, 0)) := by
      change f_sh p = st.torusMap j₂ (r2bTorusLocalMap θ φ (euc2ProdToEuc4 (0, 0)))
      rw [r2bTorusLocalMap_zero_left]; exact hfp
    obtain ⟨r_dom, a, b, hrdom0, ha_c, ha0, hb_c, hb0, hb_cd, hb_bij, hfab⟩ :=
      s32c_local_transverse_pullback hUloc_open h0_loc hloc_cd hloc_bij
        hUf_open (hLens_Uf hpL) hf_cd hfp_loc (hf_tor_tr j₂ p hpL θ φ hq hfp)
    let L : Euc 2 ≃L[ℝ] Euc 2 := (LinearEquiv.ofBijective (fderiv ℝ b 0).toLinearMap hb_bij).toContinuousLinearEquiv
    have hL_st : HasStrictFDerivAt b (L : Euc 2 →L[ℝ] Euc 2) 0 := by
      have : (L : Euc 2 →L[ℝ] Euc 2) = fderiv ℝ b 0 := by ext v; rfl
      rw [this]; exact hb_cd.hasStrictFDerivAt_fderiv (by simp)
    let phb := hb_cd.toOpenPartialHomeomorph b hL_st.hasFDerivAt (by simp)
    have h0_phb : (0 : Euc 2) ∈ phb.source := hb_cd.mem_toOpenPartialHomeomorph_source hL_st.hasFDerivAt (by simp)
    obtain ⟨δ_ph, hδph0, hδph_sub⟩ := Metric.isOpen_iff.mp phb.open_source 0 h0_phb
    have hdom_open : IsOpen (Metric.ball (0 : Euc 2) r_dom ∩
        (fun h => r2bTorusLocalMap θ φ (euc2ProdToEuc4 (a h, b h))) ⁻¹' Metric.thickening (r_inj_t j₂) modelPuncturedTorus4D ∩
        (fun h => ‖b h‖) ⁻¹' Set.Iio (1 : ℝ)) :=
      (((contDiff_r2bTorusLocalMap θ φ).continuous.comp_continuousOn
          (euc2ProdToEuc4CLM.continuous.comp_continuousOn (ha_c.prodMk hb_c))).isOpen_inter_preimage
        Metric.isOpen_ball Metric.isOpen_thickening).inter
        (hb_c.norm.isOpen_inter_preimage Metric.isOpen_ball isOpen_Iio) |> fun h => by
          convert h using 1; ext x; simp; tauto
    have h0_dom : (0 : Euc 2) ∈ Metric.ball (0 : Euc 2) r_dom ∩
        (fun h => r2bTorusLocalMap θ φ (euc2ProdToEuc4 (a h, b h))) ⁻¹' Metric.thickening (r_inj_t j₂) modelPuncturedTorus4D ∩
        (fun h => ‖b h‖) ⁻¹' Set.Iio (1 : ℝ) := by
      refine ⟨⟨Metric.mem_ball_self hrdom0, ?_⟩, by simp [hb0]⟩
      change r2bTorusLocalMap θ φ (euc2ProdToEuc4 (a 0, b 0)) ∈ Metric.thickening (r_inj_t j₂) modelPuncturedTorus4D
      rw [ha0, hb0, r2bTorusLocalMap_zero_left]
      exact Metric.self_subset_thickening (hrinjt0 j₂) _ ⟨((θ, φ), ⟨0, by simp⟩), ⟨hq, trivial⟩, rfl⟩
    obtain ⟨δ_th, hδth0, hδth_sub⟩ := Metric.isOpen_iff.mp hdom_open 0 h0_dom
    refine ⟨min δ_ph δ_th, lt_min hδph0 hδth0, fun q ⟨hqB, _, θ', φ', hq', hfq⟩ => ?_⟩
    by_contra hqp
    have hdiff_ne : q - p ≠ 0 := sub_ne_zero.mpr hqp
    have hdiff_ph : q - p ∈ phb.source := hδph_sub (by
      rw [Metric.mem_ball, dist_zero_right, ← dist_eq_norm]; exact (Metric.mem_ball.mp hqB).trans_le (min_le_left _ _))
    have hdiff_th : (q - p ∈ Metric.ball (0 : Euc 2) r_dom ∧
        r2bTorusLocalMap θ φ (euc2ProdToEuc4 (a (q - p), b (q - p))) ∈ Metric.thickening (r_inj_t j₂) modelPuncturedTorus4D) ∧
        ‖b (q - p)‖ < 1 := hδth_sub (by
      rw [Metric.mem_ball, dist_zero_right, ← dist_eq_norm]; exact (Metric.mem_ball.mp hqB).trans_le (min_le_right _ _))
    have hfqp : f_sh q = st.torusMap j₂ (r2bTorusLocalMap θ φ (euc2ProdToEuc4 (a (q - p), b (q - p)))) := by
      have := (hfab (q - p) hdiff_th.1.1).2.2; rwa [add_sub_cancel] at this
    have hz_eq := hrinjt j₂ hdiff_th.1.2
      (Metric.self_subset_thickening (hrinjt0 j₂) _ ⟨((θ', φ'), ⟨0, by simp⟩), ⟨hq', trivial⟩, rfl⟩)
      (hfqp.symm.trans hfq)
    have hloc_eq : r2bTorusLocalMap θ φ (euc2ProdToEuc4 (a (q - p), b (q - p))) =
        torusThickMap (s32cRotS1 (a (q - p) 0) θ).1 (s32cRotS1 (a (q - p) 1) φ).1 (b (q - p)) := by
      unfold r2bTorusLocalMap; simp only [euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
    rw [hloc_eq] at hz_eq
    have hb_lt1 : ‖b (q - p)‖ < 1 := hdiff_th.2
    have hbd_b : -4 < b (q - p) 0 ∧ -4 < b (q - p) 1 :=
      ⟨by linarith [(abs_le.mp (show |b (q - p) 0| ≤ 1 by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (b (q - p)) 0).trans hb_lt1.le)).1],
       by linarith [(abs_le.mp (show |b (q - p) 1| ≤ 1 by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (b (q - p)) 1).trans hb_lt1.le)).1]⟩
    have hu1 := r2bTorusUnpack_torusThickMap (θ := s32cRotS1 (a (q - p) 0) θ) (φ := s32cRotS1 (a (q - p) 1) φ) hbd_b.1 hbd_b.2
    have hu2 := r2bTorusUnpack_torusThickMap (θ := θ') (φ := φ') (v := (0 : Euc 2)) (by norm_num) (by norm_num)
    have hb_zero : b (q - p) = 0 := by rw [← hu1.2.1, hz_eq, hu2.2.1]
    have : q - p = 0 := phb.injOn hdiff_ph h0_phb (by simpa [phb, ContDiffAt.toOpenPartialHomeomorph_coe, hb0] using hb_zero)
    exact hdiff_ne this
  -- Pairwise disjointness between `S_base` and `S_tor j₂`, and between `S_tor j₂` and `S_tor j₂'`:
  have hSbase_disj_tor : ∀ j₂ : Fin g, Disjoint S_base (S_tor j₂) := fun j₂ => by
    rw [Set.disjoint_left]; intro p ⟨hpL, u, hu, hfb⟩ ⟨_, θ, φ, hq, hft⟩
    have hQ := (hStor_int_Q j₂ p hpL θ φ hq hft).2
    have hmem_base : st.torusMap j₂ (torusThickMap θ.1 φ.1 0) ∈
        st.baseMap '' (handleToEuc4 '' puncturedDiscBase g hgp) := by
      rw [← hft, hfb]
      exact ⟨_, hAfull_eq ▸ ⟨(u, 0), ⟨hA_sub_full hu, mem_closedBall_zero_iff.mpr (by simp)⟩, rfl⟩, rfl⟩
    exact bdyV2_stage_torusPt_not_base st j₂ hQ ⟨0, by simp⟩ hmem_base
  have hStor_pw : Pairwise fun j₂ j₃ : Fin g => Disjoint (S_tor j₂) (S_tor j₃) := fun j₂ j₃ hne => by
    dsimp only; rw [Set.disjoint_left]; intro p ⟨_, θ₂, φ₂, hq₂, hf₂⟩ ⟨_, θ₃, φ₃, hq₃, hf₃⟩
    exact Set.disjoint_left.mp (st.torus_pw_disjoint hne)
      ⟨_, ⟨((θ₂, φ₂), ⟨0, by simp⟩), ⟨hq₂, trivial⟩, rfl⟩, hf₂.symm⟩
      ⟨_, ⟨((θ₃, φ₃), ⟨0, by simp⟩), ⟨hq₃, trivial⟩, rfl⟩, hf₃.symm⟩
  -- Enumerate base hits as `p_b : Fin N_b → Euc 2` and torus hits as `p_t j₂ : Fin (N_t j₂) → Euc 2`:
  let eB := hSbase_fin.equivFin
  let N_b : ℕ := Nat.card S_base
  let p_b : Fin N_b → Euc 2 := fun i => (eB.symm i).1
  have hpb_inj : Function.Injective p_b := fun i₁ i₂ h => eB.symm.injective (Subtype.ext h)
  have hpb_mem : ∀ i : Fin N_b, p_b i ∈ S_base := fun i => (eB.symm i).2
  choose u_b hub_A hfb_eq using fun i : Fin N_b => (hpb_mem i).2
  have hpb_props : ∀ i : Fin N_b, p_b i ∈ parabLensInt2D ∧ ‖u_b i‖ < 1 - η_rim / 2 ∧
      ∀ j₂ : Fin g, punctureRadius g < ‖u_b i - punctureCenter g j₂‖ := fun i =>
    hSbase_int_u (p_b i) (hpb_mem i).1 (u_b i) (hub_A i) (hfb_eq i)
  let eT (j₂ : Fin g) := (hStor_fin j₂).equivFin
  let N_t (j₂ : Fin g) : ℕ := Nat.card (S_tor j₂)
  let p_t (j₂ : Fin g) : Fin (N_t j₂) → Euc 2 := fun i => ((eT j₂).symm i).1
  have hpt_inj : ∀ j₂, Function.Injective (p_t j₂) := fun j₂ i₁ i₂ h => (eT j₂).symm.injective (Subtype.ext h)
  have hpt_mem : ∀ j₂ (i : Fin (N_t j₂)), p_t j₂ i ∈ S_tor j₂ := fun j₂ i => ((eT j₂).symm i).2
  choose θ_t φ_t hqt_mem hft_eq using fun j₂ (i : Fin (N_t j₂)) => (hpt_mem j₂ i).2
  have hpt_props : ∀ j₂ (i : Fin (N_t j₂)), p_t j₂ i ∈ parabLensInt2D ∧ (1 / 16 : ℝ) < Qfn (θ_t j₂ i, φ_t j₂ i) :=
    fun j₂ i => hStor_int_Q j₂ (p_t j₂ i) (hpt_mem j₂ i).1 (θ_t j₂ i) (φ_t j₂ i) (hqt_mem j₂ i) (hft_eq j₂ i)
  -- Step 2: Seam-core clearance `δ_seam > 0` for `f_sh` near `{‖u - c j₂‖ = ρ, v = 0}`!
  let S_seam_u : Set (Euc 2) := ⋃ j₂ : Fin g, Metric.sphere (punctureCenter g j₂) (punctureRadius g)
  have hSseamu_cpt : IsCompact S_seam_u := isCompact_iUnion fun j₂ => isCompact_sphere _ _
  have hSseam0_sub : euc2ProdToEuc4 '' (S_seam_u ×ˢ ({(0 : Euc 2)} : Set (Euc 2))) ⊆
      st.baseOpenDom ∩ st.baseMap ⁻¹' (f_sh '' parabLens2D)ᶜ := by
    rintro _ ⟨⟨u, _⟩, ⟨hu, rfl⟩, rfl⟩
    rcases Set.mem_iUnion.mp hu with ⟨j₂, hj₂⟩
    have hd : ‖u - punctureCenter g j₂‖ = punctureRadius g := by simpa [Metric.mem_sphere, dist_eq_norm] using hj₂
    refine ⟨st.base_subset_dom ⟨(⟨u, mem_closedBall_zero_iff.mpr ((punctureBall_norm_lt_quarter hgp j₂ hd.le).le.trans (by norm_num))⟩,
        ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩), punctureSeam_subset_puncturedDiscBase hgp j₂ hd, rfl⟩, ?_⟩
    rintro ⟨p, hpL, hfp⟩; exact hf_miss_seam j₂ p u hpL hd hfp
  obtain ⟨r_sm, hrsm0, hrsm_sub⟩ :=
    ((hSseamu_cpt.prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous).exists_thickening_subset_open
      (st.contMDiffOn_baseMap.continuousOn.isOpen_inter_preimage st.isOpen_baseOpenDom hf_cpt.isClosed.isOpen_compl)
      hSseam0_sub
  let δ_seam : ℝ := min (1 / 2 : ℝ) (r_sm / 4)
  have hδsm0 : 0 < δ_seam := lt_min (by norm_num) (by positivity)
  have hδsm_half : δ_seam ≤ 1 / 2 := min_le_left _ _
  -- Step 3: Base radial collar `(δ_u, ε_b)` avoiding `K_keep ∪ K_bB ∪ K_MB`, `V_stageᶜ`, `K_tor_core` (on `‖v‖ ≥ δ_seam`), and `f_sh '' ⋃ S_tor`!
  let K_tpts : Set M := ⋃ j₂ : Fin g, ⋃ i : Fin (N_t j₂), {f_sh (p_t j₂ i)}
  have hKtpts_cl : IsClosed K_tpts :=
    isClosed_iUnion_of_finite fun _ => isClosed_iUnion_of_finite fun _ => isClosed_singleton
  have hAD_cpt : IsCompact (euc2ProdToEuc4 '' (A ×ˢ ClosedD2)) :=
    (hA_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
  let K_base_avoid : Set M := K_keep ∪ K_bB ∪ K_MB ∪ K_tpts
  have hKbav_cl : IsClosed K_base_avoid := ((hKkeep_cl.union hKbB_cl).union hKMB_cl).union hKtpts_cl
  let U_col_b : Set Euc4 := st.baseOpenDom ∩ st.baseMap ⁻¹' (V_stage ∩ K_base_avoidᶜ)
  have hUcolb_open : IsOpen U_col_b :=
    st.contMDiffOn_baseMap.continuousOn.isOpen_inter_preimage st.isOpen_baseOpenDom (hVst_open.inter hKbav_cl.isOpen_compl)
  obtain ⟨r_col_b, hrcolb0, hrcolb_sub⟩ := hAD_cpt.exists_thickening_subset_open hUcolb_open (by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    let pH : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr (hA_sub_full hu).1⟩, ⟨v, hv⟩)
    have hth : st.baseMap (handleToEuc4 pH) ∈ st.toThickened.thickening :=
      hKbase_sub_st ⟨_, ⟨pH, hu.2, rfl⟩, rfl⟩
    refine ⟨st.base_subset_dom ⟨pH, hu.2, rfl⟩, hSt_sub_V hth, ?_⟩
    rintro (((hKk | hKb) | hKmb) | hKt)
    · exact Set.disjoint_left.mp hOpen_disj ⟨hth, bdyV2_stage_basePt_not_bdry' st hu.2 (by linarith [hu.1])⟩ (Or.inl hKk)
    · exact Set.disjoint_left.mp hOpen_disj ⟨hth, bdyV2_stage_basePt_not_bdry' st hu.2 (by linarith [hu.1])⟩ (Or.inr hKb)
    · exact Set.disjoint_left.mp hVst_disj_MB (hSt_sub_V hth) hKmb
    · rcases Set.mem_iUnion.mp hKt with ⟨j₂, hj₂⟩
      rcases Set.mem_iUnion.mp hj₂ with ⟨i, hi⟩
      rw [mem_singleton_iff, hft_eq j₂ i] at hi
      have hmem_base : st.torusMap j₂ (torusThickMap (θ_t j₂ i).1 (φ_t j₂ i).1 0) ∈
          st.baseMap '' (handleToEuc4 '' puncturedDiscBase g hgp) := by
        rw [← hi]; exact ⟨_, ⟨pH, hu.2, rfl⟩, rfl⟩
      exact bdyV2_stage_torusPt_not_base st j₂ (hpt_props j₂ i).2 ⟨0, by simp⟩ hmem_base)
  -- Also `A × {δ_seam ≤ ‖v‖ ≤ 1}` avoids `K_tor_core` (on seam `v_tor = 0 ↔ v_base = 0`!):
  let Ann_sm : Set (Euc 2) := {v : Euc 2 | δ_seam ≤ ‖v‖ ∧ ‖v‖ ≤ 1}
  have hAnnsm_cpt : IsCompact Ann_sm :=
    (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      fun _ h => mem_closedBall_zero_iff.mpr h.2
  have hAnnsm_sub : euc2ProdToEuc4 '' (A ×ˢ Ann_sm) ⊆ st.baseOpenDom ∩ st.baseMap ⁻¹' K_tor_coreᶜ := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hvlo, hvhi⟩, rfl⟩
    let pH : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr (hA_sub_full hu).1⟩, ⟨v, mem_closedBall_zero_iff.mpr hvhi⟩)
    refine ⟨st.base_subset_dom ⟨pH, hu.2, rfl⟩, fun htc => ?_⟩
    rcases Set.mem_iUnion.mp htc with ⟨j₂, _, ⟨⟨⟨θ, φ⟩, v0⟩, ⟨hq, hv0⟩, rfl⟩, hEq⟩
    have hv0_eq : v0 = 0 := mem_singleton_iff.mp hv0
    subst hv0_eq
    have hsm : st.baseMap (handleToEuc4 pH) ∈ st.baseMap '' (handleToEuc4 '' punctureSeam g j₂) := by
      rw [← st.base_inter_torus j₂]
      exact ⟨⟨_, ⟨pH, hu.2, rfl⟩, rfl⟩, _, ⟨((θ, φ), ⟨0, by simp⟩), ⟨hq, trivial⟩, rfl⟩, hEq⟩
    rcases hsm with ⟨_, ⟨q, hqs, rfl⟩, hqe⟩
    have hqp : handleToEuc4 q = handleToEuc4 pH :=
      st.injOn_base ⟨q, punctureSeam_subset_puncturedDiscBase hgp j₂ hqs, rfl⟩ ⟨pH, hu.2, rfl⟩ hqe
    have hq2 : q.2.1 = v := by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun z => (euc4ToEuc2Prod z).2) hqp
    have hρ0 : 0 < punctureRadius g := punctureRadius_pos hgp
    let α : BoundaryS1 := ⟨(punctureRadius g)⁻¹ • ((q.1 : Euc 2) - punctureCenter g j₂), by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ0.le), hqs, inv_mul_cancel₀ hρ0.ne']⟩
    have hqu : punctureCenter g j₂ + punctureRadius g • α.1 = q.1.1 := by
      dsimp only [α]; rw [smul_smul, mul_inv_cancel₀ hρ0.ne', one_smul, add_sub_cancel]
    have hgl : st.baseMap (handleToEuc4 q) =
        st.torusMap j₂ (torusThickMap (st.seamParam j₂ α).1.1.1 (st.seamParam j₂ α).1.2.1 q.2.1) :=
      (congrArg (fun w : Euc 2 => st.baseMap (euc2ProdToEuc4 (w, q.2.1))) hqu.symm).trans
        (st.seam_glue j₂ ⟨(boundaryS1ToD2 α, q.2), α.2⟩)
    have hz_eq := st.injOn_torus j₂
      ⟨((st.seamParam j₂ α).1, q.2), ⟨le_of_eq (st.seamParam j₂ α).2.symm, trivial⟩, rfl⟩
      ⟨((θ, φ), ⟨0, by simp⟩), ⟨hq, trivial⟩, rfl⟩
      (hgl.symm.trans (hqe.trans hEq.symm))
    have hbd_q : -4 < q.2.1 0 ∧ -4 < q.2.1 1 :=
      ⟨by linarith [(abs_le.mp (show |q.2.1 0| ≤ 1 by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le q.2.1 0).trans (mem_closedBall_zero_iff.mp q.2.2))).1],
       by linarith [(abs_le.mp (show |q.2.1 1| ≤ 1 by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le q.2.1 1).trans (mem_closedBall_zero_iff.mp q.2.2))).1]⟩
    have hu1 := r2bTorusUnpack_torusThickMap (θ := (st.seamParam j₂ α).1.1) (φ := (st.seamParam j₂ α).1.2) hbd_q.1 hbd_q.2
    have hu2 := r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ) (v := (0 : Euc 2)) (by norm_num) (by norm_num)
    have hv_zero : v = 0 := by dsimp only at hz_eq; rw [← hq2, ← hu1.2.1, hz_eq, hu2.2.1]
    rw [hv_zero, norm_zero] at hvlo; linarith
  obtain ⟨r_tc, hrtc0, hrtc_sub⟩ :=
    ((hA_cpt.prod hAnnsm_cpt).image euc2ProdToEuc4CLM.continuous).exists_thickening_subset_open
      (st.contMDiffOn_baseMap.continuousOn.isOpen_inter_preimage st.isOpen_baseOpenDom hKtorCore_cpt.isClosed.isOpen_compl)
      hAnnsm_sub
  -- Also `B_guard × ClosedD2` misses `f_sh '' parabLens2D`, so its thickening misses `f_sh '' parabLens2D`:
  obtain ⟨r_bg, hrbg0, hrbg_sub⟩ :=
    ((hBg_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous).exists_thickening_subset_open
      (st.contMDiffOn_baseMap.continuousOn.isOpen_inter_preimage st.isOpen_baseOpenDom hf_cpt.isClosed.isOpen_compl)
      (by rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
          exact ⟨st.base_subset_dom (hAfull_eq ▸ ⟨(u, v), ⟨hBg_sub_Afull hu, hv⟩, rfl⟩),
            fun hm => Set.disjoint_left.mp hf_miss_guard hm ⟨_, ⟨(u, v), ⟨hu, hv⟩, rfl⟩, rfl⟩⟩)
  -- For each base hit `u_b i`, `{u_b i} × ClosedD2` avoids `K_tor_all := ⋃ j₂, st.torusMap j₂ '' modelPuncturedTorus4D`:
  let K_tor_all : Set M := ⋃ j₂ : Fin g, st.torusMap j₂ '' modelPuncturedTorus4D
  have hKtorAll_cpt : IsCompact K_tor_all :=
    isCompact_iUnion fun j₂ => v0_isCompact_modelPuncturedTorus4D.image_of_continuousOn
      ((st.contMDiffOn_torusMap j₂).continuousOn.mono (st.torus_subset_dom j₂))
  have hBaseHit_tor_ex : ∀ i : Fin N_b, ∃ r_ti > 0,
      Metric.thickening r_ti (euc2ProdToEuc4 '' ({u_b i} ×ˢ ClosedD2)) ⊆
        st.baseOpenDom ∩ st.baseMap ⁻¹' K_tor_allᶜ := fun i => by
    refine ((isCompact_singleton.prod (isCompact_closedBall (0 : Euc 2) 1)).image
      euc2ProdToEuc4CLM.continuous).exists_thickening_subset_open
      (st.contMDiffOn_baseMap.continuousOn.isOpen_inter_preimage st.isOpen_baseOpenDom hKtorAll_cpt.isClosed.isOpen_compl) ?_
    rintro _ ⟨⟨u, v⟩, ⟨rfl, hv⟩, rfl⟩
    let pH : StandardHandle := (⟨u_b i, mem_closedBall_zero_iff.mpr (hA_sub_full (hub_A i)).1⟩, ⟨v, hv⟩)
    refine ⟨st.base_subset_dom ⟨pH, (hub_A i).2, rfl⟩, fun hm => ?_⟩
    rcases Set.mem_iUnion.mp hm with ⟨j₂, hj₂⟩
    have hsm : st.baseMap (handleToEuc4 pH) ∈ st.baseMap '' (handleToEuc4 '' punctureSeam g j₂) := by
      rw [← st.base_inter_torus j₂]; exact ⟨⟨_, ⟨pH, (hub_A i).2, rfl⟩, rfl⟩, hj₂⟩
    rcases hsm with ⟨_, ⟨q, hqs, rfl⟩, hqe⟩
    have hqp := st.injOn_base ⟨q, punctureSeam_subset_puncturedDiscBase hgp j₂ hqs, rfl⟩ ⟨pH, (hub_A i).2, rfl⟩ hqe
    have hq1 : (q.1 : Euc 2) = u_b i := by
      simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun z => (euc4ToEuc2Prod z).1) hqp
    have hlt := (hpb_props i).2.2 j₂
    rw [← hq1] at hlt; linarith [show ‖(q.1 : Euc 2) - punctureCenter g j₂‖ = punctureRadius g from hqs]
  choose r_bt hbt0 hbt_sub using hBaseHit_tor_ex
  let r_bt_min : ℝ :=
    if h : (Finset.univ : Finset (Fin N_b)).Nonempty then
      (Finset.univ.image r_bt).min' (h.image r_bt)
    else 1
  have hrbt_min0 : 0 < r_bt_min := by
    dsimp only [r_bt_min]; split_ifs with h
    · rw [Finset.lt_min'_iff]; rintro _ hm; rcases Finset.mem_image.mp hm with ⟨i, _, rfl⟩; exact hbt0 i
    · exact zero_lt_one
  have hrbt_min_le : ∀ i : Fin N_b, r_bt_min ≤ r_bt i := fun i => by
    have hne : (Finset.univ : Finset (Fin N_b)).Nonempty := ⟨i, Finset.mem_univ i⟩
    dsimp only [r_bt_min]; simp only [hne, ↓reduceDIte]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem r_bt (Finset.mem_univ i))
  let δ_u : ℝ := min (min (min (r_inj_b / 4) (r_col_b / 4)) (min (r_tc / 4) (δ_seam / 2)))
    (min (η_rim / 4) (punctureRadius g / 2))
  let ε_b : ℝ := min (min (min (r_inj_b / 8) (r_col_b / 8)) (min (r_tc / 8) (r_bg / 4))) (r_bt_min / 8)
  have hδu0 : 0 < δ_u := lt_min
    (lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity)))
    (lt_min (by positivity) (half_pos (punctureRadius_pos hgp)))
  have hεb0 : 0 < ε_b := lt_min (lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity))) (by positivity)
  have hcth_dist : ∀ u ∈ Metric.cthickening δ_u A, ∃ a ∈ A, dist u a ≤ δ_u := fun u hu => by
    obtain ⟨a, ha, hae⟩ := hA_cpt.exists_infDist_eq_dist hA_ne u
    exact ⟨a, ha, hae ▸ ENNReal.toReal_le_of_le_ofReal hδu0.le (Metric.mem_cthickening_iff.mp hu)⟩
  have hNf_b_ok : ∀ u ∈ Metric.cthickening δ_u A, ∀ v : Euc 2, ‖v‖ ≤ 1 + 2 * ε_b →
      euc2ProdToEuc4 (u, v) ∈ U_col_b ∧
      euc2ProdToEuc4 (u, v) ∈ Metric.thickening r_inj_b (handleToEuc4 '' puncturedDiscBase g hgp) := by
    intro u hu v hv
    obtain ⟨a, ha, hua⟩ := hcth_dist u hu
    obtain ⟨v0, hv0, hvv⟩ := s32c_radial_proj_unit_closedBall v (2 * ε_b) (by positivity) hv
    have hdt : dist (euc2ProdToEuc4 (u, v)) (euc2ProdToEuc4 (a, v0)) ≤ δ_u + 2 * ε_b :=
      (dist_triangle _ (euc2ProdToEuc4 (a, v)) _).trans (by
        rw [s32c_euc2Prod_dist_u, s32c_euc2Prod_dist_v]; exact add_le_add hua hvv)
    have hδ_ri : δ_u ≤ r_inj_b / 4 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    have hδ_rc : δ_u ≤ r_col_b / 4 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    have hε_ri : ε_b ≤ r_inj_b / 8 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    have hε_rc : ε_b ≤ r_col_b / 8 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    exact ⟨hrcolb_sub (Metric.mem_thickening_iff.mpr ⟨_, ⟨(a, v0), ⟨ha, hv0⟩, rfl⟩, hdt.trans_lt (by linarith)⟩),
      Metric.mem_thickening_iff.mpr ⟨_, hAfull_eq ▸ ⟨(a, v0), ⟨hA_sub_full ha, hv0⟩, rfl⟩, hdt.trans_lt (by linarith)⟩⟩
  have hNf_b_miss_torCore : ∀ u ∈ Metric.cthickening δ_u A, ∀ v : Euc 2, δ_seam ≤ ‖v‖ → ‖v‖ ≤ 1 + 2 * ε_b →
      st.baseMap (euc2ProdToEuc4 (u, v)) ∉ K_tor_core := by
    intro u hu v hvlo hvhi
    obtain ⟨a, ha, hua⟩ := hcth_dist u hu
    let v1 : Euc 2 := if ‖v‖ ≤ 1 then v else ‖v‖⁻¹ • v
    have hv1_ann : v1 ∈ Ann_sm := by
      dsimp only [v1]; split_ifs with h1
      · exact ⟨hvlo, h1⟩
      · push Not at h1
        have hnv : ‖‖v‖⁻¹ • v‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)), inv_mul_cancel₀ (by linarith)]
        change δ_seam ≤ ‖‖v‖⁻¹ • v‖ ∧ ‖‖v‖⁻¹ • v‖ ≤ 1
        rw [hnv]; exact ⟨by linarith, le_rfl⟩
    have hdv1 : dist v v1 ≤ 2 * ε_b := by
      dsimp only [v1]; split_ifs with h1
      · simp; positivity
      · push Not at h1
        rw [dist_eq_norm, show v - ‖v‖⁻¹ • v = (1 - ‖v‖⁻¹) • v by module, norm_smul,
          Real.norm_of_nonneg (by rw [sub_nonneg]; exact inv_le_one_of_one_le₀ h1.le),
          sub_mul, one_mul, inv_mul_cancel₀ (by linarith)]
        linarith
    have hdt : dist (euc2ProdToEuc4 (u, v)) (euc2ProdToEuc4 (a, v1)) ≤ δ_u + 2 * ε_b :=
      (dist_triangle _ (euc2ProdToEuc4 (a, v)) _).trans (by
        rw [s32c_euc2Prod_dist_u, s32c_euc2Prod_dist_v]; exact add_le_add hua hdv1)
    have hδ_rt : δ_u ≤ r_tc / 4 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hε_rt : ε_b ≤ r_tc / 8 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    exact (hrtc_sub (Metric.mem_thickening_iff.mpr ⟨_, ⟨(a, v1), ⟨ha, hv1_ann⟩, rfl⟩, hdt.trans_lt (by linarith)⟩)).2
  have hBg_ext_miss_f : ∀ u ∈ B_guard, ∀ v : Euc 2, ‖v‖ ≤ 1 + 2 * ε_b →
      st.baseMap (euc2ProdToEuc4 (u, v)) ∉ f_sh '' parabLens2D := by
    intro u hu v hv
    obtain ⟨v0, hv0, hvv⟩ := s32c_radial_proj_unit_closedBall v (2 * ε_b) (by positivity) hv
    have hε_bg : ε_b ≤ r_bg / 4 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    exact (hrbg_sub (Metric.mem_thickening_iff.mpr ⟨_, ⟨(u, v0), ⟨hu, hv0⟩, rfl⟩, by
      change dist (euc2ProdToEuc4 (u, v)) (euc2ProdToEuc4 (u, v0)) < r_bg
      rw [s32c_euc2Prod_dist_v]; linarith⟩)).2
  -- Pairwise-disjoint separation radii for base hits `p_b`:
  obtain ⟨r_sep_b, hrsepb0, _, hrsepb_pw⟩ :=
    s32c_exists_disjoint_radii_in_open hpb_inj isOpen_parabLensInt2D (fun i => (hpb_props i).1)
  -- Step 4: For each base hit `i : Fin N_b`, extract `(r_sq_b i, δ_x_b i, a_b i, b_b i, G_b i)`!
  have hBaseHit_data : ∀ i : Fin N_b,
      ∃ (r_sq_i δ_xi : ℝ) (a_i b_i : Euc 2 → Euc 2) (G_i : Euc 2 → M),
        0 < r_sq_i ∧ r_sq_i ≤ min (r_ceil (p_b i)) (r_sep_b i / 2) ∧ 0 < δ_xi ∧
        Metric.closedBall (u_b i) δ_xi ⊆ {u : Euc 2 | ‖u‖ < 1 - η_rim / 2 ∧ ∀ j₂ : Fin g, punctureRadius g < ‖u - punctureCenter g j₂‖} ∧
        Disjoint (st.baseMap '' (euc2ProdToEuc4 '' (Metric.closedBall (u_b i) δ_xi ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε_b))))
          K_tor_all ∧
        (∀ u ∈ r2bUnitSq, a_i (r_sq_i • u) ∈ Metric.ball (u_b i) δ_xi ∧ ‖b_i (r_sq_i • u)‖ ≤ 1 + ε_b ∧
          f_sh (p_b i + r_sq_i • u) = st.baseMap (euc2ProdToEuc4 (a_i (r_sq_i • u), b_i (r_sq_i • u)))) ∧
        (∀ u ∈ r2bUnitSq, u ≠ 0 → b_i (r_sq_i • u) ≠ 0) ∧
        (f_sh '' r2bClosedSq (p_b i) r_sq_i ⊆ V_stage) ∧
        ContinuousOn G_i r2bUnitSq ∧
        (∀ u ∈ r2bUnitSqBdry, G_i u = st.baseMap (euc2ProdToEuc4 (a_i (r_sq_i • u), (1 + ε_b) • (r2bProjS1 (b_i (r_sq_i • u))).1))) ∧
        Disjoint (G_i '' r2bUnitSq) K_bad_cap ∧
        G_i '' r2bUnitSq ⊆ U_shell ∧
        (∀ u ∈ r2bUnitSq, G_i u ∈ K_MB →
          ∀ v' ∈ Set.Icc (-1 : ℝ) (u 1), G_i (WithLp.toLp 2 ![u 0, v']) ∉ K_bB) := by
    intro i
    have hpi := hpb_props i
    let O_A : Set (Euc 2) := {u : Euc 2 | ‖u‖ < 1 - η_rim / 2} ∩
        ⋂ j₂ : Fin g, {u : Euc 2 | punctureRadius g < ‖u - punctureCenter g j₂‖}
    have hOA_open : IsOpen O_A :=
      (isOpen_lt continuous_norm continuous_const).inter <|
        isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
    obtain ⟨δ₁, hδ₁0, hδ₁_sub⟩ := Metric.isOpen_iff.mp hOA_open (u_b i) ⟨hpi.2.1, Set.mem_iInter.mpr hpi.2.2⟩
    let δ_xi : ℝ := min (δ₁ / 2) (r_bt_min / 4)
    have hδxi0 : 0 < δ_xi := lt_min (half_pos hδ₁0) (by positivity)
    have hcb_sub_OA : Metric.closedBall (u_b i) δ_xi ⊆
        {u : Euc 2 | ‖u‖ < 1 - η_rim / 2 ∧ ∀ j₂ : Fin g, punctureRadius g < ‖u - punctureCenter g j₂‖} := fun u hu => by
      have hmem := hδ₁_sub (Metric.closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hδ₁0)) hu)
      exact ⟨hmem.1, fun j₂ => Set.mem_iInter.mp hmem.2 j₂⟩
    have hcb_sub_A : Metric.closedBall (u_b i) δ_xi ⊆ A := fun u hu =>
      ⟨(hcb_sub_OA hu).1.le, fun j₂ => (hcb_sub_OA hu).2 j₂ |>.le⟩
    have hcb_disj_tor : Disjoint
        (st.baseMap '' (euc2ProdToEuc4 '' (Metric.closedBall (u_b i) δ_xi ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε_b))))
        K_tor_all := by
      rw [Set.disjoint_left]; rintro _ ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩ ht
      obtain ⟨v0, hv0, hvv⟩ := s32c_radial_proj_unit_closedBall v (2 * ε_b) (by positivity) (mem_closedBall_zero_iff.mp hv)
      have hdt : dist (euc2ProdToEuc4 (u, v)) (euc2ProdToEuc4 (u_b i, v0)) ≤ δ_xi + 2 * ε_b :=
        (dist_triangle _ (euc2ProdToEuc4 (u_b i, v)) _).trans (by
          rw [s32c_euc2Prod_dist_u, s32c_euc2Prod_dist_v]
          exact add_le_add (Metric.mem_closedBall.mp hu) hvv)
      have h1 : δ_xi ≤ r_bt_min / 4 := min_le_right _ _
      have h2 : ε_b ≤ r_bt_min / 8 := min_le_right _ _
      have h3 : r_bt_min ≤ r_bt i := hrbt_min_le i
      exact (hbt_sub i (Metric.mem_thickening_iff.mpr ⟨_, ⟨(u_b i, v0), ⟨rfl, hv0⟩, rfl⟩, hdt.trans_lt (by linarith)⟩)).2 ht
    have hCollar_clear : ∀ u ∈ Metric.closedBall (u_b i) δ_xi, ∀ s : ℝ, 1 < s → s ≤ 1 + ε_b → ∀ w : BoundaryS1,
        euc2ProdToEuc4 (u, s • w.1) ∈ st.baseOpenDom ∧
        st.baseMap (euc2ProdToEuc4 (u, s • w.1)) ∉ K_bad_cap ∧
        st.baseMap (euc2ProdToEuc4 (u, s • w.1)) ∉ K_bB ∧
        st.baseMap (euc2ProdToEuc4 (u, s • w.1)) ∉ K_MB ∧
        st.baseMap (euc2ProdToEuc4 (u, s • w.1)) ∈ U_shell := by
      intro u hu s hs1 hsle w
      have hns : ‖s • w.1‖ = s := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1 w, mul_one]
      have hok := hNf_b_ok u (Metric.self_subset_cthickening A (hcb_sub_A hu)) (s • w.1) (by rw [hns]; linarith)
      have hnot_base : st.baseMap (euc2ProdToEuc4 (u, s • w.1)) ∉ K_base := by
        rintro ⟨_, ⟨pH, hpH, rfl⟩, hEq⟩
        have hz_eq := hrinjb (Metric.self_subset_thickening hrinjb0 _ ⟨pH, hpH, rfl⟩) hok.2 hEq
        have hv_eq : pH.2.1 = s • w.1 := by
          simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun z => (euc4ToEuc2Prod z).2) hz_eq
        have hle1 := mem_closedBall_zero_iff.mp pH.2.2
        rw [hv_eq, hns] at hle1; linarith
      have hnot_tor : st.baseMap (euc2ProdToEuc4 (u, s • w.1)) ∉ K_tor_all :=
        Set.disjoint_left.mp hcb_disj_tor ⟨_, ⟨(u, s • w.1), ⟨hu, mem_closedBall_zero_iff.mpr (by rw [hns]; linarith)⟩, rfl⟩, rfl⟩
      have hnot_st : st.baseMap (euc2ProdToEuc4 (u, s • w.1)) ∉ st.toThickened.thickening := by
        rw [st.thickening_eq]; rintro (hb | ht); exact hnot_base hb; exact hnot_tor ht
      refine ⟨hok.1.1, fun hbad => ?_, fun hkb => hok.1.2.2 (Or.inl (Or.inl (Or.inr hkb))),
        fun hmb => hok.1.2.2 (Or.inl (Or.inr hmb)), hVst_sub_U hok.1.2.1⟩
      rcases hVst_bad ⟨hok.1.2.1, hbad⟩ with hk | hst
      · exact hok.1.2.2 (Or.inl (Or.inl (Or.inl hk)))
      · exact hnot_st hst
    -- Lift `hBaseCor` at `u_b i` to uniform radius `1 + ε_b`:
    obtain ⟨H_all, D_out, θ₀, δ_arc, hδa0, hH0, hH1, hHD_av, hHD_sh, hH_noMB, hD_nobB, hArc⟩ :=
      bdyV2_lift_stage_base_corridor_radius st (u₀ := u_b i) hεb0
        (fun s hs1 hsle w => (hCollar_clear (u_b i) (Metric.mem_closedBall_self hδxi0.le) s hs1 hsle w).1)
        (fun s hs1 hsle w => (hCollar_clear (u_b i) (Metric.mem_closedBall_self hδxi0.le) s hs1 hsle w).2)
        (hBaseCor (u_b i) (by linarith [hpi.2.1]) hpi.2.2)
    -- Extract local transverse pullback `(a_i, b_i)` at `p_b i`:
    have hz0 : euc2ProdToEuc4 (u_b i, 0) ∈ st.baseOpenDom :=
      st.base_subset_dom (hAfull_eq ▸ ⟨(u_b i, 0), ⟨hA_sub_full (hub_A i), mem_closedBall_zero_iff.mpr (by simp)⟩, rfl⟩)
    obtain ⟨r_dom, a_i, b_i, hrdom0, ha_c, ha0, hb_c, hb0, hb_cd, hb_bij, hfab⟩ :=
      s32c_local_transverse_pullback st.isOpen_baseOpenDom hz0 st.contMDiffOn_baseMap
        (st.bij_fderiv_baseMap _ hz0) hUf_open (hLens_Uf (hpb_mem i).1) hf_cd (hfb_eq i)
        (hf_base_tr (p_b i) (hpb_mem i).1 (u_b i) (hub_A i).1 (hub_A i).2 (hfb_eq i))
    let Ψ_norm : Euc 2 → BoundaryS1 → M := fun u z => st.baseMap (euc2ProdToEuc4 (u, (1 + ε_b) • z.1))
    have hΨ_cont : ContinuousOn (fun p : Euc 2 × BoundaryS1 => Ψ_norm p.1 p.2) (Metric.ball (u_b i) δ_xi ×ˢ Set.univ) :=
      st.contMDiffOn_baseMap.continuousOn.comp
        (euc2ProdToEuc4CLM.continuous.comp (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).const_smul (1 + ε_b)))).continuousOn
        fun p hp => (hCollar_clear p.1 (Metric.ball_subset_closedBall hp.1) (1 + ε_b) (by linarith) le_rfl p.2).1
    obtain ⟨r_tay, hrt0, hrt_dom, hCap_tay⟩ := bdyV2_transverse_pullback_corridor_cap_sq
      Ψ_norm hδxi0 hΨ_cont
      (fun u hu z => (hCollar_clear u (Metric.ball_subset_closedBall hu) (1 + ε_b) (by linarith) le_rfl z).2)
      hrdom0 ha_c ha0 hb_c hb0 hb_cd hb_bij H_all D_out hδa0 hH0 hH1 hHD_av hHD_sh hH_noMB hD_nobB hArc
    -- Also shrink `r_sq_i` so `‖b_i (r_sq_i • u)‖ ≤ 1 + ε_b` and `f_sh '' r2bClosedSq (p_b i) r_sq_i ⊆ V_stage`:
    obtain ⟨δ_b1, hδb10, hδb1_sub⟩ := Metric.isOpen_iff.mp
      (hb_c.norm.isOpen_inter_preimage Metric.isOpen_ball (isOpen_Iio (a := 1 + ε_b))) 0
      ⟨Metric.mem_ball_self hrdom0, by change ‖b_i 0‖ < 1 + ε_b; rw [hb0, norm_zero]; linarith⟩
    have hVpre_open : IsOpen (U_f ∩ f_sh ⁻¹' V_stage) := hf_cd.continuousOn.isOpen_inter_preimage hUf_open hVst_open
    obtain ⟨δ_V, hδV0, hδV_sub⟩ := Metric.isOpen_iff.mp hVpre_open (p_b i)
      ⟨hLens_Uf (hpb_mem i).1, hSt_sub_V (hfb_eq i ▸ hKbase_sub_st ⟨_, hAfull_eq ▸
        ⟨(u_b i, 0), ⟨hA_sub_full (hub_A i), mem_closedBall_zero_iff.mpr (by simp)⟩, rfl⟩, rfl⟩)⟩
    let r_sq_i : ℝ := min (min r_tay (min (r_ceil (p_b i)) (r_sep_b i / 2))) (min (δ_b1 / 2) (δ_V / 2))
    have hrsq0 : 0 < r_sq_i := lt_min (lt_min hrt0 (lt_min (hrceil_pos _ hpi.1) (half_pos (hrsepb0 i))))
      (lt_min (half_pos hδb10) (half_pos hδV0))
    have hrsq_tay : r_sq_i ≤ r_tay := (min_le_left _ _).trans (min_le_left _ _)
    have hrsq_ceil : r_sq_i ≤ min (r_ceil (p_b i)) (r_sep_b i / 2) := (min_le_left _ _).trans (min_le_right _ _)
    obtain ⟨ha_in, hb_ne, G_i, hG_c, hG_b, hG_av, hG_sh, hG_cor⟩ := hCap_tay r_sq_i hrsq0 hrsq_tay
    have hnorm_sq : ∀ u ∈ r2bUnitSq, ‖r_sq_i • u‖ < min r_dom (min δ_b1 δ_V) := fun u hu => by
      have hnu : ‖u‖ ≤ Real.sqrt 2 := by
        have hsq : ‖u‖ ^ 2 ≤ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          have h0 : u 0 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [hu.1, abs_nonneg (u 0)]
          have h1 : u 1 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [hu.2, abs_nonneg (u 1)]
          simp only [Real.norm_eq_abs, sq_abs]; linarith
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2, norm_nonneg u]
      have hsqrt2 : Real.sqrt 2 < 2 := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
      rw [norm_smul, Real.norm_of_nonneg hrsq0.le]
      have h1 : r_sq_i ≤ δ_b1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have h2 : r_sq_i ≤ δ_V / 2 := (min_le_right _ _).trans (min_le_right _ _)
      refine lt_min ?_ (lt_min ?_ ?_)
      · nlinarith [hrt_dom]
      · nlinarith
      · nlinarith
    refine ⟨r_sq_i, δ_xi, a_i, b_i, G_i, hrsq0, hrsq_ceil, hδxi0, hcb_sub_OA, hcb_disj_tor,
      fun u hu => ?_, hb_ne, ?_, hG_c, hG_b, hG_av, hG_sh, hG_cor⟩
    · have hn := hnorm_sq u hu
      have hdom : r_sq_i • u ∈ Metric.ball (0 : Euc 2) r_dom := by
        rw [Metric.mem_ball, dist_zero_right]; exact hn.trans_le (min_le_left _ _)
      have hb1 : r_sq_i • u ∈ Metric.ball (0 : Euc 2) δ_b1 := by
        rw [Metric.mem_ball, dist_zero_right]; exact hn.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      exact ⟨ha_in u hu, (hδb1_sub hb1).2.le, (hfab _ hdom).2.2⟩
    · rintro _ ⟨q, hq, rfl⟩
      have hu : (r_sq_i)⁻¹ • (q - p_b i) ∈ r2bUnitSq := by
        constructor
        · change |(r_sq_i)⁻¹ * (q 0 - p_b i 0)| ≤ 1
          rw [abs_mul, abs_of_pos (inv_pos.mpr hrsq0), inv_mul_le_iff₀ hrsq0, mul_one]; exact hq.1
        · change |(r_sq_i)⁻¹ * (q 1 - p_b i 1)| ≤ 1
          rw [abs_mul, abs_of_pos (inv_pos.mpr hrsq0), inv_mul_le_iff₀ hrsq0, mul_one]; exact hq.2
      have hq_eq : q = p_b i + r_sq_i • ((r_sq_i)⁻¹ • (q - p_b i)) := by
        rw [smul_smul, mul_inv_cancel₀ hrsq0.ne', one_smul, add_sub_cancel]
      have hqB : q ∈ Metric.ball (p_b i) δ_V := by
        rw [Metric.mem_ball, dist_eq_norm, show q - p_b i = r_sq_i • ((r_sq_i)⁻¹ • (q - p_b i)) by
          rw [smul_smul, mul_inv_cancel₀ hrsq0.ne', one_smul]]
        exact (hnorm_sq _ hu).trans_le ((min_le_right _ _).trans (min_le_right _ _))
      exact (hδV_sub hqB).2
  choose r_sq_b δ_x_b a_b b_b G_b hrsqb0 hrsqb_ceil hδxb0 hcb_OA hcb_disj_tor hfb_sq hbb_ne hfb_V
    hGb_c hGb_b hGb_av hGb_sh hGb_cor using hBaseHit_data
  -- Step 5: Pick `r_lo_b ∈ (0, 1)` below `f_sh '' (parabLens2D \ ⋃ openSq_b)` on `st.baseMap '' (A × {0})` and build `P_base : C(M, M)`!
  let K_b_ext_dom : Set (Euc 2) := parabLens2D \ ⋃ i : Fin N_b, r2bOpenSq (p_b i) (r_sq_b i)
  have hKbext_cpt : IsCompact K_b_ext_dom :=
    isCompact_parabLens2D.diff (isOpen_iUnion fun i =>
      (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.sub continuous_const).abs continuous_const).inter
        (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.sub continuous_const).abs continuous_const))
  have hKbext_img_cpt : IsCompact (f_sh '' K_b_ext_dom) :=
    hKbext_cpt.image_of_continuousOn (hf_cont.mono Set.sdiff_subset)
  obtain ⟨r_tb, hrtb0, hrtb_sub⟩ :=
    ((hA_cpt.prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous).exists_thickening_subset_open
      (st.contMDiffOn_baseMap.continuousOn.isOpen_inter_preimage st.isOpen_baseOpenDom hKbext_img_cpt.isClosed.isOpen_compl)
      (by
        rintro _ ⟨⟨u, _⟩, ⟨hu, rfl⟩, rfl⟩
        refine ⟨st.base_subset_dom (by rw [← hAfull_eq]; exact ⟨(u, 0), ⟨hA_sub_full hu, mem_closedBall_zero_iff.mpr (by simp)⟩, rfl⟩), ?_⟩
        rintro ⟨q, ⟨hqL, hqout⟩, hfq⟩
        have hqS : q ∈ S_base := ⟨hqL, u, hu, hfq⟩
        let i : Fin N_b := eB ⟨q, hqS⟩
        have hpi : p_b i = q := congrArg Subtype.val (eB.symm_apply_apply ⟨q, hqS⟩)
        exact hqout (Set.mem_iUnion.mpr ⟨i, by rw [hpi]; exact ⟨by simpa using hrsqb0 i, by simpa using hrsqb0 i⟩⟩))
  let r_lo_b : ℝ := min (1 / 2 : ℝ) (r_tb / 2)
  have hrlob0 : 0 < r_lo_b := lt_min (by norm_num) (half_pos hrtb0)
  have hrlob1 : r_lo_b < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hno_lo_b : ∀ q ∈ K_b_ext_dom, f_sh q ∉ st.baseMap '' (euc2ProdToEuc4 '' (A ×ˢ {v : Euc 2 | ‖v‖ < r_lo_b})) := by
    rintro q hq ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, hEq⟩
    have hth : euc2ProdToEuc4 (u, v) ∈ Metric.thickening r_tb (euc2ProdToEuc4 '' (A ×ˢ ({(0 : Euc 2)} : Set (Euc 2)))) := by
      refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u, 0), ⟨(u, 0), ⟨hu, rfl⟩, rfl⟩, ?_⟩
      rw [s32c_euc2Prod_dist_v, dist_zero_right]; linarith [show ‖v‖ < r_lo_b from hv, min_le_right (1 / 2 : ℝ) (r_tb / 2)]
    exact (hrtb_sub hth).2 ⟨q, hq, hEq.symm⟩
  have hNfb_sub_dom : euc2ProdToEuc4 '' (Metric.cthickening δ_u A ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε_b)) ⊆ st.baseOpenDom := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩; exact (hNf_b_ok u hu v (mem_closedBall_zero_iff.mp hv)).1.1
  have hNfb_inj : Set.InjOn st.baseMap (euc2ProdToEuc4 '' (Metric.cthickening δ_u A ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε_b))) :=
    hrinjb.mono (by rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩; exact (hNf_b_ok u hu v (mem_closedBall_zero_iff.mp hv)).2)
  obtain ⟨P_base, hPb_out, hPb_push, hPb_box, hPb_clr⟩ := r2b_chart_radial_pushout_box
    st.isOpen_baseOpenDom st.contMDiffOn_baseMap st.bij_fderiv_baseMap hA_cpt hA_ne hδu0 hrlob0 hrlob1 hεb0
    hNfb_sub_dom hNfb_inj
  let B_box_b : Set Euc4 :=
    euc2ProdToEuc4 '' (Metric.cthickening δ_u A ×ˢ {v : Euc 2 | r_lo_b / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + 2 * ε_b})
  have hPb_stay : ∀ y : M, P_base y = y ∨ (y ∈ V_stage ∧ P_base y ∈ V_stage \ (K_keep ∪ K_bB ∪ K_MB)) := fun y => by
    by_cases hy : y ∈ st.baseMap '' B_box_b
    · rcases hy with ⟨z, hzB, rfl⟩
      rcases hzB with ⟨⟨u, v⟩, ⟨hu, hv1, hv2⟩, rfl⟩
      have hyV : st.baseMap (euc2ProdToEuc4 (u, v)) ∈ V_stage := (hNf_b_ok u hu v hv2).1.2.1
      obtain ⟨t, _, htzB, hEq⟩ := hPb_box (euc2ProdToEuc4 (u, v)) ⟨(u, v), ⟨hu, hv1, hv2⟩, rfl⟩
      rcases htzB with ⟨⟨u', v'⟩, ⟨hu', _, hv'2⟩, hz'⟩
      have hok' := (hNf_b_ok u' hu' v' hv'2).1.2
      right; refine ⟨hyV, ?_⟩
      rw [hEq, ← hz']
      exact ⟨hok'.1, fun hbad => hok'.2 (Or.inl hbad)⟩
    · exact Or.inl (hPb_out y hy)
  let f_1 : Euc 2 → M := fun q => P_base (f_sh q)
  have hf1_cont : ContinuousOn f_1 parabLens2D := P_base.continuous.comp_continuousOn hf_cont
  have hf1_cpt : IsCompact (f_1 '' parabLens2D) := isCompact_parabLens2D.image_of_continuousOn hf1_cont
  -- Base-square closed cylinder union `K_base_sq` (compact and disjoint from `K_tor_all`!):
  let K_base_sq : Set M := ⋃ i : Fin N_b,
    st.baseMap '' (euc2ProdToEuc4 '' (Metric.closedBall (u_b i) (δ_x_b i) ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε_b)))
  have hKbasesq_cpt : IsCompact K_base_sq := isCompact_iUnion fun i =>
    (((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image euc2ProdToEuc4CLM.continuous).image_of_continuousOn
      (st.contMDiffOn_baseMap.continuousOn.mono fun _ ⟨⟨u, v⟩, ⟨hu, hv⟩, hEq⟩ => by
        rw [← hEq]; exact (hNf_b_ok u (Metric.self_subset_cthickening A ⟨(hcb_OA i hu).1.le, fun j₂ => (hcb_OA i hu).2 j₂ |>.le⟩) v
          (mem_closedBall_zero_iff.mp hv)).1.1)
  have hKbasesq_disj_tor : Disjoint K_base_sq K_tor_all :=
    Set.disjoint_iUnion_left.mpr hcb_disj_tor
  have hf1_on_bsq : ∀ i : Fin N_b, ∀ q ∈ r2bClosedSq (p_b i) (r_sq_b i), f_1 q ∈ K_base_sq := by
    intro i q hq
    let u : Euc 2 := (r_sq_b i)⁻¹ • (q - p_b i)
    have hu : u ∈ r2bUnitSq := ⟨by
      change |(r_sq_b i)⁻¹ * (q 0 - p_b i 0)| ≤ 1
      rw [abs_mul, abs_of_pos (inv_pos.mpr (hrsqb0 i)), inv_mul_le_iff₀ (hrsqb0 i), mul_one]; exact hq.1,
      by
      change |(r_sq_b i)⁻¹ * (q 1 - p_b i 1)| ≤ 1
      rw [abs_mul, abs_of_pos (inv_pos.mpr (hrsqb0 i)), inv_mul_le_iff₀ (hrsqb0 i), mul_one]; exact hq.2⟩
    have hq_eq : q = p_b i + r_sq_b i • u := by dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ (hrsqb0 i).ne', one_smul, add_sub_cancel]
    obtain ⟨ha_mem, hb_le, hfq_eq⟩ := hfb_sq i u hu
    rw [← hq_eq] at hfq_eq
    have ha_cb : a_b i (r_sq_b i • u) ∈ Metric.closedBall (u_b i) (δ_x_b i) := Metric.ball_subset_closedBall ha_mem
    have ha_A : a_b i (r_sq_b i • u) ∈ A := ⟨(hcb_OA i ha_cb).1.le, fun j₂ => (hcb_OA i ha_cb).2 j₂ |>.le⟩
    dsimp only [f_1]; rw [hfq_eq]
    by_cases hB : st.baseMap (euc2ProdToEuc4 (a_b i (r_sq_b i • u), b_b i (r_sq_b i • u))) ∈ st.baseMap '' B_box_b
    · rcases hB with ⟨z, hzB, hzEq⟩
      have hz_eq := hNfb_inj
        ⟨(a_b i (r_sq_b i • u), b_b i (r_sq_b i • u)), ⟨Metric.self_subset_cthickening A ha_A, mem_closedBall_zero_iff.mpr (by linarith)⟩, rfl⟩
        (by rcases hzB with ⟨⟨u', v'⟩, ⟨hu', _, hv'2⟩, rfl⟩; exact ⟨(u', v'), ⟨hu', mem_closedBall_zero_iff.mpr hv'2⟩, rfl⟩)
        hzEq.symm
      rw [← hz_eq] at hzB
      obtain ⟨t, _, htzB, hPeq⟩ := hPb_box _ hzB
      rw [hPeq]; simp only [euc4ToEuc2Prod_euc2ProdToEuc4] at htzB ⊢
      rcases htzB with ⟨⟨u', v'⟩, ⟨_, _, hv'2⟩, hz'⟩
      have hu'_eq : u' = a_b i (r_sq_b i • u) := by
        simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun w => (euc4ToEuc2Prod w).1) hz'
      have hv'_eq : v' = t • b_b i (r_sq_b i • u) := by
        simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun w => (euc4ToEuc2Prod w).2) hz'
      exact Set.mem_iUnion.mpr ⟨i, _, ⟨(a_b i (r_sq_b i • u), t • b_b i (r_sq_b i • u)),
        ⟨ha_cb, mem_closedBall_zero_iff.mpr (hv'_eq ▸ hv'2)⟩, rfl⟩, rfl⟩
    · rw [hPb_out _ hB]
      exact Set.mem_iUnion.mpr ⟨i, _, ⟨(a_b i (r_sq_b i • u), b_b i (r_sq_b i • u)),
        ⟨ha_cb, mem_closedBall_zero_iff.mpr (by linarith)⟩, rfl⟩, rfl⟩
  -- `f_1` avoids `K_base` everywhere on `K_b_ext_dom`:
  have hf1_miss_base : ∀ q ∈ K_b_ext_dom, f_1 q ∉ K_base := fun q hq => by
    rintro ⟨_, ⟨pH, hpH, rfl⟩, hEq⟩
    have hpu : (pH.1 : Euc 2) ∈ A_full := ⟨mem_closedBall_zero_iff.mp pH.1.2, hpH⟩
    by_cases hA : (pH.1 : Euc 2) ∈ A
    · exact hPb_clr (f_sh q) (hno_lo_b q hq)
        ⟨_, ⟨(pH.1.1, pH.2.1), ⟨hA, pH.2.2⟩, rfl⟩, hEq⟩
    · -- `(pH.1 : Euc 2) ∈ A_full \ A ⊆ B_guard`! Because `P_base` preserves `u`, `f_sh q` would lie in `B_guard × closedBall 0 (1 + 2*ε_b)`!
      have hBg : (pH.1 : Euc 2) ∈ B_guard := hRim_guard ⟨hpu, hA⟩
      by_cases hB : f_sh q ∈ st.baseMap '' B_box_b
      · rcases hB with ⟨z, hzB, hfz⟩
        obtain ⟨t, ht1, htzB, hPeq⟩ := hPb_box z hzB
        dsimp only [f_1] at hEq
        rw [← hfz, hPeq] at hEq
        have hBig_inj : Set.InjOn st.baseMap
            (euc2ProdToEuc4 '' ((A_full ∪ Metric.cthickening δ_u A) ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε_b))) := by
          refine hrinjb.mono ?_
          rintro _ ⟨⟨u, v⟩, ⟨hu | hu, hv⟩, rfl⟩
          · obtain ⟨v0, hv0, hvv⟩ := s32c_radial_proj_unit_closedBall v (2 * ε_b) (by positivity) (mem_closedBall_zero_iff.mp hv)
            have hε_ri : ε_b ≤ r_inj_b / 8 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
            exact Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u, v0), by rw [← hAfull_eq]; exact ⟨(u, v0), ⟨hu, hv0⟩, rfl⟩, by rw [s32c_euc2Prod_dist_v]; linarith⟩
          · exact (hNf_b_ok u hu v (mem_closedBall_zero_iff.mp hv)).2
        have htz_mem : euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, t • (euc4ToEuc2Prod z).2) ∈
            euc2ProdToEuc4 '' ((A_full ∪ Metric.cthickening δ_u A) ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε_b)) := by
          rcases htzB with ⟨⟨u', v'⟩, ⟨hu', _, hv'2⟩, hze⟩
          exact ⟨(u', v'), ⟨Or.inr hu', mem_closedBall_zero_iff.mpr hv'2⟩, hze⟩
        have hz_eq := hBig_inj
          ⟨(pH.1.1, pH.2.1), ⟨Or.inl hpu, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp pH.2.2])⟩, rfl⟩
          htz_mem hEq
        have hu_eq : (euc4ToEuc2Prod z).1 = pH.1.1 := by
          simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using (congrArg (fun w => (euc4ToEuc2Prod w).1) hz_eq).symm
        rcases hzB with ⟨⟨uz, vz⟩, ⟨_, _, hvz2⟩, rfl⟩
        simp only [euc4ToEuc2Prod_euc2ProdToEuc4] at hu_eq
        rw [hu_eq] at hfz
        exact hBg_ext_miss_f pH.1.1 hBg vz hvz2 ⟨q, hq.1, hfz.symm⟩
      · have hPeq := hPb_out (f_sh q) hB
        dsimp only [f_1] at hEq
        rw [hPeq] at hEq
        exact hBg_ext_miss_f pH.1.1 hBg pH.2.1 (by linarith [mem_closedBall_zero_iff.mp pH.2.2]) ⟨q, hq.1, hEq.symm⟩
  -- `f_1` avoids EVERY torus seam `{Q = 1/16, ‖v‖ ≤ 1}` on ALL of `parabLens2D`:
  have hf1_miss_torSeam : ∀ j₂ : Fin g, ∀ θ φ : BoundaryS1, (θ, φ) ∈ torusPuncturedBdry → ∀ v : ClosedD2,
      st.torusMap j₂ (torusThickMap θ.1 φ.1 v.1) ∉ f_1 '' parabLens2D := by
    rintro j₂ θ φ hbd v ⟨q, hqL, hqEq⟩
    have hmem_tor : st.torusMap j₂ (torusThickMap θ.1 φ.1 v.1) ∈ K_tor_all :=
      Set.mem_iUnion.mpr ⟨j₂, _, ⟨((θ, φ), v), ⟨hbd.ge, trivial⟩, rfl⟩, rfl⟩
    obtain ⟨α, hα⟩ := (st.seamParam j₂).surjective ⟨(θ, φ), hbd⟩
    have hgl := st.seam_glue j₂ ⟨(boundaryS1ToD2 α, v), α.2⟩
    have hparam : (st.seamParam j₂ α).1 = (θ, φ) := congrArg Subtype.val hα
    have hmem_base : st.torusMap j₂ (torusThickMap θ.1 φ.1 v.1) ∈ K_base := by
      have hhd : ‖(punctureCenter g j₂ + punctureRadius g • α.1) - punctureCenter g j₂‖ = punctureRadius g := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (punctureRadius_pos hgp).le, norm_eq_one_of_boundaryS1, mul_one]
      have h0eq : torusThickMap (st.seamParam j₂ α).1.1.1 (st.seamParam j₂ α).1.2.1 v.1 = torusThickMap θ.1 φ.1 v.1 := by
        rw [hparam]
      simp only [boundaryS1ToD2, Subtype.coe_eta] at hgl
      rw [← h0eq, ← hgl]
      exact ⟨_, ⟨(⟨_, mem_closedBall_zero_iff.mpr ((punctureBall_norm_lt_quarter hgp j₂ hhd.le).le.trans (by norm_num))⟩, v),
        punctureSeam_subset_puncturedDiscBase hgp j₂ hhd, rfl⟩, rfl⟩
    by_cases hIn : ∃ i : Fin N_b, q ∈ r2bOpenSq (p_b i) (r_sq_b i)
    · rcases hIn with ⟨i, hi⟩
      exact Set.disjoint_left.mp hKbasesq_disj_tor
        (hf1_on_bsq i q ⟨hi.1.le, hi.2.le⟩) (hqEq ▸ hmem_tor)
    · push Not at hIn
      exact hf1_miss_base q ⟨hqL, fun hm => by rcases Set.mem_iUnion.mp hm with ⟨i, hi⟩; exact hIn i hi⟩
        (hqEq ▸ hmem_base)
  -- `f_1` ALSO hits `K_tor_core` ONLY at `⋃ j₂, S_tor j₂`:
  have hf1_torCore_sub : ∀ q ∈ parabLens2D, f_1 q ∈ K_tor_core → ∃ j₂ : Fin g, q ∈ S_tor j₂ := by
    intro q hqL htc
    by_cases hIn : ∃ i : Fin N_b, q ∈ r2bOpenSq (p_b i) (r_sq_b i)
    · exfalso; rcases hIn with ⟨i, hi⟩
      have hKtc_sub : K_tor_core ⊆ K_tor_all := by
        rintro _ ht; rcases Set.mem_iUnion.mp ht with ⟨j₂, _, ⟨⟨⟨θ, φ⟩, v⟩, ⟨hq, hv⟩, rfl⟩, rfl⟩
        have hv0 : v = 0 := mem_singleton_iff.mp hv
        exact Set.mem_iUnion.mpr ⟨j₂, _, ⟨((θ, φ), ⟨v, by rw [hv0]; simp⟩), ⟨hq, trivial⟩, rfl⟩, rfl⟩
      exact Set.disjoint_left.mp hKbasesq_disj_tor (hf1_on_bsq i q ⟨hi.1.le, hi.2.le⟩) (hKtc_sub htc)
    · push Not at hIn
      by_cases hB : f_sh q ∈ st.baseMap '' B_box_b
      · exfalso; rcases hB with ⟨z, hzB, hfz⟩
        rcases hzB with ⟨⟨uz, vz⟩, ⟨huz, hvz1, hvz2⟩, rfl⟩
        obtain ⟨t, ht1, htzB, hPeq⟩ := hPb_box (euc2ProdToEuc4 (uz, vz)) ⟨(uz, vz), ⟨huz, hvz1, hvz2⟩, rfl⟩
        dsimp only [f_1] at htc; rw [← hfz, hPeq] at htc
        simp only [euc4ToEuc2Prod_euc2ProdToEuc4] at htzB htc
        rcases htzB with ⟨⟨u', v'⟩, ⟨hu', _, hv'2⟩, hz'⟩
        have hu'_eq : u' = uz := by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun w => (euc4ToEuc2Prod w).1) hz'
        have hv'_eq : v' = t • vz := by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun w => (euc4ToEuc2Prod w).2) hz'
        have hnt_le : ‖t • vz‖ ≤ 1 + 2 * ε_b := hv'_eq ▸ hv'2
        have hnt_ge : δ_seam ≤ ‖t • vz‖ := by
          by_cases huA : uz ∈ A
          · have hvz_ge : r_lo_b ≤ ‖vz‖ := by
              by_contra hlt; push Not at hlt
              exact hno_lo_b q ⟨hqL, fun hm => by rcases Set.mem_iUnion.mp hm with ⟨i, hi⟩; exact hIn i hi⟩
                ⟨_, ⟨(uz, vz), ⟨huA, hlt⟩, rfl⟩, hfz⟩
            by_cases hvz_le : ‖vz‖ ≤ 1 + ε_b
            · have hP2 := hPb_push uz huA vz hvz_ge hvz_le
              rw [hP2] at hPeq
              have hEq2 := hNfb_inj
                ⟨(uz, ((1 + ε_b) / ‖vz‖) • vz), ⟨huz, mem_closedBall_zero_iff.mpr (by
                  rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ (by linarith)]; linarith)⟩, rfl⟩
                ⟨(uz, t • vz), ⟨huz, mem_closedBall_zero_iff.mpr hnt_le⟩, rfl⟩ hPeq
              have hveq : t • vz = ((1 + ε_b) / ‖vz‖) • vz := by
                simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using (congrArg (fun w => (euc4ToEuc2Prod w).2) hEq2).symm
              rw [hveq, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ (by linarith)]
              linarith
            · push Not at hvz_le
              rw [norm_smul, Real.norm_of_nonneg (by linarith)]
              nlinarith [hδsm_half]
          · -- `uz ∈ cthickening δ_u A \ A`: either `‖uz‖ > 1 - η_rim/2` (impossible via `B_guard`) or near a puncture seam (`‖vz‖ ≥ δ_seam`)!
            obtain ⟨a, haA, hua⟩ := hcth_dist uz huz
            by_cases hbig : 1 - η_rim / 2 < ‖uz‖
            · exfalso
              have huBg : uz ∈ B_guard := ⟨by linarith, by
                have htri := norm_sub_norm_le uz a
                rw [← dist_eq_norm] at htri
                have hδ_rim : δ_u ≤ η_rim / 4 := (min_le_right _ _).trans (min_le_left _ _)
                linarith [haA.1]⟩
              exact hBg_ext_miss_f uz huBg vz hvz2 ⟨q, hqL, hfz.symm⟩
            · push Not at hbig
              have hex_j : ∃ j₂ : Fin g, ‖uz - punctureCenter g j₂‖ < punctureRadius g := by
                by_contra hall; push Not at hall; exact huA ⟨hbig, hall⟩
              rcases hex_j with ⟨j₂, hj₂⟩
              have hge_sm : δ_seam ≤ ‖vz‖ := by
                by_contra hlt; push Not at hlt
                have hdist_u : dist uz a ≤ δ_u := hua
                have hge_a : punctureRadius g ≤ ‖a - punctureCenter g j₂‖ := haA.2 j₂
                have hrad_lo : punctureRadius g - δ_u ≤ ‖uz - punctureCenter g j₂‖ := by
                  have htri := norm_sub_norm_le (a - punctureCenter g j₂) (uz - punctureCenter g j₂)
                  rw [sub_sub_sub_cancel_right] at htri
                  rw [dist_comm, dist_eq_norm] at hdist_u; linarith
                have hδ_rad : δ_u ≤ punctureRadius g / 2 := (min_le_right _ _).trans (min_le_right _ _)
                have hne_c : uz - punctureCenter g j₂ ≠ 0 := by
                  intro hz; rw [hz, norm_zero] at hrad_lo; linarith [punctureRadius_pos hgp]
                let u_s : Euc 2 := punctureCenter g j₂ +
                  (punctureRadius g / ‖uz - punctureCenter g j₂‖) • (uz - punctureCenter g j₂)
                have hus_mem : u_s ∈ S_seam_u := Set.mem_iUnion.mpr ⟨j₂, by
                  rw [Metric.mem_sphere, dist_eq_norm, show u_s - punctureCenter g j₂ =
                    (punctureRadius g / ‖uz - punctureCenter g j₂‖) • (uz - punctureCenter g j₂) by dsimp only [u_s]; abel,
                    norm_smul, Real.norm_of_nonneg (div_nonneg (punctureRadius_pos hgp).le (norm_nonneg _)), div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hne_c)]⟩
                have hdu_s : dist uz u_s ≤ δ_u := by
                  rw [dist_eq_norm, show uz - u_s = (1 - punctureRadius g / ‖uz - punctureCenter g j₂‖) •
                      (uz - punctureCenter g j₂) by dsimp only [u_s]; module,
                    norm_smul, Real.norm_eq_abs, abs_of_nonpos (by
                      rw [sub_nonpos, one_le_div (norm_pos_iff.mpr hne_c)]; exact hj₂.le),
                    neg_sub, sub_mul, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hne_c), one_mul]
                  linarith
                have hth_sm : euc2ProdToEuc4 (uz, vz) ∈
                    Metric.thickening r_sm (euc2ProdToEuc4 '' (S_seam_u ×ˢ ({(0 : Euc 2)} : Set (Euc 2)))) := by
                  refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u_s, 0), ⟨(u_s, 0), ⟨hus_mem, rfl⟩, rfl⟩, ?_⟩
                  have hdt := (dist_triangle (euc2ProdToEuc4 (uz, vz)) (euc2ProdToEuc4 (u_s, vz)) (euc2ProdToEuc4 (u_s, 0)))
                  rw [s32c_euc2Prod_dist_u, s32c_euc2Prod_dist_v, dist_zero_right] at hdt
                  have h1 : δ_u ≤ δ_seam / 2 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
                  have h2 : δ_seam ≤ r_sm / 4 := min_le_right _ _
                  linarith
                exact (hrsm_sub hth_sm).2 ⟨q, hqL, hfz.symm⟩
              rw [norm_smul, Real.norm_of_nonneg (by linarith)]
              nlinarith [hδsm0]
        exact hNf_b_miss_torCore uz huz (t • vz) hnt_ge hnt_le htc
      · rw [show f_1 q = f_sh q from hPb_out (f_sh q) hB] at htc
        rcases Set.mem_iUnion.mp htc with ⟨j₂, _, ⟨⟨⟨θ, φ⟩, v⟩, ⟨hq, hv⟩, rfl⟩, hEq⟩
        have hv0 : v = 0 := mem_singleton_iff.mp hv; subst hv0
        exact ⟨j₂, hqL, θ, φ, hq, hEq.symm⟩
  -- Step 6: Extract `η_Q j₂ > 0` for each torus `j₂ : Fin g` (from `hf1_miss_torSeam` + `hpt_props`),
  -- pairwise-disjoint open neighborhoods `W_tor j₂ ⊆ V_stage`, and `P_tor j₂ : C(M, M)` + torus square caps!
  have hEx_etaQ_t : ∀ j₂ : Fin g, ∃ η_Q : ℝ, 0 < η_Q ∧ η_Q < 1 / 32 ∧
      (∀ i : Fin (N_t j₂), 1 / 16 + 2 * η_Q < Qfn (θ_t j₂ i, φ_t j₂ i)) ∧
      (∀ θ φ : BoundaryS1, (θ, φ) ∈ torusPunctured2D → Qfn (θ, φ) ≤ 1 / 16 + 2 * η_Q →
        ∀ v : ClosedD2, st.torusMap j₂ (torusThickMap θ.1 φ.1 v.1) ∉ f_1 '' parabLens2D) := fun j₂ => by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
    let mkP : (BoundaryS1 × BoundaryS1) × ClosedD2 → Euc4 := fun p => torusThickMap p.1.1.1 p.1.2.1 p.2.1
    have hmkP_c : Continuous mkP := s32c_torusThickMap_continuous.comp
      ((((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)).comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
    let W_s : Set ((BoundaryS1 × BoundaryS1) × ClosedD2) :=
      mkP ⁻¹' (st.torusOpenDom j₂ ∩ st.torusMap j₂ ⁻¹' (f_1 '' parabLens2D)ᶜ)
    have hWs_open : IsOpen W_s :=
      ((st.contMDiffOn_torusMap j₂).continuousOn.isOpen_inter_preimage (st.isOpen_torusOpenDom j₂)
        hf1_cpt.isClosed.isOpen_compl).preimage hmkP_c
    let S_bad : Set ((BoundaryS1 × BoundaryS1) × ClosedD2) := {p | (1 / 16 : ℝ) ≤ Qfn p.1} ∩ W_sᶜ
    have hSbad_cpt : IsCompact S_bad := isCompact_univ.of_isClosed_subset
      ((isClosed_le continuous_const (hQfn_c.comp continuous_fst)).inter hWs_open.isClosed_compl) (Set.subset_univ _)
    have hq_min_hits : ∃ η_h : ℝ, 0 < η_h ∧ ∀ i : Fin (N_t j₂), 1 / 16 + 2 * η_h < Qfn (θ_t j₂ i, φ_t j₂ i) := by
      by_cases hne : (Finset.univ : Finset (Fin (N_t j₂))).Nonempty
      · let m := (Finset.univ.image fun i => Qfn (θ_t j₂ i, φ_t j₂ i) - 1 / 16).min' (hne.image _)
        have hm0 : 0 < m := by
          rw [Finset.lt_min'_iff]; rintro _ hm; rcases Finset.mem_image.mp hm with ⟨i, _, rfl⟩
          linarith [(hpt_props j₂ i).2]
        refine ⟨m / 4, by positivity, fun i => ?_⟩
        have hle : m ≤ Qfn (θ_t j₂ i, φ_t j₂ i) - 1 / 16 :=
          Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
        linarith
      · exact ⟨1 / 64, by norm_num, fun i => (hne ⟨i, Finset.mem_univ i⟩).elim⟩
    obtain ⟨η_h, hηh0, hηh_lt⟩ := hq_min_hits
    by_cases hne : S_bad.Nonempty
    · let imgQ : Set ℝ := (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 => Qfn p.1) '' S_bad
      have himg_cpt : IsCompact imgQ := hSbad_cpt.image (hQfn_c.comp continuous_fst)
      obtain ⟨p_min, hp_min, hp_eq⟩ := himg_cpt.sInf_mem (hne.image _)
      have hgt : (1 / 16 : ℝ) < Qfn p_min.1 := lt_of_le_of_ne hp_min.1 fun hEq =>
        hp_min.2 ⟨st.torus_subset_dom j₂ ⟨p_min, ⟨hEq.symm.ge, trivial⟩, rfl⟩,
          hf1_miss_torSeam j₂ p_min.1.1 p_min.1.2 hEq.symm p_min.2⟩
      let η_Q : ℝ := min (min (1 / 64 : ℝ) η_h) ((Qfn p_min.1 - 1 / 16) / 4)
      refine ⟨η_Q, lt_min (lt_min (by norm_num) hηh0) (by linarith),
        ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by norm_num),
        fun i => by have hle : η_Q ≤ η_h := (min_le_left _ _).trans (min_le_right _ _); linarith [hηh_lt i],
        fun θ φ hq hQle v hmem => ?_⟩
      have hnotW : ((θ, φ), v) ∉ W_s := fun hW => hW.2 hmem
      have hmin_le : Qfn p_min.1 ≤ Qfn (θ, φ) := by
        dsimp only at hp_eq; rw [hp_eq]
        exact csInf_le himg_cpt.bddBelow ⟨((θ, φ), v), ⟨hq, hnotW⟩, rfl⟩
      linarith [min_le_right (min (1 / 64 : ℝ) η_h) ((Qfn p_min.1 - 1 / 16) / 4)]
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      let η_Q : ℝ := min (1 / 64 : ℝ) η_h
      refine ⟨η_Q, lt_min (by norm_num) hηh0, (min_le_left _ _).trans_lt (by norm_num),
        fun i => by linarith [hηh_lt i, min_le_right (1 / 64 : ℝ) η_h],
        fun θ φ hq _ v hmem => Set.eq_empty_iff_forall_notMem.mp hne ((θ, φ), v) ⟨hq, fun hW => hW.2 hmem⟩⟩
  choose η_Q hηQ0 hηQ32 hηQ_hits hηQ_miss using hEx_etaQ_t
  -- Compact trimmed tori `K_trim j₂` are pairwise disjoint and avoid `K_keep ∪ K_bB ∪ K_MB ∪ K_base ∪ K_base_sq`:
  let K_trim (j₂ : Fin g) : Set M :=
    st.torusMap j₂ '' (mkT '' ({q : BoundaryS1 × BoundaryS1 | 1 / 16 + η_Q j₂ / 2 ≤ Qfn q} ×ˢ ClosedD2))
  have hKtrim_cpt : ∀ j₂ : Fin g, IsCompact (K_trim j₂) := fun j₂ => by
    have hS : IsCompact {q : BoundaryS1 × BoundaryS1 | 1 / 16 + η_Q j₂ / 2 ≤ Qfn q} :=
      isCompact_univ.of_isClosed_subset (isClosed_le continuous_const hQfn_c) (Set.subset_univ _)
    exact ((hS.prod (isCompact_closedBall (0 : Euc 2) 1)).image hmkT_c).image_of_continuousOn
      ((st.contMDiffOn_torusMap j₂).continuousOn.mono fun _ ⟨⟨q, v⟩, ⟨hq, hv⟩, hEq⟩ =>
        st.torus_subset_dom j₂ ⟨(q, ⟨v, hv⟩), ⟨by show (1 / 16 : ℝ) ≤ Qfn q; linarith [show 1 / 16 + η_Q j₂ / 2 ≤ Qfn q from hq, hηQ0 j₂], trivial⟩, hEq⟩)
  -- Separate `K_trim j₂` (`j₂ : Fin g`) by pairwise-disjoint open `W_tor j₂ ⊆ V_stage` avoiding
  -- `K_keep ∪ K_bB ∪ K_MB ∪ K_base ∪ K_base_sq ∪ (⋃ j₃ ≠ j₂, K_tor j₃)`:
  have hWtor_ex : ∃ W_tor : Fin g → Set M,
      (∀ j₂, IsOpen (W_tor j₂)) ∧
      (∀ j₂, K_trim j₂ ⊆ W_tor j₂) ∧
      (∀ j₂, W_tor j₂ ⊆ V_stage) ∧
      (∀ j₂, Disjoint (W_tor j₂) (K_keep ∪ K_bB ∪ K_MB ∪ K_base ∪ K_base_sq)) ∧
      (∀ j₂ j₃ : Fin g, j₂ ≠ j₃ → Disjoint (W_tor j₂) (st.torusMap j₃ '' modelPuncturedTorus4D)) ∧
      Pairwise fun j₂ j₃ : Fin g => Disjoint (W_tor j₂) (W_tor j₃) := by
    let K_forb (j₂ : Fin g) : Set M :=
      (K_keep ∪ K_bB ∪ K_MB ∪ K_base ∪ K_base_sq) ∪ V_stageᶜ ∪
        ⋃ j₃ : {j₃ : Fin g // j₃ ≠ j₂}, st.torusMap j₃.1 '' modelPuncturedTorus4D
    have hKforb_cl : ∀ j₂, IsClosed (K_forb j₂) := fun j₂ =>
      (((((hKkeep_cl.union hKbB_cl).union hKMB_cl).union hKbase_cpt.isClosed).union hKbasesq_cpt.isClosed).union
        hVst_open.isClosed_compl).union
        (isClosed_iUnion_of_finite fun j₃ => (v0_isCompact_modelPuncturedTorus4D.image_of_continuousOn
          ((st.contMDiffOn_torusMap j₃.1).continuousOn.mono (st.torus_subset_dom j₃.1))).isClosed)
    have hKtrim_disj_forb : ∀ j₂, Disjoint (K_trim j₂) (K_forb j₂) := fun j₂ => by
      rw [Set.disjoint_left]; rintro y ⟨_, ⟨⟨⟨θ, φ⟩, v⟩, ⟨hq, hv⟩, rfl⟩, rfl⟩ hF
      have hq16 : (1 / 16 : ℝ) < Qfn (θ, φ) := by linarith [show 1 / 16 + η_Q j₂ / 2 ≤ Qfn (θ, φ) from hq, hηQ0 j₂]
      have hmod : torusThickMap θ.1 φ.1 v ∈ modelPuncturedTorus4D := ⟨((θ, φ), ⟨v, hv⟩), ⟨hq16.le, trivial⟩, rfl⟩
      have hst : st.torusMap j₂ (torusThickMap θ.1 φ.1 v) ∈ st.toThickened.thickening := by
        rw [st.thickening_eq]; exact Or.inr (Set.mem_iUnion.mpr ⟨j₂, _, hmod, rfl⟩)
      rcases hF with ((((((hk | hkb) | hmb) | hb) | hbsq) | hnV) | hot)
      · exact Set.disjoint_left.mp hOpen_disj ⟨hst, bdyV2_stage_torusPt_not_bdry' st j₂ hmod⟩ (Or.inl hk)
      · exact Set.disjoint_left.mp hOpen_disj ⟨hst, bdyV2_stage_torusPt_not_bdry' st j₂ hmod⟩ (Or.inr hkb)
      · exact Set.disjoint_left.mp hVst_disj_MB (hSt_sub_V hst) hmb
      · exact bdyV2_stage_torusPt_not_base st j₂ hq16 ⟨v, hv⟩ hb
      · exact Set.disjoint_left.mp hKbasesq_disj_tor hbsq (Set.mem_iUnion.mpr ⟨j₂, _, hmod, rfl⟩)
      · exact hnV (hSt_sub_V hst)
      · rcases Set.mem_iUnion.mp hot with ⟨⟨j₃, hj₃⟩, h3⟩
        exact Set.disjoint_left.mp (st.torus_pw_disjoint hj₃.symm) ⟨_, hmod, rfl⟩ h3
    have hRad : ∀ j₂ : Fin g, ∃ r_w > 0, Metric.thickening r_w (K_trim j₂) ⊆ (K_forb j₂)ᶜ := fun j₂ =>
      (hKtrim_cpt j₂).exists_thickening_subset_open (hKforb_cl j₂).isOpen_compl
        fun y hy hf => Set.disjoint_left.mp (hKtrim_disj_forb j₂) hy hf
    choose r_w hrw0 hrw_sub using hRad
    have hPair : ∀ j₂ j₃ : Fin g, j₂ ≠ j₃ → ∃ d > 0, ∀ x ∈ K_trim j₂, ∀ y ∈ K_trim j₃, d ≤ dist x y := fun j₂ j₃ hne =>
      bdyV2_exists_pos_dist_compact_closed (hKtrim_cpt j₂) (hKtrim_cpt j₃).isClosed (by
        rw [Set.disjoint_left]; rintro y hy2 hy3
        exact Set.disjoint_left.mp (hKtrim_disj_forb j₂) hy2
          (Or.inr (Set.mem_iUnion.mpr ⟨⟨j₃, hne.symm⟩, by
            rcases hy3 with ⟨_, ⟨⟨⟨θ, φ⟩, v⟩, ⟨hq, hv⟩, rfl⟩, rfl⟩
            exact ⟨_, ⟨((θ, φ), ⟨v, hv⟩), ⟨by show (1 / 16 : ℝ) ≤ Qfn (θ, φ); linarith [show 1 / 16 + η_Q j₃ / 2 ≤ Qfn (θ, φ) from hq, hηQ0 j₃], trivial⟩, rfl⟩, rfl⟩⟩)))
    have hShrink : ∀ j₂ : Fin g, ∃ r_f > 0, r_f ≤ r_w j₂ ∧
        ∀ j₃ : Fin g, j₃ ≠ j₂ → ∀ x ∈ K_trim j₂, ∀ y ∈ K_trim j₃, 3 * r_f ≤ dist x y := fun j₂ => by
      by_cases hne : (Finset.univ.erase j₂).Nonempty
      · obtain ⟨d₀, hd₀0, hd₀⟩ := bdyV2_exists_pos_dist_compact_closed (hKtrim_cpt j₂)
          (isClosed_iUnion_of_finite fun j₃ : {j₃ : Fin g // j₃ ≠ j₂} => (hKtrim_cpt j₃.1).isClosed)
          (Set.disjoint_iUnion_right.mpr fun ⟨j₃, hne'⟩ => (hKtrim_disj_forb j₂).mono_right fun y hy =>
            Or.inr (Set.mem_iUnion.mpr ⟨⟨j₃, hne'⟩, by
              rcases hy with ⟨_, ⟨⟨⟨θ, φ⟩, v⟩, ⟨hq, hv⟩, rfl⟩, rfl⟩
              exact ⟨_, ⟨((θ, φ), ⟨v, hv⟩), ⟨by show (1 / 16 : ℝ) ≤ Qfn (θ, φ); linarith [show 1 / 16 + η_Q j₃ / 2 ≤ Qfn (θ, φ) from hq, hηQ0 j₃], trivial⟩, rfl⟩, rfl⟩⟩))
        refine ⟨min (r_w j₂) (d₀ / 3), lt_min (hrw0 j₂) (by positivity), min_le_left _ _, fun j₃ hj₃ x hx y hy => ?_⟩
        have hle := hd₀ x hx y (Set.mem_iUnion.mpr ⟨⟨j₃, hj₃⟩, hy⟩)
        linarith [min_le_right (r_w j₂) (d₀ / 3)]
      · refine ⟨r_w j₂, hrw0 j₂, le_rfl, fun j₃ hj₃ => (hne ⟨j₃, Finset.mem_erase.mpr ⟨hj₃, Finset.mem_univ j₃⟩⟩).elim⟩
    choose r_f hrf0 hrf_le hrf_sep using hShrink
    refine ⟨fun j₂ => Metric.thickening (r_f j₂) (K_trim j₂),
      fun _ => Metric.isOpen_thickening,
      fun j₂ => Metric.self_subset_thickening (hrf0 j₂) _,
      fun j₂ y hy => by
        by_contra hnotV
        exact hrw_sub j₂ (Metric.thickening_mono (hrf_le j₂) _ hy) (Or.inl (Or.inr hnotV)),
      fun j₂ => Set.disjoint_left.mpr fun y hy hK =>
        hrw_sub j₂ (Metric.thickening_mono (hrf_le j₂) _ hy) (Or.inl (Or.inl hK)),
      fun j₂ j₃ hne => Set.disjoint_left.mpr fun y hy h3 =>
        hrw_sub j₂ (Metric.thickening_mono (hrf_le j₂) _ hy) (Or.inr (Set.mem_iUnion.mpr ⟨⟨j₃, hne.symm⟩, h3⟩)),
      fun j₂ j₃ hne => Set.disjoint_left.mpr fun y hy2 hy3 => by
        obtain ⟨x₂, hx₂, hd₂⟩ := Metric.mem_thickening_iff.mp hy2
        obtain ⟨x₃, hx₃, hd₃⟩ := Metric.mem_thickening_iff.mp hy3
        have h1 : 3 * r_f j₂ ≤ dist x₂ x₃ := hrf_sep j₂ j₃ hne.symm x₂ hx₂ x₃ hx₃
        have h2 : 3 * r_f j₃ ≤ dist x₃ x₂ := hrf_sep j₃ j₂ hne x₃ hx₃ x₂ hx₂
        have htri : dist x₂ x₃ ≤ dist x₂ y + dist y x₃ := dist_triangle x₂ y x₃
        rw [dist_comm x₂ y] at htri; rw [dist_comm x₃ x₂] at h2
        linarith [hrf0 j₂, hrf0 j₃]⟩
  obtain ⟨W_tor, hWtor_open, hKtrim_W, hWtor_V, hWtor_disj, hWtor_other, hWtor_pw⟩ := hWtor_ex
  -- For each torus `j₂ : Fin g`, build `P_tor j₂ : C(M, M)` (supported in `W_tor j₂`) + torus square caps!
  have hTorPush_each : ∀ j₂ : Fin g,
      ∃ (P_j : C(M, M)) (r_sq_t : Fin (N_t j₂) → ℝ) (G_t : Fin (N_t j₂) → Euc 2 → M),
        (∀ y : M, P_j y = y ∨ (y ∈ W_tor j₂ ∧ P_j y ∈ W_tor j₂)) ∧
        (∀ i : Fin (N_t j₂), 0 < r_sq_t i ∧ r_sq_t i ≤ r_ceil (p_t j₂ i)) ∧
        (∀ i : Fin (N_t j₂), f_sh '' r2bClosedSq (p_t j₂ i) (r_sq_t i) ⊆ W_tor j₂ ∧
          ∀ q ∈ r2bClosedSq (p_t j₂ i) (r_sq_t i), P_base (f_sh q) = f_sh q) ∧
        (∀ q ∈ parabLens2D, (∀ i : Fin (N_t j₂), q ∉ r2bOpenSq (p_t j₂ i) (r_sq_t i)) →
          P_j (f_1 q) ∉ st.torusMap j₂ '' modelPuncturedTorus4D) ∧
        (∀ i : Fin (N_t j₂),
          ContinuousOn (G_t i) r2bUnitSq ∧
          (∀ u ∈ r2bUnitSqBdry, G_t i u = P_j (f_sh (p_t j₂ i + r_sq_t i • u))) ∧
          Disjoint (G_t i '' r2bUnitSq) K_bad_cap ∧
          G_t i '' r2bUnitSq ⊆ U_shell ∧
          (∀ u ∈ r2bUnitSq, G_t i u ∈ K_MB →
            ∀ v' ∈ Set.Icc (-1 : ℝ) (u 1), G_t i (WithLp.toLp 2 ![u 0, v']) ∉ K_bB)) := fun j₂ => by
    -- Choose `ε_t ∈ (0, 1/8)` so `N_full ⊆ thickening (r_inj_t j₂) modelPuncturedTorus4D` and `st.torusMap j₂ '' N_trim ⊆ W_tor j₂`:
    obtain ⟨δ_inj_t, hδinjt0, hδinjt_sub⟩ := (hT2D_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).exists_thickening_subset_open
      (Metric.isOpen_thickening.preimage hmkT_c) (fun p ⟨hq, hv⟩ =>
        Metric.self_subset_thickening (hrinjt0 j₂) modelPuncturedTorus4D ⟨(p.1, ⟨p.2, hv⟩), ⟨hq, trivial⟩, rfl⟩)
    let S_tr : Set (BoundaryS1 × BoundaryS1) := {q | 1 / 16 + η_Q j₂ / 2 ≤ Qfn q}
    have hStr_cpt : IsCompact S_tr := isCompact_univ.of_isClosed_subset (isClosed_le continuous_const hQfn_c) (Set.subset_univ _)
    obtain ⟨δ_wt, hδwt0, hδwt_sub⟩ := (hStr_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).exists_thickening_subset_open
      (((st.contMDiffOn_torusMap j₂).continuousOn.isOpen_inter_preimage (st.isOpen_torusOpenDom j₂) (hWtor_open j₂)).preimage hmkT_c)
      (fun p ⟨hq, hv⟩ => ⟨st.torus_subset_dom j₂ ⟨(p.1, ⟨p.2, hv⟩), ⟨by show (1 / 16 : ℝ) ≤ Qfn p.1; linarith [show 1 / 16 + η_Q j₂ / 2 ≤ Qfn p.1 from hq, hηQ0 j₂], trivial⟩, rfl⟩,
        hKtrim_W j₂ ⟨_, ⟨p, ⟨hq, hv⟩, rfl⟩, rfl⟩⟩)
    let ε_t : ℝ := min (1 / 8 : ℝ) (min (δ_inj_t / 4) (δ_wt / 4))
    have hεt0 : 0 < ε_t := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
    have hεt_half : ε_t < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
    have hNfull_th : mkT '' (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε_t)) ⊆
        Metric.thickening (r_inj_t j₂) modelPuncturedTorus4D := by
      rintro _ ⟨⟨q, v⟩, ⟨hq, hv⟩, rfl⟩
      obtain ⟨v0, hv0, hvv⟩ := s32c_radial_proj_unit_closedBall v (2 * ε_t) (by positivity) (mem_closedBall_zero_iff.mp hv)
      refine hδinjt_sub (Metric.mem_thickening_iff.mpr ⟨(q, v0), ⟨hq, hv0⟩, ?_⟩)
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
      have hε_inj : ε_t ≤ δ_inj_t / 4 := (min_le_right _ _).trans (min_le_left _ _)
      change dist v v0 < δ_inj_t
      linarith
    have hNfull_dom : mkT '' (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε_t)) ⊆ st.torusOpenDom j₂ :=
      hNfull_th.trans (hrinjt_dom j₂)
    have hNfull_inj : Set.InjOn (st.torusMap j₂) (mkT '' (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε_t))) :=
      (hrinjt j₂).mono hNfull_th
    have hNtrim_W : ∀ θ φ : BoundaryS1, 1 / 16 + η_Q j₂ / 2 ≤ Qfn (θ, φ) → ∀ v : Euc 2, ‖v‖ ≤ 1 + 2 * ε_t →
        torusThickMap θ.1 φ.1 v ∈ st.torusOpenDom j₂ ∧ st.torusMap j₂ (torusThickMap θ.1 φ.1 v) ∈ W_tor j₂ := by
      intro θ φ hQ v hv
      obtain ⟨v0, hv0, hvv⟩ := s32c_radial_proj_unit_closedBall v (2 * ε_t) (by positivity) hv
      have hmem : ((θ, φ), v) ∈ Metric.thickening δ_wt (S_tr ×ˢ ClosedD2) :=
        Metric.mem_thickening_iff.mpr ⟨((θ, φ), v0), ⟨hQ, hv0⟩, by
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
          have hε_wt : ε_t ≤ δ_wt / 4 := (min_le_right _ _).trans (min_le_right _ _)
          change dist v v0 < δ_wt
          linarith⟩
      exact hδwt_sub hmem
    have hTorCollar_clear : ∀ θ φ : BoundaryS1, 1 / 16 + η_Q j₂ / 2 ≤ Qfn (θ, φ) →
        ∀ s : ℝ, 1 < s → s ≤ 1 + ε_t → ∀ w : BoundaryS1,
          torusThickMap θ.1 φ.1 (s • w.1) ∈ st.torusOpenDom j₂ ∧
          st.torusMap j₂ (torusThickMap θ.1 φ.1 (s • w.1)) ∉ K_bad_cap ∧
          st.torusMap j₂ (torusThickMap θ.1 φ.1 (s • w.1)) ∉ K_bB ∧
          st.torusMap j₂ (torusThickMap θ.1 φ.1 (s • w.1)) ∉ K_MB ∧
          st.torusMap j₂ (torusThickMap θ.1 φ.1 (s • w.1)) ∈ U_shell := by
      intro θ φ hQ s hs1 hsle w
      have hns : ‖s • w.1‖ = s := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1 w, mul_one]
      have hok := hNtrim_W θ φ hQ (s • w.1) (by rw [hns]; linarith)
      have hnot_self : st.torusMap j₂ (torusThickMap θ.1 φ.1 (s • w.1)) ∉ st.torusMap j₂ '' modelPuncturedTorus4D := by
        rintro ⟨_, ⟨⟨⟨θ', φ'⟩, v'⟩, ⟨hq', _⟩, rfl⟩, hEq⟩
        have hz_eq := hNfull_inj
          ⟨((θ', φ'), v'.1), ⟨hq', mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp v'.2])⟩, rfl⟩
          ⟨((θ, φ), s • w.1), ⟨by show (1 / 16 : ℝ) ≤ Qfn (θ, φ); linarith [hηQ0 j₂], mem_closedBall_zero_iff.mpr (by rw [hns]; linarith)⟩, rfl⟩ hEq
        have hb1 : -4 < v'.1 0 ∧ -4 < v'.1 1 :=
          ⟨by linarith [(abs_le.mp (show |v'.1 0| ≤ 1 by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le v'.1 0).trans (mem_closedBall_zero_iff.mp v'.2))).1],
           by linarith [(abs_le.mp (show |v'.1 1| ≤ 1 by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le v'.1 1).trans (mem_closedBall_zero_iff.mp v'.2))).1]⟩
        have hb2 : -4 < (s • w.1) 0 ∧ -4 < (s • w.1) 1 :=
          ⟨by linarith [(abs_le.mp (show |(s • w.1) 0| ≤ 2 by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (s • w.1) 0).trans (by rw [hns]; linarith))).1],
           by linarith [(abs_le.mp (show |(s • w.1) 1| ≤ 2 by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (s • w.1) 1).trans (by rw [hns]; linarith))).1]⟩
        have hu1 := r2bTorusUnpack_torusThickMap (θ := θ') (φ := φ') hb1.1 hb1.2
        have hu2 := r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ) hb2.1 hb2.2
        dsimp only [mkT] at hz_eq
        have hveq : v'.1 = s • w.1 := by rw [← hu1.2.1, hz_eq, hu2.2.1]
        have hle1 := mem_closedBall_zero_iff.mp v'.2
        rw [hveq, hns] at hle1; linarith
      have hnot_st : st.torusMap j₂ (torusThickMap θ.1 φ.1 (s • w.1)) ∉ st.toThickened.thickening := by
        rw [st.thickening_eq]; rintro (hb | ht)
        · exact Set.disjoint_left.mp (hWtor_disj j₂) hok.2 (Or.inl (Or.inr hb))
        · rcases Set.mem_iUnion.mp ht with ⟨j₃, hj₃⟩
          by_cases h32 : j₃ = j₂
          · subst h32; exact hnot_self hj₃
          · exact Set.disjoint_left.mp (hWtor_other j₂ j₃ (Ne.symm h32)) hok.2 hj₃
      refine ⟨hok.1, fun hbad => ?_,
        fun hkb => Set.disjoint_left.mp (hWtor_disj j₂) hok.2 (Or.inl (Or.inl (Or.inl (Or.inr hkb)))),
        fun hmb => Set.disjoint_left.mp (hWtor_disj j₂) hok.2 (Or.inl (Or.inl (Or.inr hmb))),
        hVst_sub_U (hWtor_V j₂ hok.2)⟩
      rcases hVst_bad ⟨hWtor_V j₂ hok.2, hbad⟩ with hk | hst
      · exact Set.disjoint_left.mp (hWtor_disj j₂) hok.2 (Or.inl (Or.inl (Or.inl (Or.inl hk))))
      · exact hnot_st hst
    -- Compact base-pushout support `st.baseMap '' B_box_b` is closed and avoids `K_tpts` (since `K_tpts ⊆ K_base_avoid`):
    have hBbox_cpt : IsCompact (st.baseMap '' B_box_b) := by
      have hcth_cpt : IsCompact (Metric.cthickening δ_u A) := by
        obtain ⟨R0, hR0⟩ := hA_cpt.isBounded.subset_closedBall (0 : Euc 2)
        refine (isCompact_closedBall (0 : Euc 2) (R0 + δ_u + 1)).of_isClosed_subset Metric.isClosed_cthickening fun u hu => ?_
        obtain ⟨a, ha, hua⟩ := hcth_dist u hu
        have haR : ‖a‖ ≤ R0 := mem_closedBall_zero_iff.mp (hR0 ha)
        have htri := norm_sub_norm_le u a
        rw [← dist_eq_norm] at htri; rw [mem_closedBall_zero_iff]; linarith
      have hVann : IsCompact {v : Euc 2 | r_lo_b / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + 2 * ε_b} :=
        (isCompact_closedBall (0 : Euc 2) (1 + 2 * ε_b)).of_isClosed_subset
          ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
          fun _ h => mem_closedBall_zero_iff.mpr h.2
      exact ((hcth_cpt.prod hVann).image euc2ProdToEuc4CLM.continuous).image_of_continuousOn
        (st.contMDiffOn_baseMap.continuousOn.mono fun _ ⟨⟨u, v⟩, ⟨hu, _, hv2⟩, hEq⟩ => by
          rw [← hEq]; exact (hNf_b_ok u hu v hv2).1.1)
    -- Pairwise-disjoint separation radii for torus hits `p_t j₂`:
    obtain ⟨r_sep_t, hrsept0, _, hrsept_pw⟩ :=
      s32c_exists_disjoint_radii_in_open (hpt_inj j₂) isOpen_parabLensInt2D (fun i => (hpt_props j₂ i).1)
    -- Extract `(r_sq_t i, G_t i)` for each torus hit `i : Fin (N_t j₂)`:
    have hTorHit_data : ∀ i : Fin (N_t j₂),
        ∃ (r_sq_i : ℝ) (a_i b_i : Euc 2 → Euc 2) (G_i : Euc 2 → M),
          0 < r_sq_i ∧ r_sq_i ≤ min (r_ceil (p_t j₂ i)) (r_sep_t i / 2) ∧
          (f_sh '' r2bClosedSq (p_t j₂ i) r_sq_i ⊆ W_tor j₂) ∧
          (∀ q ∈ r2bClosedSq (p_t j₂ i) r_sq_i, P_base (f_sh q) = f_sh q) ∧
          (∀ u ∈ r2bUnitSq,
            1 / 16 + η_Q j₂ ≤ Qfn (s32cRotS1 (a_i (r_sq_i • u) 0) (θ_t j₂ i), s32cRotS1 (a_i (r_sq_i • u) 1) (φ_t j₂ i)) ∧
            ‖b_i (r_sq_i • u)‖ ≤ 1 + ε_t ∧
            f_sh (p_t j₂ i + r_sq_i • u) = st.torusMap j₂ (torusThickMap
              (s32cRotS1 (a_i (r_sq_i • u) 0) (θ_t j₂ i)).1 (s32cRotS1 (a_i (r_sq_i • u) 1) (φ_t j₂ i)).1 (b_i (r_sq_i • u)))) ∧
          (∀ u ∈ r2bUnitSq, u ≠ 0 → b_i (r_sq_i • u) ≠ 0) ∧
          ContinuousOn G_i r2bUnitSq ∧
          (∀ u ∈ r2bUnitSqBdry, G_i u = st.torusMap j₂ (torusThickMap
            (s32cRotS1 (a_i (r_sq_i • u) 0) (θ_t j₂ i)).1 (s32cRotS1 (a_i (r_sq_i • u) 1) (φ_t j₂ i)).1
            ((1 + ε_t) • (r2bProjS1 (b_i (r_sq_i • u))).1))) ∧
          Disjoint (G_i '' r2bUnitSq) K_bad_cap ∧
          G_i '' r2bUnitSq ⊆ U_shell ∧
          (∀ u ∈ r2bUnitSq, G_i u ∈ K_MB →
            ∀ v' ∈ Set.Icc (-1 : ℝ) (u 1), G_i (WithLp.toLp 2 ![u 0, v']) ∉ K_bB) := by
      intro i
      let θ₀ := θ_t j₂ i; let φ₀ := φ_t j₂ i
      have hQ0 : 1 / 16 + 2 * η_Q j₂ < Qfn (θ₀, φ₀) := hηQ_hits j₂ i
      have hVang_open : IsOpen {u : Euc 2 | 1 / 16 + η_Q j₂ < Qfn (s32cRotS1 (u 0) θ₀, s32cRotS1 (u 1) φ₀)} :=
        isOpen_lt continuous_const (hQfn_c.comp
          (((s32cRotS1_continuous θ₀).comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).prodMk
            ((s32cRotS1_continuous φ₀).comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)))
      obtain ⟨δ_x, hδx0, hδx_sub⟩ := Metric.isOpen_iff.mp hVang_open 0
        (by simpa [s32cRotS1, rotAngle2D_zero] using show 1 / 16 + η_Q j₂ < Qfn (θ₀, φ₀) by linarith [hηQ0 j₂])
      -- Lift `hTorCor` at `(θ₀, φ₀)` to uniform radius `1 + ε_t`:
      obtain ⟨H_all, D_out, θ_c, δ_arc, hδa0, hH0, hH1, hHD_av, hHD_sh, hH_noMB, hD_nobB, hArc⟩ :=
        bdyV2_lift_stage_torus_corridor_radius st j₂ hεt0
          (fun s hs1 hsle w => (hTorCollar_clear θ₀ φ₀ (by linarith [hηQ0 j₂]) s hs1 hsle w).1)
          (fun s hs1 hsle w => (hTorCollar_clear θ₀ φ₀ (by linarith [hηQ0 j₂]) s hs1 hsle w).2)
          (hTorCor j₂ θ₀ φ₀ (hqt_mem j₂ i))
      -- Local chart `st.torusMap j₂ ∘ r2bTorusLocalMap θ₀ φ₀`:
      let U_loc : Set Euc4 := (r2bTorusLocalMap θ₀ φ₀) ⁻¹' st.torusOpenDom j₂
      have hUloc_open : IsOpen U_loc := (st.isOpen_torusOpenDom j₂).preimage (contDiff_r2bTorusLocalMap θ₀ φ₀).continuous
      have h0_loc : euc2ProdToEuc4 ((0 : Euc 2), 0) ∈ U_loc := by
        change r2bTorusLocalMap θ₀ φ₀ (euc2ProdToEuc4 (0, 0)) ∈ st.torusOpenDom j₂
        rw [r2bTorusLocalMap_zero_left]
        exact st.torus_subset_dom j₂ ⟨((θ₀, φ₀), ⟨0, by simp⟩), ⟨hqt_mem j₂ i, trivial⟩, rfl⟩
      have hloc_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (st.torusMap j₂ ∘ r2bTorusLocalMap θ₀ φ₀) U_loc :=
        (st.contMDiffOn_torusMap j₂).comp (contDiff_r2bTorusLocalMap θ₀ φ₀).contMDiff.contMDiffOn fun _ hz => hz
      have hloc_bij : Function.Bijective (fderiv ℝ (chartAt Euc4 ((st.torusMap j₂ ∘ r2bTorusLocalMap θ₀ φ₀)
          (euc2ProdToEuc4 ((0 : Euc 2), 0))) ∘ (st.torusMap j₂ ∘ r2bTorusLocalMap θ₀ φ₀))
          (euc2ProdToEuc4 ((0 : Euc 2), 0))) := by
        have hz0_eq : euc2ProdToEuc4 ((0 : Euc 2), 0) = (0 : Euc4) := by ext k; fin_cases k <;> rfl
        rw [hz0_eq]
        set e := chartAt Euc4 (st.torusMap j₂ (r2bTorusLocalMap θ₀ φ₀ 0))
        have he_on : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e e.source :=
          contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _)
        have heG_diff : DifferentiableAt ℝ (e ∘ st.torusMap j₂) (r2bTorusLocalMap θ₀ φ₀ 0) :=
          (contMDiffAt_iff_contDiffAt.mp
            ((he_on.contMDiffAt (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
              ((st.contMDiffOn_torusMap j₂).contMDiffAt ((st.isOpen_torusOpenDom j₂).mem_nhds (hz0_eq ▸ h0_loc))))).differentiableAt (by simp)
        have hcomp : fderiv ℝ (e ∘ (st.torusMap j₂ ∘ r2bTorusLocalMap θ₀ φ₀)) 0 =
            (fderiv ℝ (e ∘ st.torusMap j₂) (r2bTorusLocalMap θ₀ φ₀ 0)).comp (fderiv ℝ (r2bTorusLocalMap θ₀ φ₀) 0) :=
          fderiv_comp (0 : Euc4) heG_diff ((contDiff_r2bTorusLocalMap θ₀ φ₀).contDiffAt.differentiableAt (by simp))
        change Function.Bijective (fderiv ℝ (e ∘ (st.torusMap j₂ ∘ r2bTorusLocalMap θ₀ φ₀)) 0)
        rw [hcomp]
        exact (st.bij_fderiv_torusMap j₂ _ (hz0_eq ▸ h0_loc)).comp (r2bTorusLocalMap_bij_fderiv_zero θ₀ φ₀)
      have hfp_loc : f_sh (p_t j₂ i) = (st.torusMap j₂ ∘ r2bTorusLocalMap θ₀ φ₀) (euc2ProdToEuc4 (0, 0)) := by
        change f_sh (p_t j₂ i) = st.torusMap j₂ (r2bTorusLocalMap θ₀ φ₀ (euc2ProdToEuc4 (0, 0)))
        rw [r2bTorusLocalMap_zero_left]; exact hft_eq j₂ i
      obtain ⟨r_dom, a_i, b_i, hrdom0, ha_c, ha0, hb_c, hb0, hb_cd, hb_bij, hfab⟩ :=
        s32c_local_transverse_pullback hUloc_open h0_loc hloc_cd hloc_bij
          hUf_open (hLens_Uf (hpt_mem j₂ i).1) hf_cd hfp_loc
          (hf_tor_tr j₂ (p_t j₂ i) (hpt_mem j₂ i).1 θ₀ φ₀ (hqt_mem j₂ i) (hft_eq j₂ i))
      let Ψ_norm : Euc 2 → BoundaryS1 → M := fun u z =>
        st.torusMap j₂ (torusThickMap (s32cRotS1 (u 0) θ₀).1 (s32cRotS1 (u 1) φ₀).1 ((1 + ε_t) • z.1))
      have hΨ_cont : ContinuousOn (fun p : Euc 2 × BoundaryS1 => Ψ_norm p.1 p.2) (Metric.ball (0 : Euc 2) δ_x ×ˢ Set.univ) :=
        (st.contMDiffOn_torusMap j₂).continuousOn.comp
          (s32c_torusThickMap_continuous.comp
            (((continuous_subtype_val.comp ((s32cRotS1_continuous θ₀).comp ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_fst))).prodMk
              (continuous_subtype_val.comp ((s32cRotS1_continuous φ₀).comp ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_fst)))).prodMk
              ((continuous_subtype_val.comp continuous_snd).const_smul (1 + ε_t)))).continuousOn
          fun p hp => (hTorCollar_clear _ _ (by
            have hqp : 1 / 16 + η_Q j₂ < Qfn (s32cRotS1 (p.1 0) θ₀, s32cRotS1 (p.1 1) φ₀) := hδx_sub hp.1
            linarith [hηQ0 j₂]) (1 + ε_t) (by linarith) le_rfl p.2).1
      have hH0' : ∀ z : BoundaryS1, H_all (0, z) = Ψ_norm 0 z := fun z => by
        rw [hH0 z]; simp [Ψ_norm, s32cRotS1, rotAngle2D_zero]
      obtain ⟨r_tay, hrt0, hrt_dom, hCap_tay⟩ := bdyV2_transverse_pullback_corridor_cap_sq
        Ψ_norm hδx0 hΨ_cont
        (fun u hu z => (hTorCollar_clear _ _ (by
          have hqu : 1 / 16 + η_Q j₂ < Qfn (s32cRotS1 (u 0) θ₀, s32cRotS1 (u 1) φ₀) := hδx_sub hu
          linarith [hηQ0 j₂]) (1 + ε_t) (by linarith) le_rfl z).2)
        hrdom0 ha_c ha0 hb_c hb0 hb_cd hb_bij H_all D_out hδa0 hH0' hH1 hHD_av hHD_sh hH_noMB hD_nobB hArc
      obtain ⟨δ_b1, hδb10, hδb1_sub⟩ := Metric.isOpen_iff.mp
        (hb_c.norm.isOpen_inter_preimage Metric.isOpen_ball (isOpen_Iio (a := 1 + ε_t))) 0
        ⟨Metric.mem_ball_self hrdom0, by change ‖b_i 0‖ < 1 + ε_t; rw [hb0, norm_zero]; linarith⟩
      -- Open neighborhood of `p_t j₂ i` mapping into `W_tor j₂ \ st.baseMap '' B_box_b`:
      have hpt_not_Bbox : f_sh (p_t j₂ i) ∉ st.baseMap '' B_box_b := by
        rintro ⟨_, ⟨⟨u, v⟩, ⟨hu, _, hv2⟩, rfl⟩, hEq⟩
        exact (hNf_b_ok u hu v hv2).1.2.2 (Or.inr (Set.mem_iUnion.mpr ⟨j₂, Set.mem_iUnion.mpr ⟨i, by simp [hEq]⟩⟩))
      have hpt_in_W : f_sh (p_t j₂ i) ∈ W_tor j₂ :=
        hKtrim_W j₂ ⟨_, ⟨((θ₀, φ₀), 0), ⟨by show 1 / 16 + η_Q j₂ / 2 ≤ Qfn (θ₀, φ₀); linarith [hηQ0 j₂], by simp⟩, rfl⟩, (hft_eq j₂ i).symm⟩
      obtain ⟨δ_W, hδW0, hδW_sub⟩ := Metric.isOpen_iff.mp
        (hf_cd.continuousOn.isOpen_inter_preimage hUf_open ((hWtor_open j₂).inter hBbox_cpt.isClosed.isOpen_compl))
        (p_t j₂ i) ⟨hLens_Uf (hpt_mem j₂ i).1, hpt_in_W, hpt_not_Bbox⟩
      let r_sq_i : ℝ := min (min r_tay (min (r_ceil (p_t j₂ i)) (r_sep_t i / 2))) (min (δ_b1 / 2) (δ_W / 2))
      have hrsq0 : 0 < r_sq_i := lt_min (lt_min hrt0 (lt_min (hrceil_pos _ (hpt_props j₂ i).1) (half_pos (hrsept0 i))))
        (lt_min (half_pos hδb10) (half_pos hδW0))
      obtain ⟨ha_in, hb_ne, G_i, hG_c, hG_b, hG_av, hG_sh, hG_cor⟩ := hCap_tay r_sq_i hrsq0 ((min_le_left _ _).trans (min_le_left _ _))
      have hnorm_sq : ∀ u ∈ r2bUnitSq, ‖r_sq_i • u‖ < min r_dom (min δ_b1 δ_W) := fun u hu => by
        have hnu : ‖u‖ ≤ Real.sqrt 2 := by
          have hsq : ‖u‖ ^ 2 ≤ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
            have h0 : u 0 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [hu.1, abs_nonneg (u 0)]
            have h1 : u 1 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [hu.2, abs_nonneg (u 1)]
            simp only [Real.norm_eq_abs, sq_abs]; linarith
          nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2, norm_nonneg u]
        have hsqrt2 : Real.sqrt 2 < 2 := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
        rw [norm_smul, Real.norm_of_nonneg hrsq0.le]
        have h0 : r_sq_i ≤ r_tay := (min_le_left _ _).trans (min_le_left _ _)
        have h1 : r_sq_i ≤ δ_b1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
        have h2 : r_sq_i ≤ δ_W / 2 := (min_le_right _ _).trans (min_le_right _ _)
        refine lt_min ?_ (lt_min ?_ ?_)
        · nlinarith [hrt_dom]
        · nlinarith
        · nlinarith
      have hsq_in_W : ∀ q ∈ r2bClosedSq (p_t j₂ i) r_sq_i, f_sh q ∈ W_tor j₂ ∧ f_sh q ∉ st.baseMap '' B_box_b := fun q hq => by
        let u : Euc 2 := (r_sq_i)⁻¹ • (q - p_t j₂ i)
        have hu : u ∈ r2bUnitSq := ⟨by
          change |(r_sq_i)⁻¹ * (q 0 - p_t j₂ i 0)| ≤ 1
          rw [abs_mul, abs_of_pos (inv_pos.mpr hrsq0), inv_mul_le_iff₀ hrsq0, mul_one]; exact hq.1,
          by
          change |(r_sq_i)⁻¹ * (q 1 - p_t j₂ i 1)| ≤ 1
          rw [abs_mul, abs_of_pos (inv_pos.mpr hrsq0), inv_mul_le_iff₀ hrsq0, mul_one]; exact hq.2⟩
        have hqB : q ∈ Metric.ball (p_t j₂ i) δ_W := by
          rw [Metric.mem_ball, dist_eq_norm, show q - p_t j₂ i = r_sq_i • u by
            dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hrsq0.ne', one_smul]]
          exact (hnorm_sq u hu).trans_le ((min_le_right _ _).trans (min_le_right _ _))
        exact (hδW_sub hqB).2
      refine ⟨r_sq_i, a_i, b_i, G_i, hrsq0, (min_le_left _ _).trans (min_le_right _ _),
        fun _ ⟨q, hq, hqe⟩ => hqe ▸ (hsq_in_W q hq).1,
        fun q hq => hPb_out (f_sh q) (hsq_in_W q hq).2,
        fun u hu => ?_, hb_ne, hG_c, hG_b, hG_av, hG_sh, hG_cor⟩
      have hn := hnorm_sq u hu
      have hdom : r_sq_i • u ∈ Metric.ball (0 : Euc 2) r_dom := by
        rw [Metric.mem_ball, dist_zero_right]; exact hn.trans_le (min_le_left _ _)
      have hb1 : r_sq_i • u ∈ Metric.ball (0 : Euc 2) δ_b1 := by
        rw [Metric.mem_ball, dist_zero_right]; exact hn.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hfeq := (hfab _ hdom).2.2
      have hloc_eq : r2bTorusLocalMap θ₀ φ₀ (euc2ProdToEuc4 (a_i (r_sq_i • u), b_i (r_sq_i • u))) =
          torusThickMap (s32cRotS1 (a_i (r_sq_i • u) 0) θ₀).1 (s32cRotS1 (a_i (r_sq_i • u) 1) φ₀).1 (b_i (r_sq_i • u)) := by
        unfold r2bTorusLocalMap; simp only [euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
      exact ⟨(hδx_sub (ha_in u hu)).le, (hδb1_sub hb1).2.le, by simpa [Function.comp_apply, hloc_eq] using hfeq⟩
    choose r_sq_t a_t b_t G_t hrsqt0 hrsqt_ceil hft_W hft_Pb hft_sq hbt_ne hGt_c hGt_b hGt_av hGt_sh hGt_cor using hTorHit_data
    -- Pick `r_lo_t ∈ (0, 1)` below `f_1 '' (parabLens2D \ ⋃ openSq_t)` on `st.torusMap j₂ '' (torusPunctured2D × {0})`!
    let K_t_ext_dom : Set (Euc 2) := parabLens2D \ ⋃ i : Fin (N_t j₂), r2bOpenSq (p_t j₂ i) (r_sq_t i)
    have hKtext_cpt : IsCompact K_t_ext_dom :=
      isCompact_parabLens2D.diff (isOpen_iUnion fun i =>
        (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.sub continuous_const).abs continuous_const).inter
          (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.sub continuous_const).abs continuous_const))
    have hKtext_cl : IsClosed (f_1 '' K_t_ext_dom) :=
      (hKtext_cpt.image_of_continuousOn (hf1_cont.mono Set.sdiff_subset)).isClosed
    have hT0_disj : Disjoint (st.torusMap j₂ '' (mkT '' (torusPunctured2D ×ˢ ({(0 : Euc 2)} : Set (Euc 2)))))
        (f_1 '' K_t_ext_dom) := by
      rw [Set.disjoint_left]; rintro _ ⟨_, ⟨⟨⟨θ, φ⟩, v⟩, ⟨hq, hv⟩, rfl⟩, rfl⟩ ⟨q, ⟨hqL, hqout⟩, hqEq⟩
      have hv0 : v = 0 := mem_singleton_iff.mp hv; subst hv0
      have htc : f_1 q ∈ K_tor_core := hqEq.symm ▸ Set.mem_iUnion.mpr ⟨j₂, _, ⟨((θ, φ), 0), ⟨hq, rfl⟩, rfl⟩, rfl⟩
      obtain ⟨j₃, hqj₃⟩ := hf1_torCore_sub q hqL htc
      have hj32 : j₃ = j₂ := by
        by_contra hne
        rcases hqj₃.2 with ⟨θ₃, φ₃, hq₃, hf₃⟩
        have hq_notB : f_sh q ∉ st.baseMap '' B_box_b := by
          rintro ⟨_, ⟨⟨u, v'⟩, ⟨hu, _, hv'2⟩, rfl⟩, hEq⟩
          let i₃ : Fin (N_t j₃) := eT j₃ ⟨q, hqj₃⟩
          have hp₃ : p_t j₃ i₃ = q := congrArg Subtype.val ((eT j₃).symm_apply_apply ⟨q, hqj₃⟩)
          exact (hNf_b_ok u hu v' hv'2).1.2.2 (Or.inr (Set.mem_iUnion.mpr ⟨j₃, Set.mem_iUnion.mpr ⟨i₃, by simp [hp₃, hEq]⟩⟩))
        have hf1_eq : f_1 q = f_sh q := hPb_out (f_sh q) hq_notB
        exact Set.disjoint_left.mp (st.torus_pw_disjoint hne)
          ⟨_, ⟨((θ₃, φ₃), ⟨0, by simp⟩), ⟨hq₃, trivial⟩, rfl⟩, hf₃.symm⟩
          ⟨_, ⟨((θ, φ), ⟨0, by simp⟩), ⟨hq, trivial⟩, rfl⟩, (hf1_eq.symm.trans hqEq).symm⟩
      have hqj₂ : q ∈ S_tor j₂ := hj32 ▸ hqj₃
      let i : Fin (N_t j₂) := eT j₂ ⟨q, hqj₂⟩
      have hpi : p_t j₂ i = q := congrArg Subtype.val ((eT j₂).symm_apply_apply ⟨q, hqj₂⟩)
      exact hqout (Set.mem_iUnion.mpr ⟨i, by rw [hpi]; exact ⟨by simpa using hrsqt0 i, by simpa using hrsqt0 i⟩⟩)
    obtain ⟨r_lo_t, hrlot0, hrlot_lt1, hno_lo_t⟩ :=
      s32c_exists_torus_normal_clearance_radius (st.isOpen_torusOpenDom j₂) (st.contMDiffOn_torusMap j₂).continuousOn
        zero_lt_one (fun q hq v hv => hNfull_dom ⟨(q, v), ⟨hq, mem_closedBall_zero_iff.mpr (by linarith)⟩, rfl⟩)
        hKtext_cl (fun q hq hmem => Set.disjoint_left.mp hT0_disj ⟨_, ⟨(q, 0), ⟨hq, rfl⟩, rfl⟩, rfl⟩ hmem)
    obtain ⟨P_j, hPj_out, hPj_push, hPj_box, hPj_clr⟩ := r2b_torus_radial_pushout_box
      (st.isOpen_torusOpenDom j₂) (st.contMDiffOn_torusMap j₂) (st.bij_fderiv_torusMap j₂)
      (hηQ0 j₂) hrlot0 hrlot_lt1 hεt0 hεt_half hNfull_dom hNfull_inj
    let B_tor : Set Euc4 := mkT '' (S_tr ×ˢ {v : Euc 2 | r_lo_t / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + 2 * ε_t})
    refine ⟨P_j, r_sq_t, G_t, fun y => ?_, fun i => ⟨hrsqt0 i, (hrsqt_ceil i).trans (min_le_left _ _)⟩,
      fun i => ⟨hft_W i, hft_Pb i⟩, fun q hqL hqout => ?_, fun i => ?_⟩
    · by_cases hy : y ∈ st.torusMap j₂ '' B_tor
      · rcases hy with ⟨z, hzB, rfl⟩
        rcases hzB with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hQ, _, hv2⟩, rfl⟩
        have hyW : st.torusMap j₂ (torusThickMap θ.1 φ.1 v) ∈ W_tor j₂ := (hNtrim_W θ φ hQ v hv2).2
        obtain ⟨_, t, _, htzB, hPeq⟩ := hPj_box (torusThickMap θ.1 φ.1 v) ⟨((θ, φ), v), ⟨hQ, by linarith, hv2⟩, rfl⟩
        rcases htzB with ⟨⟨⟨θ', φ'⟩, v'⟩, ⟨hQ', _, hv'2⟩, hz'⟩
        right; refine ⟨hyW, ?_⟩
        rw [hPeq, ← hz']; exact (hNtrim_W θ' φ' hQ' v' hv'2).2
      · exact Or.inl (hPj_out y hy)
    · refine hPj_clr (f_1 q) fun θ φ v hcond hq hEq => ?_
      rcases hcond with hQlt | hvlt
      · exact hηQ_miss j₂ θ φ hq (by linarith [hηQ0 j₂]) v ⟨q, hqL, hEq⟩
      · exact hno_lo_t (θ, φ) hq v.1 hvlt ⟨q, ⟨hqL, fun hm => by rcases Set.mem_iUnion.mp hm with ⟨i, hi⟩; exact hqout i hi⟩, hEq⟩
    · refine ⟨hGt_c i, fun u hu => ?_, hGt_av i, hGt_sh i, hGt_cor i⟩
      have hu_sq : u ∈ r2bUnitSq := ⟨(le_max_left _ _).trans_eq hu, (le_max_right _ _).trans_eq hu⟩
      have hu_ne : u ≠ 0 := by intro hz; subst hz; simp [r2bUnitSqBdry] at hu
      obtain ⟨hQu, hble, hfeq⟩ := hft_sq i u hu_sq
      have hb_ne := hbt_ne i u hu_sq hu_ne
      have hq_mem : p_t j₂ i + r_sq_t i • u ∈ K_t_ext_dom := by
        have hq_cb : p_t j₂ i + r_sq_t i • u ∈ r2bClosedSq (p_t j₂ i) (r_sq_t i) := by
          constructor
          · change |(p_t j₂ i 0 + r_sq_t i * u 0) - p_t j₂ i 0| ≤ r_sq_t i
            rw [add_sub_cancel_left, abs_mul, abs_of_pos (hrsqt0 i)]; nlinarith [hu_sq.1, hrsqt0 i]
          · change |(p_t j₂ i 1 + r_sq_t i * u 1) - p_t j₂ i 1| ≤ r_sq_t i
            rw [add_sub_cancel_left, abs_mul, abs_of_pos (hrsqt0 i)]; nlinarith [hu_sq.2, hrsqt0 i]
        have hqL : p_t j₂ i + r_sq_t i • u ∈ parabLens2D :=
          parabLensInt2D_subset_parabLens2D (hrceil_int _ (hpt_props j₂ i).1
            ⟨hq_cb.1.trans ((hrsqt_ceil i).trans (min_le_left _ _)), hq_cb.2.trans ((hrsqt_ceil i).trans (min_le_left _ _))⟩)
        refine ⟨hqL, fun hm => ?_⟩
        rcases Set.mem_iUnion.mp hm with ⟨i', hi'⟩
        by_cases hii : i' = i
        · rw [hii] at hi'
          have h0 : |u 0| < 1 := by
            have := hi'.1; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_sub_cancel_left,
              abs_mul, abs_of_pos (hrsqt0 i)] at this
            nlinarith [hrsqt0 i]
          have h1 : |u 1| < 1 := by
            have := hi'.2; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_sub_cancel_left,
              abs_mul, abs_of_pos (hrsqt0 i)] at this
            nlinarith [hrsqt0 i]
          linarith [max_lt h0 h1, show max |u 0| |u 1| = 1 from hu]
        · have hmem_i : p_t j₂ i + r_sq_t i • u ∈ Metric.closedBall (p_t j₂ i) (r_sep_t i) := by
            rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
            have hsq : ‖r_sq_t i • u‖ ^ 2 ≤ (r_sep_t i) ^ 2 := by
              rw [norm_smul, Real.norm_of_nonneg (hrsqt0 i).le, mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
              have h0 : u 0 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [hu_sq.1, abs_nonneg (u 0)]
              have h1 : u 1 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [hu_sq.2, abs_nonneg (u 1)]
              simp only [Real.norm_eq_abs, sq_abs]
              have hle : r_sq_t i ≤ r_sep_t i / 2 := (hrsqt_ceil i).trans (min_le_right _ _)
              nlinarith [hrsqt0 i, hrsept0 i]
            nlinarith [norm_nonneg (r_sq_t i • u), hrsept0 i]
          have hmem_i' : p_t j₂ i + r_sq_t i • u ∈ Metric.closedBall (p_t j₂ i') (r_sep_t i') := by
            rw [Metric.mem_closedBall, dist_eq_norm]
            have hsq : ‖(p_t j₂ i + r_sq_t i • u) - p_t j₂ i'‖ ^ 2 ≤ (r_sep_t i') ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
              simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
              have h0 : ((p_t j₂ i + r_sq_t i • u) 0 - p_t j₂ i' 0) ^ 2 ≤ (r_sq_t i') ^ 2 := by
                rw [← sq_abs]; nlinarith [hi'.1.le, abs_nonneg ((p_t j₂ i + r_sq_t i • u) 0 - p_t j₂ i' 0)]
              have h1 : ((p_t j₂ i + r_sq_t i • u) 1 - p_t j₂ i' 1) ^ 2 ≤ (r_sq_t i') ^ 2 := by
                rw [← sq_abs]; nlinarith [hi'.2.le, abs_nonneg ((p_t j₂ i + r_sq_t i • u) 1 - p_t j₂ i' 1)]
              have hle : r_sq_t i' ≤ r_sep_t i' / 2 := (hrsqt_ceil i').trans (min_le_right _ _)
              nlinarith [hrsqt0 i', hrsept0 i']
            nlinarith [norm_nonneg ((p_t j₂ i + r_sq_t i • u) - p_t j₂ i'), hrsept0 i']
          exact Set.disjoint_left.mp (hrsept_pw (Ne.symm hii)) hmem_i hmem_i'
      have hb_ge : r_lo_t ≤ ‖b_t i (r_sq_t i • u)‖ := by
        by_contra hlt; push Not at hlt
        have hf1_eq : f_1 (p_t j₂ i + r_sq_t i • u) = f_sh (p_t j₂ i + r_sq_t i • u) := hft_Pb i _ ⟨by
          change |(p_t j₂ i 0 + r_sq_t i * u 0) - p_t j₂ i 0| ≤ r_sq_t i
          rw [add_sub_cancel_left, abs_mul, abs_of_pos (hrsqt0 i)]; nlinarith [hu_sq.1, hrsqt0 i], by
          change |(p_t j₂ i 1 + r_sq_t i * u 1) - p_t j₂ i 1| ≤ r_sq_t i
          rw [add_sub_cancel_left, abs_mul, abs_of_pos (hrsqt0 i)]; nlinarith [hu_sq.2, hrsqt0 i]⟩
        exact hno_lo_t
          (s32cRotS1 ((a_t i (r_sq_t i • u)) 0) (θ_t j₂ i), s32cRotS1 ((a_t i (r_sq_t i • u)) 1) (φ_t j₂ i))
          (by show (1 / 16 : ℝ) ≤ Qfn _; linarith [hQu, hηQ0 j₂]) (b_t i (r_sq_t i • u)) hlt
          ⟨_, hq_mem, hf1_eq.trans hfeq⟩
      rw [hGt_b i u hu, hfeq, hPj_push _ _ hQu _ hb_ge hble]
      congr 1; congr 1
      have hproj : (r2bProjS1 (b_t i (r_sq_t i • u))).1 = ‖b_t i (r_sq_t i • u)‖⁻¹ • b_t i (r_sq_t i • u) := by
        unfold r2bProjS1; split_ifs with h0
        · exact absurd h0 hb_ne
        · rfl
      rw [hproj, smul_smul, div_eq_mul_inv]
  choose P_tor r_sq_t G_t hPtor_stay hrsqt_bd hft_W_Pb hPtor_clr hGt_props using hTorPush_each
  -- Compose `P_tor_all` over `j₂ : Fin g`, then `P_st := P_tor_all.comp P_base`:
  let P_tor_all : C(M, M) := (List.ofFn P_tor).foldr ContinuousMap.comp (ContinuousMap.id M)
  have hPtor_all_prop : ∀ (L : List (Fin g)), L.Nodup →
      ∀ y : M,
        (∀ j₂ ∈ L, y ∉ W_tor j₂) → ((L.map P_tor).foldr ContinuousMap.comp (ContinuousMap.id M)) y = y := by
    intro L hnd y hy
    induction L with
    | nil => rfl
    | cons a t ih =>
      simp only [List.map_cons, List.foldr_cons, ContinuousMap.comp_apply]
      rw [ih (List.nodup_cons.mp hnd).2 (fun j₂ hj₂ => hy j₂ (List.mem_cons_of_mem a hj₂))]
      rcases hPtor_stay a y with h | ⟨hyW, _⟩
      · exact h
      · exact (hy a List.mem_cons_self hyW).elim
  have hPtor_all_in : ∀ (L : List (Fin g)), L.Nodup →
      ∀ j₂ ∈ L, ∀ y ∈ W_tor j₂,
        ((L.map P_tor).foldr ContinuousMap.comp (ContinuousMap.id M)) y = P_tor j₂ y := by
    intro L hnd j₂ hj₂ y hyW
    induction L with
    | nil => cases hj₂
    | cons a t ih =>
      rcases List.nodup_cons.mp hnd with ⟨ha_not, ht_nd⟩
      simp only [List.map_cons, List.foldr_cons, ContinuousMap.comp_apply]
      rcases List.mem_cons.mp hj₂ with rfl | hjt
      · rw [hPtor_all_prop t ht_nd y fun j₃ hj₃ hy₃ =>
          Set.disjoint_left.mp (hWtor_pw (show j₂ ≠ j₃ from fun h => ha_not (h ▸ hj₃))) hyW hy₃]
      · rw [ih ht_nd hjt]
        have hPyW : P_tor j₂ y ∈ W_tor j₂ := by
          rcases hPtor_stay j₂ y with h | ⟨_, h⟩
          · rw [h]; exact hyW
          · exact h
        rcases hPtor_stay a (P_tor j₂ y) with h | ⟨hW, _⟩
        · exact h
        · exact (Set.disjoint_left.mp (hWtor_pw (show a ≠ j₂ from fun h => ha_not (h ▸ hjt))) hW hPyW).elim
  have hList_eq : List.ofFn P_tor = (List.finRange g).map P_tor := by
    rw [List.ofFn_eq_map]
  have hPtor_out_all : ∀ y : M, (∀ j₂ : Fin g, y ∉ W_tor j₂) → P_tor_all y = y := fun y hy => by
    dsimp only [P_tor_all]; rw [hList_eq]
    exact hPtor_all_prop (List.finRange g) (List.nodup_finRange g) y fun j₂ _ => hy j₂
  have hPtor_in_all : ∀ j₂ : Fin g, ∀ y ∈ W_tor j₂, P_tor_all y = P_tor j₂ y := fun j₂ y hy => by
    dsimp only [P_tor_all]; rw [hList_eq]
    exact hPtor_all_in (List.finRange g) (List.nodup_finRange g) j₂ (List.mem_finRange j₂) y hy
  let P_st : C(M, M) := P_tor_all.comp P_base
  -- Flatten all base & torus squares via `Fintype.equivFin`:
  let Idx := Fin N_b ⊕ Σ j₂ : Fin g, Fin (N_t j₂)
  let eAll := Fintype.equivFin Idx
  let N_sq : ℕ := Fintype.card Idx
  let p_sq : Fin N_sq → Euc 2 := fun k => match eAll.symm k with
    | Sum.inl i => p_b i
    | Sum.inr ⟨j₂, i⟩ => p_t j₂ i
  let r_sq : Fin N_sq → ℝ := fun k => match eAll.symm k with
    | Sum.inl i => r_sq_b i
    | Sum.inr ⟨j₂, i⟩ => r_sq_t j₂ i
  let G_sq : Fin N_sq → Euc 2 → M := fun k => match eAll.symm k with
    | Sum.inl i => G_b i
    | Sum.inr ⟨j₂, i⟩ => G_t j₂ i
  refine ⟨P_st, N_sq, p_sq, r_sq, G_sq, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `P_st` stay property:
    intro y
    rcases hPb_stay y with hPb_eq | ⟨hyV, hPbV, hPb_av⟩
    · by_cases hex : ∃ j₂ : Fin g, y ∈ W_tor j₂
      · rcases hex with ⟨j₂, hyW⟩
        dsimp only [P_st]; rw [ContinuousMap.comp_apply, hPb_eq, hPtor_in_all j₂ y hyW]
        rcases hPtor_stay j₂ y with h | ⟨_, hPW⟩
        · exact Or.inl h
        · right; refine ⟨hWtor_V j₂ hyW, hWtor_V j₂ hPW, fun hbad => ?_⟩
          exact Set.disjoint_left.mp (hWtor_disj j₂) hPW (Or.inl (Or.inl hbad))
      · push Not at hex
        exact Or.inl (by dsimp only [P_st]; rw [ContinuousMap.comp_apply, hPb_eq, hPtor_out_all y hex])
    · by_cases hex : ∃ j₂ : Fin g, P_base y ∈ W_tor j₂
      · rcases hex with ⟨j₂, hPW⟩
        dsimp only [P_st]; rw [ContinuousMap.comp_apply, hPtor_in_all j₂ _ hPW]
        have hPPW : P_tor j₂ (P_base y) ∈ W_tor j₂ := by
          rcases hPtor_stay j₂ (P_base y) with h | ⟨_, h⟩
          · rw [h]; exact hPW
          · exact h
        right; refine ⟨hyV, hWtor_V j₂ hPPW, fun hbad => ?_⟩
        exact Set.disjoint_left.mp (hWtor_disj j₂) hPPW (Or.inl (Or.inl hbad))
      · push Not at hex
        right; refine ⟨hyV, ?_⟩
        dsimp only [P_st]; rw [ContinuousMap.comp_apply, hPtor_out_all _ hex]
        exact ⟨hPbV, hPb_av⟩
  · -- `p_sq k ∈ P_hit_st ∧ p_sq k ∈ parabLensInt2D`:
    intro k; dsimp only [p_sq]; cases h : eAll.symm k with
    | inl i => exact ⟨⟨(hpb_mem i).1, Or.inl ⟨u_b i, (hub_A i).1, (hub_A i).2, hfb_eq i⟩⟩, (hpb_props i).1⟩
    | inr p => exact ⟨⟨(hpt_mem p.1 p.2).1, Or.inr ⟨p.1, θ_t p.1 p.2, φ_t p.1 p.2, hqt_mem p.1 p.2, hft_eq p.1 p.2⟩⟩,
        (hpt_props p.1 p.2).1⟩
  · -- `Function.Injective p_sq`:
    intro k₁ k₂ hEq
    apply eAll.symm.injective
    dsimp only [p_sq] at hEq
    cases h₁ : eAll.symm k₁ with
    | inl i₁ =>
      cases h₂ : eAll.symm k₂ with
      | inl i₂ => rw [h₁, h₂] at hEq; exact congrArg Sum.inl (hpb_inj hEq)
      | inr p₂ =>
        rw [h₁, h₂] at hEq; dsimp only at hEq
        exact (Set.disjoint_left.mp (hSbase_disj_tor p₂.1) (hpb_mem i₁) (by rw [hEq]; exact hpt_mem p₂.1 p₂.2)).elim
    | inr p₁ =>
      cases h₂ : eAll.symm k₂ with
      | inl i₂ =>
        rw [h₁, h₂] at hEq; dsimp only at hEq
        exact (Set.disjoint_left.mp (hSbase_disj_tor p₁.1) (by rw [hEq]; exact hpb_mem i₂) (hpt_mem p₁.1 p₁.2)).elim
      | inr p₂ =>
        rw [h₁, h₂] at hEq; dsimp only at hEq
        have hj : p₁.1 = p₂.1 := by
          by_contra hne
          exact Set.disjoint_left.mp (hStor_pw hne) (hpt_mem p₁.1 p₁.2) (by rw [hEq]; exact hpt_mem p₂.1 p₂.2)
        cases p₁ with | mk j₁ i₁ =>
        cases p₂ with | mk j₂ i₂ =>
        dsimp only at hj; subst hj
        exact congrArg (fun i : Fin (N_t j₁) => (Sum.inr ⟨j₁, i⟩ : Idx)) (hpt_inj j₁ hEq)
  · -- `0 < r_sq k ∧ r_sq k ≤ r_ceil (p_sq k)`:
    intro k; dsimp only [p_sq, r_sq]; cases eAll.symm k with
    | inl i => exact ⟨hrsqb0 i, (hrsqb_ceil i).trans (min_le_left _ _)⟩
    | inr p => exact hrsqt_bd p.1 p.2
  · -- `f_sh '' r2bClosedSq (p_sq k) (r_sq k) ⊆ V_stage`:
    intro k; dsimp only [p_sq, r_sq]; cases eAll.symm k with
    | inl i => exact hfb_V i
    | inr p => exact (hft_W_Pb p.1 p.2).1.trans (hWtor_V p.1)
  · -- Clearance of `st.toThickened.thickening` outside `⋃ k, r2bOpenSq (p_sq k) (r_sq k)`:
    intro q hqL hqout
    have hq_not_b : ∀ i : Fin N_b, q ∉ r2bOpenSq (p_b i) (r_sq_b i) := fun i => by
      have h := hqout (eAll (Sum.inl i))
      simpa [p_sq, r_sq] using h
    have hq_not_t : ∀ j₂ (i : Fin (N_t j₂)), q ∉ r2bOpenSq (p_t j₂ i) (r_sq_t j₂ i) := fun j₂ i => by
      have h := hqout (eAll (Sum.inr ⟨j₂, i⟩))
      simpa [p_sq, r_sq] using h
    have hf1_not_base : f_1 q ∉ K_base :=
      hf1_miss_base q ⟨hqL, fun hm => by rcases Set.mem_iUnion.mp hm with ⟨i, hi⟩; exact hq_not_b i hi⟩
    dsimp only [P_st]; rw [ContinuousMap.comp_apply]
    change P_tor_all (f_1 q) ∉ st.toThickened.thickening
    by_cases hex : ∃ j₂ : Fin g, f_1 q ∈ W_tor j₂
    · rcases hex with ⟨j₂, hW⟩
      rw [hPtor_in_all j₂ _ hW]
      have hPW : P_tor j₂ (f_1 q) ∈ W_tor j₂ := by
        rcases hPtor_stay j₂ (f_1 q) with h | ⟨_, h⟩
        · rw [h]; exact hW
        · exact h
      rw [st.thickening_eq]; rintro (hb | ht)
      · exact Set.disjoint_left.mp (hWtor_disj j₂) hPW (Or.inl (Or.inr hb))
      · rcases Set.mem_iUnion.mp ht with ⟨j₃, hj₃⟩
        by_cases h32 : j₃ = j₂
        · rw [h32] at hj₃; exact hPtor_clr j₂ q hqL (hq_not_t j₂) hj₃
        · exact Set.disjoint_left.mp (hWtor_other j₂ j₃ (Ne.symm h32)) hPW hj₃
    · push Not at hex
      rw [hPtor_out_all _ hex, st.thickening_eq]
      rintro (hb | ht)
      · exact hf1_not_base hb
      · rcases Set.mem_iUnion.mp ht with ⟨j₂, _, ⟨⟨⟨θ, φ⟩, v⟩, ⟨hq, _⟩, rfl⟩, hEq⟩
        by_cases hQ : Qfn (θ, φ) ≤ 1 / 16 + 2 * η_Q j₂
        · exact hηQ_miss j₂ θ φ hq hQ v ⟨q, hqL, hEq.symm⟩
        · push Not at hQ
          exact hex j₂ (hKtrim_W j₂ ⟨_, ⟨((θ, φ), v.1), ⟨by show 1 / 16 + η_Q j₂ / 2 ≤ Qfn (θ, φ); linarith [hηQ0 j₂], v.2⟩, rfl⟩, hEq⟩)
  · -- Per-square vertical-corridor cap properties + exact boundary match `G_sq k u = P_st (f_sh (p_sq k + r_sq k • u))`:
    intro k; dsimp only [p_sq, r_sq, G_sq]
    cases eAll.symm k with
    | inl i =>
      refine ⟨hGb_c i, fun u hu => ?_, hGb_av i, hGb_sh i, hGb_cor i⟩
      have hu_sq : u ∈ r2bUnitSq := ⟨(le_max_left _ _).trans_eq hu, (le_max_right _ _).trans_eq hu⟩
      have hu_ne : u ≠ 0 := by intro hz; subst hz; simp [r2bUnitSqBdry] at hu
      have hq_cb : p_b i + r_sq_b i • u ∈ r2bClosedSq (p_b i) (r_sq_b i) := ⟨by
        change |(p_b i 0 + r_sq_b i * u 0) - p_b i 0| ≤ r_sq_b i
        rw [add_sub_cancel_left, abs_mul, abs_of_pos (hrsqb0 i)]; nlinarith [hu_sq.1, hrsqb0 i], by
        change |(p_b i 1 + r_sq_b i * u 1) - p_b i 1| ≤ r_sq_b i
        rw [add_sub_cancel_left, abs_mul, abs_of_pos (hrsqb0 i)]; nlinarith [hu_sq.2, hrsqb0 i]⟩
      have hf1_bsq : P_base (f_sh (p_b i + r_sq_b i • u)) ∈ K_base_sq := hf1_on_bsq i _ hq_cb
      dsimp only [P_st]; rw [ContinuousMap.comp_apply,
        hPtor_out_all _ (fun j₂ hW => Set.disjoint_left.mp (hWtor_disj j₂) hW (Or.inr hf1_bsq))]
      obtain ⟨ha_mem, hb_le, hfeq⟩ := hfb_sq i u hu_sq
      have ha_A : a_b i (r_sq_b i • u) ∈ A :=
        ⟨(hcb_OA i (Metric.ball_subset_closedBall ha_mem)).1.le, fun j₂ => (hcb_OA i (Metric.ball_subset_closedBall ha_mem)).2 j₂ |>.le⟩
      have hq_ext : p_b i + r_sq_b i • u ∈ K_b_ext_dom := by
        have hqL : p_b i + r_sq_b i • u ∈ parabLens2D :=
          parabLensInt2D_subset_parabLens2D (hrceil_int _ (hpb_props i).1
            ⟨hq_cb.1.trans ((hrsqb_ceil i).trans (min_le_left _ _)), hq_cb.2.trans ((hrsqb_ceil i).trans (min_le_left _ _))⟩)
        refine ⟨hqL, fun hm => ?_⟩
        rcases Set.mem_iUnion.mp hm with ⟨i', hi'⟩
        by_cases hii : i' = i
        · rw [hii] at hi'
          have h0 : |u 0| < 1 := by
            have := hi'.1; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_sub_cancel_left,
              abs_mul, abs_of_pos (hrsqb0 i)] at this; nlinarith [hrsqb0 i]
          have h1 : |u 1| < 1 := by
            have := hi'.2; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_sub_cancel_left,
              abs_mul, abs_of_pos (hrsqb0 i)] at this; nlinarith [hrsqb0 i]
          linarith [max_lt h0 h1, show max |u 0| |u 1| = 1 from hu]
        · have hmem_i : p_b i + r_sq_b i • u ∈ Metric.closedBall (p_b i) (r_sep_b i) := by
            rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
            have hsq : ‖r_sq_b i • u‖ ^ 2 ≤ (r_sep_b i) ^ 2 := by
              rw [norm_smul, Real.norm_of_nonneg (hrsqb0 i).le, mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
              have h0 : u 0 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [hu_sq.1, abs_nonneg (u 0)]
              have h1 : u 1 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [hu_sq.2, abs_nonneg (u 1)]
              simp only [Real.norm_eq_abs, sq_abs]
              have hle : r_sq_b i ≤ r_sep_b i / 2 := (hrsqb_ceil i).trans (min_le_right _ _)
              nlinarith [hrsqb0 i, hrsepb0 i]
            nlinarith [norm_nonneg (r_sq_b i • u), hrsepb0 i]
          have hmem_i' : p_b i + r_sq_b i • u ∈ Metric.closedBall (p_b i') (r_sep_b i') := by
            rw [Metric.mem_closedBall, dist_eq_norm]
            have hsq : ‖(p_b i + r_sq_b i • u) - p_b i'‖ ^ 2 ≤ (r_sep_b i') ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
              simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
              have h0 : ((p_b i + r_sq_b i • u) 0 - p_b i' 0) ^ 2 ≤ (r_sq_b i') ^ 2 := by
                rw [← sq_abs]; nlinarith [hi'.1.le, abs_nonneg ((p_b i + r_sq_b i • u) 0 - p_b i' 0)]
              have h1 : ((p_b i + r_sq_b i • u) 1 - p_b i' 1) ^ 2 ≤ (r_sq_b i') ^ 2 := by
                rw [← sq_abs]; nlinarith [hi'.2.le, abs_nonneg ((p_b i + r_sq_b i • u) 1 - p_b i' 1)]
              have hle : r_sq_b i' ≤ r_sep_b i' / 2 := (hrsqb_ceil i').trans (min_le_right _ _)
              nlinarith [hrsqb0 i', hrsepb0 i']
            nlinarith [norm_nonneg ((p_b i + r_sq_b i • u) - p_b i'), hrsepb0 i']
          exact Set.disjoint_left.mp (hrsepb_pw (Ne.symm hii)) hmem_i hmem_i'
      have hb_ge : r_lo_b ≤ ‖b_b i (r_sq_b i • u)‖ := by
        by_contra hlt; push Not at hlt
        exact hno_lo_b _ hq_ext ⟨_, ⟨(a_b i (r_sq_b i • u), b_b i (r_sq_b i • u)), ⟨ha_A, hlt⟩, rfl⟩, hfeq.symm⟩
      rw [hGb_b i u hu, hfeq, hPb_push _ ha_A _ hb_ge hb_le]
      refine congrArg st.baseMap (congrArg euc2ProdToEuc4 (Prod.ext rfl ?_))
      have hproj : (r2bProjS1 (b_b i (r_sq_b i • u))).1 = ‖b_b i (r_sq_b i • u)‖⁻¹ • b_b i (r_sq_b i • u) := by
        unfold r2bProjS1; split_ifs with h0
        · exact absurd h0 (hbb_ne i u hu_sq hu_ne)
        · rfl
      rw [hproj, smul_smul, div_eq_mul_inv]
    | inr p =>
      obtain ⟨hGc, hGb, hGav, hGsh, hGcor⟩ := hGt_props p.1 p.2
      refine ⟨hGc, fun u hu => ?_, hGav, hGsh, hGcor⟩
      have hu_sq : u ∈ r2bUnitSq := ⟨(le_max_left _ _).trans_eq hu, (le_max_right _ _).trans_eq hu⟩
      have hq_cb : p_t p.1 p.2 + r_sq_t p.1 p.2 • u ∈ r2bClosedSq (p_t p.1 p.2) (r_sq_t p.1 p.2) := ⟨by
        change |(p_t p.1 p.2 0 + r_sq_t p.1 p.2 * u 0) - p_t p.1 p.2 0| ≤ r_sq_t p.1 p.2
        rw [add_sub_cancel_left, abs_mul, abs_of_pos (hrsqt_bd p.1 p.2).1]; nlinarith [hu_sq.1, (hrsqt_bd p.1 p.2).1], by
        change |(p_t p.1 p.2 1 + r_sq_t p.1 p.2 * u 1) - p_t p.1 p.2 1| ≤ r_sq_t p.1 p.2
        rw [add_sub_cancel_left, abs_mul, abs_of_pos (hrsqt_bd p.1 p.2).1]; nlinarith [hu_sq.2, (hrsqt_bd p.1 p.2).1]⟩
      dsimp only [P_st]; rw [ContinuousMap.comp_apply, (hft_W_Pb p.1 p.2).2 _ hq_cb,
        hPtor_in_all p.1 _ ((hft_W_Pb p.1 p.2).1 ⟨_, hq_cb, rfl⟩)]
      exact hGb u hu

end SingleStagePushoutAndCorridorCaps

#print axioms s32c_collar_isolate_KMB
#print axioms s32c_local_transverse_pullback
#print axioms s32c_single_stage_pushout_and_corridor_caps

end Poincare4DModern.Core
