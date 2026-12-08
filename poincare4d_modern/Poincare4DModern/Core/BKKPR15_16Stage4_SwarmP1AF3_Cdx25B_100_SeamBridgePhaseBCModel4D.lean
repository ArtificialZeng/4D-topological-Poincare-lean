import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_99_SeamBridgePhaseAModel4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_03A_MeridianCapPrimitives4D

/-! Pure Euclidean 4D Phase-BC seam-bridge model:
connects `(T₁(q_ex, r_mid • u) + δ_tor • A_T(r_mid • u) (L_end w), r_mid • u)` at `‖u‖ = 1`
smoothly, regularly, and injectively to exact `T (q_ex + δ_tor • L_end w, r_end • u)`
at `‖u‖ = 3/2`, staying in `{‖p.2‖ ≤ r_mid}` with explicit Taylor deviation bounds
and exact agreement with `T` on the inner radial collar `‖ρ u‖ ≤ r_end + (r_mid_1 - r_end)/4`. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- **Phase BC Seam Bridge Model (`cdx25B_seamPhaseBC_regular`)**:
Unified normal-blend (`childBAnn_seamTransition_normalBlend_diffeo`) and Taylor homotopy
into exact `T` via `r2b_injOn_open_nhds_of_compact` on `K_BC = {0} × {r_end ≤ ‖v‖ ≤ r_mid}`. -/
theorem cdx25B_seamPhaseBC_regular
    (T : Euc4 → Euc4) {W_t : Set Euc4} (hWt_open : IsOpen W_t)
    {p_0 q_ex : Euc 2} {δ_0 ε_0 c_A M_T M_st r_end r_mid_1 r_mid : ℝ}
    (hT_cd : ContDiffOn ℝ ∞ T W_t)
    (hBox_sub : childBAnnProdBox p_0 (2 * δ_0) (1 + 2 * ε_0) ⊆ W_t)
    (hδ0 : 0 < δ_0) (hε0 : 0 < ε_0) (hcA : 0 < c_A) (hMT1 : 1 ≤ M_T)
    (hMst1 : 1 ≤ M_st) (hMst : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M_st)
    (hqex : q_ex ∈ Metric.closedBall p_0 (δ_0 / 2))
    (hrend : 1 < r_end) (hrm1 : r_end < r_mid_1) (hrm : r_mid_1 < r_mid) (hrm_le : r_mid ≤ 1 + ε_0)
    (hBox_est : ∀ q ∈ childBAnnProdBox p_0 δ_0 (1 + ε_0),
      (∀ h : Euc 2, c_A * ‖h‖ ≤ ‖euc4FstCLM ((fderiv ℝ T q) (childBAnnInl4 h))‖) ∧
      ‖fderiv ℝ T q‖ ≤ M_T)
    (hDeriv_bd : ∀ v ∈ Metric.closedBall (0 : Euc 2) (1 + ε_0),
      ‖euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInr4)‖ ≤
        M_T * (‖q_ex - p_0‖ + max 0 (‖v‖ - 1)) ∧
      ‖euc4SndCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInr4) -
        ContinuousLinearMap.id ℝ (Euc 2)‖ ≤ M_T * (‖q_ex - p_0‖ + max 0 (‖v‖ - 1)))
    (hT2_bd : ∀ v ∈ Metric.closedBall (0 : Euc 2) (1 + ε_0),
      ‖euc4SndCLM (T (euc2ProdToEuc4 (q_ex, v))) - v‖ ≤
        2 * M_T * (‖q_ex - p_0‖ + (max 0 (‖v‖ - 1)) ^ 2))
    (hSmall_B1 : M_T * (‖q_ex - p_0‖ + (r_mid - 1)) ≤ min (1 / 8) (c_A / (32 * M_T)))
    (hSmall_B2 : (2 * M_st / (r_mid - r_mid_1)) * (2 * M_T * (‖q_ex - p_0‖ + (r_mid - 1) ^ 2)) ≤ 1 / 8)
    (L_end : Euc 2 →L[ℝ] Euc 2) (hLend_bij : Function.Bijective L_end)
    (hLend_norm : ∀ w : Euc 2, ‖L_end w‖ = ‖w‖) :
    let A_T : Euc 2 → (Euc 2 →L[ℝ] Euc 2) := fun v =>
      euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInl4)
    let r_of : ℝ → ℝ := fun s => r_mid - 2 * (r_mid - r_end) * (s - 1)
    let ρ : Euc 2 → Euc 2 := fun u => (r_of ‖u‖ / ‖u‖) • u
    ∃ δ_BC : ℝ, 0 < δ_BC ∧
      ∀ {δ_tor : ℝ}, 0 < δ_tor → δ_tor ≤ δ_BC →
        ∃ (U_BC : Set Euc4) (Φ_BC : Euc4 → Euc4),
          IsOpen U_BC ∧ cdx25B_annulus ⊆ U_BC ∧
          ContDiffOn ℝ ∞ Φ_BC U_BC ∧
          (∀ z ∈ U_BC, Function.Bijective (fderiv ℝ Φ_BC z)) ∧
          Set.InjOn Φ_BC cdx25B_annulus ∧
          (∀ q : attachingRegion,
            Φ_BC (handleToEuc4 q.1) =
              euc2ProdToEuc4
                (euc4FstCLM (T (euc2ProdToEuc4 (q_ex, r_mid • q.1.1.1))) +
                  δ_tor • A_T (r_mid • q.1.1.1) (L_end q.1.2.1),
                 r_mid • q.1.1.1)) ∧
          (∀ q : attachingRegion,
            Φ_BC (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
              T (euc2ProdToEuc4 (q_ex + δ_tor • L_end q.1.2.1, r_end • q.1.1.1))) ∧
          (∀ z ∈ cdx25B_annulus,
            let v_z := ρ (euc4FstCLM z)
            ‖(euc4ToEuc2Prod (Φ_BC z)).1 - euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_z)))‖ ≤ 2 * M_T * δ_tor ∧
            ‖(euc4ToEuc2Prod (Φ_BC z)).2 - v_z‖ ≤ 2 * M_T * (‖q_ex - p_0‖ + (r_mid - 1) ^ 2) + M_T * δ_tor ∧
            ‖(euc4ToEuc2Prod (Φ_BC z)).2‖ ≤ r_mid ∧
            (r_of ‖euc4FstCLM z‖ ≤ r_end + (r_mid_1 - r_end) / 4 →
              Φ_BC z = T (euc2ProdToEuc4 (q_ex + δ_tor • L_end (euc4SndCLM z), v_z)))) := by
  intro A_T r_of ρ
  have hqex_d0 : q_ex ∈ Metric.closedBall p_0 δ_0 := Metric.closedBall_subset_closedBall (by linarith) hqex
  have hΔB : 0 < r_mid - r_mid_1 := sub_pos.mpr hrm
  have hΔC : 0 < r_mid_1 - r_end := sub_pos.mpr hrm1
  let Δ_B : ℝ := r_mid - r_mid_1
  let Δ_C : ℝ := r_mid_1 - r_end
  -- Step 1: 2D normal-blend diffeo `ψ` on `[r_mid_1, r_mid]` (`ChildBAnn_02A1`).
  have hψ_all := childBAnn_seamTransition_normalBlend_diffeo T hWt_open hT_cd hBox_sub hδ0 hε0 hMT1 hMst1 hMst
    hqex_d0 (by linarith) hrm hrm_le (fun v hv => (hDeriv_bd v hv).2) hT2_bd
    (hSmall_B1.trans (min_le_left _ _)) hSmall_B2
  let χ_B : Euc 2 → ℝ := fun v => 1 - Real.smoothTransition ((‖v‖ - (r_mid_1 + Δ_B / 4)) / (Δ_B / 2))
  let ψ : Euc 2 → Euc 2 := fun v => v + χ_B v • (euc4SndCLM (T (euc2ProdToEuc4 (q_ex, v))) - v)
  obtain ⟨hψ_cd, hψ_fd, hψ_lip, hψ_lo, hψ_hi, hψ_err⟩ := hψ_all
  -- Step 2: radial cutoff `χ_C` on `[r_end, r_mid_1]`.
  have hχC_all := childBAnn_radialCutoff_props (r_a := r_end + Δ_C / 4) (r_b := r_mid_1 - Δ_C / 4) (M_st := M_st)
    (by dsimp [Δ_C]; linarith) (by dsimp [Δ_C]; linarith) hMst (by linarith)
  let χ_C : Euc 2 → ℝ := fun v => 1 - Real.smoothTransition ((‖v‖ - (r_end + Δ_C / 4)) / (Δ_C / 2))
  have hsubC : (r_mid_1 - Δ_C / 4) - (r_end + Δ_C / 4) = Δ_C / 2 := by dsimp [Δ_C]; ring
  rw [hsubC] at hχC_all
  obtain ⟨hχC_cd, hχC_01, hχC_1, hχC_0, _⟩ := hχC_all
  -- Step 3: Unified Phase-BC map `H_BC(ξ, v)` on `U_0 = B(0, δ_0/2) × B(0, 1 + 2*ε_0)`.
  let H_BC : Euc4 → Euc4 := fun z =>
    let ξ := euc4FstCLM z
    let v := euc4SndCLM z
    euc2ProdToEuc4
      (euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v))) + A_T v ξ +
        χ_C v • (euc4FstCLM (T (euc2ProdToEuc4 (q_ex + ξ, v))) -
          euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v))) - A_T v ξ),
       ψ v + χ_C v • (euc4SndCLM (T (euc2ProdToEuc4 (q_ex + ξ, v))) -
         euc4SndCLM (T (euc2ProdToEuc4 (q_ex, v)))))
  let U_0 : Set Euc4 := {z : Euc4 | ‖euc4FstCLM z‖ < δ_0 / 2 ∧ ‖euc4SndCLM z‖ < 1 + 2 * ε_0}
  have hU0_open : IsOpen U_0 :=
    (isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
      (isOpen_lt euc4SndCLM.continuous.norm continuous_const)
  have hU0_Wt_0 : ∀ z ∈ U_0, euc2ProdToEuc4 (q_ex, euc4SndCLM z) ∈ W_t := fun z hz =>
    hBox_sub ⟨(q_ex, euc4SndCLM z), ⟨Metric.closedBall_subset_closedBall (by linarith) hqex,
      mem_closedBall_zero_iff.mpr hz.2.le⟩, rfl⟩
  have hU0_Wt_ξ : ∀ z ∈ U_0, euc2ProdToEuc4 (q_ex + euc4FstCLM z, euc4SndCLM z) ∈ W_t := fun z hz =>
    hBox_sub ⟨(q_ex + euc4FstCLM z, euc4SndCLM z), ⟨by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_right_comm]
      have hq : ‖q_ex - p_0‖ ≤ δ_0 / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hqex
      exact (norm_add_le _ _).trans (by linarith [hz.1]),
      mem_closedBall_zero_iff.mpr hz.2.le⟩, rfl⟩
  have hHBC_cd : ContDiffOn ℝ ∞ H_BC U_0 := by
    have hT0_cd : ContDiffOn ℝ ∞ (fun z : Euc4 => T (euc2ProdToEuc4 (q_ex, euc4SndCLM z))) U_0 :=
      hT_cd.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_const.prodMk euc4SndCLM.contDiff)).contDiffOn hU0_Wt_0
    have hTξ_cd : ContDiffOn ℝ ∞ (fun z : Euc4 => T (euc2ProdToEuc4 (q_ex + euc4FstCLM z, euc4SndCLM z))) U_0 :=
      hT_cd.comp (euc2ProdToEuc4CLM.contDiff.comp ((contDiff_const.add euc4FstCLM.contDiff).prodMk euc4SndCLM.contDiff)).contDiffOn hU0_Wt_ξ
    have hAT_cd : ContDiffOn ℝ ∞ (fun z : Euc4 => A_T (euc4SndCLM z)) U_0 := by
      let post : (Euc4 →L[ℝ] Euc4) →L[ℝ] (Euc 2 →L[ℝ] Euc 2) :=
        ((ContinuousLinearMap.compL ℝ (Euc 2) Euc4 (Euc 2)).flip childBAnnInl4).comp
          (ContinuousLinearMap.compL ℝ Euc4 Euc4 (Euc 2) euc4FstCLM)
      exact post.contDiff.comp_contDiffOn
        ((hT_cd.fderiv_of_isOpen hWt_open (by simp)).comp
          (euc2ProdToEuc4CLM.contDiff.comp (contDiff_const.prodMk euc4SndCLM.contDiff)).contDiffOn hU0_Wt_0)
    have hATξ_cd : ContDiffOn ℝ ∞ (fun z : Euc4 => A_T (euc4SndCLM z) (euc4FstCLM z)) U_0 :=
      hAT_cd.clm_apply euc4FstCLM.contDiff.contDiffOn
    have hχ_cd : ContDiffOn ℝ ∞ (fun z : Euc4 => χ_C (euc4SndCLM z)) U_0 :=
      (hχC_cd.comp euc4SndCLM.contDiff).contDiffOn
    have hψ_cd' : ContDiffOn ℝ ∞ (fun z : Euc4 => ψ (euc4SndCLM z)) U_0 :=
      hψ_cd.comp euc4SndCLM.contDiff.contDiffOn fun _ hz => mem_ball_zero_iff.mpr hz.2
    have h1 := ((euc4FstCLM.contDiff.comp_contDiffOn hT0_cd).add hATξ_cd).add
      (hχ_cd.smul (((euc4FstCLM.contDiff.comp_contDiffOn hTξ_cd).sub (euc4FstCLM.contDiff.comp_contDiffOn hT0_cd)).sub hATξ_cd))
    have h2 := hψ_cd'.add
      (hχ_cd.smul ((euc4SndCLM.contDiff.comp_contDiffOn hTξ_cd).sub (euc4SndCLM.contDiff.comp_contDiffOn hT0_cd)))
    exact euc2ProdToEuc4CLM.contDiff.comp_contDiffOn (h1.prodMk h2)
  have hHBC_zero : ∀ v : Euc 2, H_BC (euc2ProdToEuc4 (0, v)) =
      euc2ProdToEuc4 (euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v))), ψ v) := fun v => by
    dsimp only [H_BC]
    simp only [childBAnn_euc4Fst_mk, childBAnn_euc4Snd_mk, map_zero, add_zero, sub_self, smul_zero]
  -- Step 4: Compact core `K_BC = {0} × {r_end ≤ ‖v‖ ≤ r_mid}`, injectivity & `fderiv`-bijectivity.
  let K_BC : Set Euc4 := euc2ProdToEuc4 '' ({(0 : Euc 2)} ×ˢ {v : Euc 2 | r_end ≤ ‖v‖ ∧ ‖v‖ ≤ r_mid})
  have hKBC_cpt : IsCompact K_BC :=
    (isCompact_singleton.prod ((isCompact_closedBall (0 : Euc 2) r_mid).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      fun v hv => mem_closedBall_zero_iff.mpr hv.2)).image euc2ProdToEuc4CLM.continuous
  have hKBC_inj : Set.InjOn H_BC K_BC := fun z₁ hz₁ z₂ hz₂ hEq => by
    obtain ⟨⟨_, v₁⟩, ⟨rfl, _, hv₁⟩, rfl⟩ := hz₁
    obtain ⟨⟨_, v₂⟩, ⟨rfl, _, hv₂⟩, rfl⟩ := hz₂
    rw [hHBC_zero, hHBC_zero] at hEq
    have hψeq : ψ v₁ = ψ v₂ := by simpa [childBAnn_euc4Snd_mk] using congrArg euc4SndCLM hEq
    have hlip := hψ_lip v₁ (mem_closedBall_zero_iff.mpr hv₁) v₂ (mem_closedBall_zero_iff.mpr hv₂)
    rw [hψeq, sub_self, norm_zero] at hlip
    have hv_eq : v₁ = v₂ := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg _)))
    rw [hv_eq]
  have hKBC_bij : ∀ z ∈ K_BC, Function.Bijective (fderiv ℝ H_BC z) := fun z hz => by
    obtain ⟨⟨_, v⟩, ⟨rfl, hv1, hv2⟩, rfl⟩ := hz
    set z0 := euc2ProdToEuc4 ((0 : Euc 2), v)
    have hz0_U : z0 ∈ U_0 := ⟨by rw [childBAnn_euc4Fst_mk, norm_zero]; positivity,
      by rw [childBAnn_euc4Snd_mk]; linarith⟩
    have hv_eps : v ∈ Metric.closedBall (0 : Euc 2) (1 + ε_0) := mem_closedBall_zero_iff.mpr (hv2.trans hrm_le)
    have hqv_box : euc2ProdToEuc4 (q_ex, v) ∈ childBAnnProdBox p_0 δ_0 (1 + ε_0) :=
      ⟨(q_ex, v), ⟨hqex_d0, hv_eps⟩, rfl⟩
    have hH_d : DifferentiableAt ℝ H_BC z0 := (hHBC_cd.contDiffAt (hU0_open.mem_nhds hz0_U)).differentiableAt (by simp)
    have hT_d : HasFDerivAt T (fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))) (euc2ProdToEuc4 (q_ex, v)) :=
      ((hT_cd.contDiffAt (hWt_open.mem_nhds (hU0_Wt_0 z0 hz0_U))).differentiableAt (by simp)).hasFDerivAt
    have hψ_d : HasFDerivAt ψ (fderiv ℝ ψ v) v :=
      ((hψ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (by linarith)))).differentiableAt (by simp)).hasFDerivAt
    have hT0_eq : HasFDerivAt T (fderiv ℝ T (euc2ProdToEuc4 (q_ex + 0, v))) (euc2ProdToEuc4 (q_ex + 0, v)) := by
      rwa [add_zero]
    have hInl_1 : HasFDerivAt (fun ξ : Euc 2 => euc4FstCLM (H_BC (euc2ProdToEuc4 (ξ, v)))) (A_T v) 0 := by
      have hEq : (fun ξ : Euc 2 => euc4FstCLM (H_BC (euc2ProdToEuc4 (ξ, v)))) =
          fun ξ => euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v))) + A_T v ξ +
            χ_C v • (euc4FstCLM (T (euc2ProdToEuc4 (q_ex + ξ, v))) -
              euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v))) - A_T v ξ) := by
        funext ξ; dsimp only [H_BC]; simp only [childBAnn_euc4Fst_mk, childBAnn_euc4Snd_mk]
      rw [hEq]
      have hTd_ξ : HasFDerivAt (fun ξ : Euc 2 => euc4FstCLM (T (euc2ProdToEuc4 (q_ex + ξ, v)))) (A_T v) 0 := by
        have h1 := euc4FstCLM.hasFDerivAt.comp (0 : Euc 2) (hT0_eq.comp (0 : Euc 2) (childBAnn_hasFDerivAt_prod_inl q_ex v 0))
        rwa [add_zero] at h1
      have hrem : HasFDerivAt (fun ξ : Euc 2 => euc4FstCLM (T (euc2ProdToEuc4 (q_ex + ξ, v))) -
          euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v))) - A_T v ξ) (0 : Euc 2 →L[ℝ] Euc 2) 0 := by
        simpa only [sub_self] using (hTd_ξ.sub_const (euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v))))).sub (A_T v).hasFDerivAt
      simpa only [smul_zero, add_zero] using ((A_T v).hasFDerivAt.const_add _).add (hrem.const_smul (χ_C v))
    have hInl_2 : HasFDerivAt (fun ξ : Euc 2 => euc4SndCLM (H_BC (euc2ProdToEuc4 (ξ, v))))
        (χ_C v • (euc4SndCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInl4))) 0 := by
      have hEq : (fun ξ : Euc 2 => euc4SndCLM (H_BC (euc2ProdToEuc4 (ξ, v)))) =
          fun ξ => ψ v + χ_C v • (euc4SndCLM (T (euc2ProdToEuc4 (q_ex + ξ, v))) -
            euc4SndCLM (T (euc2ProdToEuc4 (q_ex, v)))) := by
        funext ξ; dsimp only [H_BC]; simp only [childBAnn_euc4Fst_mk, childBAnn_euc4Snd_mk]
      rw [hEq]
      have hTd_ξ : HasFDerivAt (fun ξ : Euc 2 => euc4SndCLM (T (euc2ProdToEuc4 (q_ex + ξ, v))))
          (euc4SndCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInl4)) 0 := by
        have h1 := euc4SndCLM.hasFDerivAt.comp (0 : Euc 2) (hT0_eq.comp (0 : Euc 2) (childBAnn_hasFDerivAt_prod_inl q_ex v 0))
        rwa [add_zero] at h1
      exact ((hTd_ξ.sub_const _).const_smul (χ_C v)).const_add (ψ v)
    have hInr_1 : HasFDerivAt (fun w : Euc 2 => euc4FstCLM (H_BC (euc2ProdToEuc4 (0, w))))
        (euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInr4)) v := by
      rw [show (fun w : Euc 2 => euc4FstCLM (H_BC (euc2ProdToEuc4 (0, w)))) =
        fun w => euc4FstCLM (T (euc2ProdToEuc4 (q_ex, w))) from funext fun w => by rw [hHBC_zero, childBAnn_euc4Fst_mk]]
      exact euc4FstCLM.hasFDerivAt.comp v (hT_d.comp v (childBAnn_hasFDerivAt_prod_inr q_ex v))
    have hInr_2 : HasFDerivAt (fun w : Euc 2 => euc4SndCLM (H_BC (euc2ProdToEuc4 (0, w)))) (fderiv ℝ ψ v) v := by
      rw [show (fun w : Euc 2 => euc4SndCLM (H_BC (euc2ProdToEuc4 (0, w)))) = ψ from
        funext fun w => by rw [hHBC_zero, childBAnn_euc4Snd_mk]]
      exact hψ_d
    suffices hinj : Function.Injective (fderiv ℝ H_BC z0) from
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    rw [injective_iff_map_eq_zero]; intro h hh
    let hξ := euc4FstCLM h; let hv := euc4SndCLM h
    have hh_split : h = childBAnnInl4 hξ + childBAnnInr4 hv := by
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod h]; change euc2ProdToEuc4CLM (hξ, hv) =
        euc2ProdToEuc4CLM (hξ, 0) + euc2ProdToEuc4CLM (0, hv)
      rw [← map_add]; congr 1; exact Prod.ext (add_zero _).symm (zero_add _).symm
    have hinl0 : HasFDerivAt (fun x : Euc 2 => euc2ProdToEuc4 (x, v)) childBAnnInl4 0 := by
      simpa only [zero_add] using childBAnn_hasFDerivAt_prod_inl (0 : Euc 2) v 0
    have hH_d0 : HasFDerivAt H_BC (fderiv ℝ H_BC z0) (euc2ProdToEuc4 (0, v)) := hH_d.hasFDerivAt
    have hcomp_inl1 := (euc4FstCLM.hasFDerivAt.comp (0 : Euc 2) (hH_d0.comp (0 : Euc 2) hinl0)).unique hInl_1
    have hcomp_inl2 := (euc4SndCLM.hasFDerivAt.comp (0 : Euc 2) (hH_d0.comp (0 : Euc 2) hinl0)).unique hInl_2
    have hcomp_inr1 := (euc4FstCLM.hasFDerivAt.comp v (hH_d0.comp v (childBAnn_hasFDerivAt_prod_inr 0 v))).unique hInr_1
    have hcomp_inr2 := (euc4SndCLM.hasFDerivAt.comp v (hH_d0.comp v (childBAnn_hasFDerivAt_prod_inr 0 v))).unique hInr_2
    have hrow1 : A_T v hξ + (euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInr4)) hv = 0 := by
      have h0 : euc4FstCLM (fderiv ℝ H_BC z0 h) = 0 := by rw [hh, map_zero]
      rw [hh_split, map_add, map_add] at h0
      have e1 := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L hξ) hcomp_inl1
      have e2 := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L hv) hcomp_inr1
      simp only [ContinuousLinearMap.comp_apply] at e1 e2; rw [e1, e2] at h0; exact h0
    have hrow2 : χ_C v • (euc4SndCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInl4)) hξ +
        fderiv ℝ ψ v hv = 0 := by
      have h0 : euc4SndCLM (fderiv ℝ H_BC z0 h) = 0 := by rw [hh, map_zero]
      rw [hh_split, map_add, map_add] at h0
      have e1 := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L hξ) hcomp_inl2
      have e2 := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L hv) hcomp_inr2
      simp only [ContinuousLinearMap.comp_apply, smul_apply] at e1 e2; rw [e1, e2] at h0; exact h0
    have h1_bd : c_A * ‖hξ‖ ≤ (c_A / (32 * M_T)) * ‖hv‖ := by
      have hca : c_A * ‖hξ‖ ≤ ‖A_T v hξ‖ := (hBox_est _ hqv_box).1 hξ
      rw [eq_neg_of_add_eq_zero_left hrow1, norm_neg] at hca
      have hmax_le : max 0 (‖v‖ - 1) ≤ r_mid - 1 := max_le (by linarith) (by linarith)
      have hnr : ‖euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInr4)‖ ≤ c_A / (32 * M_T) :=
        ((hDeriv_bd v hv_eps).1.trans (by gcongr)).trans (hSmall_B1.trans (min_le_right _ _))
      exact hca.trans ((ContinuousLinearMap.le_opNorm _ hv).trans (mul_le_mul_of_nonneg_right hnr (norm_nonneg hv)))
    have h2_bd : (3 / 4 : ℝ) * ‖hv‖ ≤ M_T * ‖hξ‖ := by
      have h34 : (3 / 4 : ℝ) * ‖hv‖ ≤ ‖fderiv ℝ ψ v hv‖ := (hψ_fd v (mem_closedBall_zero_iff.mpr hv2)).2.1 hv
      rw [eq_neg_of_add_eq_zero_right hrow2, norm_neg, norm_smul, Real.norm_of_nonneg (hχC_01 v).1] at h34
      have hsn : ‖euc4SndCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInl4)‖ ≤ M_T :=
        (childBAnn_opNorm_snd_inl _).trans (hBox_est _ hqv_box).2
      calc (3 / 4 : ℝ) * ‖hv‖ ≤ χ_C v * ‖(euc4SndCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInl4)) hξ‖ := h34
        _ ≤ 1 * (M_T * ‖hξ‖) := mul_le_mul (hχC_01 v).2
            ((ContinuousLinearMap.le_opNorm _ hξ).trans (mul_le_mul_of_nonneg_right hsn (norm_nonneg hξ)))
            (norm_nonneg _) zero_le_one
        _ = M_T * ‖hξ‖ := one_mul _
    have hξ_le : ‖hξ‖ ≤ ‖hv‖ / (32 * M_T) := by
      have h3 : c_A * ‖hξ‖ ≤ c_A * (‖hv‖ / (32 * M_T)) := by simpa only [div_mul_eq_mul_div, mul_div_assoc] using h1_bd
      exact le_of_mul_le_mul_left h3 hcA
    have hMξ : M_T * ‖hξ‖ ≤ ‖hv‖ / 32 := by
      have h1 := mul_le_mul_of_nonneg_left hξ_le (by linarith : (0 : ℝ) ≤ M_T)
      have h2 : M_T * (‖hv‖ / (32 * M_T)) = ‖hv‖ / 32 := by field_simp [show M_T ≠ 0 by linarith]
      linarith
    have hv0 : hv = 0 := norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg hv))
    have hξ0 : hξ = 0 := by rw [hv0, norm_zero, zero_div] at hξ_le; exact norm_eq_zero.mp (le_antisymm hξ_le (norm_nonneg hξ))
    rw [hh_split, hξ0, hv0, map_zero, map_zero, add_zero]
  -- Step 5: Open bijective neighborhood & compact injectivity extension.
  let U_bij : Set Euc4 := U_0 ∩ {z : Euc4 | Function.Bijective (fderiv ℝ H_BC z)}
  have hUbij_open : IsOpen U_bij := childBAnn_isOpen_bij_fderiv4D hU0_open hHBC_cd
  have hKBC_sub : K_BC ⊆ U_bij := fun z hz => by
    obtain ⟨⟨_, v⟩, ⟨rfl, hv1, hv2⟩, rfl⟩ := hz
    exact ⟨⟨by rw [childBAnn_euc4Fst_mk, norm_zero]; positivity,
      by rw [childBAnn_euc4Snd_mk]; linarith⟩, hKBC_bij _ ⟨(0, v), ⟨rfl, hv1, hv2⟩, rfl⟩⟩
  obtain ⟨r_inj, hr_inj0, hTh_sub, hTh_inj⟩ :=
    r2b_injOn_open_nhds_of_compact (M := Euc4) hUbij_open hKBC_cpt hKBC_sub
      (hHBC_cd.mono inter_subset_left).contMDiffOn (fun z hz => by simpa using hz.2) hKBC_inj
  let δ_BC : ℝ := min (r_inj / 2) (min (δ_0 / 4) (Δ_B / (16 * M_T)))
  refine ⟨δ_BC, lt_min (half_pos hr_inj0) (lt_min (by positivity) (by positivity)), ?_⟩
  intro δ_tor hδtor0 hδtor_le
  have hδ_rinj : δ_tor < r_inj := hδtor_le.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr_inj0))
  have hδ_δ0 : δ_tor ≤ δ_0 / 4 := hδtor_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_ΔB : M_T * δ_tor ≤ Δ_B / 16 := by
    have h1 : δ_tor ≤ Δ_B / (16 * M_T) := hδtor_le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have h2 := (le_div_iff₀ (show (0 : ℝ) < 16 * M_T by positivity)).mp h1
    linarith
  obtain ⟨hUρ_open, hUρ_sub, hρ_cd, hρ_bij, hρ_inj, hρ_norm⟩ := cdx25B_radialReverse2D_regular (by linarith) (by linarith)
  let U_ρ : Set (Euc 2) := {u : Euc 2 | 1 / 2 < ‖u‖ ∧ 0 < r_of ‖u‖}
  let preBC : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (δ_tor • L_end (euc4SndCLM z), ρ (euc4FstCLM z))
  let Φ_BC : Euc4 → Euc4 := H_BC ∘ preBC
  have hpreBC_cd : ContDiffOn ℝ ∞ preBC (euc4FstCLM ⁻¹' U_ρ) :=
    euc2ProdToEuc4CLM.contDiff.comp_contDiffOn
      ((contDiffOn_const.smul (L_end.contDiff.comp_contDiffOn euc4SndCLM.contDiff.contDiffOn)).prodMk
        (hρ_cd.comp euc4FstCLM.contDiff.contDiffOn fun _ hz => hz))
  let U_BC : Set Euc4 := (euc4FstCLM ⁻¹' U_ρ) ∩ preBC ⁻¹' U_bij
  have hUBC_open : IsOpen U_BC :=
    hpreBC_cd.continuousOn.isOpen_inter_preimage (hUρ_open.preimage euc4FstCLM.continuous) hUbij_open
  have hAnn_Th : ∀ z ∈ cdx25B_annulus, preBC z ∈ Metric.thickening r_inj K_BC := fun z hz => by
    have hv_norm : ‖ρ (euc4FstCLM z)‖ = r_of ‖euc4FstCLM z‖ := hρ_norm _ hz.1 hz.2.1
    have h0_mem : euc2ProdToEuc4 ((0 : Euc 2), ρ (euc4FstCLM z)) ∈ K_BC :=
      ⟨(0, ρ (euc4FstCLM z)), ⟨rfl, by rw [hv_norm]; dsimp only [r_of]; nlinarith [hz.1, hz.2.1, hrm1, hrm],
        by rw [hv_norm]; dsimp only [r_of]; nlinarith [hz.1, hz.2.1, hrm1, hrm]⟩, rfl⟩
    refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (0, ρ (euc4FstCLM z)), h0_mem, ?_⟩
    rw [dist_eq_norm]
    have hsub : preBC z - euc2ProdToEuc4 (0, ρ (euc4FstCLM z)) = euc2ProdToEuc4 (δ_tor • L_end (euc4SndCLM z), 0) := by
      change euc2ProdToEuc4CLM _ - euc2ProdToEuc4CLM _ = euc2ProdToEuc4CLM _
      rw [← map_sub]; congr 1; exact Prod.ext (sub_zero _) (sub_self _)
    rw [hsub]
    have hsq := childBAnn_euc2ProdToEuc4_norm_eq (δ_tor • L_end (euc4SndCLM z)) 0
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hsq
    have hnn : ‖euc2ProdToEuc4 (δ_tor • L_end (euc4SndCLM z), 0)‖ = ‖δ_tor • L_end (euc4SndCLM z)‖ := by
      nlinarith [hsq, norm_nonneg (euc2ProdToEuc4 (δ_tor • L_end (euc4SndCLM z), 0)), norm_nonneg (δ_tor • L_end (euc4SndCLM z))]
    rw [hnn, norm_smul, Real.norm_of_nonneg hδtor0.le, hLend_norm]
    exact (mul_le_of_le_one_right hδtor0.le hz.2.2).trans_lt hδ_rinj
  have hAnn_UBC : cdx25B_annulus ⊆ U_BC := fun z hz => ⟨hUρ_sub ⟨hz.1, hz.2.1⟩, hTh_sub (hAnn_Th z hz)⟩
  have hΦ_cd : ContDiffOn ℝ ∞ Φ_BC U_BC :=
    (hHBC_cd.mono inter_subset_left).comp (hpreBC_cd.mono inter_subset_left) (fun _ hz => hz.2)
  have hΦ_bij : ∀ z ∈ U_BC, Function.Bijective (fderiv ℝ Φ_BC z) := fun z hz => by
    have hHd : DifferentiableAt ℝ H_BC (preBC z) :=
      ((hHBC_cd.mono inter_subset_left).contDiffAt (hUbij_open.mem_nhds hz.2)).differentiableAt (by simp)
    have hpd : DifferentiableAt ℝ preBC z :=
      (hpreBC_cd.contDiffAt ((hUρ_open.preimage euc4FstCLM.continuous).mem_nhds hz.1)).differentiableAt (by simp)
    have hpre_bij : Function.Bijective (fderiv ℝ preBC z) := by
      suffices hinj : Function.Injective (fderiv ℝ preBC z) from
        ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
      have hρd := ((hρ_cd.contDiffAt (hUρ_open.mem_nhds hz.1)).differentiableAt (by simp)).hasFDerivAt
      have hpre_d : HasFDerivAt preBC
          (euc2ProdToEuc4CLM.comp (((δ_tor • L_end).comp euc4SndCLM).prod ((fderiv ℝ ρ (euc4FstCLM z)).comp euc4FstCLM))) z :=
        euc2ProdToEuc4CLM.hasFDerivAt.comp z
          ((((δ_tor • L_end).hasFDerivAt).comp z euc4SndCLM.hasFDerivAt).prodMk (hρd.comp z euc4FstCLM.hasFDerivAt))
      rw [hpre_d.fderiv, injective_iff_map_eq_zero]; intro h hh
      have h1 : δ_tor • L_end (euc4SndCLM h) = 0 := by simpa [childBAnn_euc4Fst_mk] using congrArg euc4FstCLM hh
      have h2 : fderiv ℝ ρ (euc4FstCLM z) (euc4FstCLM h) = 0 := by
        simpa [childBAnn_euc4Snd_mk] using congrArg euc4SndCLM hh
      have hf0 : euc4FstCLM h = 0 := (injective_iff_map_eq_zero _).mp (hρ_bij _ hz.1).1 _ h2
      have hs0 : euc4SndCLM h = 0 :=
        (injective_iff_map_eq_zero _).mp hLend_bij.1 _ ((smul_eq_zero.mp h1).resolve_left hδtor0.ne')
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod h]; change euc2ProdToEuc4 (euc4FstCLM h, euc4SndCLM h) = 0
      rw [hf0, hs0]; exact map_zero euc2ProdToEuc4CLM
    change Function.Bijective (fderiv ℝ (H_BC ∘ preBC) z)
    rw [fderiv_comp z hHd hpd]
    exact hz.2.2.comp hpre_bij
  have hΦ_inj : Set.InjOn Φ_BC cdx25B_annulus := fun z₁ hz₁ z₂ hz₂ hEq => by
    have hpre_eq := hTh_inj (hAnn_Th z₁ hz₁) (hAnn_Th z₂ hz₂) hEq
    have h1 := congrArg euc4FstCLM hpre_eq
    have h2 := congrArg euc4SndCLM hpre_eq
    simp only [preBC, childBAnn_euc4Fst_mk, childBAnn_euc4Snd_mk] at h1 h2
    have hu_eq := hρ_inj ⟨hz₁.1, hz₁.2.1⟩ ⟨hz₂.1, hz₂.2.1⟩ h2
    have hw_eq := hLend_bij.1 (smul_right_injective (Euc 2) hδtor0.ne' h1)
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂]
    exact congrArg euc2ProdToEuc4 (Prod.ext hu_eq hw_eq)
  refine ⟨U_BC, Φ_BC, hUBC_open, hAnn_UBC, hΦ_cd, hΦ_bij, hΦ_inj, ?_, ?_, ?_⟩
  · intro q
    have hu1 : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have hρ1 : ρ q.1.1.1 = r_mid • q.1.1.1 := by dsimp only [ρ, r_of]; rw [hu1]; simp
    have hnormM : ‖r_mid • (q.1.1 : Euc 2)‖ = r_mid := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), hu1, mul_one]
    have hχ0 : χ_C (r_mid • q.1.1.1) = 0 := hχC_0 _ (by rw [hnormM]; dsimp [Δ_C]; linarith)
    have hψM : ψ (r_mid • q.1.1.1) = r_mid • q.1.1.1 := hψ_hi _ (by rw [hnormM]; linarith)
    change H_BC (euc2ProdToEuc4 (δ_tor • L_end q.1.2.1, ρ q.1.1.1)) = _
    rw [hρ1]; dsimp only [H_BC]
    simp only [childBAnn_euc4Fst_mk, childBAnn_euc4Snd_mk, hχ0, zero_smul, add_zero, hψM, map_smul]
  · intro q
    have hu1 : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have hnorm32 : ‖(3 / 2 : ℝ) • (q.1.1 : Euc 2)‖ = 3 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), hu1, mul_one]
    have hρ32 : ρ ((3 / 2 : ℝ) • q.1.1.1) = r_end • q.1.1.1 := by
      dsimp only [ρ, r_of]; rw [hnorm32, smul_smul]; congr 1; ring
    have hnormE : ‖r_end • (q.1.1 : Euc 2)‖ = r_end := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), hu1, mul_one]
    have hχ1 : χ_C (r_end • q.1.1.1) = 1 := hχC_1 _ (by rw [hnormE]; linarith)
    have hψE : ψ (r_end • q.1.1.1) = euc4SndCLM (T (euc2ProdToEuc4 (q_ex, r_end • q.1.1.1))) :=
      hψ_lo _ (by rw [hnormE]; linarith)
    change H_BC (euc2ProdToEuc4 (δ_tor • L_end q.1.2.1, ρ ((3 / 2 : ℝ) • q.1.1.1))) = _
    rw [hρ32]; dsimp only [H_BC]
    simp only [childBAnn_euc4Fst_mk, childBAnn_euc4Snd_mk, hχ1, one_smul, hψE]
    rw [show euc4FstCLM (T (euc2ProdToEuc4 (q_ex, r_end • q.1.1.1))) + A_T (r_end • q.1.1.1) (δ_tor • L_end q.1.2.1) +
        (euc4FstCLM (T (euc2ProdToEuc4 (q_ex + δ_tor • L_end q.1.2.1, r_end • q.1.1.1))) -
          euc4FstCLM (T (euc2ProdToEuc4 (q_ex, r_end • q.1.1.1))) - A_T (r_end • q.1.1.1) (δ_tor • L_end q.1.2.1)) =
        euc4FstCLM (T (euc2ProdToEuc4 (q_ex + δ_tor • L_end q.1.2.1, r_end • q.1.1.1))) by abel,
      show euc4SndCLM (T (euc2ProdToEuc4 (q_ex, r_end • q.1.1.1))) +
        (euc4SndCLM (T (euc2ProdToEuc4 (q_ex + δ_tor • L_end q.1.2.1, r_end • q.1.1.1))) -
          euc4SndCLM (T (euc2ProdToEuc4 (q_ex, r_end • q.1.1.1)))) =
        euc4SndCLM (T (euc2ProdToEuc4 (q_ex + δ_tor • L_end q.1.2.1, r_end • q.1.1.1))) by abel]
    exact euc2ProdToEuc4_euc4ToEuc2Prod _
  · intro z hz
    let v_z := ρ (euc4FstCLM z)
    let ξ := δ_tor • L_end (euc4SndCLM z)
    have hξ_norm : ‖ξ‖ ≤ δ_tor := by
      dsimp only [ξ]; rw [norm_smul, Real.norm_of_nonneg hδtor0.le, hLend_norm]
      exact mul_le_of_le_one_right hδtor0.le hz.2.2
    have hv_norm : ‖v_z‖ = r_of ‖euc4FstCLM z‖ := hρ_norm (euc4FstCLM z) hz.1 hz.2.1
    have hv_hi : ‖v_z‖ ≤ r_mid := by rw [hv_norm]; dsimp only [r_of]; nlinarith [hz.1, hz.2.1, hrm1, hrm]
    have hT_lip : ‖T (euc2ProdToEuc4 (q_ex + ξ, v_z)) - T (euc2ProdToEuc4 (q_ex, v_z))‖ ≤ M_T * δ_tor := by
      have hconv : Convex ℝ (childBAnnProdBox p_0 δ_0 (1 + ε_0)) :=
        ((convex_closedBall p_0 δ_0).prod (convex_closedBall (0 : Euc 2) (1 + ε_0))).linear_image
          euc2ProdToEuc4CLM.toLinearMap
      have h1_mem : euc2ProdToEuc4 (q_ex, v_z) ∈ childBAnnProdBox p_0 δ_0 (1 + ε_0) :=
        ⟨(q_ex, v_z), ⟨hqex_d0, mem_closedBall_zero_iff.mpr (hv_hi.trans hrm_le)⟩, rfl⟩
      have h2_mem : euc2ProdToEuc4 (q_ex + ξ, v_z) ∈ childBAnnProdBox p_0 δ_0 (1 + ε_0) := by
        refine ⟨(q_ex + ξ, v_z), ⟨?_, mem_closedBall_zero_iff.mpr (hv_hi.trans hrm_le)⟩, rfl⟩
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_right_comm]
        exact (norm_add_le _ _).trans (by linarith [show ‖q_ex - p_0‖ ≤ δ_0 / 2 by simpa [Metric.mem_closedBall, dist_eq_norm] using hqex])
      have hdiff_on : DifferentiableOn ℝ T (childBAnnProdBox p_0 δ_0 (1 + ε_0)) := fun q hq => by
        obtain ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩ := hq
        exact ((hT_cd.contDiffAt (hWt_open.mem_nhds (hBox_sub ⟨(u, v),
          ⟨Metric.closedBall_subset_closedBall (by linarith) hu, Metric.closedBall_subset_closedBall (by linarith) hv⟩, rfl⟩))).differentiableAt (by simp)).differentiableWithinAt
      have hmv := hconv.norm_image_sub_le_of_norm_fderiv_le hdiff_on (fun q hq => (hBox_est q hq).2) h1_mem h2_mem
      rw [childBAnn_euc4_dist_inl] at hmv
      exact hmv.trans (mul_le_mul_of_nonneg_left hξ_norm (by linarith))
    have hAT_ξ : ‖A_T v_z ξ‖ ≤ M_T * δ_tor := by
      have h1_mem : euc2ProdToEuc4 (q_ex, v_z) ∈ childBAnnProdBox p_0 δ_0 (1 + ε_0) :=
        ⟨(q_ex, v_z), ⟨hqex_d0, mem_closedBall_zero_iff.mpr (hv_hi.trans hrm_le)⟩, rfl⟩
      exact (ContinuousLinearMap.le_opNorm _ ξ).trans
        (mul_le_mul ((childBAnn_opNorm_fst_inl _).trans (hBox_est _ h1_mem).2) hξ_norm (norm_nonneg _) (by linarith))
    have hfst_bd : ‖(euc4ToEuc2Prod (Φ_BC z)).1 - euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_z)))‖ ≤ 2 * M_T * δ_tor := by
      have hEq : (euc4ToEuc2Prod (Φ_BC z)).1 - euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_z))) =
          (1 - χ_C v_z) • A_T v_z ξ +
            χ_C v_z • (euc4FstCLM (T (euc2ProdToEuc4 (q_ex + ξ, v_z)) - T (euc2ProdToEuc4 (q_ex, v_z)))) := by
        change euc4FstCLM (H_BC (preBC z)) - _ = _
        dsimp only [H_BC, preBC]; simp only [childBAnn_euc4Fst_mk, childBAnn_euc4Snd_mk, map_sub]
        change (euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_z))) + A_T v_z ξ +
          χ_C v_z • (euc4FstCLM (T (euc2ProdToEuc4 (q_ex + ξ, v_z))) -
            euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_z))) - A_T v_z ξ)) -
          euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_z))) = _
        rw [sub_smul, one_smul, smul_sub, smul_sub]; abel
      rw [hEq]
      have h1 : ‖(1 - χ_C v_z) • A_T v_z ξ‖ ≤ M_T * δ_tor := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith [(hχC_01 v_z).2])]
        exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [(hχC_01 v_z).1])).trans hAT_ξ
      have h2 : ‖χ_C v_z • (euc4FstCLM (T (euc2ProdToEuc4 (q_ex + ξ, v_z)) - T (euc2ProdToEuc4 (q_ex, v_z))))‖ ≤ M_T * δ_tor := by
        rw [norm_smul, Real.norm_of_nonneg (hχC_01 v_z).1]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hχC_01 v_z).2).trans ((childBAnn_euc4Fst_norm_le _).trans hT_lip)
      linarith [norm_add_le ((1 - χ_C v_z) • A_T v_z ξ)
        (χ_C v_z • (euc4FstCLM (T (euc2ProdToEuc4 (q_ex + ξ, v_z)) - T (euc2ProdToEuc4 (q_ex, v_z)))))]
    have hsnd_bd : ‖(euc4ToEuc2Prod (Φ_BC z)).2 - v_z‖ ≤
        2 * M_T * (‖q_ex - p_0‖ + (r_mid - 1) ^ 2) + M_T * δ_tor := by
      have hEq : (euc4ToEuc2Prod (Φ_BC z)).2 - v_z =
          (ψ v_z - v_z) + χ_C v_z • (euc4SndCLM (T (euc2ProdToEuc4 (q_ex + ξ, v_z)) - T (euc2ProdToEuc4 (q_ex, v_z)))) := by
        change euc4SndCLM (H_BC (preBC z)) - v_z = _
        dsimp only [H_BC, preBC]; simp only [childBAnn_euc4Fst_mk, childBAnn_euc4Snd_mk, map_sub]
        change (ψ v_z + χ_C v_z • (euc4SndCLM (T (euc2ProdToEuc4 (q_ex + ξ, v_z))) -
          euc4SndCLM (T (euc2ProdToEuc4 (q_ex, v_z))))) - v_z = _; abel
      rw [hEq]
      have h1 := hψ_err v_z (mem_closedBall_zero_iff.mpr hv_hi)
      have h2 : ‖χ_C v_z • (euc4SndCLM (T (euc2ProdToEuc4 (q_ex + ξ, v_z)) - T (euc2ProdToEuc4 (q_ex, v_z))))‖ ≤ M_T * δ_tor := by
        rw [norm_smul, Real.norm_of_nonneg (hχC_01 v_z).1]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hχC_01 v_z).2).trans ((childBAnn_euc4Snd_norm_le _).trans hT_lip)
      linarith [norm_add_le (ψ v_z - v_z)
        (χ_C v_z • (euc4SndCLM (T (euc2ProdToEuc4 (q_ex + ξ, v_z)) - T (euc2ProdToEuc4 (q_ex, v_z)))))]
    have hp2_le : ‖(euc4ToEuc2Prod (Φ_BC z)).2‖ ≤ r_mid := by
      by_cases hhi : r_mid - Δ_B / 4 ≤ ‖v_z‖
      · have hχ0 : χ_C v_z = 0 := hχC_0 _ (by dsimp [Δ_B, Δ_C] at *; linarith)
        have hψid : ψ v_z = v_z := hψ_hi _ hhi
        have hEq : (euc4ToEuc2Prod (Φ_BC z)).2 = v_z := by
          change euc4SndCLM (H_BC (preBC z)) = v_z
          dsimp only [H_BC, preBC]; simp only [childBAnn_euc4Fst_mk, childBAnn_euc4Snd_mk]
          change ψ v_z + χ_C v_z • _ = v_z; rw [hχ0, zero_smul, add_zero, hψid]
        rw [hEq]; exact hv_hi
      · have hlt : ‖v_z‖ < r_mid - Δ_B / 4 := not_le.mp hhi
        have herr_B : 2 * M_T * (‖q_ex - p_0‖ + (r_mid - 1) ^ 2) ≤ Δ_B / 16 := by
          have h1 : 2 * M_st * (2 * M_T * (‖q_ex - p_0‖ + (r_mid - 1) ^ 2)) ≤ Δ_B / 8 := by
            have := (div_mul_eq_mul_div (2 * M_st) (2 * M_T * (‖q_ex - p_0‖ + (r_mid - 1) ^ 2)) Δ_B).symm ▸ hSmall_B2
            linarith [(div_le_iff₀ hΔB).mp this]
          nlinarith [hMst1, show 0 ≤ 2 * M_T * (‖q_ex - p_0‖ + (r_mid - 1) ^ 2) by positivity]
        linarith [norm_sub_norm_le (euc4ToEuc2Prod (Φ_BC z)).2 v_z]
    refine ⟨hfst_bd, hsnd_bd, hp2_le, fun hlo => ?_⟩
    have hχ1 : χ_C v_z = 1 := hχC_1 _ (by rw [hv_norm]; exact hlo)
    have hψE : ψ v_z = euc4SndCLM (T (euc2ProdToEuc4 (q_ex, v_z))) :=
      hψ_lo _ (by rw [hv_norm]; dsimp [Δ_B, Δ_C] at *; linarith)
    change H_BC (preBC z) = _; dsimp only [H_BC, preBC]
    simp only [childBAnn_euc4Fst_mk, childBAnn_euc4Snd_mk]
    change euc2ProdToEuc4 (euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_z))) + A_T v_z ξ +
        χ_C v_z • (euc4FstCLM (T (euc2ProdToEuc4 (q_ex + ξ, v_z))) -
          euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_z))) - A_T v_z ξ),
      ψ v_z + χ_C v_z • (euc4SndCLM (T (euc2ProdToEuc4 (q_ex + ξ, v_z))) -
        euc4SndCLM (T (euc2ProdToEuc4 (q_ex, v_z))))) = _
    rw [hχ1, one_smul, hψE,
      show euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_z))) + A_T v_z ξ +
        (euc4FstCLM (T (euc2ProdToEuc4 (q_ex + ξ, v_z))) -
          euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_z))) - A_T v_z ξ) =
        euc4FstCLM (T (euc2ProdToEuc4 (q_ex + ξ, v_z))) by abel,
      show euc4SndCLM (T (euc2ProdToEuc4 (q_ex, v_z))) +
        (euc4SndCLM (T (euc2ProdToEuc4 (q_ex + ξ, v_z))) -
          euc4SndCLM (T (euc2ProdToEuc4 (q_ex, v_z)))) =
        euc4SndCLM (T (euc2ProdToEuc4 (q_ex + ξ, v_z))) by abel]
    exact euc2ProdToEuc4_euc4ToEuc2Prod _

#print axioms cdx25B_seamPhaseBC_regular
end Poincare4DModern.Core
