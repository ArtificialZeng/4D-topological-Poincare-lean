import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_52A_SeamBridgePhaseA4D

/-! Phase BC of the Euclidean 4D seam bridge (`Cdx25B2_52B_SeamBridgePhaseBC4D`):
connects the affine-fiber output of Phase A at `‖v‖ = r_mid` (`(T₁(q_ex, v) + δ_tor • A_T(v)(L_end w), v)`)
smoothly through normal-blend `ψ` (`[r_mid₁, r_mid]`) and Taylor homotopy `χ_C` (`[r_end, r_mid₁]`)
to exact `T(q_ex + δ_tor • L_end w, r_end • u)` at `‖u‖ = 3/2`, with:
- `‖euc4SndCLM (B.F z)‖ ≤ r_mid` on all of `cdx25B_annulus` (radial separation from Phase A's `openAnnulus`!),
- exact equality `B.F z = T(q_ex + δ_tor • L_end w, v_z)` for `‖v_z‖ ≤ r_end + (r_mid₁ - r_end) / 4`,
- explicit lower bound on `‖euc4SndCLM (B.F z)‖` for `‖v_z‖ > r_end + (r_mid₁ - r_end) / 4`
  (separating `B.F '' cdx25B_openAnnulus` from Corner 1 / Far Leg!). -/

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- **Phase BC Euclidean 4D Regular Seam Bridge (`cdx25B2_seamBridge_phaseBC`)**:
builds the regular annulus `B : Cdx25B2RegularAnnulus Euc4` on `r ∈ [r_end, r_mid]` using
`childBAnn_seamTransition_normalBlend_diffeo`, `childBAnn_phaseBC_bij_and_inj`, and
`cdx25B2_radialReverse2D_props`. -/
theorem cdx25B2_seamBridge_phaseBC
    (T : Euc4 → Euc4) {W : Set Euc4} (hW : IsOpen W)
    (p₀ a q_ex : Euc 2)
    (hT_cd : ContDiffOn ℝ ∞ T W)
    (Est : Cdx25B2SeamEstimateData T W p₀ a)
    (L_end : Euc 2 →L[ℝ] Euc 2) (hLend_norm : ∀ w, ‖L_end w‖ = ‖w‖) (hLend_bij : Bijective L_end)
    {r_end r_mid₁ r_mid δ_tor : ℝ}
    (hrend1 : 1 < r_end) (hrmid1_gt : r_end < r_mid₁) (hrmid_gt : r_mid₁ < r_mid)
    (hrmid_le : r_mid ≤ 1 + Est.ε₀)
    (hqex_le : ‖q_ex - p₀‖ ≤ Est.δ₀ / 2)
    (hδtor0 : 0 < δ_tor) (hδtor_le : δ_tor ≤ min (Est.δ₀ / 2) 1)
    (hSmall1 : Est.M_T * (‖q_ex - p₀‖ + (r_mid - 1)) ≤ min (1 / 8) (Est.c_A / (32 * Est.M_T)))
    (hSmall2 : (2 * Est.M_st / (r_mid - r_mid₁)) *
      (2 * Est.M_T * (‖q_ex - p₀‖ + (r_mid - 1) ^ 2)) ≤ 1 / 8)
    (hδtor_C : Est.M_T * δ_tor ≤
      min (min (Est.c_A / 4) (Est.c_A / (192 * Est.M_T))) (min (1 / 8) ((r_mid - r_mid₁) / 16)))
    (hδtor_C2 : (2 * Est.M_st / (r_mid₁ - r_end)) * (Est.M_T * δ_tor) ≤
      min (Est.c_A / (64 * Est.M_T)) (1 / 8)) :
    let A_T : Euc 2 → (Euc 2 →L[ℝ] Euc 2) := fun v =>
      euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInl4)
    let T₁ : Euc 2 → Euc 2 := fun v => euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v)))
    ∃ B : Cdx25B2RegularAnnulus Euc4,
      (∀ q : attachingRegion, B.F (handleToEuc4 q.1) =
        euc2ProdToEuc4 (T₁ (r_mid • q.1.1.1) + δ_tor • A_T (r_mid • q.1.1.1) (L_end q.1.2.1),
          r_mid • q.1.1.1)) ∧
      (∀ q : attachingRegion, B.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        T (euc2ProdToEuc4 (q_ex + δ_tor • L_end q.1.2.1, r_end • q.1.1.1))) ∧
      (∀ z ∈ cdx25B_annulus,
        let u := (euc4ToEuc2Prod z).1
        let w := (euc4ToEuc2Prod z).2
        let r_z := r_mid - 2 * (r_mid - r_end) * (‖u‖ - 1)
        let v_z := r_z • (‖u‖⁻¹ • u)
        ‖euc4SndCLM (B.F z)‖ ≤ r_mid ∧
        ‖euc4FstCLM (B.F z) - T₁ v_z‖ ≤ 2 * Est.M_T * δ_tor ∧
        ‖euc4SndCLM (B.F z) - v_z‖ ≤
          2 * Est.M_T * (‖q_ex - p₀‖ + (r_mid - 1) ^ 2) + Est.M_T * δ_tor ∧
        (r_z ≤ r_end + (r_mid₁ - r_end) / 4 →
          B.F z = T (euc2ProdToEuc4 (q_ex + δ_tor • L_end w, v_z)))) := by
  intro A_T T₁
  have hMT0 : 0 < Est.M_T := by linarith [Est.hM]
  have hMst0 : 0 < Est.M_st := by linarith [Est.hS]
  have hΔB : 0 < r_mid - r_mid₁ := sub_pos.mpr hrmid_gt
  have hΔC : 0 < r_mid₁ - r_end := sub_pos.mpr hrmid1_gt
  have hqex_mem : q_ex ∈ Metric.closedBall p₀ Est.δ₀ := by
    rw [mem_closedBall, dist_eq_norm]; linarith [Est.hδ]
  have hδtor_δ0 : δ_tor ≤ Est.δ₀ / 2 := hδtor_le.trans (min_le_left _ _)
  have hδtor_1 : δ_tor ≤ 1 := hδtor_le.trans (min_le_right _ _)
  have hMemBox : ∀ {ξ v : Euc 2}, ξ ∈ Metric.closedBall (0 : Euc 2) δ_tor →
      v ∈ Metric.closedBall (0 : Euc 2) r_mid →
      euc2ProdToEuc4 (q_ex + ξ, v) ∈ childBAnnProdBox p₀ Est.δ₀ (1 + Est.ε₀) := fun {ξ v} hξ hv => by
    refine ⟨(q_ex + ξ, v), ⟨?_, Metric.closedBall_subset_closedBall hrmid_le hv⟩, rfl⟩
    rw [mem_closedBall, dist_eq_norm, show q_ex + ξ - p₀ = (q_ex - p₀) + ξ by abel]
    exact (norm_add_le _ _).trans (by linarith [mem_closedBall_zero_iff.mp hξ])
  have hMemBox0 : ∀ {v : Euc 2}, v ∈ Metric.closedBall (0 : Euc 2) r_mid →
      euc2ProdToEuc4 (q_ex, v) ∈ childBAnnProdBox p₀ Est.δ₀ (1 + Est.ε₀) := fun {v} hv => by
    simpa only [add_zero] using hMemBox (mem_closedBall_self hδtor0.le) hv
  have hBoxSubW : childBAnnProdBox p₀ Est.δ₀ (1 + Est.ε₀) ⊆ W := fun q hq => by
    rcases hq with ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    exact Est.hBox ⟨(x, y), ⟨Metric.closedBall_subset_closedBall (by linarith [Est.hδ]) hx,
      Metric.closedBall_subset_closedBall (by linarith [Est.hε]) hy⟩, rfl⟩
  -- Step 1: Normal-blend diffeomorphism `ψ` on `[r_mid₁, r_mid]` via `childBAnn_seamTransition_normalBlend_diffeo`:
  have hψ_all := childBAnn_seamTransition_normalBlend_diffeo T hW hT_cd Est.hBox
    Est.hδ Est.hε Est.hM Est.hS Est.hSbound hqex_mem (by linarith) hrmid_gt hrmid_le
    (fun v hv => (Est.hTaylor q_ex hqex_mem v hv).2.1)
    (fun v hv => (Est.hTaylor q_ex hqex_mem v hv).2.2.2)
    (hSmall1.trans (min_le_left _ _)) hSmall2
  set ψ : Euc 2 → Euc 2 := fun v =>
    v + (1 - Real.smoothTransition ((‖v‖ - (r_mid₁ + (r_mid - r_mid₁) / 4)) / ((r_mid - r_mid₁) / 2))) •
      (euc4SndCLM (T (euc2ProdToEuc4 (q_ex, v))) - v)
  obtain ⟨hψ_cd, hψ_d, hψ_bilip, hψ_lo_eq, hψ_hi_eq, hψ_dist⟩ := hψ_all
  -- Step 2: Cutoff `χ_C` on `[r_end, r_mid₁]`:
  have hχC_all := childBAnn_radialCutoff_props
    (r_a := r_end + (r_mid₁ - r_end) / 4) (r_b := r_mid₁ - (r_mid₁ - r_end) / 4)
    (by linarith) (by linarith) Est.hSbound (by linarith)
  rw [show (r_mid₁ - (r_mid₁ - r_end) / 4) - (r_end + (r_mid₁ - r_end) / 4) = (r_mid₁ - r_end) / 2 by ring] at hχC_all
  set χ_C : Euc 2 → ℝ := fun v =>
    1 - Real.smoothTransition ((‖v‖ - (r_end + (r_mid₁ - r_end) / 4)) / ((r_mid₁ - r_end) / 2))
  obtain ⟨hχC_cd, hχC_01, hχC_1, hχC_0, hχC_fd⟩ := hχC_all
  have hχC_fd' : ∀ v : Euc 2, ‖fderiv ℝ χ_C v‖ ≤ 2 * Est.M_st / (r_mid₁ - r_end) := fun v => by
    have h := hχC_fd v; rwa [div_div_eq_mul_div, mul_comm Est.M_st 2] at h
  -- Step 3: Phase-BC map `Ψ_BC` on open `U_0`:
  let T₂ : Euc 2 → Euc 2 := fun v => euc4SndCLM (T (euc2ProdToEuc4 (q_ex, v)))
  let R₁ : Euc 2 → Euc 2 → Euc 2 := fun ξ v => euc4FstCLM (T (euc2ProdToEuc4 (q_ex + ξ, v))) - T₁ v - A_T v ξ
  let R₂ : Euc 2 → Euc 2 → Euc 2 := fun ξ v => euc4SndCLM (T (euc2ProdToEuc4 (q_ex + ξ, v))) - T₂ v
  let Ψ_BC : Euc4 → Euc4 := fun z =>
    let ξ := euc4FstCLM z; let v := euc4SndCLM z
    euc2ProdToEuc4 (T₁ v + A_T v ξ + χ_C v • R₁ ξ v, ψ v + χ_C v • R₂ ξ v)
  let U_0 : Set Euc4 :=
    euc4FstCLM ⁻¹' Metric.ball (0 : Euc 2) Est.δ₀ ∩
    euc4SndCLM ⁻¹' Metric.ball (0 : Euc 2) (1 + 2 * Est.ε₀)
  have hU0_open : IsOpen U_0 :=
    (Metric.isOpen_ball.preimage euc4FstCLM.continuous).inter
      (Metric.isOpen_ball.preimage euc4SndCLM.continuous)
  have hBox_U0 : childBAnnProdBox 0 δ_tor r_mid ⊆ U_0 := by
    rintro _ ⟨⟨ξ, v⟩, ⟨hξ, hv⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, childBAnn_euc4Fst_mk]
      linarith [mem_closedBall_zero_iff.mp hξ, Est.hδ]
    · simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, childBAnn_euc4Snd_mk]
      linarith [mem_closedBall_zero_iff.mp hv, Est.hε]
  have hU0_qex_W : ∀ z ∈ U_0, euc2ProdToEuc4 (q_ex, euc4SndCLM z) ∈ W := fun z hz =>
    Est.hBox ⟨(q_ex, euc4SndCLM z), ⟨Metric.closedBall_subset_closedBall (by linarith [Est.hδ]) hqex_mem,
      Metric.ball_subset_closedBall hz.2⟩, rfl⟩
  have hU0_qexξ_W : ∀ z ∈ U_0, euc2ProdToEuc4 (q_ex + euc4FstCLM z, euc4SndCLM z) ∈ W := fun z hz => by
    refine Est.hBox ⟨(q_ex + euc4FstCLM z, euc4SndCLM z), ⟨?_, Metric.ball_subset_closedBall hz.2⟩, rfl⟩
    rw [mem_closedBall, dist_eq_norm, show q_ex + euc4FstCLM z - p₀ = (q_ex - p₀) + euc4FstCLM z by abel]
    exact (norm_add_le _ _).trans (by linarith [mem_ball_zero_iff.mp hz.1, Est.hδ])
  have hTfd_cd : ContDiffOn ℝ ∞ (fderiv ℝ T) W := hT_cd.fderiv_of_isOpen hW (m := ∞) (by simp)
  have hΨ_cd : ContDiffOn ℝ ∞ Ψ_BC U_0 := by
    have hmap0 : ContDiffOn ℝ ∞ (fun z : Euc4 => euc2ProdToEuc4 (q_ex, euc4SndCLM z)) U_0 :=
      (euc2ProdToEuc4CLM.contDiff.comp (contDiff_const.prodMk euc4SndCLM.contDiff)).contDiffOn
    have hmap1 : ContDiffOn ℝ ∞ (fun z : Euc4 => euc2ProdToEuc4 (q_ex + euc4FstCLM z, euc4SndCLM z)) U_0 :=
      (euc2ProdToEuc4CLM.contDiff.comp ((contDiff_const.add euc4FstCLM.contDiff).prodMk euc4SndCLM.contDiff)).contDiffOn
    have hT0_cd : ContDiffOn ℝ ∞ (fun z : Euc4 => T (euc2ProdToEuc4 (q_ex, euc4SndCLM z))) U_0 :=
      hT_cd.comp hmap0 hU0_qex_W
    have hT1_cd : ContDiffOn ℝ ∞ (fun z : Euc4 => T (euc2ProdToEuc4 (q_ex + euc4FstCLM z, euc4SndCLM z))) U_0 :=
      hT_cd.comp hmap1 hU0_qexξ_W
    have hAT_cd : ContDiffOn ℝ ∞ (fun z : Euc4 => A_T (euc4SndCLM z) (euc4FstCLM z)) U_0 := by
      have hfd0 : ContDiffOn ℝ ∞ (fun z : Euc4 => fderiv ℝ T (euc2ProdToEuc4 (q_ex, euc4SndCLM z))) U_0 :=
        hTfd_cd.comp hmap0 hU0_qex_W
      have happ : ContDiffOn ℝ ∞ (fun z : Euc4 =>
          (fderiv ℝ T (euc2ProdToEuc4 (q_ex, euc4SndCLM z))) (childBAnnInl4 (euc4FstCLM z))) U_0 :=
        hfd0.clm_apply (childBAnnInl4.contDiff.comp euc4FstCLM.contDiff).contDiffOn
      exact euc4FstCLM.contDiff.comp_contDiffOn happ
    have hT1f_cd : ContDiffOn ℝ ∞ (fun z : Euc4 => T₁ (euc4SndCLM z)) U_0 :=
      euc4FstCLM.contDiff.comp_contDiffOn hT0_cd
    have hT2f_cd : ContDiffOn ℝ ∞ (fun z : Euc4 => T₂ (euc4SndCLM z)) U_0 :=
      euc4SndCLM.contDiff.comp_contDiffOn hT0_cd
    have hχ_cd' : ContDiffOn ℝ ∞ (fun z : Euc4 => χ_C (euc4SndCLM z)) U_0 :=
      (hχC_cd.comp euc4SndCLM.contDiff).contDiffOn
    have hR1_cd : ContDiffOn ℝ ∞ (fun z : Euc4 => R₁ (euc4FstCLM z) (euc4SndCLM z)) U_0 :=
      ((euc4FstCLM.contDiff.comp_contDiffOn hT1_cd).sub hT1f_cd).sub hAT_cd
    have hR2_cd : ContDiffOn ℝ ∞ (fun z : Euc4 => R₂ (euc4FstCLM z) (euc4SndCLM z)) U_0 :=
      (euc4SndCLM.contDiff.comp_contDiffOn hT1_cd).sub hT2f_cd
    have hψ_cd' : ContDiffOn ℝ ∞ (fun z : Euc4 => ψ (euc4SndCLM z)) U_0 :=
      hψ_cd.comp euc4SndCLM.contDiff.contDiffOn (fun _ hz => hz.2)
    exact euc2ProdToEuc4CLM.contDiff.comp_contDiffOn
      (((hT1f_cd.add hAT_cd).add (hχ_cd'.smul hR1_cd)).prodMk (hψ_cd'.add (hχ_cd'.smul hR2_cd)))
  -- Step 4: Verify all 6 quantitative Taylor/contraction hypotheses of `childBAnn_phaseBC_bij_and_inj`:
  have hLipT : ∀ {a b : Euc4}, a ∈ childBAnnProdBox p₀ Est.δ₀ (1 + Est.ε₀) →
      b ∈ childBAnnProdBox p₀ Est.δ₀ (1 + Est.ε₀) →
      ‖fderiv ℝ T a - fderiv ℝ T b‖ ≤ Est.M_T * ‖a - b‖ := fun ha hb =>
    childBAnn_fderiv_lip_on_prodBox hW hT_cd hBoxSubW (fun q hq => (Est.hBlock q hq).2.2.2) ha hb
  have hR1_dξ : ∀ v ∈ Metric.closedBall (0 : Euc 2) r_mid, ∀ ξ ∈ Metric.closedBall (0 : Euc 2) δ_tor,
      ∃ L : Euc 2 →L[ℝ] Euc 2, HasFDerivAt (fun x => R₁ x v) L ξ ∧ ‖L‖ ≤ Est.M_T * δ_tor := fun v hv ξ hξ => by
    have hTd := ((hT_cd.contDiffAt (hW.mem_nhds (hBoxSubW (hMemBox hξ hv)))).differentiableAt (by simp)).hasFDerivAt
    have h1 := euc4FstCLM.hasFDerivAt.comp ξ (hTd.comp ξ (childBAnn_hasFDerivAt_prod_inl q_ex v ξ))
    have hd : HasFDerivAt (fun x => R₁ x v)
        (euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex + ξ, v))).comp childBAnnInl4) - A_T v) ξ :=
      ((h1.sub_const (T₁ v)).sub (A_T v).hasFDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun _ => rfl)
    refine ⟨_, hd, ?_⟩
    calc ‖euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex + ξ, v))).comp childBAnnInl4) - A_T v‖
        ≤ ‖fderiv ℝ T (euc2ProdToEuc4 (q_ex + ξ, v)) - fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))‖ :=
          childBAnn_clm_block_sub_norm_le childBAnn_euc4FstCLM_opNorm_le childBAnn_clm_opNorm_le_one_inl4 _ _
      _ ≤ Est.M_T * ‖euc2ProdToEuc4 (q_ex + ξ, v) - euc2ProdToEuc4 (q_ex, v)‖ :=
          hLipT (hMemBox hξ hv) (hMemBox0 hv)
      _ = Est.M_T * ‖ξ‖ := by rw [childBAnn_euc4_dist_inl]
      _ ≤ Est.M_T * δ_tor := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hξ) hMT0.le
  have hR1_lip_ξ : ∀ v ∈ Metric.closedBall (0 : Euc 2) r_mid,
      ∀ ξ₁ ∈ Metric.closedBall (0 : Euc 2) δ_tor, ∀ ξ₂ ∈ Metric.closedBall (0 : Euc 2) δ_tor,
        ‖R₁ ξ₁ v - R₁ ξ₂ v‖ ≤ (Est.M_T * δ_tor) * ‖ξ₁ - ξ₂‖ := fun v hv ξ₁ hξ₁ ξ₂ hξ₂ =>
    (convex_closedBall (0 : Euc 2) δ_tor).norm_image_sub_le_of_norm_fderiv_le
      (fun ξ hξ => let ⟨_, hd, _⟩ := hR1_dξ v hv ξ hξ; hd.differentiableAt)
      (fun ξ hξ => let ⟨_, hd, hbd⟩ := hR1_dξ v hv ξ hξ; hd.fderiv ▸ hbd) hξ₂ hξ₁
  have hR1_val : ∀ v ∈ Metric.closedBall (0 : Euc 2) r_mid, ∀ ξ ∈ Metric.closedBall (0 : Euc 2) δ_tor,
      ‖R₁ ξ v‖ ≤ Est.M_T * δ_tor := fun v hv ξ hξ => by
    have h0 : R₁ 0 v = 0 := by simp [R₁, T₁]
    have h1 := hR1_lip_ξ v hv ξ hξ 0 (mem_closedBall_self hδtor0.le)
    rw [h0, sub_zero, sub_zero] at h1
    exact h1.trans (mul_le_of_le_one_right (by positivity) ((mem_closedBall_zero_iff.mp hξ).trans hδtor_1))
  have hR2_dξ : ∀ v ∈ Metric.closedBall (0 : Euc 2) r_mid, ∀ ξ ∈ Metric.closedBall (0 : Euc 2) δ_tor,
      ∃ L : Euc 2 →L[ℝ] Euc 2, HasFDerivAt (fun x => R₂ x v) L ξ ∧ ‖L‖ ≤ Est.M_T := fun v hv ξ hξ => by
    have hTd := ((hT_cd.contDiffAt (hW.mem_nhds (hBoxSubW (hMemBox hξ hv)))).differentiableAt (by simp)).hasFDerivAt
    have hd : HasFDerivAt (fun x => R₂ x v)
        (euc4SndCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex + ξ, v))).comp childBAnnInl4)) ξ := by
      simpa only [R₂, Function.comp_def, sub_zero] using
        (euc4SndCLM.hasFDerivAt.comp ξ (hTd.comp ξ (childBAnn_hasFDerivAt_prod_inl q_ex v ξ))).sub_const (T₂ v)
    exact ⟨_, hd, (childBAnn_opNorm_snd_inl _).trans (Est.hBlock _ (hMemBox hξ hv)).2.2.1⟩
  have hR2_lip_ξ : ∀ v ∈ Metric.closedBall (0 : Euc 2) r_mid,
      ∀ ξ₁ ∈ Metric.closedBall (0 : Euc 2) δ_tor, ∀ ξ₂ ∈ Metric.closedBall (0 : Euc 2) δ_tor,
        ‖R₂ ξ₁ v - R₂ ξ₂ v‖ ≤ Est.M_T * ‖ξ₁ - ξ₂‖ := fun v hv ξ₁ hξ₁ ξ₂ hξ₂ =>
    (convex_closedBall (0 : Euc 2) δ_tor).norm_image_sub_le_of_norm_fderiv_le
      (fun ξ hξ => let ⟨_, hd, _⟩ := hR2_dξ v hv ξ hξ; hd.differentiableAt)
      (fun ξ hξ => let ⟨_, hd, hbd⟩ := hR2_dξ v hv ξ hξ; hd.fderiv ▸ hbd) hξ₂ hξ₁
  have hR2_val : ∀ v ∈ Metric.closedBall (0 : Euc 2) r_mid, ∀ ξ ∈ Metric.closedBall (0 : Euc 2) δ_tor,
      ‖R₂ ξ v‖ ≤ Est.M_T * δ_tor := fun v hv ξ hξ => by
    have h0 : R₂ 0 v = 0 := by simp [R₂, T₂]
    have h1 := hR2_lip_ξ v hv ξ hξ 0 (mem_closedBall_self hδtor0.le)
    rw [h0, sub_zero, sub_zero] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hξ) hMT0.le)
  have hAT_dv : ∀ ξ ∈ Metric.closedBall (0 : Euc 2) δ_tor, ∀ v ∈ Metric.closedBall (0 : Euc 2) r_mid,
      ∃ L : Euc 2 →L[ℝ] Euc 2, HasFDerivAt (fun w => A_T w ξ) L v ∧ ‖L‖ ≤ Est.M_T * δ_tor := fun ξ hξ v hv => by
    have hfd_d := ((hTfd_cd.contDiffAt (hW.mem_nhds (hBoxSubW (hMemBox0 hv)))).differentiableAt (by simp)).hasFDerivAt
    have hcomp := hfd_d.comp v (childBAnn_hasFDerivAt_prod_inr q_ex v)
    let ev : (Euc4 →L[ℝ] Euc4) →L[ℝ] Euc 2 :=
      euc4FstCLM.comp (ContinuousLinearMap.apply ℝ Euc4 (childBAnnInl4 ξ))
    have hd : HasFDerivAt (fun w => A_T w ξ)
        (ev.comp ((fderiv ℝ (fderiv ℝ T) (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInr4)) v :=
      ev.hasFDerivAt.comp v hcomp
    refine ⟨_, hd, ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_⟩
    change ‖euc4FstCLM (((fderiv ℝ (fderiv ℝ T) (euc2ProdToEuc4 (q_ex, v))) (childBAnnInr4 h)) (childBAnnInl4 ξ))‖ ≤ _
    have hξn : ‖childBAnnInl4 ξ‖ ≤ δ_tor :=
      ((ContinuousLinearMap.le_opNorm childBAnnInl4 ξ).trans
        (mul_le_of_le_one_left (norm_nonneg ξ) childBAnn_clm_opNorm_le_one_inl4)).trans
        (mem_closedBall_zero_iff.mp hξ)
    have hhn : ‖childBAnnInr4 h‖ ≤ ‖h‖ :=
      (ContinuousLinearMap.le_opNorm childBAnnInr4 h).trans
        (mul_le_of_le_one_left (norm_nonneg h) childBAnn_clm_opNorm_le_one_inr4)
    calc ‖euc4FstCLM (((fderiv ℝ (fderiv ℝ T) (euc2ProdToEuc4 (q_ex, v))) (childBAnnInr4 h)) (childBAnnInl4 ξ))‖
        ≤ ‖((fderiv ℝ (fderiv ℝ T) (euc2ProdToEuc4 (q_ex, v))) (childBAnnInr4 h)) (childBAnnInl4 ξ)‖ :=
          childBAnn_euc4Fst_norm_le _
      _ ≤ ‖(fderiv ℝ (fderiv ℝ T) (euc2ProdToEuc4 (q_ex, v))) (childBAnnInr4 h)‖ * ‖childBAnnInl4 ξ‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (Est.M_T * ‖h‖) * δ_tor := by
          refine mul_le_mul ?_ hξn (norm_nonneg _) (by positivity)
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul (Est.hBlock _ (hMemBox0 hv)).2.2.2 hhn (norm_nonneg _) hMT0.le)
      _ = Est.M_T * δ_tor * ‖h‖ := by ring
  have hF1_dv_bd : ∀ ξ ∈ Metric.closedBall (0 : Euc 2) δ_tor, ∀ v ∈ Metric.closedBall (0 : Euc 2) r_mid,
      DifferentiableAt ℝ (fun w => T₁ w + A_T w ξ + χ_C w • R₁ ξ w) v ∧
      ‖fderiv ℝ (fun w => T₁ w + A_T w ξ + χ_C w • R₁ ξ w) v‖ ≤ Est.c_A / (16 * Est.M_T) := fun ξ hξ v hv => by
    have hTd0 := ((hT_cd.contDiffAt (hW.mem_nhds (hBoxSubW (hMemBox0 hv)))).differentiableAt (by simp)).hasFDerivAt
    have hTd1 := ((hT_cd.contDiffAt (hW.mem_nhds (hBoxSubW (hMemBox hξ hv)))).differentiableAt (by simp)).hasFDerivAt
    have hT1_d : HasFDerivAt T₁ (euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInr4)) v :=
      euc4FstCLM.hasFDerivAt.comp v (hTd0.comp v (childBAnn_hasFDerivAt_prod_inr q_ex v))
    have hT1ξ_d : HasFDerivAt (fun w => euc4FstCLM (T (euc2ProdToEuc4 (q_ex + ξ, w))))
        (euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex + ξ, v))).comp childBAnnInr4)) v :=
      euc4FstCLM.hasFDerivAt.comp v (hTd1.comp v (childBAnn_hasFDerivAt_prod_inr (q_ex + ξ) v))
    obtain ⟨LA, hLA, hLA_bd⟩ := hAT_dv ξ hξ v hv
    have hR1_dv : HasFDerivAt (fun w => R₁ ξ w)
        ((euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex + ξ, v))).comp childBAnnInr4) -
          euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInr4)) - LA) v :=
      (hT1ξ_d.sub hT1_d).sub hLA
    have hχ_d := (hχC_cd.differentiable (by simp) v).hasFDerivAt
    have htot := (hT1_d.add hLA).add (hχ_d.smul hR1_dv)
    refine ⟨htot.differentiableAt, ?_⟩
    rw [htot.fderiv]
    have hv_eps : v ∈ Metric.closedBall (0 : Euc 2) (1 + Est.ε₀) := Metric.closedBall_subset_closedBall hrmid_le hv
    have hmax_le : max 0 (‖v‖ - 1) ≤ r_mid - 1 := max_le (by linarith) (by linarith [mem_closedBall_zero_iff.mp hv])
    have hb1 : ‖euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInr4)‖ ≤
        Est.c_A / (32 * Est.M_T) :=
      ((Est.hTaylor q_ex hqex_mem v hv_eps).1.trans (by gcongr)).trans (hSmall1.trans (min_le_right _ _))
    have hbDiff : ‖euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex + ξ, v))).comp childBAnnInr4) -
        euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInr4)‖ ≤ Est.M_T * δ_tor := by
      calc _ ≤ ‖fderiv ℝ T (euc2ProdToEuc4 (q_ex + ξ, v)) - fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))‖ :=
            childBAnn_clm_block_sub_norm_le childBAnn_euc4FstCLM_opNorm_le childBAnn_clm_opNorm_le_one_inr4 _ _
        _ ≤ Est.M_T * ‖euc2ProdToEuc4 (q_ex + ξ, v) - euc2ProdToEuc4 (q_ex, v)‖ :=
            hLipT (hMemBox hξ hv) (hMemBox0 hv)
        _ = Est.M_T * ‖ξ‖ := by rw [childBAnn_euc4_dist_inl]
        _ ≤ Est.M_T * δ_tor := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hξ) hMT0.le
    have hbR1d : ‖χ_C v • ((euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex + ξ, v))).comp childBAnnInr4) -
        euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInr4)) - LA)‖ ≤
        2 * (Est.M_T * δ_tor) := by
      rw [norm_smul, Real.norm_of_nonneg (hχC_01 v).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hχC_01 v).2).trans
        ((norm_sub_le _ _).trans (by linarith))
    have hbSm : ‖(fderiv ℝ χ_C v).smulRight (R₁ ξ v)‖ ≤ Est.c_A / (64 * Est.M_T) :=
      (childBAnn_opNorm_smulRight_le _ _).trans
        ((mul_le_mul (hχC_fd' v) (hR1_val v hv ξ hξ) (norm_nonneg _) (by positivity)).trans
          (hδtor_C2.trans (min_le_left _ _)))
    have hδcA : Est.M_T * δ_tor ≤ Est.c_A / (192 * Est.M_T) :=
      hδtor_C.trans ((min_le_left _ _).trans (min_le_right _ _))
    have htri := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
    linarith
  have hχR2_dv_bd : ∀ ξ ∈ Metric.closedBall (0 : Euc 2) δ_tor, ∀ v ∈ Metric.closedBall (0 : Euc 2) r_mid,
      DifferentiableAt ℝ (fun w => χ_C w • R₂ ξ w) v ∧
      ‖fderiv ℝ (fun w => χ_C w • R₂ ξ w) v‖ ≤ 1 / 4 := fun ξ hξ v hv => by
    have hTd0 := ((hT_cd.contDiffAt (hW.mem_nhds (hBoxSubW (hMemBox0 hv)))).differentiableAt (by simp)).hasFDerivAt
    have hTd1 := ((hT_cd.contDiffAt (hW.mem_nhds (hBoxSubW (hMemBox hξ hv)))).differentiableAt (by simp)).hasFDerivAt
    have hR2_dv : HasFDerivAt (fun w => R₂ ξ w)
        (euc4SndCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex + ξ, v))).comp childBAnnInr4) -
          euc4SndCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInr4)) v :=
      (euc4SndCLM.hasFDerivAt.comp v (hTd1.comp v (childBAnn_hasFDerivAt_prod_inr (q_ex + ξ) v))).sub
        (euc4SndCLM.hasFDerivAt.comp v (hTd0.comp v (childBAnn_hasFDerivAt_prod_inr q_ex v)))
    have htot := (hχC_cd.differentiable (by simp) v).hasFDerivAt.smul hR2_dv
    refine ⟨htot.differentiableAt, ?_⟩
    rw [htot.fderiv]
    have hb1 : ‖χ_C v • (euc4SndCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex + ξ, v))).comp childBAnnInr4) -
        euc4SndCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInr4))‖ ≤ 1 / 8 := by
      rw [norm_smul, Real.norm_of_nonneg (hχC_01 v).1]
      refine (mul_le_of_le_one_left (norm_nonneg _) (hχC_01 v).2).trans ?_
      calc _ ≤ ‖fderiv ℝ T (euc2ProdToEuc4 (q_ex + ξ, v)) - fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))‖ :=
            childBAnn_clm_block_sub_norm_le childBAnn_euc4SndCLM_opNorm_le childBAnn_clm_opNorm_le_one_inr4 _ _
        _ ≤ Est.M_T * ‖euc2ProdToEuc4 (q_ex + ξ, v) - euc2ProdToEuc4 (q_ex, v)‖ :=
            hLipT (hMemBox hξ hv) (hMemBox0 hv)
        _ = Est.M_T * ‖ξ‖ := by rw [childBAnn_euc4_dist_inl]
        _ ≤ Est.M_T * δ_tor := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hξ) hMT0.le
        _ ≤ 1 / 8 := hδtor_C.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hb2 : ‖(fderiv ℝ χ_C v).smulRight (R₂ ξ v)‖ ≤ 1 / 8 :=
      (childBAnn_opNorm_smulRight_le _ _).trans
        ((mul_le_mul (hχC_fd' v) (hR2_val v hv ξ hξ) (norm_nonneg _) (by positivity)).trans
          (hδtor_C2.trans (min_le_right _ _)))
    exact (norm_add_le _ _).trans (by linarith)
  have hΨ_bij_inj := childBAnn_phaseBC_bij_and_inj Est.hc Est.hM hU0_open hBox_U0 hΨ_cd hχC_01
    (fun v hv => (hψ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr
      (by linarith [mem_closedBall_zero_iff.mp hv, Est.hε])))).differentiableAt (by simp))
    (fun v hv => (hψ_d v hv).2.1) hψ_bilip
    (fun v hv => (Est.hBlock _ (hMemBox0 hv)).1)
    (fun ξ v => by simp only [Ψ_BC, childBAnn_euc4Fst_mk, childBAnn_euc4Snd_mk])
    (fun v hv ξ hξ => let ⟨L, hL, hb⟩ := hR1_dξ v hv ξ hξ;
      ⟨L, hL, hb.trans (hδtor_C.trans ((min_le_left _ _).trans (min_le_left _ _)))⟩)
    (fun v hv ξ₁ hξ₁ ξ₂ hξ₂ => (hR1_lip_ξ v hv ξ₁ hξ₁ ξ₂ hξ₂).trans
      (mul_le_mul_of_nonneg_right (hδtor_C.trans ((min_le_left _ _).trans (min_le_left _ _))) (norm_nonneg _)))
    hR2_dξ hR2_lip_ξ hF1_dv_bd hχR2_dv_bd
  -- Step 5: Compose `Ψ_BC` with radial reversal `P(z) = (δ_tor • L_end w, v_rev u)`:
  obtain ⟨U_2, hU2_open, hU2_sub, _, hv_cd, hv_bij, hv_inj, hv_norm⟩ :=
    cdx25B2_radialReverse2D_props (r_mid := r_end) (R_out := r_mid) (by linarith) (by linarith)
  let v_rev : Euc 2 → Euc 2 := fun u => ((r_mid - 2 * (r_mid - r_end) * (‖u‖ - 1)) / ‖u‖) • u
  let P : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (δ_tor • L_end (euc4SndCLM z), v_rev (euc4FstCLM z))
  let U_P : Set Euc4 := euc4FstCLM ⁻¹' U_2
  have hUP_open : IsOpen U_P := hU2_open.preimage euc4FstCLM.continuous
  have hP_cd : ContDiffOn ℝ ∞ P U_P :=
    euc2ProdToEuc4CLM.contDiff.comp_contDiffOn
      (((L_end.comp euc4SndCLM).contDiff.const_smul δ_tor).contDiffOn.prodMk
        (hv_cd.comp euc4FstCLM.contDiff.contDiffOn fun _ hz => hz))
  have hP_bij : ∀ z ∈ U_P, Bijective (fderiv ℝ P z) := fun z hz => by
    suffices hinj : Injective (fderiv ℝ P z) from
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    refine (injective_iff_map_eq_zero _).mpr fun h hh => ?_
    have hline : HasDerivAt (fun t : ℝ => z + t • h) h 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const h).const_add z).congr_deriv (one_smul ℝ h)
    have hγ : HasDerivAt (fun t : ℝ => P (z + t • h)) 0 0 := by
      have hd : HasFDerivAt P (fderiv ℝ P z) (z + (0 : ℝ) • h) := by
        rw [zero_smul, add_zero]
        exact ((hP_cd.contDiffAt (hUP_open.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
      have h2 := hd.comp_hasDerivAt 0 hline; rwa [show (fderiv ℝ P z) h = 0 from hh] at h2
    have hdu : euc4FstCLM h = 0 := by
      have hvd : HasFDerivAt v_rev (fderiv ℝ v_rev (euc4FstCLM z)) (euc4FstCLM z + (0 : ℝ) • euc4FstCLM h) := by
        rw [zero_smul, add_zero]
        exact ((hv_cd.contDiffAt (hU2_open.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
      have hlu : HasDerivAt (fun t : ℝ => euc4FstCLM z + t • euc4FstCLM h) (euc4FstCLM h) 0 :=
        (((hasDerivAt_id (0 : ℝ)).smul_const (euc4FstCLM h)).const_add (euc4FstCLM z)).congr_deriv (one_smul _ _)
      have ha := hvd.comp_hasDerivAt 0 hlu
      have hb : HasDerivAt (fun t : ℝ => v_rev (euc4FstCLM z + t • euc4FstCLM h)) 0 0 :=
        ((euc4SndCLM.hasFDerivAt.comp_hasDerivAt 0 hγ).congr_of_eventuallyEq
          (Eventually.of_forall fun t => by simp [P, childBAnn_euc4Snd_mk, map_add, map_smul])).congr_deriv
          (map_zero euc4SndCLM)
      exact (injective_iff_map_eq_zero _).mp (hv_bij (euc4FstCLM z) hz).1 _ (ha.unique hb)
    have hdw : euc4SndCLM h = 0 := by
      have hlw : HasDerivAt (fun t : ℝ => euc4SndCLM z + t • euc4SndCLM h) (euc4SndCLM h) 0 :=
        (((hasDerivAt_id (0 : ℝ)).smul_const (euc4SndCLM h)).const_add (euc4SndCLM z)).congr_deriv (one_smul _ _)
      have ha : HasDerivAt (fun t : ℝ => δ_tor • L_end (euc4SndCLM z + t • euc4SndCLM h))
          (δ_tor • L_end (euc4SndCLM h)) 0 := ((L_end.hasFDerivAt.comp_hasDerivAt 0 hlw).const_smul δ_tor)
      have hb : HasDerivAt (fun t : ℝ => δ_tor • L_end (euc4SndCLM z + t • euc4SndCLM h)) 0 0 :=
        ((euc4FstCLM.hasFDerivAt.comp_hasDerivAt 0 hγ).congr_of_eventuallyEq
          (Eventually.of_forall fun t => by simp [P, childBAnn_euc4Fst_mk, map_add, map_smul])).congr_deriv
          (map_zero euc4FstCLM)
      exact (injective_iff_map_eq_zero _).mp hLend_bij.1 _
        (smul_right_injective (Euc 2) hδtor0.ne' (by simpa using ha.unique hb))
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod h]; change euc2ProdToEuc4 (euc4FstCLM h, euc4SndCLM h) = 0
    rw [hdu, hdw]; exact map_zero euc2ProdToEuc4CLM
  have hP_maps : MapsTo P cdx25B_annulus (childBAnnProdBox 0 δ_tor r_mid) := fun z hz => by
    refine ⟨(δ_tor • L_end (euc4SndCLM z), v_rev (euc4FstCLM z)), ⟨mem_closedBall_zero_iff.mpr ?_,
      mem_closedBall_zero_iff.mpr ?_⟩, rfl⟩
    · rw [norm_smul, Real.norm_of_nonneg hδtor0.le, hLend_norm]
      exact mul_le_of_le_one_right hδtor0.le hz.2.2
    · rw [hv_norm _ (hU2_sub ⟨hz.1, hz.2.1⟩)]; nlinarith [hz.1]
  have hP_inj : InjOn P cdx25B_annulus := fun z₁ hz₁ z₂ hz₂ hEq => by
    have hvEq : v_rev (euc4FstCLM z₁) = v_rev (euc4FstCLM z₂) := by
      have := congrArg euc4SndCLM hEq; simpa [P, childBAnn_euc4Snd_mk] using this
    have huEq : euc4FstCLM z₁ = euc4FstCLM z₂ := hv_inj ⟨hz₁.1, hz₁.2.1⟩ ⟨hz₂.1, hz₂.2.1⟩ hvEq
    have hwEq : euc4SndCLM z₁ = euc4SndCLM z₂ := by
      have := congrArg euc4FstCLM hEq; simp only [P, childBAnn_euc4Fst_mk] at this
      exact hLend_bij.1 (smul_right_injective (Euc 2) hδtor0.ne' this)
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂]
    exact congrArg euc2ProdToEuc4 (Prod.ext huEq hwEq)
  let U_Ψ : Set Euc4 := U_0 ∩ {q : Euc4 | Bijective (fderiv ℝ Ψ_BC q)}
  have hUΨ_open : IsOpen U_Ψ := childBAnn_isOpen_bij_fderiv4D hU0_open hΨ_cd
  have hBox_UΨ : childBAnnProdBox 0 δ_tor r_mid ⊆ U_Ψ := fun q hq => ⟨hBox_U0 hq, hΨ_bij_inj.1 q hq⟩
  let U_BC : Set Euc4 := U_P ∩ P ⁻¹' U_Ψ
  have hUBC_open : IsOpen U_BC := hP_cd.continuousOn.isOpen_inter_preimage hUP_open hUΨ_open
  have hAnn_UBC : cdx25B_annulus ⊆ U_BC := fun z hz => ⟨hU2_sub ⟨hz.1, hz.2.1⟩, hBox_UΨ (hP_maps hz)⟩
  have hBC_cd : ContDiffOn ℝ ∞ (Ψ_BC ∘ P) U_BC :=
    (hΨ_cd.mono inter_subset_left).comp (hP_cd.mono inter_subset_left) (fun _ hz => hz.2)
  have hBC_bij : ∀ z ∈ U_BC, Bijective (fderiv ℝ (Ψ_BC ∘ P) z) := fun z hz => by
    have hdP := ((hP_cd.contDiffAt (hUP_open.mem_nhds hz.1)).differentiableAt (by simp)).hasFDerivAt
    have hdΨ := (((hΨ_cd.mono inter_subset_left).contDiffAt (hUΨ_open.mem_nhds hz.2)).differentiableAt (by simp)).hasFDerivAt
    rw [(hdΨ.comp z hdP).fderiv]
    exact hz.2.2.comp (hP_bij z hz.1)
  have hBC_inj : InjOn (Ψ_BC ∘ P) cdx25B_annulus := fun z₁ hz₁ z₂ hz₂ hEq =>
    hP_inj hz₁ hz₂ (hΨ_bij_inj.2 (hP_maps hz₁) (hP_maps hz₂) hEq)
  refine ⟨{
    U := U_BC, F := Ψ_BC ∘ P, hU := hUBC_open, hSub := hAnn_UBC
    hcd := contMDiffOn_iff_contDiffOn.mpr hBC_cd
    hbij := fun z hz => by simpa [chartAt, Function.comp_def] using hBC_bij z hz
    hinj := hBC_inj }, ?_, ?_, ?_⟩
  · intro q
    have h1 : euc4FstCLM (handleToEuc4 q.1) = q.1.1.1 := childBAnn_euc4Fst_mk _ _
    have h2 : euc4SndCLM (handleToEuc4 q.1) = q.1.2.1 := childBAnn_euc4Snd_mk _ _
    have hnq : ‖q.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have hv1 : v_rev q.1.1.1 = r_mid • q.1.1.1 := by dsimp [v_rev]; rw [hnq]; simp
    have hnv : ‖r_mid • q.1.1.1‖ = r_mid := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), hnq, mul_one]
    have hχ0 : χ_C (r_mid • q.1.1.1) = 0 := hχC_0 _ (by rw [hnv]; linarith)
    have hψ0 : ψ (r_mid • q.1.1.1) = r_mid • q.1.1.1 := hψ_hi_eq _ (by rw [hnv]; linarith)
    simp only [Function.comp_apply, Ψ_BC, P, h1, h2, hv1, childBAnn_euc4Fst_mk, childBAnn_euc4Snd_mk,
      hχ0, hψ0, zero_smul, add_zero, map_smul]
  · intro q
    have h1 : euc4FstCLM (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = (3 / 2 : ℝ) • q.1.1.1 :=
      childBAnn_euc4Fst_mk _ _
    have h2 : euc4SndCLM (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = q.1.2.1 :=
      childBAnn_euc4Snd_mk _ _
    have hnq : ‖(3 / 2 : ℝ) • q.1.1.1‖ = 3 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), mem_sphere_zero_iff_norm.mp q.2, mul_one]
    have hv32 : v_rev ((3 / 2 : ℝ) • q.1.1.1) = r_end • q.1.1.1 := by
      dsimp [v_rev]; rw [hnq, smul_smul]; congr 1; ring
    have hnv : ‖r_end • q.1.1.1‖ = r_end := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), mem_sphere_zero_iff_norm.mp q.2, mul_one]
    have hχ1 : χ_C (r_end • q.1.1.1) = 1 := hχC_1 _ (by rw [hnv]; linarith)
    have hψ1 : ψ (r_end • q.1.1.1) = T₂ (r_end • q.1.1.1) := hψ_lo_eq _ (by rw [hnv]; linarith)
    simp only [Function.comp_apply, Ψ_BC, P, h1, h2, hv32, childBAnn_euc4Fst_mk, childBAnn_euc4Snd_mk,
      hχ1, hψ1, one_smul, R₁, R₂]
    have ha1 : T₁ (r_end • q.1.1.1) + A_T (r_end • q.1.1.1) (δ_tor • L_end q.1.2.1) +
        (euc4FstCLM (T (euc2ProdToEuc4 (q_ex + δ_tor • L_end q.1.2.1, r_end • q.1.1.1))) -
          T₁ (r_end • q.1.1.1) - A_T (r_end • q.1.1.1) (δ_tor • L_end q.1.2.1)) =
        euc4FstCLM (T (euc2ProdToEuc4 (q_ex + δ_tor • L_end q.1.2.1, r_end • q.1.1.1))) := by abel
    have ha2 : T₂ (r_end • q.1.1.1) + (euc4SndCLM (T (euc2ProdToEuc4 (q_ex + δ_tor • L_end q.1.2.1, r_end • q.1.1.1))) -
        T₂ (r_end • q.1.1.1)) =
        euc4SndCLM (T (euc2ProdToEuc4 (q_ex + δ_tor • L_end q.1.2.1, r_end • q.1.1.1))) := by abel
    rw [ha1, ha2]; exact euc2ProdToEuc4_euc4ToEuc2Prod _
  · intro z hz
    let u := (euc4ToEuc2Prod z).1; let w := (euc4ToEuc2Prod z).2
    let r_z := r_mid - 2 * (r_mid - r_end) * (‖u‖ - 1)
    let v_z := r_z • (‖u‖⁻¹ • u)
    have hvz_eq : v_rev u = v_z := by dsimp [v_rev, v_z, r_z]; rw [div_eq_mul_inv, mul_smul]
    let ξ_z := δ_tor • L_end w
    have hξm : ξ_z ∈ Metric.closedBall (0 : Euc 2) δ_tor := mem_closedBall_zero_iff.mpr (by
      dsimp [ξ_z]; rw [norm_smul, Real.norm_of_nonneg hδtor0.le, hLend_norm]
      exact mul_le_of_le_one_right hδtor0.le hz.2.2)
    have hvn : ‖v_z‖ = r_z := by rw [← hvz_eq]; exact hv_norm u (hU2_sub ⟨hz.1, hz.2.1⟩)
    have hvm : v_z ∈ Metric.closedBall (0 : Euc 2) r_mid := mem_closedBall_zero_iff.mpr (by
      rw [hvn]; dsimp [r_z]; nlinarith [hz.1])
    have hf1 : euc4FstCLM ((Ψ_BC ∘ P) z) = T₁ v_z + A_T v_z ξ_z + χ_C v_z • R₁ ξ_z v_z := by
      simp only [Function.comp_apply, Ψ_BC, P, childBAnn_euc4Fst_mk, childBAnn_euc4Snd_mk]
      change T₁ (v_rev u) + A_T (v_rev u) ξ_z + χ_C (v_rev u) • R₁ ξ_z (v_rev u) = _; rw [hvz_eq]
    have hf2 : euc4SndCLM ((Ψ_BC ∘ P) z) = ψ v_z + χ_C v_z • R₂ ξ_z v_z := by
      simp only [Function.comp_apply, Ψ_BC, P, childBAnn_euc4Fst_mk, childBAnn_euc4Snd_mk]
      change ψ (v_rev u) + χ_C (v_rev u) • R₂ ξ_z (v_rev u) = _; rw [hvz_eq]
    have hDist2 : ‖euc4SndCLM ((Ψ_BC ∘ P) z) - v_z‖ ≤
        2 * Est.M_T * (‖q_ex - p₀‖ + (r_mid - 1) ^ 2) + Est.M_T * δ_tor := by
      rw [hf2, show ψ v_z + χ_C v_z • R₂ ξ_z v_z - v_z = (ψ v_z - v_z) + χ_C v_z • R₂ ξ_z v_z by abel]
      refine (norm_add_le _ _).trans (add_le_add (hψ_dist v_z hvm) ?_)
      rw [norm_smul, Real.norm_of_nonneg (hχC_01 v_z).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hχC_01 v_z).2).trans (hR2_val v_z hvm ξ_z hξm)
    refine ⟨?_, ?_, hDist2, fun hlo => ?_⟩
    · by_cases hhi : r_mid - (r_mid - r_mid₁) / 4 ≤ ‖v_z‖
      · rw [hf2, hχC_0 v_z (by linarith), hψ_hi_eq v_z hhi, zero_smul, add_zero]
        exact mem_closedBall_zero_iff.mp hvm
      · push_neg at hhi
        have hSmall2' : 2 * Est.M_T * (‖q_ex - p₀‖ + (r_mid - 1) ^ 2) ≤ (r_mid - r_mid₁) / 16 := by
          have h1 : 2 / (r_mid - r_mid₁) * (2 * Est.M_T * (‖q_ex - p₀‖ + (r_mid - 1) ^ 2)) ≤ 1 / 8 := by
            have hle : 2 / (r_mid - r_mid₁) ≤ 2 * Est.M_st / (r_mid - r_mid₁) :=
              div_le_div_of_nonneg_right (by linarith [Est.hS]) hΔB.le
            exact (mul_le_mul_of_nonneg_right hle (by positivity)).trans hSmall2
          have h2 := mul_le_mul_of_nonneg_left h1 hΔB.le
          field_simp [hΔB.ne'] at h2; linarith
        have hδ_16 : Est.M_T * δ_tor ≤ (r_mid - r_mid₁) / 16 :=
          hδtor_C.trans ((min_le_right _ _).trans (min_le_right _ _))
        have htri := norm_add_le v_z (euc4SndCLM ((Ψ_BC ∘ P) z) - v_z)
        rw [add_sub_cancel] at htri; linarith
    · rw [hf1, show T₁ v_z + A_T v_z ξ_z + χ_C v_z • R₁ ξ_z v_z - T₁ v_z = A_T v_z ξ_z + χ_C v_z • R₁ ξ_z v_z by abel]
      refine (norm_add_le _ _).trans ?_
      have hA_bd : ‖A_T v_z ξ_z‖ ≤ Est.M_T * δ_tor :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul ((childBAnn_opNorm_fst_inl _).trans (Est.hBlock _ (hMemBox0 hvm)).2.2.1)
            (mem_closedBall_zero_iff.mp hξm) (norm_nonneg _) hMT0.le)
      have hR_bd : ‖χ_C v_z • R₁ ξ_z v_z‖ ≤ Est.M_T * δ_tor := by
        rw [norm_smul, Real.norm_of_nonneg (hχC_01 v_z).1]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hχC_01 v_z).2).trans (hR1_val v_z hvm ξ_z hξm)
      linarith
    · have hχ1 : χ_C v_z = 1 := hχC_1 v_z (by rw [hvn]; exact hlo)
      have hψ1 : ψ v_z = T₂ v_z := hψ_lo_eq v_z (by rw [hvn]; linarith)
      change Ψ_BC (P z) = T (euc2ProdToEuc4 (q_ex + ξ_z, v_z))
      simp only [Ψ_BC, P, childBAnn_euc4Fst_mk, childBAnn_euc4Snd_mk]
      change euc2ProdToEuc4 (T₁ (v_rev u) + A_T (v_rev u) ξ_z + χ_C (v_rev u) • R₁ ξ_z (v_rev u),
        ψ (v_rev u) + χ_C (v_rev u) • R₂ ξ_z (v_rev u)) = _
      rw [hvz_eq, hχ1, hψ1, one_smul, one_smul]
      have ha1 : T₁ v_z + A_T v_z ξ_z + R₁ ξ_z v_z = euc4FstCLM (T (euc2ProdToEuc4 (q_ex + ξ_z, v_z))) := by
        dsimp [R₁]; abel
      have ha2 : T₂ v_z + R₂ ξ_z v_z = euc4SndCLM (T (euc2ProdToEuc4 (q_ex + ξ_z, v_z))) := by
        dsimp [R₂]; abel
      rw [ha1, ha2]; exact euc2ProdToEuc4_euc4ToEuc2Prod _

#print axioms cdx25B2_seamBridge_phaseBC

end Poincare4DModern.Core
