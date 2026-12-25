/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_InstC_01D1_CliffordNeckFlat04D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S2B_03B_OwnProbeAndGraphShear4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# `SwFinal_InstC_01D`: Straightened Whitney Pullback Germ `H_loc_str`
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_InstC_01D_StraightenedPullback4D`)

Slice 4B (`≤ 30 KB`) of `SwFinal_InstC_01`: proves `swFinalInstC01_straightened_pullback_germ`
giving smooth `G, H_loc_str` with `euc4FstCLM (H_loc_str 0 (q, 0)) = 0`, `G α z ∈ ball (x₀.1, 0) (δ_W / 2)`
(`δ_W ≤ min δ_req δ₀`), `InjOn`, bijective `fderiv`, and `c_z` pole separation.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical RealInnerProductSpace

open private swP1MidJ_02D2_fst_mk swP1MidJ_02D2_snd_mk swP1MidJ_02D2_norm_split
  swP1MidJ_02D2_norm_prod swP1MidJ_02D2_ball_prod_mem_nhds from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1MidJ_02D2_ParamEucUpperSplice4D
open private swP1MidJ_02D_Fmod swP1MidJ_02D_modelParTorus_joint
  swP1MidJ_02D_local_inv_ball_euc4 swP1MidJ_02D_whitney_pullback_with_cz from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1MidJ_02D_SafeSplitRampAndPoleToDonor4D

section SwFinalInstC01D

private lemma swFinalInstC01D_contDiffOn_slice0 {F : ℝ → Euc4 → Euc4} {a b : ℝ} (hb : 0 < b)
    (hF : ContDiffOn ℝ ∞ (fun p : ℝ × Euc4 => F p.1 p.2) (ball (0 : ℝ) a ×ˢ ball (0 : Euc4) b)) :
    ContDiffOn ℝ ∞ (fun α : ℝ => F α 0) (ball (0 : ℝ) a) :=
  hF.comp (contDiffOn_id.prodMk contDiffOn_const) (fun _ hα => ⟨hα, mem_ball_self hb⟩)

private lemma swFinalInstC01D_contDiffAt_slice0 {F : ℝ → Euc4 → Euc4}
    (hF : ContDiffOn ℝ ∞ (fun p : ℝ × Euc4 => F p.1 p.2) (ball (0 : ℝ) (1 / 16) ×ˢ ball (0 : Euc4) (1 / 8))) :
    ContDiffAt ℝ ∞ (fun α : ℝ => F α 0) 0 :=
  (swFinalInstC01D_contDiffOn_slice0 (by norm_num) hF).contDiffAt
    (isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 16)))

private lemma swFinalInstC01D_comp_chart_contDiffOn
    {M : Type} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {f0 : ℝ → Euc4} {sc : Euc4 → M} {q0 : M} {a R : ℝ}
    (hf0 : ContDiffOn ℝ ∞ f0 (ball (0 : ℝ) a))
    (hsc : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ sc (closedBall (0 : Euc4) R))
    (hf0_ball : ∀ α ∈ ball (0 : ℝ) a, f0 α ∈ ball (0 : Euc4) R)
    (hf0_src : ∀ α ∈ ball (0 : ℝ) a, sc (f0 α) ∈ (chartAt Euc4 q0).source) :
    ContDiffOn ℝ ∞ (fun α : ℝ => chartAt Euc4 q0 (sc (f0 α))) (ball (0 : ℝ) a) := by
  have h1 : ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc4)) ∞ (sc ∘ f0) (ball (0 : ℝ) a) :=
    hsc.comp hf0.contMDiffOn (fun α hα => ball_subset_closedBall (hf0_ball α hα))
  exact contMDiffOn_iff_contDiffOn.mp (contMDiffOn_chart.comp h1 (fun α hα => hf0_src α hα))

/-- Smooth `Φ_str`-straightened Whitney pullback germ `H_loc_str` satisfying `euc4FstCLM (H_loc_str 0 (q, 0)) = 0`,
`G α z ∈ ball (x₀.1, 0) (δ_W / 2)` (`δ_W ≤ min δ_req δ₀`), `InjOn`, bijective `fderiv`, and `c_z` separation. -/
theorem swFinalInstC01_straightened_pullback_germ
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (l : Qv.Q.S.κ)
    {x₀ : ClosedD2} {δ₀ ρ_graph δ_req : ℝ} {a_k : Euc 2 → Euc 2}
    (hx₀_eq : (Qv.Q.S.whitney l).core x₀ = Qv.Q.q l)
    (hδ₀0 : 0 < δ₀) (hρg0 : 0 < ρ_graph) (hδreq0 : 0 < δ_req)
    (hx₀_band : ‖(x₀ : Euc 2)‖ + 4 * δ₀ < Qv.Q.bandStart l)
    (hak_cd : ContDiff ℝ ∞ a_k) (hak_0 : a_k 0 = x₀.1)
    (hGraph : ∀ u v : Euc 2, ‖u‖ ≤ 1 → ‖v‖ ≤ ρ_graph →
      ((Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (u, v)) ∈
        SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l ↔ u = a_k v)) :
    let Φ_l := swFinalInstC01_Φ_str x₀ a_k hak_cd
    ∃ (δ_W α_H r_H c_z : ℝ) (G H_loc_str : ℝ → Euc4 → Euc4),
      0 < δ_W ∧ δ_W ≤ min δ_req δ₀ ∧ 0 < α_H ∧ α_H ≤ 1 / 16 ∧ 0 < r_H ∧ r_H ≤ 1 / 8 ∧ 0 < c_z ∧
      InjOn (Qv.Q.S.whitney l).extMap (ball (euc2ProdToEuc4 (x₀.1, 0)) δ_W) ∧
      (∀ z ∈ ball (euc2ProdToEuc4 (x₀.1, 0)) δ_W,
        Bijective (fderiv ℝ (chartAt Euc4 ((Qv.Q.S.whitney l).extMap z) ∘ (Qv.Q.S.whitney l).extMap) z)) ∧
      ContDiffOn ℝ ∞ (fun p : ℝ × Euc4 => H_loc_str p.1 p.2) (ball (0 : ℝ) α_H ×ˢ ball (0 : Euc4) r_H) ∧
      (∀ α ∈ ball (0 : ℝ) α_H, H_loc_str α 0 = 0) ∧
      (∀ α z, H_loc_str α z = Φ_l.toEquiv.symm (G α z) - Φ_l.toEquiv.symm (G α 0)) ∧
      (∀ α ∈ ball (0 : ℝ) α_H, ∀ z ∈ ball (0 : Euc4) r_H, G α z ∈ ball (euc2ProdToEuc4 (x₀.1, 0)) (δ_W / 2)) ∧
      (∀ α ∈ ball (0 : ℝ) α_H, InjOn (H_loc_str α) (ball (0 : Euc4) r_H)) ∧
      (∀ α ∈ ball (0 : ℝ) α_H, ∀ z ∈ ball (0 : Euc4) r_H, Bijective (fderiv ℝ (H_loc_str α) z)) ∧
      Bijective (euc4SndCLM.comp ((fderiv ℝ (H_loc_str 0) 0).comp
        (euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))))) ∧
      (∀ q : Euc 2, ‖q‖ < r_H → euc4FstCLM (H_loc_str 0 (euc2ProdToEuc4 (q, 0))) = 0) ∧
      (∀ α ∈ ball (0 : ℝ) α_H, ∀ z ∈ ball (0 : Euc4) r_H,
        (Qv.Q.S.whitney l).extMap (G α z) = (Qv.Q.cornerChart l).chart.scaledEmbed (swP1MidJ_02D_Fmod α z)) ∧
      (∀ α ∈ ball (0 : ℝ) α_H, ∀ z_α : ClosedD2, ‖z_α.1 - x₀.1‖ < δ_W →
        (Qv.Q.S.whitney l).core z_α = (Qv.Q.cornerChart l).chart.scaledEmbed (swP1MidJ_02D_Fmod α 0) →
        G α 0 = euc2ProdToEuc4 (z_α.1, 0)) ∧
      (∀ α₁ ∈ ball (0 : ℝ) α_H, ∀ α₂ ∈ ball (0 : ℝ) α_H, ∀ z₁ z₂ : ClosedD2,
        ‖z₁.1 - x₀.1‖ < δ_W → ‖z₂.1 - x₀.1‖ < δ_W →
        (Qv.Q.S.whitney l).core z₁ = (Qv.Q.cornerChart l).chart.scaledEmbed (swP1MidJ_02D_Fmod α₁ 0) →
        (Qv.Q.S.whitney l).core z₂ = (Qv.Q.cornerChart l).chart.scaledEmbed (swP1MidJ_02D_Fmod α₂ 0) →
        c_z * |α₁ - α₂| ≤ ‖z₁.1 - z₂.1‖) ∧
      (∀ δ_n : ℝ, 0 < δ_n → ∃ α_near : ℝ, 0 < α_near ∧ α_near ≤ α_H ∧
        ∀ α ∈ ball (0 : ℝ) α_near, ∀ z_α : ClosedD2,
          (Qv.Q.S.whitney l).core z_α = (Qv.Q.cornerChart l).chart.scaledEmbed (swP1MidJ_02D_Fmod α 0) →
          ‖z_α.1 - x₀.1‖ < δ_n) := by
  classical
  intro Φ_l
  let W := Qv.Q.S.whitney l; let chC := (Qv.Q.cornerChart l).chart; let p_W : Euc4 := euc2ProdToEuc4 (x₀.1, 0)
  obtain ⟨hFmod_cd, hFmod_ball4, hFmod_ctr, hFmod00, hdFmod0, hFmod0_bij, hFmod0_norm⟩ := swP1MidJ_02D_modelParTorus_joint
  obtain ⟨x_l, δ_W0, α_H0, r_H0, c_z, G, H_loc, hxl_hit, hδW0, hαH0, hαH16, hrH0, hrH8, hcz0,
    hW_inj0, hW_bij0, hHloc_cd, hHloc0, hHloc_sub, hG_ball0, hHloc0_bij, hTrans0, hG_lift, hGα0_of, hcz_sep, hα_near⟩ :=
    swP1MidJ_02D_whitney_pullback_with_cz Qv l swP1MidJ_02D_Fmod hFmod_cd hFmod_ball4 hFmod_ctr hFmod00 hdFmod0 hFmod0_bij hFmod0_norm
  have hxl_eq : x_l = x₀ := by
    obtain ⟨v, _, _, _, huni⟩ := Qv.Q.private_hit_room l
    exact (congrArg Prod.snd (huni l x_l hxl_hit)).trans (congrArg Prod.snd (huni l x₀ hx₀_eq)).symm
  subst x_l
  let δ_W : ℝ := min δ_W0 (min δ_req δ₀)
  have hδW_pos : 0 < δ_W := lt_min hδW0 (lt_min hδreq0 hδ₀0)
  have hδW_le0 : δ_W ≤ δ_W0 := min_le_left _ _
  have hWpW : W.extMap p_W = Qv.Q.q l := by
    change W.extMap (handleToEuc4 (x₀, ⟨0, mem_closedBall_self zero_le_one⟩)) = Qv.Q.q l; rw [W.extMap_eq]; exact hx₀_eq
  let chM := chartAt Euc4 (Qv.Q.q l)
  let U_W : Set Euc4 := ball p_W δ_W0 ∩ W.extMap ⁻¹' chM.source
  have hUW_open : IsOpen U_W := isOpen_ball.inter (chM.open_source.preimage W.contMDiff_extMap.continuous)
  have hpW_UW : p_W ∈ U_W := ⟨mem_ball_self hδW0, by rw [mem_preimage, hWpW]; exact mem_chart_source Euc4 (Qv.Q.q l)⟩
  have hfW_cd : ContDiffOn ℝ ∞ (chM ∘ W.extMap) U_W := fun z hz =>
    (contMDiffAt_iff_contDiffAt.mp ((contMDiffOn_chart.contMDiffAt (chM.open_source.mem_nhds hz.2)).comp z
      (W.contMDiff_extMap z))).contDiffWithinAt
  obtain ⟨locW, δ_loc, δ_src, _, _, hδloc0, hδsrc0, _, _, _, _, hlocW_eq, hsrc_sub, _, _, htgt_sub, hsym_U, hsym_cd⟩ :=
    swP1MidJ_02D_local_inv_ball_euc4 hUW_open hpW_UW hfW_cd (by dsimp only [chM]; rw [← hWpW]; exact hW_bij0 p_W (mem_ball_self hδW0))
  have hF0_eq_q : chC.scaledEmbed (swP1MidJ_02D_Fmod 0 0) = Qv.Q.q l := by
    obtain ⟨_, _, hq_cl, _⟩ := Qv.Q.body_transverse l; rw [hFmod00, hq_cl]
  have hR4 : 4 * chC.scale < chC.radius := (Qv.Q.cornerChart l).scale_four
  have hF0_cd : ContDiffOn ℝ ∞ (fun α : ℝ => swP1MidJ_02D_Fmod α 0) (ball (0 : ℝ) (1 / 16)) :=
    swFinalInstC01D_contDiffOn_slice0 (by norm_num) hFmod_cd
  have hF0_at : ContDiffAt ℝ ∞ (fun α : ℝ => swP1MidJ_02D_Fmod α 0) 0 :=
    swFinalInstC01D_contDiffAt_slice0 hFmod_cd
  have hsc_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ chC.scaledEmbed (swP1MidJ_02D_Fmod 0 0) :=
    (chC.scaledEmbed_contMDiffOn hR4.le).contMDiffAt
      (Filter.mem_of_superset (isOpen_ball.mem_nhds (hFmod_ball4 0 (mem_ball_self (by norm_num)) 0 (mem_ball_self (by norm_num)))) ball_subset_closedBall)
  have hch_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ chM (chC.scaledEmbed (swP1MidJ_02D_Fmod 0 0)) :=
    contMDiffOn_chart.contMDiffAt (chM.open_source.mem_nhds (by rw [hF0_eq_q]; exact mem_chart_source Euc4 (Qv.Q.q l)))
  let g_ctr : ℝ → Euc4 := fun α => chM (chC.scaledEmbed (swP1MidJ_02D_Fmod α 0))
  have hgctr_at : ContDiffAt ℝ ∞ g_ctr 0 := by
    have hsc_F0 : ContMDiffAt (𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc4)) ∞ (chC.scaledEmbed ∘ fun α : ℝ => swP1MidJ_02D_Fmod α 0) 0 :=
      hsc_at.comp (0 : ℝ) hF0_at.contMDiffAt
    exact contMDiffAt_iff_contDiffAt.mp (hch_at.comp (0 : ℝ) hsc_F0)
  have hgc0 : g_ctr 0 = (chM ∘ W.extMap) p_W := by
    dsimp only [g_ctr, Function.comp_apply]; rw [hF0_eq_q, hWpW]
  obtain ⟨α_g2, hαg2, hαg2_ball⟩ := continuousAt_iff.mp hgctr_at.continuousAt δ_loc hδloc0
  have hsc_f0_cont : ContinuousAt (fun α : ℝ => chC.scaledEmbed (swP1MidJ_02D_Fmod α 0)) 0 :=
    hsc_at.continuousAt.comp (f := fun α : ℝ => swP1MidJ_02D_Fmod α 0) hF0_at.continuousAt
  obtain ⟨α_g3, hαg3, hαg3_src⟩ := Metric.eventually_nhds_iff.mp
    (hsc_f0_cont.preimage_mem_nhds (chM.open_source.mem_nhds
      (by rw [hF0_eq_q]; exact mem_chart_source Euc4 (Qv.Q.q l))))
  let α_g1 : ℝ := min (1 / 16) α_g3
  have hαg1 : 0 < α_g1 := lt_min (by norm_num) hαg3
  have hgc_cd : ContDiffOn ℝ ∞ g_ctr (ball (0 : ℝ) α_g1) :=
    swFinalInstC01D_comp_chart_contDiffOn (hF0_cd.mono (ball_subset_ball (min_le_left _ _)))
      (chC.scaledEmbed_contMDiffOn hR4.le)
      (fun α hα => hFmod_ball4 α (ball_subset_ball (min_le_left _ _) hα) 0 (mem_ball_self (by norm_num)))
      (fun α hα => hαg3_src (by rw [dist_zero_right]; exact mem_ball_zero_iff.mp (ball_subset_ball (min_le_right _ _) hα)))
  let α_G : ℝ := min (min α_H0 α_g1) (min α_g2 α_g3)
  have hαG0 : 0 < α_G := lt_min (lt_min hαH0 hαg1) (lt_min hαg2 hαg3)
  have hG0_eq_loc : ∀ α ∈ ball (0 : ℝ) α_G, G α 0 = locW.symm (g_ctr α) := fun α hα => by
    have hα_H : α ∈ ball (0 : ℝ) α_H0 := ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hα
    have hgc_b : g_ctr α ∈ ball ((chM ∘ W.extMap) p_W) δ_loc := by
      rw [mem_ball, ← hgc0]; exact hαg2_ball (by rw [dist_zero_right]; exact mem_ball_zero_iff.mp (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hα))
    have hmemU : locW.symm (g_ctr α) ∈ U_W := hsym_U _ hgc_b
    have hW_eq : chM (W.extMap (locW.symm (g_ctr α))) = g_ctr α := by
      have hr := locW.right_inv (htgt_sub hgc_b)
      have hs' := locW.map_target (htgt_sub hgc_b)
      rwa [hlocW_eq _ hs'] at hr
    have hsc_src : chC.scaledEmbed (swP1MidJ_02D_Fmod α 0) ∈ chM.source :=
      hαg3_src (by rw [dist_zero_right]; exact mem_ball_zero_iff.mp (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hα))
    have hW_eqM : W.extMap (locW.symm (g_ctr α)) = chC.scaledEmbed (swP1MidJ_02D_Fmod α 0) :=
      chM.injOn hmemU.2 hsc_src hW_eq
    exact hW_inj0 (ball_subset_ball (by linarith [hδW0]) (hG_ball0 α hα_H 0 (mem_ball_self hrH0))) hmemU.1
      ((hG_lift α hα_H 0 (mem_ball_self hrH0)).trans hW_eqM.symm)
  have hG0_cd : ContDiffOn ℝ ∞ (fun α : ℝ => G α 0) (ball (0 : ℝ) α_G) :=
    (hsym_cd.comp (hgc_cd.mono (ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)))) fun α hα => by
      rw [mem_ball, ← hgc0]; exact hαg2_ball (by rw [dist_zero_right]; exact mem_ball_zero_iff.mp (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hα))).congr
      (fun α hα => hG0_eq_loc α hα)
  have hG_cd : ContDiffOn ℝ ∞ (fun p : ℝ × Euc4 => G p.1 p.2) (ball (0 : ℝ) α_G ×ˢ ball (0 : Euc4) r_H0) :=
    ((hHloc_cd.mono (prod_mono (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))) Subset.rfl)).add
      (hG0_cd.comp contDiffOn_fst (fun _ hp => (by exact hp.1)))).congr (fun p _ => by change G p.1 p.2 = H_loc p.1 p.2 + G p.1 0; rw [hHloc_sub]; abel)
  let H_loc_str : ℝ → Euc4 → Euc4 := fun α z => Φ_l.toEquiv.symm (G α z) - Φ_l.toEquiv.symm (G α 0)
  have hHs_cd0 : ContDiffOn ℝ ∞ (fun p : ℝ × Euc4 => H_loc_str p.1 p.2) (ball (0 : ℝ) α_G ×ˢ ball (0 : Euc4) r_H0) :=
    (Φ_l.contDiff_invFun.comp_contDiffOn hG_cd).sub
      (Φ_l.contDiff_invFun.comp_contDiffOn (hG0_cd.comp contDiffOn_fst (fun _ hp => (by exact hp.1))))
  have hG00 : G 0 0 = p_W :=
    hGα0_of 0 (mem_ball_self hαH0) x₀ (by simp [hδW0]) (hx₀_eq.trans hF0_eq_q.symm)
  have hHs0_comp : H_loc_str 0 = (fun y : Euc4 => Φ_l.toEquiv.symm (y + p_W) - Φ_l.toEquiv.symm p_W) ∘ H_loc 0 := funext fun z => by
    dsimp only [H_loc_str, Function.comp_apply]; rw [hHloc_sub, hG00]; simp [sub_add_cancel]
  have hdHloc0 : DifferentiableAt ℝ (H_loc 0) 0 :=
    ((hHloc_cd.contDiffAt (swP1MidJ_02D2_ball_prod_mem_nhds (mem_ball_self hαH0) (mem_ball_self hrH0))).comp (0 : Euc4)
      ((contDiffAt_const (c := (0 : ℝ))).prodMk contDiffAt_id)).differentiableAt (by simp)
  have hdPhi_shift : HasFDerivAt (fun y : Euc4 => Φ_l.toEquiv.symm (y + p_W) - Φ_l.toEquiv.symm p_W)
      (fderiv ℝ Φ_l.toEquiv.symm p_W) 0 := by
    have h0 : HasFDerivAt Φ_l.toEquiv.symm (fderiv ℝ Φ_l.toEquiv.symm p_W) (0 + p_W) := by
      rw [zero_add]; exact (Φ_l.contDiff_invFun.differentiable (by simp) p_W).hasFDerivAt
    simpa using (h0.comp (0 : Euc4) ((hasFDerivAt_id (0 : Euc4)).add_const p_W)).sub_const (Φ_l.toEquiv.symm p_W)
  have hHs0_fd : fderiv ℝ (H_loc_str 0) 0 = (fderiv ℝ Φ_l.toEquiv.symm p_W).comp (fderiv ℝ (H_loc 0) 0) := by
    have h0 : H_loc 0 0 = 0 := hHloc0 0 (mem_ball_self hαH0)
    have hcomp := (h0 ▸ hdPhi_shift).comp (0 : Euc4) hdHloc0.hasFDerivAt
    rw [← hHs0_comp] at hcomp; exact hcomp.fderiv
  have hΦsymm_bij : Bijective (fderiv ℝ Φ_l.toEquiv.symm p_W) := by
    have hcomp := (Φ_l.contDiff_toFun.differentiable (by simp) (Φ_l.toEquiv.symm p_W)).hasFDerivAt.comp p_W
      (Φ_l.contDiff_invFun.differentiable (by simp) p_W).hasFDerivAt
    have hEq : (fderiv ℝ Φ_l.toEquiv (Φ_l.toEquiv.symm p_W)).comp (fderiv ℝ Φ_l.toEquiv.symm p_W) = ContinuousLinearMap.id ℝ Euc4 :=
      hcomp.unique (by have : (Φ_l.toEquiv ∘ Φ_l.toEquiv.symm) = id := funext Φ_l.toEquiv.right_inv; rw [this]; exact hasFDerivAt_id p_W)
    have hinj : Injective (fderiv ℝ Φ_l.toEquiv.symm p_W) := fun x y h => by
      have := congrArg (fderiv ℝ Φ_l.toEquiv (Φ_l.toEquiv.symm p_W)) h
      have h1 := congrArg (fun T : Euc4 →L[ℝ] Euc4 => T x) hEq
      have h2 := congrArg (fun T : Euc4 →L[ℝ] Euc4 => T y) hEq
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2; rw [← h1, ← h2, this]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hHs0_bij : Bijective (fderiv ℝ (H_loc_str 0) 0) := by
    rw [hHs0_fd]; exact hΦsymm_bij.comp hHloc0_bij
  have hSnd_Φsymm : euc4SndCLM.comp (fderiv ℝ Φ_l.toEquiv.symm p_W) = euc4SndCLM := by
    have hfun : euc4SndCLM ∘ Φ_l.toEquiv.symm = euc4SndCLM := funext fun z => by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    exact (euc4SndCLM.hasFDerivAt.comp p_W (Φ_l.contDiff_invFun.differentiable (by simp) p_W).hasFDerivAt).unique
      (by rw [hfun]; exact euc4SndCLM.hasFDerivAt)
  have hTrans_str : Bijective (euc4SndCLM.comp ((fderiv ℝ (H_loc_str 0) 0).comp
      (euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))))) := by
    have h1 : euc4SndCLM.comp (fderiv ℝ (H_loc_str 0) 0) = euc4SndCLM.comp (fderiv ℝ (H_loc 0) 0) := by
      rw [hHs0_fd, ← ContinuousLinearMap.comp_assoc, hSnd_Φsymm]
    rw [← ContinuousLinearMap.comp_assoc, h1, ContinuousLinearMap.comp_assoc]; exact hTrans0
  let L_0 : Euc4 →L[ℝ] Euc4 := fderiv ℝ (H_loc_str 0) 0
  let eL0 : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective L_0 (LinearMap.ker_eq_bot.mpr hHs0_bij.1) (LinearMap.range_eq_top.mpr hHs0_bij.2)
  let η_inv : ℝ := (2 * (‖(eL0.symm : Euc4 →L[ℝ] Euc4)‖ + 1))⁻¹
  have hηinv0 : 0 < η_inv := inv_pos.mpr (by positivity)
  let inr4 : Euc4 →L[ℝ] ℝ × Euc4 := ContinuousLinearMap.inr ℝ ℝ Euc4
  let D_Hs : ℝ × Euc4 → (Euc4 →L[ℝ] Euc4) := fun p => (fderiv ℝ (fun q : ℝ × Euc4 => H_loc_str q.1 q.2) p).comp inr4
  have hDHs_eq : ∀ p ∈ ball (0 : ℝ) α_G ×ˢ ball (0 : Euc4) r_H0, D_Hs p = fderiv ℝ (H_loc_str p.1) p.2 := fun p hp => by
    have hd := (hHs_cd0.contDiffAt (swP1MidJ_02D2_ball_prod_mem_nhds hp.1 hp.2)).differentiableAt (by simp)
    have h2 : HasFDerivAt (fun z : Euc4 => (p.1, z)) inr4 p.2 := (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
    exact (hd.hasFDerivAt.comp p.2 h2).fderiv.symm
  have hDHs_cont : ContinuousAt D_Hs (0, 0) := by
    have hfd_cont : ContinuousOn (fderiv ℝ (fun q : ℝ × Euc4 => H_loc_str q.1 q.2)) (ball (0 : ℝ) α_G ×ˢ ball (0 : Euc4) r_H0) :=
      (hHs_cd0.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuousOn_fderiv_of_isOpen (isOpen_ball.prod isOpen_ball) (by simp)
    exact (((ContinuousLinearMap.compL ℝ Euc4 (ℝ × Euc4) Euc4).flip inr4).continuous.continuousAt).comp
      (hfd_cont.continuousAt (swP1MidJ_02D2_ball_prod_mem_nhds (mem_ball_self hαG0) (mem_ball_self hrH0)))
  have hDHs0 : D_Hs (0, 0) = L_0 := hDHs_eq (0, 0) ⟨mem_ball_self hαG0, mem_ball_self hrH0⟩
  obtain ⟨r_d, hrd0, hrd_close⟩ := continuousAt_iff.mp hDHs_cont η_inv hηinv0
  have hG_cont0 : ContinuousAt (fun p : ℝ × Euc4 => G p.1 p.2) (0, 0) :=
    (hG_cd.continuousOn).continuousAt (swP1MidJ_02D2_ball_prod_mem_nhds (mem_ball_self hαG0) (mem_ball_self hrH0))
  obtain ⟨r_gb, hrgb0, hrgb_close⟩ := continuousAt_iff.mp hG_cont0 (min (δ_W / 2) ρ_graph) (lt_min (half_pos hδW_pos) hρg0)
  obtain ⟨r_neck, hrneck0, hrneck_mem⟩ := swFinalInstC01_fmod0_mem_v0ModelExactNeck
  let α_H : ℝ := min (min α_G r_d) r_gb
  let r_H : ℝ := min (min (min r_H0 r_neck) r_d) r_gb
  have hαH_pos : 0 < α_H := lt_min (lt_min hαG0 hrd0) hrgb0
  have hrH_pos : 0 < r_H := lt_min (lt_min (lt_min hrH0 hrneck0) hrd0) hrgb0
  have hαH_le_G : α_H ≤ α_G := (min_le_left _ _).trans (min_le_left _ _)
  have hαH_le_H0 : α_H ≤ α_H0 := hαH_le_G.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hrH_le_H0 : r_H ≤ r_H0 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hD_small : ∀ α ∈ ball (0 : ℝ) α_H, ∀ z ∈ ball (0 : Euc4) r_H, ‖fderiv ℝ (H_loc_str α) z - L_0‖ < η_inv := fun α hα z hz => by
    have hp : (α, z) ∈ ball (0 : ℝ) α_G ×ˢ ball (0 : Euc4) r_H0 := ⟨ball_subset_ball hαH_le_G hα, ball_subset_ball hrH_le_H0 hz⟩
    rw [← hDHs_eq (α, z) hp, ← hDHs0, ← dist_eq_norm]
    refine hrd_close (x := (α, z)) ?_
    rw [Prod.dist_eq, dist_zero_right, dist_zero_right, max_lt_iff]
    exact ⟨(mem_ball_zero_iff.mp hα).trans_le ((min_le_left _ _).trans (min_le_right _ _)),
      (mem_ball_zero_iff.mp hz).trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
  have hG_small : ∀ α ∈ ball (0 : ℝ) α_H, ∀ z ∈ ball (0 : Euc4) r_H, G α z ∈ ball p_W (min (δ_W / 2) ρ_graph) := fun α hα z hz => by
    rw [mem_ball, ← hG00]; refine hrgb_close (x := (α, z)) ?_
    rw [Prod.dist_eq, dist_zero_right, dist_zero_right, max_lt_iff]
    exact ⟨(mem_ball_zero_iff.mp hα).trans_le (min_le_right _ _), (mem_ball_zero_iff.mp hz).trans_le (min_le_right _ _)⟩
  have hL0_lower : ∀ v : Euc4, ‖v‖ ≤ (‖(eL0.symm : Euc4 →L[ℝ] Euc4)‖ + 1) * ‖L_0 v‖ := fun v => by
    calc ‖v‖ = ‖eL0.symm (L_0 v)‖ := by rw [show L_0 v = eL0 v from rfl, eL0.symm_apply_apply]
      _ ≤ ‖(eL0.symm : Euc4 →L[ℝ] Euc4)‖ * ‖L_0 v‖ := (eL0.symm : Euc4 →L[ℝ] Euc4).le_opNorm _
      _ ≤ (‖(eL0.symm : Euc4 →L[ℝ] Euc4)‖ + 1) * ‖L_0 v‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have hη_mul : (‖(eL0.symm : Euc4 →L[ℝ] Euc4)‖ + 1) * η_inv = 1 / 2 := by
    dsimp only [η_inv]; field_simp [show (‖(eL0.symm : Euc4 →L[ℝ] Euc4)‖ + 1) ≠ 0 by positivity]
  have hHs_bij : ∀ α ∈ ball (0 : ℝ) α_H, ∀ z ∈ ball (0 : Euc4) r_H, Bijective (fderiv ℝ (H_loc_str α) z) := fun α hα z hz => by
    have hinj : Injective (fderiv ℝ (H_loc_str α) z) := by
      rw [injective_iff_map_eq_zero]; intro v hv
      have h1 : ‖L_0 v‖ ≤ ‖fderiv ℝ (H_loc_str α) z - L_0‖ * ‖v‖ := by
        have hsub : L_0 v = -((fderiv ℝ (H_loc_str α) z - L_0) v) := by simp [hv]
        rw [hsub, norm_neg]; exact (fderiv ℝ (H_loc_str α) z - L_0).le_opNorm v
      have h2 := hL0_lower v
      have h3 : (‖(eL0.symm : Euc4 →L[ℝ] Euc4)‖ + 1) * ‖L_0 v‖ ≤ (1 / 2) * ‖v‖ := by
        calc (‖(eL0.symm : Euc4 →L[ℝ] Euc4)‖ + 1) * ‖L_0 v‖
            ≤ (‖(eL0.symm : Euc4 →L[ℝ] Euc4)‖ + 1) * (η_inv * ‖v‖) :=
              mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right (hD_small α hα z hz).le (norm_nonneg v))) (by positivity)
          _ = (1 / 2) * ‖v‖ := by rw [← mul_assoc, hη_mul]
      exact norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg v))
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hHs_inj : ∀ α ∈ ball (0 : ℝ) α_H, InjOn (H_loc_str α) (ball (0 : Euc4) r_H) := fun α hα x hx y hy hEq => by
    let err : Euc4 → Euc4 := fun u => H_loc_str α u - L_0 u
    have herr_mv : ‖err x - err y‖ ≤ η_inv * ‖x - y‖ :=
      (convex_ball (0 : Euc4) r_H).norm_image_sub_le_of_norm_fderiv_le (f := err) (C := η_inv)
        (fun u hu => (((hHs_cd0.contDiffAt (swP1MidJ_02D2_ball_prod_mem_nhds (ball_subset_ball hαH_le_G hα) (ball_subset_ball hrH_le_H0 hu))).comp u
          ((contDiffAt_const (c := α)).prodMk contDiffAt_id)).differentiableAt (by simp)).sub L_0.differentiableAt)
        (fun u hu => by
          have hd : DifferentiableAt ℝ (H_loc_str α) u :=
            ((hHs_cd0.contDiffAt (swP1MidJ_02D2_ball_prod_mem_nhds (ball_subset_ball hαH_le_G hα) (ball_subset_ball hrH_le_H0 hu))).comp u
              ((contDiffAt_const (c := α)).prodMk contDiffAt_id)).differentiableAt (by simp)
          change ‖fderiv ℝ (H_loc_str α - ⇑L_0) u‖ ≤ η_inv
          rw [(hd.hasFDerivAt.sub L_0.hasFDerivAt).fderiv]; exact (hD_small α hα u hu).le) hy hx
    have hLxy : ‖L_0 (x - y)‖ ≤ η_inv * ‖x - y‖ := by
      have : L_0 (x - y) = -(err x - err y) := by dsimp only [err]; rw [map_sub, hEq]; abel
      rw [this, norm_neg]; exact herr_mv
    have h2 := hL0_lower (x - y)
    have h3 : (‖(eL0.symm : Euc4 →L[ℝ] Euc4)‖ + 1) * ‖L_0 (x - y)‖ ≤ (1 / 2) * ‖x - y‖ := by
      calc (‖(eL0.symm : Euc4 →L[ℝ] Euc4)‖ + 1) * ‖L_0 (x - y)‖
          ≤ (‖(eL0.symm : Euc4 →L[ℝ] Euc4)‖ + 1) * (η_inv * ‖x - y‖) := mul_le_mul_of_nonneg_left hLxy (by positivity)
        _ = (1 / 2) * ‖x - y‖ := by rw [← mul_assoc, hη_mul]
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg (x - y))))
  have hFlat0 : ∀ q : Euc 2, ‖q‖ < r_H → euc4FstCLM (H_loc_str 0 (euc2ProdToEuc4 (q, 0))) = 0 := fun q hq => by
    have hq_mem : euc2ProdToEuc4 (q, 0) ∈ ball (0 : Euc4) r_H := by
      rw [mem_ball_zero_iff]; have h1 := swP1MidJ_02D2_norm_prod q 0; rw [norm_zero, add_zero] at h1; exact h1.trans_lt hq
    have hq_neck := hrneck_mem.2 q (hq.trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)))
    have hG_b := hG_small 0 (mem_ball_self hαH_pos) (euc2ProdToEuc4 (q, 0)) hq_mem
    set gz := G 0 (euc2ProdToEuc4 (q, 0))
    have hgz_dist : ‖gz - p_W‖ < min (δ_W / 2) ρ_graph := by simpa [mem_ball, dist_eq_norm] using hG_b
    have hu_le : ‖(euc4ToEuc2Prod gz).1‖ ≤ 1 := by
      have h1 : ‖(euc4ToEuc2Prod gz).1 - x₀.1‖ < δ_W / 2 := by
        have hs : ‖(euc4ToEuc2Prod (gz - p_W)).1‖ ≤ ‖gz - p_W‖ := (swP1MidJ_02D2_norm_split (gz - p_W)).1
        have hsub : (euc4ToEuc2Prod (gz - p_W)).1 = (euc4ToEuc2Prod gz).1 - x₀.1 := by
          change euc4FstCLM (gz - p_W) = _; rw [map_sub, swP1MidJ_02D2_fst_mk]; rfl
        rw [hsub] at hs; exact hs.trans_lt (hgz_dist.trans_le (min_le_left _ _))
      have htri := norm_add_le ((euc4ToEuc2Prod gz).1 - x₀.1) x₀.1; rw [sub_add_cancel] at htri
      have hδW_leδ0 : δ_W ≤ δ₀ := (min_le_right _ _).trans (min_le_right _ _)
      linarith [htri, h1, hx₀_band, Qv.Q.bandStart_lt_half l, hδ₀0, hδW_leδ0]
    have hv_le : ‖(euc4ToEuc2Prod gz).2‖ ≤ ρ_graph := by
      have hs : ‖(euc4ToEuc2Prod (gz - p_W)).2‖ ≤ ‖gz - p_W‖ := (swP1MidJ_02D2_norm_split (gz - p_W)).2
      have hsub : (euc4ToEuc2Prod (gz - p_W)).2 = (euc4ToEuc2Prod gz).2 := by
        change euc4SndCLM (gz - p_W) = _; rw [map_sub, swP1MidJ_02D2_snd_mk, sub_zero]; rfl
      rw [hsub] at hs; exact (hs.trans_lt (hgz_dist.trans_le (min_le_right _ _))).le
    have hW_mem : W.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod gz).1, (euc4ToEuc2Prod gz).2)) ∈
        SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l := by
      rw [euc2ProdToEuc4_euc4ToEuc2Prod, hG_lift 0 (mem_ball_self hαH0) (euc2ProdToEuc4 (q, 0)) (ball_subset_ball hrH_le_H0 hq_mem)]
      obtain ⟨u, hu_n, hu_eq⟩ := hq_neck
      exact Or.inl ⟨u, hu_n, congrArg chC.scaledEmbed hu_eq⟩
    have hgraf : (euc4ToEuc2Prod gz).1 = a_k (euc4ToEuc2Prod gz).2 := (hGraph _ _ hu_le hv_le).mp hW_mem
    dsimp only [H_loc_str]; rw [map_sub, hG00]
    have h1 : euc4FstCLM (Φ_l.toEquiv.symm gz) = x₀.1 := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = x₀.1
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]; change (euc4ToEuc2Prod gz).1 - (a_k (euc4ToEuc2Prod gz).2 - x₀.1) = x₀.1
      rw [hgraf, sub_sub_cancel]
    have h2 : euc4FstCLM (Φ_l.toEquiv.symm p_W) = x₀.1 := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = x₀.1
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, swP1MidJ_02D2_fst_mk, swP1MidJ_02D2_snd_mk, hak_0, sub_self, sub_zero]
    rw [h1, h2, sub_self]
  refine ⟨δ_W, α_H, r_H, c_z, G, H_loc_str, hδW_pos, min_le_right _ _, hαH_pos, hαH_le_H0.trans hαH16,
    hrH_pos, hrH_le_H0.trans hrH8, hcz0,
    hW_inj0.mono (ball_subset_ball hδW_le0), fun z hz => hW_bij0 z (ball_subset_ball hδW_le0 hz),
    hHs_cd0.mono (prod_mono (ball_subset_ball hαH_le_G) (ball_subset_ball hrH_le_H0)),
    fun α _ => sub_self _, fun _ _ => rfl,
    fun α hα z hz => ball_subset_ball (min_le_left _ _) (hG_small α hα z hz),
    hHs_inj, hHs_bij, hTrans_str, hFlat0,
    fun α hα z hz => hG_lift α (ball_subset_ball hαH_le_H0 hα) z (ball_subset_ball hrH_le_H0 hz),
    fun α hα z_α hz_α hhit => hGα0_of α (ball_subset_ball hαH_le_H0 hα) z_α (hz_α.trans_le hδW_le0) hhit,
    fun α₁ hα₁ α₂ hα₂ z₁ z₂ hz₁ hz₂ h1 h2 =>
      hcz_sep α₁ (ball_subset_ball hαH_le_H0 hα₁) α₂ (ball_subset_ball hαH_le_H0 hα₂) z₁ z₂ (hz₁.trans_le hδW_le0) (hz₂.trans_le hδW_le0) h1 h2,
    fun δ_n hδn => let ⟨α_n, hαn0, hαn_le, hαn_bd⟩ := hα_near δ_n hδn
      ⟨min α_n α_H, lt_min hαn0 hαH_pos, min_le_right _ _, fun α hα z_α hhit => hαn_bd α (ball_subset_ball (min_le_left _ _) hα) z_α hhit⟩⟩

end SwFinalInstC01D

#print axioms swFinalInstC01_straightened_pullback_germ

end Poincare4DModern.Core
