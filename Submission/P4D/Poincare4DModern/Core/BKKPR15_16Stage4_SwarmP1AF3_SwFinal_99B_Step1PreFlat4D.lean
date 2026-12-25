/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1PreFlatC_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Endgame Step 1 Pre-Slide Master Flat Germ (`SwFinal_99B_Step1PreFlat4D`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1PreFlat4D`)

Manifold-level 3-step `Σ_p`-preserving flat germ `s1pf_sigmaPreserving_flat_germ` (`#683`/`#685`),
lifting `Step1PreFlatC_4D.s1pf_euc4_sigmaPreserving_flat_diffeo` into `F '' ball 0 R_fl` while
keeping EVERY `C₀.disc.core u'` (`0 < ‖u' - u₀‖ ≤ a_loc`) off `F '' {z 0 = 0 ∧ z 1 = 0}`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section ManifoldSigmaPreservingFlatGerm

theorem s1pf_sigmaPreserving_flat_germ
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {L : Set M} {b : FramedDiskBoundary M L} (C₀ : SmoothCap4D b)
    (u₀ : ClosedD2) (Φ_pre : SmoothDiffeo4D M)
    {U : Set Euc4} {F : Euc4 → M} (hU_open : IsOpen U)
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F U)
    (hF_bij : ∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z))
    (hF_inj : Set.InjOn F U)
    {R_fl a_loc : ℝ} (hRfl0 : 0 < R_fl) (ha0 : 0 < a_loc)
    (hRoom : Metric.closedBall (0 : Euc4) R_fl ⊆ U)
    (hHit : Φ_pre (C₀.disc.core u₀) = F 0)
    (hCore_inj : Set.InjOn C₀.disc.core {u' : ClosedD2 | ‖u'.1 - u₀.1‖ ≤ a_loc})
    (hTransv : ∀ (u w : Euc 2),
      fderiv ℝ (chartAt Euc4 (F 0) ∘ (Φ_pre ∘ C₀.disc.extMap)) (euc2ProdToEuc4 (u₀.1, 0)) (euc2ProdToEuc4 (u, 0)) =
        fderiv ℝ (chartAt Euc4 (F 0) ∘ F) 0 (euc2ProdToEuc4 (0, w)) → u = 0) :
    ∃ (τ_u σ_n : Bool) (Φ_flat : SmoothDiffeo4D M) (d_germ : ℝ),
      0 < d_germ ∧
      (∀ y : M, y ∉ F '' Metric.ball (0 : Euc4) R_fl → Φ_flat y = y) ∧
      (∀ x ∈ Metric.ball (0 : Euc4) d_germ,
        (Φ_pre.trans Φ_flat) (C₀.disc.extMap (euc2ProdToEuc4 (u₀.1, 0) + x)) =
          F (cdxAstraV3B_coordinateFlip 0 τ_u (cdxAstraV3B_normalFlip σ_n x))) ∧
      (∀ u' : ClosedD2, ‖u'.1 - u₀.1‖ ≤ a_loc → u' ≠ u₀ →
        Φ_pre (C₀.disc.core u') ∉ F '' {z ∈ Metric.ball (0 : Euc4) R_fl | z 0 = 0 ∧ z 1 = 0} →
        (Φ_pre.trans Φ_flat) (C₀.disc.core u') ∉ F '' {z ∈ Metric.ball (0 : Euc4) R_fl | z 0 = 0 ∧ z 1 = 0}) := by
  classical
  have hz₀_U : (0 : Euc4) ∈ U := hRoom (Metric.mem_closedBall_self hRfl0.le)
  let ch := chartAt Euc4 (F 0)
  let W_f : Set Euc4 := U ∩ F ⁻¹' ch.source
  have hWf_open : IsOpen W_f := hF_cd.continuousOn.isOpen_inter_preimage hU_open ch.open_source
  have hz₀_Wf : (0 : Euc4) ∈ W_f := ⟨hz₀_U, mem_chart_source Euc4 _⟩
  have hF_ch_on : ContDiffOn ℝ ∞ (ch ∘ F) W_f :=
    contMDiffOn_iff_contDiffOn.mp
      ((contMDiffOn_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas _)).comp
        (hF_cd.mono Set.inter_subset_left) fun _ hz => hz.2)
  have hF_ch_cd : ContDiffAt ℝ ∞ (ch ∘ F) 0 := hF_ch_on.contDiffAt (hWf_open.mem_nhds hz₀_Wf)
  let L_f : Euc4 ≃L[ℝ] Euc4 :=
    (LinearEquiv.ofBijective (fderiv ℝ (ch ∘ F) 0).toLinearMap (hF_bij 0 hz₀_U)).toContinuousLinearEquiv
  have hfd_f : HasFDerivAt (ch ∘ F) (L_f : Euc4 →L[ℝ] Euc4) 0 := by
    have hL : (L_f : Euc4 →L[ℝ] Euc4) = fderiv ℝ (ch ∘ F) 0 := ContinuousLinearMap.ext fun _ => rfl
    rw [hL]; exact (hF_ch_cd.differentiableAt (by simp)).hasFDerivAt
  let ph := hF_ch_cd.toOpenPartialHomeomorph (ch ∘ F) hfd_f (by simp)
  have h0_ph : (0 : Euc4) ∈ ph.source := hF_ch_cd.mem_toOpenPartialHomeomorph_source hfd_f (by simp)
  have hph_inv_cd : ContDiffAt ℝ ∞ ph.symm (ch (F 0)) := hF_ch_cd.to_localInverse hfd_f (by simp)
  let q₀ : Euc4 := euc2ProdToEuc4 (u₀.1, 0)
  have hHq₀ : (Φ_pre ∘ C₀.disc.extMap) q₀ = F 0 := by
    change Φ_pre (C₀.disc.extMap (handleToEuc4 (u₀, ⟨0, mem_closedBall_self zero_le_one⟩))) = F 0
    rw [C₀.disc.extMap_eq]; exact hHit
  have hH_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ_pre ∘ C₀.disc.extMap) :=
    Φ_pre.contMDiff_fwd.comp C₀.disc.contMDiff_extMap
  let g_ch : Euc4 → Euc4 := fun x => ch ((Φ_pre ∘ C₀.disc.extMap) (q₀ + x))
  have hg_cd : ContDiffAt ℝ ∞ g_ch 0 := by
    have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (ch ∘ (Φ_pre ∘ C₀.disc.extMap)) q₀ :=
      ((contMDiffOn_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (ch.open_source.mem_nhds (by rw [hHq₀]; exact mem_chart_source Euc4 _))).comp q₀ hH_cd.contMDiffAt
    have htr_cd : ContDiffAt ℝ ∞ (fun x : Euc4 => q₀ + x) 0 := (contDiff_const.add contDiff_id).contDiffAt
    have h1' : ContDiffAt ℝ ∞ (ch ∘ (Φ_pre ∘ C₀.disc.extMap)) (q₀ + 0) := by
      simpa using contMDiffAt_iff_contDiffAt.mp h1
    exact h1'.comp (0 : Euc4) htr_cd
  have hg0 : g_ch 0 = ch (F 0) := by
    change ch ((Φ_pre ∘ C₀.disc.extMap) (q₀ + 0)) = _; rw [add_zero, hHq₀]
  let f₀ : Euc4 → Euc4 := fun x => ph.symm (g_ch x)
  have hf₀_cd : ContDiffAt ℝ ∞ f₀ 0 := (hg0 ▸ hph_inv_cd).comp 0 hg_cd
  have hph_inv_on : ContDiffOn ℝ ∞ ph.symm (ph.target ∩ ph.symm ⁻¹' (ph.source ∩ W_f)) := by
    intro y ⟨hy_t, hy_src, hy_Wf⟩
    set z := ph.symm y
    have hchF_z : ContDiffAt ℝ ∞ (ch ∘ F) z := hF_ch_on.contDiffAt (hWf_open.mem_nhds hy_Wf)
    have hbij_z : Function.Bijective (fderiv ℝ (ch ∘ F) z) := by
      let cz := chartAt Euc4 (F z)
      have htr_cd : ContDiffAt ℝ ∞ (ch ∘ cz.symm) (cz (F z)) := contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (ch.open_source.mem_nhds (by rw [cz.left_inv (mem_chart_source Euc4 _)]; exact hy_Wf.2))).comp (cz (F z))
          ((contMDiffOn_symm_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            (cz.open_target.mem_nhds (mem_chart_target Euc4 _))))
      have htr_inv_cd : ContDiffAt ℝ ∞ (cz ∘ ch.symm) (ch (F z)) := contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (cz.open_source.mem_nhds (by rw [ch.left_inv hy_Wf.2]; exact mem_chart_source Euc4 _))).comp (ch (F z))
          ((contMDiffOn_symm_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            (ch.open_target.mem_nhds (ch.map_source hy_Wf.2))))
      have htr_ev : (cz ∘ ch.symm) ∘ (ch ∘ cz.symm) =ᶠ[𝓝 (cz (F z))] id := by
        have hopen : IsOpen (cz.target ∩ cz.symm ⁻¹' ch.source) :=
          cz.continuousOn_symm.isOpen_inter_preimage cz.open_target ch.open_source
        filter_upwards [hopen.mem_nhds ⟨mem_chart_target Euc4 _, by change cz.symm (cz (F z)) ∈ ch.source; rw [cz.left_inv (mem_chart_source Euc4 _)]; exact hy_Wf.2⟩] with v ⟨hv_t, hv_ch⟩
        change cz (ch.symm (ch (cz.symm v))) = v
        rw [ch.left_inv hv_ch, cz.right_inv hv_t]
      have htr_bij : Function.Bijective (fderiv ℝ (ch ∘ cz.symm) (cz (F z))) := by
        have hcomp_id := fderiv_comp (cz (F z))
          (by simpa [cz.left_inv (mem_chart_source Euc4 _)] using htr_inv_cd.differentiableAt (by simp))
          (htr_cd.differentiableAt (by simp))
        rw [htr_ev.fderiv_eq, fderiv_id, Function.comp_apply, cz.left_inv (mem_chart_source Euc4 _)] at hcomp_id
        have hinj : Function.Injective (fderiv ℝ (ch ∘ cz.symm) (cz (F z))) := fun a b hab => by
          have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hcomp_id
          have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hcomp_id
          simpa [ContinuousLinearMap.comp_apply] using
            ha.trans ((congrArg (fderiv ℝ (cz ∘ ch.symm) (ch (F z))) hab).trans hb.symm)
        exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
      have hFz_cd : ContDiffAt ℝ ∞ (cz ∘ F) z := contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (cz.open_source.mem_nhds (mem_chart_source Euc4 _))).comp z
          (hF_cd.contMDiffAt (hU_open.mem_nhds hy_Wf.1)))
      have hevF : (ch ∘ F) =ᶠ[𝓝 z] (ch ∘ cz.symm) ∘ (cz ∘ F) := by
        filter_upwards [(hF_cd.continuousOn.continuousAt (hU_open.mem_nhds hy_Wf.1)).preimage_mem_nhds
          (cz.open_source.mem_nhds (mem_chart_source Euc4 _))] with w hw
        change ch (F w) = ch (cz.symm (cz (F w))); rw [cz.left_inv hw]
      rw [hevF.fderiv_eq, fderiv_comp z (htr_cd.differentiableAt (by simp)) (hFz_cd.differentiableAt (by simp))]
      exact htr_bij.comp (hF_bij z hy_Wf.1)
    let Lz : Euc4 ≃L[ℝ] Euc4 := (LinearEquiv.ofBijective (fderiv ℝ (ch ∘ F) z).toLinearMap hbij_z).toContinuousLinearEquiv
    have hsf : HasStrictFDerivAt (ch ∘ F) (Lz : Euc4 →L[ℝ] Euc4) z := by
      have hLe : (Lz : Euc4 →L[ℝ] Euc4) = fderiv ℝ (ch ∘ F) z := by ext v; rfl
      rw [hLe]; exact hchF_z.hasStrictFDerivAt_fderiv (by simp)
    let loc := hsf.toOpenPartialHomeomorph (ch ∘ F)
    have hloc_cd : ContDiffAt ℝ ∞ loc.symm ((ch ∘ F) z) := hchF_z.to_localInverse hsf.hasFDerivAt (by simp)
    have hz_eq : (ch ∘ F) z = y := ph.right_inv hy_t
    have hloc_ev : ph.symm =ᶠ[𝓝 y] loc.symm := by
      have hsrc : z ∈ loc.source := hsf.mem_toOpenPartialHomeomorph_source
      have hU_ev : (loc.target ∩ loc.symm ⁻¹' ph.source) ∈ 𝓝 y := by
        rw [← hz_eq]
        exact (loc.continuousOn_symm.isOpen_inter_preimage loc.open_target ph.open_source).mem_nhds
          ⟨loc.map_source hsrc, by change loc.symm (loc z) ∈ ph.source; rwa [loc.left_inv hsrc]⟩
      filter_upwards [hU_ev] with w ⟨hw_t, hw_ps⟩
      have hpl : ph (loc.symm w) = w := (congrFun (hF_ch_cd.toOpenPartialHomeomorph_coe hfd_f (by simp)) _).trans
        ((congrFun hsf.toOpenPartialHomeomorph_coe _).symm.trans (loc.right_inv hw_t))
      calc ph.symm w = ph.symm (ph (loc.symm w)) := congrArg ph.symm hpl.symm
        _ = loc.symm w := ph.left_inv hw_ps
    exact ((hz_eq ▸ hloc_cd).congr_of_eventuallyEq hloc_ev).contDiffWithinAt
  let W_g : Set Euc4 := {x : Euc4 | (Φ_pre ∘ C₀.disc.extMap) (q₀ + x) ∈ ch.source}
  have hWg_open : IsOpen W_g := ch.open_source.preimage (hH_cd.continuous.comp (continuous_const.add continuous_id))
  have hg_on : ContDiffOn ℝ ∞ g_ch W_g := contMDiffOn_iff_contDiffOn.mp
    ((contMDiffOn_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas _)).comp
      (hH_cd.comp (contDiff_const.add contDiff_id).contMDiff).contMDiffOn fun _ hx => hx)
  let U_f0 : Set Euc4 := W_g ∩ g_ch ⁻¹' (ph.target ∩ ph.symm ⁻¹' (ph.source ∩ W_f))
  have hUf0_open : IsOpen U_f0 :=
    hg_on.continuousOn.isOpen_inter_preimage hWg_open
      (ph.continuousOn_symm.isOpen_inter_preimage ph.open_target (ph.open_source.inter hWf_open))
  have h0_Uf0 : (0 : Euc4) ∈ U_f0 :=
    ⟨by change (Φ_pre ∘ C₀.disc.extMap) (q₀ + 0) ∈ ch.source; rw [add_zero, hHq₀]; exact mem_chart_source Euc4 _,
     hg0 ▸ ph.map_source h0_ph, show ph.symm (g_ch 0) ∈ ph.source ∩ W_f by
       rw [hg0]; change ph.symm (ph 0) ∈ _; rw [ph.left_inv h0_ph]; exact ⟨h0_ph, hz₀_Wf⟩⟩
  have hf₀_on_U : ContDiffOn ℝ ∞ f₀ U_f0 := hph_inv_on.comp (hg_on.mono Set.inter_subset_left) (fun _ hx => hx.2)
  obtain ⟨r_f0, hrf0_pos, hrf0_sub⟩ := Metric.isOpen_iff.mp hUf0_open 0 h0_Uf0
  have hf₀_on : ∀ ⦃x : Euc4⦄, dist x 0 < r_f0 → ContDiffAt ℝ ∞ f₀ x := fun x hx =>
    hf₀_on_U.contDiffAt (hUf0_open.mem_nhds (hrf0_sub (Metric.mem_ball.mpr hx)))
  have hf₀_0 : f₀ 0 = 0 := by dsimp only [f₀]; rw [hg0]; exact ph.left_inv h0_ph
  have hEv_g : ((ch ∘ F) ∘ f₀) =ᶠ[𝓝 (0 : Euc4)] g_ch := by
    filter_upwards [hg_cd.continuousAt.preimage_mem_nhds (ph.open_target.mem_nhds (by rw [hg0]; exact ph.map_source h0_ph))] with x hx
    exact ph.right_inv hx
  have hcomp : (fderiv ℝ (ch ∘ F) 0).comp (fderiv ℝ f₀ 0) = fderiv ℝ g_ch 0 := by
    have h1 := fderiv_comp (0 : Euc4) (hf₀_0 ▸ hF_ch_cd.differentiableAt (by simp)) (hf₀_cd.differentiableAt (by simp))
    rw [hEv_g.fderiv_eq, hf₀_0] at h1; exact h1.symm
  have hg_eq : fderiv ℝ g_ch 0 = fderiv ℝ (ch ∘ (Φ_pre ∘ C₀.disc.extMap)) q₀ := by
    have hD_H : DifferentiableAt ℝ (ch ∘ (Φ_pre ∘ C₀.disc.extMap)) q₀ :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (ch.open_source.mem_nhds (by rw [hHq₀]; exact mem_chart_source Euc4 _))).comp q₀
          hH_cd.contMDiffAt)).differentiableAt (by simp)
    have hadd_fd : HasFDerivAt (fun x : Euc4 => q₀ + x) (ContinuousLinearMap.id ℝ Euc4) 0 :=
      (hasFDerivAt_id (0 : Euc4)).const_add q₀
    change fderiv ℝ ((ch ∘ (Φ_pre ∘ C₀.disc.extMap)) ∘ (fun x : Euc4 => q₀ + x)) 0 = _
    rw [fderiv_comp (0 : Euc4) (by simpa using hD_H) hadd_fd.differentiableAt,
      add_zero, hadd_fd.fderiv, ContinuousLinearMap.comp_id]
  have hf₀_bij : Function.Bijective (fderiv ℝ f₀ 0) := by
    have hdg_bij : Function.Bijective (fderiv ℝ g_ch 0) := by
      rw [hg_eq]; let ch₀ := chartAt Euc4 (C₀.disc.extMap q₀)
      have hΦ_ch : ContDiffAt ℝ ∞ (ch ∘ Φ_pre ∘ ch₀.symm) (ch₀ (C₀.disc.extMap q₀)) :=
        contMDiffAt_iff_contDiffAt.mp
          ((((contMDiffOn_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            (ch.open_source.mem_nhds (by rw [ch₀.left_inv (mem_chart_source Euc4 _)]; change (Φ_pre ∘ C₀.disc.extMap) q₀ ∈ _; rw [hHq₀]; exact mem_chart_source Euc4 _))).comp _
            Φ_pre.contMDiff_fwd.contMDiffAt).comp _
            ((contMDiffOn_symm_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
              (ch₀.open_target.mem_nhds (mem_chart_target Euc4 _))))
      have hΦinv_ch : ContDiffAt ℝ ∞ (ch₀ ∘ Φ_pre.toHomeomorph.symm ∘ ch.symm) (ch (F 0)) :=
        contMDiffAt_iff_contDiffAt.mp
          ((((contMDiffOn_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            (ch₀.open_source.mem_nhds (by
              have : Φ_pre.toHomeomorph.symm (ch.symm (ch (F 0))) = C₀.disc.extMap q₀ := by
                rw [ch.left_inv (mem_chart_source Euc4 _), ← hHq₀]; exact Φ_pre.toHomeomorph.symm_apply_apply _
              rw [this]; exact mem_chart_source Euc4 _))).comp _
            Φ_pre.contMDiff_bwd.contMDiffAt).comp _
            ((contMDiffOn_symm_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
              (ch.open_target.mem_nhds (mem_chart_target Euc4 _))))
      have hEv_id : ((ch₀ ∘ Φ_pre.toHomeomorph.symm ∘ ch.symm) ∘ (ch ∘ Φ_pre ∘ ch₀.symm)) =ᶠ[𝓝 (ch₀ (C₀.disc.extMap q₀))] id := by
        filter_upwards [Filter.inter_mem (ch₀.open_target.mem_nhds (mem_chart_target Euc4 _))
          ((ch₀.continuousOn_symm.continuousAt (ch₀.open_target.mem_nhds (mem_chart_target Euc4 _))).preimage_mem_nhds
            (Φ_pre.continuous.continuousAt.preimage_mem_nhds (ch.open_source.mem_nhds (by
              rw [ch₀.left_inv (mem_chart_source Euc4 _)]; change (Φ_pre ∘ C₀.disc.extMap) q₀ ∈ _; rw [hHq₀]; exact mem_chart_source Euc4 _))))] with w ⟨hw1, hw2⟩
        simp only [Function.comp_apply, id_eq]; rw [ch.left_inv hw2, Φ_pre.toHomeomorph.symm_apply_apply, ch₀.right_inv hw1]
      have hΦ_bij : Function.Bijective (fderiv ℝ (ch ∘ Φ_pre ∘ ch₀.symm) (ch₀ (C₀.disc.extMap q₀))) := by
        have hpt : (ch ∘ Φ_pre ∘ ch₀.symm) (ch₀ (C₀.disc.extMap q₀)) = ch (F 0) := by
          simp only [Function.comp_apply]; rw [ch₀.left_inv (mem_chart_source Euc4 _), ← hHq₀]; rfl
        have hc := fderiv_comp _ (hpt ▸ hΦinv_ch.differentiableAt (by simp)) (hΦ_ch.differentiableAt (by simp))
        rw [hEv_id.fderiv_eq, fderiv_id] at hc
        have hinj : Function.Injective (fderiv ℝ (ch ∘ Φ_pre ∘ ch₀.symm) (ch₀ (C₀.disc.extMap q₀))) := fun u v huv => by
          have h1 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L u) hc; have h2 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v) hc
          simpa [ContinuousLinearMap.comp_apply] using h1.trans ((congrArg _ huv).trans h2.symm)
        exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
      have hEv_c : (ch ∘ (Φ_pre ∘ C₀.disc.extMap)) =ᶠ[𝓝 q₀] ((ch ∘ Φ_pre ∘ ch₀.symm) ∘ (ch₀ ∘ C₀.disc.extMap)) := by
        filter_upwards [C₀.disc.contMDiff_extMap.continuous.continuousAt.preimage_mem_nhds
          (ch₀.open_source.mem_nhds (mem_chart_source Euc4 _))] with w hw
        simp only [Function.comp_apply]; rw [ch₀.left_inv hw]
      have hC0_diff : DifferentiableAt ℝ (ch₀ ∘ C₀.disc.extMap) q₀ :=
        (contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            (ch₀.open_source.mem_nhds (mem_chart_source Euc4 _))).comp q₀
            C₀.disc.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
      rw [hEv_c.fderiv_eq, fderiv_comp q₀ (hΦ_ch.differentiableAt (by simp)) hC0_diff]
      exact hΦ_bij.comp (C₀.bij_fderiv (u₀, ⟨0, mem_closedBall_self zero_le_one⟩))
    have hinj : Function.Injective (fderiv ℝ f₀ 0) := fun x y hxy =>
      hdg_bij.1 (by rw [← hcomp]; simp [hxy])
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  have hTu_bij : Function.Bijective (fderiv ℝ (fun u : Euc 2 => euc4FstCLM (f₀ (euc2ProdToEuc4 (u, 0)))) 0) := by
    have hinj : Function.Injective (fderiv ℝ (fun u : Euc 2 => euc4FstCLM (f₀ (euc2ProdToEuc4 (u, 0)))) 0) := by
      let inl2 : Euc 2 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2))
      have hfd_Tu : fderiv ℝ (fun u : Euc 2 => euc4FstCLM (f₀ (euc2ProdToEuc4 (u, 0)))) 0 =
          euc4FstCLM.comp ((fderiv ℝ f₀ 0).comp inl2) := by
        have hinl0 : inl2 0 = 0 := map_zero inl2
        have h1 : HasFDerivAt (fun u : Euc 2 => f₀ (inl2 u)) ((fderiv ℝ f₀ 0).comp inl2) 0 := by
          have h := (hinl0.symm ▸ (hf₀_cd.differentiableAt (by simp)).hasFDerivAt).comp (0 : Euc 2) inl2.hasFDerivAt
          rwa [hinl0] at h
        exact (euc4FstCLM.hasFDerivAt.comp 0 h1).fderiv
      rw [hfd_Tu]; intro u₁ u₂ hu
      have hsub : euc4FstCLM (fderiv ℝ f₀ 0 (euc2ProdToEuc4 (u₁ - u₂, 0))) = 0 := by
        have hlin : euc2ProdToEuc4 (u₁ - u₂, 0) = euc2ProdToEuc4 (u₁, 0) - euc2ProdToEuc4 (u₂, 0) := by
          ext k; fin_cases k <;> simp [euc2ProdToEuc4]
        rw [hlin, map_sub, map_sub]
        exact sub_eq_zero.mpr (by
          change euc4FstCLM (fderiv ℝ f₀ 0 (euc2ProdToEuc4CLM (u₁, 0))) =
            euc4FstCLM (fderiv ℝ f₀ 0 (euc2ProdToEuc4CLM (u₂, 0)))
          simpa [inl2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply] using hu)
      set w := euc4SndCLM (fderiv ℝ f₀ 0 (euc2ProdToEuc4 (u₁ - u₂, 0)))
      have hvec : fderiv ℝ f₀ 0 (euc2ProdToEuc4 (u₁ - u₂, 0)) = euc2ProdToEuc4 (0, w) := by
        ext k; fin_cases k
        · exact congrArg (fun v : Euc 2 => v 0) hsub
        · exact congrArg (fun v : Euc 2 => v 1) hsub
        · rfl
        · rfl
      exact sub_eq_zero.mp (hTransv (u₁ - u₂) w (by rw [← hg_eq, ← hcomp, ContinuousLinearMap.comp_apply, hvec]))
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  -- Run pure-Euclidean 3-step `Σ_p`-preserving germ!
  obtain ⟨τ_u, σ_n, ψ12, hψ12_out, hψ12_0, hψ12_01, hψ12_core, hΨ3Ex⟩ :=
    s1pf_euc4_sigmaPreserving_flat_diffeo (Metric.ball_mem_nhds 0 hrf0_pos)
      (fun x hx => (hf₀_on (Metric.mem_ball.mp hx)).contDiffWithinAt) hf₀_0 hf₀_bij hTu_bij hRfl0
  have hψ12_fix (z : Euc4) (hz : z ∉ Metric.ball (0 : Euc4) R_fl) : ψ12.toEquiv z = z :=
    hψ12_out z (by simpa [Metric.mem_ball, dist_zero_right] using hz)
  obtain ⟨Φ_12, hΦ12_on, hΦ12_out, _⟩ := exists_smoothDiffeo4D_of_compact_supported
    hU_open Metric.isOpen_ball (isCompact_closedBall 0 R_fl) Metric.ball_subset_closedBall hRoom hF_cd hF_bij hF_inj ψ12 hψ12_fix
  have h1_ev : ∀ᶠ x in 𝓝 (0 : Euc4),
      (Φ_pre ∘ C₀.disc.extMap) (q₀ + x) ∈ ch.source ∧ g_ch x ∈ ph.target ∧
      f₀ x ∈ Metric.ball (0 : Euc4) R_fl ∧ F (f₀ x) ∈ ch.source := by
    refine Filter.eventually_and.mpr ⟨?_, Filter.eventually_and.mpr ⟨?_, Filter.eventually_and.mpr ⟨?_, ?_⟩⟩⟩
    · exact (hH_cd.continuous.comp (continuous_const.add continuous_id)).continuousAt.preimage_mem_nhds
        (ch.open_source.mem_nhds (by change (Φ_pre ∘ C₀.disc.extMap) (q₀ + 0) ∈ _; rw [add_zero, hHq₀]; exact mem_chart_source Euc4 _))
    · exact hg_cd.continuousAt.preimage_mem_nhds (ph.open_target.mem_nhds (by rw [hg0]; exact ph.map_source h0_ph))
    · exact hf₀_cd.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (by rw [hf₀_0]; exact Metric.mem_ball_self hRfl0))
    · exact ((hf₀_0.symm ▸ hF_cd.continuousOn.continuousAt (hU_open.mem_nhds hz₀_U)).comp hf₀_cd.continuousAt).preimage_mem_nhds
        (ch.open_source.mem_nhds (by change F (f₀ 0) ∈ ch.source; rw [hf₀_0]; exact mem_chart_source Euc4 (F 0)))
  have hEv_core_in : ∀ᶠ u : Euc 2 in 𝓝 (0 : Euc 2),
      ∃ z : Euc4, z ∈ Metric.ball (0 : Euc4) R_fl ∧ z 2 = 0 ∧ z 3 = 0 ∧
        (Φ_pre.trans Φ_12) (C₀.disc.extMap (q₀ + euc2ProdToEuc4 (u, 0))) = F z := by
    have h00 : euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2)) = 0 := by ext k; fin_cases k <;> rfl
    have ht_inl : Tendsto (fun u : Euc 2 => euc2ProdToEuc4 (u, 0)) (𝓝 0) (𝓝 0) := by
      have ht : Tendsto (fun u : Euc 2 => euc2ProdToEuc4 (u, 0)) (𝓝 0) (𝓝 (euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2)))) :=
        (euc2ProdToEuc4CLM.comp (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2))).continuous.tendsto 0
      rwa [h00] at ht
    have h2 : ∀ᶠ u : Euc 2 in 𝓝 0, ψ12.toEquiv (f₀ (euc2ProdToEuc4 (u, 0))) ∈ Metric.ball (0 : Euc4) R_fl :=
      (((hf₀_0.symm ▸ ψ12.contDiff_toFun.continuous.continuousAt (x := 0)).comp hf₀_cd.continuousAt).preimage_mem_nhds
        (Metric.isOpen_ball.mem_nhds (by change ψ12.toEquiv (f₀ 0) ∈ Metric.ball 0 R_fl; rw [hf₀_0, hψ12_0]; exact Metric.mem_ball_self hRfl0))) |> ht_inl.eventually
    filter_upwards [ht_inl.eventually h1_ev, h2, hψ12_core] with u ⟨h1a, h1b, h1c, h1d⟩ h2u ⟨hz2, hz3⟩
    have hF_eq : (Φ_pre ∘ C₀.disc.extMap) (q₀ + euc2ProdToEuc4 (u, 0)) = F (f₀ (euc2ProdToEuc4 (u, 0))) :=
      ch.injOn h1a h1d (ph.right_inv h1b).symm
    exact ⟨ψ12.toEquiv (f₀ (euc2ProdToEuc4 (u, 0))), h2u, hz2, hz3, by
      change Φ_12 ((Φ_pre ∘ C₀.disc.extMap) (q₀ + euc2ProdToEuc4 (u, 0))) = _
      rw [hF_eq, hΦ12_on _ (Metric.ball_subset_closedBall h1c)]⟩
  obtain ⟨r_base, hrb0, hrb_in⟩ := Metric.eventually_nhds_iff.mp hEv_core_in
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let S_far : Set ClosedD2 := {u' : ClosedD2 | r_base ≤ ‖u'.1 - u₀.1‖ ∧ ‖u'.1 - u₀.1‖ ≤ a_loc}
  have hSfar_cpt : IsCompact S_far :=
    ((isClosed_le continuous_const (continuous_subtype_val.sub continuous_const).norm).inter
      (isClosed_le (continuous_subtype_val.sub continuous_const).norm continuous_const)).isCompact
  let K_far : Set M := (Φ_pre.trans Φ_12) '' (C₀.disc.core '' S_far)
  have hKfar_cl : IsClosed K_far := ((hSfar_cpt.image C₀.disc.core.continuous).image (Φ_pre.trans Φ_12).continuous).isClosed
  have hF0_not_Kfar : F 0 ∉ K_far := by
    rintro ⟨_, ⟨u', ⟨hlo, hhi⟩, rfl⟩, hEq⟩
    have h0_eq : (Φ_pre.trans Φ_12) (C₀.disc.core u₀) = F 0 := by
      change Φ_12 (Φ_pre (C₀.disc.core u₀)) = F 0
      rw [hHit, hΦ12_on 0 (Metric.mem_closedBall_self hRfl0.le), hψ12_0]
    have hu_eq : u' = u₀ := hCore_inj hhi (by simp [ha0.le]) ((Φ_pre.trans Φ_12).toHomeomorph.injective (hEq.trans h0_eq.symm))
    subst hu_eq; simp at hlo; linarith
  obtain ⟨r_sep, hrsep0, hrsep_sub⟩ :=
    Metric.isOpen_iff.mp (hF_cd.continuousOn.isOpen_inter_preimage hU_open hKfar_cl.isOpen_compl) 0 ⟨hz₀_U, hF0_not_Kfar⟩
  let R_3 : ℝ := min R_fl (r_sep / 2)
  have hR30 : 0 < R_3 := lt_min hRfl0 (by positivity)
  obtain ⟨Ψ₃, hΨ₃_out, hΨ₃_W, hΨ₃_ev⟩ := hΨ3Ex R_3 hR30
  have hΨ3_symm_fix (z : Euc4) (hz : z ∉ Metric.ball (0 : Euc4) R_3) : Ψ₃.symm.toEquiv z = z :=
    Ψ₃.toEquiv.symm_apply_eq.mpr (hΨ₃_out z (by simpa [Metric.mem_ball, dist_zero_right] using hz)).symm
  obtain ⟨Φ_3, hΦ3_on, hΦ3_out, _⟩ := exists_smoothDiffeo4D_of_compact_supported
    hU_open Metric.isOpen_ball (isCompact_closedBall 0 R_3) Metric.ball_subset_closedBall
    ((Metric.closedBall_subset_closedBall (min_le_left _ _)).trans hRoom) hF_cd hF_bij hF_inj Ψ₃.symm hΨ3_symm_fix
  let Φ_flat : SmoothDiffeo4D M := Φ_12.trans Φ_3
  have hΦfl_out (y : M) (hy : y ∉ F '' Metric.ball (0 : Euc4) R_fl) : Φ_flat y = y := by
    change Φ_3 (Φ_12 y) = y
    rw [hΦ12_out y hy, hΦ3_out y fun h => hy (Set.image_mono (Metric.ball_subset_ball (min_le_left _ _)) h)]
  have hEv_germ : ∀ᶠ x in 𝓝 (0 : Euc4),
      (Φ_pre.trans Φ_flat) (C₀.disc.extMap (q₀ + x)) =
        F (cdxAstraV3B_coordinateFlip 0 τ_u (cdxAstraV3B_normalFlip σ_n x)) := by
    have h2_ball : ∀ᶠ x in 𝓝 (0 : Euc4), ψ12.toEquiv (f₀ x) ∈ Metric.ball (0 : Euc4) R_3 :=
      ((hf₀_0.symm ▸ ψ12.contDiff_toFun.continuous.continuousAt (x := 0)).comp hf₀_cd.continuousAt).preimage_mem_nhds
        (Metric.isOpen_ball.mem_nhds (by change ψ12.toEquiv (f₀ 0) ∈ Metric.ball 0 R_3; rw [hf₀_0, hψ12_0]; exact Metric.mem_ball_self hR30))
    have h2 : ∀ᶠ x in 𝓝 (0 : Euc4), ψ12.toEquiv (f₀ x) ∈ Metric.closedBall (0 : Euc4) R_3 :=
      h2_ball.mono fun _ h => Metric.ball_subset_closedBall h
    filter_upwards [h1_ev, h2, hΨ₃_ev] with x ⟨h1a, h1b, h1c, h1d⟩ h2x h3x
    have hF_eq : (Φ_pre ∘ C₀.disc.extMap) (q₀ + x) = F (f₀ x) := ch.injOn h1a h1d (ph.right_inv h1b).symm
    change Φ_3 (Φ_12 ((Φ_pre ∘ C₀.disc.extMap) (q₀ + x))) = _
    rw [hF_eq, hΦ12_on _ (Metric.ball_subset_closedBall h1c), hΦ3_on _ h2x]
    exact congrArg F h3x
  obtain ⟨d_germ, hd0, hdg⟩ := Metric.eventually_nhds_iff.mp hEv_germ
  refine ⟨τ_u, σ_n, Φ_flat, d_germ, hd0, hΦfl_out, fun x hx => hdg (Metric.mem_ball.mp hx), ?_⟩
  intro u' hu_le _ hpre_out hhit
  have hΦ3_id : Φ_3 ((Φ_pre.trans Φ_12) (C₀.disc.core u')) = (Φ_pre.trans Φ_12) (C₀.disc.core u') := by
    by_cases hlt : ‖u'.1 - u₀.1‖ < r_base
    · obtain ⟨z, hzB, hz2, hz3, hEq⟩ := hrb_in (by simpa [dist_zero_right] using hlt)
      have hcore_eq : C₀.disc.core u' = C₀.disc.extMap (q₀ + euc2ProdToEuc4 (u'.1 - u₀.1, 0)) := by
        have harg : q₀ + euc2ProdToEuc4 (u'.1 - u₀.1, 0) = handleToEuc4 (u', ⟨0, mem_closedBall_self zero_le_one⟩) := by
          ext k; fin_cases k <;> simp [q₀, handleToEuc4, euc2ProdToEuc4]
        rw [harg, C₀.disc.extMap_eq]; rfl
      rw [hcore_eq, hEq]
      by_cases hz3b : z ∈ Metric.ball (0 : Euc4) R_3
      · rw [hΦ3_on z (Metric.ball_subset_closedBall hz3b)]
        congr 1; exact Ψ₃.toEquiv.symm_apply_eq.mpr (hΨ₃_W z hz2 hz3).symm
      · exact hΦ3_out (F z) fun ⟨w, hw3, hFw⟩ => hz3b (hF_inj (hRoom (Metric.ball_subset_closedBall hzB))
          (hRoom (Metric.ball_subset_closedBall (Metric.ball_subset_ball (min_le_left _ _) hw3))) hFw.symm ▸ hw3)
    · refine hΦ3_out _ fun ⟨w, hw3, hFw⟩ => ?_
      have hw_sep : w ∈ Metric.ball (0 : Euc4) r_sep :=
        Metric.ball_subset_ball ((min_le_right _ _).trans (by linarith)) hw3
      exact (hrsep_sub hw_sep).2 ⟨C₀.disc.core u', ⟨u', ⟨not_lt.mp hlt, hu_le⟩, rfl⟩, hFw.symm⟩
  have h12_hit : (Φ_pre.trans Φ_12) (C₀.disc.core u') ∈ F '' {z ∈ Metric.ball (0 : Euc4) R_fl | z 0 = 0 ∧ z 1 = 0} := by
    change Φ_3 ((Φ_pre.trans Φ_12) (C₀.disc.core u')) ∈ _ at hhit; rwa [hΦ3_id] at hhit
  rcases h12_hit with ⟨w, ⟨hwB, hw0, hw1⟩, hEq⟩
  have hw_pre : ψ12.toEquiv.symm w ∈ Metric.ball (0 : Euc4) R_fl := by
    by_contra hnot
    have hfix := hψ12_fix (ψ12.toEquiv.symm w) hnot
    rw [Equiv.apply_symm_apply] at hfix; exact hnot (hfix ▸ hwB)
  have hΦ12_val : Φ_12 (F (ψ12.toEquiv.symm w)) = F w := by
    rw [hΦ12_on _ (Metric.ball_subset_closedBall hw_pre), Equiv.apply_symm_apply]
  have hpre_eq : Φ_pre (C₀.disc.core u') = F (ψ12.toEquiv.symm w) :=
    Φ_12.toHomeomorph.injective (hEq.symm.trans hΦ12_val.symm)
  obtain ⟨hs0, hs1⟩ := hψ12_01 w hw0 hw1
  exact hpre_out ⟨ψ12.toEquiv.symm w, ⟨hw_pre, hs0, hs1⟩, hpre_eq.symm⟩

end ManifoldSigmaPreservingFlatGerm

#print axioms Poincare4DModern.Core.s1pf_sigmaPreserving_flat_germ

end Poincare4DModern.Core
