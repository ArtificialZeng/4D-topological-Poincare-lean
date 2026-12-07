import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusTube4D_ArcRouting
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusNeckDisj4D

/-!
# Stage-1 Single-Neck Pullback Germ & Smooth 4D Collar Gluing
(`BKKPR15_16Stage4_SwarmTorusTube4D_NeckGlue`)

Foundational module 2 for Frontier #3 Obligation 1 (Stage-1 simultaneous 4D neck tubing):

1. **Local Pullback Germ Extraction (`tube4d_exists_local_pullback_germ`)**:
   Pulls back a smooth regular transverse map `G : Euc4 → M` into a smooth regular 4D chart
   `Ψ : Euc4 → M` around `z₀ = (0, s₀) ∈ U_Ψ`, certifying ALL hypotheses of
   `exists_matched_tubeNeck4D_disj` (including automatic axis clearance from
   `tube4d_transverse_fst_block_bij`).
2. **Algebraic Chord Inverse & `swarmParTorusMap` Normal-Flip (`tube4dChordInv`, `tube4d_parTorus_flipV1_eq`)**:
   Clean `C^∞` inverse of `torusChordMap` on `tube4dChordDom`, exact `tgReflY2D` ↔ `swarmParFlipV1`
   sign identity, and far-from-puncture Whitney-quarter clearance `tube4d_parTorus_far_disjoint_all_whitney`.
3. **Smooth 4D Radial + Normal-Rotation Collar Gluing (`tube4d_exists_glued_neck_family`)**:
   Wraps `exists_matched_tubeNeck4D_disj` and glues the matched tube smoothly onto
   `T_end sgnV1` over `modelPuncturedTorus4D` for ALL normal thinning scales `ρ' ∈ (0, ρ_max]`
   simultaneously (rotating the normal fiber smoothly from `π` at `‖q‖ = 3/8` to `0` at
   `‖q‖ = 7/16 - 1/1024` to cancel `tgReflX2D false`), plus `tube4d_seam_open_of_outer_collar`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Section 1: Euclidean Helpers & Local Transverse Pullback Germs -/

section PullbackGerm

lemma tube4d_norm_sq_euc4ToEuc2Prod (z : Euc4) :
    ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two, euc4ToEuc2Prod,
    mkEuc2, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

lemma tube4d_norm_euc2ProdToEuc4_le (u v : Euc 2) :
    ‖euc2ProdToEuc4 (u, v)‖ ≤ ‖u‖ + ‖v‖ := by
  have hsq : ‖euc2ProdToEuc4 (u, v)‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    rw [tube4d_norm_sq_euc4ToEuc2Prod, euc4ToEuc2Prod_euc2ProdToEuc4]
  nlinarith only [hsq, norm_nonneg (euc2ProdToEuc4 (u, v)), norm_nonneg u, norm_nonneg v]

lemma tube4d_unit_euc2_dist_sq {u : Euc 2} (hu : ‖u‖ = 1) :
    ‖u - torusBaseE0‖ ^ 2 = 2 * (1 - u 0) := by
  have hsq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have h := (EuclideanSpace.norm_sq_eq u).symm
    rw [Fin.sum_univ_two, hu] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.norm_eq_abs, sq_abs, sub_zero]
  nlinarith only [hsq]

lemma tube4d_isOpen_bij_fderiv
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {f : Euc4 → M} {U : Set Euc4} (hU : IsOpen U)
    (hf : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ f U) :
    IsOpen {z ∈ U | Function.Bijective (fderiv ℝ (chartAt Euc4 (f z) ∘ f) z)} := by
  rw [isOpen_iff_mem_nhds]
  rintro z₀ ⟨hz₀U, hbij₀⟩
  let e₀ := chartAt Euc4 (f z₀)
  have hf_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ f z₀ := hf.contMDiffAt (hU.mem_nhds hz₀U)
  have hcont : ContDiffAt ℝ ∞ (e₀ ∘ f) z₀ :=
    contMDiffAt_iff_contDiffAt.mp
      ((contMDiffAt_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (f z₀))
        (mem_chart_source Euc4 (f z₀))).comp z₀ hf_at)
  have hsrc : f ⁻¹' e₀.source ∈ 𝓝 z₀ :=
    hf_at.continuousAt.preimage_mem_nhds (e₀.open_source.mem_nhds (mem_chart_source Euc4 (f z₀)))
  have hbij_ev := tube4d_bijective_fderiv_eventually hcont hbij₀
  filter_upwards [hU.mem_nhds hz₀U, hsrc, hbij_ev] with z hzU hz_src hz_bij
  refine ⟨hzU, ?_⟩
  let e₁ := chartAt Euc4 (f z)
  obtain ⟨htr_cd, htr_bij⟩ := tube4d_chart_transition_bij
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (f z₀))
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (f z))
    hz_src (mem_chart_source Euc4 (f z))
  have hf_zat : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ f z := hf.contMDiffAt (hU.mem_nhds hzU)
  have hfe0_cd : ContDiffAt ℝ ∞ (e₀ ∘ f) z :=
    contMDiffAt_iff_contDiffAt.mp
      ((contMDiffAt_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (f z₀))
        hz_src).comp z hf_zat)
  have hev : (e₁ ∘ f) =ᶠ[𝓝 z] ((e₁ ∘ e₀.symm) ∘ (e₀ ∘ f)) := by
    filter_upwards [hf_zat.continuousAt.preimage_mem_nhds (e₀.open_source.mem_nhds hz_src)] with w hw
    simp only [Function.comp_apply, e₀.left_inv hw]
  rw [hev.fderiv_eq, fderiv_comp z (htr_cd.differentiableAt (by simp))
    (hfe0_cd.differentiableAt (by simp))]
  exact htr_bij.comp hz_bij

private lemma tube4d_axis_clear_of_fst_bij
    {H : Euc4 → Euc4} (hH_cd : ContDiffAt ℝ ∞ H 0) (hH0 : H 0 = 0)
    (hA_bij : Function.Bijective (euc4FstCLM.comp ((fderiv ℝ H 0).comp
      (euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2)))))) :
    ∃ r_ax > 0, ∀ u : Euc 2, 0 < ‖u‖ → ‖u‖ < r_ax →
      (euc4ToEuc2Prod (H (euc2ProdToEuc4 (u, 0)))).1 ≠ 0 := by
  let ι₁ : Euc 2 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))
  let A : Euc 2 →L[ℝ] Euc 2 := euc4FstCLM.comp ((fderiv ℝ H 0).comp ι₁)
  let Aeq : Euc 2 ≃L[ℝ] Euc 2 :=
    ContinuousLinearEquiv.ofBijective A
      (LinearMap.ker_eq_bot.mpr hA_bij.1) (LinearMap.range_eq_top.mpr hA_bij.2)
  let g : Euc 2 → Euc 2 := fun u => euc4FstCLM (H (ι₁ u))
  have hg_fderiv : HasFDerivAt g A 0 := by
    have h1 : HasFDerivAt H (fderiv ℝ H 0) (ι₁ 0) := by
      rw [map_zero]; exact (hH_cd.differentiableAt (by simp)).hasFDerivAt
    exact euc4FstCLM.hasFDerivAt.comp 0 (h1.comp 0 ι₁.hasFDerivAt)
  let c : ℝ := (2 * (‖Aeq.symm.toContinuousLinearMap‖ + 1))⁻¹
  have hc_pos : 0 < c := by positivity
  obtain ⟨r_ax, hr_ax, hsub⟩ := Metric.mem_nhds_iff.mp (hg_fderiv.isLittleO.bound hc_pos)
  refine ⟨r_ax, hr_ax, fun u hu0 hult hzero => ?_⟩
  have hgu : g u = 0 := hzero
  have hg0 : g 0 = 0 := by dsimp only [g]; rw [map_zero, hH0, map_zero]
  have hbd : ‖-A u‖ ≤ c * ‖u‖ := by
    have h : ‖g u - g 0 - A (u - 0)‖ ≤ c * ‖u - 0‖ :=
      hsub (show u ∈ Metric.ball (0 : Euc 2) r_ax by rwa [mem_ball_zero_iff])
    simpa only [hgu, hg0, sub_zero, zero_sub] using h
  rw [norm_neg] at hbd
  have hu_le : ‖u‖ ≤ ‖Aeq.symm.toContinuousLinearMap‖ * ‖A u‖ := by
    conv_lhs => rw [← Aeq.symm_apply_apply u]
    exact ContinuousLinearMap.le_opNorm Aeq.symm.toContinuousLinearMap (A u)
  have hmul : ‖Aeq.symm.toContinuousLinearMap‖ * c < 1 := by
    dsimp only [c]
    rw [mul_inv_lt_iff₀ (by linarith [norm_nonneg Aeq.symm.toContinuousLinearMap])]
    linarith [norm_nonneg Aeq.symm.toContinuousLinearMap]
  have hle2 : ‖u‖ ≤ (‖Aeq.symm.toContinuousLinearMap‖ * c) * ‖u‖ := by
    calc ‖u‖ ≤ ‖Aeq.symm.toContinuousLinearMap‖ * ‖A u‖ := hu_le
      _ ≤ ‖Aeq.symm.toContinuousLinearMap‖ * (c * ‖u‖) :=
            mul_le_mul_of_nonneg_left hbd (norm_nonneg _)
      _ = (‖Aeq.symm.toContinuousLinearMap‖ * c) * ‖u‖ := by ring
  nlinarith only [hu0, hmul, hle2]

/-- **Local Transverse Pullback Germ (`tube4d_exists_local_pullback_germ`)**. -/
theorem tube4d_exists_local_pullback_germ
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {Ψ G : Euc4 → M} {U_Ψ : Set Euc4} {s₀ : Euc 2}
    (hUΨ_open : IsOpen U_Ψ)
    (hz₀_mem : euc2ProdToEuc4 (0, s₀) ∈ U_Ψ)
    (hΨ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ U_Ψ)
    (hΨ_bij : Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ (euc2ProdToEuc4 (0, s₀))) ∘ Ψ)
      (euc2ProdToEuc4 (0, s₀))))
    (hG_cd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G 0)
    (hG_bij : Function.Bijective (fderiv ℝ (chartAt Euc4 (G 0) ∘ G) 0))
    (hhit : Ψ (euc2ProdToEuc4 (0, s₀)) = G 0)
    (htr : IsManifoldTransverseAt 4
      (fun s : Euc 2 => Ψ (euc2ProdToEuc4 (0, s)))
      (fun u : Euc 2 => G (euc2ProdToEuc4 (u, 0))) s₀ 0) :
    ∃ (r_H : ℝ) (H : Euc4 → Euc4),
      0 < r_H ∧
      ContDiffOn ℝ ∞ H (Metric.ball (0 : Euc4) r_H) ∧
      H 0 = 0 ∧
      Function.Bijective (fderiv ℝ H 0) ∧
      Function.Bijective (euc4FstCLM.comp ((fderiv ℝ H 0).comp (euc2ProdToEuc4CLM.comp
        ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))))) ∧
      (∀ u : Euc 2, 0 < ‖u‖ → ‖u‖ < r_H →
        (euc4ToEuc2Prod (H (euc2ProdToEuc4 (u, 0)))).1 ≠ 0) ∧
      (∀ w ∈ Metric.ball (0 : Euc4) r_H,
        euc2ProdToEuc4 (0, s₀) + H w ∈ U_Ψ ∧
        Ψ (euc2ProdToEuc4 (0, s₀) + H w) = G w) := by
  let z₀ : Euc4 := euc2ProdToEuc4 (0, s₀)
  have hhit' : Ψ z₀ = G 0 := hhit
  let e := chartAt Euc4 (Ψ z₀)
  have hΨ_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ z₀ :=
    hΨ_cd.contMDiffAt (hUΨ_open.mem_nhds hz₀_mem)
  have hΨe_cd : ContDiffAt ℝ ∞ (e ∘ Ψ) z₀ :=
    contMDiffAt_iff_contDiffAt.mp
      ((contMDiffAt_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (Ψ z₀))
        (mem_chart_source Euc4 (Ψ z₀))).comp z₀ hΨ_at)
  have hGe_cd : ContDiffAt ℝ ∞ (e ∘ G) 0 :=
    contMDiffAt_iff_contDiffAt.mp
      ((contMDiffAt_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (Ψ z₀))
        (hhit' ▸ mem_chart_source Euc4 (Ψ z₀))).comp 0 hG_cd)
  let L_Ψ : Euc4 ≃L[ℝ] Euc4 :=
    ContinuousLinearEquiv.ofBijective (fderiv ℝ (e ∘ Ψ) z₀)
      (LinearMap.ker_eq_bot.mpr hΨ_bij.1) (LinearMap.range_eq_top.mpr hΨ_bij.2)
  have hstr : HasStrictFDerivAt (e ∘ Ψ) (L_Ψ : Euc4 →L[ℝ] Euc4) z₀ :=
    hΨe_cd.hasStrictFDerivAt (by simp)
  let invΨ : Euc4 → Euc4 := hstr.localInverse (e ∘ Ψ) L_Ψ z₀
  have hinv_cd : ContDiffAt ℝ ∞ invΨ (e (Ψ z₀)) :=
    hΨe_cd.to_localInverse hstr.hasFDerivAt (by simp)
  have hinv_0 : invΨ (e (Ψ z₀)) = z₀ := hstr.localInverse_apply_image
  have hinv_right : ∀ᶠ y in 𝓝 (e (Ψ z₀)), (e ∘ Ψ) (invΨ y) = y :=
    hstr.eventually_right_inverse
  let H : Euc4 → Euc4 := fun w => invΨ (e (G w)) - z₀
  have hH0 : H 0 = 0 := by dsimp only [H]; rw [← hhit', hinv_0, sub_self]
  have hinv_cd_G : ContDiffAt ℝ ∞ invΨ ((e ∘ G) 0) := by
    change ContDiffAt ℝ ∞ invΨ (e (G 0)); rwa [← hhit']
  have hH_cd : ContDiffAt ℝ ∞ H 0 := (hinv_cd_G.comp 0 hGe_cd).sub contDiffAt_const
  have hH_lift_ev : ∀ᶠ w in 𝓝 (0 : Euc4), z₀ + H w ∈ U_Ψ ∧ Ψ (z₀ + H w) = G w := by
    have hGe_cont : ContinuousAt (e ∘ G) 0 := hGe_cd.continuousAt
    have hinv_cont_0 : ContinuousAt (fun w => invΨ (e (G w))) 0 :=
      hinv_cd_G.continuousAt.comp hGe_cont
    have hinvG0 : invΨ (e (G 0)) = z₀ := by rw [← hhit', hinv_0]
    have h1 : ∀ᶠ w in 𝓝 (0 : Euc4), (e ∘ Ψ) (invΨ (e (G w))) = e (G w) := by
      have hr : {y : Euc4 | (e ∘ Ψ) (invΨ y) = y} ∈ 𝓝 ((e ∘ G) 0) := by
        change {y : Euc4 | (e ∘ Ψ) (invΨ y) = y} ∈ 𝓝 (e (G 0)); rw [← hhit']; exact hinv_right
      exact hGe_cont.preimage_mem_nhds hr
    have h2 : ∀ᶠ w in 𝓝 (0 : Euc4), invΨ (e (G w)) ∈ U_Ψ :=
      hinv_cont_0.preimage_mem_nhds (by rw [hinvG0]; exact hUΨ_open.mem_nhds hz₀_mem)
    have h3 : ∀ᶠ w in 𝓝 (0 : Euc4), Ψ (invΨ (e (G w))) ∈ e.source := by
      have hs : (Ψ ⁻¹' e.source) ∈ 𝓝 (invΨ (e (G 0))) := by
        rw [hinvG0]
        exact hΨ_at.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds (mem_chart_source Euc4 (Ψ z₀)))
      exact hinv_cont_0.preimage_mem_nhds hs
    have h4 : ∀ᶠ w in 𝓝 (0 : Euc4), G w ∈ e.source :=
      hG_cd.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds (hhit' ▸ mem_chart_source Euc4 (Ψ z₀)))
    filter_upwards [h1, h2, h3, h4] with w hw1 hw2 hw3 hw4
    have hadd : z₀ + H w = invΨ (e (G w)) := add_sub_cancel z₀ _
    rw [hadd]
    exact ⟨hw2, e.injOn hw3 hw4 hw1⟩
  have hH_bij : Function.Bijective (fderiv ℝ H 0) := by
    have hGe_bij : Function.Bijective (fderiv ℝ (e ∘ G) 0) := by
      dsimp only [e]; rw [hhit']; exact hG_bij
    have hev : (e ∘ G) =ᶠ[𝓝 (0 : Euc4)] fun w => (e ∘ Ψ) (z₀ + H w) :=
      hH_lift_ev.mono fun w hw => by dsimp only [Function.comp_apply]; rw [hw.2]
    have hadd_fd : HasFDerivAt (fun w : Euc4 => z₀ + H w) (fderiv ℝ H 0) 0 := by
      have h := (hasFDerivAt_const z₀ (0 : Euc4)).add (hH_cd.differentiableAt (by simp)).hasFDerivAt
      rwa [zero_add] at h
    have hfd_eq : fderiv ℝ (e ∘ G) 0 = (fderiv ℝ (e ∘ Ψ) z₀).comp (fderiv ℝ H 0) := by
      rw [hev.fderiv_eq]
      have hΨd : DifferentiableAt ℝ (e ∘ Ψ) (z₀ + H 0) := by
        rw [hH0, add_zero]; exact hΨe_cd.differentiableAt (by simp)
      have hc := fderiv_comp (g := e ∘ Ψ) (f := fun w => z₀ + H w) 0 hΨd hadd_fd.differentiableAt
      rw [hH0, add_zero, hadd_fd.fderiv] at hc; exact hc
    have hinj : Function.Injective (fderiv ℝ H 0) := fun v₁ v₂ hv => by
      apply hGe_bij.1
      rw [hfd_eq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hv]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hA_bij := tube4d_transverse_fst_block_bij hΨ_at hΨ_bij hG_cd hG_bij hH_cd hH0
    (hH_lift_ev.mono fun _ hw => hw.2) htr
  obtain ⟨r_ax, hr_ax, hax⟩ := tube4d_axis_clear_of_fst_bij hH_cd hH0 hA_bij
  obtain ⟨U_cd, hUcd_mem, hH_cdOn⟩ := hH_cd.contDiffOn (m := ∞) le_rfl (by simp)
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.mem_nhds_iff.mp hUcd_mem
  obtain ⟨r₂, hr₂, hr₂_sub⟩ := Metric.mem_nhds_iff.mp hH_lift_ev
  let r_H : ℝ := min (min r₁ r₂) r_ax
  have hrH : 0 < r_H := lt_min (lt_min hr₁ hr₂) hr_ax
  refine ⟨r_H, H, hrH,
    hH_cdOn.mono ((Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))).trans hr₁_sub),
    hH0, hH_bij, hA_bij,
    fun u hu0 hult => hax u hu0 (lt_of_lt_of_le hult (min_le_right _ _)),
    fun w hw => hr₂_sub (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hw)⟩

end PullbackGerm

/-! ## Section 2: Chord Inverse & `swarmParTorusMap` Normal-Flip -/

section ChordAndFlip

lemma tube4d_tgReflY2D_eq_swarmParFlipV1 (sgnV1 : Bool) (v : Euc 2) :
    tgReflY2D sgnV1 v = swarmParFlipV1 (!sgnV1) v := by
  cases sgnV1 <;> (ext i; fin_cases i <;> simp [tgReflY2D, swarmParFlipV1])

lemma tube4d_rotAngle2D_pi (v : Euc 2) : rotAngle2D Real.pi v = -v := by
  ext i; fin_cases i <;> simp [rotAngle2D]

lemma tube4d_tgReflY_X_eq_rotPi (sgnV1 : Bool) (v : Euc 2) :
    tgReflY2D sgnV1 (tgReflX2D false v) = tgReflY2D (!sgnV1) (rotAngle2D Real.pi v) := by
  cases sgnV1 <;> (ext i; fin_cases i <;> simp [tgReflY2D, tgReflX2D, rotAngle2D])

/-- Exact `v`-reflection identity:
`swarmParTorusMap false α ρ (torusThickMap θ φ (tgReflY2D (!sgnV1) v)) = swarmParTorusMap sgnV1 α ρ (torusThickMap θ φ v)`. -/
lemma tube4d_parTorus_flipV1_eq (sgnV1 : Bool) (α ρ : ℝ)
    {θ φ v : Euc 2} (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1)
    (hv0 : |v 0| < 2) (hv1 : |v 1| < 2) :
    swarmParTorusMap false α ρ (torusThickMap θ φ (tgReflY2D (!sgnV1) v)) =
      swarmParTorusMap sgnV1 α ρ (torusThickMap θ φ v) := by
  have hv0' : |(tgReflY2D (!sgnV1) v) 0| < 2 := by simpa [tgReflY2D] using hv0
  have hv1' : |(tgReflY2D (!sgnV1) v) 1| < 2 := by
    cases sgnV1 <;> simpa [tgReflY2D] using hv1
  obtain ⟨h1, h2, h3, _⟩ := torusThickInv_leftInverse_open hθ hφ hv0' hv1'
  obtain ⟨k1, k2, k3, _⟩ := torusThickInv_leftInverse_open hθ hφ hv0 hv1
  unfold swarmParTorusMap swarmParStrip4D swarmParPreMap
  rw [h1, h2, h3, k1, k2, k3, tube4d_tgReflY2D_eq_swarmParFlipV1 (!sgnV1) v, Bool.not_not]
  rfl

/-- Open chart domain of the algebraic chord inverse around `(e₀, e₀)`. -/
def tube4dChordDom : Set Euc4 :=
  torusThickOpenDom ∩ {z : Euc4 | -1 < (torusThickInvTheta z) 0 ∧ -1 < (torusThickInvPhi z) 0}

lemma isOpen_tube4dChordDom : IsOpen tube4dChordDom := by
  have hct := contDiffOn_torusThickInv.continuousOn
  have hθ0 : ContinuousOn (fun z : Euc4 => (torusThickInvTheta z) 0) torusThickOpenDom :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn (continuous_fst.comp_continuousOn hct)
  have hφ0 : ContinuousOn (fun z : Euc4 => (torusThickInvPhi z) 0) torusThickOpenDom :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn
      ((continuous_fst.comp continuous_snd).comp_continuousOn hct)
  have h1 : IsOpen (torusThickOpenDom ∩ (fun z : Euc4 => (torusThickInvTheta z) 0) ⁻¹' Set.Ioi (-1 : ℝ)) :=
    hθ0.isOpen_inter_preimage isOpen_torusThickOpenDom isOpen_Ioi
  have h2 : IsOpen (torusThickOpenDom ∩ (fun z : Euc4 => (torusThickInvPhi z) 0) ⁻¹' Set.Ioi (-1 : ℝ)) :=
    hφ0.isOpen_inter_preimage isOpen_torusThickOpenDom isOpen_Ioi
  convert h1.inter h2 using 1
  ext z; simp [tube4dChordDom]; tauto

def tube4dChordQ (z : Euc4) : Euc 2 :=
  WithLp.toLp 2 ![chordInv (torusThickInvTheta z), chordInv (torusThickInvPhi z)]

def tube4dChordInv (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 (tube4dChordQ z, torusThickInvV z)

lemma tube4d_torusThickInv_unit {z : Euc4} (hz : z ∈ torusThickOpenDom) :
    ‖torusThickInvTheta z‖ = 1 ∧ ‖torusThickInvPhi z‖ = 1 := by
  have h1 : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1]
  have h2 : 0 < ‖(euc4ToEuc2Prod z).2‖ := by linarith [hz.2.2.1]
  constructor
  · unfold torusThickInvTheta
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h1, inv_mul_cancel₀ h1.ne']
  · unfold torusThickInvPhi
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h2, inv_mul_cancel₀ h2.ne']

lemma tube4d_torusChordMap_mem_chordDom {q v : Euc 2} (hq : ‖q‖ < 2) (hv : ‖v‖ < 2) :
    torusChordMap (euc2ProdToEuc4 (q, v)) ∈ tube4dChordDom := by
  have hq0 : |q 0| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 0).trans_lt hq
  have hq1 : |q 1| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 1).trans_lt hq
  have hv0 : |v 0| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans_lt hv
  have hv1 : |v 1| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans_lt hv
  obtain ⟨k1, k2, _, hmem⟩ := torusThickInv_leftInverse_open
    (norm_chordS1 hq0.le) (norm_chordS1 hq1.le) hv0 hv1
  have hq0sq : q 0 ^ 2 < 4 := by rw [← sq_abs]; nlinarith only [hq0, abs_nonneg (q 0)]
  have hq1sq : q 1 ^ 2 < 4 := by rw [← sq_abs]; nlinarith only [hq1, abs_nonneg (q 1)]
  refine ⟨by simpa [torusChordMap, euc4ToEuc2Prod_euc2ProdToEuc4] using hmem, ?_, ?_⟩
  · change -1 < (torusThickInvTheta (torusChordMap (euc2ProdToEuc4 (q, v)))) 0
    unfold torusChordMap; rw [euc4ToEuc2Prod_euc2ProdToEuc4, k1]; simp [chordS1]; linarith
  · change -1 < (torusThickInvPhi (torusChordMap (euc2ProdToEuc4 (q, v)))) 0
    unfold torusChordMap; rw [euc4ToEuc2Prod_euc2ProdToEuc4, k2]; simp [chordS1]; linarith

lemma tube4d_chordInv_chordMap {q v : Euc 2} (hq : ‖q‖ < 2) (hv : ‖v‖ < 2) :
    tube4dChordInv (torusChordMap (euc2ProdToEuc4 (q, v))) = euc2ProdToEuc4 (q, v) := by
  have hq0 : |q 0| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 0).trans_lt hq
  have hq1 : |q 1| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 1).trans_lt hq
  have hv0 : |v 0| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans_lt hv
  have hv1 : |v 1| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans_lt hv
  obtain ⟨k1, k2, k3, _⟩ := torusThickInv_leftInverse_open
    (norm_chordS1 hq0.le) (norm_chordS1 hq1.le) hv0 hv1
  unfold tube4dChordInv tube4dChordQ torusChordMap
  rw [euc4ToEuc2Prod_euc2ProdToEuc4, k1, k2, k3, chordInv_chordS1 hq0, chordInv_chordS1 hq1]
  apply congrArg euc2ProdToEuc4
  refine Prod.ext ?_ rfl
  ext i; fin_cases i <;> simp

lemma tube4d_chordMap_chordInv {z : Euc4} (hz : z ∈ tube4dChordDom) :
    torusChordMap (tube4dChordInv z) = z := by
  obtain ⟨hθ, hφ⟩ := tube4d_torusThickInv_unit hz.1
  unfold torusChordMap tube4dChordInv tube4dChordQ
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [chordS1_chordInv hθ hz.2.1, chordS1_chordInv hφ hz.2.2]
  exact torusThickMap_rightInverse hz.1

lemma tube4d_norm_sq_chordQ {z : Euc4} (hz : z ∈ tube4dChordDom) :
    ‖tube4dChordQ z‖ ^ 2 =
      ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi z - torusBaseE0‖ ^ 2 := by
  obtain ⟨hθ, hφ⟩ := tube4d_torusThickInv_unit hz.1
  have h1 : ∀ u : Euc 2, ‖u‖ = 1 → -1 < u 0 → chordInv u ^ 2 = ‖u - torusBaseE0‖ ^ 2 := by
    intro u hu hu0
    have hsq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
      have h := (EuclideanSpace.norm_sq_eq u).symm
      rw [Fin.sum_univ_two, hu] at h
      simpa [Real.norm_eq_abs, sq_abs] using h
    have hpos : 0 < (1 + u 0) / 2 := by linarith
    have hc : chordInv u ^ 2 = 2 * (1 - u 0) := by
      unfold chordInv; rw [div_pow, Real.sq_sqrt hpos.le]
      have hfac : u 1 ^ 2 = (1 - u 0) * (1 + u 0) := by nlinarith only [hsq]
      rw [hfac]; field_simp [show (1 : ℝ) + u 0 ≠ 0 by linarith]
    exact hc.trans (tube4d_unit_euc2_dist_sq hu).symm
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [tube4dChordQ, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  rw [h1 _ hθ hz.2.1, h1 _ hφ hz.2.2]

lemma tube4d_mem_chordDom_of_dist_sq_lt {z : Euc4} (hz : z ∈ torusThickOpenDom)
    (hlt : ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi z - torusBaseE0‖ ^ 2 < 4) :
    z ∈ tube4dChordDom := by
  obtain ⟨hθ, hφ⟩ := tube4d_torusThickInv_unit hz
  have h1 := tube4d_unit_euc2_dist_sq hθ
  have h2 := tube4d_unit_euc2_dist_sq hφ
  refine ⟨hz, ?_, ?_⟩ <;>
    nlinarith only [h1, h2, hlt, sq_nonneg ‖torusThickInvTheta z - torusBaseE0‖,
      sq_nonneg ‖torusThickInvPhi z - torusBaseE0‖]

lemma tube4d_contDiffOn_torusChordMap :
    ContDiffOn ℝ ∞ torusChordMap {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ < 2 ∧ ‖(euc4ToEuc2Prod w).2‖ < 2} := by
  let S := {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ < 2 ∧ ‖(euc4ToEuc2Prod w).2‖ < 2}
  have hq0 : ContDiffOn ℝ ∞ (fun w : Euc4 => (euc4ToEuc2Prod w).1 0) S :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp euc4FstCLM.contDiff).contDiffOn
  have hq1 : ContDiffOn ℝ ∞ (fun w : Euc4 => (euc4ToEuc2Prod w).1 1) S :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp euc4FstCLM.contDiff).contDiffOn
  have hv0 : ContDiffOn ℝ ∞ (fun w : Euc4 => (euc4ToEuc2Prod w).2 0) S :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp euc4SndCLM.contDiff).contDiffOn
  have hv1 : ContDiffOn ℝ ∞ (fun w : Euc4 => (euc4ToEuc2Prod w).2 1) S :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp euc4SndCLM.contDiff).contDiffOn
  have hc0 : ContDiffOn ℝ ∞ (fun w : Euc4 => chordS1 ((euc4ToEuc2Prod w).1 0)) S :=
    contDiffOn_chordS1.comp hq0 fun w hw => abs_lt.mp
      ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod w).1 0).trans_lt hw.1)
  have hc1 : ContDiffOn ℝ ∞ (fun w : Euc4 => chordS1 ((euc4ToEuc2Prod w).1 1)) S :=
    contDiffOn_chordS1.comp hq1 fun w hw => abs_lt.mp
      ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod w).1 1).trans_lt hw.1)
  unfold torusChordMap torusThickMap
  exact euc2ProdToEuc4CLM.contDiff.comp_contDiffOn
    (((contDiffOn_const.add (contDiffOn_const.mul hv0)).smul hc0).prodMk
      ((contDiffOn_const.add (contDiffOn_const.mul hv1)).smul hc1))

lemma tube4d_contDiffOn_chordInv : ContDiffOn ℝ ∞ tube4dChordInv tube4dChordDom := by
  have hinv := contDiffOn_torusThickInv.mono (inter_subset_left : tube4dChordDom ⊆ torusThickOpenDom)
  have hθ : ContDiffOn ℝ ∞ torusThickInvTheta tube4dChordDom := contDiff_fst.comp_contDiffOn hinv
  have hφ : ContDiffOn ℝ ∞ torusThickInvPhi tube4dChordDom :=
    (contDiff_fst.comp contDiff_snd).comp_contDiffOn hinv
  have hv : ContDiffOn ℝ ∞ torusThickInvV tube4dChordDom :=
    (contDiff_snd.comp contDiff_snd).comp_contDiffOn hinv
  have hq : ContDiffOn ℝ ∞ tube4dChordQ tube4dChordDom := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun i => ?_)
    fin_cases i
    · exact contDiffOn_chordInv.comp hθ fun z hz => hz.2.1
    · exact contDiffOn_chordInv.comp hφ fun z hz => hz.2.2
  exact euc2ProdToEuc4CLM.contDiff.comp_contDiffOn (hq.prodMk hv)

lemma tube4d_bijective_fderiv_torusChordMap {w : Euc4}
    (hq : ‖(euc4ToEuc2Prod w).1‖ < 2) (hv : ‖(euc4ToEuc2Prod w).2‖ < 2) :
    Function.Bijective (fderiv ℝ torusChordMap w) := by
  let S : Set Euc4 := {u : Euc4 | ‖(euc4ToEuc2Prod u).1‖ < 2 ∧ ‖(euc4ToEuc2Prod u).2‖ < 2}
  have hS : IsOpen S :=
    (isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
      (isOpen_lt euc4SndCLM.continuous.norm continuous_const)
  have hmem : torusChordMap w ∈ tube4dChordDom := by
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod w]; exact tube4d_torusChordMap_mem_chordDom hq hv
  have hev : (tube4dChordInv ∘ torusChordMap) =ᶠ[𝓝 w] id := by
    filter_upwards [hS.mem_nhds ⟨hq, hv⟩] with u hu
    simp only [Function.comp_apply, id_eq]
    conv_lhs => rw [← euc2ProdToEuc4_euc4ToEuc2Prod u]
    exact (tube4d_chordInv_chordMap hu.1 hu.2).trans (euc2ProdToEuc4_euc4ToEuc2Prod u)
  have hcomp : (fderiv ℝ tube4dChordInv (torusChordMap w)).comp (fderiv ℝ torusChordMap w) =
      ContinuousLinearMap.id ℝ Euc4 := by
    rw [← fderiv_comp w
      ((tube4d_contDiffOn_chordInv.contDiffAt (isOpen_tube4dChordDom.mem_nhds hmem)).differentiableAt (by simp))
      ((tube4d_contDiffOn_torusChordMap.contDiffAt (hS.mem_nhds ⟨hq, hv⟩)).differentiableAt (by simp)),
      hev.fderiv_eq, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ torusChordMap w) := fun a b hab => by
    have h := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hcomp
    have h' := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hcomp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h h'
    rw [← h, ← h', hab]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

lemma tube4d_bijective_fderiv_chordInv {z : Euc4} (hz : z ∈ tube4dChordDom)
    (hq : ‖tube4dChordQ z‖ < 2) (hv : ‖torusThickInvV z‖ < 2) :
    Function.Bijective (fderiv ℝ tube4dChordInv z) := by
  let S : Set Euc4 := {u : Euc4 | ‖(euc4ToEuc2Prod u).1‖ < 2 ∧ ‖(euc4ToEuc2Prod u).2‖ < 2}
  have hS : IsOpen S :=
    (isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
      (isOpen_lt euc4SndCLM.continuous.norm continuous_const)
  have hmem : tube4dChordInv z ∈ S := by
    dsimp only [S, tube4dChordInv]; rw [mem_ofPred_eq, euc4ToEuc2Prod_euc2ProdToEuc4]; exact ⟨hq, hv⟩
  have hev : (torusChordMap ∘ tube4dChordInv) =ᶠ[𝓝 z] id := by
    filter_upwards [isOpen_tube4dChordDom.mem_nhds hz] with u hu
    exact tube4d_chordMap_chordInv hu
  have hcomp : (fderiv ℝ torusChordMap (tube4dChordInv z)).comp (fderiv ℝ tube4dChordInv z) =
      ContinuousLinearMap.id ℝ Euc4 := by
    rw [← fderiv_comp z
      ((tube4d_contDiffOn_torusChordMap.contDiffAt (hS.mem_nhds hmem)).differentiableAt (by simp))
      ((tube4d_contDiffOn_chordInv.contDiffAt (isOpen_tube4dChordDom.mem_nhds hz)).differentiableAt (by simp)),
      hev.fderiv_eq, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ tube4dChordInv z) := fun a b hab => by
    have h := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hcomp
    have h' := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hcomp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h h'
    rw [← h, ← h', hab]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- For ANY `c > 0`, the lifted parallel torus away from `(e₀, e₀)` (`‖θ - e₀‖² + ‖φ - e₀‖² ≥ c²`)
is disjoint from ALL Whitney cores (including its own `whitney l`!). -/
lemma tube4d_parTorus_far_disjoint_all_whitney
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v4 η P) (hLift : SwarmCliffordModelLiftEq Qv)
    (l m : Qv.Q.S.κ) (sgnV1 : Bool) {α ρ c : ℝ}
    (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) (hc : 0 < c) :
    let T := swarmLiftParTorus Qv hLift l sgnV1 hα hρ0 hρ
    Disjoint
      (T.torusMap '' (swarmFullThickTorus4D ∩
        {z : Euc4 | c ^ 2 ≤ ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 +
          ‖torusThickInvPhi z - torusBaseE0‖ ^ 2}))
      (Set.range (Qv.Q.S.whitney m).core) := by
  intro T
  by_cases hml : m = l
  · subst hml
    rw [Set.disjoint_left]
    rintro _ ⟨z, ⟨hzFull, hzc⟩, rfl⟩ hyW
    have hyBP := T.subset_body_union_puncture ⟨z, hzFull, rfl⟩
    rcases Qv.body_own_whitney_model m ⟨hyW, hyBP⟩ with ⟨w, ⟨hwQ, hw4⟩, hEq⟩
    have hz4 : swarmParTorusMap sgnV1 α ρ z ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (swarmParTorusMap_mem_ball2 sgnV1 hα hρ0 hρ hzFull))
    have hzw : w = swarmParTorusMap sgnV1 α ρ z :=
      (Qv.Q.cornerChart m).chart.scaledEmbed_injOn (Qv.Q.cornerChart m).scale_four.le hw4 hz4 hEq
    rcases hzFull with ⟨θ, φ, v, hθ, hφ, hv, rfl⟩
    obtain ⟨hθe, hφe⟩ := (swarmParTorusMap_mem_whitneyQuarter_iff sgnV1 hα hρ0 hρ hθ hφ hv).mp (hzw ▸ hwQ)
    obtain ⟨k1, k2, _⟩ := torusThickInv_leftInverse hθ hφ hv
    rw [mem_ofPred_eq, k1, k2, hθe, hφe, sub_self, norm_zero] at hzc
    nlinarith only [hc, hzc]
  · exact (T.disjoint_foreign_whitney m hml).mono_left (Set.image_mono Set.inter_subset_left)

end ChordAndFlip

/-! ## Section 3: Radial + Normal-Rotation Collar Scaling (`tube4dRadRot4D`) -/

section RadialScale

/-- Planar rotation as a `C^∞` map of `(t, v)`. -/
private lemma contDiff_rotAngle2D_pair :
    ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => rotAngle2D p.1 p.2) := by
  unfold rotAngle2D
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  have ht := contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := Euc 2)
  have hv0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd
  have hv1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd
  fin_cases i
  · exact ((Real.contDiff_cos.comp ht).mul hv0).sub ((Real.contDiff_sin.comp ht).mul hv1)
  · exact ((Real.contDiff_sin.comp ht).mul hv0).add ((Real.contDiff_cos.comp ht).mul hv1)

private lemma rotAngle2D_neg_cancel (t : ℝ) (v : Euc 2) :
    rotAngle2D (-t) (rotAngle2D t v) = v := by
  have hcs := Real.cos_sq_add_sin_sq t
  ext i; fin_cases i <;>
    (simp only [rotAngle2D, Real.cos_neg, Real.sin_neg, Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith only [hcs])

private lemma rotAngle2D_inj (t : ℝ) : Function.Injective (rotAngle2D t) := fun a b h => by
  have := congrArg (rotAngle2D (-t)) h
  rwa [rotAngle2D_neg_cancel, rotAngle2D_neg_cancel] at this

private lemma rotAngle2D_clm_apply (t : ℝ) (v : Euc 2) :
    rotAngle2D t v = (WithLp.toLp 2 ![Real.cos t * v 0 - Real.sin t * v 1,
      Real.sin t * v 0 + Real.cos t * v 1] : Euc 2) := rfl

private lemma rotAngle2D_add (t : ℝ) (a b : Euc 2) :
    rotAngle2D t (a + b) = rotAngle2D t a + rotAngle2D t b := by
  ext i; fin_cases i <;> simp [rotAngle2D] <;> ring

private lemma rotAngle2D_smul (t c : ℝ) (a : Euc 2) :
    rotAngle2D t (c • a) = c • rotAngle2D t a := by
  ext i; fin_cases i <;> simp [rotAngle2D] <;> ring

/-- Combined radial scaling and normal-fiber rotation:
`(q, v) ↦ ((f ‖q‖ / ‖q‖) • q, g ‖q‖ • rotAngle2D (θ ‖q‖) v)`. -/
def tube4dRadRot4D (f g θ : ℝ → ℝ) (z : Euc4) : Euc4 :=
  let q := (euc4ToEuc2Prod z).1
  let v := (euc4ToEuc2Prod z).2
  euc2ProdToEuc4 ((f ‖q‖ * ‖q‖⁻¹) • q, g ‖q‖ • rotAngle2D (θ ‖q‖) v)

lemma contDiffOn_tube4dRadRot4D {f g θ : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hθ : ContDiff ℝ ∞ θ) :
    ContDiffOn ℝ ∞ (tube4dRadRot4D f g θ) {z : Euc4 | (euc4ToEuc2Prod z).1 ≠ 0} := by
  let U : Set Euc4 := {z : Euc4 | (euc4ToEuc2Prod z).1 ≠ 0}
  have hq : ContDiffOn ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).1) U := euc4FstCLM.contDiff.contDiffOn
  have hv : ContDiffOn ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).2) U := euc4SndCLM.contDiff.contDiffOn
  have hn : ContDiffOn ℝ ∞ (fun z : Euc4 => ‖(euc4ToEuc2Prod z).1‖) U := hq.norm ℝ fun _ hz => hz
  have hni : ContDiffOn ℝ ∞ (fun z : Euc4 => ‖(euc4ToEuc2Prod z).1‖⁻¹) U :=
    hn.inv fun _ hz => norm_ne_zero_iff.mpr hz
  have hrot : ContDiffOn ℝ ∞ (fun z : Euc4 => rotAngle2D (θ ‖(euc4ToEuc2Prod z).1‖) (euc4ToEuc2Prod z).2) U :=
    contDiff_rotAngle2D_pair.comp_contDiffOn ((hθ.comp_contDiffOn hn).prodMk hv)
  exact euc2ProdToEuc4CLM.contDiff.comp_contDiffOn
    ((((hf.comp_contDiffOn hn).mul hni).smul hq).prodMk ((hg.comp_contDiffOn hn).smul hrot))

/-- Fast block-triangular `fderiv` bijectivity via explicit directional derivatives (`HasDerivAt`). -/
lemma tube4dRadRot4D_bijective_fderiv {f g θ : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hθ : ContDiff ℝ ∞ θ) {z : Euc4}
    (hq_ne : (euc4ToEuc2Prod z).1 ≠ 0)
    (hf_ne : f ‖(euc4ToEuc2Prod z).1‖ ≠ 0)
    (hdf_ne : deriv f ‖(euc4ToEuc2Prod z).1‖ ≠ 0)
    (hg_ne : g ‖(euc4ToEuc2Prod z).1‖ ≠ 0) :
    Function.Bijective (fderiv ℝ (tube4dRadRot4D f g θ) z) := by
  let U : Set Euc4 := {w : Euc4 | (euc4ToEuc2Prod w).1 ≠ 0}
  have hU : IsOpen U := isOpen_ne.preimage euc4FstCLM.continuous
  have hdiff : DifferentiableAt ℝ (tube4dRadRot4D f g θ) z :=
    ((contDiffOn_tube4dRadRot4D hf hg hθ).contDiffAt (hU.mem_nhds hq_ne)).differentiableAt (by simp)
  set q := (euc4ToEuc2Prod z).1
  set v := (euc4ToEuc2Prod z).2
  set s := ‖q‖
  have hs_pos : 0 < s := norm_pos_iff.mpr hq_ne
  let L := fderiv ℝ (tube4dRadRot4D f g θ) z
  -- Helper: compute `L d` via `deriv (fun t => F (z + t • d)) 0`
  have hdir : ∀ d : Euc4, HasDerivAt (fun t : ℝ => tube4dRadRot4D f g θ (z + t • d)) (L d) 0 := by
    intro d
    have hline : HasDerivAt (fun t : ℝ => z + t • d) d 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) z).add ((hasDerivAt_id (0 : ℝ)).smul_const d)
    simpa [L, zero_smul, add_zero] using hdiff.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro d hd
    set dq := (euc4ToEuc2Prod d).1
    set dv := (euc4ToEuc2Prod d).2
    have hfst_hd : HasDerivAt (fun t : ℝ => (euc4ToEuc2Prod (tube4dRadRot4D f g θ (z + t • d))).1) 0 0 := by
      have h := euc4FstCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hdir d)
      rwa [hd, map_zero] at h
    have hq_line : ∀ t : ℝ, (euc4ToEuc2Prod (z + t • d)).1 = q + t • dq := fun t => by
      change euc4FstCLM (z + t • d) = _; rw [map_add, map_smul]; rfl
    have hv_line : ∀ t : ℝ, (euc4ToEuc2Prod (z + t • d)).2 = v + t • dv := fun t => by
      change euc4SndCLM (z + t • d) = _; rw [map_add, map_smul]; rfl
    -- Derivative of `t ↦ ‖q + t • dq‖` at `0` is `⟪q, dq⟫ / s`
    have hnsq : HasDerivAt (fun t : ℝ => ‖q + t • dq‖ ^ 2) (2 * inner ℝ q dq) 0 := by
      have heq : (fun t : ℝ => ‖q + t • dq‖ ^ 2) =
          fun t => s ^ 2 + 2 * inner ℝ q dq * t + ‖dq‖ ^ 2 * t ^ 2 := by
        funext t; rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow,
          Real.norm_eq_abs, sq_abs]; ring
      rw [heq]
      have h1 := ((hasDerivAt_const (0 : ℝ) (s ^ 2)).add
        ((hasDerivAt_id (0 : ℝ)).const_mul (2 * inner ℝ q dq))).add
        (((hasDerivAt_pow 2 (0 : ℝ)).const_mul (‖dq‖ ^ 2)))
      simpa using h1
    have hnorm_hd : HasDerivAt (fun t : ℝ => ‖q + t • dq‖) (inner ℝ q dq * s⁻¹) 0 := by
      have hsq_eq : (fun t : ℝ => ‖q + t • dq‖) = fun t => Real.sqrt (‖q + t • dq‖ ^ 2) := by
        funext t; exact (Real.sqrt_sq (norm_nonneg _)).symm
      rw [hsq_eq]
      have h0 : ‖q + (0 : ℝ) • dq‖ ^ 2 = s ^ 2 := by simp [s]
      have hc := (Real.hasDerivAt_sqrt (by rw [h0]; positivity)).comp (0 : ℝ) hnsq
      convert hc using 1
      rw [h0, Real.sqrt_sq hs_pos.le]; field_simp [hs_pos.ne']
    have hf_t : HasDerivAt (fun t : ℝ => f ‖q + t • dq‖) (deriv f s * (inner ℝ q dq * s⁻¹)) 0 := by
      have h0 : ‖q + (0 : ℝ) • dq‖ = s := by simp [s]
      exact ((hf.differentiable (by simp) _).hasDerivAt.comp_of_eq (0 : ℝ) hnorm_hd h0)
    have hni_t : HasDerivAt (fun t : ℝ => ‖q + t • dq‖⁻¹) (-(s ^ 2)⁻¹ * (inner ℝ q dq * s⁻¹)) 0 := by
      have h0 : ‖q + (0 : ℝ) • dq‖ = s := by simp [s]
      have hinv := hasDerivAt_inv (x := s) hs_pos.ne'
      rw [← h0] at hinv; exact hinv.comp (0 : ℝ) hnorm_hd
    have hlin_q : HasDerivAt (fun t : ℝ => q + t • dq) dq 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) q).add ((hasDerivAt_id (0 : ℝ)).smul_const dq)
    have hfst_eq : (fun t : ℝ => (euc4ToEuc2Prod (tube4dRadRot4D f g θ (z + t • d))).1) =
        fun t => (f ‖q + t • dq‖ * ‖q + t • dq‖⁻¹) • (q + t • dq) := by
      funext t; unfold tube4dRadRot4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hq_line]
    have hfst_hd2 := (hf_t.mul hni_t).smul hlin_q
    rw [hfst_eq] at hfst_hd
    have hvec : ((deriv f s * (inner ℝ q dq * s⁻¹) * s⁻¹ +
          f s * (-(s ^ 2)⁻¹ * (inner ℝ q dq * s⁻¹))) • q +
          (f s * s⁻¹) • dq) = 0 := by
      have h := hfst_hd2.unique hfst_hd
      simpa [s] using h
    have hin : inner ℝ q ((deriv f s * (inner ℝ q dq * s⁻¹) * s⁻¹ +
          f s * (-(s ^ 2)⁻¹ * (inner ℝ q dq * s⁻¹))) • q + (f s * s⁻¹) • dq) = 0 := by
      rw [hvec, inner_zero_right]
    rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq] at hin
    have hsimp : (deriv f s * (inner ℝ q dq * s⁻¹) * s⁻¹ +
          f s * (-(s ^ 2)⁻¹ * (inner ℝ q dq * s⁻¹))) * s ^ 2 + f s * s⁻¹ * inner ℝ q dq =
        deriv f s * inner ℝ q dq := by
      field_simp [hs_pos.ne']; ring
    have hα0 : inner ℝ q dq = 0 := by
      have hmul : deriv f s * inner ℝ q dq = 0 := by linarith only [hin, hsimp]
      exact (mul_eq_zero.mp hmul).resolve_left hdf_ne
    rw [hα0, zero_mul, mul_zero, mul_zero, add_zero, zero_smul, zero_add] at hvec
    have hdq0 : dq = 0 := (smul_eq_zero.mp hvec).resolve_left (mul_ne_zero hf_ne (inv_ne_zero hs_pos.ne'))
    -- Now `dq = 0`, so `t ↦ (z + t • d).1 = q` is CONSTANT!
    have hsnd_hd : HasDerivAt (fun t : ℝ => (euc4ToEuc2Prod (tube4dRadRot4D f g θ (z + t • d))).2) 0 0 := by
      have h := euc4SndCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hdir d)
      rwa [hd, map_zero] at h
    have hsnd_eq : (fun t : ℝ => (euc4ToEuc2Prod (tube4dRadRot4D f g θ (z + t • d))).2) =
        fun t => g s • rotAngle2D (θ s) v + t • (g s • rotAngle2D (θ s) dv) := by
      funext t; unfold tube4dRadRot4D
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, hq_line, hv_line, hdq0, smul_zero, add_zero,
        rotAngle2D_add, rotAngle2D_smul, smul_add, smul_comm]
    rw [hsnd_eq] at hsnd_hd
    have hsnd_hd2 : HasDerivAt (fun t : ℝ => g s • rotAngle2D (θ s) v + t • (g s • rotAngle2D (θ s) dv))
        (g s • rotAngle2D (θ s) dv) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) _).add ((hasDerivAt_id (0 : ℝ)).smul_const _)
    have hdv_rot : g s • rotAngle2D (θ s) dv = 0 := hsnd_hd2.unique hsnd_hd
    have hrot0 : rotAngle2D (θ s) dv = 0 := (smul_eq_zero.mp hdv_rot).resolve_left hg_ne
    have hdv0 : dv = 0 := rotAngle2D_inj (θ s) (by rw [hrot0]; ext i; fin_cases i <;> simp [rotAngle2D])
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod d]
    change euc2ProdToEuc4 (dq, dv) = 0
    rw [hdq0, hdv0]; ext i; fin_cases i <;> simp [euc2ProdToEuc4]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

lemma tube4dRadRot4D_injOn {f g θ : ℝ → ℝ} {S : Set ℝ}
    (hf_pos : ∀ s ∈ S, 0 < f s) (hf_inj : Set.InjOn f S) (hg_ne : ∀ s ∈ S, g s ≠ 0) :
    Set.InjOn (tube4dRadRot4D f g θ) {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ∈ S ∧ (euc4ToEuc2Prod z).1 ≠ 0} := by
  rintro z₁ ⟨hs₁, hq₁⟩ z₂ ⟨hs₂, hq₂⟩ hEq
  have hf1 : (f ‖(euc4ToEuc2Prod z₁).1‖ * ‖(euc4ToEuc2Prod z₁).1‖⁻¹) • (euc4ToEuc2Prod z₁).1 =
      (f ‖(euc4ToEuc2Prod z₂).1‖ * ‖(euc4ToEuc2Prod z₂).1‖⁻¹) • (euc4ToEuc2Prod z₂).1 := by
    have h := congrArg (fun w => (euc4ToEuc2Prod w).1) hEq
    simpa [tube4dRadRot4D, euc4ToEuc2Prod_euc2ProdToEuc4] using h
  have hgn1 : ‖(f ‖(euc4ToEuc2Prod z₁).1‖ * ‖(euc4ToEuc2Prod z₁).1‖⁻¹) • (euc4ToEuc2Prod z₁).1‖ =
      f ‖(euc4ToEuc2Prod z₁).1‖ := by
    have hp := norm_pos_iff.mpr hq₁
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos (hf_pos _ hs₁) (inv_pos.mpr hp)),
      mul_assoc, inv_mul_cancel₀ hp.ne', mul_one]
  have hgn2 : ‖(f ‖(euc4ToEuc2Prod z₂).1‖ * ‖(euc4ToEuc2Prod z₂).1‖⁻¹) • (euc4ToEuc2Prod z₂).1‖ =
      f ‖(euc4ToEuc2Prod z₂).1‖ := by
    have hp := norm_pos_iff.mpr hq₂
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos (hf_pos _ hs₂) (inv_pos.mpr hp)),
      mul_assoc, inv_mul_cancel₀ hp.ne', mul_one]
  have hn_eq : ‖(euc4ToEuc2Prod z₁).1‖ = ‖(euc4ToEuc2Prod z₂).1‖ :=
    hf_inj hs₁ hs₂ (by rw [← hgn1, ← hgn2, hf1])
  have hc_ne : f ‖(euc4ToEuc2Prod z₁).1‖ * ‖(euc4ToEuc2Prod z₁).1‖⁻¹ ≠ 0 :=
    mul_ne_zero (hf_pos _ hs₁).ne' (inv_ne_zero (norm_pos_iff.mpr hq₁).ne')
  have hq_eq : (euc4ToEuc2Prod z₁).1 = (euc4ToEuc2Prod z₂).1 := by
    rw [← hn_eq] at hf1; exact smul_right_injective (Euc 2) hc_ne hf1
  have hv1 : g ‖(euc4ToEuc2Prod z₁).1‖ • rotAngle2D (θ ‖(euc4ToEuc2Prod z₁).1‖) (euc4ToEuc2Prod z₁).2 =
      g ‖(euc4ToEuc2Prod z₂).1‖ • rotAngle2D (θ ‖(euc4ToEuc2Prod z₂).1‖) (euc4ToEuc2Prod z₂).2 := by
    have h := congrArg (fun w => (euc4ToEuc2Prod w).2) hEq
    simpa [tube4dRadRot4D, euc4ToEuc2Prod_euc2ProdToEuc4] using h
  rw [← hn_eq] at hv1
  have hv_eq : (euc4ToEuc2Prod z₁).2 = (euc4ToEuc2Prod z₂).2 :=
    rotAngle2D_inj _ (smul_right_injective (Euc 2) (hg_ne _ hs₁) hv1)
  rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂]
  exact congrArg euc2ProdToEuc4 (Prod.ext hq_eq hv_eq)

/-- Smooth monotone transition `0` on `s ≤ 3/8 + 1/1024` to `1` on `s ≥ 7/16 - 1/1024`. -/
private def tube4dBetaMu (s : ℝ) : ℝ :=
  Real.smoothTransition ((s - (3 / 8 + 1 / 1024 : ℝ)) / ((7 / 16 - 1 / 1024 : ℝ) - (3 / 8 + 1 / 1024 : ℝ)))

private lemma contDiff_tube4dBetaMu : ContDiff ℝ ∞ tube4dBetaMu :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

private lemma tube4dBetaMu_zero {s : ℝ} (hs : s ≤ 3 / 8 + 1 / 1024) : tube4dBetaMu s = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))

private lemma tube4dBetaMu_one {s : ℝ} (hs : 7 / 16 - 1 / 1024 ≤ s) : tube4dBetaMu s = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by norm_num : (0 : ℝ) < _)]; linarith)

private lemma tube4dBetaMu_bounds (s : ℝ) : 0 ≤ tube4dBetaMu s ∧ tube4dBetaMu s ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private lemma deriv_tube4dBetaMu_nonneg (s : ℝ) : 0 ≤ deriv tube4dBetaMu s :=
  (fun _ _ hab => Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (by linarith) (by norm_num)) : Monotone tube4dBetaMu).deriv_nonneg

/-- Radial chord ramp `μ_r(s)`: equals `r * (4s - 1/2)` near `3/8` and `s` on `s ≥ 7/16 - 1/1024`. -/
def tube4dMu (r s : ℝ) : ℝ :=
  (1 - tube4dBetaMu s) * (r * (4 * s - 1 / 2)) + tube4dBetaMu s * s

private lemma contDiff_tube4dMu (r : ℝ) : ContDiff ℝ ∞ (tube4dMu r) :=
  ((contDiff_const.sub contDiff_tube4dBetaMu).mul
    (contDiff_const.mul ((contDiff_const.mul contDiff_id).sub contDiff_const))).add
    (contDiff_tube4dBetaMu.mul contDiff_id)

private lemma tube4dMu_eq_lo {r s : ℝ} (hs : s ≤ 3 / 8 + 1 / 1024) :
    tube4dMu r s = r * (4 * s - 1 / 2) := by
  unfold tube4dMu; rw [tube4dBetaMu_zero hs]; ring

private lemma tube4dMu_eq_hi {r s : ℝ} (hs : 7 / 16 - 1 / 1024 ≤ s) :
    tube4dMu r s = s := by
  unfold tube4dMu; rw [tube4dBetaMu_one hs]; ring

private lemma deriv_tube4dMu_pos {r s : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 / 16) (hs : 0 ≤ s) :
    0 < deriv (tube4dMu r) s := by
  have hβ : HasDerivAt tube4dBetaMu (deriv tube4dBetaMu s) s :=
    (contDiff_tube4dBetaMu.differentiable (by simp) s).hasDerivAt
  have hl : HasDerivAt (fun t : ℝ => r * (4 * t - 1 / 2)) (4 * r) s := by
    have h := (((hasDerivAt_id s).const_mul (4 : ℝ)).sub_const (1 / 2 : ℝ)).const_mul r
    simpa [mul_comm, mul_assoc] using h
  have h12 := ((hβ.const_sub 1).mul hl).add (hβ.mul (hasDerivAt_id s))
  have hfeq : (fun t : ℝ => (1 - tube4dBetaMu t) * (r * (4 * t - 1 / 2)) + tube4dBetaMu t * t) =
      tube4dMu r := rfl
  have hd : deriv (tube4dMu r) s =
      (1 - tube4dBetaMu s) * (4 * r) + tube4dBetaMu s +
        deriv tube4dBetaMu s * (s - r * (4 * s - 1 / 2)) := by
    have heq := h12.deriv
    change deriv (tube4dMu r) s = _ at heq
    rw [heq]; simp only [id_eq]; ring
  rw [hd]
  have ⟨hb0, hb1⟩ := tube4dBetaMu_bounds s
  have hdb := deriv_tube4dBetaMu_nonneg s
  have hgap : 0 < s - r * (4 * s - 1 / 2) := by nlinarith only [hr0, hr, hs]
  nlinarith only [hr0, hb0, hb1, hdb, hgap]

private lemma tube4dMu_strictMonoOn {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 / 16) :
    StrictMonoOn (tube4dMu r) (Set.Ici (0 : ℝ)) :=
  strictMonoOn_of_deriv_pos (convex_Ici 0) (contDiff_tube4dMu r).continuous.continuousOn
    fun s hs => deriv_tube4dMu_pos hr0 hr (by rw [interior_Ici] at hs; exact hs.le)

private lemma tube4dMu_bounds {r s : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 / 16) (hs : 1 / 4 ≤ s) :
    r * (4 * s - 1 / 2) ≤ tube4dMu r s ∧ tube4dMu r s ≤ s := by
  have ⟨hb0, hb1⟩ := tube4dBetaMu_bounds s
  have hle : r * (4 * s - 1 / 2) ≤ s := by nlinarith only [hr0, hr, hs]
  unfold tube4dMu; constructor <;> nlinarith only [hb0, hb1, hle]

/-- Normal-rotation angle `θ(s)`: `π` on `s ≤ 3/8 + 1/1024`, `0` on `s ≥ 7/16 - 1/1024`. -/
def tube4dTheta (s : ℝ) : ℝ := Real.pi * (1 - tube4dBetaMu s)

private lemma contDiff_tube4dTheta : ContDiff ℝ ∞ tube4dTheta :=
  contDiff_const.mul (contDiff_const.sub contDiff_tube4dBetaMu)

private lemma tube4dTheta_eq_pi {s : ℝ} (hs : s ≤ 3 / 8 + 1 / 1024) : tube4dTheta s = Real.pi := by
  unfold tube4dTheta; rw [tube4dBetaMu_zero hs]; ring

private lemma tube4dTheta_eq_zero {s : ℝ} (hs : 7 / 16 - 1 / 1024 ≤ s) : tube4dTheta s = 0 := by
  unfold tube4dTheta; rw [tube4dBetaMu_one hs]; ring

/-- Normal-width ramp `λ_{ρ'}(s)`: `ρ'` on `s ≤ 7/16 + 1/1024`, `1` on `s ≥ 1/2 - 1/1024`. -/
def tube4dLambda (ρ' s : ℝ) : ℝ :=
  let β := Real.smoothTransition
    ((s - (7 / 16 + 1 / 1024 : ℝ)) / ((1 / 2 - 1 / 1024 : ℝ) - (7 / 16 + 1 / 1024 : ℝ)))
  (1 - β) * ρ' + β

private lemma contDiff_tube4dLambda (ρ' : ℝ) : ContDiff ℝ ∞ (tube4dLambda ρ') := by
  have hβ : ContDiff ℝ ∞ (fun s : ℝ => Real.smoothTransition
      ((s - (7 / 16 + 1 / 1024 : ℝ)) / ((1 / 2 - 1 / 1024 : ℝ) - (7 / 16 + 1 / 1024 : ℝ)))) :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  exact ((contDiff_const.sub hβ).mul contDiff_const).add hβ

private lemma tube4dLambda_eq_lo {ρ' s : ℝ} (hs : s ≤ 7 / 16 + 1 / 1024) :
    tube4dLambda ρ' s = ρ' := by
  unfold tube4dLambda
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))]
  ring

private lemma tube4dLambda_eq_hi {ρ' s : ℝ} (hs : 1 / 2 - 1 / 1024 ≤ s) :
    tube4dLambda ρ' s = 1 := by
  unfold tube4dLambda
  rw [Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by norm_num : (0 : ℝ) < _)]; linarith)]
  ring

private lemma tube4dLambda_bounds {ρ' s : ℝ} (hρ1 : ρ' ≤ 1) :
    ρ' ≤ tube4dLambda ρ' s ∧ tube4dLambda ρ' s ≤ 1 := by
  unfold tube4dLambda
  have h0 := Real.smoothTransition.nonneg
    ((s - (7 / 16 + 1 / 1024 : ℝ)) / ((1 / 2 - 1 / 1024 : ℝ) - (7 / 16 + 1 / 1024 : ℝ)))
  have h1 := Real.smoothTransition.le_one
    ((s - (7 / 16 + 1 / 1024 : ℝ)) / ((1 / 2 - 1 / 1024 : ℝ) - (7 / 16 + 1 / 1024 : ℝ)))
  constructor <;> nlinarith only [hρ1, h0, h1]

/-- Reversing radial map `q ↦ tgReflX2D b_q (((2 - 4‖q‖) / ‖q‖) • q)`. -/
def tube4dNeckU (b_q : Bool) (q : Euc 2) : Euc 2 :=
  tgReflX2D b_q (((2 - 4 * ‖q‖) * ‖q‖⁻¹) • q)

lemma norm_tube4dNeckU (b_q : Bool) {q : Euc 2} (hq0 : 0 < ‖q‖) (hq_hi : ‖q‖ < 1 / 2) :
    ‖tube4dNeckU b_q q‖ = 2 - 4 * ‖q‖ := by
  unfold tube4dNeckU
  rw [tgReflX2D_norm, norm_smul, Real.norm_eq_abs,
    abs_of_pos (mul_pos (by linarith) (inv_pos.mpr hq0)), mul_assoc, inv_mul_cancel₀ hq0.ne', mul_one]

/-- Exact seam homeomorphism `BoundaryS1 ≃ₜ torusPuncturedBdry` matching `tube4dNeckU b_q`. -/
def tube4dSeamParam (b_q : Bool) : BoundaryS1 ≃ₜ torusPuncturedBdry where
  toFun u :=
    let q : Euc 2 := (1 / 4 : ℝ) • tgReflX2D b_q u.1
    have hq_norm : ‖q‖ = 1 / 4 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), tgReflX2D_norm,
        mem_sphere_zero_iff_norm.mp u.2, mul_one]
    have hq0 : |q 0| ≤ 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 0).trans hq_norm.le).trans (by norm_num)
    have hq1 : |q 1| ≤ 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 1).trans hq_norm.le).trans (by norm_num)
    ⟨(⟨chordS1 (q 0), mem_sphere_zero_iff_norm.mpr (norm_chordS1 hq0)⟩,
      ⟨chordS1 (q 1), mem_sphere_zero_iff_norm.mpr (norm_chordS1 hq1)⟩), by
      change ‖chordS1 (q 0) - torusBaseE0‖ ^ 2 + ‖chordS1 (q 1) - torusBaseE0‖ ^ 2 = 1 / 16
      rw [norm_sq_chordS1_sub_e0 hq0, norm_sq_chordS1_sub_e0 hq1]
      have hsq : q 0 ^ 2 + q 1 ^ 2 = ‖q‖ ^ 2 := by
        have h := (EuclideanSpace.norm_sq_eq q).symm; rw [Fin.sum_univ_two] at h
        simpa [Real.norm_eq_abs, sq_abs] using h
      rw [hsq, hq_norm]; norm_num⟩
  invFun p :=
    let q : Euc 2 := WithLp.toLp 2 ![chordInv p.1.1.1, chordInv p.1.2.1]
    ⟨(4 : ℝ) • tgReflX2D b_q q, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), tgReflX2D_norm]
      have hp : ‖p.1.1.1 - torusBaseE0‖ ^ 2 + ‖p.1.2.1 - torusBaseE0‖ ^ 2 = 1 / 16 := p.2
      have hmem : torusThickMap p.1.1.1 p.1.2.1 0 ∈ torusThickOpenDom :=
        torusThickMap_mem_openDom (mem_sphere_zero_iff_norm.mp p.1.1.2)
          (mem_sphere_zero_iff_norm.mp p.1.2.2) (by simp)
      obtain ⟨k1, k2, _⟩ := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp p.1.1.2)
        (mem_sphere_zero_iff_norm.mp p.1.2.2) (by simp)
      have hcd : torusThickMap p.1.1.1 p.1.2.1 0 ∈ tube4dChordDom :=
        tube4d_mem_chordDom_of_dist_sq_lt hmem (by rw [k1, k2, hp]; norm_num)
      have hqsq := tube4d_norm_sq_chordQ hcd
      have hqeq : tube4dChordQ (torusThickMap p.1.1.1 p.1.2.1 0) = q := by
        unfold tube4dChordQ; rw [k1, k2]
      rw [hqeq, k1, k2, hp] at hqsq
      nlinarith only [hqsq, norm_nonneg q]⟩
  left_inv u := by
    apply Subtype.ext; dsimp only
    let q : Euc 2 := (1 / 4 : ℝ) • tgReflX2D b_q u.1
    have hq_norm : ‖q‖ = 1 / 4 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), tgReflX2D_norm,
        mem_sphere_zero_iff_norm.mp u.2, mul_one]
    have hq0 : |q 0| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 0).trans hq_norm.le).trans_lt (by norm_num)
    have hq1 : |q 1| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 1).trans hq_norm.le).trans_lt (by norm_num)
    have hq_rec : (WithLp.toLp 2 ![chordInv (chordS1 (q 0)), chordInv (chordS1 (q 1))] : Euc 2) = q := by
      rw [chordInv_chordS1 hq0, chordInv_chordS1 hq1]; ext i; fin_cases i <;> simp
    rw [hq_rec]; dsimp only [q]
    rw [map_smul, tgReflX2D_invol, smul_smul]; norm_num
  right_inv p := by
    have hp : ‖p.1.1.1 - torusBaseE0‖ ^ 2 + ‖p.1.2.1 - torusBaseE0‖ ^ 2 = 1 / 16 := p.2
    have hθ := mem_sphere_zero_iff_norm.mp p.1.1.2
    have hφ := mem_sphere_zero_iff_norm.mp p.1.2.2
    have hd1 := tube4d_unit_euc2_dist_sq hθ
    have hd2 := tube4d_unit_euc2_dist_sq hφ
    apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext <;> dsimp only
    · have hθ0 : -1 < p.1.1.1 0 := by nlinarith only [hp, hd1, sq_nonneg ‖p.1.2.1 - torusBaseE0‖]
      have hsimpl : ((1 / 4 : ℝ) • tgReflX2D b_q ((4 : ℝ) • tgReflX2D b_q
          (WithLp.toLp 2 ![chordInv p.1.1.1, chordInv p.1.2.1]))) 0 = chordInv p.1.1.1 := by
        rw [map_smul, tgReflX2D_invol, smul_smul]; norm_num
      rw [hsimpl, chordS1_chordInv hθ hθ0]
    · have hφ0 : -1 < p.1.2.1 0 := by nlinarith only [hp, hd2, sq_nonneg ‖p.1.1.1 - torusBaseE0‖]
      have hsimpl : ((1 / 4 : ℝ) • tgReflX2D b_q ((4 : ℝ) • tgReflX2D b_q
          (WithLp.toLp 2 ![chordInv p.1.1.1, chordInv p.1.2.1]))) 1 = chordInv p.1.2.1 := by
        rw [map_smul, tgReflX2D_invol, smul_smul]; norm_num
      rw [hsimpl, chordS1_chordInv hφ hφ0]
  continuous_toFun := by
    have hq_c : Continuous (fun u : BoundaryS1 => (1 / 4 : ℝ) • tgReflX2D b_q u.1) :=
      ((tgReflX2D b_q).continuous.comp continuous_subtype_val).const_smul (1 / 4 : ℝ)
    have hq_lt : ∀ (u : BoundaryS1) (i : Fin 2), |((1 / 4 : ℝ) • tgReflX2D b_q u.1) i| < 2 := by
      intro u i
      have hn : ‖(1 / 4 : ℝ) • tgReflX2D b_q u.1‖ = 1 / 4 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), tgReflX2D_norm,
          mem_sphere_zero_iff_norm.mp u.2, mul_one]
      exact ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ i).trans hn.le).trans_lt (by norm_num)
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · exact Continuous.subtype_mk (contDiffOn_chordS1.continuousOn.comp_continuous
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hq_c)
        fun u => abs_lt.mp (hq_lt u 0)) _
    · exact Continuous.subtype_mk (contDiffOn_chordS1.continuousOn.comp_continuous
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hq_c)
        fun u => abs_lt.mp (hq_lt u 1)) _
  continuous_invFun := by
    have hθ_c : Continuous (fun p : torusPuncturedBdry => p.1.1.1) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
    have hφ_c : Continuous (fun p : torusPuncturedBdry => p.1.2.1) :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
    have hgt : ∀ p : torusPuncturedBdry, -1 < p.1.1.1 0 ∧ -1 < p.1.2.1 0 := fun p => by
      have hp : ‖p.1.1.1 - torusBaseE0‖ ^ 2 + ‖p.1.2.1 - torusBaseE0‖ ^ 2 = 1 / 16 := p.2
      have h1 := tube4d_unit_euc2_dist_sq (mem_sphere_zero_iff_norm.mp p.1.1.2)
      have h2 := tube4d_unit_euc2_dist_sq (mem_sphere_zero_iff_norm.mp p.1.2.2)
      exact ⟨by nlinarith only [hp, h1, sq_nonneg ‖p.1.2.1 - torusBaseE0‖],
        by nlinarith only [hp, h2, sq_nonneg ‖p.1.1.1 - torusBaseE0‖]⟩
    have hq_c : Continuous (fun p : torusPuncturedBdry =>
        (WithLp.toLp 2 ![chordInv p.1.1.1, chordInv p.1.2.1] : Euc 2)) := by
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact contDiffOn_chordInv.continuousOn.comp_continuous hθ_c fun p => (hgt p).1
      · exact contDiffOn_chordInv.continuousOn.comp_continuous hφ_c fun p => (hgt p).2
    exact Continuous.subtype_mk (((tgReflX2D b_q).continuous.comp hq_c).const_smul (4 : ℝ)) _

end RadialScale

/-! ## Section 4: Master Single-Neck Glued `modelPuncturedTorus4D` Family -/

section MasterGlue

/-- Single-neck glued family matching `F_start` at `‖u‖ = r` and `T_end sgn_out` identically on
`‖θ - e₀‖² + ‖φ - e₀‖² ≥ (1/2 - 1/1024)²` (including `torusBasisAMap` and `torusBasisBMap`),
simultaneously for EVERY normal thinning scale `ρ' ∈ (0, ρ_max]`! -/
structure Tube4DGluedNeckFamily
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (Ψ : Euc4 → M) (F_start : Euc4 → M) (T_end : Bool → Euc4 → M)
    (L R_cap ε_cap r_H : ℝ) where
  b_q : Bool
  sgn_out : Bool
  r : ℝ
  ρ_max : ℝ
  y_min : ℝ
  hr_pos : 0 < r
  hr_lt_rH : r < r_H / 4
  hr_le_16 : r ≤ 1 / 16
  hρ_pos : 0 < ρ_max
  hρ_le_one : ρ_max ≤ 1
  hy_pos : 0 < y_min
  K_neck : Set M
  hK_compact : IsCompact K_neck
  hK_sub_box : K_neck ⊆ Ψ '' {p : Euc4 |
    y_min ≤ ‖(euc4ToEuc2Prod p).1‖ ∧ ‖(euc4ToEuc2Prod p).1‖ ≤ R_cap ∧
    (euc4ToEuc2Prod p).2 0 ∈ Set.Icc (-ε_cap) (L + ε_cap) ∧
    |(euc4ToEuc2Prod p).2 1| ≤ ε_cap}
  seamParam : BoundaryS1 ≃ₜ torusPuncturedBdry
  torusMap : ℝ → Euc4 → M
  torusOpenDom : ℝ → Set Euc4
  htor_open : ∀ {ρ'}, 0 < ρ' → ρ' ≤ ρ_max → IsOpen (torusOpenDom ρ')
  htor_dom : ∀ {ρ'}, 0 < ρ' → ρ' ≤ ρ_max → modelPuncturedTorus4D ⊆ torusOpenDom ρ'
  htor_cd : ∀ {ρ'}, 0 < ρ' → ρ' ≤ ρ_max →
    ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (torusMap ρ') (torusOpenDom ρ')
  htor_bij : ∀ {ρ'}, 0 < ρ' → ρ' ≤ ρ_max → ∀ z ∈ torusOpenDom ρ',
    Function.Bijective (fderiv ℝ (chartAt Euc4 (torusMap ρ' z) ∘ torusMap ρ') z)
  htor_inj : ∀ {ρ'}, 0 < ρ' → ρ' ≤ ρ_max → Set.InjOn (torusMap ρ') modelPuncturedTorus4D
  himg_sub : ∀ {ρ'}, 0 < ρ' → ρ' ≤ ρ_max →
    torusMap ρ' '' modelPuncturedTorus4D ⊆ K_neck ∪ T_end sgn_out '' swarmFullThickTorus4D
  himg_sub_sharp : ∀ {ρ'}, 0 < ρ' → ρ' ≤ ρ_max →
    torusMap ρ' '' modelPuncturedTorus4D ⊆
      K_neck ∪
      T_end sgn_out '' (swarmFullThickTorus4D ∩
        {z : Euc4 | (7 / 16 : ℝ) ^ 2 ≤ ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 +
          ‖torusThickInvPhi z - torusBaseE0‖ ^ 2}) ∪
      T_end sgn_out '' (torusChordMap '' {w : Euc4 |
        r ≤ ‖(euc4ToEuc2Prod w).1‖ ∧ ‖(euc4ToEuc2Prod w).1‖ ≤ 7 / 16 ∧
        ‖(euc4ToEuc2Prod w).2‖ ≤ ρ'})
  himg_sub_punc : ∀ {ρ'}, 0 < ρ' → ρ' ≤ ρ_max →
    torusMap ρ' '' modelPuncturedTorus4D ⊆
      K_neck ∪
      T_end sgn_out '' (swarmFullThickTorus4D ∩
        {z : Euc4 | r ^ 2 ≤ ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 +
          ‖torusThickInvPhi z - torusBaseE0‖ ^ 2})
  hseam_glue : ∀ {ρ'}, 0 < ρ' → ρ' ≤ ρ_max → ∀ p : attachingRegion,
    F_start (euc2ProdToEuc4 (r • p.1.1.1, ρ' • p.1.2.1)) =
      torusMap ρ' (torusThickMap
        (seamParam ⟨p.1.1.1, p.2⟩).1.1.1
        (seamParam ⟨p.1.1.1, p.2⟩).1.2.1
        p.1.2.1)
  houter_collar : ∀ {ρ'}, 0 < ρ' → ρ' ≤ ρ_max → ∀ (q v : Euc 2),
    1 / 4 ≤ ‖q‖ → ‖q‖ < 1 / 4 + 1 / 1024 → ‖v‖ < 1 →
    torusMap ρ' (torusChordMap (euc2ProdToEuc4 (q, v))) =
      F_start (euc2ProdToEuc4 (r • tube4dNeckU b_q q, ρ' • v))
  hstart_local_disj : ∀ {ρ'}, 0 < ρ' → ρ' ≤ ρ_max →
    ∀ z ∈ modelPuncturedTorus4D,
      (z ∈ tube4dChordDom ∧ 1 / 4 < ‖tube4dChordQ z‖ ∧ ‖tube4dChordQ z‖ ≤ 3 / 8) →
      ∀ (u_s w_s : Euc 2), r ≤ ‖u_s‖ → ‖u_s‖ ≤ r_H / 2 → ‖w_s‖ ≤ ρ' →
        torusMap ρ' z ≠ F_start (euc2ProdToEuc4 (u_s, w_s))
  hbasisA_eq : ∀ {ρ'}, 0 < ρ' → ρ' ≤ ρ_max → ∀ p : attachingRegion,
    torusMap ρ' (torusBasisAMap p) = T_end sgn_out (torusBasisAMap p)
  hbasisB_eq : ∀ {ρ'}, 0 < ρ' → ρ' ≤ ρ_max → ∀ p : attachingRegion,
    torusMap ρ' (torusBasisBMap p) = T_end sgn_out (torusBasisBMap p)

private lemma tube4d_basis_dist_gt (p : attachingRegion) :
    (1 / 2 - 1 / 1024 : ℝ) ^ 2 <
      ‖torusThickInvTheta (torusBasisAMap p) - torusBaseE0‖ ^ 2 +
        ‖torusThickInvPhi (torusBasisAMap p) - torusBaseE0‖ ^ 2 ∧
    (1 / 2 - 1 / 1024 : ℝ) ^ 2 <
      ‖torusThickInvTheta (torusBasisBMap p) - torusBaseE0‖ ^ 2 +
        ‖torusThickInvPhi (torusBasisBMap p) - torusBaseE0‖ ^ 2 := by
  have hanti : ∀ t : ℝ, |t| ≤ 1 / 8 → 2 < ‖rotAngle2D t torusAntiE0 - torusBaseE0‖ ^ 2 := by
    intro t ht
    have hcos : 0 < Real.cos t :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.mp ht).1, Real.two_le_pi],
        by linarith [(abs_le.mp ht).2, Real.two_le_pi]⟩
    have hsq := Real.cos_sq_add_sin_sq t
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, rotAngle2D, torusAntiE0, torusBaseE0, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, mul_neg, mul_one, mul_zero, sub_zero, add_zero]
    nlinarith only [hcos, hsq]
  have hw0 : |(1 / 8 : ℝ) * (p.1.2 : Euc 2) 0| ≤ 1 / 8 := by
    rw [abs_mul, abs_of_pos (by norm_num)]
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 0).trans (mem_closedBall_zero_iff.mp p.1.2.2)
    linarith
  have h1 : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0‖ = 1 := by
    rw [norm_rotAngle2D, norm_torusAntiE0]
  have h2 : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusBaseE0‖ = 1 := by
    rw [norm_rotAngle2D, norm_torusBaseE0]
  have h3 : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusAntiE0‖ = 1 := by
    rw [norm_rotAngle2D, norm_torusAntiE0]
  constructor
  · obtain ⟨k1, k2, _⟩ := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp p.2) h1 h2.le
    unfold torusBasisAMap; rw [k1, k2]
    have := hanti _ hw0; nlinarith only [this, sq_nonneg ‖p.1.1.1 - torusBaseE0‖]
  · obtain ⟨k1, k2, _⟩ := torusThickInv_leftInverse h1 (mem_sphere_zero_iff_norm.mp p.2) h3.le
    unfold torusBasisBMap; rw [k1, k2]
    have := hanti _ hw0; nlinarith only [this, sq_nonneg ‖p.1.1.1 - torusBaseE0‖]

private lemma tube4d_modelPunc_bounds {z : Euc4} (hz : z ∈ modelPuncturedTorus4D) :
    z ∈ torusThickOpenDom ∧
    (1 / 16 : ℝ) ≤ ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi z - torusBaseE0‖ ^ 2 ∧
    ‖torusThickInvV z‖ ≤ 1 := by
  rcases hz with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hp, _⟩, rfl⟩
  have hθ := mem_sphere_zero_iff_norm.mp θ.2
  have hφ := mem_sphere_zero_iff_norm.mp φ.2
  have hv := mem_closedBall_zero_iff.mp v.2
  obtain ⟨k1, k2, k3⟩ := torusThickInv_leftInverse hθ hφ hv
  exact ⟨torusThickMap_mem_openDom hθ hφ hv, by rw [k1, k2]; exact hp, by rw [k3]; exact hv⟩

private lemma tube4d_chordMap_mem_full {q v : Euc 2} (hq : ‖q‖ ≤ 2) (hv : ‖v‖ ≤ 1) :
    torusChordMap (euc2ProdToEuc4 (q, v)) ∈ swarmFullThickTorus4D := by
  have hq0 : |q 0| ≤ 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 0).trans hq
  have hq1 : |q 1| ≤ 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 1).trans hq
  exact ⟨chordS1 (q 0), chordS1 (q 1), v, norm_chordS1 hq0, norm_chordS1 hq1, hv, rfl⟩

private lemma tube4d_norm_rad_smul {c : ℝ} {q : Euc 2} (hc : 0 < c) (hq : 0 < ‖q‖) :
    ‖(c * ‖q‖⁻¹) • q‖ = c := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hc (inv_pos.mpr hq)),
    mul_assoc, inv_mul_cancel₀ hq.ne', mul_one]

/-- Small helper: `pre₁` smoothness and `fderiv` bijectivity on `U₁`. -/
private def tube4dPre1 (b_q : Bool) (c : ℝ) (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 (tube4dNeckU b_q (tube4dChordQ z), c • torusThickInvV z)

private def tube4dU1 : Set Euc4 :=
  {z ∈ tube4dChordDom | 1 / 4 - 1 / 1024 < ‖tube4dChordQ z‖ ∧
    ‖tube4dChordQ z‖ < 3 / 8 + 1 / 1024 ∧ ‖torusThickInvV z‖ < 9 / 8}

private lemma isOpen_tube4dU1 : IsOpen tube4dU1 := by
  have hq_c := (euc4FstCLM.contDiff.comp_contDiffOn tube4d_contDiffOn_chordInv).continuousOn.norm
  have hv_c := (euc4SndCLM.contDiff.comp_contDiffOn tube4d_contDiffOn_chordInv).continuousOn.norm
  have ha : IsOpen (tube4dChordDom ∩ (fun z => ‖tube4dChordQ z‖) ⁻¹' Set.Ioi (1 / 4 - 1 / 1024 : ℝ)) :=
    hq_c.isOpen_inter_preimage isOpen_tube4dChordDom isOpen_Ioi
  have hb : IsOpen (tube4dChordDom ∩ (fun z => ‖tube4dChordQ z‖) ⁻¹' Set.Iio (3 / 8 + 1 / 1024 : ℝ)) :=
    hq_c.isOpen_inter_preimage isOpen_tube4dChordDom isOpen_Iio
  have hc : IsOpen (tube4dChordDom ∩ (fun z => ‖torusThickInvV z‖) ⁻¹' Set.Iio (9 / 8 : ℝ)) :=
    hv_c.isOpen_inter_preimage isOpen_tube4dChordDom isOpen_Iio
  convert (ha.inter hb).inter hc using 1
  ext z; simp only [tube4dU1, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio,
    mem_ofPred_eq]; tauto

private lemma tube4dPre1_contDiffOn (b_q : Bool) (c : ℝ) :
    ContDiffOn ℝ ∞ (tube4dPre1 b_q c) tube4dU1 := by
  have hq : ContDiffOn ℝ ∞ tube4dChordQ tube4dU1 :=
    (euc4FstCLM.contDiff.comp_contDiffOn tube4d_contDiffOn_chordInv).mono fun _ hz => hz.1
  have hv : ContDiffOn ℝ ∞ torusThickInvV tube4dU1 :=
    (euc4SndCLM.contDiff.comp_contDiffOn tube4d_contDiffOn_chordInv).mono fun _ hz => hz.1
  have hn : ContDiffOn ℝ ∞ (fun z => ‖tube4dChordQ z‖) tube4dU1 :=
    hq.norm ℝ fun _ hz => norm_ne_zero_iff.mp (by linarith [hz.2.1])
  have hni : ContDiffOn ℝ ∞ (fun z => ‖tube4dChordQ z‖⁻¹) tube4dU1 :=
    hn.inv fun _ hz => (by linarith [hz.2.1] : ‖tube4dChordQ _‖ ≠ 0)
  have h1 : ContDiffOn ℝ ∞ (fun z => tube4dNeckU b_q (tube4dChordQ z)) tube4dU1 :=
    (tgReflX2D b_q).contDiff.comp_contDiffOn
      (((contDiffOn_const.sub (contDiffOn_const.mul hn)).mul hni).smul hq)
  have h2 : ContDiffOn ℝ ∞ (fun z => c • torusThickInvV z) tube4dU1 :=
    (contDiff_id.const_smul c).comp_contDiffOn hv
  exact euc2ProdToEuc4CLM.contDiff.comp_contDiffOn (h1.prodMk h2)

private lemma tube4dPre1_bij (b_q : Bool) {c : ℝ} (hc : c ≠ 0) {z : Euc4} (hz : z ∈ tube4dU1) :
    Function.Bijective (fderiv ℝ (tube4dPre1 b_q c) z) := by
  let J : Euc4 →L[ℝ] Euc4 := tgRefl4D b_q true
  have hJ_invol : ∀ w, J (J w) = w := fun w => by
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod w]; dsimp only [J]
    rw [tgRefl4D_apply, tgRefl4D_apply, tgReflX2D_invol, tgReflY2D_invol]
  have hJ_bij : Function.Bijective J :=
    ⟨Function.LeftInverse.injective hJ_invol, Function.RightInverse.surjective hJ_invol⟩
  let sc : Euc4 → Euc4 := tube4dRadRot4D (fun s => 2 - 4 * s) (fun _ => c) (fun _ => 0)
  have heq : tube4dPre1 b_q c = ⇑J ∘ (sc ∘ tube4dChordInv) := by
    funext w; simp only [Function.comp_apply, tube4dPre1, J, sc, tube4dRadRot4D, tube4dChordInv,
      tube4dNeckU]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, tgRefl4D_apply, rotAngle2D_zero]
    apply congrArg euc2ProdToEuc4
    refine Prod.ext rfl ?_
    ext i; fin_cases i <;> simp [tgReflY2D]
  have hci_fst : (euc4ToEuc2Prod (tube4dChordInv z)).1 = tube4dChordQ z := by
    unfold tube4dChordInv; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hq_ne : (euc4ToEuc2Prod (tube4dChordInv z)).1 ≠ 0 := by
    rw [hci_fst]; exact norm_ne_zero_iff.mp (by linarith [hz.2.1])
  have hdf : deriv (fun s : ℝ => 2 - 4 * s) ‖(euc4ToEuc2Prod (tube4dChordInv z)).1‖ = -4 := by
    have h := ((hasDerivAt_id ‖(euc4ToEuc2Prod (tube4dChordInv z)).1‖).const_mul (4 : ℝ)).const_sub (2 : ℝ)
    simpa using h.deriv
  have hsc_bij := tube4dRadRot4D_bijective_fderiv
    (contDiff_const.sub (contDiff_const.mul contDiff_id)) contDiff_const contDiff_const
    hq_ne (by rw [hci_fst]; linarith [hz.2.2.1]) (by rw [hdf]; norm_num) hc
  have hci_bij := tube4d_bijective_fderiv_chordInv hz.1 (by linarith [hz.2.2.1]) (by linarith [hz.2.2.2])
  have hsc_d : DifferentiableAt ℝ sc (tube4dChordInv z) :=
    ((contDiffOn_tube4dRadRot4D (contDiff_const.sub (contDiff_const.mul contDiff_id))
      contDiff_const contDiff_const).contDiffAt
      ((isOpen_ne.preimage euc4FstCLM.continuous).mem_nhds hq_ne)).differentiableAt (by simp)
  have hci_d : DifferentiableAt ℝ tube4dChordInv z :=
    (tube4d_contDiffOn_chordInv.contDiffAt (isOpen_tube4dChordDom.mem_nhds hz.1)).differentiableAt (by simp)
  rw [heq, fderiv_comp z J.differentiableAt (hsc_d.comp z hci_d), fderiv_comp z hsc_d hci_d, J.fderiv]
  exact hJ_bij.comp (hsc_bij.comp hci_bij)

private def tube4dW2 : Set Euc4 :=
  {z ∈ tube4dChordDom | 3 / 8 - 1 / 1024 < ‖tube4dChordQ z‖ ∧
    ‖tube4dChordQ z‖ < 1 / 2 + 1 / 64 ∧ ‖torusThickInvV z‖ < 9 / 8}

private def tube4dPre2 (r ρ' : ℝ) (z : Euc4) : Euc4 :=
  torusChordMap (tube4dRadRot4D (tube4dMu r) (tube4dLambda ρ') tube4dTheta (tube4dChordInv z))

private lemma isOpen_tube4dW2 : IsOpen tube4dW2 := by
  have hq_c := (euc4FstCLM.contDiff.comp_contDiffOn tube4d_contDiffOn_chordInv).continuousOn.norm
  have hv_c := (euc4SndCLM.contDiff.comp_contDiffOn tube4d_contDiffOn_chordInv).continuousOn.norm
  have ha : IsOpen (tube4dChordDom ∩ (fun z => ‖tube4dChordQ z‖) ⁻¹' Set.Ioi (3 / 8 - 1 / 1024 : ℝ)) :=
    hq_c.isOpen_inter_preimage isOpen_tube4dChordDom isOpen_Ioi
  have hb : IsOpen (tube4dChordDom ∩ (fun z => ‖tube4dChordQ z‖) ⁻¹' Set.Iio (1 / 2 + 1 / 64 : ℝ)) :=
    hq_c.isOpen_inter_preimage isOpen_tube4dChordDom isOpen_Iio
  have hc : IsOpen (tube4dChordDom ∩ (fun z => ‖torusThickInvV z‖) ⁻¹' Set.Iio (9 / 8 : ℝ)) :=
    hv_c.isOpen_inter_preimage isOpen_tube4dChordDom isOpen_Iio
  convert (ha.inter hb).inter hc using 1
  ext z; simp only [tube4dW2, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio,
    mem_ofPred_eq]; tauto

private lemma tube4dPre2_contDiffOn {r ρ' : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 / 16)
    (hρ0 : 0 < ρ') (hρ1 : ρ' ≤ 1) :
    ContDiffOn ℝ ∞ (tube4dPre2 r ρ') tube4dW2 := by
  have hrs : ContDiffOn ℝ ∞
      (fun z => tube4dRadRot4D (tube4dMu r) (tube4dLambda ρ') tube4dTheta (tube4dChordInv z)) tube4dW2 :=
    (contDiffOn_tube4dRadRot4D (contDiff_tube4dMu r) (contDiff_tube4dLambda ρ') contDiff_tube4dTheta).comp
      (tube4d_contDiffOn_chordInv.mono fun _ hz => hz.1)
      fun z hz => by
        rw [mem_ofPred_eq]; unfold tube4dChordInv; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        exact norm_ne_zero_iff.mp (by linarith [hz.2.1])
  refine tube4d_contDiffOn_torusChordMap.comp hrs fun z hz => ?_
  rw [mem_ofPred_eq]; unfold tube4dRadRot4D tube4dChordInv
  rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hq_pos : 0 < ‖tube4dChordQ z‖ := by linarith [hz.2.1]
  have hmb := tube4dMu_bounds hr0 hr (by linarith [hz.2.1])
  have hm_pos : 0 < tube4dMu r ‖tube4dChordQ z‖ := by nlinarith only [hr0, hz.2.1, hmb.1]
  have hlb := tube4dLambda_bounds hρ1 (s := ‖tube4dChordQ z‖)
  refine ⟨?_, ?_⟩
  · rw [tube4d_norm_rad_smul hm_pos hq_pos]; linarith [hmb.2, hz.2.2.1]
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le hρ0 hlb.1), norm_rotAngle2D]
    nlinarith only [hlb.2, hz.2.2.2, norm_nonneg (torusThickInvV z)]

private lemma tube4dPre2_bij {r ρ' : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 / 16)
    (hρ0 : 0 < ρ') (hρ1 : ρ' ≤ 1) {z : Euc4} (hz : z ∈ tube4dW2) :
    Function.Bijective (fderiv ℝ (tube4dPre2 r ρ') z) := by
  have hci_fst : (euc4ToEuc2Prod (tube4dChordInv z)).1 = tube4dChordQ z := by
    unfold tube4dChordInv; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hq_pos : 0 < ‖tube4dChordQ z‖ := by linarith [hz.2.1]
  have hmb := tube4dMu_bounds hr0 hr (by linarith [hz.2.1])
  have hm_pos : 0 < tube4dMu r ‖tube4dChordQ z‖ := by nlinarith only [hr0, hz.2.1, hmb.1]
  have hlb := tube4dLambda_bounds hρ1 (s := ‖tube4dChordQ z‖)
  let sc := tube4dRadRot4D (tube4dMu r) (tube4dLambda ρ') tube4dTheta
  have hsc_bij := tube4dRadRot4D_bijective_fderiv (contDiff_tube4dMu r) (contDiff_tube4dLambda ρ')
    contDiff_tube4dTheta
    (by rw [hci_fst]; exact norm_ne_zero_iff.mp hq_pos.ne')
    (by rw [hci_fst]; exact hm_pos.ne')
    (by rw [hci_fst]; exact (deriv_tube4dMu_pos hr0 hr hq_pos.le).ne')
    (by rw [hci_fst]; exact (lt_of_lt_of_le hρ0 hlb.1).ne')
  have hci_bij := tube4d_bijective_fderiv_chordInv hz.1 (by linarith [hz.2.2.1]) (by linarith [hz.2.2.2])
  have hsc_q : ‖(euc4ToEuc2Prod (sc (tube4dChordInv z))).1‖ < 2 := by
    dsimp only [sc, tube4dRadRot4D, tube4dChordInv]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, tube4d_norm_rad_smul hm_pos hq_pos]
    linarith [hmb.2, hz.2.2.1]
  have hsc_v : ‖(euc4ToEuc2Prod (sc (tube4dChordInv z))).2‖ < 2 := by
    dsimp only [sc, tube4dRadRot4D, tube4dChordInv]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
      abs_of_pos (lt_of_lt_of_le hρ0 hlb.1), norm_rotAngle2D]
    nlinarith only [hlb.2, hz.2.2.2, norm_nonneg (torusThickInvV z)]
  have hS : IsOpen {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ < 2 ∧ ‖(euc4ToEuc2Prod w).2‖ < 2} :=
    (isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
      (isOpen_lt euc4SndCLM.continuous.norm continuous_const)
  have hcm_d : DifferentiableAt ℝ torusChordMap (sc (tube4dChordInv z)) :=
    (tube4d_contDiffOn_torusChordMap.contDiffAt (hS.mem_nhds ⟨hsc_q, hsc_v⟩)).differentiableAt (by simp)
  have hsc_d : DifferentiableAt ℝ sc (tube4dChordInv z) :=
    ((contDiffOn_tube4dRadRot4D (contDiff_tube4dMu r) (contDiff_tube4dLambda ρ') contDiff_tube4dTheta).contDiffAt
      ((isOpen_ne.preimage euc4FstCLM.continuous).mem_nhds
        (by rw [hci_fst]; exact norm_ne_zero_iff.mp hq_pos.ne'))).differentiableAt (by simp)
  have hci_d : DifferentiableAt ℝ tube4dChordInv z :=
    (tube4d_contDiffOn_chordInv.contDiffAt (isOpen_tube4dChordDom.mem_nhds hz.1)).differentiableAt (by simp)
  change Function.Bijective (fderiv ℝ (torusChordMap ∘ (sc ∘ tube4dChordInv)) z)
  rw [fderiv_comp z hcm_d (hsc_d.comp z hci_d), fderiv_comp z hsc_d hci_d]
  exact (tube4d_bijective_fderiv_torusChordMap hsc_q hsc_v).comp (hsc_bij.comp hci_bij)

set_option maxHeartbeats 800000 in
/-- **Master Single-Neck Glued `modelPuncturedTorus4D` Builder (`tube4d_exists_glued_neck_family`)**:
Glues `exists_matched_tubeNeck4D_disj` smoothly onto `T_end sgnV1` over `modelPuncturedTorus4D`
for ALL normal thinning scales `ρ' ∈ (0, ρ_max]` simultaneously! -/
theorem tube4d_exists_glued_neck_family
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {L R_cap ε_cap r_H r_start_max ρ_max_in : ℝ}
    (hL : 0 < L) (hRcap : 0 < R_cap) (hεcap : 0 < ε_cap)
    (hrH : 0 < r_H) (hrH_le : r_H ≤ 3 / 4)
    (hrs_max : 0 < r_start_max) (hρ_max_in : 0 < ρ_max_in)
    {Ψ : Euc4 → M} {U_Ψ : Set Euc4}
    (hUΨ_open : IsOpen U_Ψ)
    (hΨ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ U_Ψ)
    (hΨ_bij : ∀ w ∈ U_Ψ, Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ w) ∘ Ψ) w))
    (hΨ_inj : Set.InjOn Ψ U_Ψ)
    (hbox_sub : {p : Euc4 | ‖(euc4ToEuc2Prod p).1‖ ≤ R_cap ∧
      (euc4ToEuc2Prod p).2 0 ∈ Set.Icc (-ε_cap) (L + ε_cap) ∧
      |(euc4ToEuc2Prod p).2 1| ≤ ε_cap} ⊆ U_Ψ)
    {F_start : Euc4 → M} {H_start : Euc4 → Euc4}
    (hHs_cd : ContDiffOn ℝ ∞ H_start (Metric.ball (0 : Euc4) r_H)) (hHs0 : H_start 0 = 0)
    (hHs_bij : Function.Bijective (fderiv ℝ H_start 0))
    (hAs_bij : Function.Bijective (euc4FstCLM.comp ((fderiv ℝ H_start 0).comp (euc2ProdToEuc4CLM.comp
      ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))))))
    (hHs_axis : ∀ u : Euc 2, 0 < ‖u‖ → ‖u‖ < r_H →
      (euc4ToEuc2Prod (H_start (euc2ProdToEuc4 (u, 0)))).1 ≠ 0)
    (hHs_lift : ∀ w ∈ Metric.ball (0 : Euc4) r_H, H_start w ∈ U_Ψ ∧ Ψ (H_start w) = F_start w)
    {T_end : Bool → Euc4 → M} {T_open : Bool → Set Euc4}
    (hT_open : ∀ s, IsOpen (T_open s))
    (hT_dom : ∀ s, swarmFullThickTorus4D ⊆ T_open s)
    (hT_cd : ∀ s, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (T_end s) (T_open s))
    (hT_bij : ∀ s, ∀ z ∈ T_open s, Function.Bijective (fderiv ℝ (chartAt Euc4 (T_end s z) ∘ T_end s) z))
    (hT_inj : ∀ s, Set.InjOn (T_end s) swarmFullThickTorus4D)
    (hT_flip : ∀ s {θ φ w : Euc 2}, ‖θ‖ = 1 → ‖φ‖ = 1 → |w 0| < 2 → |w 1| < 2 →
      T_end false (torusThickMap θ φ (tgReflY2D (!s) w)) = T_end s (torusThickMap θ φ w))
    {H_end : Euc4 → Euc4}
    (hHe_cd : ContDiffOn ℝ ∞ H_end (Metric.ball (0 : Euc4) r_H)) (hHe0 : H_end 0 = 0)
    (hHe_bij : Function.Bijective (fderiv ℝ H_end 0))
    (hAe_bij : Function.Bijective (euc4FstCLM.comp ((fderiv ℝ H_end 0).comp (euc2ProdToEuc4CLM.comp
      ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))))))
    (hHe_axis : ∀ u : Euc 2, 0 < ‖u‖ → ‖u‖ < r_H →
      (euc4ToEuc2Prod (H_end (euc2ProdToEuc4 (u, 0)))).1 ≠ 0)
    (hHe_lift : ∀ w ∈ Metric.ball (0 : Euc4) r_H,
      euc2ProdToEuc4 (0, WithLp.toLp 2 ![L, 0]) + H_end w ∈ U_Ψ ∧
      Ψ (euc2ProdToEuc4 (0, WithLp.toLp 2 ![L, 0]) + H_end w) = T_end false (torusChordMap w))
    (hBox_disj_farT : ∀ s, Disjoint
      (Ψ '' {p : Euc4 | ‖(euc4ToEuc2Prod p).1‖ ≤ R_cap ∧
        (euc4ToEuc2Prod p).2 0 ∈ Set.Icc (-ε_cap) (L + ε_cap) ∧
        |(euc4ToEuc2Prod p).2 1| ≤ ε_cap})
      (T_end s '' (swarmFullThickTorus4D ∩
        {z : Euc4 | (r_H / 2) ^ 2 ≤ ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 +
          ‖torusThickInvPhi z - torusBaseE0‖ ^ 2}))) :
    ∃ G : Tube4DGluedNeckFamily Ψ F_start T_end L R_cap ε_cap r_H,
      G.r ≤ r_start_max ∧ G.ρ_max ≤ ρ_max_in := by
  classical
  have hr_sm_pos : (0 : ℝ) < min r_start_max (1 / 16) := lt_min hrs_max (by norm_num)
  have hρ_in_pos : (0 : ℝ) < min ρ_max_in (1 / 2) := lt_min hρ_max_in (by norm_num)
  obtain ⟨b_q, sgnV1, r, ρ, wScale, U_tube, φ_euc,
    hr_pos, hr_smax, _, hr_rH4,
    hρ_pos, hρ_le_in, hρ_rH4,
    hw0, hw_le_max, _,
    hUtube_open, hφeuc_cd, hφeuc_bij, hφeuc_inj,
    hTube_in, hOuter_match, hInner_match, hBox_bounds,
    hStart_disj, hEnd_disj⟩ :=
    exists_matched_tubeNeck4D_disj hL hRcap hεcap hrH hr_sm_pos
      (by norm_num : (0 : ℝ) < 1 / 16) hρ_in_pos
      hHs_cd hHs0 hHs_bij hAs_bij hHs_axis hHe_cd hHe0 hHe_bij hAe_bij hHe_axis
  have hr_le_16 : r ≤ 1 / 16 := hr_smax.trans (min_le_right _ _)
  have hρ_le_half : ρ ≤ 1 / 2 := hρ_le_in.trans (min_le_right _ _)
  have hρ_le_one : ρ ≤ 1 := hρ_le_half.trans (by norm_num)
  let axisL : Euc4 := euc2ProdToEuc4 (0, WithLp.toLp 2 ![L, 0])
  let boxSet : Set Euc4 := {p : Euc4 | ‖(euc4ToEuc2Prod p).1‖ ≤ R_cap ∧
    (euc4ToEuc2Prod p).2 0 ∈ Set.Icc (-ε_cap) (L + ε_cap) ∧ |(euc4ToEuc2Prod p).2 1| ≤ ε_cap}
  let K_ann : Set Euc4 := {z : Euc4 |
    1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
  have hKann_cpt : IsCompact K_ann := by
    have hcl : IsClosed K_ann :=
      (isClosed_le continuous_const euc4FstCLM.continuous.norm).inter
        ((isClosed_le euc4FstCLM.continuous.norm continuous_const).inter
          (isClosed_le euc4SndCLM.continuous.norm continuous_const))
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : Euc4) 2) hcl fun z hz => ?_
    rw [mem_closedBall_zero_iff]
    have hsq := tube4d_norm_sq_euc4ToEuc2Prod z
    nlinarith only [hsq, norm_nonneg z, norm_nonneg (euc4ToEuc2Prod z).1,
      norm_nonneg (euc4ToEuc2Prod z).2, hz.2.1, hz.2.2]
  have hKann_ne : K_ann.Nonempty :=
    ⟨euc2ProdToEuc4 (torusBaseE0, 0), by
      simp [K_ann, euc4ToEuc2Prod_euc2ProdToEuc4, norm_torusBaseE0]; norm_num⟩
  have hφt_cont : ContinuousOn (fun z => φ_euc (tubeNeck4D 1 L wScale z)) K_ann :=
    hφeuc_cd.continuousOn.comp
      ((tubeNeck4D_contDiffOn 1 L wScale).continuousOn.mono fun z hz =>
        norm_ne_zero_iff.mp (by linarith [hz.1]))
      fun z hz => hTube_in z (by linarith [hz.1]) (by linarith [hz.2.1]) (by linarith [hz.2.2])
  obtain ⟨z_min, hz_min, hmin_le⟩ :=
    hKann_cpt.exists_isMinOn hKann_ne (euc4FstCLM.continuous.norm.comp_continuousOn hφt_cont)
  let y_min : ℝ := ‖(euc4ToEuc2Prod (φ_euc (tubeNeck4D 1 L wScale z_min))).1‖
  have hy_pos : 0 < y_min :=
    (hBox_bounds z_min (by linarith [hz_min.1]) (by linarith [hz_min.2.1]) (by linarith [hz_min.2.2])).1
  let K_neck : Set M := (fun z => Ψ (φ_euc (tubeNeck4D 1 L wScale z))) '' K_ann
  have hK_cpt : IsCompact K_neck :=
    hKann_cpt.image_of_continuousOn
      (hΨ_cd.continuousOn.comp hφt_cont fun z hz =>
        hbox_sub (hBox_bounds z (by linarith [hz.1]) (by linarith [hz.2.1]) (by linarith [hz.2.2])).2)
  have hK_sub_box : K_neck ⊆ Ψ '' {p : Euc4 |
      y_min ≤ ‖(euc4ToEuc2Prod p).1‖ ∧ ‖(euc4ToEuc2Prod p).1‖ ≤ R_cap ∧
      (euc4ToEuc2Prod p).2 0 ∈ Set.Icc (-ε_cap) (L + ε_cap) ∧ |(euc4ToEuc2Prod p).2 1| ≤ ε_cap} := by
    rintro _ ⟨z, hz, rfl⟩
    have hb := hBox_bounds z (by linarith [hz.1]) (by linarith [hz.2.1]) (by linarith [hz.2.2])
    exact ⟨φ_euc (tubeNeck4D 1 L wScale z), ⟨hmin_le hz, hb.2.1, hb.2.2.1, hb.2.2.2⟩, rfl⟩
  -- 3 open zones
  let f₁ : ℝ → Euc4 → M := fun ρ' z => Ψ (φ_euc (tubeNeck4D 1 L wScale (tube4dPre1 b_q (ρ' / ρ) z)))
  let U₂ : ℝ → Set Euc4 := fun ρ' => tube4dW2 ∩ tube4dPre2 r ρ' ⁻¹' T_open sgnV1
  let f₂ : ℝ → Euc4 → M := fun ρ' z => T_end sgnV1 (tube4dPre2 r ρ' z)
  let U₃ : Set Euc4 := T_open sgnV1 ∩ torusThickOpenDom ∩
    {z : Euc4 | (1 / 2 - 1 / 1024 : ℝ) ^ 2 <
      ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi z - torusBaseE0‖ ^ 2}
  let gMap : ℝ → Euc4 → M := fun ρ' z =>
    if z ∈ tube4dU1 then f₁ ρ' z else if z ∈ U₂ ρ' then f₂ ρ' z else T_end sgnV1 z
  have hU₃_open : IsOpen U₃ := by
    have hinv := contDiffOn_torusThickInv.continuousOn
    have hdist : ContinuousOn (fun z : Euc4 =>
        ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi z - torusBaseE0‖ ^ 2)
        torusThickOpenDom :=
      (((continuous_fst.comp_continuousOn hinv).sub continuousOn_const).norm.pow 2).add
        ((((continuous_fst.comp continuous_snd).comp_continuousOn hinv).sub continuousOn_const).norm.pow 2)
    have hgt : IsOpen (torusThickOpenDom ∩ _ ⁻¹' Set.Ioi ((1 / 2 - 1 / 1024 : ℝ) ^ 2)) :=
      hdist.isOpen_inter_preimage isOpen_torusThickOpenDom isOpen_Ioi
    convert (hT_open sgnV1).inter hgt using 1
    ext z; simp only [U₃, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi, mem_ofPred_eq]; tauto
  have hU₂_open : ∀ {ρ'}, 0 < ρ' → ρ' ≤ ρ → IsOpen (U₂ ρ') := fun h0 hle =>
    (tube4dPre2_contDiffOn hr_pos hr_le_16 h0 (hle.trans hρ_le_one)).continuousOn.isOpen_inter_preimage
      isOpen_tube4dW2 (hT_open sgnV1)
  have hU₁_disj_U₃ : Disjoint tube4dU1 U₃ := by
    rw [Set.disjoint_left]; intro z hz1 hz3
    have hsq := tube4d_norm_sq_chordQ hz1.1
    have hlt : ‖tube4dChordQ z‖ < 1 / 2 - 1 / 1024 := by linarith [hz1.2.2.1]
    have hgt : (1 / 2 - 1 / 1024 : ℝ) ^ 2 < ‖tube4dChordQ z‖ ^ 2 := by rw [hsq]; exact hz3.2
    nlinarith only [hlt, hgt, norm_nonneg (tube4dChordQ z)]
  have hpre₁_bounds : ∀ {ρ'}, 0 < ρ' → ρ' ≤ ρ → ∀ z ∈ tube4dU1,
      63 / 128 ≤ ‖(euc4ToEuc2Prod (tube4dPre1 b_q (ρ' / ρ) z)).1‖ ∧
      ‖(euc4ToEuc2Prod (tube4dPre1 b_q (ρ' / ρ) z)).1‖ ≤ 129 / 128 ∧
      ‖(euc4ToEuc2Prod (tube4dPre1 b_q (ρ' / ρ) z)).2‖ ≤ 9 / 8 := by
    intro ρ' h0 hle z hz
    unfold tube4dPre1; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [norm_tube4dNeckU b_q (by linarith [hz.2.1]) (by linarith [hz.2.2.1]),
      norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos h0 hρ_pos)]
    exact ⟨by linarith [hz.2.2.1], by linarith [hz.2.1],
      (mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hρ_pos).mpr hle)).trans hz.2.2.2.le⟩
  -- Overlap agreements
  have hf12 : ∀ {ρ'}, 0 < ρ' → ρ' ≤ ρ → ∀ z ∈ tube4dU1, z ∈ U₂ ρ' → f₁ ρ' z = f₂ ρ' z := by
    intro ρ' h0 hle z hz1 hz2
    set q := tube4dChordQ z
    set v := torusThickInvV z
    have hq_lo : 3 / 8 - 1 / 1024 < ‖q‖ := hz2.1.2.1
    have hq_hi : ‖q‖ < 3 / 8 + 1 / 1024 := hz1.2.2.1
    have hq_pos : 0 < ‖q‖ := by linarith
    have hu_norm : ‖tube4dNeckU b_q q‖ = 2 - 4 * ‖q‖ := norm_tube4dNeckU b_q hq_pos (by linarith)
    have hv_sc : ‖(ρ' / ρ) • v‖ ≤ 9 / 8 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos h0 hρ_pos)]
      exact (mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hρ_pos).mpr hle)).trans hz1.2.2.2.le
    have hmatch := hInner_match (tube4dNeckU b_q q) ((ρ' / ρ) • v)
      (by rw [hu_norm]; linarith) (by rw [hu_norm]; linarith) hv_sc
    let q' := (tube4dMu r ‖q‖ * ‖q‖⁻¹) • q
    let v' := tube4dLambda ρ' ‖q‖ • rotAngle2D (tube4dTheta ‖q‖) v
    have hq_simp : r • tgReflX2D b_q (((3 / 2 - ‖tube4dNeckU b_q q‖) * ‖tube4dNeckU b_q q‖⁻¹) •
        tube4dNeckU b_q q) = q' := by
      dsimp only [q']; rw [tube4dMu_eq_lo hq_hi.le]
      unfold tube4dNeckU
      rw [map_smul, map_smul, tgReflX2D_invol, smul_smul, smul_smul, hu_norm]
      congr 1; have hne : (2 - 4 * ‖q‖ : ℝ) ≠ 0 := by linarith
      field_simp [hne, hq_pos.ne']; ring
    have hv_simp : ρ • tgReflY2D sgnV1 (tgReflX2D false ((ρ' / ρ) • v)) = tgReflY2D (!sgnV1) v' := by
      dsimp only [v']
      rw [tube4dLambda_eq_lo (by linarith), tube4dTheta_eq_pi hq_hi.le,
        map_smul, map_smul, map_smul, smul_smul, mul_div_cancel₀ _ hρ_pos.ne',
        tube4d_tgReflY_X_eq_rotPi]
    have hq'_norm : ‖q'‖ = r * (4 * ‖q‖ - 1 / 2) := by
      dsimp only [q']; rw [tube4dMu_eq_lo hq_hi.le, tube4d_norm_rad_smul (mul_pos hr_pos (by linarith)) hq_pos]
    have hv'_norm : ‖v'‖ ≤ ρ' * (9 / 8) := by
      dsimp only [v']; rw [tube4dLambda_eq_lo (by linarith), norm_smul, Real.norm_eq_abs,
        abs_of_pos h0, norm_rotAngle2D]
      nlinarith only [h0, hz1.2.2.2]
    have hw_ball : euc2ProdToEuc4 (q', tgReflY2D (!sgnV1) v') ∈ Metric.ball (0 : Euc4) r_H := by
      rw [mem_ball_zero_iff]
      calc ‖euc2ProdToEuc4 (q', tgReflY2D (!sgnV1) v')‖
          ≤ ‖q'‖ + ‖tgReflY2D (!sgnV1) v'‖ := tube4d_norm_euc2ProdToEuc4_le _ _
        _ = ‖q'‖ + ‖v'‖ := by rw [tgReflY2D_norm]
        _ < r_H := by rw [hq'_norm]; nlinarith only [hr_pos, hr_rH4, hρ_rH4, hle, hq_hi, hv'_norm]
    have hq'0 : |q' 0| ≤ 2 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q' 0).trans (by rw [hq'_norm]; nlinarith only [hr_le_16, hr_pos, hq_hi])
    have hq'1 : |q' 1| ≤ 2 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q' 1).trans (by rw [hq'_norm]; nlinarith only [hr_le_16, hr_pos, hq_hi])
    have hv'0 : |v' 0| < 2 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v' 0).trans_lt (by nlinarith only [hv'_norm, hle, hρ_le_half])
    have hv'1 : |v' 1| < 2 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v' 1).trans_lt (by nlinarith only [hv'_norm, hle, hρ_le_half])
    dsimp only [f₁, f₂, tube4dPre1, tube4dPre2]
    rw [hmatch, hq_simp, hv_simp, (hHe_lift _ hw_ball).2]
    unfold tube4dRadRot4D tube4dChordInv torusChordMap
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
    exact hT_flip sgnV1 (norm_chordS1 hq'0) (norm_chordS1 hq'1) hv'0 hv'1
  have hf23 : ∀ {ρ'}, 0 < ρ' → ρ' ≤ ρ → ∀ z ∈ U₂ ρ', z ∈ U₃ → f₂ ρ' z = T_end sgnV1 z := by
    intro ρ' _ _ z hz2 hz3
    have hsq := tube4d_norm_sq_chordQ hz2.1.1
    have hge : 1 / 2 - 1 / 1024 ≤ ‖tube4dChordQ z‖ := by
      have hgt : (1 / 2 - 1 / 1024 : ℝ) ^ 2 < ‖tube4dChordQ z‖ ^ 2 := by rw [hsq]; exact hz3.2
      nlinarith only [hgt, norm_nonneg (tube4dChordQ z)]
    have hq_pos : 0 < ‖tube4dChordQ z‖ := by linarith
    dsimp only [f₂, tube4dPre2]
    have hsc : tube4dRadRot4D (tube4dMu r) (tube4dLambda ρ') tube4dTheta (tube4dChordInv z) =
        tube4dChordInv z := by
      unfold tube4dRadRot4D tube4dChordInv
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [tube4dMu_eq_hi (by linarith), tube4dLambda_eq_hi hge, tube4dTheta_eq_zero (by linarith),
        rotAngle2D_zero, mul_inv_cancel₀ hq_pos.ne', one_smul, one_smul]
    rw [hsc, tube4d_chordMap_chordInv hz2.1.1]
  -- Piecewise agreements & smoothness
  let U_raw : ℝ → Set Euc4 := fun ρ' => tube4dU1 ∪ U₂ ρ' ∪ U₃
  have hUraw_open : ∀ {ρ'}, 0 < ρ' → ρ' ≤ ρ → IsOpen (U_raw ρ') := fun h0 hle =>
    (isOpen_tube4dU1.union (hU₂_open h0 hle)).union hU₃_open
  have hg_eq1 : ∀ {ρ'}, ∀ z ∈ tube4dU1, gMap ρ' z = f₁ ρ' z := fun _ hz => by simp [gMap, hz]
  have hg_eq2 : ∀ {ρ'}, 0 < ρ' → ρ' ≤ ρ → ∀ z ∈ U₂ ρ', gMap ρ' z = f₂ ρ' z := by
    intro ρ' h0 hle z hz; unfold gMap
    split_ifs with h1
    · exact hf12 h0 hle z h1 hz
    · rfl
  have hg_eq3 : ∀ {ρ'}, 0 < ρ' → ρ' ≤ ρ → ∀ z ∈ U₃, gMap ρ' z = T_end sgnV1 z := by
    intro ρ' h0 hle z hz; unfold gMap
    split_ifs with h1 h2
    · exact (Set.disjoint_left.mp hU₁_disj_U₃ h1 hz).elim
    · exact hf23 h0 hle z h2 hz
    · rfl
  have hf₁_cdOn : ∀ {ρ'}, 0 < ρ' → ρ' ≤ ρ →
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (f₁ ρ') tube4dU1 := by
    intro ρ' h0 hle
    have ht : ContDiffOn ℝ ∞ (fun z => tubeNeck4D 1 L wScale (tube4dPre1 b_q (ρ' / ρ) z)) tube4dU1 :=
      (tubeNeck4D_contDiffOn 1 L wScale).comp (tube4dPre1_contDiffOn b_q (ρ' / ρ)) fun z hz =>
        norm_ne_zero_iff.mp (by linarith [(hpre₁_bounds h0 hle z hz).1])
    have hφ : ContDiffOn ℝ ∞ (fun z => φ_euc (tubeNeck4D 1 L wScale (tube4dPre1 b_q (ρ' / ρ) z))) tube4dU1 :=
      hφeuc_cd.comp ht fun z hz => by
        obtain ⟨a, b, c⟩ := hpre₁_bounds h0 hle z hz; exact hTube_in _ a b c
    exact hΨ_cd.comp hφ.contMDiffOn fun z hz => by
      obtain ⟨a, b, c⟩ := hpre₁_bounds h0 hle z hz; exact hbox_sub (hBox_bounds _ a b c).2
  have hf₂_cdOn : ∀ {ρ'}, 0 < ρ' → ρ' ≤ ρ →
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (f₂ ρ') (U₂ ρ') := fun h0 hle =>
    (hT_cd sgnV1).comp
      ((tube4dPre2_contDiffOn hr_pos hr_le_16 h0 (hle.trans hρ_le_one)).mono inter_subset_left).contMDiffOn
      fun _ hz => hz.2
  have hg_cdOn : ∀ {ρ'}, 0 < ρ' → ρ' ≤ ρ →
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (gMap ρ') (U_raw ρ') := by
    intro ρ' h0 hle z hz
    rcases hz with (h1 | h2) | h3
    · exact (((hf₁_cdOn h0 hle).contMDiffAt (isOpen_tube4dU1.mem_nhds h1)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_tube4dU1.mem_nhds h1) (hg_eq1 (ρ' := ρ')))).contMDiffWithinAt
    · exact (((hf₂_cdOn h0 hle).contMDiffAt ((hU₂_open h0 hle).mem_nhds h2)).congr_of_eventuallyEq
        (Filter.eventually_of_mem ((hU₂_open h0 hle).mem_nhds h2) (hg_eq2 h0 hle))).contMDiffWithinAt
    · exact ((((hT_cd sgnV1).mono fun _ hw => hw.1.1).contMDiffAt (hU₃_open.mem_nhds h3)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hU₃_open.mem_nhds h3) (hg_eq3 h0 hle))).contMDiffWithinAt
  let dom : ℝ → Set Euc4 := fun ρ' =>
    {z ∈ U_raw ρ' | Function.Bijective (fderiv ℝ (chartAt Euc4 (gMap ρ' z) ∘ gMap ρ') z)}
  -- `modelPuncturedTorus4D ⊆ dom ρ'`
  have hdom_sub : ∀ {ρ'}, 0 < ρ' → ρ' ≤ ρ → modelPuncturedTorus4D ⊆ dom ρ' := by
    intro ρ' h0 hle z hz
    obtain ⟨hz_open, hz_dist, hz_v⟩ := tube4d_modelPunc_bounds hz
    by_cases hd : ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 +
        ‖torusThickInvPhi z - torusBaseE0‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2
    · have hz_cd : z ∈ tube4dChordDom := tube4d_mem_chordDom_of_dist_sq_lt hz_open (by linarith)
      have hqsq := tube4d_norm_sq_chordQ hz_cd
      have hq_lo : 1 / 4 ≤ ‖tube4dChordQ z‖ := by nlinarith only [hqsq, hz_dist, norm_nonneg (tube4dChordQ z)]
      have hq_hi : ‖tube4dChordQ z‖ ≤ 1 / 2 := by nlinarith only [hqsq, hd, norm_nonneg (tube4dChordQ z)]
      by_cases hq38 : ‖tube4dChordQ z‖ ≤ 3 / 8
      · have hz1 : z ∈ tube4dU1 := ⟨hz_cd, by linarith, by linarith, by linarith⟩
        refine ⟨Or.inl (Or.inl hz1), ?_⟩
        have hev : (chartAt Euc4 (gMap ρ' z) ∘ gMap ρ') =ᶠ[𝓝 z] (chartAt Euc4 (f₁ ρ' z) ∘ f₁ ρ') := by
          rw [hg_eq1 z hz1]
          exact Filter.eventually_of_mem (isOpen_tube4dU1.mem_nhds hz1) fun w hw => by
            simp only [Function.comp_apply, hg_eq1 w hw]
        rw [hev.fderiv_eq]
        have hu_norm : ‖(euc4ToEuc2Prod (tube4dPre1 b_q (ρ' / ρ) z)).1‖ = 2 - 4 * ‖tube4dChordQ z‖ := by
          unfold tube4dPre1; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
          exact norm_tube4dNeckU b_q (by linarith) (by linarith)
        have hv_norm : ‖(euc4ToEuc2Prod (tube4dPre1 b_q (ρ' / ρ) z)).2‖ ≤ 1 := by
          unfold tube4dPre1; rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
            abs_of_pos (div_pos h0 hρ_pos)]
          exact (mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hρ_pos).mpr hle)).trans hz_v
        have htn_bij := tubeNeck4D_bijective_fderiv zero_lt_one hL hw0 hw_le_max
          (by rw [hu_norm]; linarith) (by rw [hu_norm]; linarith) hv_norm
        have htin := hTube_in _ (by rw [hu_norm]; linarith) (by rw [hu_norm]; linarith) (by linarith)
        have hΨ_mem := hbox_sub (hBox_bounds _
          (by rw [hu_norm]; linarith) (by rw [hu_norm]; linarith) (by linarith)).2
        have hΨ_d : DifferentiableAt ℝ (chartAt Euc4 (f₁ ρ' z) ∘ Ψ)
            (φ_euc (tubeNeck4D 1 L wScale (tube4dPre1 b_q (ρ' / ρ) z))) :=
          (contMDiffAt_iff_contDiffAt.mp
            ((contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)
              (mem_chart_source Euc4 _)).comp _ (hΨ_cd.contMDiffAt (hUΨ_open.mem_nhds hΨ_mem)))).differentiableAt (by simp)
        have hφ_d : DifferentiableAt ℝ φ_euc (tubeNeck4D 1 L wScale (tube4dPre1 b_q (ρ' / ρ) z)) :=
          (hφeuc_cd.contDiffAt (hUtube_open.mem_nhds htin)).differentiableAt (by simp)
        have htn_ne : (euc4ToEuc2Prod (tube4dPre1 b_q (ρ' / ρ) z)).1 ≠ 0 :=
          norm_ne_zero_iff.mp (by rw [hu_norm]; linarith)
        have htn_d : DifferentiableAt ℝ (tubeNeck4D 1 L wScale) (tube4dPre1 b_q (ρ' / ρ) z) :=
          ((tubeNeck4D_contDiffOn 1 L wScale).contDiffAt
            ((isOpen_ne.preimage euc4FstCLM.continuous).mem_nhds htn_ne)).differentiableAt (by simp)
        have hp1_d : DifferentiableAt ℝ (tube4dPre1 b_q (ρ' / ρ)) z :=
          ((tube4dPre1_contDiffOn b_q (ρ' / ρ)).contDiffAt (isOpen_tube4dU1.mem_nhds hz1)).differentiableAt (by simp)
        change Function.Bijective (fderiv ℝ ((chartAt Euc4 (f₁ ρ' z) ∘ Ψ) ∘
          (φ_euc ∘ (tubeNeck4D 1 L wScale ∘ tube4dPre1 b_q (ρ' / ρ)))) z)
        rw [fderiv_comp z hΨ_d (hφ_d.comp z (htn_d.comp z hp1_d)),
            fderiv_comp z hφ_d (htn_d.comp z hp1_d), fderiv_comp z htn_d hp1_d]
        exact (hΨ_bij _ hΨ_mem).comp ((hφeuc_bij _ htin).comp
          (htn_bij.comp (tube4dPre1_bij b_q (div_ne_zero h0.ne' hρ_pos.ne') hz1)))
      · push Not at hq38
        have hq_pos : 0 < ‖tube4dChordQ z‖ := by linarith
        have hmb := tube4dMu_bounds hr_pos hr_le_16 (by linarith)
        have hm_pos : 0 < tube4dMu r ‖tube4dChordQ z‖ := by nlinarith only [hr_pos, hq38, hmb.1]
        have hlb := tube4dLambda_bounds (hle.trans hρ_le_one) (s := ‖tube4dChordQ z‖)
        have hfull : tube4dPre2 r ρ' z ∈ swarmFullThickTorus4D := by
          unfold tube4dPre2 tube4dRadRot4D tube4dChordInv; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
          exact tube4d_chordMap_mem_full
            (by rw [tube4d_norm_rad_smul hm_pos hq_pos]; linarith [hmb.2])
            (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le h0 hlb.1), norm_rotAngle2D]
                exact (mul_le_of_le_one_left (norm_nonneg _) hlb.2).trans hz_v)
        have hzW : z ∈ tube4dW2 := ⟨hz_cd, by linarith, by linarith, by linarith⟩
        have hz2 : z ∈ U₂ ρ' := ⟨hzW, hT_dom sgnV1 hfull⟩
        refine ⟨Or.inl (Or.inr hz2), ?_⟩
        have hev : (chartAt Euc4 (gMap ρ' z) ∘ gMap ρ') =ᶠ[𝓝 z] (chartAt Euc4 (f₂ ρ' z) ∘ f₂ ρ') := by
          rw [hg_eq2 h0 hle z hz2]
          exact Filter.eventually_of_mem ((hU₂_open h0 hle).mem_nhds hz2) fun w hw => by
            simp only [Function.comp_apply, hg_eq2 h0 hle w hw]
        rw [hev.fderiv_eq]
        have hT_d : DifferentiableAt ℝ (chartAt Euc4 (f₂ ρ' z) ∘ T_end sgnV1) (tube4dPre2 r ρ' z) :=
          (contMDiffAt_iff_contDiffAt.mp
            ((contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)
              (mem_chart_source Euc4 _)).comp _
              ((hT_cd sgnV1).contMDiffAt ((hT_open sgnV1).mem_nhds hz2.2)))).differentiableAt (by simp)
        have hp2_d : DifferentiableAt ℝ (tube4dPre2 r ρ') z :=
          ((tube4dPre2_contDiffOn hr_pos hr_le_16 h0 (hle.trans hρ_le_one)).contDiffAt
            (isOpen_tube4dW2.mem_nhds hzW)).differentiableAt (by simp)
        change Function.Bijective (fderiv ℝ ((chartAt Euc4 (f₂ ρ' z) ∘ T_end sgnV1) ∘ tube4dPre2 r ρ') z)
        rw [fderiv_comp z hT_d hp2_d]
        exact (hT_bij sgnV1 _ hz2.2).comp (tube4dPre2_bij hr_pos hr_le_16 h0 (hle.trans hρ_le_one) hzW)
    · push Not at hd
      have hz3 : z ∈ U₃ :=
        ⟨⟨hT_dom sgnV1 (modelPuncturedTorus4D_subset_swarmFullThickTorus4D hz), hz_open⟩, by linarith⟩
      refine ⟨Or.inr hz3, ?_⟩
      have hev : (chartAt Euc4 (gMap ρ' z) ∘ gMap ρ') =ᶠ[𝓝 z] (chartAt Euc4 (T_end sgnV1 z) ∘ T_end sgnV1) := by
        rw [hg_eq3 h0 hle z hz3]
        exact Filter.eventually_of_mem (hU₃_open.mem_nhds hz3) fun w hw => by
          simp only [Function.comp_apply, hg_eq3 h0 hle w hw]
      rw [hev.fderiv_eq]
      exact hT_bij sgnV1 z hz3.1.1
  -- Auxiliary pre-image map on `modelPuncturedTorus4D \ {‖q‖ < 3/8}`
  let torArg : ℝ → Euc4 → Euc4 := fun ρ' z => if z ∈ U₂ ρ' then tube4dPre2 r ρ' z else z
  have htorArg_props : ∀ {ρ'}, 0 < ρ' → ρ' ≤ ρ → ∀ z ∈ modelPuncturedTorus4D,
      ¬ (z ∈ tube4dChordDom ∧ ‖tube4dChordQ z‖ < 3 / 8) →
      torArg ρ' z ∈ swarmFullThickTorus4D ∧
      gMap ρ' z = T_end sgnV1 (torArg ρ' z) ∧
      r ^ 2 ≤ ‖torusThickInvTheta (torArg ρ' z) - torusBaseE0‖ ^ 2 +
        ‖torusThickInvPhi (torArg ρ' z) - torusBaseE0‖ ^ 2 ∧
      ((z ∈ tube4dChordDom ∧ ‖tube4dChordQ z‖ ≤ 1 / 2) →
        torArg ρ' z = tube4dPre2 r ρ' z ∧
        ‖torusThickInvTheta (torArg ρ' z) - torusBaseE0‖ ^ 2 +
          ‖torusThickInvPhi (torArg ρ' z) - torusBaseE0‖ ^ 2 = (tube4dMu r ‖tube4dChordQ z‖) ^ 2) ∧
      (¬ (z ∈ tube4dChordDom ∧ ‖tube4dChordQ z‖ ≤ 1 / 2) →
        torArg ρ' z = z ∧
        (1 / 2 : ℝ) ^ 2 < ‖torusThickInvTheta (torArg ρ' z) - torusBaseE0‖ ^ 2 +
          ‖torusThickInvPhi (torArg ρ' z) - torusBaseE0‖ ^ 2) := by
    intro ρ' h0 hle z hz hnot
    obtain ⟨hz_open, _, hz_v⟩ := tube4d_modelPunc_bounds hz
    by_cases hle5 : z ∈ tube4dChordDom ∧ ‖tube4dChordQ z‖ ≤ 1 / 2
    · have hq38 : 3 / 8 ≤ ‖tube4dChordQ z‖ := le_of_not_gt fun h => hnot ⟨hle5.1, h⟩
      have hq_pos : 0 < ‖tube4dChordQ z‖ := by linarith
      have hmb := tube4dMu_bounds hr_pos hr_le_16 (by linarith)
      have hm_ge : r ≤ tube4dMu r ‖tube4dChordQ z‖ := by nlinarith only [hr_pos, hq38, hmb.1]
      have hm_le : tube4dMu r ‖tube4dChordQ z‖ ≤ 1 / 2 := hmb.2.trans hle5.2
      have hlb := tube4dLambda_bounds (hle.trans hρ_le_one) (s := ‖tube4dChordQ z‖)
      set q' := (tube4dMu r ‖tube4dChordQ z‖ * ‖tube4dChordQ z‖⁻¹) • tube4dChordQ z
      set v' := tube4dLambda ρ' ‖tube4dChordQ z‖ • rotAngle2D (tube4dTheta ‖tube4dChordQ z‖) (torusThickInvV z)
      have hq'_norm : ‖q'‖ = tube4dMu r ‖tube4dChordQ z‖ :=
        tube4d_norm_rad_smul (lt_of_lt_of_le hr_pos hm_ge) hq_pos
      have hv'_norm : ‖v'‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le h0 hlb.1), norm_rotAngle2D]
        exact (mul_le_of_le_one_left (norm_nonneg _) hlb.2).trans hz_v
      have hpre_eq : tube4dPre2 r ρ' z = torusChordMap (euc2ProdToEuc4 (q', v')) := by
        unfold tube4dPre2 tube4dRadRot4D tube4dChordInv; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have hfull : tube4dPre2 r ρ' z ∈ swarmFullThickTorus4D := by
        rw [hpre_eq]; exact tube4d_chordMap_mem_full (by linarith [hq'_norm, hm_le]) hv'_norm
      have hz2 : z ∈ U₂ ρ' := ⟨⟨hle5.1, by linarith, by linarith [hle5.2], by linarith⟩, hT_dom sgnV1 hfull⟩
      have hta : torArg ρ' z = tube4dPre2 r ρ' z := by simp [torArg, hz2]
      have hcd' : tube4dPre2 r ρ' z ∈ tube4dChordDom := by
        rw [hpre_eq]; exact tube4d_torusChordMap_mem_chordDom (by linarith [hq'_norm, hm_le]) (by linarith)
      have hdsq : ‖torusThickInvTheta (tube4dPre2 r ρ' z) - torusBaseE0‖ ^ 2 +
          ‖torusThickInvPhi (tube4dPre2 r ρ' z) - torusBaseE0‖ ^ 2 = (tube4dMu r ‖tube4dChordQ z‖) ^ 2 := by
        rw [← tube4d_norm_sq_chordQ hcd', hpre_eq]
        have hqinv : tube4dChordQ (torusChordMap (euc2ProdToEuc4 (q', v'))) = q' := by
          have := congrArg euc4FstCLM (tube4d_chordInv_chordMap (q := q') (v := v')
            (by linarith [hq'_norm, hm_le]) (by linarith))
          simpa [tube4dChordInv, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using this
        rw [hqinv, hq'_norm]
      refine ⟨hta ▸ hfull, by rw [hg_eq2 h0 hle z hz2, hta],
        by rw [hta, hdsq]; nlinarith only [hr_pos, hm_ge],
        fun _ => ⟨hta, by rw [hta, hdsq]⟩, fun h => (h hle5).elim⟩
    · have hgt5 : (1 / 2 : ℝ) ^ 2 < ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 +
          ‖torusThickInvPhi z - torusBaseE0‖ ^ 2 := by
        by_contra hle'; push Not at hle'
        have hcd := tube4d_mem_chordDom_of_dist_sq_lt hz_open (by linarith)
        have hqsq := tube4d_norm_sq_chordQ hcd
        exact hle5 ⟨hcd, by nlinarith only [hqsq, hle', norm_nonneg (tube4dChordQ z)]⟩
      have hz3 : z ∈ U₃ :=
        ⟨⟨hT_dom sgnV1 (modelPuncturedTorus4D_subset_swarmFullThickTorus4D hz), hz_open⟩, by linarith⟩
      have hta : torArg ρ' z = z := by
        unfold torArg; split_ifs with h2
        · have hqsq := tube4d_norm_sq_chordQ h2.1.1
          have hqgt : 1 / 2 < ‖tube4dChordQ z‖ := by nlinarith only [hqsq, hgt5, norm_nonneg (tube4dChordQ z)]
          unfold tube4dPre2 tube4dRadRot4D tube4dChordInv
          rw [euc4ToEuc2Prod_euc2ProdToEuc4, tube4dMu_eq_hi (by linarith),
            tube4dLambda_eq_hi (by linarith), tube4dTheta_eq_zero (by linarith),
            rotAngle2D_zero, mul_inv_cancel₀ (by linarith), one_smul, one_smul]
          exact tube4d_chordMap_chordInv h2.1.1
        · rfl
      refine ⟨hta ▸ modelPuncturedTorus4D_subset_swarmFullThickTorus4D hz,
        by rw [hg_eq3 h0 hle z hz3, hta], by rw [hta]; nlinarith only [hr_pos, hr_le_16, hgt5],
        fun h => (hle5 h).elim, fun _ => ⟨hta, by rw [hta]; exact hgt5⟩⟩
  -- Disjointness between neck (`‖q‖ < 3/8`) and torus (`¬ (‖q‖ < 3/8)`)
  have hdisj_neck_tor : ∀ {ρ'}, 0 < ρ' → ρ' ≤ ρ →
      ∀ z₁ ∈ modelPuncturedTorus4D, z₁ ∈ tube4dChordDom → ‖tube4dChordQ z₁‖ < 3 / 8 →
      ∀ z₂ ∈ modelPuncturedTorus4D, ¬ (z₂ ∈ tube4dChordDom ∧ ‖tube4dChordQ z₂‖ < 3 / 8) →
      gMap ρ' z₁ ≠ gMap ρ' z₂ := by
    intro ρ' h0 hle z₁ hz1 hcd1 hq1 z₂ hz2 hnot2
    obtain ⟨_, hd1, hv1⟩ := tube4d_modelPunc_bounds hz1
    have hq1_lo : 1 / 4 ≤ ‖tube4dChordQ z₁‖ := by
      have := tube4d_norm_sq_chordQ hcd1; nlinarith only [this, hd1, norm_nonneg (tube4dChordQ z₁)]
    have hz1U : z₁ ∈ tube4dU1 := ⟨hcd1, by linarith, by linarith, by linarith⟩
    have hu1_norm : ‖tube4dNeckU b_q (tube4dChordQ z₁)‖ = 2 - 4 * ‖tube4dChordQ z₁‖ :=
      norm_tube4dNeckU b_q (by linarith) (by linarith)
    have hv1_sc : ‖(ρ' / ρ) • torusThickInvV z₁‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos h0 hρ_pos)]
      exact (mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hρ_pos).mpr hle)).trans hv1
    have hp1_bd := hpre₁_bounds h0 hle z₁ hz1U
    have hbox1 : φ_euc (tubeNeck4D 1 L wScale (tube4dPre1 b_q (ρ' / ρ) z₁)) ∈ boxSet :=
      (hBox_bounds _ hp1_bd.1 hp1_bd.2.1 hp1_bd.2.2).2
    obtain ⟨hfull2, hg2, _, hle5_2, hgt5_2⟩ := htorArg_props h0 hle z₂ hz2 hnot2
    rw [hg_eq1 z₁ hz1U, hg2]
    by_cases hfar : (r_H / 2) ^ 2 ≤ ‖torusThickInvTheta (torArg ρ' z₂) - torusBaseE0‖ ^ 2 +
        ‖torusThickInvPhi (torArg ρ' z₂) - torusBaseE0‖ ^ 2
    · exact fun hEq => Set.disjoint_left.mp (hBox_disj_farT sgnV1)
        ⟨_, hbox1, rfl⟩ ⟨torArg ρ' z₂, ⟨hfull2, hfar⟩, hEq.symm⟩
    · push Not at hfar
      have hle5 : z₂ ∈ tube4dChordDom ∧ ‖tube4dChordQ z₂‖ ≤ 1 / 2 := by
        by_contra h
        have hgt := (hgt5_2 h).2
        nlinarith only [hrH, hrH_le, hfar, hgt]
      obtain ⟨hta2, hdsq2⟩ := hle5_2 hle5
      have hq2_ge : 3 / 8 ≤ ‖tube4dChordQ z₂‖ := le_of_not_gt fun h => hnot2 ⟨hle5.1, h⟩
      have hq2_pos : 0 < ‖tube4dChordQ z₂‖ := by linarith
      have hmb2 := tube4dMu_bounds hr_pos hr_le_16 (by linarith)
      have hm2_ge : r ≤ tube4dMu r ‖tube4dChordQ z₂‖ := by nlinarith only [hr_pos, hq2_ge, hmb2.1]
      have hm2_le : tube4dMu r ‖tube4dChordQ z₂‖ ≤ r_H / 2 := by
        rw [hdsq2] at hfar; nlinarith only [hr_pos, hm2_ge, hrH, hfar]
      have hq2_lt : ‖tube4dChordQ z₂‖ < 7 / 16 := by
        by_contra h; push Not at h
        have heq := tube4dMu_eq_hi (r := r) (by linarith : 7 / 16 - 1 / 1024 ≤ ‖tube4dChordQ z₂‖)
        linarith
      have hlam2 : tube4dLambda ρ' ‖tube4dChordQ z₂‖ = ρ' := tube4dLambda_eq_lo (by linarith)
      obtain ⟨_, _, hv2⟩ := tube4d_modelPunc_bounds hz2
      let q' := (tube4dMu r ‖tube4dChordQ z₂‖ * ‖tube4dChordQ z₂‖⁻¹) • tube4dChordQ z₂
      let v' := ρ' • rotAngle2D (tube4dTheta ‖tube4dChordQ z₂‖) (torusThickInvV z₂)
      have hq'_norm : ‖q'‖ = tube4dMu r ‖tube4dChordQ z₂‖ :=
        tube4d_norm_rad_smul (lt_of_lt_of_le hr_pos hm2_ge) hq2_pos
      have hv'_norm : ‖v'‖ ≤ ρ' := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos h0, norm_rotAngle2D]
        exact mul_le_of_le_one_right h0.le hv2
      have hw_ball : euc2ProdToEuc4 (q', tgReflY2D (!sgnV1) v') ∈ Metric.ball (0 : Euc4) r_H := by
        rw [mem_ball_zero_iff]
        calc ‖euc2ProdToEuc4 (q', tgReflY2D (!sgnV1) v')‖
            ≤ ‖q'‖ + ‖tgReflY2D (!sgnV1) v'‖ := tube4d_norm_euc2ProdToEuc4_le _ _
          _ = ‖q'‖ + ‖v'‖ := by rw [tgReflY2D_norm]
          _ < r_H := by linarith [hq'_norm, hm2_le, hv'_norm, hle, hρ_rH4]
      have hq'0 : |q' 0| ≤ 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q' 0).trans (by linarith [hq'_norm, hm2_le, hrH_le])
      have hq'1 : |q' 1| ≤ 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q' 1).trans (by linarith [hq'_norm, hm2_le, hrH_le])
      have hv'0 : |v' 0| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v' 0).trans_lt (by linarith [hv'_norm, hle, hρ_le_half])
      have hv'1 : |v' 1| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v' 1).trans_lt (by linarith [hv'_norm, hle, hρ_le_half])
      have hT2_eq : T_end sgnV1 (torArg ρ' z₂) = Ψ (axisL + H_end (euc2ProdToEuc4 (q', tgReflY2D (!sgnV1) v'))) := by
        rw [(hHe_lift _ hw_ball).2, hta2]
        unfold tube4dPre2 tube4dRadRot4D tube4dChordInv torusChordMap
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hlam2]
        exact (hT_flip sgnV1 (norm_chordS1 hq'0) (norm_chordS1 hq'1) hv'0 hv'1).symm
      rw [hT2_eq]; intro hEq
      have hpeq := hΨ_inj (hbox_sub hbox1) (hHe_lift _ hw_ball).1 hEq
      exact hEnd_disj (tube4dNeckU b_q (tube4dChordQ z₁)) ((ρ' / ρ) • torusThickInvV z₁)
        q' (tgReflY2D (!sgnV1) v')
        (by rw [hu1_norm]; linarith) (by rw [hu1_norm]; linarith) hv1_sc
        (by rwa [hq'_norm]) (by rwa [hq'_norm]) (by rw [tgReflY2D_norm]; exact hv'_norm.trans hle)
        hpeq
  -- Global injectivity on `modelPuncturedTorus4D`
  have hinj : ∀ {ρ'}, 0 < ρ' → ρ' ≤ ρ → Set.InjOn (gMap ρ') modelPuncturedTorus4D := by
    intro ρ' h0 hle z₁ hz1 z₂ hz2 hEq
    by_cases h1 : z₁ ∈ tube4dChordDom ∧ ‖tube4dChordQ z₁‖ < 3 / 8
    · by_cases h2 : z₂ ∈ tube4dChordDom ∧ ‖tube4dChordQ z₂‖ < 3 / 8
      · obtain ⟨_, hd1, hv1⟩ := tube4d_modelPunc_bounds hz1
        obtain ⟨_, hd2, hv2⟩ := tube4d_modelPunc_bounds hz2
        have hq1_lo : 1 / 4 ≤ ‖tube4dChordQ z₁‖ := by
          have := tube4d_norm_sq_chordQ h1.1; nlinarith only [this, hd1, norm_nonneg (tube4dChordQ z₁)]
        have hq2_lo : 1 / 4 ≤ ‖tube4dChordQ z₂‖ := by
          have := tube4d_norm_sq_chordQ h2.1; nlinarith only [this, hd2, norm_nonneg (tube4dChordQ z₂)]
        have hz1U : z₁ ∈ tube4dU1 := ⟨h1.1, by linarith, by linarith [h1.2], by linarith⟩
        have hz2U : z₂ ∈ tube4dU1 := ⟨h2.1, by linarith, by linarith [h2.2], by linarith⟩
        rw [hg_eq1 z₁ hz1U, hg_eq1 z₂ hz2U] at hEq
        have hu1 := norm_tube4dNeckU b_q (by linarith : 0 < ‖tube4dChordQ z₁‖) (by linarith [h1.2])
        have hu2 := norm_tube4dNeckU b_q (by linarith : 0 < ‖tube4dChordQ z₂‖) (by linarith [h2.2])
        have hv1s : ‖(ρ' / ρ) • torusThickInvV z₁‖ ≤ 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos h0 hρ_pos)]
          exact (mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hρ_pos).mpr hle)).trans hv1
        have hv2s : ‖(ρ' / ρ) • torusThickInvV z₂‖ ≤ 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos h0 hρ_pos)]
          exact (mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hρ_pos).mpr hle)).trans hv2
        have hp1 := hpre₁_bounds h0 hle z₁ hz1U
        have hp2 := hpre₁_bounds h0 hle z₂ hz2U
        have hpe := hφeuc_inj (hTube_in _ hp1.1 hp1.2.1 hp1.2.2) (hTube_in _ hp2.1 hp2.2.1 hp2.2.2)
          (hΨ_inj (hbox_sub (hBox_bounds _ hp1.1 hp1.2.1 hp1.2.2).2)
                  (hbox_sub (hBox_bounds _ hp2.1 hp2.2.1 hp2.2.2).2) hEq)
        have hpre := tubeNeck4D_injOn zero_lt_one hL hw0 hw_le_max
          ⟨by unfold tube4dPre1; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hu1]; linarith [h1.2],
           by unfold tube4dPre1; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hu1]; linarith,
           by unfold tube4dPre1; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hv1s⟩
          ⟨by unfold tube4dPre1; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hu2]; linarith [h2.2],
           by unfold tube4dPre1; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hu2]; linarith,
           by unfold tube4dPre1; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hv2s⟩ hpe
        have hu_eq : tube4dNeckU b_q (tube4dChordQ z₁) = tube4dNeckU b_q (tube4dChordQ z₂) := by
          have := congrArg (fun w => (euc4ToEuc2Prod w).1) hpre
          simpa [tube4dPre1, euc4ToEuc2Prod_euc2ProdToEuc4] using this
        have hv_eq : torusThickInvV z₁ = torusThickInvV z₂ := by
          have := congrArg (fun w => (euc4ToEuc2Prod w).2) hpre
          simp only [tube4dPre1, euc4ToEuc2Prod_euc2ProdToEuc4] at this
          exact smul_right_injective (Euc 2) (div_ne_zero h0.ne' hρ_pos.ne') this
        have hn_eq : ‖tube4dChordQ z₁‖ = ‖tube4dChordQ z₂‖ := by
          have := congrArg norm hu_eq; rw [hu1, hu2] at this; linarith
        have hq_eq : tube4dChordQ z₁ = tube4dChordQ z₂ := by
          have hinv := congrArg (tgReflX2D b_q) hu_eq
          unfold tube4dNeckU at hinv
          rw [tgReflX2D_invol, tgReflX2D_invol, ← hn_eq] at hinv
          exact smul_right_injective (Euc 2)
            (mul_ne_zero (by linarith [h1.2]) (inv_ne_zero (by linarith))) hinv
        rw [← tube4d_chordMap_chordInv h1.1, ← tube4d_chordMap_chordInv h2.1]
        unfold tube4dChordInv; rw [hq_eq, hv_eq]
      · exact (hdisj_neck_tor h0 hle z₁ hz1 h1.1 h1.2 z₂ hz2 h2 hEq).elim
    · by_cases h2 : z₂ ∈ tube4dChordDom ∧ ‖tube4dChordQ z₂‖ < 3 / 8
      · exact (hdisj_neck_tor h0 hle z₂ hz2 h2.1 h2.2 z₁ hz1 h1 hEq.symm).elim
      · obtain ⟨hf1, hg1, _, hle1, hgt1⟩ := htorArg_props h0 hle z₁ hz1 h1
        obtain ⟨hf2, hg2, _, hle2, hgt2⟩ := htorArg_props h0 hle z₂ hz2 h2
        rw [hg1, hg2] at hEq
        have hta_eq := hT_inj sgnV1 hf1 hf2 hEq
        by_cases ha : z₁ ∈ tube4dChordDom ∧ ‖tube4dChordQ z₁‖ ≤ 1 / 2
        · by_cases hb : z₂ ∈ tube4dChordDom ∧ ‖tube4dChordQ z₂‖ ≤ 1 / 2
          · rw [(hle1 ha).1, (hle2 hb).1] at hta_eq
            have hq1_ge : 3 / 8 ≤ ‖tube4dChordQ z₁‖ := le_of_not_gt fun h => h1 ⟨ha.1, h⟩
            have hq2_ge : 3 / 8 ≤ ‖tube4dChordQ z₂‖ := le_of_not_gt fun h => h2 ⟨hb.1, h⟩
            have hv1 := (tube4d_modelPunc_bounds hz1).2.2
            have hv2 := (tube4d_modelPunc_bounds hz2).2.2
            have hlt_q : ∀ z : Euc4, 3 / 8 ≤ ‖tube4dChordQ z‖ → ‖tube4dChordQ z‖ ≤ 1 / 2 →
                ‖(tube4dMu r ‖tube4dChordQ z‖ * ‖tube4dChordQ z‖⁻¹) • tube4dChordQ z‖ < 2 := by
              intro z hlo hhi
              have hmb := tube4dMu_bounds hr_pos hr_le_16 (by linarith)
              rw [tube4d_norm_rad_smul (by nlinarith only [hr_pos, hlo, hmb.1]) (by linarith)]
              linarith [hmb.2]
            have hlt_v : ∀ z : Euc4, ‖torusThickInvV z‖ ≤ 1 →
                ‖tube4dLambda ρ' ‖tube4dChordQ z‖ • rotAngle2D (tube4dTheta ‖tube4dChordQ z‖) (torusThickInvV z)‖ < 2 := by
              intro z hv
              have hlb := tube4dLambda_bounds (hle.trans hρ_le_one) (s := ‖tube4dChordQ z‖)
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le h0 hlb.1), norm_rotAngle2D]
              nlinarith only [hlb.2, hv, norm_nonneg (torusThickInvV z)]
            have hsc_eq : tube4dRadRot4D (tube4dMu r) (tube4dLambda ρ') tube4dTheta (tube4dChordInv z₁) =
                tube4dRadRot4D (tube4dMu r) (tube4dLambda ρ') tube4dTheta (tube4dChordInv z₂) := by
              have hc := congrArg tube4dChordInv hta_eq
              unfold tube4dPre2 tube4dRadRot4D tube4dChordInv at hc ⊢
              rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at hc ⊢
              rw [tube4d_chordInv_chordMap (hlt_q z₁ hq1_ge ha.2) (hlt_v z₁ hv1),
                  tube4d_chordInv_chordMap (hlt_q z₂ hq2_ge hb.2) (hlt_v z₂ hv2)] at hc
              exact hc
            have hci_eq := tube4dRadRot4D_injOn (S := Set.Ici (3 / 8 : ℝ))
              (fun s hs => by
                have := tube4dMu_bounds hr_pos hr_le_16 (by linarith [show 3/8 ≤ s from hs])
                nlinarith only [hr_pos, show 3/8 ≤ s from hs, this.1])
              ((tube4dMu_strictMonoOn hr_pos hr_le_16).injOn.mono fun s hs => by linarith [show 3/8 ≤ s from hs])
              (fun s _ => (lt_of_lt_of_le h0 (tube4dLambda_bounds (hle.trans hρ_le_one)).1).ne')
              ⟨by unfold tube4dChordInv; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hq1_ge,
               by unfold tube4dChordInv; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact norm_ne_zero_iff.mp (by linarith)⟩
              ⟨by unfold tube4dChordInv; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hq2_ge,
               by unfold tube4dChordInv; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact norm_ne_zero_iff.mp (by linarith)⟩
              hsc_eq
            rw [← tube4d_chordMap_chordInv ha.1, ← tube4d_chordMap_chordInv hb.1, hci_eq]
          · have hq1_ge : 3 / 8 ≤ ‖tube4dChordQ z₁‖ := le_of_not_gt fun h => h1 ⟨ha.1, h⟩
            have hmb1 := tube4dMu_bounds hr_pos hr_le_16 (by linarith)
            have hdsq1 := (hle1 ha).2; rw [hta_eq] at hdsq1
            nlinarith only [hdsq1, (hgt2 hb).2, hmb1.1, hmb1.2, ha.2, hr_pos, hq1_ge]
        · by_cases hb : z₂ ∈ tube4dChordDom ∧ ‖tube4dChordQ z₂‖ ≤ 1 / 2
          · have hq2_ge : 3 / 8 ≤ ‖tube4dChordQ z₂‖ := le_of_not_gt fun h => h2 ⟨hb.1, h⟩
            have hmb2 := tube4dMu_bounds hr_pos hr_le_16 (by linarith)
            have hdsq2 := (hle2 hb).2; rw [← hta_eq] at hdsq2
            nlinarith only [hdsq2, (hgt1 ha).2, hmb2.1, hmb2.2, hb.2, hr_pos, hq2_ge]
          · rw [← (hgt1 ha).1, ← (hgt2 hb).1, hta_eq]
  -- Helper: `z ∈ modelPuncturedTorus4D` with `‖q‖ < 3/8` maps into `K_neck`
  have hmem_Kneck : ∀ {ρ'}, 0 < ρ' → ρ' ≤ ρ → ∀ z ∈ modelPuncturedTorus4D,
      z ∈ tube4dChordDom → ‖tube4dChordQ z‖ < 3 / 8 → gMap ρ' z ∈ K_neck := by
    intro ρ' h0 hle z hz hcd hq
    obtain ⟨_, hd1, hv1⟩ := tube4d_modelPunc_bounds hz
    have hq_lo : 1 / 4 ≤ ‖tube4dChordQ z‖ := by
      have := tube4d_norm_sq_chordQ hcd; nlinarith only [this, hd1, norm_nonneg (tube4dChordQ z)]
    have hzU : z ∈ tube4dU1 := ⟨hcd, by linarith, by linarith, by linarith⟩
    rw [hg_eq1 z hzU]
    have hu := norm_tube4dNeckU b_q (by linarith : 0 < ‖tube4dChordQ z‖) (by linarith)
    exact ⟨tube4dPre1 b_q (ρ' / ρ) z,
      ⟨by unfold tube4dPre1; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hu]; linarith,
       by unfold tube4dPre1; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hu]; linarith,
       by unfold tube4dPre1; rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
            abs_of_pos (div_pos h0 hρ_pos)]
          exact (mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hρ_pos).mpr hle)).trans hv1⟩, rfl⟩
  refine ⟨{
    b_q := b_q
    sgn_out := sgnV1
    r := r
    ρ_max := ρ
    y_min := y_min
    hr_pos := hr_pos
    hr_lt_rH := hr_rH4
    hr_le_16 := hr_le_16
    hρ_pos := hρ_pos
    hρ_le_one := hρ_le_one
    hy_pos := hy_pos
    K_neck := K_neck
    hK_compact := hK_cpt
    hK_sub_box := hK_sub_box
    seamParam := tube4dSeamParam b_q
    torusMap := gMap
    torusOpenDom := dom
    htor_open := fun h0 hle => tube4d_isOpen_bij_fderiv (hUraw_open h0 hle) (hg_cdOn h0 hle)
    htor_dom := fun h0 hle => hdom_sub h0 hle
    htor_cd := fun h0 hle => (hg_cdOn h0 hle).mono fun _ hz => hz.1
    htor_bij := fun _ _ _ hz => hz.2
    htor_inj := fun h0 hle => hinj h0 hle
    himg_sub := by
      intro ρ' h0 hle _ ⟨z, hz, rfl⟩
      by_cases h1 : z ∈ tube4dChordDom ∧ ‖tube4dChordQ z‖ < 3 / 8
      · exact Or.inl (hmem_Kneck h0 hle z hz h1.1 h1.2)
      · obtain ⟨hf, hg, _, _, _⟩ := htorArg_props h0 hle z hz h1
        exact Or.inr ⟨torArg ρ' z, hf, hg.symm⟩
    himg_sub_sharp := by
      intro ρ' h0 hle _ ⟨z, hz, rfl⟩
      by_cases h1 : z ∈ tube4dChordDom ∧ ‖tube4dChordQ z‖ < 3 / 8
      · exact Or.inl (Or.inl (hmem_Kneck h0 hle z hz h1.1 h1.2))
      · obtain ⟨hf, hg, _, hle5, hgt5⟩ := htorArg_props h0 hle z hz h1
        rw [hg]
        by_cases h7 : z ∈ tube4dChordDom ∧ ‖tube4dChordQ z‖ ≤ 7 / 16
        · right
          rw [(hle5 ⟨h7.1, by linarith [h7.2]⟩).1]
          have hq_ge : 3 / 8 ≤ ‖tube4dChordQ z‖ := le_of_not_gt fun h => h1 ⟨h7.1, h⟩
          have hmb := tube4dMu_bounds hr_pos hr_le_16 (by linarith)
          have hlam := tube4dLambda_eq_lo (ρ' := ρ') (by linarith [h7.2])
          have hv := (tube4d_modelPunc_bounds hz).2.2
          refine ⟨tube4dPre2 r ρ' z, ⟨tube4dRadRot4D (tube4dMu r) (tube4dLambda ρ') tube4dTheta (tube4dChordInv z),
            ⟨?_, ?_, ?_⟩, rfl⟩, rfl⟩
          · unfold tube4dRadRot4D tube4dChordInv
            rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4,
              tube4d_norm_rad_smul (by nlinarith only [hr_pos, hq_ge, hmb.1]) (by linarith)]
            nlinarith only [hr_pos, hq_ge, hmb.1]
          · unfold tube4dRadRot4D tube4dChordInv
            rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4,
              tube4d_norm_rad_smul (by nlinarith only [hr_pos, hq_ge, hmb.1]) (by linarith)]
            linarith [hmb.2, h7.2]
          · unfold tube4dRadRot4D tube4dChordInv
            rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hlam,
              norm_smul, Real.norm_eq_abs, abs_of_pos h0, norm_rotAngle2D]
            exact mul_le_of_le_one_right h0.le hv
        · left; right
          refine ⟨torArg ρ' z, ⟨hf, ?_⟩, rfl⟩
          by_cases h5 : z ∈ tube4dChordDom ∧ ‖tube4dChordQ z‖ ≤ 1 / 2
          · have hqgt : 7 / 16 < ‖tube4dChordQ z‖ := lt_of_not_ge fun h => h7 ⟨h5.1, h⟩
            rw [mem_ofPred_eq, (hle5 h5).2, tube4dMu_eq_hi (by linarith)]; nlinarith only [hqgt]
          · rw [mem_ofPred_eq]; linarith [(hgt5 h5).2]
    himg_sub_punc := by
      intro ρ' h0 hle _ ⟨z, hz, rfl⟩
      by_cases h1 : z ∈ tube4dChordDom ∧ ‖tube4dChordQ z‖ < 3 / 8
      · exact Or.inl (hmem_Kneck h0 hle z hz h1.1 h1.2)
      · obtain ⟨hf, hg, hr2, _, _⟩ := htorArg_props h0 hle z hz h1
        exact Or.inr ⟨torArg ρ' z, ⟨hf, hr2⟩, hg.symm⟩
    hseam_glue := by
      intro ρ' h0 hle p
      let q : Euc 2 := (1 / 4 : ℝ) • tgReflX2D b_q p.1.1.1
      have hq_norm : ‖q‖ = 1 / 4 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), tgReflX2D_norm,
          mem_sphere_zero_iff_norm.mp p.2, mul_one]
      have hv_norm : ‖p.1.2.1‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2.2
      have hcd := tube4d_torusChordMap_mem_chordDom (q := q) (v := p.1.2.1) (by linarith) (by linarith)
      have hinv := tube4d_chordInv_chordMap (q := q) (v := p.1.2.1) (by linarith) (by linarith)
      have hq_eq : tube4dChordQ (torusChordMap (euc2ProdToEuc4 (q, p.1.2.1))) = q := by
        simpa [tube4dChordInv, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg euc4FstCLM hinv
      have hv_eq : torusThickInvV (torusChordMap (euc2ProdToEuc4 (q, p.1.2.1))) = p.1.2.1 := by
        simpa [tube4dChordInv, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg euc4SndCLM hinv
      have hzU : torusChordMap (euc2ProdToEuc4 (q, p.1.2.1)) ∈ tube4dU1 :=
        ⟨hcd, by rw [hq_eq, hq_norm]; norm_num, by rw [hq_eq, hq_norm]; norm_num, by rw [hv_eq]; linarith⟩
      have hu_eq : tube4dNeckU b_q q = p.1.1.1 := by
        unfold tube4dNeckU; rw [hq_norm]; dsimp only [q]
        rw [map_smul, map_smul, tgReflX2D_invol, smul_smul]; norm_num
      have hv_sc : ‖(ρ' / ρ) • p.1.2.1‖ ≤ 9 / 8 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos h0 hρ_pos)]
        exact ((mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hρ_pos).mpr hle)).trans hv_norm).trans (by norm_num)
      have hw_ball : euc2ProdToEuc4 (r • p.1.1.1, ρ' • p.1.2.1) ∈ Metric.ball (0 : Euc4) r_H := by
        rw [mem_ball_zero_iff]
        calc ‖euc2ProdToEuc4 (r • p.1.1.1, ρ' • p.1.2.1)‖
            ≤ ‖r • p.1.1.1‖ + ‖ρ' • p.1.2.1‖ := tube4d_norm_euc2ProdToEuc4_le _ _
          _ = r + ρ' * ‖p.1.2.1‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr_pos,
                abs_of_pos h0, mem_sphere_zero_iff_norm.mp p.2, mul_one]
          _ < r_H := by nlinarith only [hr_rH4, hρ_rH4, h0, hle, hv_norm]
      have ht_eq : torusThickMap (tube4dSeamParam b_q ⟨p.1.1.1, p.2⟩).1.1.1
          (tube4dSeamParam b_q ⟨p.1.1.1, p.2⟩).1.2.1 p.1.2.1 =
          torusChordMap (euc2ProdToEuc4 (q, p.1.2.1)) := by
        unfold torusChordMap; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
      rw [ht_eq, hg_eq1 _ hzU]; dsimp only [f₁, tube4dPre1]
      rw [hq_eq, hv_eq, hu_eq,
        hOuter_match p.1.1.1 ((ρ' / ρ) • p.1.2.1)
          (by rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num)
          (by rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num) hv_sc,
        smul_smul, mul_div_cancel₀ _ hρ_pos.ne', (hHs_lift _ hw_ball).2]
    houter_collar := by
      intro ρ' h0 hle q v hq_lo hq_hi hv_lt
      have hcd := tube4d_torusChordMap_mem_chordDom (q := q) (v := v) (by linarith) (by linarith)
      have hinv := tube4d_chordInv_chordMap (q := q) (v := v) (by linarith) (by linarith)
      have hq_eq : tube4dChordQ (torusChordMap (euc2ProdToEuc4 (q, v))) = q := by
        simpa [tube4dChordInv, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg euc4FstCLM hinv
      have hv_eq : torusThickInvV (torusChordMap (euc2ProdToEuc4 (q, v))) = v := by
        simpa [tube4dChordInv, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg euc4SndCLM hinv
      have hzU : torusChordMap (euc2ProdToEuc4 (q, v)) ∈ tube4dU1 :=
        ⟨hcd, by rw [hq_eq]; linarith, by rw [hq_eq]; linarith, by rw [hv_eq]; linarith⟩
      have hu_norm := norm_tube4dNeckU b_q (by linarith : 0 < ‖q‖) (by linarith)
      have hv_sc : ‖(ρ' / ρ) • v‖ ≤ 9 / 8 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos h0 hρ_pos)]
        exact ((mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hρ_pos).mpr hle)).trans hv_lt.le).trans (by norm_num)
      have hw_ball : euc2ProdToEuc4 (r • tube4dNeckU b_q q, ρ' • v) ∈ Metric.ball (0 : Euc4) r_H := by
        rw [mem_ball_zero_iff]
        calc ‖euc2ProdToEuc4 (r • tube4dNeckU b_q q, ρ' • v)‖
            ≤ ‖r • tube4dNeckU b_q q‖ + ‖ρ' • v‖ := tube4d_norm_euc2ProdToEuc4_le _ _
          _ = r * (2 - 4 * ‖q‖) + ρ' * ‖v‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr_pos,
                abs_of_pos h0, hu_norm]
          _ < r_H := by nlinarith only [hr_pos, hr_rH4, hρ_rH4, h0, hle, hq_lo, hv_lt]
      rw [hg_eq1 _ hzU]; dsimp only [f₁, tube4dPre1]
      rw [hq_eq, hv_eq,
        hOuter_match (tube4dNeckU b_q q) ((ρ' / ρ) • v)
          (by rw [hu_norm]; linarith) (by rw [hu_norm]; linarith) hv_sc,
        smul_smul, mul_div_cancel₀ _ hρ_pos.ne', (hHs_lift _ hw_ball).2]
    hstart_local_disj := by
      intro ρ' h0 hle z hz ⟨hcd, hq_gt, hq_le⟩ u_s w_s hus_lo hus_hi hws
      have hv := (tube4d_modelPunc_bounds hz).2.2
      have hzU : z ∈ tube4dU1 := ⟨hcd, by linarith, by linarith, by linarith⟩
      rw [hg_eq1 z hzU]; dsimp only [f₁, tube4dPre1]
      have hu_norm := norm_tube4dNeckU b_q (by linarith : 0 < ‖tube4dChordQ z‖) (by linarith)
      have hv_sc : ‖(ρ' / ρ) • torusThickInvV z‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos h0 hρ_pos)]
        exact (mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hρ_pos).mpr hle)).trans hv
      have hws_ball : euc2ProdToEuc4 (u_s, w_s) ∈ Metric.ball (0 : Euc4) r_H := by
        rw [mem_ball_zero_iff]
        calc ‖euc2ProdToEuc4 (u_s, w_s)‖ ≤ ‖u_s‖ + ‖w_s‖ := tube4d_norm_euc2ProdToEuc4_le _ _
          _ < r_H := by linarith [hρ_rH4, hle]
      have hp1 := hpre₁_bounds h0 hle z hzU
      have hbox := hbox_sub (hBox_bounds (tube4dPre1 b_q (ρ' / ρ) z) hp1.1 hp1.2.1 hp1.2.2).2
      rw [← (hHs_lift _ hws_ball).2]
      intro hEq
      exact hStart_disj (tube4dNeckU b_q (tube4dChordQ z)) ((ρ' / ρ) • torusThickInvV z) u_s w_s
        (by rw [hu_norm]; linarith) (by rw [hu_norm]; linarith) hv_sc
        hus_lo hus_hi (hws.trans hle) (hΨ_inj hbox (hHs_lift _ hws_ball).1 hEq)
    hbasisA_eq := by
      intro ρ' h0 hle p
      have hfull : torusBasisAMap p ∈ swarmFullThickTorus4D :=
        ⟨p.1.1.1, rotAngle2D ((1 / 8 : ℝ) * p.1.2.1 0) torusAntiE0,
          rotAngle2D ((1 / 8 : ℝ) * p.1.2.1 1) torusBaseE0,
          mem_sphere_zero_iff_norm.mp p.2, by rw [norm_rotAngle2D, norm_torusAntiE0],
          by rw [norm_rotAngle2D, norm_torusBaseE0], rfl⟩
      have hopen : torusBasisAMap p ∈ torusThickOpenDom :=
        torusThickMap_mem_openDom (mem_sphere_zero_iff_norm.mp p.2)
          (by rw [norm_rotAngle2D, norm_torusAntiE0]) (by rw [norm_rotAngle2D, norm_torusBaseE0])
      exact hg_eq3 h0 hle _ ⟨⟨hT_dom sgnV1 hfull, hopen⟩, (tube4d_basis_dist_gt p).1⟩
    hbasisB_eq := by
      intro ρ' h0 hle p
      have hfull : torusBasisBMap p ∈ swarmFullThickTorus4D :=
        ⟨rotAngle2D ((1 / 8 : ℝ) * p.1.2.1 0) torusAntiE0, p.1.1.1,
          rotAngle2D ((1 / 8 : ℝ) * p.1.2.1 1) torusAntiE0,
          by rw [norm_rotAngle2D, norm_torusAntiE0], mem_sphere_zero_iff_norm.mp p.2,
          by rw [norm_rotAngle2D, norm_torusAntiE0], rfl⟩
      have hopen : torusBasisBMap p ∈ torusThickOpenDom :=
        torusThickMap_mem_openDom (by rw [norm_rotAngle2D, norm_torusAntiE0])
          (mem_sphere_zero_iff_norm.mp p.2) (by rw [norm_rotAngle2D, norm_torusAntiE0])
      exact hg_eq3 h0 hle _ ⟨⟨hT_dom sgnV1 hfull, hopen⟩, (tube4d_basis_dist_gt p).2⟩
  }, hr_smax.trans (min_le_left _ _), hρ_le_in.trans (min_le_left _ _)⟩

/-- **Seam Open-Neighborhood Helper (`tube4d_seam_open_of_outer_collar`)**. -/
theorem tube4d_seam_open_of_outer_collar
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {g : ℕ} {u : Fin g → Euc 2} {δ : Fin g → ℝ}
    (hδ0 : ∀ i, 0 < δ i) (hu_in : ∀ i, ‖u i‖ + δ i < 1)
    (hu_disj : Pairwise fun i j => δ i + δ j < ‖u i - u j‖)
    {F F_start : Euc4 → M} {UF : Set Euc4}
    (hUF_open : IsOpen UF)
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F UF)
    (hF_bij : ∀ z ∈ UF, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z))
    {j : Fin g} {ρ' : ℝ}
    (hF_eq_start : ∀ x v : Euc 2, ‖x‖ < δ j * (1 + 1 / 512) → ‖v‖ < 1 →
      euc2ProdToEuc4 (u j + x, v) ∈ UF ∧
      F (euc2ProdToEuc4 (u j + x, v)) = F_start (euc2ProdToEuc4 (x, ρ' • v)))
    {b_q : Bool} {torusMap : Euc4 → M}
    (houter : ∀ (q v : Euc 2), 1 / 4 ≤ ‖q‖ → ‖q‖ < 1 / 4 + 1 / 1024 → ‖v‖ < 1 →
      torusMap (torusChordMap (euc2ProdToEuc4 (q, v))) =
        F_start (euc2ProdToEuc4 (δ j • tube4dNeckU b_q q, ρ' • v)))
    (p : StandardHandle) (hp_seam : ‖(p.1 : Euc 2) - u j‖ = δ j) (hp_v : (p.2 : Euc 2) ∈ OpenD2) :
    ∃ W : Set M, IsOpen W ∧ F (handleToEuc4 p) ∈ W ∧
      W ⊆ F '' (handleToEuc4 '' (handleInterior ∩
        {q : StandardHandle | ∀ l, δ l < ‖(q.1 : Euc 2) - u l‖})) ∪
        (torusMap '' modelPuncturedTorus4DInt) ∪
        F '' (handleToEuc4 '' ({q : StandardHandle | ‖(q.1 : Euc 2) - u j‖ = δ j} ∩
          {q : StandardHandle | (q.2 : Euc 2) ∈ OpenD2})) := by
  classical
  have hδj := hδ0 j
  have hgap_ex : ∃ η_g > 0, η_g < δ j / 512 ∧ ‖u j‖ + δ j + η_g < 1 ∧
      ∀ l : Fin g, l ≠ j → δ l + (δ j + η_g) < ‖u l - u j‖ := by
    let S : Set ℝ := {δ j / 512, (1 - (‖u j‖ + δ j)) / 2} ∪
      (fun l : {l : Fin g // l ≠ j} => (‖u l.1 - u j‖ - (δ l.1 + δ j)) / 2) '' Set.univ
    have hS_fin : S.Finite := (Set.toFinite _).union (Set.finite_univ.image _)
    have hS_ne : hS_fin.toFinset.Nonempty :=
      ⟨δ j / 512, hS_fin.mem_toFinset.mpr (Or.inl (Or.inl rfl))⟩
    have hS_pos : ∀ x ∈ S, 0 < x := by
      rintro x ((rfl | rfl) | ⟨⟨l, hlj⟩, -, rfl⟩)
      · linarith
      · linarith [hu_in j]
      · have := hu_disj hlj; linarith
    let m := hS_fin.toFinset.min' hS_ne
    have hm_pos : 0 < m := hS_pos m (hS_fin.mem_toFinset.mp (Finset.min'_mem _ _))
    have hlt : ∀ x ∈ S, m / 2 < x := fun x hx =>
      lt_of_lt_of_le (half_lt_self hm_pos) (Finset.min'_le _ _ (hS_fin.mem_toFinset.mpr hx))
    refine ⟨m / 2, half_pos hm_pos, hlt _ (Or.inl (Or.inl rfl)),
      by have := hlt _ (Or.inl (Or.inr rfl)); linarith [hu_in j],
      fun l hlj => by have := hlt _ (Or.inr ⟨⟨l, hlj⟩, trivial, rfl⟩); linarith [hu_disj hlj]⟩
  obtain ⟨η_g, hη0, hη_512, hη_in, hη_gap⟩ := hgap_ex
  let V : Set Euc4 := {z : Euc4 |
    δ j - η_g < ‖(euc4ToEuc2Prod z).1 - u j‖ ∧
    ‖(euc4ToEuc2Prod z).1 - u j‖ < δ j + η_g ∧
    ‖(euc4ToEuc2Prod z).2‖ < 1}
  have hV_open : IsOpen V :=
    (isOpen_lt continuous_const (euc4FstCLM.continuous.sub continuous_const).norm).inter
      ((isOpen_lt (euc4FstCLM.continuous.sub continuous_const).norm continuous_const).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  have hV_sub : V ⊆ UF := by
    intro z hz
    have h := (hF_eq_start ((euc4ToEuc2Prod z).1 - u j) (euc4ToEuc2Prod z).2
      (by linarith [hz.2.1, hη_512]) hz.2.2).1
    rwa [add_sub_cancel, euc2ProdToEuc4_euc4ToEuc2Prod] at h
  have hpV : handleToEuc4 p ∈ V := by
    refine ⟨?_, ?_, ?_⟩
    · rw [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith
    · rw [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith
    · rw [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_ball_zero_iff.mp hp_v
  refine ⟨F '' V, isOpen_image_of_contMDiffOn_bijective_fderiv hUF_open hF_cd hF_bij hV_open hV_sub,
    ⟨handleToEuc4 p, hpV, rfl⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  set x := (euc4ToEuc2Prod z).1 - u j
  set v := (euc4ToEuc2Prod z).2
  have hz_eq : z = euc2ProdToEuc4 (u j + x, v) := by
    dsimp only [x, v]; rw [add_sub_cancel, euc2ProdToEuc4_euc4ToEuc2Prod]
  have hux_lt : ‖u j + x‖ < 1 := (norm_add_le (u j) x).trans_lt (by linarith [hz.2.1, hη_in])
  let qH : StandardHandle :=
    (⟨u j + x, mem_closedBall_zero_iff.mpr hux_lt.le⟩,
     ⟨v, mem_closedBall_zero_iff.mpr hz.2.2.le⟩)
  rcases lt_trichotomy ‖x‖ (δ j) with hlt | heq | hgt
  · left; right
    have hx_pos : 0 < ‖x‖ := by linarith [hz.1, hη_512]
    let t : ℝ := (2 - ‖x‖ / δ j) / 4
    have ht_gt : 1 / 4 < t := by
      dsimp only [t]; have : ‖x‖ / δ j < 1 := (div_lt_one hδj).mpr hlt; linarith
    have ht_lt : t < 1 / 4 + 1 / 1024 := by
      dsimp only [t]
      have : 1 - 1 / 512 < ‖x‖ / δ j := by rw [lt_div_iff₀ hδj]; linarith [hz.1, hη_512]
      linarith
    have h2m4t : 2 - 4 * t = ‖x‖ / δ j := by dsimp only [t]; ring
    let q : Euc 2 := (t * ‖x‖⁻¹) • tgReflX2D b_q x
    have hq_norm : ‖q‖ = t := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos (by linarith) (inv_pos.mpr hx_pos)),
        tgReflX2D_norm, mul_assoc, inv_mul_cancel₀ hx_pos.ne', mul_one]
    have hneck : δ j • tube4dNeckU b_q q = x := by
      unfold tube4dNeckU; rw [hq_norm]; dsimp only [q]
      rw [map_smul, map_smul, tgReflX2D_invol, smul_smul, smul_smul, h2m4t]
      have hcoeff : δ j * ((‖x‖ / δ j * t⁻¹) * (t * ‖x‖⁻¹)) = 1 := by
        field_simp [hδj.ne', hx_pos.ne', show t ≠ 0 by linarith]
      have hassoc : δ j * (‖x‖ / δ j * t⁻¹) * (t * ‖x‖⁻¹) = 1 := by
        rw [mul_assoc]; exact hcoeff
      rw [hassoc, one_smul]
    have hq0 : |q 0| ≤ 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 0).trans (by linarith [hq_norm, ht_lt])
    have hq1 : |q 1| ≤ 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 1).trans (by linarith [hq_norm, ht_lt])
    refine ⟨torusChordMap (euc2ProdToEuc4 (q, v)), ?_, ?_⟩
    · refine ⟨((⟨chordS1 (q 0), mem_sphere_zero_iff_norm.mpr (norm_chordS1 hq0)⟩,
          ⟨chordS1 (q 1), mem_sphere_zero_iff_norm.mpr (norm_chordS1 hq1)⟩),
          ⟨v, mem_closedBall_zero_iff.mpr hz.2.2.le⟩), ⟨?_, mem_ball_zero_iff.mpr hz.2.2⟩, rfl⟩
      change (1 / 16 : ℝ) < ‖chordS1 (q 0) - torusBaseE0‖ ^ 2 + ‖chordS1 (q 1) - torusBaseE0‖ ^ 2
      rw [norm_sq_chordS1_sub_e0 hq0, norm_sq_chordS1_sub_e0 hq1]
      have hsq : q 0 ^ 2 + q 1 ^ 2 = ‖q‖ ^ 2 := by
        have h := (EuclideanSpace.norm_sq_eq q).symm; rw [Fin.sum_univ_two] at h
        simpa [Real.norm_eq_abs, sq_abs] using h
      rw [hsq, hq_norm]; nlinarith only [ht_gt]
    · rw [houter q v (by linarith [hq_norm, ht_gt]) (by linarith [hq_norm, ht_lt]) hz.2.2, hneck,
        hz_eq, (hF_eq_start x v (by linarith [hz.2.1, hη_512]) hz.2.2).2]
  · right
    exact ⟨z, ⟨qH, ⟨by change ‖u j + x - u j‖ = δ j; rwa [add_sub_cancel_left],
      mem_ball_zero_iff.mpr hz.2.2⟩, hz_eq.symm⟩, rfl⟩
  · left; left
    refine ⟨z, ⟨qH, ⟨⟨mem_ball_zero_iff.mpr hux_lt, mem_ball_zero_iff.mpr hz.2.2⟩, fun l => ?_⟩,
      hz_eq.symm⟩, rfl⟩
    change δ l < ‖u j + x - u l‖
    by_cases hlj : l = j
    · subst hlj; rwa [add_sub_cancel_left]
    · have hgap := hη_gap l hlj
      have htri : ‖u l - u j‖ ≤ ‖u j + x - u l‖ + ‖x‖ := by
        have heq : u l - u j = -(u j + x - u l) + x := by abel
        conv_lhs => rw [heq]
        calc ‖-(u j + x - u l) + x‖ ≤ ‖-(u j + x - u l)‖ + ‖x‖ := norm_add_le _ _
          _ = ‖u j + x - u l‖ + ‖x‖ := by rw [norm_neg]
      linarith [hz.2.1]

end MasterGlue

end Poincare4DModern.Core
