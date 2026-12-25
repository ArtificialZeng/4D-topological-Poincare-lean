-- AUTO-GENERATED W4 V5 PORT from `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusNeckGlue4D.lean`
-- by AGY #60 (`../tmp/port_torus_v5.py`). Targets `P1AStage4TorusAttachments_v5_canon`.

import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusNeckDisj4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusParallelLift4D_V5
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3DiscAvoidingArcs4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18SeamCollarAndGlue4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Stage-1 Multi-Strip 2D Routing, Transverse Germ Pullback & Glued `modelPuncturedTorus4D` Neck Engine
(`BKKPR15_16Stage4_SwarmTorusNeckGlue4D`)

Provides the reusable smooth 4D geometric engines for Frontier #3 Obligation 1 (and Stage 2):

1. **`swarmNeckGlue_exists_disjoint_2d_strips_in_ball`**:
   Iteratively invokes `exists_arc_avoiding_disjoint_closedDiscs_openD2` and
   `EmbeddedDisc2D.ofGlobalDiffeoEllipse` inside `ball (0 : Euc 2) R` (`R > 0`) to route `m`
   pairwise disjoint smooth 2D tubular strips `Φ i : Euc 2 ≃ₜ Euc 2` (`Φ i 0 = a i`,
   `Φ i (1, 0) = b i`) on `[-ε, 1 + ε] × [-ε, ε]` inside `ball 0 R \ Z`.

2. **`exists_local_pullback_germ_transverse`**:
   Pulls back ANY smooth regular 4D sheet `F` intersecting a smooth regular 4D guide chart `Ψ`
   transversely along `{y = 0}` at `z₀ = (0, s₀)` via the Inverse Function Theorem, producing
   `r_H > 0` and `H : Euc4 → Euc4` satisfying ALL hypotheses of `exists_matched_tubeNeck4D_disj`
   (smoothness, `H 0 = 0`, bijective `fderiv ℝ H 0`, bijective `fst ∘ dH(0) ∘ ι₁`, and strict
   axis avoidance `(H (u, 0)).1 ≠ 0` on `0 < ‖u‖ < r_H`).

3. **`torusChordInv` / `torusChordOpenDom` & Radial Gluing Profiles (`swarmTorMu`, `swarmTorLambda`)**:
   Explicit mutual `C^∞` inverse of `torusChordMap`, radial chord expansion on `[5/16, 3/8]`,
   and normal-fiber taper on `[3/8, 7/16]` fixing `{‖θ - e₀‖² + ‖φ - e₀‖² > 1/4}` (hence BOTH
   `torusBasisAMap` and `torusBasisBMap`) identically.

4. **`exists_glued_neck_torus_chart_4d`**:
   Consumes `exists_matched_tubeNeck4D_disj` (`SwarmTorusNeckDisj4D`) and produces FIXED
   `b_q, sgnV1, r, ρ_max, y_min > 0`, compact neck envelope `K_neck`, and `seamParam`, together
   with a smooth, regular, globally injective `modelPuncturedTorus4D` chart family
   `(torusMap ρ', torusOpenDom ρ')` for **every** `ρ' ∈ (0, ρ_max]` simultaneously!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

namespace SwarmV5

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff RealInnerProductSpace

/-! ## Section 1: Open Regularity & Transverse Germ Pullback -/

section OpenRegAndPullback

private lemma exists_open_bij_fderiv_euc4 {f : Euc4 → Euc4} {U : Set Euc4}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) {z : Euc4} (hz : z ∈ U)
    (hb : Function.Bijective (fderiv ℝ f z)) :
    ∃ W : Set Euc4, IsOpen W ∧ z ∈ W ∧ W ⊆ U ∧ ∀ w ∈ W, Function.Bijective (fderiv ℝ f w) := by
  let e : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective (fderiv ℝ f z)
    (LinearMap.ker_eq_bot.mpr hb.1) (LinearMap.range_eq_top.mpr hb.2)
  have hnorm_pos : 0 < ‖(e.symm : Euc4 →L[ℝ] Euc4)‖ := by
    by_contra hle
    push Not at hle
    have h0 : (e.symm : Euc4 →L[ℝ] Euc4) = 0 := norm_le_zero_iff.mp hle
    have hv : (WithLp.toLp 2 ![(1 : ℝ), 0, 0, 0] : Euc4) = 0 := by
      have := e.symm_apply_apply (WithLp.toLp 2 ![(1 : ℝ), 0, 0, 0] : Euc4)
      rw [show e.symm (e _) = (e.symm : Euc4 →L[ℝ] Euc4) (e _) from rfl, h0] at this
      simpa using this.symm
    have h10 : (1 : ℝ) = 0 := congrArg (fun x : Euc4 => x 0) hv
    norm_num at h10
  let δ : ℝ := (2 * ‖(e.symm : Euc4 →L[ℝ] Euc4)‖)⁻¹
  have hδ : 0 < δ := inv_pos.mpr (by positivity)
  have hcont : ContinuousOn (fderiv ℝ f) U :=
    hf.continuousOn_fderiv_of_isOpen hU (by simp)
  let W : Set Euc4 := U ∩ (fderiv ℝ f) ⁻¹' Metric.ball (fderiv ℝ f z) δ
  have hW_open : IsOpen W := hcont.isOpen_inter_preimage hU Metric.isOpen_ball
  refine ⟨W, hW_open, ⟨hz, Metric.mem_ball_self hδ⟩, inter_subset_left, fun w hw => ?_⟩
  have hdist : ‖fderiv ℝ f w - fderiv ℝ f z‖ < δ := by
    simpa [Metric.mem_ball, dist_eq_norm] using hw.2
  have hinj : Function.Injective (fderiv ℝ f w) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hv0
    have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    have hev : e v = -((fderiv ℝ f w - fderiv ℝ f z) v) := by
      simp [e, hv]
    have hle1 : ‖v‖ ≤ ‖(e.symm : Euc4 →L[ℝ] Euc4)‖ * ‖e v‖ := by
      conv_lhs => rw [← e.symm_apply_apply v]
      exact (e.symm : Euc4 →L[ℝ] Euc4).le_opNorm (e v)
    have hle2 : ‖e v‖ ≤ ‖fderiv ℝ f w - fderiv ℝ f z‖ * ‖v‖ := by
      rw [hev, norm_neg]
      exact (fderiv ℝ f w - fderiv ℝ f z).le_opNorm v
    have hmul : ‖(e.symm : Euc4 →L[ℝ] Euc4)‖ * δ = 1 / 2 := by
      dsimp only [δ]; field_simp [hnorm_pos.ne']
    have hlt : ‖(e.symm : Euc4 →L[ℝ] Euc4)‖ * ‖fderiv ℝ f w - fderiv ℝ f z‖ < 1 / 2 := by
      rw [← hmul]; exact mul_lt_mul_of_pos_left hdist hnorm_pos
    nlinarith [hle1, hle2, hlt, hvp, norm_nonneg (e v)]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

lemma exists_open_bij_fderiv_mfld {M : Type} [MetricSpace M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {f : Euc4 → M} {U : Set Euc4}
    (hU : IsOpen U) (hf : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ f U)
    {z : Euc4} (hz : z ∈ U)
    (hb : Function.Bijective (fderiv ℝ (chartAt Euc4 (f z) ∘ f) z)) :
    ∃ W : Set Euc4, IsOpen W ∧ z ∈ W ∧ W ⊆ U ∧
      ∀ w ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (f w) ∘ f) w) := by
  let ch := chartAt Euc4 (f z)
  let U0 : Set Euc4 := U ∩ f ⁻¹' ch.source
  have hU0_open : IsOpen U0 := hf.continuousOn.isOpen_inter_preimage hU ch.open_source
  have hz0 : z ∈ U0 := ⟨hz, mem_chart_source Euc4 (f z)⟩
  have hcd0 : ContDiffOn ℝ ∞ (ch ∘ f) U0 := by
    refine contMDiffOn_iff_contDiffOn.mp ?_
    exact (contMDiffOn_chart (x := f z)).comp (hf.mono inter_subset_left) inter_subset_right
  obtain ⟨W, hW_open, hzW, hWU0, hW_bij⟩ := exists_open_bij_fderiv_euc4 hU0_open hcd0 hz0 hb
  refine ⟨W, hW_open, hzW, hWU0.trans inter_subset_left, fun w hw => ?_⟩
  have hfw_src : f w ∈ ch.source := (hWU0 hw).2
  have hfw_src' : f w ∈ (chartAt Euc4 (f w)).source := mem_chart_source Euc4 (f w)
  let tr : Euc4 → Euc4 := chartAt Euc4 (f w) ∘ ch.symm
  let tri : Euc4 → Euc4 := ch ∘ (chartAt Euc4 (f w)).symm
  have htr_cd : ContDiffAt ℝ ∞ tr (ch (f w)) :=
    contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := f w)).contMDiffAt
          (by rw [ch.left_inv hfw_src]; exact (chartAt Euc4 (f w)).open_source.mem_nhds hfw_src')).comp
        (ch (f w))
        ((contMDiffOn_chart_symm (I := 𝓘(ℝ, Euc4)) (x := f z)).contMDiffAt
          (ch.open_target.mem_nhds (ch.map_source hfw_src))))
  have htri_cd : ContDiffAt ℝ ∞ tri (chartAt Euc4 (f w) (f w)) :=
    contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := f z)).contMDiffAt
          (by rw [(chartAt Euc4 (f w)).left_inv hfw_src']; exact ch.open_source.mem_nhds hfw_src)).comp
        (chartAt Euc4 (f w) (f w))
        ((contMDiffOn_chart_symm (I := 𝓘(ℝ, Euc4)) (x := f w)).contMDiffAt
          ((chartAt Euc4 (f w)).open_target.mem_nhds ((chartAt Euc4 (f w)).map_source hfw_src'))))
  have htr_bij : Function.Bijective (fderiv ℝ tr (ch (f w))) := by
    have hev : tri ∘ tr =ᶠ[𝓝 (ch (f w))] id := by
      have hV : IsOpen (ch.target ∩ ch.symm ⁻¹' (chartAt Euc4 (f w)).source) :=
        ch.continuousOn_symm.isOpen_inter_preimage ch.open_target (chartAt Euc4 (f w)).open_source
      filter_upwards [hV.mem_nhds ⟨ch.map_source hfw_src, by
        change ch.symm (ch (f w)) ∈ (chartAt Euc4 (f w)).source
        rwa [ch.left_inv hfw_src]⟩] with y hy
      change ch ((chartAt Euc4 (f w)).symm (chartAt Euc4 (f w) (ch.symm y))) = y
      rw [(chartAt Euc4 (f w)).left_inv hy.2, ch.right_inv hy.1]
    have hcomp : (fderiv ℝ tri (tr (ch (f w)))).comp (fderiv ℝ tr (ch (f w))) =
        ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp (ch (f w))
        (by change DifferentiableAt ℝ tri (chartAt Euc4 (f w) (ch.symm (ch (f w))))
            rw [ch.left_inv hfw_src]; exact htri_cd.differentiableAt (by simp))
        (htr_cd.differentiableAt (by simp)),
        hev.fderiv_eq, fderiv_id]
    have hinj : Function.Injective (fderiv ℝ tr (ch (f w))) := fun a b hab => by
      calc a = fderiv ℝ tri (tr (ch (f w))) (fderiv ℝ tr (ch (f w)) a) := by
                simpa using (congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hcomp).symm
        _ = fderiv ℝ tri (tr (ch (f w))) (fderiv ℝ tr (ch (f w)) b) := by rw [hab]
        _ = b := by simpa using congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hcomp
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hev_f : chartAt Euc4 (f w) ∘ f =ᶠ[𝓝 w] tr ∘ (ch ∘ f) := by
    filter_upwards [hU0_open.mem_nhds (hWU0 hw)] with y hy
    change chartAt Euc4 (f w) (f y) = chartAt Euc4 (f w) (ch.symm (ch (f y)))
    rw [ch.left_inv hy.2]
  rw [hev_f.fderiv_eq,
    fderiv_comp w (htr_cd.differentiableAt (by simp))
      ((hcd0.contDiffAt (hU0_open.mem_nhds (hWU0 hw))).differentiableAt (by simp))]
  exact htr_bij.comp (hW_bij w hw)

lemma comp_bij_fderiv_mfld {M : Type} [MetricSpace M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {f : Euc4 → M} {g : Euc4 → Euc4} {U : Set Euc4}
    (hU : IsOpen U) (hf : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ f U)
    (hf_bij : ∀ w ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (f w) ∘ f) w))
    {z : Euc4} (hg_cd : ContDiffAt ℝ ∞ g z) (hgz : g z ∈ U)
    (hg_bij : Function.Bijective (fderiv ℝ g z)) :
    Function.Bijective (fderiv ℝ (chartAt Euc4 (f (g z)) ∘ (f ∘ g)) z) := by
  have hcf_cd : ContDiffAt ℝ ∞ (chartAt Euc4 (f (g z)) ∘ f) (g z) :=
    contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := f (g z))).contMDiffAt
          ((chartAt Euc4 (f (g z))).open_source.mem_nhds (mem_chart_source Euc4 (f (g z))))).comp
        (g z) (hf.contMDiffAt (hU.mem_nhds hgz)))
  rw [show chartAt Euc4 (f (g z)) ∘ (f ∘ g) = (chartAt Euc4 (f (g z)) ∘ f) ∘ g from rfl,
    fderiv_comp z (hcf_cd.differentiableAt (by simp)) (hg_cd.differentiableAt (by simp))]
  exact (hf_bij (g z) hgz).comp hg_bij

private lemma bijective_fderiv_of_left_inv_nhds {n : ℕ} {f g : Euc n → Euc n} {z : Euc n}
    (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g (f z))
    (hinv : g ∘ f =ᶠ[𝓝 z] id) :
    Function.Bijective (fderiv ℝ f z) := by
  have hcomp : (fderiv ℝ g (f z)).comp (fderiv ℝ f z) = ContinuousLinearMap.id ℝ (Euc n) := by
    rw [← fderiv_comp z (hg.differentiableAt (by simp)) (hf.differentiableAt (by simp)),
      hinv.fderiv_eq, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ f z) := fun a b hab => by
    calc a = fderiv ℝ g (f z) (fderiv ℝ f z a) := by
              simpa using (congrArg (fun L : Euc n →L[ℝ] Euc n => L a) hcomp).symm
      _ = fderiv ℝ g (f z) (fderiv ℝ f z b) := by rw [hab]
      _ = b := by simpa using congrArg (fun L : Euc n →L[ℝ] Euc n => L b) hcomp
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

private lemma glue_contDiffAt_localInverse_euc4 {ψ : Euc4 → Euc4} {U : Set Euc4}
    (hU : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U)
    {loc : OpenPartialHomeomorph Euc4 Euc4}
    (hloc_eq : ∀ x ∈ loc.source, loc x = ψ x)
    {y : Euc4} (hyt : y ∈ loc.target) (hxU : loc.symm y ∈ U)
    (hbij : Function.Bijective (fderiv ℝ ψ (loc.symm y))) :
    ContDiffAt ℝ ∞ loc.symm y := by
  set x := loc.symm y
  have hψ_x : ContDiffAt ℝ ∞ ψ x := hψ.contDiffAt (hU.mem_nhds hxU)
  let Lx : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective (fderiv ℝ ψ x)
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
  have hstr_x : HasStrictFDerivAt ψ (Lx : Euc4 →L[ℝ] Euc4) x :=
    hψ_x.hasStrictFDerivAt_fderiv (by simp)
  let loc_x := hstr_x.toOpenPartialHomeomorph ψ
  have hxy : ψ x = y := by rw [← hloc_eq x (loc.map_target hyt)]; exact loc.right_inv hyt
  have hinv_x : ContDiffAt ℝ ∞ loc_x.symm y := by
    rw [← hxy]; exact hψ_x.to_localInverse hstr_x.hasFDerivAt (by simp)
  have hev_sym : loc.symm =ᶠ[𝓝 y] loc_x.symm := by
    have hsrc_x : x ∈ loc_x.source := hstr_x.mem_toOpenPartialHomeomorph_source
    have htgt_x : y ∈ loc_x.target := hxy ▸ loc_x.map_source hsrc_x
    have hO : IsOpen (loc.target ∩ loc_x.target ∩ loc.symm ⁻¹' loc_x.source) :=
      (loc.continuousOn_symm.mono inter_subset_left).isOpen_inter_preimage
        (loc.open_target.inter loc_x.open_target) loc_x.open_source
    filter_upwards [hO.mem_nhds ⟨⟨hyt, htgt_x⟩, hsrc_x⟩] with y' hy'
    have h1 : loc_x (loc.symm y') = y' := by
      change ψ (loc.symm y') = y'
      rw [← hloc_eq _ (loc.map_target hy'.1.1)]; exact loc.right_inv hy'.1.1
    calc loc.symm y' = loc_x.symm (loc_x (loc.symm y')) := (loc_x.left_inv hy'.2).symm
      _ = loc_x.symm y' := by rw [h1]
  exact hinv_x.congr_of_eventuallyEq hev_sym

set_option maxHeartbeats 800000 in
/-- **Transverse Local Germ Pullback**: pulls back a smooth regular 4D sheet `F` (centered at `0`)
through a smooth regular 4D guide chart `Ψ` at `z₀ = (0, s₀)` whenever `F(·, 0)` and `Ψ(0, ·)`
intersect transversely at `(0, s₀)`. Outputs `r_H > 0` and `H : Euc4 → Euc4` satisfying ALL germ
hypotheses of `exists_matched_tubeNeck4D_disj`! -/
theorem exists_local_pullback_germ_transverse
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {Ψ : Euc4 → M} {U_Ψ : Set Euc4} {s₀ : Euc 2}
    (hUΨ_open : IsOpen U_Ψ)
    (hz₀_mem : euc2ProdToEuc4 (0, s₀) ∈ U_Ψ)
    (hΨ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ U_Ψ)
    (hΨ_bij : Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ (euc2ProdToEuc4 (0, s₀))) ∘ Ψ)
      (euc2ProdToEuc4 (0, s₀))))
    {F : Euc4 → M} {U_F : Set Euc4}
    (hUF_open : IsOpen U_F) (h0_mem : (0 : Euc4) ∈ U_F)
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F U_F)
    (hF_bij : Function.Bijective (fderiv ℝ (chartAt Euc4 (F 0) ∘ F) 0))
    (hEq0 : F 0 = Ψ (euc2ProdToEuc4 (0, s₀)))
    (hTrans : IsManifoldTransverseAt 4
      (fun u : Euc 2 => F (euc2ProdToEuc4 (u, 0)))
      (fun s : Euc 2 => Ψ (euc2ProdToEuc4 (0, s))) 0 s₀) :
    ∃ (r_H : ℝ) (H : Euc4 → Euc4),
      0 < r_H ∧
      Metric.ball (0 : Euc4) r_H ⊆ U_F ∧
      ContDiffOn ℝ ∞ H (Metric.ball (0 : Euc4) r_H) ∧
      H 0 = 0 ∧
      Function.Bijective (fderiv ℝ H 0) ∧
      Function.Bijective (euc4FstCLM.comp ((fderiv ℝ H 0).comp (euc2ProdToEuc4CLM.comp
        ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))))) ∧
      (∀ u : Euc 2, 0 < ‖u‖ → ‖u‖ < r_H →
        (euc4ToEuc2Prod (H (euc2ProdToEuc4 (u, 0)))).1 ≠ 0) ∧
      (∀ w ∈ Metric.ball (0 : Euc4) r_H,
        euc2ProdToEuc4 (0, s₀) + H w ∈ U_Ψ ∧
        Ψ (euc2ProdToEuc4 (0, s₀) + H w) = F w) := by
  let z₀ : Euc4 := euc2ProdToEuc4 (0, s₀)
  let p₀ : M := Ψ z₀
  let ch := chartAt Euc4 p₀
  let ψ_euc : Euc4 → Euc4 := ch ∘ Ψ
  let f_euc : Euc4 → Euc4 := ch ∘ F
  have hψ_cd : ContDiffAt ℝ ∞ ψ_euc z₀ :=
    contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := p₀)).contMDiffAt
          (ch.open_source.mem_nhds (mem_chart_source Euc4 p₀))).comp z₀
        (hΨ_cd.contMDiffAt (hUΨ_open.mem_nhds hz₀_mem)))
  have hf_cd : ContDiffAt ℝ ∞ f_euc 0 :=
    contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := p₀)).contMDiffAt
          (ch.open_source.mem_nhds (hEq0 ▸ mem_chart_source Euc4 p₀))).comp (0 : Euc4)
        (hF_cd.contMDiffAt (hUF_open.mem_nhds h0_mem)))
  let Lψ : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective (fderiv ℝ ψ_euc z₀)
    (LinearMap.ker_eq_bot.mpr hΨ_bij.1) (LinearMap.range_eq_top.mpr hΨ_bij.2)
  have hψ_strict : HasStrictFDerivAt ψ_euc (Lψ : Euc4 →L[ℝ] Euc4) z₀ :=
    hψ_cd.hasStrictFDerivAt_fderiv (by simp)
  let loc := hψ_strict.toOpenPartialHomeomorph ψ_euc
  have hloc_inv_cd : ContDiffAt ℝ ∞ loc.symm (ψ_euc z₀) :=
    hψ_cd.to_localInverse hψ_strict.hasFDerivAt (by simp)
  have hloc_src : z₀ ∈ loc.source := hψ_strict.mem_toOpenPartialHomeomorph_source
  have hloc_tgt : ψ_euc z₀ ∈ loc.target := loc.map_source hloc_src
  let H : Euc4 → Euc4 := fun w => loc.symm (f_euc w) - z₀
  have hf0_eq : f_euc 0 = ψ_euc z₀ := congrArg ch hEq0
  have hH0 : H 0 = 0 := by
    dsimp only [H]; rw [hf0_eq]
    have : loc.symm (ψ_euc z₀) = z₀ := by
      change loc.symm (loc z₀) = z₀; exact loc.left_inv hloc_src
    rw [this, sub_self]
  have hH_cd0 : ContDiffAt ℝ ∞ H 0 :=
    ((hf0_eq.symm ▸ hloc_inv_cd : ContDiffAt ℝ ∞ loc.symm (f_euc 0)).comp (0 : Euc4) hf_cd).sub
      contDiffAt_const
  -- `Ψ (z₀ + H w) = F w` eventually near `0`
  have hEv_src : ∀ᶠ w in 𝓝 (0 : Euc4), w ∈ U_F ∧ F w ∈ ch.source ∧
      f_euc w ∈ loc.target ∧ loc.symm (f_euc w) ∈ U_Ψ ∧ Ψ (loc.symm (f_euc w)) ∈ ch.source := by
    have h1 : ∀ᶠ w in 𝓝 (0 : Euc4), w ∈ U_F := hUF_open.mem_nhds h0_mem
    have h2 : ∀ᶠ w in 𝓝 (0 : Euc4), F w ∈ ch.source :=
      (hF_cd.continuousOn.continuousAt (hUF_open.mem_nhds h0_mem)).preimage_mem_nhds
        (ch.open_source.mem_nhds (hEq0 ▸ mem_chart_source Euc4 p₀))
    have h3 : ∀ᶠ w in 𝓝 (0 : Euc4), f_euc w ∈ loc.target :=
      hf_cd.continuousAt.preimage_mem_nhds (loc.open_target.mem_nhds (hf0_eq ▸ hloc_tgt))
    have hsym_cont : ContinuousAt (fun w => loc.symm (f_euc w)) 0 :=
      (hf0_eq.symm ▸ hloc_inv_cd.continuousAt : ContinuousAt loc.symm (f_euc 0)).comp
        hf_cd.continuousAt
    have hsym0 : loc.symm (f_euc 0) = z₀ := by
      rw [hf0_eq]; change loc.symm (loc z₀) = z₀; exact loc.left_inv hloc_src
    have h4 : ∀ᶠ w in 𝓝 (0 : Euc4), loc.symm (f_euc w) ∈ U_Ψ :=
      hsym_cont.preimage_mem_nhds (hUΨ_open.mem_nhds (hsym0 ▸ hz₀_mem))
    have hΨ_cont0 : ContinuousAt Ψ (loc.symm (f_euc 0)) := by
      rw [hsym0]; exact hΨ_cd.continuousOn.continuousAt (hUΨ_open.mem_nhds hz₀_mem)
    have h5 : ∀ᶠ w in 𝓝 (0 : Euc4), Ψ (loc.symm (f_euc w)) ∈ ch.source :=
      (hΨ_cont0.comp (f := fun w => loc.symm (f_euc w)) hsym_cont).preimage_mem_nhds
        (ch.open_source.mem_nhds (by change Ψ (loc.symm (f_euc 0)) ∈ ch.source; rw [hsym0]; exact mem_chart_source Euc4 p₀))
    exact h1.and (h2.and (h3.and (h4.and h5)))
  have hEv_eq : ∀ᶠ w in 𝓝 (0 : Euc4), z₀ + H w ∈ U_Ψ ∧ Ψ (z₀ + H w) = F w := by
    filter_upwards [hEv_src] with w ⟨_, hFw_src, hft, hU, hΨw_src⟩
    have hadd : z₀ + H w = loc.symm (f_euc w) := add_sub_cancel z₀ _
    rw [hadd]
    refine ⟨hU, ch.injOn hΨw_src hFw_src ?_⟩
    change ψ_euc (loc.symm (f_euc w)) = f_euc w
    exact loc.right_inv hft
  -- Compute `fderiv ℝ ψ_euc z₀ ∘ fderiv ℝ H 0 = fderiv ℝ f_euc 0`
  have hchain : (fderiv ℝ ψ_euc z₀).comp (fderiv ℝ H 0) = fderiv ℝ f_euc 0 := by
    have hev : (fun w => ψ_euc (z₀ + H w)) =ᶠ[𝓝 (0 : Euc4)] f_euc := by
      filter_upwards [hEv_eq] with w hw
      exact congrArg ch hw.2
    have hd1 : DifferentiableAt ℝ (fun w => z₀ + H w) 0 :=
      (differentiableAt_const z₀).add (hH_cd0.differentiableAt (by simp))
    have hfd1 : fderiv ℝ (fun w => z₀ + H w) 0 = fderiv ℝ H 0 := by
      rw [fderiv_const_add]
    rw [← hev.fderiv_eq,
      show (fun w => ψ_euc (z₀ + H w)) = ψ_euc ∘ (fun w => z₀ + H w) from rfl,
      fderiv_comp (0 : Euc4) (by rw [hH0, add_zero]; exact hψ_cd.differentiableAt (by simp)) hd1,
      hH0, add_zero, hfd1]
  have hf_bij' : Function.Bijective (fderiv ℝ f_euc 0) := by
    simpa [f_euc, ch, p₀, hEq0] using hF_bij
  have hH_bij : Function.Bijective (fderiv ℝ H 0) := by
    have hL : fderiv ℝ H 0 = (Lψ.symm : Euc4 →L[ℝ] Euc4).comp (fderiv ℝ f_euc 0) := by
      apply ContinuousLinearMap.ext
      intro v
      have h1 := congrArg (fun M : Euc4 →L[ℝ] Euc4 => M v) hchain
      simp only [ContinuousLinearMap.comp_apply] at h1 ⊢
      change Lψ (fderiv ℝ H 0 v) = fderiv ℝ f_euc 0 v at h1
      exact Lψ.eq_symm_apply.mpr h1
    rw [hL]
    exact Lψ.symm.bijective.comp hf_bij'
  -- Transversality yields bijectivity of `A := euc4FstCLM ∘ fderiv ℝ H 0 ∘ ι₁`!
  let ι₁ : Euc 2 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))
  let ι₂ : Euc 2 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp ((0 : Euc 2 →L[ℝ] Euc 2).prod (ContinuousLinearMap.id ℝ (Euc 2)))
  let A : Euc 2 →L[ℝ] Euc 2 := euc4FstCLM.comp ((fderiv ℝ H 0).comp ι₁)
  have hA_surj : Function.Surjective A := by
    have h00_top : euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2)) = 0 := by
      ext i; fin_cases i <;> simp [euc2ProdToEuc4]
    have htr := hTrans (by change F (euc2ProdToEuc4 (0, 0)) = Ψ (euc2ProdToEuc4 (0, s₀)); rwa [h00_top])
    -- `hTrans` gives `range d(ch ∘ F(·, 0))(0) ⊔ range d(ch ∘ Ψ(0, ·))(s₀) = ⊤`
    have hfdF : fderiv ℝ (chartAt Euc4 (F (euc2ProdToEuc4 (0, 0))) ∘
        fun u : Euc 2 => F (euc2ProdToEuc4 (u, 0))) 0 =
        (fderiv ℝ f_euc 0).comp ι₁ := by
      have hch : chartAt Euc4 (F (euc2ProdToEuc4 (0, 0))) = ch := by
        rw [h00_top, hEq0]
      rw [hch]
      have heq : (ch ∘ fun u : Euc 2 => F (euc2ProdToEuc4 (u, 0))) = f_euc ∘ ι₁ := by
        funext u; rfl
      have hι10 : ι₁ 0 = 0 := map_zero ι₁
      rw [heq, fderiv_comp (0 : Euc 2) (by rw [hι10]; exact hf_cd.differentiableAt (by simp))
        ι₁.differentiableAt, hι10, ι₁.fderiv]
    have hfdΨ : fderiv ℝ (chartAt Euc4 (F (euc2ProdToEuc4 (0, 0))) ∘
        fun s : Euc 2 => Ψ (euc2ProdToEuc4 (0, s))) s₀ =
        (fderiv ℝ ψ_euc z₀).comp ι₂ := by
      have hch : chartAt Euc4 (F (euc2ProdToEuc4 (0, 0))) = ch := by
        rw [h00_top, hEq0]
      rw [hch]
      have heq : (ch ∘ fun s : Euc 2 => Ψ (euc2ProdToEuc4 (0, s))) = ψ_euc ∘ ι₂ := by
        funext s; rfl
      have hι2s : ι₂ s₀ = z₀ := rfl
      rw [heq, fderiv_comp s₀ (by rw [hι2s]; exact hψ_cd.differentiableAt (by simp))
        ι₂.differentiableAt, hι2s, ι₂.fderiv]
    intro y
    have hmem : Lψ (euc2ProdToEuc4 (y, 0)) ∈
        LinearMap.range (fderiv ℝ (chartAt Euc4 (F (euc2ProdToEuc4 (0, 0))) ∘
          fun u : Euc 2 => F (euc2ProdToEuc4 (u, 0))) 0).toLinearMap ⊔
        LinearMap.range (fderiv ℝ (chartAt Euc4 (F (euc2ProdToEuc4 (0, 0))) ∘
          fun s : Euc 2 => Ψ (euc2ProdToEuc4 (0, s))) s₀).toLinearMap := by
      rw [htr]; exact Submodule.mem_top
    rw [Submodule.mem_sup] at hmem
    rcases hmem with ⟨_, ⟨u, rfl⟩, _, ⟨s, rfl⟩, hsum⟩
    rw [hfdF, hfdΨ] at hsum
    change fderiv ℝ f_euc 0 (ι₁ u) + fderiv ℝ ψ_euc z₀ (ι₂ s) = Lψ (euc2ProdToEuc4 (y, 0)) at hsum
    rw [← hchain] at hsum
    have hsum' : Lψ (fderiv ℝ H 0 (ι₁ u) + ι₂ s) = Lψ (euc2ProdToEuc4 (y, 0)) := by
      rw [map_add]; exact hsum
    have hvec : fderiv ℝ H 0 (ι₁ u) + ι₂ s = euc2ProdToEuc4 (y, 0) := Lψ.injective hsum'
    refine ⟨u, ?_⟩
    have hfst := congrArg euc4FstCLM hvec
    rw [map_add] at hfst
    have hι₂ : euc4FstCLM (ι₂ s) = 0 := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 (0, s))).1 = 0
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hrhs : euc4FstCLM (euc2ProdToEuc4 (y, 0)) = y := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 (y, 0))).1 = y
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hι₂, add_zero, hrhs] at hfst
    exact hfst
  have hA_bij : Function.Bijective A :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hA_surj, hA_surj⟩
  -- Axis avoidance `(H (u, 0)).1 ≠ 0` on small `0 < ‖u‖` via `HasFDerivAt`!
  let eA : Euc 2 ≃L[ℝ] Euc 2 := ContinuousLinearEquiv.ofBijective A
    (LinearMap.ker_eq_bot.mpr hA_bij.1) (LinearMap.range_eq_top.mpr hA_bij.2)
  have heA_pos : 0 < ‖(eA.symm : Euc 2 →L[ℝ] Euc 2)‖ := by
    by_contra hle; push Not at hle
    have h0 : (eA.symm : Euc 2 →L[ℝ] Euc 2) = 0 := norm_le_zero_iff.mp hle
    have hv : (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2) = 0 := by
      have := eA.symm_apply_apply (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2)
      rw [show eA.symm (eA _) = (eA.symm : Euc 2 →L[ℝ] Euc 2) (eA _) from rfl, h0] at this
      simpa using this.symm
    have h10 : (1 : ℝ) = 0 := congrArg (fun x : Euc 2 => x 0) hv
    norm_num at h10
  let g : Euc 2 → Euc 2 := fun u => euc4FstCLM (H (ι₁ u))
  have hg_fderiv : HasFDerivAt g A 0 := by
    have h1 : HasFDerivAt H (fderiv ℝ H 0) (ι₁ 0) := by
      rw [map_zero]; exact (hH_cd0.differentiableAt (by simp)).hasFDerivAt
    exact (euc4FstCLM.hasFDerivAt.comp (0 : Euc 2) (h1.comp (0 : Euc 2) ι₁.hasFDerivAt))
  have hEv_axis : ∀ᶠ u in 𝓝 (0 : Euc 2), ‖g u - A u‖ ≤ (2 * ‖(eA.symm : Euc 2 →L[ℝ] Euc 2)‖)⁻¹ * ‖u‖ := by
    have ho := hg_fderiv.isLittleO.bound (inv_pos.mpr (by positivity : (0 : ℝ) < 2 * ‖(eA.symm : Euc 2 →L[ℝ] Euc 2)‖))
    filter_upwards [ho] with u hu
    simpa [g, map_zero, hH0, sub_zero] using hu
  -- Build open neighborhood `U_H` of `0` on which `H` is `C^∞` via pointwise inverse function theorem
  have hUψ0_open : IsOpen (U_Ψ ∩ Ψ ⁻¹' ch.source) :=
    hΨ_cd.continuousOn.isOpen_inter_preimage hUΨ_open ch.open_source
  have hψ_on : ContDiffOn ℝ ∞ ψ_euc (U_Ψ ∩ Ψ ⁻¹' ch.source) := fun x hx =>
    (contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := p₀)).contMDiffAt
          (ch.open_source.mem_nhds hx.2)).comp x
        (hΨ_cd.contMDiffAt (hUΨ_open.mem_nhds hx.1)))).contDiffWithinAt
  obtain ⟨W_ψ, hWψ_open, hz0_Wψ, hWψ_sub, hWψ_bij⟩ :=
    exists_open_bij_fderiv_euc4 hUψ0_open hψ_on ⟨hz₀_mem, mem_chart_source Euc4 p₀⟩ hΨ_bij
  have hUf0_open : IsOpen (U_F ∩ F ⁻¹' ch.source) :=
    hF_cd.continuousOn.isOpen_inter_preimage hUF_open ch.open_source
  have hf_on : ContDiffOn ℝ ∞ f_euc (U_F ∩ F ⁻¹' ch.source) := fun x hx =>
    (contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := p₀)).contMDiffAt
          (ch.open_source.mem_nhds hx.2)).comp x
        (hF_cd.contMDiffAt (hUF_open.mem_nhds hx.1)))).contDiffWithinAt
  let V_tgt : Set Euc4 := loc.target ∩ loc.symm ⁻¹' (W_ψ ∩ loc.source)
  have hVtgt_open : IsOpen V_tgt :=
    loc.continuousOn_symm.isOpen_inter_preimage loc.open_target (hWψ_open.inter loc.open_source)
  let U_H : Set Euc4 := (U_F ∩ F ⁻¹' ch.source) ∩ f_euc ⁻¹' V_tgt
  have hUH_open : IsOpen U_H :=
    hf_on.continuousOn.isOpen_inter_preimage hUf0_open hVtgt_open
  have h0_UH : (0 : Euc4) ∈ U_H := by
    refine ⟨⟨h0_mem, by change F 0 ∈ ch.source; rw [hEq0]; exact mem_chart_source Euc4 p₀⟩,
      by rw [hf0_eq]; exact hloc_tgt, ?_⟩
    change loc.symm (f_euc 0) ∈ W_ψ ∩ loc.source
    rw [hf0_eq, show loc.symm (ψ_euc z₀) = loc.symm (loc z₀) from rfl, loc.left_inv hloc_src]
    exact ⟨hz0_Wψ, hloc_src⟩
  have hUH_nhds : U_H ∈ 𝓝 (0 : Euc4) := hUH_open.mem_nhds h0_UH
  have hUH_cd : ContDiffOn ℝ ∞ H U_H := by
    intro w hw
    have hloc_y : ContDiffAt ℝ ∞ loc.symm (f_euc w) :=
      glue_contDiffAt_localInverse_euc4 hUψ0_open hψ_on (fun _ _ => rfl)
        hw.2.1 (hWψ_sub hw.2.2.1) (hWψ_bij _ hw.2.2.1)
    have hfw : ContDiffAt ℝ ∞ f_euc w := hf_on.contDiffAt (hUf0_open.mem_nhds hw.1)
    exact ((hloc_y.comp w hfw).sub contDiffAt_const).contDiffWithinAt
  have hEv_all : ∀ᶠ w in 𝓝 (0 : Euc4),
      w ∈ U_F ∧ w ∈ U_H ∧ (z₀ + H w ∈ U_Ψ ∧ Ψ (z₀ + H w) = F w) :=
    Filter.Eventually.and (hUF_open.mem_nhds h0_mem) (Filter.Eventually.and hUH_nhds hEv_eq)
  obtain ⟨r_a, hra, hra_sub⟩ := Metric.eventually_nhds_iff_ball.mp hEv_all
  obtain ⟨r_b, hrb, hrb_sub⟩ := Metric.eventually_nhds_iff_ball.mp hEv_axis
  let r_H : ℝ := min r_a r_b
  have hrH : 0 < r_H := lt_min hra hrb
  refine ⟨r_H, H, hrH,
    fun w hw => (hra_sub w (Metric.ball_subset_ball (min_le_left _ _) hw)).1,
    hUH_cd.mono (fun w hw => (hra_sub w (Metric.ball_subset_ball (min_le_left _ _) hw)).2.1),
    hH0, hH_bij, hA_bij, ?_,
    fun w hw => (hra_sub w (Metric.ball_subset_ball (min_le_left _ _) hw)).2.2⟩
  intro u hu0 hur hzero
  have hbd := hrb_sub u (mem_ball_zero_iff.mpr (hur.trans_le (min_le_right _ _)))
  have hgu : g u = 0 := hzero
  rw [hgu, zero_sub, norm_neg] at hbd
  have hle1 : ‖u‖ ≤ ‖(eA.symm : Euc 2 →L[ℝ] Euc 2)‖ * ‖A u‖ := by
    conv_lhs => rw [← eA.symm_apply_apply u]
    exact (eA.symm : Euc 2 →L[ℝ] Euc 2).le_opNorm (A u)
  have hmul : ‖(eA.symm : Euc 2 →L[ℝ] Euc 2)‖ * (2 * ‖(eA.symm : Euc 2 →L[ℝ] Euc 2)‖)⁻¹ = 1 / 2 := by
    field_simp [heA_pos.ne']
  have hle2 : ‖(eA.symm : Euc 2 →L[ℝ] Euc 2)‖ * ‖A u‖ ≤ (1 / 2 : ℝ) * ‖u‖ := by
    calc ‖(eA.symm : Euc 2 →L[ℝ] Euc 2)‖ * ‖A u‖
        ≤ ‖(eA.symm : Euc 2 →L[ℝ] Euc 2)‖ * ((2 * ‖(eA.symm : Euc 2 →L[ℝ] Euc 2)‖)⁻¹ * ‖u‖) :=
          mul_le_mul_of_nonneg_left hbd heA_pos.le
      _ = (1 / 2 : ℝ) * ‖u‖ := by rw [← mul_assoc, hmul]
  linarith

end OpenRegAndPullback

/-! ## Section 2: Multi-Arc Smooth 2D Strip Routing in `ball (0 : Euc 2) R` -/

section MultiStrip2D

private def glueStripAff (y_arc : ℝ) : Euc 2 ≃ₜ Euc 2 where
  toFun s := WithLp.toLp 2 ![-(1 / 4 : ℝ) + (1 / 2 : ℝ) * s 0, y_arc + s 1]
  invFun u := WithLp.toLp 2 ![2 * (u 0 + 1 / 4), u 1 - y_arc]
  left_inv s := by ext i; fin_cases i <;> simp
  right_inv u := by ext i; fin_cases i <;> simp
  continuous_toFun := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_const.add (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous)
    · exact continuous_const.add (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  continuous_invFun := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.add continuous_const)
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.sub continuous_const

private lemma contDiff_glueStripAff (y_arc : ℝ) : ContDiff ℝ ∞ (glueStripAff y_arc) := by
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact contDiff_const.add (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff)
  · exact contDiff_const.add (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff

private lemma contDiff_glueStripAff_symm (y_arc : ℝ) : ContDiff ℝ ∞ (glueStripAff y_arc).symm := by
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.add contDiff_const)
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.sub contDiff_const

private def scaleHomeo2DGlue {R : ℝ} (hR : 0 < R) : Euc 2 ≃ₜ Euc 2 where
  toFun u := R • u
  invFun u := R⁻¹ • u
  left_inv u := by dsimp only; rw [smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
  right_inv u := by dsimp only; rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  continuous_toFun := continuous_id.const_smul R
  continuous_invFun := continuous_id.const_smul R⁻¹

private lemma exists_disjoint_2d_strips_openD2 :
    ∀ (m : ℕ) (a b : Fin m → Euc 2) {Z : Set (Euc 2)},
      Z.Finite →
      (∀ i, a i ∈ OpenD2 ∧ b i ∈ OpenD2) →
      (∀ i, a i ∉ Z ∧ b i ∉ Z) →
      (∀ i j, a i ≠ b j) →
      (∀ i j, i ≠ j → a i ≠ a j ∧ b i ≠ b j) →
      ∃ (Φ : Fin m → (Euc 2 ≃ₜ Euc 2)) (ε : ℝ) (D : Fin m → EmbeddedDisc2D),
        0 < ε ∧
        (∀ i, ContDiff ℝ ∞ (Φ i) ∧ ContDiff ℝ ∞ (Φ i).symm) ∧
        (∀ i, Φ i 0 = a i ∧ Φ i (WithLp.toLp 2 ![(1 : ℝ), 0]) = b i) ∧
        (∀ i, (D i).disc ⊆ OpenD2) ∧
        (Pairwise fun i j => Disjoint (D i).disc (D j).disc) ∧
        (∀ i, Disjoint (D i).disc Z) ∧
        (∀ i (s : Euc 2), s 0 ∈ Set.Icc (-ε) (1 + ε) → |s 1| ≤ ε → Φ i s ∈ (D i).disc) := by
  intro m
  induction m with
  | zero =>
    intro _ _ _ _ _ _ _ _
    exact ⟨Fin.elim0, 1 / 4, Fin.elim0, by norm_num, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ n ih =>
    intro a b Z hZ hab_in hab_Z hab_ne hab_inj
    let a' : Fin n → Euc 2 := fun i => a i.castSucc
    let b' : Fin n → Euc 2 := fun i => b i.castSucc
    let al : Euc 2 := a (Fin.last n)
    let bl : Euc 2 := b (Fin.last n)
    let Z' : Set (Euc 2) := Z ∪ {al, bl}
    have hZ' : Z'.Finite := hZ.union ((Set.finite_singleton al).union (Set.finite_singleton bl))
    have hab'_Z : ∀ i : Fin n, a' i ∉ Z' ∧ b' i ∉ Z' := fun i => by
      have hne : i.castSucc ≠ Fin.last n := Fin.castSucc_ne_last i
      refine ⟨?_, ?_⟩
      · rintro (h | h | h)
        · exact (hab_Z i.castSucc).1 h
        · exact (hab_inj i.castSucc (Fin.last n) hne).1 h
        · exact hab_ne i.castSucc (Fin.last n) h
      · rintro (h | h | h)
        · exact (hab_Z i.castSucc).2 h
        · exact (hab_ne (Fin.last n) i.castSucc) h.symm
        · exact (hab_inj i.castSucc (Fin.last n) hne).2 h
    obtain ⟨Φ', ε', D', hε', hΦ'_cd, hΦ'_end, hD'_sub, hD'_pw, hD'_Z', hstrip'⟩ :=
      ih a' b' hZ' (fun i => hab_in i.castSucc) hab'_Z
        (fun i j => hab_ne i.castSucc j.castSucc)
        (fun i j hij => hab_inj i.castSucc j.castSucc ((Fin.castSucc_injective n).ne hij))
    have hD'_ab : ∀ r : Fin n, al ∉ (D' r).disc ∧ bl ∉ (D' r).disc := fun r =>
      ⟨fun h => Set.disjoint_left.mp (hD'_Z' r) h (Or.inr (Or.inl rfl)),
       fun h => Set.disjoint_left.mp (hD'_Z' r) h (Or.inr (Or.inr rfl))⟩
    have hD'_Z : ∀ r : Fin n, Disjoint (D' r).disc Z := fun r =>
      (hD'_Z' r).mono_right Set.subset_union_left
    obtain ⟨Ψ, y_arc, δ, hδ, hΨ_cd, hΨinv_cd, _, hΨ_a, hΨ_b, hΨ_strip⟩ :=
      exists_arc_avoiding_disjoint_closedDiscs_openD2 al bl (hab_ne (Fin.last n) (Fin.last n))
        (hab_in (Fin.last n)).1 (hab_in (Fin.last n)).2 hZ
        (hab_Z (Fin.last n)).1 (hab_Z (Fin.last n)).2 D' hD'_sub hD'_pw hD'_ab hD'_Z
    let c_el : Euc 2 := WithLp.toLp 2 ![(0 : ℝ), y_arc]
    let rx : ℝ := 1 / 4 + δ
    let ry : ℝ := δ
    have hrx : 0 < rx := by dsimp only [rx]; linarith
    have hry : 0 < ry := hδ
    let Dlast : EmbeddedDisc2D :=
      EmbeddedDisc2D.ofGlobalDiffeoEllipse Ψ hΨ_cd hΨinv_cd c_el hrx hry
    have hDlast_prop : ∀ y ∈ Dlast.disc, y ∈ OpenD2 ∧ y ∉ Z ∧ ∀ r : Fin n, y ∉ (D' r).disc := by
      rintro y ⟨u, hu, rfl⟩
      have hu1 : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp hu
      have hu0 : |u 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 0).trans hu1
      have hu1' : |u 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 1).trans hu1
      have harg0 : |(c_el + WithLp.toLp 2 ![rx * u 0, ry * u 1]) 0| ≤ 1 / 4 + δ := by
        simp only [c_el, PiLp.add_apply, Matrix.cons_val_zero, zero_add, abs_mul, abs_of_pos hrx]
        exact mul_le_of_le_one_right hrx.le hu0
      have harg1 : |(c_el + WithLp.toLp 2 ![rx * u 0, ry * u 1]) 1 - y_arc| ≤ δ := by
        have hv : (c_el + WithLp.toLp 2 ![rx * u 0, ry * u 1]) 1 - y_arc = ry * u 1 := by
          simp [c_el]
        rw [hv, abs_mul, abs_of_pos hry]
        exact mul_le_of_le_one_right hry.le hu1'
      exact hΨ_strip _ harg0 harg1
    let Φlast : Euc 2 ≃ₜ Euc 2 := (glueStripAff y_arc).trans Ψ
    let t : ℝ := δ / rx
    have ht_pos : 0 < t := div_pos hδ hrx
    have ht_le : t ≤ 1 := (div_le_one hrx).mpr (by dsimp only [rx]; linarith)
    let ε_l : ℝ := δ * t / 4
    have hε_l : 0 < ε_l := by positivity
    let ε : ℝ := min ε' ε_l
    have hε : 0 < ε := lt_min hε' hε_l
    refine ⟨Fin.snoc Φ' Φlast, ε, Fin.snoc D' Dlast, hε, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; refine Fin.lastCases ?_ ?_ i
      · simp only [Fin.snoc_last]
        exact ⟨hΨ_cd.comp (contDiff_glueStripAff y_arc),
          (contDiff_glueStripAff_symm y_arc).comp hΨinv_cd⟩
      · intro j; simp only [Fin.snoc_castSucc]; exact hΦ'_cd j
    · intro i; refine Fin.lastCases ?_ ?_ i
      · simp only [Fin.snoc_last, Φlast, Homeomorph.trans_apply]
        constructor
        · convert hΨ_a using 2; ext k; fin_cases k <;> simp [glueStripAff]
        · convert hΨ_b using 2; ext k; fin_cases k
          · simp [glueStripAff]; norm_num
          · simp [glueStripAff]
      · intro j; simp only [Fin.snoc_castSucc]; exact hΦ'_end j
    · intro i; refine Fin.lastCases ?_ ?_ i
      · simp only [Fin.snoc_last]; exact fun y hy => (hDlast_prop y hy).1
      · intro j; simp only [Fin.snoc_castSucc]; exact hD'_sub j
    · intro i j
      refine Fin.lastCases ?_ ?_ i <;> refine Fin.lastCases ?_ ?_ j
      · intro hij; exact absurd rfl hij
      · intro j' _
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        exact Set.disjoint_left.mpr fun y hy => (hDlast_prop y hy).2.2 j'
      · intro i' _
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        exact Set.disjoint_right.mpr fun y hy => (hDlast_prop y hy).2.2 i'
      · intro i' j' hij
        simp only [Fin.snoc_castSucc]
        exact hD'_pw (fun h => hij (by simp [h]))
    · intro i; refine Fin.lastCases ?_ ?_ i
      · simp only [Fin.snoc_last]
        exact Set.disjoint_left.mpr fun y hy => (hDlast_prop y hy).2.1
      · intro j; simp only [Fin.snoc_castSucc]; exact hD'_Z j
    · intro i s hs0 hs1
      refine Fin.lastCases ?_ ?_ i
      · simp only [Fin.snoc_last, Φlast, Homeomorph.trans_apply]
        have hε_le : ε ≤ ε_l := min_le_right _ _
        have hεl_δ : ε_l ≤ δ / 4 := by dsimp only [ε_l]; nlinarith [ht_le, hδ]
        have hx_val : |-(1 / 4 : ℝ) + (1 / 2 : ℝ) * s 0| ≤ 1 / 4 + δ / 8 := by
          rw [abs_le]; constructor <;> linarith [hs0.1, hs0.2, hε_le, hεl_δ]
        have hy_val : |s 1| ≤ δ * t / 4 := hs1.trans hε_le
        let u : Euc 2 := WithLp.toLp 2 ![(-(1 / 4 : ℝ) + (1 / 2 : ℝ) * s 0) / rx, s 1 / ry]
        refine ⟨u, ?_, ?_⟩
        · rw [mem_closedBall_zero_iff]
          have hsq_u : ‖u‖ ^ 2 ≤ 1 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
            simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
            have h1 : |-(1 / 4 : ℝ) + (1 / 2 : ℝ) * s 0| / rx ≤ 1 - (7 / 8 : ℝ) * t := by
              rw [div_le_iff₀ hrx]
              have htr : t * rx = δ := div_mul_cancel₀ δ hrx.ne'
              dsimp only [rx] at htr hx_val ⊢; nlinarith [htr, hx_val]
            have hq1_sq : ((-(1 / 4 : ℝ) + (1 / 2 : ℝ) * s 0) / rx) ^ 2 ≤ (1 - (7 / 8 : ℝ) * t) ^ 2 := by
              rw [← sq_abs, abs_div, abs_of_pos hrx]
              nlinarith [div_nonneg (abs_nonneg (-(1 / 4 : ℝ) + (1 / 2 : ℝ) * s 0)) hrx.le, h1]
            have h2 : |s 1| / ry ≤ t / 4 := by
              rw [div_le_iff₀ hry]; dsimp only [ry]; linarith [hy_val]
            have hq2_sq : (s 1 / ry) ^ 2 ≤ (t / 4) ^ 2 := by
              rw [← sq_abs, abs_div, abs_of_pos hry]
              nlinarith [div_nonneg (abs_nonneg (s 1)) hry.le, h2]
            nlinarith [hq1_sq, hq2_sq, ht_pos, ht_le]
          nlinarith [norm_nonneg u, hsq_u]
        · change Ψ (c_el + WithLp.toLp 2 ![rx * u 0, ry * u 1]) = Ψ (glueStripAff y_arc s)
          congr 1; ext k; fin_cases k
          · simp [c_el, u, glueStripAff, mul_div_cancel₀ _ hrx.ne']
          · simp [c_el, u, glueStripAff, mul_div_cancel₀ _ hry.ne']
      · intro j; simp only [Fin.snoc_castSucc]
        exact hstrip' j s ⟨by linarith [hs0.1, min_le_left ε' ε_l],
          by linarith [hs0.2, min_le_left ε' ε_l]⟩
          (hs1.trans (min_le_left _ _))

/-- **Multi-Arc Smooth 2D Strip Routing inside `Metric.ball (0 : Euc 2) R`**:
Routes `m` pairwise disjoint smooth 2D strips `Φ i : Euc 2 ≃ₜ Euc 2` (`Φ i 0 = a i`,
`Φ i (1, 0) = b i`) mapping `[-ε, 1 + ε] × [-ε, ε]` into `ball 0 R \ Z` with pairwise disjoint
images! -/
theorem swarmNeckGlue_exists_disjoint_2d_strips_in_ball {R : ℝ} (hR : 0 < R)
    (m : ℕ) (a b : Fin m → Euc 2) {Z : Set (Euc 2)}
    (hZ : Z.Finite)
    (hab_in : ∀ i, a i ∈ Metric.ball (0 : Euc 2) R ∧ b i ∈ Metric.ball (0 : Euc 2) R)
    (hab_Z : ∀ i, a i ∉ Z ∧ b i ∉ Z)
    (hab_ne : ∀ i j, a i ≠ b j)
    (hab_inj : ∀ i j, i ≠ j → a i ≠ a j ∧ b i ≠ b j) :
    ∃ (Φ : Fin m → (Euc 2 ≃ₜ Euc 2)) (ε : ℝ),
      0 < ε ∧
      (∀ i, ContDiff ℝ ∞ (Φ i) ∧ ContDiff ℝ ∞ (Φ i).symm) ∧
      (∀ i, ∀ s : Euc 2, Function.Bijective (fderiv ℝ (Φ i) s)) ∧
      (∀ i, Φ i 0 = a i ∧ Φ i (WithLp.toLp 2 ![(1 : ℝ), 0]) = b i) ∧
      (∀ i (s : Euc 2), s 0 ∈ Set.Icc (-ε) (1 + ε) → |s 1| ≤ ε →
        Φ i s ∈ Metric.ball (0 : Euc 2) R ∧ Φ i s ∉ Z) ∧
      (Pairwise fun i j => Disjoint
        (Φ i '' {s : Euc 2 | s 0 ∈ Set.Icc (-ε) (1 + ε) ∧ |s 1| ≤ ε})
        (Φ j '' {s : Euc 2 | s 0 ∈ Set.Icc (-ε) (1 + ε) ∧ |s 1| ≤ ε})) := by
  let a0 : Fin m → Euc 2 := fun i => R⁻¹ • a i
  let b0 : Fin m → Euc 2 := fun i => R⁻¹ • b i
  let Z0 : Set (Euc 2) := (fun u : Euc 2 => R⁻¹ • u) '' Z
  have hsc_inj : Function.Injective (fun u : Euc 2 => R⁻¹ • u) :=
    smul_right_injective (Euc 2) (inv_ne_zero hR.ne')
  have hin0 : ∀ i, a0 i ∈ OpenD2 ∧ b0 i ∈ OpenD2 := fun i => by
    constructor <;>
    · rw [mem_ball_zero_iff]; dsimp only [a0, b0]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR, inv_mul_lt_iff₀ hR, mul_one]
      first | exact mem_ball_zero_iff.mp (hab_in i).1
            | exact mem_ball_zero_iff.mp (hab_in i).2
  obtain ⟨Φ0, ε, D, hε, hΦ0_cd, hΦ0_end, hD_sub, hD_pw, hD_Z, hstrip⟩ :=
    exists_disjoint_2d_strips_openD2 m a0 b0 (hZ.image _) hin0
      (fun i => ⟨fun ⟨z, hz, heq⟩ => (hab_Z i).1 (hsc_inj heq ▸ hz),
        fun ⟨z, hz, heq⟩ => (hab_Z i).2 (hsc_inj heq ▸ hz)⟩)
      (fun i j h => hab_ne i j (hsc_inj h))
      (fun i j hij => ⟨fun h => (hab_inj i j hij).1 (hsc_inj h),
        fun h => (hab_inj i j hij).2 (hsc_inj h)⟩)
  let sc := scaleHomeo2DGlue hR
  let Φ : Fin m → (Euc 2 ≃ₜ Euc 2) := fun i => (Φ0 i).trans sc
  have hΦ_cd : ∀ i, ContDiff ℝ ∞ (Φ i) ∧ ContDiff ℝ ∞ (Φ i).symm := fun i =>
    ⟨(contDiff_id.const_smul R).comp (hΦ0_cd i).1,
     (hΦ0_cd i).2.comp (contDiff_id.const_smul R⁻¹)⟩
  refine ⟨Φ, ε, hε, hΦ_cd, ?_, ?_, ?_, ?_⟩
  · intro i s
    exact bijective_fderiv_of_left_inv_nhds (hΦ_cd i).1.contDiffAt (hΦ_cd i).2.contDiffAt
      (Filter.Eventually.of_forall fun u => (Φ i).symm_apply_apply u)
  · intro i
    constructor
    · change R • (Φ0 i 0) = a i; rw [(hΦ0_end i).1]; dsimp only [a0]
      rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
    · change R • (Φ0 i (WithLp.toLp 2 ![(1 : ℝ), 0])) = b i; rw [(hΦ0_end i).2]; dsimp only [b0]
      rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  · intro i s hs0 hs1
    have hmem : Φ0 i s ∈ (D i).disc := hstrip i s hs0 hs1
    have hopen : Φ0 i s ∈ OpenD2 := hD_sub i hmem
    constructor
    · rw [mem_ball_zero_iff]
      change ‖R • Φ0 i s‖ < R
      rw [norm_smul, Real.norm_of_nonneg hR.le]
      nlinarith [mem_ball_zero_iff.mp hopen, hR]
    · intro hZmem
      apply Set.disjoint_left.mp (hD_Z i) hmem
      refine ⟨Φ i s, hZmem, ?_⟩
      change R⁻¹ • (R • Φ0 i s) = Φ0 i s
      rw [smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
  · intro i j hij
    rw [Set.disjoint_left]
    rintro _ ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, hEq⟩
    have hEq0 : Φ0 i s₁ = Φ0 j s₂ := smul_right_injective (Euc 2) hR.ne' hEq.symm
    exact Set.disjoint_left.mp (hD_pw hij) (hstrip i s₁ hs₁.1 hs₁.2) (hEq0 ▸ hstrip j s₂ hs₂.1 hs₂.2)

end MultiStrip2D

/-! ## Section 3: Explicit `C^∞` Inverse of `torusChordMap` -/

section ChordInverse

/-- Open neighborhood of the puncture `(e₀, e₀) × D²` where `torusChordInv` is defined and `C^∞`. -/
def torusChordOpenDom : Set Euc4 :=
  torusThickOpenDom ∩ {z : Euc4 | -1 < (torusThickInvTheta z) 0 ∧ -1 < (torusThickInvPhi z) 0}

/-- Explicit `C^∞` inverse `(θ, φ, v) ↦ ((chordInv θ, chordInv φ), v)` of `torusChordMap`. -/
def torusChordInv (z : Euc4) : Euc4 :=
  euc2ProdToEuc4
    (WithLp.toLp 2 ![chordInv (torusThickInvTheta z), chordInv (torusThickInvPhi z)],
     torusThickInvV z)

lemma isOpen_torusChordOpenDom : IsOpen torusChordOpenDom := by
  have hθ : ContinuousOn torusThickInvTheta torusThickOpenDom :=
    (contDiff_fst.comp_contDiffOn contDiffOn_torusThickInv).continuousOn
  have hφ : ContinuousOn torusThickInvPhi torusThickOpenDom :=
    ((contDiff_fst.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).continuousOn
  have h1 : IsOpen (torusThickOpenDom ∩ {z : Euc4 | -1 < (torusThickInvTheta z) 0}) :=
    hθ.isOpen_inter_preimage isOpen_torusThickOpenDom
      (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous)
  have h2 : IsOpen (torusThickOpenDom ∩ {z : Euc4 | -1 < (torusThickInvPhi z) 0}) :=
    hφ.isOpen_inter_preimage isOpen_torusThickOpenDom
      (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous)
  convert h1.inter h2 using 1
  ext z; simp [torusChordOpenDom]; tauto

lemma contDiffOn_torusChordInv : ContDiffOn ℝ ∞ torusChordInv torusChordOpenDom := by
  have hθ : ContDiffOn ℝ ∞ torusThickInvTheta torusChordOpenDom :=
    (contDiff_fst.comp_contDiffOn contDiffOn_torusThickInv).mono inter_subset_left
  have hφ : ContDiffOn ℝ ∞ torusThickInvPhi torusChordOpenDom :=
    ((contDiff_fst.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).mono inter_subset_left
  have hv : ContDiffOn ℝ ∞ torusThickInvV torusChordOpenDom :=
    ((contDiff_snd.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).mono inter_subset_left
  have hq0 : ContDiffOn ℝ ∞ (fun z => chordInv (torusThickInvTheta z)) torusChordOpenDom :=
    contDiffOn_chordInv.comp hθ (fun z hz => hz.2.1)
  have hq1 : ContDiffOn ℝ ∞ (fun z => chordInv (torusThickInvPhi z)) torusChordOpenDom :=
    contDiffOn_chordInv.comp hφ (fun z hz => hz.2.2)
  have hq : ContDiffOn ℝ ∞ (fun z => (WithLp.toLp 2 ![chordInv (torusThickInvTheta z),
      chordInv (torusThickInvPhi z)] : Euc 2)) torusChordOpenDom :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn
      (contDiffOn_pi.mpr fun i => by fin_cases i <;> assumption)
  exact contDiff_euc2ProdToEuc4.comp_contDiffOn (hq.prodMk hv)

lemma contDiffOn_torusChordMap :
    ContDiffOn ℝ ∞ torusChordMap {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 2} := by
  let U : Set Euc4 := {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 2}
  have hq0 : ContDiffOn ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).1 0) U :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp euc4FstCLM.contDiff).contDiffOn
  have hq1 : ContDiffOn ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).1 1) U :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp euc4FstCLM.contDiff).contDiffOn
  have hθ : ContDiffOn ℝ ∞ (fun z : Euc4 => chordS1 ((euc4ToEuc2Prod z).1 0)) U :=
    contDiffOn_chordS1.comp hq0 fun z hz => by
      have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod z).1 0).trans_lt hz
      exact abs_lt.mp this
  have hφ : ContDiffOn ℝ ∞ (fun z : Euc4 => chordS1 ((euc4ToEuc2Prod z).1 1)) U :=
    contDiffOn_chordS1.comp hq1 fun z hz => by
      have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod z).1 1).trans_lt hz
      exact abs_lt.mp this
  have hv0 : ContDiffOn ℝ ∞ (fun z : Euc4 => 1 + (1 / 4 : ℝ) * (euc4ToEuc2Prod z).2 0) U :=
    (contDiff_const.add (contDiff_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp euc4SndCLM.contDiff))).contDiffOn
  have hv1 : ContDiffOn ℝ ∞ (fun z : Euc4 => 1 + (1 / 4 : ℝ) * (euc4ToEuc2Prod z).2 1) U :=
    (contDiff_const.add (contDiff_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp euc4SndCLM.contDiff))).contDiffOn
  exact contDiff_euc2ProdToEuc4.comp_contDiffOn ((hv0.smul hθ).prodMk (hv1.smul hφ))

private lemma glue_torusThickInv_unit_and_v {z : Euc4} (hz : z ∈ torusThickOpenDom) :
    ‖torusThickInvTheta z‖ = 1 ∧ ‖torusThickInvPhi z‖ = 1 ∧
    z = torusThickMap (torusThickInvTheta z) (torusThickInvPhi z) (torusThickInvV z) := by
  have hn1 : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1]
  have hn2 : 0 < ‖(euc4ToEuc2Prod z).2‖ := by linarith [hz.2.2.1]
  refine ⟨?_, ?_, ?_⟩
  · unfold torusThickInvTheta
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hn1, inv_mul_cancel₀ hn1.ne']
  · unfold torusThickInvPhi
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hn2, inv_mul_cancel₀ hn2.ne']
  · unfold torusThickMap torusThickInvTheta torusThickInvPhi torusThickInvV
    have hc1 : (1 : ℝ) + 1 / 4 * (4 * (‖(euc4ToEuc2Prod z).1‖ - 1)) = ‖(euc4ToEuc2Prod z).1‖ := by ring
    have hc2 : (1 : ℝ) + 1 / 4 * (4 * (‖(euc4ToEuc2Prod z).2‖ - 1)) = ‖(euc4ToEuc2Prod z).2‖ := by ring
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, hc1, hc2,
      smul_smul, mul_inv_cancel₀ hn1.ne', mul_inv_cancel₀ hn2.ne', one_smul]
    exact (euc2ProdToEuc4_euc4ToEuc2Prod z).symm

lemma torusChordMap_torusChordInv {z : Euc4} (hz : z ∈ torusChordOpenDom) :
    torusChordMap (torusChordInv z) = z := by
  obtain ⟨hθ, hφ, hrec⟩ := glue_torusThickInv_unit_and_v hz.1
  unfold torusChordMap torusChordInv
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [chordS1_chordInv hθ hz.2.1, chordS1_chordInv hφ hz.2.2]
  exact hrec.symm

lemma torusChordInv_torusChordMap {w : Euc4}
    (hq : ‖(euc4ToEuc2Prod w).1‖ < 2) (hv : ‖(euc4ToEuc2Prod w).2‖ < 2) :
    torusChordMap w ∈ torusChordOpenDom ∧ torusChordInv (torusChordMap w) = w := by
  set q := (euc4ToEuc2Prod w).1
  set v := (euc4ToEuc2Prod w).2
  have hq0 : |q 0| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 0).trans_lt hq
  have hq1 : |q 1| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 1).trans_lt hq
  have hv0 : |v 0| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans_lt hv
  have hv1 : |v 1| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans_lt hv
  have hθ : ‖chordS1 (q 0)‖ = 1 := norm_chordS1 hq0.le
  have hφ : ‖chordS1 (q 1)‖ = 1 := norm_chordS1 hq1.le
  obtain ⟨h1, h2, h3, hdom⟩ := torusThickInv_leftInverse_open hθ hφ hv0 hv1
  have hc0 : -1 < (chordS1 (q 0)) 0 := by
    simp only [chordS1, WithLp.ofLp_toLp, Matrix.cons_val_zero]
    have : q 0 ^ 2 < 4 := by rw [← sq_abs]; nlinarith [abs_nonneg (q 0), hq0]
    linarith
  have hc1 : -1 < (chordS1 (q 1)) 0 := by
    simp only [chordS1, WithLp.ofLp_toLp, Matrix.cons_val_zero]
    have : q 1 ^ 2 < 4 := by rw [← sq_abs]; nlinarith [abs_nonneg (q 1), hq1]
    linarith
  constructor
  · exact ⟨hdom, by change -1 < (torusThickInvTheta (torusThickMap (chordS1 (q 0)) (chordS1 (q 1)) v)) 0; rw [h1]; exact hc0,
      by change -1 < (torusThickInvPhi (torusThickMap (chordS1 (q 0)) (chordS1 (q 1)) v)) 0; rw [h2]; exact hc1⟩
  · unfold torusChordInv torusChordMap
    rw [h1, h2, h3, chordInv_chordS1 hq0, chordInv_chordS1 hq1]
    have hq_eq : (WithLp.toLp 2 ![q 0, q 1] : Euc 2) = q := by ext i; fin_cases i <;> simp
    rw [hq_eq]
    exact euc2ProdToEuc4_euc4ToEuc2Prod w

lemma torusChordInv_fst_norm_sq {z : Euc4} (hz : z ∈ torusChordOpenDom) :
    ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ ^ 2 =
      ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi z - torusBaseE0‖ ^ 2 := by
  obtain ⟨hθ, hφ, _⟩ := glue_torusThickInv_unit_and_v hz.1
  have hc : ∀ θ : Euc 2, ‖θ‖ = 1 → -1 < θ 0 → chordInv θ ^ 2 = ‖θ - torusBaseE0‖ ^ 2 := fun θ h1 h2 => by
    have hsq : θ 0 ^ 2 + θ 1 ^ 2 = 1 := by
      have := congrArg (· ^ 2) h1
      rw [one_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at this
      simpa [Real.norm_eq_abs, sq_abs] using this
    have hdist : ‖θ - torusBaseE0‖ ^ 2 = 2 * (1 - θ 0) := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero,
        Matrix.cons_val_one, sub_zero, Real.norm_eq_abs, sq_abs]
      linarith
    have hpos : 0 < (1 + θ 0) / 2 := by linarith
    unfold chordInv
    rw [div_pow, Real.sq_sqrt hpos.le, hdist]
    have h1' : θ 1 ^ 2 = (1 - θ 0) * (1 + θ 0) := by nlinarith
    rw [h1']; field_simp [show (1 : ℝ) + θ 0 ≠ 0 by linarith]
  unfold torusChordInv
  rw [euc4ToEuc2Prod_euc2ProdToEuc4, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  rw [hc _ hθ hz.2.1, hc _ hφ hz.2.2]

lemma mem_torusChordOpenDom_of_dist_sq_lt_one {z : Euc4} (hz : z ∈ torusThickOpenDom)
    (hsq : ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi z - torusBaseE0‖ ^ 2 < 1) :
    z ∈ torusChordOpenDom := by
  obtain ⟨hθ, hφ, _⟩ := glue_torusThickInv_unit_and_v hz
  have hgt : ∀ θ : Euc 2, ‖θ‖ = 1 → ‖θ - torusBaseE0‖ ^ 2 < 1 → -1 < θ 0 := fun θ h1 hlt => by
    have hsq1 : θ 0 ^ 2 + θ 1 ^ 2 = 1 := by
      have := congrArg (· ^ 2) h1
      rw [one_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at this
      simpa [Real.norm_eq_abs, sq_abs] using this
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hlt
    simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero,
      Matrix.cons_val_one, sub_zero, Real.norm_eq_abs, sq_abs] at hlt
    linarith
  exact ⟨hz, hgt _ hθ (by nlinarith [sq_nonneg ‖torusThickInvPhi z - torusBaseE0‖]),
    hgt _ hφ (by nlinarith [sq_nonneg ‖torusThickInvTheta z - torusBaseE0‖])⟩

lemma swarmNeckGlue_torusChordMap_bijective_fderiv {w : Euc4}
    (hq : ‖(euc4ToEuc2Prod w).1‖ < 2) (hv : ‖(euc4ToEuc2Prod w).2‖ < 2) :
    Function.Bijective (fderiv ℝ torusChordMap w) := by
  have hU : IsOpen {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 2 ∧ ‖(euc4ToEuc2Prod z).2‖ < 2} :=
    (isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
      (isOpen_lt euc4SndCLM.continuous.norm continuous_const)
  have hmem := (torusChordInv_torusChordMap hq hv).1
  refine bijective_fderiv_of_left_inv_nhds
    (contDiffOn_torusChordMap.contDiffAt ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).mem_nhds hq))
    (contDiffOn_torusChordInv.contDiffAt (isOpen_torusChordOpenDom.mem_nhds hmem)) ?_
  filter_upwards [hU.mem_nhds ⟨hq, hv⟩] with y hy
  exact (torusChordInv_torusChordMap hy.1 hy.2).2

lemma torusChordInv_bijective_fderiv {z : Euc4} (hz : z ∈ torusChordOpenDom)
    (hq : ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 2)
    (_hv : ‖(euc4ToEuc2Prod (torusChordInv z)).2‖ < 2) :
    Function.Bijective (fderiv ℝ torusChordInv z) := by
  refine bijective_fderiv_of_left_inv_nhds
    (contDiffOn_torusChordInv.contDiffAt (isOpen_torusChordOpenDom.mem_nhds hz))
    (contDiffOn_torusChordMap.contDiffAt
      ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).mem_nhds hq)) ?_
  filter_upwards [isOpen_torusChordOpenDom.mem_nhds hz] with y hy
  exact torusChordMap_torusChordInv hy

end ChordInverse

/-! ## Section 4: Radial Neck-to-Chord & Torus-Collar Reparametrizations -/

section RadialGlueProfiles

/-- Linear radial map turning `‖q‖ ∈ [1/4, 5/16]` into `‖u‖ ∈ [1/2, 1]` (with `1/4 ↦ 1`,
`5/16 ↦ 1/2`), precomposed with `tgReflX2D b_q` so the inner seam reflection cancels identically! -/
def swarmNeckU (b_q : Bool) (q : Euc 2) : Euc 2 :=
  tgReflX2D b_q (((3 - 8 * ‖q‖) * ‖q‖⁻¹) • q)

private def swarmNeckUInv (b_q : Bool) (u : Euc 2) : Euc 2 :=
  (((3 - ‖u‖) / 8) * ‖u‖⁻¹) • tgReflX2D b_q u

private lemma norm_swarmNeckU (b_q : Bool) {q : Euc 2} (hq0 : 0 < ‖q‖) (hq : ‖q‖ < 3 / 8) :
    ‖swarmNeckU b_q q‖ = 3 - 8 * ‖q‖ := by
  unfold swarmNeckU
  rw [tgReflX2D_norm, norm_smul, Real.norm_of_nonneg (mul_nonneg (by linarith) (inv_nonneg.mpr hq0.le)),
    mul_assoc, inv_mul_cancel₀ hq0.ne', mul_one]

private lemma swarmNeckUInv_leftInv (b_q : Bool) {q : Euc 2} (hq0 : 0 < ‖q‖) (hq : ‖q‖ < 3 / 8) :
    swarmNeckUInv b_q (swarmNeckU b_q q) = q := by
  have hn : ‖swarmNeckU b_q q‖ = 3 - 8 * ‖q‖ := norm_swarmNeckU b_q hq0 hq
  have hn_pos : 0 < 3 - 8 * ‖q‖ := by linarith
  unfold swarmNeckUInv
  rw [hn]
  unfold swarmNeckU
  rw [map_smul, map_smul, tgReflX2D_invol, smul_smul]
  have hc : (3 - (3 - 8 * ‖q‖)) / 8 * (3 - 8 * ‖q‖)⁻¹ * ((3 - 8 * ‖q‖) * ‖q‖⁻¹) = 1 := by
    field_simp [hn_pos.ne', hq0.ne']; ring
  rw [hc, one_smul]

private lemma contDiffAt_swarmNeckU (b_q : Bool) {q : Euc 2} (hq0 : q ≠ 0) :
    ContDiffAt ℝ ∞ (swarmNeckU b_q) q :=
  (tgReflX2D b_q).contDiff.contDiffAt.comp q
    ((((contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_id.norm ℝ hq0))).mul
      ((contDiffAt_id.norm ℝ hq0).inv (norm_ne_zero_iff.mpr hq0))).smul contDiffAt_id))

private lemma contDiffAt_swarmNeckUInv (b_q : Bool) {u : Euc 2} (hu0 : u ≠ 0) :
    ContDiffAt ℝ ∞ (swarmNeckUInv b_q) u :=
  ((((contDiffAt_const.sub (contDiffAt_id.norm ℝ hu0)).div_const 8).mul
    ((contDiffAt_id.norm ℝ hu0).inv (norm_ne_zero_iff.mpr hu0))).smul
    (tgReflX2D b_q).contDiff.contDiffAt)

private lemma bijective_fderiv_swarmNeckU (b_q : Bool) {q : Euc 2}
    (hq0 : 0 < ‖q‖) (hq : ‖q‖ < 3 / 8) :
    Function.Bijective (fderiv ℝ (swarmNeckU b_q) q) := by
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hune : swarmNeckU b_q q ≠ 0 := norm_pos_iff.mp (by rw [norm_swarmNeckU b_q hq0 hq]; linarith)
  have hU : IsOpen {x : Euc 2 | 0 < ‖x‖ ∧ ‖x‖ < 3 / 8} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  refine bijective_fderiv_of_left_inv_nhds (contDiffAt_swarmNeckU b_q hqne)
    (contDiffAt_swarmNeckUInv b_q hune) ?_
  filter_upwards [hU.mem_nhds ⟨hq0, hq⟩] with x hx
  exact swarmNeckUInv_leftInv b_q hx.1 hx.2

/-- Smooth strictly increasing radial chord expansion:
- equals `r * (8 * s - 3 / 2)` on `s ≤ 161 / 512` (so `5 / 16 ↦ r`, slope `8 * r`),
- equals `s` on `s ≥ 3 / 8`. -/
def swarmTorMu (r s : ℝ) : ℝ :=
  r * (8 * s - 3 / 2) +
    Real.smoothTransition ((s - 161 / 512) / (31 / 512)) * (s - r * (8 * s - 3 / 2))

lemma contDiff_swarmTorMu (r : ℝ) : ContDiff ℝ ∞ (swarmTorMu r) := by
  unfold swarmTorMu
  have hf1 : ContDiff ℝ ∞ (fun s : ℝ => r * (8 * s - 3 / 2)) :=
    contDiff_const.mul ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hτ : ContDiff ℝ ∞ (fun s : ℝ => Real.smoothTransition ((s - 161 / 512) / (31 / 512))) :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  exact hf1.add (hτ.mul (contDiff_id.sub hf1))

lemma swarmTorMu_lo (r : ℝ) {s : ℝ} (hs : s ≤ 161 / 512) :
    swarmTorMu r s = r * (8 * s - 3 / 2) := by
  unfold swarmTorMu
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)),
    zero_mul, add_zero]

lemma swarmTorMu_hi (r : ℝ) {s : ℝ} (hs : 3 / 8 ≤ s) :
    swarmTorMu r s = s := by
  unfold swarmTorMu
  rw [Real.smoothTransition.one_of_one_le ((one_le_div (by norm_num)).mpr (by linarith)), one_mul]
  ring

lemma deriv_swarmTorMu_pos {r s : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 / 16) (hs : 1 / 4 ≤ s) :
    0 < deriv (swarmTorMu r) s := by
  have hd_f1 : HasDerivAt (fun x : ℝ => r * (8 * x - 3 / 2)) (8 * r) s := by
    have h1 : HasDerivAt (fun x : ℝ => 8 * x) 8 s := by simpa using (hasDerivAt_id s).const_mul (8 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ => 8 * x - 3 / 2) 8 s := h1.sub_const (3 / 2 : ℝ)
    simpa [mul_comm] using h2.const_mul r
  have hd_diff : HasDerivAt (fun x : ℝ => x - r * (8 * x - 3 / 2)) (1 - 8 * r) s :=
    (hasDerivAt_id s).sub hd_f1
  have hτ_diff : DifferentiableAt ℝ Real.smoothTransition ((s - 161 / 512) / (31 / 512)) :=
    (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) _
  have hd_arg : HasDerivAt (fun x : ℝ => (x - 161 / 512) / (31 / 512)) (512 / 31) s := by
    have h1 : HasDerivAt (fun x : ℝ => (x - 161 / 512) / (31 / 512)) (1 / (31 / 512)) s :=
      ((hasDerivAt_id s).sub_const (161 / 512 : ℝ)).div_const (31 / 512 : ℝ)
    simpa [show (1 : ℝ) / (31 / 512) = 512 / 31 by norm_num] using h1
  have hd_τ : HasDerivAt (fun x : ℝ => Real.smoothTransition ((x - 161 / 512) / (31 / 512)))
      (deriv Real.smoothTransition ((s - 161 / 512) / (31 / 512)) * (512 / 31)) s :=
    show HasDerivAt (Real.smoothTransition ∘ fun x : ℝ => (x - 161 / 512) / (31 / 512)) _ s from
      hτ_diff.hasDerivAt.comp s hd_arg
  have hd_mu : HasDerivAt (swarmTorMu r)
      (8 * r + ((deriv Real.smoothTransition ((s - 161 / 512) / (31 / 512)) * (512 / 31)) *
          (s - r * (8 * s - 3 / 2)) +
        Real.smoothTransition ((s - 161 / 512) / (31 / 512)) * (1 - 8 * r))) s :=
    hd_f1.add (hd_τ.mul hd_diff)
  rw [hd_mu.deriv]
  have ht1 : 0 ≤ deriv Real.smoothTransition ((s - 161 / 512) / (31 / 512)) :=
    deriv_smoothTransition_nonneg _
  have ht2 : 0 ≤ Real.smoothTransition ((s - 161 / 512) / (31 / 512)) :=
    Real.smoothTransition.nonneg _
  have hgap : 0 ≤ s - r * (8 * s - 3 / 2) := by nlinarith
  have hslope : 0 ≤ 1 - 8 * r := by linarith
  nlinarith [mul_nonneg (mul_nonneg ht1 (by norm_num : (0 : ℝ) ≤ 512 / 31)) hgap,
    mul_nonneg ht2 hslope]

lemma strictMonoOn_swarmTorMu {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 / 16) :
    StrictMonoOn (swarmTorMu r) (Set.Ici (1 / 4 : ℝ)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _) (contDiff_swarmTorMu r).continuous.continuousOn ?_
  intro x hx
  exact deriv_swarmTorMu_pos hr0 hr (le_of_lt (by simpa [interior_Ici] using hx))

lemma swarmTorMu_pos {r s : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 / 16) (hs : 1 / 4 ≤ s) :
    0 < swarmTorMu r s := by
  have h14 : swarmTorMu r (1 / 4) = r / 2 := by
    rw [swarmTorMu_lo r (by norm_num)]; ring
  rcases eq_or_lt_of_le hs with rfl | hlt
  · rw [h14]; positivity
  · exact (by linarith [h14] : (0 : ℝ) < swarmTorMu r (1 / 4)).trans
      (strictMonoOn_swarmTorMu hr0 hr (Set.mem_Ici.mpr le_rfl) hs hlt)

/-- Smooth normal-fiber taper: `ρ'` on `s ≤ 3 / 8`, `1` on `s ≥ 7 / 16`, in `[ρ', 1]` everywhere. -/
def swarmTorLambda (ρ' s : ℝ) : ℝ :=
  ρ' + (1 - ρ') * Real.smoothTransition ((s - 3 / 8) / (1 / 16))

lemma contDiff_swarmTorLambda (ρ' : ℝ) : ContDiff ℝ ∞ (swarmTorLambda ρ') :=
  contDiff_const.add (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)))

lemma swarmTorLambda_lo (ρ' : ℝ) {s : ℝ} (hs : s ≤ 3 / 8) :
    swarmTorLambda ρ' s = ρ' := by
  unfold swarmTorLambda
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)),
    mul_zero, add_zero]

lemma swarmTorLambda_hi (ρ' : ℝ) {s : ℝ} (hs : 7 / 16 ≤ s) :
    swarmTorLambda ρ' s = 1 := by
  unfold swarmTorLambda
  rw [Real.smoothTransition.one_of_one_le ((one_le_div (by norm_num)).mpr (by linarith)), mul_one]; ring

lemma swarmTorLambda_bounds {ρ' : ℝ} (hρ1 : ρ' ≤ 1) (s : ℝ) :
    ρ' ≤ swarmTorLambda ρ' s ∧ swarmTorLambda ρ' s ≤ 1 := by
  unfold swarmTorLambda
  have h0 := Real.smoothTransition.nonneg ((s - 3 / 8) / (1 / 16))
  have h1 := Real.smoothTransition.le_one ((s - 3 / 8) / (1 / 16))
  constructor <;> nlinarith

/-- Radial 2D map `q ↦ (swarmTorMu r ‖q‖ * ‖q‖⁻¹) • q` with bijective `fderiv` on `1/4 < ‖q‖`. -/
private def swarmTorRad2D (r : ℝ) (q : Euc 2) : Euc 2 :=
  (swarmTorMu r ‖q‖ * ‖q‖⁻¹) • q

private lemma norm_swarmTorRad2D {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 / 16)
    {q : Euc 2} (hq : 1 / 4 ≤ ‖q‖) :
    ‖swarmTorRad2D r q‖ = swarmTorMu r ‖q‖ := by
  have hq0 : 0 < ‖q‖ := by linarith
  have hm0 : 0 < swarmTorMu r ‖q‖ := swarmTorMu_pos hr0 hr hq
  unfold swarmTorRad2D
  rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hm0.le (inv_nonneg.mpr hq0.le)),
    mul_assoc, inv_mul_cancel₀ hq0.ne', mul_one]

private lemma injOn_swarmTorRad2D {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 / 16) :
    Set.InjOn (swarmTorRad2D r) {q : Euc 2 | 1 / 4 ≤ ‖q‖} := by
  intro q₁ hq₁ q₂ hq₂ hEq
  have hn : swarmTorMu r ‖q₁‖ = swarmTorMu r ‖q₂‖ := by
    rw [← norm_swarmTorRad2D hr0 hr hq₁, ← norm_swarmTorRad2D hr0 hr hq₂, hEq]
  have hnr : ‖q₁‖ = ‖q₂‖ := (strictMonoOn_swarmTorMu hr0 hr).injOn hq₁ hq₂ hn
  have hc_pos : 0 < swarmTorMu r ‖q₁‖ * ‖q₁‖⁻¹ :=
    mul_pos (swarmTorMu_pos hr0 hr hq₁) (inv_pos.mpr (by linarith [show (1 / 4 : ℝ) ≤ ‖q₁‖ from hq₁]))
  unfold swarmTorRad2D at hEq
  rw [← hnr] at hEq
  exact smul_right_injective (Euc 2) hc_pos.ne' hEq

private lemma contDiffAt_swarmTorRad2D (r : ℝ) {q : Euc 2} (hq0 : q ≠ 0) :
    ContDiffAt ℝ ∞ (swarmTorRad2D r) q :=
  (((contDiff_swarmTorMu r).contDiffAt.comp q (contDiffAt_id.norm ℝ hq0)).mul
    ((contDiffAt_id.norm ℝ hq0).inv (norm_ne_zero_iff.mpr hq0))).smul contDiffAt_id

private lemma bijective_fderiv_swarmTorRad2D {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 / 16)
    {q : Euc 2} (hq : 1 / 4 ≤ ‖q‖) :
    Function.Bijective (fderiv ℝ (swarmTorRad2D r) q) := by
  have hq0 : 0 < ‖q‖ := by linarith
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hm0 : 0 < swarmTorMu r ‖q‖ := swarmTorMu_pos hr0 hr hq
  have hmd : 0 < deriv (swarmTorMu r) ‖q‖ := deriv_swarmTorMu_pos hr0 hr hq
  let h : ℝ → ℝ := fun s => swarmTorMu r s * s⁻¹
  have hd_h : HasDerivAt h ((deriv (swarmTorMu r) ‖q‖ * ‖q‖ - swarmTorMu r ‖q‖) / ‖q‖ ^ 2) ‖q‖ := by
    have h1 := ((contDiff_swarmTorMu r).differentiable (by simp) ‖q‖).hasDerivAt
    have h2 := hasDerivAt_inv hq0.ne'
    convert h1.mul h2 using 1
    field_simp [hq0.ne']; ring
  have hd_norm : HasFDerivAt (fun x : Euc 2 => ‖x‖)
      ((‖q‖⁻¹ : ℝ) • (innerSL ℝ q)) q := by
    have hsq : HasFDerivAt (fun x : Euc 2 => ‖x‖ ^ 2) ((2 : ℝ) • innerSL ℝ q) q := by
      convert (hasFDerivAt_id q).inner ℝ (hasFDerivAt_id q) using 1
      · funext x; exact (real_inner_self_eq_norm_sq x).symm
      · ext v; simp [fderivInnerCLM_apply, real_inner_comm]; ring
    have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (‖q‖ ^ 2))) (‖q‖ ^ 2) :=
      Real.hasDerivAt_sqrt (sq_pos_of_pos hq0).ne'
    have hcomp := hsqrt.comp_hasFDerivAt q hsq
    have heq : (Real.sqrt ∘ fun x : Euc 2 => ‖x‖ ^ 2) = (fun x : Euc 2 => ‖x‖) := by
      funext x; exact Real.sqrt_sq (norm_nonneg x)
    rw [heq, Real.sqrt_sq hq0.le] at hcomp
    convert hcomp using 1
    ext v; simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
    field_simp [hq0.ne']
  have hd_hq : HasFDerivAt (fun x : Euc 2 => h ‖x‖)
      (((deriv (swarmTorMu r) ‖q‖ * ‖q‖ - swarmTorMu r ‖q‖) / ‖q‖ ^ 2) •
        ((‖q‖⁻¹ : ℝ) • innerSL ℝ q)) q :=
    hd_h.comp_hasFDerivAt q hd_norm
  have hd_rad : HasFDerivAt (swarmTorRad2D r)
      ((((deriv (swarmTorMu r) ‖q‖ * ‖q‖ - swarmTorMu r ‖q‖) / ‖q‖ ^ 2) •
        ((‖q‖⁻¹ : ℝ) • innerSL ℝ q)).smulRight q + h ‖q‖ • ContinuousLinearMap.id ℝ (Euc 2)) q := by
    convert hd_hq.smul (hasFDerivAt_id q) using 1
    · funext x; rfl
    · exact add_comm ((((deriv (swarmTorMu r) ‖q‖ * ‖q‖ - swarmTorMu r ‖q‖) / ‖q‖ ^ 2) •
        ((‖q‖⁻¹ : ℝ) • innerSL ℝ q)).smulRight q) (h ‖q‖ • ContinuousLinearMap.id ℝ (Euc 2))
  have hinj : Function.Injective (fderiv ℝ (swarmTorRad2D r) q) := by
    rw [hd_rad.fderiv, injective_iff_map_eq_zero]
    intro w hw
    simp only [add_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
      smul_eq_mul] at hw
    have hinn : ⟪q, (((deriv (swarmTorMu r) ‖q‖ * ‖q‖ - swarmTorMu r ‖q‖) / ‖q‖ ^ 2 *
        (‖q‖⁻¹ * ⟪q, w⟫)) • q + h ‖q‖ • w)⟫ = 0 := by rw [hw, inner_zero_right]
    rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq] at hinn
    have hsimp : (deriv (swarmTorMu r) ‖q‖ * ‖q‖ - swarmTorMu r ‖q‖) / ‖q‖ ^ 2 *
        (‖q‖⁻¹ * ⟪q, w⟫) * ‖q‖ ^ 2 + h ‖q‖ * ⟪q, w⟫ = deriv (swarmTorMu r) ‖q‖ * ⟪q, w⟫ := by
      dsimp only [h]; field_simp [hq0.ne']; ring
    rw [hsimp] at hinn
    have hqw : ⟪q, w⟫ = 0 := (mul_eq_zero.mp hinn).resolve_left hmd.ne'
    rw [hqw, mul_zero, mul_zero, zero_smul, zero_add] at hw
    have hh_pos : 0 < h ‖q‖ := mul_pos hm0 (inv_pos.mpr hq0)
    exact (smul_eq_zero.mp hw).resolve_left hh_pos.ne'
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- Smooth normal-fiber rotation angle: `π` on `s ≤ 3 / 8` (cancelling `tgReflX2D false` in the
matched inner tube collar) and `0` on `s ≥ 7 / 16` (identity on `U_ext`, `basisA`, `basisB`). -/
def swarmTorAngle (s : ℝ) : ℝ :=
  Real.pi * (1 - Real.smoothTransition ((s - 3 / 8) / (1 / 16)))

lemma contDiff_swarmTorAngle : ContDiff ℝ ∞ swarmTorAngle :=
  contDiff_const.mul (contDiff_const.sub
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)))

lemma swarmTorAngle_lo {s : ℝ} (hs : s ≤ 3 / 8) : swarmTorAngle s = Real.pi := by
  unfold swarmTorAngle
  rw [Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)), sub_zero, mul_one]

lemma swarmTorAngle_hi {s : ℝ} (hs : 7 / 16 ≤ s) : swarmTorAngle s = 0 := by
  unfold swarmTorAngle
  rw [Real.smoothTransition.one_of_one_le ((one_le_div (by norm_num)).mpr (by linarith)),
    sub_self, mul_zero]

private lemma rotAngle2D_pi (u : Euc 2) : rotAngle2D Real.pi u = -u := by
  ext i; fin_cases i <;> simp [rotAngle2D]

private lemma rotAngle2D_sub (t : ℝ) (u v : Euc 2) :
    rotAngle2D t (u - v) = rotAngle2D t u - rotAngle2D t v := by
  ext i; fin_cases i <;> simp [rotAngle2D] <;> ring

private lemma rotAngle2D_injective (t : ℝ) : Function.Injective (rotAngle2D t) := by
  intro u v h
  have hz : rotAngle2D t (u - v) = 0 := by rw [rotAngle2D_sub, h, sub_self]
  have hn : ‖u - v‖ = 0 := by rw [← norm_rotAngle2D t (u - v), hz, norm_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)

private lemma glue_rotAngle2D_add (t : ℝ) (u v : Euc 2) :
    rotAngle2D t (u + v) = rotAngle2D t u + rotAngle2D t v := by
  ext i; fin_cases i <;> simp [rotAngle2D] <;> ring

private lemma glue_rotAngle2D_smul (t c : ℝ) (u : Euc 2) :
    rotAngle2D t (c • u) = c • rotAngle2D t u := by
  ext i; fin_cases i <;> simp [rotAngle2D] <;> ring

private def rotAngle2DCLM (t : ℝ) : Euc 2 →L[ℝ] Euc 2 :=
  LinearMap.toContinuousLinearMap
    { toFun := rotAngle2D t
      map_add' := glue_rotAngle2D_add t
      map_smul' := glue_rotAngle2D_smul t }

/-- 4D triangular chord-collar reparametrization
`(q, v) ↦ (swarmTorRad2D r q, swarmTorLambda ρ' ‖q‖ • rotAngle2D (swarmTorAngle ‖q‖) v)`. -/
private def swarmTorCollar4D (r ρ' : ℝ) (w : Euc4) : Euc4 :=
  euc2ProdToEuc4
    (swarmTorRad2D r (euc4ToEuc2Prod w).1,
     swarmTorLambda ρ' ‖(euc4ToEuc2Prod w).1‖ •
       rotAngle2D (swarmTorAngle ‖(euc4ToEuc2Prod w).1‖) (euc4ToEuc2Prod w).2)

private lemma contDiffAt_swarmTorCollar4D (r ρ' : ℝ) {w : Euc4}
    (hq0 : (euc4ToEuc2Prod w).1 ≠ 0) :
    ContDiffAt ℝ ∞ (swarmTorCollar4D r ρ') w := by
  have hn_cd : ContDiffAt ℝ ∞ (fun x : Euc4 => ‖euc4FstCLM x‖) w :=
    euc4FstCLM.contDiff.contDiffAt.norm ℝ hq0
  have hang_cd : ContDiffAt ℝ ∞ (fun x : Euc4 => swarmTorAngle ‖euc4FstCLM x‖) w :=
    contDiff_swarmTorAngle.contDiffAt.comp w hn_cd
  have hcos_cd : ContDiffAt ℝ ∞ (fun x : Euc4 => Real.cos (swarmTorAngle ‖euc4FstCLM x‖)) w :=
    Real.contDiff_cos.contDiffAt.comp w hang_cd
  have hsin_cd : ContDiffAt ℝ ∞ (fun x : Euc4 => Real.sin (swarmTorAngle ‖euc4FstCLM x‖)) w :=
    Real.contDiff_sin.contDiffAt.comp w hang_cd
  have hv0_cd : ContDiffAt ℝ ∞ (fun x : Euc4 => (euc4SndCLM x) 0) w :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.comp w
      euc4SndCLM.contDiff.contDiffAt
  have hv1_cd : ContDiffAt ℝ ∞ (fun x : Euc4 => (euc4SndCLM x) 1) w :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp w
      euc4SndCLM.contDiff.contDiffAt
  have hrot_cd : ContDiffAt ℝ ∞
      (fun x : Euc4 => rotAngle2D (swarmTorAngle ‖euc4FstCLM x‖) (euc4SndCLM x)) w := by
    have hpi : ContDiffAt ℝ ∞
        (fun x : Euc4 => ![Real.cos (swarmTorAngle ‖euc4FstCLM x‖) * (euc4SndCLM x) 0 -
            Real.sin (swarmTorAngle ‖euc4FstCLM x‖) * (euc4SndCLM x) 1,
          Real.sin (swarmTorAngle ‖euc4FstCLM x‖) * (euc4SndCLM x) 0 +
            Real.cos (swarmTorAngle ‖euc4FstCLM x‖) * (euc4SndCLM x) 1]) w := by
      rw [contDiffAt_pi]
      intro i; fin_cases i
      · exact (hcos_cd.mul hv0_cd).sub (hsin_cd.mul hv1_cd)
      · exact (hsin_cd.mul hv0_cd).add (hcos_cd.mul hv1_cd)
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp w hpi
  have hrad_cd : ContDiffAt ℝ ∞ (fun x : Euc4 => swarmTorRad2D r (euc4FstCLM x)) w :=
    (contDiffAt_swarmTorRad2D r (q := euc4FstCLM w) hq0).comp w euc4FstCLM.contDiff.contDiffAt
  have hlam_cd : ContDiffAt ℝ ∞ (fun x : Euc4 => swarmTorLambda ρ' ‖euc4FstCLM x‖) w :=
    (contDiff_swarmTorLambda ρ').contDiffAt.comp w hn_cd
  have hpair : ContDiffAt ℝ ∞ (fun x : Euc4 =>
      (swarmTorRad2D r (euc4FstCLM x),
       swarmTorLambda ρ' ‖euc4FstCLM x‖ •
         rotAngle2D (swarmTorAngle ‖euc4FstCLM x‖) (euc4SndCLM x))) w :=
    hrad_cd.prodMk (hlam_cd.smul hrot_cd)
  exact euc2ProdToEuc4CLM.contDiff.contDiffAt.comp w hpair

private lemma bijective_fderiv_swarmTorCollar4D {r ρ' : ℝ}
    (hr0 : 0 < r) (hr : r ≤ 1 / 16) (hρ0 : 0 < ρ') (hρ1 : ρ' ≤ 1)
    {w : Euc4} (hq : 1 / 4 ≤ ‖(euc4ToEuc2Prod w).1‖) :
    Function.Bijective (fderiv ℝ (swarmTorCollar4D r ρ') w) := by
  have hq0 : 0 < ‖(euc4ToEuc2Prod w).1‖ := by linarith
  have hqne : (euc4ToEuc2Prod w).1 ≠ 0 := norm_pos_iff.mp hq0
  have hd_col : DifferentiableAt ℝ (swarmTorCollar4D r ρ') w :=
    (contDiffAt_swarmTorCollar4D r ρ' hqne).differentiableAt (by simp)
  have hd_rad : DifferentiableAt ℝ (swarmTorRad2D r) (euc4ToEuc2Prod w).1 :=
    (contDiffAt_swarmTorRad2D r hqne).differentiableAt (by simp)
  have hinj : Function.Injective (fderiv ℝ (swarmTorCollar4D r ρ') w) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    -- First component: `euc4FstCLM ∘ swarmTorCollar4D = swarmTorRad2D r ∘ euc4FstCLM`
    have hf1 : euc4FstCLM (fderiv ℝ (swarmTorCollar4D r ρ') w v) =
        fderiv ℝ (swarmTorRad2D r) (euc4ToEuc2Prod w).1 (euc4FstCLM v) := by
      have hcomp1 : euc4FstCLM.comp (fderiv ℝ (swarmTorCollar4D r ρ') w) =
          fderiv ℝ (euc4FstCLM ∘ swarmTorCollar4D r ρ') w := by
        rw [fderiv_comp w euc4FstCLM.differentiableAt hd_col, euc4FstCLM.fderiv]
      have heq1 : euc4FstCLM ∘ swarmTorCollar4D r ρ' = swarmTorRad2D r ∘ euc4FstCLM := by
        funext x
        change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = swarmTorRad2D r (euc4FstCLM x)
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
      rw [← ContinuousLinearMap.comp_apply, hcomp1, heq1,
        fderiv_comp w hd_rad euc4FstCLM.differentiableAt, euc4FstCLM.fderiv]; rfl
    rw [hv, map_zero] at hf1
    have hv1 : (euc4ToEuc2Prod v).1 = 0 :=
      (injective_iff_map_eq_zero _).mp (bijective_fderiv_swarmTorRad2D hr0 hr hq).1 _ hf1.symm
    -- Second component along the vertical slice `y ↦ w + ι₂ y` (where `q = fst w` is constant!)
    let ι₂ : Euc 2 →L[ℝ] Euc4 :=
      euc2ProdToEuc4CLM.comp ((0 : Euc 2 →L[ℝ] Euc 2).prod (ContinuousLinearMap.id ℝ (Euc 2)))
    let v₂ : Euc 2 := (euc4ToEuc2Prod v).2
    have hv_eq : v = ι₂ v₂ := by
      have hp : euc4ToEuc2Prod v = (0, v₂) := Prod.ext hv1 rfl
      calc v = euc2ProdToEuc4 (euc4ToEuc2Prod v) := (euc2ProdToEuc4_euc4ToEuc2Prod v).symm
        _ = euc2ProdToEuc4 (0, v₂) := by rw [hp]
        _ = ι₂ v₂ := rfl
    let g_slice : Euc 2 → Euc 2 := fun y => euc4SndCLM (swarmTorCollar4D r ρ' (w + ι₂ y))
    have hg_aff : ∀ y : Euc 2, g_slice y =
        swarmTorLambda ρ' ‖(euc4ToEuc2Prod w).1‖ •
          rotAngle2D (swarmTorAngle ‖(euc4ToEuc2Prod w).1‖) (euc4ToEuc2Prod w).2 +
        (swarmTorLambda ρ' ‖(euc4ToEuc2Prod w).1‖ •
          rotAngle2DCLM (swarmTorAngle ‖(euc4ToEuc2Prod w).1‖)) y := by
      intro y
      have hadd_p : euc4ToEuc2Prod (w + ι₂ y) = ((euc4ToEuc2Prod w).1, (euc4ToEuc2Prod w).2 + y) := by
        have hι : ι₂ y = euc2ProdToEuc4 (0, y) := rfl
        rw [hι]
        apply Prod.ext <;>
          (ext i; fin_cases i <;> simp [euc4ToEuc2Prod, mkEuc2, euc2ProdToEuc4])
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, hadd_p, glue_rotAngle2D_add, smul_add]
      rfl
    have hfd_g1 : HasFDerivAt g_slice
        (swarmTorLambda ρ' ‖(euc4ToEuc2Prod w).1‖ •
          rotAngle2DCLM (swarmTorAngle ‖(euc4ToEuc2Prod w).1‖)) 0 := by
      rw [show g_slice = fun y => _ + _ from funext hg_aff]
      exact (ContinuousLinearMap.hasFDerivAt _).const_add _
    have hfd_g2 : HasFDerivAt g_slice
        (euc4SndCLM.comp ((fderiv ℝ (swarmTorCollar4D r ρ') w).comp ι₂)) 0 := by
      have h1 : HasFDerivAt (fun y : Euc 2 => w + ι₂ y) ι₂ 0 := ι₂.hasFDerivAt.const_add w
      have h2 : HasFDerivAt (swarmTorCollar4D r ρ') (fderiv ℝ (swarmTorCollar4D r ρ') w) (w + ι₂ 0) := by
        rw [map_zero, add_zero]; exact hd_col.hasFDerivAt
      have h21 : HasFDerivAt (swarmTorCollar4D r ρ' ∘ fun y : Euc 2 => w + ι₂ y)
          ((fderiv ℝ (swarmTorCollar4D r ρ') w).comp ι₂) 0 := h2.comp (0 : Euc 2) h1
      exact euc4SndCLM.hasFDerivAt.comp (0 : Euc 2) h21
    have hfd_eq := hfd_g1.unique hfd_g2
    have hval := congrArg (fun M : Euc 2 →L[ℝ] Euc 2 => M v₂) hfd_eq
    simp only [ContinuousLinearMap.comp_apply, smul_apply] at hval
    rw [← hv_eq, hv, map_zero] at hval
    have hlam_pos : 0 < swarmTorLambda ρ' ‖(euc4ToEuc2Prod w).1‖ :=
      hρ0.trans_le (swarmTorLambda_bounds hρ1 _).1
    have hrot0 : rotAngle2D (swarmTorAngle ‖(euc4ToEuc2Prod w).1‖) v₂ = 0 :=
      (smul_eq_zero.mp hval).resolve_left hlam_pos.ne'
    have hv2 : v₂ = 0 := norm_eq_zero.mp (by rw [← norm_rotAngle2D (swarmTorAngle ‖(euc4ToEuc2Prod w).1‖) v₂, hrot0, norm_zero])
    rw [hv_eq, hv2, map_zero]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- Boundary circle homeomorphism `BoundaryS1 ≃ₜ torusPuncturedBdry` induced by `tgReflX2D b_q`. -/
def swarmNeckSeamParam (b_q : Bool) : BoundaryS1 ≃ₜ torusPuncturedBdry where
  toFun u :=
    let q : Euc 2 := (1 / 4 : ℝ) • tgReflX2D b_q u.1
    have hqn : ‖q‖ = 1 / 4 := by
      dsimp only [q]; rw [norm_smul, Real.norm_of_nonneg (by norm_num), tgReflX2D_norm,
        mem_sphere_zero_iff_norm.mp u.2, mul_one]
    have hq0 : |q 0| ≤ 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 0).trans hqn.le).trans (by norm_num)
    have hq1 : |q 1| ≤ 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 1).trans hqn.le).trans (by norm_num)
    ⟨(⟨chordS1 (q 0), mem_sphere_zero_iff_norm.mpr (norm_chordS1 hq0)⟩,
      ⟨chordS1 (q 1), mem_sphere_zero_iff_norm.mpr (norm_chordS1 hq1)⟩), by
      change ‖chordS1 (q 0) - torusBaseE0‖ ^ 2 + ‖chordS1 (q 1) - torusBaseE0‖ ^ 2 = 1 / 16
      rw [norm_sq_chordS1_sub_e0 hq0, norm_sq_chordS1_sub_e0 hq1]
      have hsq : q 0 ^ 2 + q 1 ^ 2 = ‖q‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      rw [hsq, hqn]; norm_num⟩
  invFun p :=
    let q : Euc 2 := WithLp.toLp 2 ![chordInv p.1.1.1, chordInv p.1.2.1]
    ⟨(4 : ℝ) • tgReflX2D b_q q, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by norm_num), tgReflX2D_norm]
      have hθ : ‖p.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp p.1.1.2
      have hφ : ‖p.1.2.1‖ = 1 := mem_sphere_zero_iff_norm.mp p.1.2.2
      have hsum : ‖p.1.1.1 - torusBaseE0‖ ^ 2 + ‖p.1.2.1 - torusBaseE0‖ ^ 2 = 1 / 16 := p.2
      have hgt : ∀ θ : Euc 2, ‖θ‖ = 1 → ‖θ - torusBaseE0‖ ^ 2 < 1 → -1 < θ 0 := fun θ h1 hlt => by
        have hsq1 : θ 0 ^ 2 + θ 1 ^ 2 = 1 := by
          have := congrArg (· ^ 2) h1
          rw [one_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at this
          simpa [Real.norm_eq_abs, sq_abs] using this
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hlt
        simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero,
          Matrix.cons_val_one, sub_zero, Real.norm_eq_abs, sq_abs] at hlt
        linarith
      have hθ0 : -1 < p.1.1.1 0 := hgt _ hθ (by nlinarith [sq_nonneg ‖p.1.2.1 - torusBaseE0‖])
      have hφ0 : -1 < p.1.2.1 0 := hgt _ hφ (by nlinarith [sq_nonneg ‖p.1.1.1 - torusBaseE0‖])
      obtain ⟨h1, h2, _, hdom⟩ := torusThickInv_leftInverse_open (v := (0 : Euc 2)) hθ hφ (by simp) (by simp)
      have hcdom : torusThickMap p.1.1.1 p.1.2.1 0 ∈ torusChordOpenDom :=
        ⟨hdom, by rwa [h1], by rwa [h2]⟩
      have hnsq := torusChordInv_fst_norm_sq hcdom
      rw [h1, h2, hsum] at hnsq
      have hq_eq : (euc4ToEuc2Prod (torusChordInv (torusThickMap p.1.1.1 p.1.2.1 0))).1 = q := by
        unfold torusChordInv; rw [euc4ToEuc2Prod_euc2ProdToEuc4, h1, h2]
      rw [hq_eq] at hnsq
      have hqn : ‖q‖ = 1 / 4 := by nlinarith [norm_nonneg q, hnsq]
      rw [hqn]; norm_num⟩
  left_inv u := by
    apply Subtype.ext
    set q : Euc 2 := (1 / 4 : ℝ) • tgReflX2D b_q u.1
    have hqn : ‖q‖ = 1 / 4 := by
      dsimp only [q]; rw [norm_smul, Real.norm_of_nonneg (by norm_num), tgReflX2D_norm,
        mem_sphere_zero_iff_norm.mp u.2, mul_one]
    have hq0 : |q 0| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 0).trans hqn.le).trans_lt (by norm_num)
    have hq1 : |q 1| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 1).trans hqn.le).trans_lt (by norm_num)
    change (4 : ℝ) • tgReflX2D b_q (WithLp.toLp 2 ![chordInv (chordS1 (q 0)), chordInv (chordS1 (q 1))]) = u.1
    rw [chordInv_chordS1 hq0, chordInv_chordS1 hq1]
    have hqe : (WithLp.toLp 2 ![q 0, q 1] : Euc 2) = q := by ext i; fin_cases i <;> simp
    rw [hqe]; dsimp only [q]; rw [map_smul, tgReflX2D_invol, smul_smul]; norm_num
  right_inv p := by
    apply Subtype.ext
    have hθ : ‖p.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp p.1.1.2
    have hφ : ‖p.1.2.1‖ = 1 := mem_sphere_zero_iff_norm.mp p.1.2.2
    have hsum : ‖p.1.1.1 - torusBaseE0‖ ^ 2 + ‖p.1.2.1 - torusBaseE0‖ ^ 2 = 1 / 16 := p.2
    have hgt : ∀ θ : Euc 2, ‖θ‖ = 1 → ‖θ - torusBaseE0‖ ^ 2 < 1 → -1 < θ 0 := fun θ h1 hlt => by
      have hsq1 : θ 0 ^ 2 + θ 1 ^ 2 = 1 := by
        have := congrArg (· ^ 2) h1
        rw [one_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at this
        simpa [Real.norm_eq_abs, sq_abs] using this
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hlt
      simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero,
        Matrix.cons_val_one, sub_zero, Real.norm_eq_abs, sq_abs] at hlt
      linarith
    have hθ0 : -1 < p.1.1.1 0 := hgt _ hθ (by nlinarith [sq_nonneg ‖p.1.2.1 - torusBaseE0‖])
    have hφ0 : -1 < p.1.2.1 0 := hgt _ hφ (by nlinarith [sq_nonneg ‖p.1.1.1 - torusBaseE0‖])
    set q : Euc 2 := WithLp.toLp 2 ![chordInv p.1.1.1, chordInv p.1.2.1]
    have hq_simp : (1 / 4 : ℝ) • tgReflX2D b_q ((4 : ℝ) • tgReflX2D b_q q) = q := by
      rw [map_smul, tgReflX2D_invol, smul_smul]; norm_num
    apply Prod.ext <;> apply Subtype.ext
    · change chordS1 (((1 / 4 : ℝ) • tgReflX2D b_q ((4 : ℝ) • tgReflX2D b_q q)) 0) = p.1.1.1
      rw [hq_simp]; exact chordS1_chordInv hθ hθ0
    · change chordS1 (((1 / 4 : ℝ) • tgReflX2D b_q ((4 : ℝ) • tgReflX2D b_q q)) 1) = p.1.2.1
      rw [hq_simp]; exact chordS1_chordInv hφ hφ0
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · refine Continuous.subtype_mk ?_ _
      refine contDiffOn_chordS1.continuousOn.comp_continuous
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
          (((tgReflX2D b_q).continuous.comp continuous_subtype_val).const_smul (1 / 4 : ℝ))) fun u => ?_
      have hn : ‖(1 / 4 : ℝ) • tgReflX2D b_q u.1‖ = 1 / 4 := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num), tgReflX2D_norm,
          mem_sphere_zero_iff_norm.mp u.2, mul_one]
      have hle : |((1 / 4 : ℝ) • tgReflX2D b_q u.1) 0| ≤ ‖(1 / 4 : ℝ) • tgReflX2D b_q u.1‖ :=
        Real.norm_eq_abs _ ▸ PiLp.norm_apply_le ((1 / 4 : ℝ) • tgReflX2D b_q u.1) (0 : Fin 2)
      exact abs_lt.mp ((hle.trans hn.le).trans_lt (by norm_num))
    · refine Continuous.subtype_mk ?_ _
      refine contDiffOn_chordS1.continuousOn.comp_continuous
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
          (((tgReflX2D b_q).continuous.comp continuous_subtype_val).const_smul (1 / 4 : ℝ))) fun u => ?_
      have hn : ‖(1 / 4 : ℝ) • tgReflX2D b_q u.1‖ = 1 / 4 := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num), tgReflX2D_norm,
          mem_sphere_zero_iff_norm.mp u.2, mul_one]
      have hle : |((1 / 4 : ℝ) • tgReflX2D b_q u.1) 1| ≤ ‖(1 / 4 : ℝ) • tgReflX2D b_q u.1‖ :=
        Real.norm_eq_abs _ ▸ PiLp.norm_apply_le ((1 / 4 : ℝ) • tgReflX2D b_q u.1) (1 : Fin 2)
      exact abs_lt.mp ((hle.trans hn.le).trans_lt (by norm_num))
  continuous_invFun := by
    have hgt : ∀ θ : Euc 2, ‖θ‖ = 1 → ‖θ - torusBaseE0‖ ^ 2 < 1 → -1 < θ 0 := fun θ h1 hlt => by
      have hsq1 : θ 0 ^ 2 + θ 1 ^ 2 = 1 := by
        have := congrArg (· ^ 2) h1
        rw [one_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at this
        simpa [Real.norm_eq_abs, sq_abs] using this
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hlt
      simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero,
        Matrix.cons_val_one, sub_zero, Real.norm_eq_abs, sq_abs] at hlt
      linarith
    refine Continuous.subtype_mk (((tgReflX2D b_q).continuous.comp ?_).const_smul (4 : ℝ)) _
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact contDiffOn_chordInv.continuousOn.comp_continuous
        (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)) fun p =>
          hgt _ (mem_sphere_zero_iff_norm.mp p.1.1.2)
            (by have hp : ‖p.1.1.1 - torusBaseE0‖ ^ 2 + ‖p.1.2.1 - torusBaseE0‖ ^ 2 = 1 / 16 := p.2
                nlinarith [hp, sq_nonneg ‖p.1.2.1 - torusBaseE0‖])
    · exact contDiffOn_chordInv.continuousOn.comp_continuous
        (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)) fun p =>
          hgt _ (mem_sphere_zero_iff_norm.mp p.1.2.2)
            (by have hp : ‖p.1.1.1 - torusBaseE0‖ ^ 2 + ‖p.1.2.1 - torusBaseE0‖ ^ 2 = 1 / 16 := p.2
                nlinarith [hp, sq_nonneg ‖p.1.1.1 - torusBaseE0‖])

lemma torusBasisA_dist_sq_gt_half (p : attachingRegion) :
    torusBasisAMap p ∈ torusThickOpenDom ∧
      (1 / 2 : ℝ) < ‖torusThickInvTheta (torusBasisAMap p) - torusBaseE0‖ ^ 2 +
        ‖torusThickInvPhi (torusBasisAMap p) - torusBaseE0‖ ^ 2 := by
  unfold torusBasisAMap
  have hθ : ‖p.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  have hφ : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0‖ = 1 := by
    rw [norm_rotAngle2D]; unfold torusAntiE0; simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have hv : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusBaseE0‖ = 1 := by
    rw [norm_rotAngle2D, norm_torusBaseE0]
  have hv0 : |(rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusBaseE0) 0| < 2 := by
    have hle := PiLp.norm_apply_le (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusBaseE0) (0 : Fin 2)
    rw [Real.norm_eq_abs, hv] at hle; linarith
  have hv1 : |(rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusBaseE0) 1| < 2 := by
    have hle := PiLp.norm_apply_le (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusBaseE0) (1 : Fin 2)
    rw [Real.norm_eq_abs, hv] at hle; linarith
  obtain ⟨h1, h2, _, hdom⟩ := torusThickInv_leftInverse_open hθ hφ hv0 hv1
  refine ⟨hdom, ?_⟩
  rw [h1, h2]
  have hw0 : |(1 / 8 : ℝ) * (p.1.2 : Euc 2) 0| ≤ 1 / 8 := by
    rw [abs_mul, abs_of_pos (by norm_num)]
    have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1.2 : Euc 2) 0).trans
      (mem_closedBall_zero_iff.mp p.1.2.2)
    linarith
  have hcos : 0 < Real.cos ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.mp hw0).1, Real.pi_gt_three],
      by linarith [(abs_le.mp hw0).2, Real.pi_gt_three]⟩
  have hφ0 : (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0) 0 =
      -Real.cos ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) := by
    simp [rotAngle2D, torusAntiE0]
  have hge : 1 ≤ ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0 - torusBaseE0‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, hφ0, torusBaseE0, Matrix.cons_val_zero,
      Matrix.cons_val_one, sub_zero, Real.norm_eq_abs, sq_abs]
    nlinarith [hcos, sq_nonneg ((rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0) 1)]
  nlinarith [sq_nonneg ‖p.1.1.1 - torusBaseE0‖]

lemma torusBasisB_dist_sq_gt_half (p : attachingRegion) :
    torusBasisBMap p ∈ torusThickOpenDom ∧
      (1 / 2 : ℝ) < ‖torusThickInvTheta (torusBasisBMap p) - torusBaseE0‖ ^ 2 +
        ‖torusThickInvPhi (torusBasisBMap p) - torusBaseE0‖ ^ 2 := by
  unfold torusBasisBMap
  have hφ : ‖p.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  have hθ : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0‖ = 1 := by
    rw [norm_rotAngle2D]; unfold torusAntiE0; simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have hv : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusAntiE0‖ = 1 := by
    rw [norm_rotAngle2D]; unfold torusAntiE0; simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have hv0 : |(rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusAntiE0) 0| < 2 := by
    have hle := PiLp.norm_apply_le (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusAntiE0) (0 : Fin 2)
    rw [Real.norm_eq_abs, hv] at hle; linarith
  have hv1 : |(rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusAntiE0) 1| < 2 := by
    have hle := PiLp.norm_apply_le (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusAntiE0) (1 : Fin 2)
    rw [Real.norm_eq_abs, hv] at hle; linarith
  obtain ⟨h1, h2, _, hdom⟩ := torusThickInv_leftInverse_open hθ hφ hv0 hv1
  refine ⟨hdom, ?_⟩
  rw [h1, h2]
  have hw0 : |(1 / 8 : ℝ) * (p.1.2 : Euc 2) 0| ≤ 1 / 8 := by
    rw [abs_mul, abs_of_pos (by norm_num)]
    have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1.2 : Euc 2) 0).trans
      (mem_closedBall_zero_iff.mp p.1.2.2)
    linarith
  have hcos : 0 < Real.cos ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.mp hw0).1, Real.pi_gt_three],
      by linarith [(abs_le.mp hw0).2, Real.pi_gt_three]⟩
  have hθ0 : (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0) 0 =
      -Real.cos ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) := by
    simp [rotAngle2D, torusAntiE0]
  have hge : 1 ≤ ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0 - torusBaseE0‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, hθ0, torusBaseE0, Matrix.cons_val_zero,
      Matrix.cons_val_one, sub_zero, Real.norm_eq_abs, sq_abs]
    nlinarith [hcos, sq_nonneg ((rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0) 1)]
  nlinarith [sq_nonneg ‖p.1.1.1 - torusBaseE0‖]

end RadialGlueProfiles

/-! ## Section 5: Master Single-Neck Glued `modelPuncturedTorus4D` Chart Builder -/

section GluedNeckChart

private lemma swarmParTorusMap_flip_eq (sgnV1 : Bool) (α ρ_par : ℝ)
    {θ φ w : Euc 2} (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hw : ‖w‖ ≤ 1) :
    swarmParTorusMap false α ρ_par (torusThickMap θ φ (tgReflY2D (!sgnV1) w)) =
      swarmParTorusMap sgnV1 α ρ_par (torusThickMap θ φ w) := by
  have hflip : swarmParFlipV1 sgnV1 w = tgReflY2D (!sgnV1) w := by
    cases sgnV1 <;> ext i <;> fin_cases i <;> simp [swarmParFlipV1, tgReflY2D]
  have hflip0 : swarmParFlipV1 false (tgReflY2D (!sgnV1) w) = tgReflY2D (!sgnV1) w := rfl
  unfold swarmParTorusMap
  rw [swarmParStrip4D_on_thick false α ρ_par hθ hφ (by rw [tgReflY2D_norm]; exact hw),
    swarmParStrip4D_on_thick sgnV1 α ρ_par hθ hφ hw, hflip0, hflip]

/-- Output bundle of `exists_glued_neck_torus_chart_4d`: `b_q, sgnV1, r, ρ_max, y_min, K_neck,
seamParam` are FIXED once and for all, while `(torusMap ρ', torusOpenDom ρ')` smoothly glues the
matched neck to `T_end sgnV1` for **every** normal thinning scale `ρ' ∈ (0, ρ_max]`! -/
structure SwarmGluedNeckFamily
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (Ψ : Euc4 → M) (F_start : Euc4 → M) (T_end : Bool → Euc4 → M)
    (L R_cap ε_cap r_H : ℝ) where
  b_q : Bool
  sgnV1 : Bool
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
    torusMap ρ' '' modelPuncturedTorus4D ⊆ K_neck ∪ T_end sgnV1 '' swarmFullThickTorus4D
  himg_sub_sharp : ∀ {ρ'}, 0 < ρ' → ρ' ≤ ρ_max →
    torusMap ρ' '' modelPuncturedTorus4D ⊆
      K_neck ∪
      T_end sgnV1 '' (swarmFullThickTorus4D ∩
        {z : Euc4 | (3 / 8 : ℝ) ^ 2 ≤ ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 +
          ‖torusThickInvPhi z - torusBaseE0‖ ^ 2}) ∪
      T_end sgnV1 '' (torusChordMap '' {w : Euc4 |
        r ≤ ‖(euc4ToEuc2Prod w).1‖ ∧ ‖(euc4ToEuc2Prod w).1‖ ≤ 3 / 8 ∧
        ‖(euc4ToEuc2Prod w).2‖ ≤ ρ'})
  houter_torus_sub : ∀ {ρ'}, 0 < ρ' → ρ' ≤ ρ_max →
    ∀ z ∈ modelPuncturedTorus4D,
      ¬ (z ∈ torusChordOpenDom ∧ ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 5 / 16) →
      torusMap ρ' z ∈
        T_end sgnV1 '' (swarmFullThickTorus4D ∩
          {w : Euc4 | (3 / 8 : ℝ) ^ 2 ≤ ‖torusThickInvTheta w - torusBaseE0‖ ^ 2 +
            ‖torusThickInvPhi w - torusBaseE0‖ ^ 2}) ∪
        T_end sgnV1 '' (torusChordMap '' {w : Euc4 |
          r ≤ ‖(euc4ToEuc2Prod w).1‖ ∧ ‖(euc4ToEuc2Prod w).1‖ ≤ 3 / 8 ∧
          ‖(euc4ToEuc2Prod w).2‖ ≤ ρ'})
  hseam_glue : ∀ {ρ'}, 0 < ρ' → ρ' ≤ ρ_max → ∀ p : attachingRegion,
    F_start (euc2ProdToEuc4 (r • p.1.1.1, ρ' • p.1.2.1)) =
      torusMap ρ' (torusThickMap
        (seamParam ⟨p.1.1.1, p.2⟩).1.1.1
        (seamParam ⟨p.1.1.1, p.2⟩).1.2.1
        p.1.2.1)
  houter_collar : ∀ {ρ'}, 0 < ρ' → ρ' ≤ ρ_max → ∀ (q v : Euc 2),
    1 / 4 - 1 / 1024 < ‖q‖ → ‖q‖ < 1 / 4 + 1 / 1024 → ‖v‖ < 1 →
    torusChordMap (euc2ProdToEuc4 (q, v)) ∈ torusOpenDom ρ' ∧
    torusMap ρ' (torusChordMap (euc2ProdToEuc4 (q, v))) =
      F_start (euc2ProdToEuc4 (r • swarmNeckU b_q q, ρ' • v))
  hstart_local_disj : ∀ {ρ'}, 0 < ρ' → ρ' ≤ ρ_max →
    ∀ z ∈ modelPuncturedTorus4D,
      (z ∈ torusChordOpenDom ∧ 1 / 4 < ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ ∧
        ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ ≤ 5 / 16) →
      ∀ (u_s w_s : Euc 2), r ≤ ‖u_s‖ → ‖u_s‖ ≤ r_H / 2 → ‖w_s‖ ≤ ρ' →
        torusMap ρ' z ≠ F_start (euc2ProdToEuc4 (u_s, w_s))
  hbasisA_eq : ∀ {ρ'}, 0 < ρ' → ρ' ≤ ρ_max → ∀ p : attachingRegion,
    torusMap ρ' (torusBasisAMap p) = T_end sgnV1 (torusBasisAMap p)
  hbasisB_eq : ∀ {ρ'}, 0 < ρ' → ρ' ≤ ρ_max → ∀ p : attachingRegion,
    torusMap ρ' (torusBasisBMap p) = T_end sgnV1 (torusBasisBMap p)

private lemma glue_norm_sq_euc4ToEuc2Prod (z : Euc4) :
    ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two, euc4ToEuc2Prod,
    mkEuc2, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

private lemma glue_norm_euc2ProdToEuc4_le (u v : Euc 2) :
    ‖euc2ProdToEuc4 (u, v)‖ ≤ ‖u‖ + ‖v‖ := by
  have hsq : ‖euc2ProdToEuc4 (u, v)‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    rw [glue_norm_sq_euc4ToEuc2Prod, euc4ToEuc2Prod_euc2ProdToEuc4]
  nlinarith [norm_nonneg (euc2ProdToEuc4 (u, v)), norm_nonneg u, norm_nonneg v]

private lemma glue_modelPunc_chord_bounds {z : Euc4} (hz : z ∈ modelPuncturedTorus4D)
    (hcd : z ∈ torusChordOpenDom) :
    1 / 4 ≤ ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ ∧
    ‖(euc4ToEuc2Prod (torusChordInv z)).2‖ ≤ 1 := by
  rcases hz with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hp, _⟩, rfl⟩
  have hv : ‖v.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
  have hv0 : |v.1 0| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 0).trans hv).trans_lt (by norm_num)
  have hv1 : |v.1 1| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 1).trans hv).trans_lt (by norm_num)
  obtain ⟨k1, k2, k3, _⟩ := torusThickInv_leftInverse_open
    (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2) hv0 hv1
  have hsq := torusChordInv_fst_norm_sq hcd; rw [k1, k2] at hsq
  have hp' : (1 / 16 : ℝ) ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 := hp
  have hve : (euc4ToEuc2Prod (torusChordInv (torusThickMap θ.1 φ.1 v.1))).2 = v.1 := by
    unfold torusChordInv; rw [euc4ToEuc2Prod_euc2ProdToEuc4, k3]
  exact ⟨by nlinarith [hsq, norm_nonneg (euc4ToEuc2Prod (torusChordInv (torusThickMap θ.1 φ.1 v.1))).1],
    by rwa [hve]⟩

set_option maxHeartbeats 2400000 in
/-- **Master Single-Neck Glued `modelPuncturedTorus4D` Builder (`exists_glued_neck_torus_chart_4d`)**:
Wraps `exists_matched_tubeNeck4D_disj` (`SwarmTorusNeckDisj4D`) and glues the tube smoothly onto
`T_end sgnV1` over `modelPuncturedTorus4D` for ALL `ρ' ∈ (0, ρ_max]` simultaneously! -/
theorem exists_glued_neck_torus_chart_4d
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
    (hT_flip : ∀ s {θ φ w : Euc 2}, ‖θ‖ = 1 → ‖φ‖ = 1 → ‖w‖ ≤ 1 →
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
    ∃ G : SwarmGluedNeckFamily Ψ F_start T_end L R_cap ε_cap r_H,
      G.r ≤ r_start_max ∧ G.ρ_max ≤ ρ_max_in := by
  classical
  let r_sm : ℝ := min r_start_max (1 / 16)
  have hr_sm : 0 < r_sm := lt_min hrs_max (by norm_num)
  let ρ_in : ℝ := min ρ_max_in (1 / 2)
  have hρ_in : 0 < ρ_in := lt_min hρ_max_in (by norm_num)
  obtain ⟨b_q, sgnV1, r, ρ, wScale, U_tube, φ_euc,
    hr_pos, hr_smax, hr_emax, hr_rH4,
    hρ_pos, hρ_le_in, hρ_rH4,
    hw0, hw_le_max, hw_eq_ρ,
    hUtube_open, hφeuc_cd, hφeuc_bij, hφeuc_inj,
    hTube_in, hOuter_match, hInner_match, hBox_bounds,
    hStart_disj, hEnd_disj⟩ :=
    exists_matched_tubeNeck4D_disj hL hRcap hεcap hrH hr_sm (by norm_num : (0 : ℝ) < 1 / 16) hρ_in
      hHs_cd hHs0 hHs_bij hAs_bij hHs_axis hHe_cd hHe0 hHe_bij hAe_bij hHe_axis
  have hr_le_16 : r ≤ 1 / 16 := hr_smax.trans (min_le_right _ _)
  have hρ_le_half : ρ ≤ 1 / 2 := hρ_le_in.trans (min_le_right _ _)
  have hρ_le_one : ρ ≤ 1 := hρ_le_half.trans (by norm_num)
  let boxSet : Set Euc4 := {p : Euc4 | ‖(euc4ToEuc2Prod p).1‖ ≤ R_cap ∧
    (euc4ToEuc2Prod p).2 0 ∈ Set.Icc (-ε_cap) (L + ε_cap) ∧
    |(euc4ToEuc2Prod p).2 1| ≤ ε_cap}
  -- Compact domain of `tubeNeck4D`
  let K_ann : Set Euc4 := {z : Euc4 |
    63 / 128 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 129 / 128 ∧
    ‖(euc4ToEuc2Prod z).2‖ ≤ 9 / 8}
  have hKann_cpt : IsCompact K_ann := by
    have hcl : IsClosed K_ann :=
      (isClosed_le continuous_const euc4FstCLM.continuous.norm).inter
        ((isClosed_le euc4FstCLM.continuous.norm continuous_const).inter
          (isClosed_le euc4SndCLM.continuous.norm continuous_const))
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : Euc4) 4) hcl fun z hz => ?_
    rw [mem_closedBall_zero_iff]
    have hsq := glue_norm_sq_euc4ToEuc2Prod z
    nlinarith [norm_nonneg z, norm_nonneg (euc4ToEuc2Prod z).1, norm_nonneg (euc4ToEuc2Prod z).2,
      hz.2.1, hz.2.2]
  have hφt_cont : ContinuousOn (fun z => φ_euc (tubeNeck4D 1 L wScale z)) K_ann :=
    hφeuc_cd.continuousOn.comp
      ((tubeNeck4D_contDiffOn 1 L wScale).continuousOn.mono fun z hz =>
        norm_pos_iff.mp (by linarith [hz.1]))
      (fun z hz => hTube_in z hz.1 hz.2.1 hz.2.2)
  have hKann_ne : K_ann.Nonempty := by
    refine ⟨euc2ProdToEuc4 (WithLp.toLp 2 ![1, 0], 0), ?_⟩
    simp only [K_ann, mem_ofPred_eq, euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero]
    have hn : ‖(WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2)‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
    rw [hn]; norm_num
  obtain ⟨z_min, hz_min, hmin_le⟩ :=
    hKann_cpt.exists_isMinOn hKann_ne (euc4FstCLM.continuous.norm.comp_continuousOn hφt_cont)
  let y_min : ℝ := ‖(euc4ToEuc2Prod (φ_euc (tubeNeck4D 1 L wScale z_min))).1‖
  have hy_pos : 0 < y_min := (hBox_bounds z_min hz_min.1 hz_min.2.1 hz_min.2.2).1
  let K_neck_euc : Set Euc4 := {z : Euc4 |
    1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
  have hKne_sub : K_neck_euc ⊆ K_ann := fun z hz =>
    ⟨by linarith [hz.1], by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have hKne_cpt : IsCompact K_neck_euc :=
    hKann_cpt.of_isClosed_subset
      ((isClosed_le continuous_const euc4FstCLM.continuous.norm).inter
        ((isClosed_le euc4FstCLM.continuous.norm continuous_const).inter
          (isClosed_le euc4SndCLM.continuous.norm continuous_const)))
      hKne_sub
  let K_neck : Set M := (fun z => Ψ (φ_euc (tubeNeck4D 1 L wScale z))) '' K_neck_euc
  have hK_cpt : IsCompact K_neck := by
    refine hKne_cpt.image_of_continuousOn (hΨ_cd.continuousOn.comp (hφt_cont.mono hKne_sub) fun z hz => ?_)
    have hb := hBox_bounds z (hKne_sub hz).1 (hKne_sub hz).2.1 (hKne_sub hz).2.2
    exact hbox_sub ⟨hb.2.1, hb.2.2.1, hb.2.2.2⟩
  have hK_sub_box : K_neck ⊆ Ψ '' {p : Euc4 |
      y_min ≤ ‖(euc4ToEuc2Prod p).1‖ ∧ ‖(euc4ToEuc2Prod p).1‖ ≤ R_cap ∧
      (euc4ToEuc2Prod p).2 0 ∈ Set.Icc (-ε_cap) (L + ε_cap) ∧
      |(euc4ToEuc2Prod p).2 1| ≤ ε_cap} := by
    rintro _ ⟨z, hz, rfl⟩
    have hza := hKne_sub hz
    have hb := hBox_bounds z hza.1 hza.2.1 hza.2.2
    exact ⟨φ_euc (tubeNeck4D 1 L wScale z), ⟨hmin_le hza, hb.2.1, hb.2.2.1, hb.2.2.2⟩, rfl⟩
  -- Open pieces and glued map for any `ρ' ∈ (0, ρ]`
  let U_neck : Set Euc4 := torusChordOpenDom ∩
    {z | 1 / 4 - 1 / 1024 < ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ ∧
         ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 5 / 16 + 1 / 1024 ∧
         ‖(euc4ToEuc2Prod (torusChordInv z)).2‖ < 9 / 8}
  let U_mid : Set Euc4 := torusChordOpenDom ∩
    {z | 5 / 16 - 1 / 1024 < ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ ∧
         ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 1 / 2 ∧
         ‖(euc4ToEuc2Prod (torusChordInv z)).2‖ < 9 / 8}
  let U_ext : Set Euc4 := (torusThickOpenDom ∩ T_open sgnV1) ∩
    {z | (7 / 16 : ℝ) ^ 2 < ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 +
      ‖torusThickInvPhi z - torusBaseE0‖ ^ 2}
  have hUneck_open : IsOpen U_neck :=
    contDiffOn_torusChordInv.continuousOn.isOpen_inter_preimage isOpen_torusChordOpenDom
      ((isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
        ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
          (isOpen_lt euc4SndCLM.continuous.norm continuous_const)))
  have hUmid_open : IsOpen U_mid :=
    contDiffOn_torusChordInv.continuousOn.isOpen_inter_preimage isOpen_torusChordOpenDom
      ((isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
        ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
          (isOpen_lt euc4SndCLM.continuous.norm continuous_const)))
  have hUext_open : IsOpen U_ext := by
    have hθ : ContinuousOn torusThickInvTheta (torusThickOpenDom ∩ T_open sgnV1) :=
      (contDiff_fst.comp_contDiffOn contDiffOn_torusThickInv).continuousOn.mono inter_subset_left
    have hφ : ContinuousOn torusThickInvPhi (torusThickOpenDom ∩ T_open sgnV1) :=
      ((contDiff_fst.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).continuousOn.mono inter_subset_left
    have hsum : ContinuousOn (fun z => ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 +
        ‖torusThickInvPhi z - torusBaseE0‖ ^ 2) (torusThickOpenDom ∩ T_open sgnV1) :=
      ((hθ.sub continuousOn_const).norm.pow 2).add ((hφ.sub continuousOn_const).norm.pow 2)
    exact hsum.isOpen_inter_preimage (isOpen_torusThickOpenDom.inter (hT_open sgnV1))
      (isOpen_lt continuous_const continuous_id)
  let neckArg (ρ' : ℝ) (z : Euc4) : Euc4 :=
    euc2ProdToEuc4 (swarmNeckU b_q (euc4ToEuc2Prod (torusChordInv z)).1,
      (ρ' / ρ) • (euc4ToEuc2Prod (torusChordInv z)).2)
  let fNeck (ρ' : ℝ) (z : Euc4) : M := Ψ (φ_euc (tubeNeck4D 1 L wScale (neckArg ρ' z)))
  let midArg (ρ' : ℝ) (z : Euc4) : Euc4 :=
    torusChordMap (swarmTorCollar4D r ρ' (torusChordInv z))
  let fMid (ρ' : ℝ) (z : Euc4) : M := T_end sgnV1 (midArg ρ' z)
  let torusMap (ρ' : ℝ) (z : Euc4) : M :=
    if z ∈ torusChordOpenDom ∧ ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 5 / 16 then fNeck ρ' z
    else if z ∈ torusChordOpenDom ∧ ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 7 / 16 then fMid ρ' z
    else T_end sgnV1 z
  -- Overlap agreement: `fNeck ρ' = fMid ρ'` on `U_neck ∩ U_mid`
  have hOv_nm : ∀ {ρ'}, 0 < ρ' → ρ' ≤ ρ → ∀ z ∈ U_neck ∩ U_mid, fNeck ρ' z = fMid ρ' z := by
    intro ρ' hρ'0 hρ'le z ⟨hzn, hzm⟩
    set q := (euc4ToEuc2Prod (torusChordInv z)).1
    set v := (euc4ToEuc2Prod (torusChordInv z)).2
    have hq_lo : 5 / 16 - 1 / 1024 < ‖q‖ := hzm.2.1
    have hq_hi : ‖q‖ < 5 / 16 + 1 / 1024 := hzn.2.2.1
    have hv_lt : ‖v‖ < 9 / 8 := hzn.2.2.2
    have hq0 : 0 < ‖q‖ := by linarith
    set u := swarmNeckU b_q q
    have hun : ‖u‖ = 3 - 8 * ‖q‖ := norm_swarmNeckU b_q hq0 (by linarith)
    have hu_lo : 63 / 128 ≤ ‖u‖ := by linarith
    have hu_hi : ‖u‖ ≤ 65 / 128 := by linarith
    have hrat_pos : 0 < ρ' / ρ := div_pos hρ'0 hρ_pos
    have hrat_le : ρ' / ρ ≤ 1 := (div_le_one hρ_pos).mpr hρ'le
    have hvr : ‖(ρ' / ρ) • v‖ ≤ 9 / 8 := by
      rw [norm_smul, Real.norm_of_nonneg hrat_pos.le]; nlinarith [norm_nonneg v, hv_lt]
    have hinner := hInner_match u ((ρ' / ρ) • v) hu_lo hu_hi hvr
    have hu_cancel : r • tgReflX2D b_q (((3 / 2 - ‖u‖) * ‖u‖⁻¹) • u) = swarmTorRad2D r q := by
      rw [hun]
      dsimp only [u, swarmNeckU, swarmTorRad2D]
      rw [map_smul, map_smul, map_smul, tgReflX2D_invol, smul_smul, smul_smul,
        swarmTorMu_lo r (by linarith : ‖q‖ ≤ 161 / 512)]
      have hpos : (3 - 8 * ‖q‖) ≠ 0 := by linarith
      congr 1; field_simp [hpos, hq0.ne']; ring
    have hv_cancel : ρ • tgReflY2D sgnV1 (tgReflX2D false ((ρ' / ρ) • v)) =
        tgReflY2D (!sgnV1) (ρ' • rotAngle2D Real.pi v) := by
      rw [map_smul, map_smul, smul_smul, mul_div_cancel₀ _ hρ_pos.ne', map_smul]
      congr 1
      rw [rotAngle2D_pi]
      cases sgnV1 <;> ext i <;> fin_cases i <;> simp [tgReflY2D, tgReflX2D]
    have hmem_ball : euc2ProdToEuc4 (swarmTorRad2D r q,
        tgReflY2D (!sgnV1) (ρ' • rotAngle2D Real.pi v)) ∈ Metric.ball (0 : Euc4) r_H := by
      rw [mem_ball_zero_iff]
      have hn1 : ‖swarmTorRad2D r q‖ = r * (8 * ‖q‖ - 3 / 2) := by
        rw [norm_swarmTorRad2D hr_pos hr_le_16 (by linarith), swarmTorMu_lo r (by linarith)]
      have hn2 : ‖tgReflY2D (!sgnV1) (ρ' • rotAngle2D Real.pi v)‖ = ρ' * ‖v‖ := by
        rw [tgReflY2D_norm, norm_smul, Real.norm_of_nonneg hρ'0.le, norm_rotAngle2D]
      have hsq := glue_norm_euc2ProdToEuc4_le (swarmTorRad2D r q)
          (tgReflY2D (!sgnV1) (ρ' • rotAngle2D Real.pi v))
      rw [hn1, hn2] at hsq
      nlinarith [hr_rH4, hρ_rH4, hρ'le, hr_pos, hρ'0, hq_hi, hv_lt, norm_nonneg v]
    dsimp only [fNeck, neckArg, fMid, midArg, swarmTorCollar4D]
    rw [hinner, hu_cancel, hv_cancel, (hHe_lift _ hmem_ball).2,
      swarmTorLambda_lo ρ' (by linarith : ‖q‖ ≤ 3 / 8),
      swarmTorAngle_lo (by linarith : ‖q‖ ≤ 3 / 8)]
    unfold torusChordMap
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hrn : ‖swarmTorRad2D r q‖ ≤ 1 := by
      rw [norm_swarmTorRad2D hr_pos hr_le_16 (by linarith), swarmTorMu_lo r (by linarith)]
      nlinarith [hr_pos, hr_le_16, hq_hi]
    have hθ : ‖chordS1 ((swarmTorRad2D r q) 0)‖ = 1 :=
      norm_chordS1 (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (swarmTorRad2D r q) 0).trans hrn).trans (by norm_num))
    have hφ : ‖chordS1 ((swarmTorRad2D r q) 1)‖ = 1 :=
      norm_chordS1 (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (swarmTorRad2D r q) 1).trans hrn).trans (by norm_num))
    have hρv : ‖ρ' • rotAngle2D Real.pi v‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg hρ'0.le, norm_rotAngle2D]
      nlinarith [hρ'le, hρ_le_half, hv_lt, norm_nonneg v]
    exact hT_flip sgnV1 hθ hφ hρv
  -- Overlap agreement: `midArg ρ' z = z` (hence `fMid ρ' z = T_end sgnV1 z`) on `U_mid ∩ U_ext`
  have hOv_me : ∀ {ρ'}, ∀ z ∈ U_mid ∩ U_ext, midArg ρ' z = z := by
    intro ρ' z ⟨hzm, hze⟩
    set q := (euc4ToEuc2Prod (torusChordInv z)).1
    have hq_sq : ‖q‖ ^ 2 = ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 +
        ‖torusThickInvPhi z - torusBaseE0‖ ^ 2 := torusChordInv_fst_norm_sq hzm.1
    have hze2 : (7 / 16 : ℝ) ^ 2 < ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 +
        ‖torusThickInvPhi z - torusBaseE0‖ ^ 2 := hze.2
    have hq_ge : 7 / 16 ≤ ‖q‖ := by nlinarith [hze2, hq_sq, norm_nonneg q]
    have hq0 : 0 < ‖q‖ := by linarith
    dsimp only [midArg, swarmTorCollar4D, swarmTorRad2D]
    rw [swarmTorMu_hi r (by linarith : 3 / 8 ≤ ‖q‖), mul_inv_cancel₀ hq0.ne', one_smul,
      swarmTorLambda_hi ρ' hq_ge, swarmTorAngle_hi hq_ge, rotAngle2D_zero, one_smul,
      euc2ProdToEuc4_euc4ToEuc2Prod]
    exact torusChordMap_torusChordInv hzm.1
  -- Outer collar identity helper
  have hOut_eq : ∀ {ρ'}, 0 < ρ' → ρ' ≤ ρ → ∀ z ∈ U_neck,
      ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 1 / 4 + 1 / 1024 →
      fNeck ρ' z = F_start (euc2ProdToEuc4
        (r • swarmNeckU b_q (euc4ToEuc2Prod (torusChordInv z)).1,
         ρ' • (euc4ToEuc2Prod (torusChordInv z)).2)) := by
    intro ρ' hρ'0 hρ'le z hzn hq_hi
    set q := (euc4ToEuc2Prod (torusChordInv z)).1
    set v := (euc4ToEuc2Prod (torusChordInv z)).2
    have hq0 : 0 < ‖q‖ := by linarith [hzn.2.1]
    have hun : ‖swarmNeckU b_q q‖ = 3 - 8 * ‖q‖ := norm_swarmNeckU b_q hq0 (by linarith)
    have hrat_pos : 0 < ρ' / ρ := div_pos hρ'0 hρ_pos
    have hrat_le : ρ' / ρ ≤ 1 := (div_le_one hρ_pos).mpr hρ'le
    have hvr : ‖(ρ' / ρ) • v‖ ≤ 9 / 8 := by
      rw [norm_smul, Real.norm_of_nonneg hrat_pos.le]; nlinarith [norm_nonneg v, hzn.2.2.2]
    have hout := hOuter_match (swarmNeckU b_q q) ((ρ' / ρ) • v) (by linarith [hun, hq_hi])
      (by linarith [hun, hzn.2.1]) hvr
    have hscv : ρ • ((ρ' / ρ) • v) = ρ' • v := by rw [smul_smul, mul_div_cancel₀ _ hρ_pos.ne']
    have hmb : euc2ProdToEuc4 (r • swarmNeckU b_q q, ρ' • v) ∈ Metric.ball (0 : Euc4) r_H := by
      rw [mem_ball_zero_iff]
      have hsq := glue_norm_euc2ProdToEuc4_le (r • swarmNeckU b_q q) (ρ' • v)
      rw [norm_smul, Real.norm_of_nonneg hr_pos.le, hun, norm_smul, Real.norm_of_nonneg hρ'0.le] at hsq
      nlinarith [hr_rH4, hρ_rH4, hρ'le, hr_pos, hρ'0, hzn.2.1, hzn.2.2.2, norm_nonneg v]
    dsimp only [fNeck, neckArg]
    rw [hout, hscv, (hHs_lift _ hmb).2]
  -- Smoothness on raw open union `U_raw ρ'` and extraction of maximal regular open domain
  let U_mid_ok (ρ' : ℝ) : Set Euc4 := U_mid ∩ midArg ρ' ⁻¹' T_open sgnV1
  let U_raw (ρ' : ℝ) : Set Euc4 := U_neck ∪ U_mid_ok ρ' ∪ U_ext
  have hmidArg_cd : ∀ ρ', ContDiffOn ℝ ∞ (midArg ρ') U_mid := fun ρ' z hz => by
    have hqne : (euc4ToEuc2Prod (torusChordInv z)).1 ≠ 0 := norm_pos_iff.mp (by linarith [hz.2.1])
    have hmu_lt : ‖(euc4ToEuc2Prod (swarmTorCollar4D r ρ' (torusChordInv z))).1‖ < 2 := by
      dsimp only [swarmTorCollar4D]; rw [euc4ToEuc2Prod_euc2ProdToEuc4,
        norm_swarmTorRad2D hr_pos hr_le_16 (by linarith [hz.2.1])]
      have := strictMonoOn_swarmTorMu hr_pos hr_le_16 (by linarith [hz.2.1] : (1 / 4 : ℝ) ≤ _)
        (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2) hz.2.2.1
      rw [swarmTorMu_hi r (s := 1 / 2) (by norm_num)] at this; linarith
    exact ((contDiffOn_torusChordMap.contDiffAt
      ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).mem_nhds hmu_lt)).comp z
      ((contDiffAt_swarmTorCollar4D r ρ' hqne).comp z
        (contDiffOn_torusChordInv.contDiffAt (isOpen_torusChordOpenDom.mem_nhds hz.1)))).contDiffWithinAt
  have hUraw_open : ∀ ρ', IsOpen (U_raw ρ') := fun ρ' =>
    (hUneck_open.union ((hmidArg_cd ρ').continuousOn.isOpen_inter_preimage hUmid_open (hT_open sgnV1))).union
      hUext_open
  -- Agreement of `torusMap ρ'` with each local piece
  have hTm_neck : ∀ {ρ'}, 0 < ρ' → ρ' ≤ ρ → ∀ z ∈ U_neck, torusMap ρ' z = fNeck ρ' z := by
    intro ρ' hρ'0 hρ'le z hzn
    dsimp only [torusMap]
    by_cases h1 : ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 5 / 16
    · exact ite_eq_left ⟨hzn.1, h1⟩
    · rw [ite_eq_right (fun h => h1 h.2), ite_eq_left ⟨hzn.1, by linarith [hzn.2.2.1]⟩]
      exact (hOv_nm hρ'0 hρ'le z ⟨hzn, ⟨hzn.1, by linarith, by linarith [hzn.2.2.1], hzn.2.2.2⟩⟩).symm
  have hTm_mid : ∀ {ρ'}, 0 < ρ' → ρ' ≤ ρ → ∀ z ∈ U_mid, torusMap ρ' z = fMid ρ' z := by
    intro ρ' hρ'0 hρ'le z hzm
    dsimp only [torusMap]
    by_cases h1 : ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 5 / 16
    · rw [ite_eq_left ⟨hzm.1, h1⟩]
      exact hOv_nm hρ'0 hρ'le z ⟨⟨hzm.1, by linarith [hzm.2.1], by linarith, hzm.2.2.2⟩, hzm⟩
    · by_cases h2 : ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 7 / 16
      · rw [ite_eq_right (fun h => h1 h.2), ite_eq_left ⟨hzm.1, h2⟩]
      · rw [ite_eq_right (fun h => h1 h.2), ite_eq_right (fun h => h2 h.2)]
        have hqge7 : 7 / 16 ≤ ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ := not_lt.mp h2
        have hq0 : 0 < ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ := by linarith
        dsimp only [fMid, midArg, swarmTorCollar4D, swarmTorRad2D]
        rw [swarmTorMu_hi r (by linarith : 3 / 8 ≤ ‖(euc4ToEuc2Prod (torusChordInv z)).1‖),
          mul_inv_cancel₀ hq0.ne', one_smul,
          swarmTorLambda_hi ρ' hqge7,
          swarmTorAngle_hi hqge7, rotAngle2D_zero, one_smul,
          euc2ProdToEuc4_euc4ToEuc2Prod, torusChordMap_torusChordInv hzm.1]
  have hTm_ext : ∀ {ρ'}, ∀ z ∈ U_ext, torusMap ρ' z = T_end sgnV1 z := by
    intro ρ' z hze
    dsimp only [torusMap]
    have hze2 : (7 / 16 : ℝ) ^ 2 < ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 +
        ‖torusThickInvPhi z - torusBaseE0‖ ^ 2 := hze.2
    have hnot : ∀ c : ℝ, c ≤ 7 / 16 → ¬ (z ∈ torusChordOpenDom ∧
        ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < c) := fun c hc ⟨hcd, hlt⟩ => by
      have hsq := torusChordInv_fst_norm_sq hcd
      nlinarith [hze2, hsq, norm_nonneg (euc4ToEuc2Prod (torusChordInv z)).1, hc]
    rw [ite_eq_right (hnot (5 / 16) (by norm_num)), ite_eq_right (hnot (7 / 16) (by norm_num))]
  -- Smoothness of `torusMap ρ'` on `U_raw ρ'`
  have hTm_cd : ∀ {ρ'}, 0 < ρ' → ρ' ≤ ρ →
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (torusMap ρ') (U_raw ρ') := by
    intro ρ' hρ'0 hρ'le z hz
    rcases hz with (hzn | hzm) | hze
    · have hfN : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (fNeck ρ') z := by
        have hq0 : 0 < ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ := by linarith [hzn.2.1]
        have hna_cd : ContDiffAt ℝ ∞ (neckArg ρ') z :=
          euc2ProdToEuc4CLM.contDiff.contDiffAt.comp z
            (((contDiffAt_swarmNeckU b_q (norm_pos_iff.mp hq0)).comp z
              (euc4FstCLM.contDiff.contDiffAt.comp z
                (contDiffOn_torusChordInv.contDiffAt (isOpen_torusChordOpenDom.mem_nhds hzn.1)))).prodMk
              ((contDiff_id.const_smul (ρ' / ρ)).contDiffAt.comp z
                (euc4SndCLM.contDiff.contDiffAt.comp z
                  (contDiffOn_torusChordInv.contDiffAt (isOpen_torusChordOpenDom.mem_nhds hzn.1)))))
        have hun : ‖(euc4ToEuc2Prod (neckArg ρ' z)).1‖ =
            3 - 8 * ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ := by
          dsimp only [neckArg]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
          exact norm_swarmNeckU b_q hq0 (by linarith [hzn.2.2.1])
        have hvn : ‖(euc4ToEuc2Prod (neckArg ρ' z)).2‖ ≤ 9 / 8 := by
          dsimp only [neckArg]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
            Real.norm_of_nonneg (div_pos hρ'0 hρ_pos).le]
          have hle1 : ρ' / ρ ≤ 1 := (div_le_one hρ_pos).mpr hρ'le
          nlinarith [hzn.2.2.2, norm_nonneg (euc4ToEuc2Prod (torusChordInv z)).2]
        have htn_in : tubeNeck4D 1 L wScale (neckArg ρ' z) ∈ U_tube :=
          hTube_in _ (by linarith [hun, hzn.2.2.1]) (by linarith [hun, hzn.2.1]) hvn
        have hbox := hBox_bounds (neckArg ρ' z) (by linarith [hun, hzn.2.2.1])
          (by linarith [hun, hzn.2.1]) hvn
        have hφ_cd_at : ContDiffAt ℝ ∞ (fun x => φ_euc (tubeNeck4D 1 L wScale (neckArg ρ' x))) z :=
          (hφeuc_cd.contDiffAt (hUtube_open.mem_nhds htn_in)).comp z
            (((tubeNeck4D_contDiffOn 1 L wScale).contDiffAt
              ((isOpen_ne.preimage euc4FstCLM.continuous).mem_nhds
                (show (euc4ToEuc2Prod (neckArg ρ' z)).1 ≠ 0 from
                  norm_pos_iff.mp (by linarith [hun, hzn.2.2.1])))).comp z hna_cd)
        exact (hΨ_cd.contMDiffAt (hUΨ_open.mem_nhds (hbox_sub ⟨hbox.2.1, hbox.2.2.1, hbox.2.2.2⟩))).comp
          z hφ_cd_at.contMDiffAt
      refine (hfN.congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards [hUneck_open.mem_nhds hzn] with y hy; exact hTm_neck hρ'0 hρ'le y hy
    · have hfM : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (fMid ρ') z :=
        ((hT_cd sgnV1).contMDiffAt ((hT_open sgnV1).mem_nhds hzm.2)).comp z
          ((hmidArg_cd ρ').contDiffAt (hUmid_open.mem_nhds hzm.1)).contMDiffAt
      refine (hfM.congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards [hUmid_open.mem_nhds hzm.1] with y hy; exact hTm_mid hρ'0 hρ'le y hy
    · have hfE : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (T_end sgnV1) z :=
        (hT_cd sgnV1).contMDiffAt ((hT_open sgnV1).mem_nhds hze.1.2)
      refine (hfE.congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards [hUext_open.mem_nhds hze] with y hy; exact hTm_ext y hy
  -- Regular open domain = maximal open subset of `U_raw ρ'` where `fderiv` is bijective!
  let torusOpenDom (ρ' : ℝ) : Set Euc4 :=
    interior {z ∈ U_raw ρ' | Function.Bijective (fderiv ℝ (chartAt Euc4 (torusMap ρ' z) ∘ torusMap ρ') z)}
  have hMem_openDom : ∀ {ρ'}, 0 < ρ' → ρ' ≤ ρ → ∀ {z : Euc4}, z ∈ U_raw ρ' →
      Function.Bijective (fderiv ℝ (chartAt Euc4 (torusMap ρ' z) ∘ torusMap ρ') z) →
      z ∈ torusOpenDom ρ' := fun {ρ'} hρ'0 hρ'le {z} hz hbij => by
    obtain ⟨W, hW_open, hzW, hWU, hW_bij⟩ :=
      exists_open_bij_fderiv_mfld (hUraw_open ρ') (hTm_cd hρ'0 hρ'le) hz hbij
    exact mem_interior.mpr ⟨W, fun w hw => ⟨hWU hw, hW_bij w hw⟩, hW_open, hzW⟩
  -- Helper: bijective `fderiv` of `neckArg ρ'` on `U_neck`
  have hna_bij : ∀ {ρ'}, 0 < ρ' → ∀ z ∈ U_neck, Function.Bijective (fderiv ℝ (neckArg ρ') z) := by
    intro ρ' hρ'0 z hzn
    let scN : Euc4 → Euc4 := fun w =>
      euc2ProdToEuc4 (swarmNeckU b_q (euc4ToEuc2Prod w).1, (ρ' / ρ) • (euc4ToEuc2Prod w).2)
    let scNinv : Euc4 → Euc4 := fun w =>
      euc2ProdToEuc4 (swarmNeckUInv b_q (euc4ToEuc2Prod w).1, (ρ / ρ') • (euc4ToEuc2Prod w).2)
    have hq0 : 0 < ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ := by linarith [hzn.2.1]
    have hqlt : ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 3 / 8 := by linarith [hzn.2.2.1]
    have hscN_cd : ContDiffAt ℝ ∞ scN (torusChordInv z) :=
      euc2ProdToEuc4CLM.contDiff.contDiffAt.comp (torusChordInv z)
        (((contDiffAt_swarmNeckU b_q (norm_pos_iff.mp hq0)).comp (torusChordInv z) euc4FstCLM.contDiff.contDiffAt).prodMk
          ((contDiff_id.const_smul (ρ' / ρ)).contDiffAt.comp (torusChordInv z) euc4SndCLM.contDiff.contDiffAt))
    have hune : (euc4ToEuc2Prod (scN (torusChordInv z))).1 ≠ 0 := by
      dsimp only [scN]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      exact norm_pos_iff.mp (by rw [norm_swarmNeckU b_q hq0 hqlt]; linarith)
    have hscNinv_cd : ContDiffAt ℝ ∞ scNinv (scN (torusChordInv z)) :=
      euc2ProdToEuc4CLM.contDiff.contDiffAt.comp (scN (torusChordInv z))
        (((contDiffAt_swarmNeckUInv b_q hune).comp (scN (torusChordInv z)) euc4FstCLM.contDiff.contDiffAt).prodMk
          ((contDiff_id.const_smul (ρ / ρ')).contDiffAt.comp (scN (torusChordInv z)) euc4SndCLM.contDiff.contDiffAt))
    have hscN_bij : Function.Bijective (fderiv ℝ scN (torusChordInv z)) := by
      have hV : IsOpen {w : Euc4 | 0 < ‖(euc4ToEuc2Prod w).1‖ ∧ ‖(euc4ToEuc2Prod w).1‖ < 3 / 8} :=
        (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
          (isOpen_lt euc4FstCLM.continuous.norm continuous_const)
      refine bijective_fderiv_of_left_inv_nhds hscN_cd hscNinv_cd ?_
      filter_upwards [hV.mem_nhds ⟨hq0, hqlt⟩] with w hw
      dsimp only [scNinv, scN, Function.comp_apply]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, swarmNeckUInv_leftInv b_q hw.1 hw.2, smul_smul,
        show (ρ / ρ') * (ρ' / ρ) = 1 by field_simp [hρ_pos.ne', hρ'0.ne'], one_smul]
      exact euc2ProdToEuc4_euc4ToEuc2Prod w
    have hci_bij := torusChordInv_bijective_fderiv hzn.1 (by linarith [hzn.2.2.1]) (by linarith [hzn.2.2.2])
    change Function.Bijective (fderiv ℝ (scN ∘ torusChordInv) z)
    rw [fderiv_comp z (hscN_cd.differentiableAt (by simp))
      ((contDiffOn_torusChordInv.contDiffAt (isOpen_torusChordOpenDom.mem_nhds hzn.1)).differentiableAt (by simp))]
    exact hscN_bij.comp hci_bij
  -- `modelPuncturedTorus4D ⊆ torusOpenDom ρ'`
  have htor_dom_pf : ∀ {ρ'}, 0 < ρ' → ρ' ≤ ρ → modelPuncturedTorus4D ⊆ torusOpenDom ρ' := by
    intro ρ' hρ'0 hρ'le z hz
    rcases hz with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hpunc, _⟩, rfl⟩
    have hθ : ‖θ.1‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
    have hφ : ‖φ.1‖ = 1 := mem_sphere_zero_iff_norm.mp φ.2
    have hv : ‖v.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
    have hv0 : |v.1 0| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 0).trans hv).trans_lt (by norm_num)
    have hv1 : |v.1 1| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 1).trans hv).trans_lt (by norm_num)
    obtain ⟨h1, h2, h3, hdom⟩ := torusThickInv_leftInverse_open hθ hφ hv0 hv1
    set p := torusThickMap θ.1 φ.1 v.1
    by_cases hbig : (7 / 16 : ℝ) ^ 2 < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2
    · have hp_full : p ∈ swarmFullThickTorus4D := ⟨θ.1, φ.1, v.1, hθ, hφ, hv, rfl⟩
      have hpe : p ∈ U_ext := ⟨⟨hdom, hT_dom sgnV1 hp_full⟩,
        by change (7 / 16 : ℝ) ^ 2 < ‖torusThickInvTheta p - torusBaseE0‖ ^ 2 +
             ‖torusThickInvPhi p - torusBaseE0‖ ^ 2; rwa [h1, h2]⟩
      refine hMem_openDom hρ'0 hρ'le (Or.inr hpe) ?_
      have hev : chartAt Euc4 (torusMap ρ' p) ∘ torusMap ρ' =ᶠ[𝓝 p]
          chartAt Euc4 (T_end sgnV1 p) ∘ T_end sgnV1 := by
        rw [hTm_ext p hpe]
        filter_upwards [hUext_open.mem_nhds hpe] with y hy; exact congrArg _ (hTm_ext y hy)
      rw [hev.fderiv_eq]; exact hT_bij sgnV1 p (hT_dom sgnV1 hp_full)
    · push Not at hbig
      have hcdom : p ∈ torusChordOpenDom :=
        mem_torusChordOpenDom_of_dist_sq_lt_one hdom (by rw [h1, h2]; linarith)
      have hqsq : ‖(euc4ToEuc2Prod (torusChordInv p)).1‖ ^ 2 =
          ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 := by
        rw [torusChordInv_fst_norm_sq hcdom, h1, h2]
      have hq_lo : 1 / 4 ≤ ‖(euc4ToEuc2Prod (torusChordInv p)).1‖ := by
        have hp' : (1 / 16 : ℝ) ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 := hpunc
        nlinarith [hqsq, norm_nonneg (euc4ToEuc2Prod (torusChordInv p)).1]
      have hq_hi : ‖(euc4ToEuc2Prod (torusChordInv p)).1‖ ≤ 7 / 16 := by
        nlinarith [hqsq, hbig, norm_nonneg (euc4ToEuc2Prod (torusChordInv p)).1]
      have hv_eq : (euc4ToEuc2Prod (torusChordInv p)).2 = v.1 := by
        unfold torusChordInv; rw [euc4ToEuc2Prod_euc2ProdToEuc4, h3]
      by_cases hmid : ‖(euc4ToEuc2Prod (torusChordInv p)).1‖ ≤ 5 / 16
      · have hpn : p ∈ U_neck := ⟨hcdom, by linarith, by linarith, by rw [hv_eq]; linarith⟩
        refine hMem_openDom hρ'0 hρ'le (Or.inl (Or.inl hpn)) ?_
        have hev : chartAt Euc4 (torusMap ρ' p) ∘ torusMap ρ' =ᶠ[𝓝 p]
            chartAt Euc4 (fNeck ρ' p) ∘ fNeck ρ' := by
          rw [hTm_neck hρ'0 hρ'le p hpn]
          filter_upwards [hUneck_open.mem_nhds hpn] with y hy
          exact congrArg _ (hTm_neck hρ'0 hρ'le y hy)
        rw [hev.fderiv_eq]
        have hun : ‖(euc4ToEuc2Prod (neckArg ρ' p)).1‖ =
            3 - 8 * ‖(euc4ToEuc2Prod (torusChordInv p)).1‖ := by
          dsimp only [neckArg]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
          exact norm_swarmNeckU b_q (by linarith) (by linarith)
        have hvn : ‖(euc4ToEuc2Prod (neckArg ρ' p)).2‖ ≤ 1 := by
          dsimp only [neckArg]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hv_eq, norm_smul,
            Real.norm_of_nonneg (div_pos hρ'0 hρ_pos).le]
          have hle1 : ρ' / ρ ≤ 1 := (div_le_one hρ_pos).mpr hρ'le
          nlinarith [hv, norm_nonneg v.1]
        have htn_in : tubeNeck4D 1 L wScale (neckArg ρ' p) ∈ U_tube :=
          hTube_in _ (by linarith [hun, hmid]) (by linarith [hun, hq_lo]) (by linarith)
        have hbox := hBox_bounds (neckArg ρ' p) (by linarith [hun, hmid])
          (by linarith [hun, hq_lo]) (by linarith)
        have hna_cd : ContDiffAt ℝ ∞ (neckArg ρ') p :=
          euc2ProdToEuc4CLM.contDiff.contDiffAt.comp p
            (((contDiffAt_swarmNeckU b_q (show (euc4ToEuc2Prod (torusChordInv p)).1 ≠ 0 from
                norm_pos_iff.mp (by linarith [hq_lo]))).comp p
              (euc4FstCLM.contDiff.contDiffAt.comp p
                (contDiffOn_torusChordInv.contDiffAt (isOpen_torusChordOpenDom.mem_nhds hcdom)))).prodMk
              ((contDiff_id.const_smul (ρ' / ρ)).contDiffAt.comp p
                (euc4SndCLM.contDiff.contDiffAt.comp p
                  (contDiffOn_torusChordInv.contDiffAt (isOpen_torusChordOpenDom.mem_nhds hcdom)))))
        have htn_cd : ContDiffAt ℝ ∞ (tubeNeck4D 1 L wScale) (neckArg ρ' p) :=
          (tubeNeck4D_contDiffOn 1 L wScale).contDiffAt
            ((isOpen_ne.preimage euc4FstCLM.continuous).mem_nhds
              (show (euc4ToEuc2Prod (neckArg ρ' p)).1 ≠ 0 from
                norm_pos_iff.mp (by linarith [hun, hmid])))
        have hφ_cd_at := hφeuc_cd.contDiffAt (hUtube_open.mem_nhds htn_in)
        have hcomp_bij : Function.Bijective
            (fderiv ℝ (fun x => φ_euc (tubeNeck4D 1 L wScale (neckArg ρ' x))) p) := by
          rw [show (fun x => φ_euc (tubeNeck4D 1 L wScale (neckArg ρ' x))) =
              φ_euc ∘ (tubeNeck4D 1 L wScale ∘ neckArg ρ') from rfl,
            fderiv_comp p (hφ_cd_at.differentiableAt (by simp))
              ((htn_cd.comp p hna_cd).differentiableAt (by simp)),
            fderiv_comp p (htn_cd.differentiableAt (by simp)) (hna_cd.differentiableAt (by simp))]
          exact (hφeuc_bij _ htn_in).comp
            ((tubeNeck4D_bijective_fderiv one_pos hL hw0 hw_le_max
              (by linarith [hun, hmid]) (by linarith [hun, hq_lo]) hvn).comp (hna_bij hρ'0 p hpn))
        exact comp_bij_fderiv_mfld hUΨ_open hΨ_cd hΨ_bij
          (hφ_cd_at.comp p (htn_cd.comp p hna_cd))
          (hbox_sub ⟨hbox.2.1, hbox.2.2.1, hbox.2.2.2⟩) hcomp_bij
      · push Not at hmid
        have hpm : p ∈ U_mid := ⟨hcdom, by linarith, by linarith, by rw [hv_eq]; linarith⟩
        have hma_full : midArg ρ' p ∈ swarmFullThickTorus4D := by
          dsimp only [midArg, swarmTorCollar4D, torusChordMap]
          rw [euc4ToEuc2Prod_euc2ProdToEuc4]
          have hmn : ‖swarmTorRad2D r (euc4ToEuc2Prod (torusChordInv p)).1‖ ≤ 7 / 16 := by
            rw [norm_swarmTorRad2D hr_pos hr_le_16 hq_lo]
            have := (strictMonoOn_swarmTorMu hr_pos hr_le_16).monotoneOn hq_lo (by norm_num : (1 / 4 : ℝ) ≤ 7 / 16) hq_hi
            rwa [swarmTorMu_hi r (s := 7 / 16) (by norm_num)] at this
          have hlbd := swarmTorLambda_bounds (hρ'le.trans hρ_le_one) ‖(euc4ToEuc2Prod (torusChordInv p)).1‖
          refine ⟨_, _, _,
            norm_chordS1 (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (swarmTorRad2D r _) 0).trans hmn).trans (by norm_num)),
            norm_chordS1 (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (swarmTorRad2D r _) 1).trans hmn).trans (by norm_num)),
            ?_, rfl⟩
          rw [hv_eq, norm_smul, Real.norm_of_nonneg (hρ'0.trans_le hlbd.1).le, norm_rotAngle2D]
          nlinarith [hlbd.2, hρ'0, hlbd.1, norm_nonneg v.1, hv]
        refine hMem_openDom hρ'0 hρ'le (Or.inl (Or.inr ⟨hpm, hT_dom sgnV1 hma_full⟩)) ?_
        have hev : chartAt Euc4 (torusMap ρ' p) ∘ torusMap ρ' =ᶠ[𝓝 p]
            chartAt Euc4 (fMid ρ' p) ∘ fMid ρ' := by
          rw [hTm_mid hρ'0 hρ'le p hpm]
          filter_upwards [hUmid_open.mem_nhds hpm] with y hy
          exact congrArg _ (hTm_mid hρ'0 hρ'le y hy)
        rw [hev.fderiv_eq]
        have hmn_lt : ‖(euc4ToEuc2Prod (swarmTorCollar4D r ρ' (torusChordInv p))).1‖ < 2 := by
          dsimp only [swarmTorCollar4D]; rw [euc4ToEuc2Prod_euc2ProdToEuc4,
            norm_swarmTorRad2D hr_pos hr_le_16 hq_lo]
          have := (strictMonoOn_swarmTorMu hr_pos hr_le_16).monotoneOn hq_lo (by norm_num : (1 / 4 : ℝ) ≤ 7 / 16) hq_hi
          rw [swarmTorMu_hi r (s := 7 / 16) (by norm_num)] at this; linarith
        have hvn_lt : ‖(euc4ToEuc2Prod (swarmTorCollar4D r ρ' (torusChordInv p))).2‖ < 2 := by
          dsimp only [swarmTorCollar4D]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hv_eq]
          have hlbd := swarmTorLambda_bounds (hρ'le.trans hρ_le_one) ‖(euc4ToEuc2Prod (torusChordInv p)).1‖
          rw [norm_smul, Real.norm_of_nonneg (hρ'0.trans_le hlbd.1).le, norm_rotAngle2D]
          nlinarith [hv, norm_nonneg v.1]
        have hcol_cd := contDiffAt_swarmTorCollar4D r ρ'
          (show (euc4ToEuc2Prod (torusChordInv p)).1 ≠ 0 from norm_pos_iff.mp (by linarith [hq_lo]))
        have hci_cd := contDiffOn_torusChordInv.contDiffAt (isOpen_torusChordOpenDom.mem_nhds hcdom)
        have hma_bij : Function.Bijective (fderiv ℝ (midArg ρ') p) := by
          change Function.Bijective (fderiv ℝ (torusChordMap ∘ (swarmTorCollar4D r ρ' ∘ torusChordInv)) p)
          rw [fderiv_comp p ((contDiffOn_torusChordMap.contDiffAt
                ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).mem_nhds hmn_lt)).differentiableAt (by simp))
              ((hcol_cd.comp p hci_cd).differentiableAt (by simp)),
            fderiv_comp p (hcol_cd.differentiableAt (by simp)) (hci_cd.differentiableAt (by simp))]
          exact (swarmNeckGlue_torusChordMap_bijective_fderiv hmn_lt hvn_lt).comp
            ((bijective_fderiv_swarmTorCollar4D hr_pos hr_le_16 hρ'0 (hρ'le.trans hρ_le_one) hq_lo).comp
              (torusChordInv_bijective_fderiv hcdom (by linarith) (by rw [hv_eq]; linarith)))
        exact comp_bij_fderiv_mfld (hT_open sgnV1) (hT_cd sgnV1) (hT_bij sgnV1)
          ((hmidArg_cd ρ').contDiffAt (hUmid_open.mem_nhds hpm)) (hT_dom sgnV1 hma_full) hma_bij
  -- Helper classifying every `z ∈ modelPuncturedTorus4D` into neck (`< 5/16`) vs torus (`≥ 5/16`)
  have hTorRep_props : ∀ {ρ'}, 0 < ρ' → ρ' ≤ ρ → ∀ z ∈ modelPuncturedTorus4D,
      ¬ (z ∈ torusChordOpenDom ∧ ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 5 / 16) →
      ∃ w : Euc4, w ∈ swarmFullThickTorus4D ∧ torusMap ρ' z = T_end sgnV1 w ∧
        (r ^ 2 ≤ ‖torusThickInvTheta w - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi w - torusBaseE0‖ ^ 2) ∧
        (‖torusThickInvTheta w - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi w - torusBaseE0‖ ^ 2 ≤ (3 / 8 : ℝ) ^ 2 →
          w ∈ torusChordOpenDom ∧
          r ≤ ‖(euc4ToEuc2Prod (torusChordInv w)).1‖ ∧
          ‖(euc4ToEuc2Prod (torusChordInv w)).1‖ ≤ 3 / 8 ∧
          ‖(euc4ToEuc2Prod (torusChordInv w)).2‖ ≤ ρ') ∧
        (z ∈ torusChordOpenDom ∧ ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 7 / 16 →
          w = midArg ρ' z ∧ ‖(euc4ToEuc2Prod (torusChordInv w)).1‖ < 7 / 16) ∧
        (¬ (z ∈ torusChordOpenDom ∧ ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 7 / 16) →
          w = z ∧ (7 / 16 : ℝ) ^ 2 ≤ ‖torusThickInvTheta w - torusBaseE0‖ ^ 2 +
            ‖torusThickInvPhi w - torusBaseE0‖ ^ 2) := by
    intro ρ' hρ'0 hρ'le z hz hnotN
    rcases hz with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hpunc, _⟩, rfl⟩
    have hθ : ‖θ.1‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
    have hφ : ‖φ.1‖ = 1 := mem_sphere_zero_iff_norm.mp φ.2
    have hv : ‖v.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
    obtain ⟨h1, h2, h3, hdom⟩ := torusThickInv_leftInverse_open hθ hφ
      (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 0).trans hv).trans_lt (by norm_num))
      (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 1).trans hv).trans_lt (by norm_num))
    set p := torusThickMap θ.1 φ.1 v.1
    by_cases hmid : p ∈ torusChordOpenDom ∧ ‖(euc4ToEuc2Prod (torusChordInv p)).1‖ < 7 / 16
    · have hq_ge : 5 / 16 ≤ ‖(euc4ToEuc2Prod (torusChordInv p)).1‖ := not_lt.mp fun h => hnotN ⟨hmid.1, h⟩
      have hv_eq : (euc4ToEuc2Prod (torusChordInv p)).2 = v.1 := by
        unfold torusChordInv; rw [euc4ToEuc2Prod_euc2ProdToEuc4, h3]
      set q := (euc4ToEuc2Prod (torusChordInv p)).1
      set q' := swarmTorRad2D r q
      set v' := swarmTorLambda ρ' ‖q‖ • rotAngle2D (swarmTorAngle ‖q‖) v.1
      have hq'n : ‖q'‖ = swarmTorMu r ‖q‖ := norm_swarmTorRad2D hr_pos hr_le_16 (by linarith)
      have hq'_ge : r ≤ ‖q'‖ := by
        rw [hq'n]
        have hmem_q : (1 / 4 : ℝ) ≤ ‖q‖ := by linarith [hq_ge]
        have := (strictMonoOn_swarmTorMu hr_pos hr_le_16).monotoneOn
          (Set.mem_Ici.mpr (by norm_num : (1 / 4 : ℝ) ≤ 5 / 16))
          (Set.mem_Ici.mpr hmem_q) hq_ge
        rwa [swarmTorMu_lo r (s := 5 / 16) (by norm_num), show r * (8 * (5 / 16 : ℝ) - 3 / 2) = r by ring] at this
      have hq'_lt : ‖q'‖ < 7 / 16 := by
        rw [hq'n]
        have hmem_q : (1 / 4 : ℝ) ≤ ‖q‖ := by linarith [hq_ge]
        have := strictMonoOn_swarmTorMu hr_pos hr_le_16
          (Set.mem_Ici.mpr hmem_q)
          (Set.mem_Ici.mpr (by norm_num : (1 / 4 : ℝ) ≤ 7 / 16)) hmid.2
        rwa [swarmTorMu_hi r (s := 7 / 16) (by norm_num)] at this
      have hlbd := swarmTorLambda_bounds (hρ'le.trans hρ_le_one) ‖q‖
      have hv'n : ‖v'‖ ≤ 1 := by
        dsimp only [v']; rw [norm_smul, Real.norm_of_nonneg (hρ'0.trans_le hlbd.1).le, norm_rotAngle2D]
        nlinarith [hlbd.2, hρ'0, hlbd.1, norm_nonneg v.1, hv]
      have hw_cd : midArg ρ' p ∈ torusChordOpenDom ∧ torusChordInv (midArg ρ' p) = euc2ProdToEuc4 (q', v') := by
        have hma : midArg ρ' p = torusChordMap (euc2ProdToEuc4 (q', v')) := by
          dsimp only [midArg, swarmTorCollar4D, q', v', q]; rw [hv_eq]
        rw [hma]
        exact torusChordInv_torusChordMap
          (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith)
          (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith)
      have hw_sq : ‖torusThickInvTheta (midArg ρ' p) - torusBaseE0‖ ^ 2 +
          ‖torusThickInvPhi (midArg ρ' p) - torusBaseE0‖ ^ 2 = ‖q'‖ ^ 2 := by
        rw [← torusChordInv_fst_norm_sq hw_cd.1, hw_cd.2, euc4ToEuc2Prod_euc2ProdToEuc4]
      refine ⟨midArg ρ' p, ?_, ?_, ?_, ?_, fun _ => ⟨rfl, by
          rw [hw_cd.2, euc4ToEuc2Prod_euc2ProdToEuc4]; exact hq'_lt⟩, fun hn => absurd hmid hn⟩
      · have hma : midArg ρ' p = torusChordMap (euc2ProdToEuc4 (q', v')) := by
          dsimp only [midArg, swarmTorCollar4D, q', v', q]; rw [hv_eq]
        rw [hma]; unfold torusChordMap; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        exact ⟨_, _, _,
          norm_chordS1 (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q' 0).trans hq'_lt.le).trans (by norm_num)),
          norm_chordS1 (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q' 1).trans hq'_lt.le).trans (by norm_num)),
          hv'n, rfl⟩
      · dsimp only [torusMap]
        rw [ite_eq_right hnotN, ite_eq_left hmid]
      · rw [hw_sq]; nlinarith [hq'_ge, hr_pos]
      · intro hle_38
        rw [hw_sq] at hle_38
        have hq'_le : ‖q'‖ ≤ 3 / 8 := by nlinarith [hle_38, norm_nonneg q']
        have hq_le38 : ‖q‖ ≤ 3 / 8 := by
          by_contra hgt38; push Not at hgt38
          have hge38 : 3 / 8 < ‖q'‖ := by
            rw [hq'n, swarmTorMu_hi r hgt38.le]; exact hgt38
          linarith [hq'_le]
        refine ⟨hw_cd.1, ?_, ?_, ?_⟩
        · rw [hw_cd.2, euc4ToEuc2Prod_euc2ProdToEuc4]; exact hq'_ge
        · rw [hw_cd.2, euc4ToEuc2Prod_euc2ProdToEuc4]; exact hq'_le
        · rw [hw_cd.2, euc4ToEuc2Prod_euc2ProdToEuc4]
          dsimp only [v']
          rw [swarmTorLambda_lo ρ' hq_le38, norm_smul, Real.norm_of_nonneg hρ'0.le, norm_rotAngle2D]
          exact mul_le_of_le_one_right hρ'0.le hv
    · have hsq_ge : (7 / 16 : ℝ) ^ 2 ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 := by
        by_contra hlt; push Not at hlt
        have hcd := mem_torusChordOpenDom_of_dist_sq_lt_one hdom (by rw [h1, h2]; linarith)
        have hnsq := torusChordInv_fst_norm_sq hcd
        rw [h1, h2] at hnsq
        exact hmid ⟨hcd, by nlinarith [hnsq, hlt, norm_nonneg (euc4ToEuc2Prod (torusChordInv p)).1]⟩
      refine ⟨p, ⟨θ.1, φ.1, v.1, hθ, hφ, hv, rfl⟩, ?_, ?_, ?_, fun h => absurd h hmid,
        fun _ => ⟨rfl, by rwa [h1, h2]⟩⟩
      · dsimp only [torusMap]
        rw [ite_eq_right hnotN, ite_eq_right hmid]
      · rw [h1, h2]; nlinarith [hr_le_16, hr_pos, hsq_ge]
      · intro hle_38; rw [h1, h2] at hle_38; nlinarith [hsq_ge, hle_38]
  -- Neck-vs-torus disjointness helper (`1/4 ≤ ‖q₁‖ < 5/16` vs `¬ neck`)
  have hNeck_disj_tor : ∀ {ρ'}, 0 < ρ' → ρ' ≤ ρ →
      ∀ z₁ ∈ modelPuncturedTorus4D,
      (z₁ ∈ torusChordOpenDom ∧ ‖(euc4ToEuc2Prod (torusChordInv z₁)).1‖ < 5 / 16) →
      ∀ z₂ ∈ modelPuncturedTorus4D,
      ¬ (z₂ ∈ torusChordOpenDom ∧ ‖(euc4ToEuc2Prod (torusChordInv z₂)).1‖ < 5 / 16) →
      torusMap ρ' z₁ ≠ torusMap ρ' z₂ := by
    intro ρ' hρ'0 hρ'le z₁ hz₁ h1 z₂ hz₂ h2 hEq
    rcases hz₁ with ⟨⟨⟨θ₁, φ₁⟩, v₁⟩, ⟨hp₁, _⟩, rfl⟩
    have hv₁ : ‖v₁.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v₁.2
    obtain ⟨k1, k2, k3, _⟩ := torusThickInv_leftInverse_open
      (mem_sphere_zero_iff_norm.mp θ₁.2) (mem_sphere_zero_iff_norm.mp φ₁.2)
      (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₁.1 0).trans hv₁).trans_lt (by norm_num))
      (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₁.1 1).trans hv₁).trans_lt (by norm_num))
    set q₁ := (euc4ToEuc2Prod (torusChordInv (torusThickMap θ₁.1 φ₁.1 v₁.1))).1
    have hq₁_lo : 1 / 4 ≤ ‖q₁‖ := by
      have hsq := torusChordInv_fst_norm_sq h1.1; rw [k1, k2] at hsq
      have hp' : (1 / 16 : ℝ) ≤ ‖θ₁.1 - torusBaseE0‖ ^ 2 + ‖φ₁.1 - torusBaseE0‖ ^ 2 := hp₁
      nlinarith [hsq, norm_nonneg q₁]
    have hv₁_eq : (euc4ToEuc2Prod (torusChordInv (torusThickMap θ₁.1 φ₁.1 v₁.1))).2 = v₁.1 := by
      unfold torusChordInv; rw [euc4ToEuc2Prod_euc2ProdToEuc4, k3]
    set u₁ := swarmNeckU b_q q₁
    have hu₁n : ‖u₁‖ = 3 - 8 * ‖q₁‖ := norm_swarmNeckU b_q (by linarith) (by linarith [h1.2])
    set w₁ := (ρ' / ρ) • v₁.1
    have hw₁n : ‖w₁‖ ≤ 1 := by
      dsimp only [w₁]; rw [norm_smul, Real.norm_of_nonneg (div_pos hρ'0 hρ_pos).le]
      have hrat := (div_le_one hρ_pos).mpr hρ'le
      nlinarith [hrat, div_pos hρ'0 hρ_pos, norm_nonneg v₁.1, hv₁]
    have hTm1 : torusMap ρ' (torusThickMap θ₁.1 φ₁.1 v₁.1) =
        Ψ (φ_euc (tubeNeck4D 1 L wScale (euc2ProdToEuc4 (u₁, w₁)))) := by
      dsimp only [torusMap]; rw [ite_eq_left h1]
      dsimp only [fNeck, neckArg, u₁, w₁, q₁]; rw [hv₁_eq]
    have hbox1 := hBox_bounds (euc2ProdToEuc4 (u₁, w₁))
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith [hu₁n, h1.2])
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith [hu₁n, hq₁_lo])
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith)
    obtain ⟨w, hw_full, hTm2, _, hw_near, _, _⟩ := hTorRep_props hρ'0 hρ'le z₂ hz₂ h2
    rw [hTm1, hTm2] at hEq
    by_cases hfar : (r_H / 2) ^ 2 ≤
        ‖torusThickInvTheta w - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi w - torusBaseE0‖ ^ 2
    · exact Set.disjoint_left.mp (hBox_disj_farT sgnV1)
        ⟨_, ⟨hbox1.2.1, hbox1.2.2.1, hbox1.2.2.2⟩, rfl⟩ ⟨w, ⟨hw_full, hfar⟩, hEq.symm⟩
    · have hle_rH : ‖torusThickInvTheta w - torusBaseE0‖ ^ 2 +
          ‖torusThickInvPhi w - torusBaseE0‖ ^ 2 ≤ (r_H / 2) ^ 2 := le_of_not_ge hfar
      obtain ⟨hw_cd, hqe_lo, _, hwe_le⟩ := hw_near (hle_rH.trans (by nlinarith [hrH, hrH_le]))
      have hqe_hi : ‖(euc4ToEuc2Prod (torusChordInv w)).1‖ ≤ r_H / 2 := by
        have hnsq := torusChordInv_fst_norm_sq hw_cd
        nlinarith [hnsq, hle_rH, norm_nonneg (euc4ToEuc2Prod (torusChordInv w)).1, hrH]
      set q_e := (euc4ToEuc2Prod (torusChordInv w)).1
      set v_e := (euc4ToEuc2Prod (torusChordInv w)).2
      have hw_rec : w = torusChordMap (euc2ProdToEuc4 (q_e, v_e)) := by
        dsimp only [q_e, v_e]; rw [euc2ProdToEuc4_euc4ToEuc2Prod, torusChordMap_torusChordInv hw_cd]
      have hθe : ‖chordS1 (q_e 0)‖ = 1 := norm_chordS1
        (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q_e 0).trans hqe_hi).trans (by linarith [hrH_le]))
      have hφe : ‖chordS1 (q_e 1)‖ = 1 := norm_chordS1
        (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q_e 1).trans hqe_hi).trans (by linarith [hrH_le]))
      have hflip_eq : T_end sgnV1 w =
          T_end false (torusChordMap (euc2ProdToEuc4 (q_e, tgReflY2D (!sgnV1) v_e))) := by
        rw [hw_rec]; unfold torusChordMap
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
        exact (hT_flip sgnV1 hθe hφe (hwe_le.trans (hρ'le.trans hρ_le_one))).symm
      have hmb_e : euc2ProdToEuc4 (q_e, tgReflY2D (!sgnV1) v_e) ∈ Metric.ball (0 : Euc4) r_H := by
        rw [mem_ball_zero_iff]
        have hsq := glue_norm_euc2ProdToEuc4_le q_e (tgReflY2D (!sgnV1) v_e)
        rw [tgReflY2D_norm] at hsq
        linarith [hqe_hi, hwe_le, hρ'le, hρ_rH4]
      rw [hflip_eq, ← (hHe_lift _ hmb_e).2] at hEq
      have hEuc := hΨ_inj (hbox_sub ⟨hbox1.2.1, hbox1.2.2.1, hbox1.2.2.2⟩) (hHe_lift _ hmb_e).1 hEq
      exact hEnd_disj u₁ w₁ q_e (tgReflY2D (!sgnV1) v_e)
        (by linarith [hu₁n, h1.2]) (by linarith [hu₁n, hq₁_lo]) hw₁n
        hqe_lo hqe_hi (by rw [tgReflY2D_norm]; exact hwe_le.trans hρ'le) hEuc
  refine ⟨{
    b_q := b_q
    sgnV1 := sgnV1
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
    seamParam := swarmNeckSeamParam b_q
    torusMap := torusMap
    torusOpenDom := torusOpenDom
    htor_open := fun _ _ => isOpen_interior
    htor_dom := fun hρ'0 hρ'le => htor_dom_pf hρ'0 hρ'le
    htor_cd := fun hρ'0 hρ'le => (hTm_cd hρ'0 hρ'le).mono (interior_subset.trans fun _ h => h.1)
    htor_bij := fun _ _ _ hz => (interior_subset hz).2
    htor_inj := by
      intro ρ' hρ'0 hρ'le z₁ hz₁ z₂ hz₂ hEq
      by_cases h1 : z₁ ∈ torusChordOpenDom ∧ ‖(euc4ToEuc2Prod (torusChordInv z₁)).1‖ < 5 / 16
      · by_cases h2 : z₂ ∈ torusChordOpenDom ∧ ‖(euc4ToEuc2Prod (torusChordInv z₂)).1‖ < 5 / 16
        · dsimp only [torusMap] at hEq
          rw [ite_eq_left h1, ite_eq_left h2] at hEq
          have hmem_k : ∀ z ∈ modelPuncturedTorus4D,
              (z ∈ torusChordOpenDom ∧ ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 5 / 16) →
              neckArg ρ' z ∈ K_neck_euc := fun z hz ⟨hcd, hlt⟩ => by
            obtain ⟨hqlo, hvle⟩ := glue_modelPunc_chord_bounds hz hcd
            have hun := norm_swarmNeckU b_q (q := (euc4ToEuc2Prod (torusChordInv z)).1)
              (by linarith [hqlo]) (by linarith [hlt])
            dsimp only [K_neck_euc, neckArg]; rw [mem_ofPred_eq, euc4ToEuc2Prod_euc2ProdToEuc4]
            refine ⟨by linarith [hun, hlt], by linarith [hun, hqlo], ?_⟩
            rw [norm_smul, Real.norm_of_nonneg (div_pos hρ'0 hρ_pos).le]
            have hrat := (div_le_one hρ_pos).mpr hρ'le
            nlinarith [hrat, div_pos hρ'0 hρ_pos, norm_nonneg (euc4ToEuc2Prod (torusChordInv z)).2, hvle]
          have hk1 := hmem_k z₁ hz₁ h1
          have hk2 := hmem_k z₂ hz₂ h2
          have hb1 := hBox_bounds _ (hKne_sub hk1).1 (hKne_sub hk1).2.1 (hKne_sub hk1).2.2
          have hb2 := hBox_bounds _ (hKne_sub hk2).1 (hKne_sub hk2).2.1 (hKne_sub hk2).2.2
          have hφeq := hΨ_inj (hbox_sub ⟨hb1.2.1, hb1.2.2.1, hb1.2.2.2⟩)
            (hbox_sub ⟨hb2.2.1, hb2.2.2.1, hb2.2.2.2⟩) hEq
          have hteq := hφeuc_inj (hTube_in _ (hKne_sub hk1).1 (hKne_sub hk1).2.1 (hKne_sub hk1).2.2)
            (hTube_in _ (hKne_sub hk2).1 (hKne_sub hk2).2.1 (hKne_sub hk2).2.2) hφeq
          have hneq := tubeNeck4D_injOn one_pos hL hw0 hw_le_max hk1 hk2 hteq
          have hp := congrArg euc4ToEuc2Prod hneq
          dsimp only [neckArg] at hp
          rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, Prod.mk.injEq] at hp
          have hq1_pos : 0 < ‖(euc4ToEuc2Prod (torusChordInv z₁)).1‖ :=
            lt_of_lt_of_le (by norm_num) (glue_modelPunc_chord_bounds hz₁ h1.1).1
          have hq2_pos : 0 < ‖(euc4ToEuc2Prod (torusChordInv z₂)).1‖ :=
            lt_of_lt_of_le (by norm_num) (glue_modelPunc_chord_bounds hz₂ h2.1).1
          have hqeq : (euc4ToEuc2Prod (torusChordInv z₁)).1 = (euc4ToEuc2Prod (torusChordInv z₂)).1 := by
            rw [← swarmNeckUInv_leftInv b_q hq1_pos (by linarith [h1.2]),
              ← swarmNeckUInv_leftInv b_q hq2_pos (by linarith [h2.2]), hp.1]
          have hveq : (euc4ToEuc2Prod (torusChordInv z₁)).2 = (euc4ToEuc2Prod (torusChordInv z₂)).2 :=
            smul_right_injective (Euc 2) (div_pos hρ'0 hρ_pos).ne' hp.2
          have hcieq : torusChordInv z₁ = torusChordInv z₂ := by
            rw [← euc2ProdToEuc4_euc4ToEuc2Prod (torusChordInv z₁),
              ← euc2ProdToEuc4_euc4ToEuc2Prod (torusChordInv z₂), Prod.ext hqeq hveq]
          rw [← torusChordMap_torusChordInv h1.1, ← torusChordMap_torusChordInv h2.1, hcieq]
        · exact absurd hEq (hNeck_disj_tor hρ'0 hρ'le z₁ hz₁ h1 z₂ hz₂ h2)
      · by_cases h2 : z₂ ∈ torusChordOpenDom ∧ ‖(euc4ToEuc2Prod (torusChordInv z₂)).1‖ < 5 / 16
        · exact absurd hEq.symm (hNeck_disj_tor hρ'0 hρ'le z₂ hz₂ h2 z₁ hz₁ h1)
        · obtain ⟨w₁, hw₁, hTm1, _, _, hm1, he1⟩ := hTorRep_props hρ'0 hρ'le z₁ hz₁ h1
          obtain ⟨w₂, hw₂, hTm2, _, _, hm2, he2⟩ := hTorRep_props hρ'0 hρ'le z₂ hz₂ h2
          rw [hTm1, hTm2] at hEq
          have hweq : w₁ = w₂ := hT_inj sgnV1 hw₁ hw₂ hEq
          by_cases hc1 : z₁ ∈ torusChordOpenDom ∧ ‖(euc4ToEuc2Prod (torusChordInv z₁)).1‖ < 7 / 16
          · by_cases hc2 : z₂ ∈ torusChordOpenDom ∧ ‖(euc4ToEuc2Prod (torusChordInv z₂)).1‖ < 7 / 16
            · have hma : midArg ρ' z₁ = midArg ρ' z₂ := (hm1 hc1).1.symm.trans (hweq.trans (hm2 hc2).1)
              have hq1_ge : 5 / 16 ≤ ‖(euc4ToEuc2Prod (torusChordInv z₁)).1‖ :=
                not_lt.mp fun h => h1 ⟨hc1.1, h⟩
              have hq2_ge : 5 / 16 ≤ ‖(euc4ToEuc2Prod (torusChordInv z₂)).1‖ :=
                not_lt.mp fun h => h2 ⟨hc2.1, h⟩
              have hmid_cd : ∀ z ∈ modelPuncturedTorus4D,
                  (z ∈ torusChordOpenDom ∧ 5 / 16 ≤ ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ ∧
                    ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 7 / 16) →
                  midArg ρ' z ∈ torusChordOpenDom ∧
                    torusChordInv (midArg ρ' z) = swarmTorCollar4D r ρ' (torusChordInv z) := by
                intro z hz ⟨hcd, hge, hlt⟩
                have hvle := (glue_modelPunc_chord_bounds hz hcd).2
                refine torusChordInv_torusChordMap ?_ ?_
                · dsimp only [swarmTorCollar4D]; rw [euc4ToEuc2Prod_euc2ProdToEuc4,
                    norm_swarmTorRad2D hr_pos hr_le_16 (by linarith)]
                  have := strictMonoOn_swarmTorMu hr_pos hr_le_16
                    (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by norm_num : (1 / 4 : ℝ) ≤ 7 / 16)) hlt
                  rw [swarmTorMu_hi r (s := 7 / 16) (by norm_num)] at this; linarith
                · dsimp only [swarmTorCollar4D]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
                  have hl := swarmTorLambda_bounds (hρ'le.trans hρ_le_one)
                    ‖(euc4ToEuc2Prod (torusChordInv z)).1‖
                  rw [norm_smul, Real.norm_of_nonneg (hρ'0.trans_le hl.1).le, norm_rotAngle2D]
                  nlinarith [hvle, norm_nonneg (euc4ToEuc2Prod (torusChordInv z)).2, hl.2]
              have hcol_eq : swarmTorCollar4D r ρ' (torusChordInv z₁) =
                  swarmTorCollar4D r ρ' (torusChordInv z₂) := by
                rw [← (hmid_cd z₁ hz₁ ⟨hc1.1, hq1_ge, hc1.2⟩).2,
                    ← (hmid_cd z₂ hz₂ ⟨hc2.1, hq2_ge, hc2.2⟩).2, hma]
              have hp := congrArg euc4ToEuc2Prod hcol_eq
              dsimp only [swarmTorCollar4D] at hp
              rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, Prod.mk.injEq] at hp
              have hqeq := injOn_swarmTorRad2D hr_pos hr_le_16 (by linarith : (1 / 4 : ℝ) ≤ _)
                (by linarith : (1 / 4 : ℝ) ≤ _) hp.1
              have hveq : (euc4ToEuc2Prod (torusChordInv z₁)).2 = (euc4ToEuc2Prod (torusChordInv z₂)).2 := by
                rw [hqeq] at hp
                exact rotAngle2D_injective _ (smul_right_injective (Euc 2)
                  (hρ'0.trans_le (swarmTorLambda_bounds (hρ'le.trans hρ_le_one)
                    ‖(euc4ToEuc2Prod (torusChordInv z₂)).1‖).1).ne' hp.2)
              have hcieq : torusChordInv z₁ = torusChordInv z₂ := by
                rw [← euc2ProdToEuc4_euc4ToEuc2Prod (torusChordInv z₁),
                  ← euc2ProdToEuc4_euc4ToEuc2Prod (torusChordInv z₂), Prod.ext hqeq hveq]
              rw [← torusChordMap_torusChordInv hc1.1, ← torusChordMap_torusChordInv hc2.1, hcieq]
            · exfalso
              have hlt := (hm1 hc1).2
              have hge := (he2 hc2).2
              rw [← hweq, (hm1 hc1).1] at hge
              have hq1_ge : 5 / 16 ≤ ‖(euc4ToEuc2Prod (torusChordInv z₁)).1‖ :=
                not_lt.mp fun h => h1 ⟨hc1.1, h⟩
              have hv1 := (glue_modelPunc_chord_bounds hz₁ hc1.1).2
              have hcd_w : midArg ρ' z₁ ∈ torusChordOpenDom := by
                refine (torusChordInv_torusChordMap ?_ ?_).1
                · dsimp only [swarmTorCollar4D]; rw [euc4ToEuc2Prod_euc2ProdToEuc4,
                    norm_swarmTorRad2D hr_pos hr_le_16 (by linarith)]
                  have := strictMonoOn_swarmTorMu hr_pos hr_le_16
                    (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by norm_num : (1 / 4 : ℝ) ≤ 7 / 16)) hc1.2
                  rw [swarmTorMu_hi r (s := 7 / 16) (by norm_num)] at this; linarith
                · dsimp only [swarmTorCollar4D]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
                  have hl := swarmTorLambda_bounds (hρ'le.trans hρ_le_one)
                    ‖(euc4ToEuc2Prod (torusChordInv z₁)).1‖
                  rw [norm_smul, Real.norm_of_nonneg (hρ'0.trans_le hl.1).le, norm_rotAngle2D]
                  nlinarith [hv1, norm_nonneg (euc4ToEuc2Prod (torusChordInv z₁)).2, hl.2]
              have hsq := torusChordInv_fst_norm_sq hcd_w
              rw [(hm1 hc1).1] at hlt
              nlinarith [hsq, hlt, hge, norm_nonneg (euc4ToEuc2Prod (torusChordInv (midArg ρ' z₁))).1]
          · by_cases hc2 : z₂ ∈ torusChordOpenDom ∧ ‖(euc4ToEuc2Prod (torusChordInv z₂)).1‖ < 7 / 16
            · exfalso
              have hlt := (hm2 hc2).2
              have hge := (he1 hc1).2
              rw [hweq, (hm2 hc2).1] at hge
              have hq2_ge : 5 / 16 ≤ ‖(euc4ToEuc2Prod (torusChordInv z₂)).1‖ :=
                not_lt.mp fun h => h2 ⟨hc2.1, h⟩
              have hv2 := (glue_modelPunc_chord_bounds hz₂ hc2.1).2
              have hcd_w : midArg ρ' z₂ ∈ torusChordOpenDom := by
                refine (torusChordInv_torusChordMap ?_ ?_).1
                · dsimp only [swarmTorCollar4D]; rw [euc4ToEuc2Prod_euc2ProdToEuc4,
                    norm_swarmTorRad2D hr_pos hr_le_16 (by linarith)]
                  have := strictMonoOn_swarmTorMu hr_pos hr_le_16
                    (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by norm_num : (1 / 4 : ℝ) ≤ 7 / 16)) hc2.2
                  rw [swarmTorMu_hi r (s := 7 / 16) (by norm_num)] at this; linarith
                · dsimp only [swarmTorCollar4D]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
                  have hl := swarmTorLambda_bounds (hρ'le.trans hρ_le_one)
                    ‖(euc4ToEuc2Prod (torusChordInv z₂)).1‖
                  rw [norm_smul, Real.norm_of_nonneg (hρ'0.trans_le hl.1).le, norm_rotAngle2D]
                  nlinarith [hv2, norm_nonneg (euc4ToEuc2Prod (torusChordInv z₂)).2, hl.2]
              have hsq := torusChordInv_fst_norm_sq hcd_w
              rw [(hm2 hc2).1] at hlt
              nlinarith [hsq, hlt, hge, norm_nonneg (euc4ToEuc2Prod (torusChordInv (midArg ρ' z₂))).1]
            · exact (he1 hc1).1.symm.trans (hweq.trans (he2 hc2).1)
    himg_sub := by
      rintro ρ' hρ'0 hρ'le _ ⟨z, hz, rfl⟩
      by_cases h1 : z ∈ torusChordOpenDom ∧ ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 5 / 16
      · left
        dsimp only [torusMap]; rw [ite_eq_left h1]
        obtain ⟨hqlo, hvle⟩ := glue_modelPunc_chord_bounds hz h1.1
        have hun := norm_swarmNeckU b_q (q := (euc4ToEuc2Prod (torusChordInv z)).1)
          (by linarith [hqlo]) (by linarith [h1.2])
        refine ⟨neckArg ρ' z, ?_, rfl⟩
        dsimp only [K_neck_euc, neckArg]; rw [mem_ofPred_eq, euc4ToEuc2Prod_euc2ProdToEuc4]
        refine ⟨by linarith [hun, h1.2], by linarith [hun, hqlo], ?_⟩
        rw [norm_smul, Real.norm_of_nonneg (div_pos hρ'0 hρ_pos).le]
        have hrat := (div_le_one hρ_pos).mpr hρ'le
        nlinarith [hrat, div_pos hρ'0 hρ_pos, norm_nonneg (euc4ToEuc2Prod (torusChordInv z)).2, hvle]
      · right
        obtain ⟨w, hw, hEq, _, _, _, _⟩ := hTorRep_props hρ'0 hρ'le z hz h1
        exact ⟨w, hw, hEq.symm⟩
    himg_sub_sharp := by
      rintro ρ' hρ'0 hρ'le _ ⟨z, hz, rfl⟩
      by_cases h1 : z ∈ torusChordOpenDom ∧ ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 5 / 16
      · left; left
        dsimp only [torusMap]; rw [ite_eq_left h1]
        obtain ⟨hqlo, hvle⟩ := glue_modelPunc_chord_bounds hz h1.1
        have hun := norm_swarmNeckU b_q (q := (euc4ToEuc2Prod (torusChordInv z)).1)
          (by linarith [hqlo]) (by linarith [h1.2])
        refine ⟨neckArg ρ' z, ?_, rfl⟩
        dsimp only [K_neck_euc, neckArg]; rw [mem_ofPred_eq, euc4ToEuc2Prod_euc2ProdToEuc4]
        refine ⟨by linarith [hun, h1.2], by linarith [hun, hqlo], ?_⟩
        rw [norm_smul, Real.norm_of_nonneg (div_pos hρ'0 hρ_pos).le]
        have hrat := (div_le_one hρ_pos).mpr hρ'le
        nlinarith [hrat, div_pos hρ'0 hρ_pos, norm_nonneg (euc4ToEuc2Prod (torusChordInv z)).2, hvle]
      · obtain ⟨w, hw, hEq, _, hnear, _, _⟩ := hTorRep_props hρ'0 hρ'le z hz h1
        by_cases hfar : (3 / 8 : ℝ) ^ 2 ≤
            ‖torusThickInvTheta w - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi w - torusBaseE0‖ ^ 2
        · left; right; exact ⟨w, ⟨hw, hfar⟩, hEq.symm⟩
        · right
          obtain ⟨hw_cd, hqlo, hqhi, hvle⟩ := hnear (le_of_not_ge hfar)
          refine ⟨w, ⟨torusChordInv w, ⟨hqlo, hqhi, hvle⟩, torusChordMap_torusChordInv hw_cd⟩,
            hEq.symm⟩
    houter_torus_sub := by
      intro ρ' hρ'0 hρ'le z hz h1
      obtain ⟨w, hw, hEq, _, hnear, _, _⟩ := hTorRep_props hρ'0 hρ'le z hz h1
      by_cases hfar : (3 / 8 : ℝ) ^ 2 ≤
          ‖torusThickInvTheta w - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi w - torusBaseE0‖ ^ 2
      · left; exact ⟨w, ⟨hw, hfar⟩, hEq.symm⟩
      · right
        obtain ⟨hw_cd, hqlo, hqhi, hvle⟩ := hnear (le_of_not_ge hfar)
        exact ⟨w, ⟨torusChordInv w, ⟨hqlo, hqhi, hvle⟩, torusChordMap_torusChordInv hw_cd⟩,
          hEq.symm⟩
    hseam_glue := by
      intro ρ' hρ'0 hρ'le p
      set q : Euc 2 := (1 / 4 : ℝ) • tgReflX2D b_q p.1.1.1
      have hqn : ‖q‖ = 1 / 4 := by
        dsimp only [q]; rw [norm_smul, Real.norm_of_nonneg (by norm_num), tgReflX2D_norm,
          mem_sphere_zero_iff_norm.mp p.2, mul_one]
      have hv : ‖p.1.2.1‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2.2
      have hcd := torusChordInv_torusChordMap (w := euc2ProdToEuc4 (q, p.1.2.1))
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hqn]; norm_num)
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith)
      have hz_eq : torusThickMap (swarmNeckSeamParam b_q ⟨p.1.1.1, p.2⟩).1.1.1
          (swarmNeckSeamParam b_q ⟨p.1.1.1, p.2⟩).1.2.1 p.1.2.1 =
          torusChordMap (euc2ProdToEuc4 (q, p.1.2.1)) := by
        unfold torusChordMap; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
      rw [hz_eq]
      have hzn : torusChordMap (euc2ProdToEuc4 (q, p.1.2.1)) ∈ U_neck := by
        refine ⟨hcd.1, ?_, ?_, ?_⟩ <;> rw [hcd.2, euc4ToEuc2Prod_euc2ProdToEuc4]
        · rw [hqn]; norm_num
        · rw [hqn]; norm_num
        · linarith
      rw [hTm_neck hρ'0 hρ'le _ hzn,
        hOut_eq hρ'0 hρ'le _ hzn (by rw [hcd.2, euc4ToEuc2Prod_euc2ProdToEuc4, hqn]; norm_num),
        hcd.2, euc4ToEuc2Prod_euc2ProdToEuc4]
      have hnu : swarmNeckU b_q q = p.1.1.1 := by
        unfold swarmNeckU; rw [hqn]
        dsimp only [q]; rw [smul_smul, map_smul, tgReflX2D_invol]; norm_num
      rw [hnu]
    houter_collar := by
      intro ρ' hρ'0 hρ'le q v hq_lo hq_hi hv
      have hcd := torusChordInv_torusChordMap (w := euc2ProdToEuc4 (q, v))
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith)
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith)
      set z := torusChordMap (euc2ProdToEuc4 (q, v))
      have hzn : z ∈ U_neck := by
        refine ⟨hcd.1, ?_, ?_, ?_⟩ <;> rw [hcd.2, euc4ToEuc2Prod_euc2ProdToEuc4] <;> linarith
      have hval : torusMap ρ' z = F_start (euc2ProdToEuc4 (r • swarmNeckU b_q q, ρ' • v)) := by
        rw [hTm_neck hρ'0 hρ'le z hzn,
          hOut_eq hρ'0 hρ'le z hzn (by rw [hcd.2, euc4ToEuc2Prod_euc2ProdToEuc4]; exact hq_hi),
          hcd.2, euc4ToEuc2Prod_euc2ProdToEuc4]
      refine ⟨?_, hval⟩
      refine hMem_openDom hρ'0 hρ'le (Or.inl (Or.inl hzn)) ?_
      have hV_col : IsOpen (U_neck ∩ {y | ‖(euc4ToEuc2Prod (torusChordInv y)).1‖ < 1 / 4 + 1 / 1024}) :=
        (euc4FstCLM.continuous.norm.comp_continuousOn
          (contDiffOn_torusChordInv.continuousOn.mono (by exact fun _ hy => (by exact hy.1)))).isOpen_inter_preimage
          hUneck_open (isOpen_lt continuous_id continuous_const)
      have hz_col : z ∈ U_neck ∩ {y | ‖(euc4ToEuc2Prod (torusChordInv y)).1‖ < 1 / 4 + 1 / 1024} :=
        ⟨hzn, by change ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 1 / 4 + 1 / 1024
                 rw [hcd.2, euc4ToEuc2Prod_euc2ProdToEuc4]; exact hq_hi⟩
      let sc : Euc4 → Euc4 := fun x =>
        euc2ProdToEuc4 (r • swarmNeckU b_q (euc4ToEuc2Prod (torusChordInv x)).1,
          ρ' • (euc4ToEuc2Prod (torusChordInv x)).2)
      have hsc_z : sc z = euc2ProdToEuc4 (r • swarmNeckU b_q q, ρ' • v) := by
        dsimp only [sc]; rw [hcd.2, euc4ToEuc2Prod_euc2ProdToEuc4]
      have hsc_ball : ∀ y ∈ U_neck ∩ {y | ‖(euc4ToEuc2Prod (torusChordInv y)).1‖ < 1 / 4 + 1 / 1024},
          sc y ∈ Metric.ball (0 : Euc4) r_H := fun y hy => by
        rw [mem_ball_zero_iff]
        set qy := (euc4ToEuc2Prod (torusChordInv y)).1
        set vy := (euc4ToEuc2Prod (torusChordInv y)).2
        have hy2 : ‖qy‖ < 1 / 4 + 1 / 1024 := hy.2
        have hun := norm_swarmNeckU b_q (q := qy) (by linarith [hy.1.2.1]) (by linarith [hy2])
        have hsq := glue_norm_euc2ProdToEuc4_le (r • swarmNeckU b_q qy) (ρ' • vy)
        rw [norm_smul, Real.norm_of_nonneg hr_pos.le, hun, norm_smul, Real.norm_of_nonneg hρ'0.le] at hsq
        nlinarith [hr_rH4, hρ_rH4, hρ'le, hr_pos, hρ'0, hy.1.2.1, hy.1.2.2.2, norm_nonneg vy]
      have hev : chartAt Euc4 (torusMap ρ' z) ∘ torusMap ρ' =ᶠ[𝓝 z]
          chartAt Euc4 (Ψ (H_start (sc z))) ∘ (Ψ ∘ (H_start ∘ sc)) := by
        have htz : torusMap ρ' z = Ψ (H_start (sc z)) := by
          rw [hval, ← hsc_z, (hHs_lift _ (hsc_ball z hz_col)).2]
        rw [htz]
        filter_upwards [hV_col.mem_nhds hz_col] with y hy
        change chartAt Euc4 _ (torusMap ρ' y) = chartAt Euc4 _ (Ψ (H_start (sc y)))
        rw [hTm_neck hρ'0 hρ'le y hy.1, hOut_eq hρ'0 hρ'le y hy.1 hy.2, (hHs_lift _ (hsc_ball y hy)).2]
      rw [hev.fderiv_eq]
      -- `H_start (sc y) = φ_euc (tubeNeck4D 1 L wScale (neckArg ρ' y))` near `z`, use `hφeuc_bij`? No,
      -- even simpler: `sc z` is at `‖r • u‖ ≤ (129/128) r`, `fderiv H_start (sc z)`? Wait: `tubeNeck4D`
      -- on the outer collar `63/64 ≤ ‖u‖ ≤ 129/128` IS `euc2ProdToEuc4 (u, ρ • v)`, so `φ_euc` IS
      -- already proved to have bijective `fderiv` on `U_tube`!
      have hev2 : chartAt Euc4 (Ψ (H_start (sc z))) ∘ (Ψ ∘ (H_start ∘ sc)) =ᶠ[𝓝 z]
          chartAt Euc4 (fNeck ρ' z) ∘ fNeck ρ' := by
        have htz : Ψ (H_start (sc z)) = fNeck ρ' z := by
          rw [(hHs_lift _ (hsc_ball z hz_col)).2, hsc_z, ← hval, hTm_neck hρ'0 hρ'le z hzn]
        rw [htz]
        filter_upwards [hV_col.mem_nhds hz_col] with y hy
        change chartAt Euc4 _ (Ψ (H_start (sc y))) = chartAt Euc4 _ (fNeck ρ' y)
        rw [(hHs_lift _ (hsc_ball y hy)).2, ← hOut_eq hρ'0 hρ'le y hy.1 hy.2]
      rw [hev2.fderiv_eq]
      have hun := norm_swarmNeckU b_q (q := q) (by linarith [hq_lo]) (by linarith [hq_hi])
      have hna_z : neckArg ρ' z = euc2ProdToEuc4 (swarmNeckU b_q q, (ρ' / ρ) • v) := by
        dsimp only [neckArg]; rw [hcd.2, euc4ToEuc2Prod_euc2ProdToEuc4]
      have hvr : ‖(ρ' / ρ) • v‖ ≤ 9 / 8 := by
        rw [norm_smul, Real.norm_of_nonneg (div_pos hρ'0 hρ_pos).le]
        have := (div_le_one hρ_pos).mpr hρ'le; nlinarith [hv, norm_nonneg v]
      have htn_in : tubeNeck4D 1 L wScale (neckArg ρ' z) ∈ U_tube := by
        rw [hna_z]; exact hTube_in _ (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith [hun, hq_hi])
          (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith [hun, hq_lo])
          (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hvr)
      have hbox := hBox_bounds (neckArg ρ' z)
        (by rw [hna_z, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith [hun, hq_hi])
        (by rw [hna_z, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith [hun, hq_lo])
        (by rw [hna_z, euc4ToEuc2Prod_euc2ProdToEuc4]; exact hvr)
      have htn_outer_ev : (fun x : Euc4 => tubeNeck4D 1 L wScale x) =ᶠ[𝓝 (neckArg ρ' z)]
          (fun x : Euc4 => euc2ProdToEuc4 ((euc4ToEuc2Prod x).1, ρ • (euc4ToEuc2Prod x).2)) := by
        have hVo : IsOpen {x : Euc4 | 7 / 8 < ‖(euc4ToEuc2Prod x).1‖} :=
          isOpen_lt continuous_const euc4FstCLM.continuous.norm
        filter_upwards [hVo.mem_nhds (by
          change 7 / 8 < ‖(euc4ToEuc2Prod (neckArg ρ' z)).1‖
          rw [hna_z, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith [hun, hq_hi])]
          with x hx
        have := tubeNeck4D_outer_collar hw_eq_ρ (u := (euc4ToEuc2Prod x).1) (v := (euc4ToEuc2Prod x).2)
          (le_of_lt hx)
        rwa [euc2ProdToEuc4_euc4ToEuc2Prod] at this
      let linOut : Euc4 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp (euc4FstCLM.prod (ρ • euc4SndCLM))
      have hlin_bij : Function.Bijective linOut := by
        have hinj : Function.Injective linOut := by
          intro a b hab
          have hp := congrArg euc4ToEuc2Prod hab
          change euc4ToEuc2Prod (euc2ProdToEuc4 (euc4FstCLM a, ρ • euc4SndCLM a)) =
            euc4ToEuc2Prod (euc2ProdToEuc4 (euc4FstCLM b, ρ • euc4SndCLM b)) at hp
          rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, Prod.mk.injEq] at hp
          have h2 : (euc4ToEuc2Prod a).2 = (euc4ToEuc2Prod b).2 :=
            smul_right_injective (Euc 2) hρ_pos.ne' hp.2
          rw [← euc2ProdToEuc4_euc4ToEuc2Prod a, ← euc2ProdToEuc4_euc4ToEuc2Prod b, Prod.ext hp.1 h2]
        exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
      have htn_bij : Function.Bijective (fderiv ℝ (tubeNeck4D 1 L wScale) (neckArg ρ' z)) := by
        have : fderiv ℝ (tubeNeck4D 1 L wScale) (neckArg ρ' z) = linOut := by
          rw [htn_outer_ev.fderiv_eq]; exact linOut.fderiv
        rw [this]; exact hlin_bij
      have hna_cd : ContDiffAt ℝ ∞ (neckArg ρ') z :=
        euc2ProdToEuc4CLM.contDiff.contDiffAt.comp z
          (((contDiffAt_swarmNeckU b_q (show (euc4ToEuc2Prod (torusChordInv z)).1 ≠ 0 from
              norm_pos_iff.mp (by linarith [hzn.2.1]))).comp z
            (euc4FstCLM.contDiff.contDiffAt.comp z
              (contDiffOn_torusChordInv.contDiffAt (isOpen_torusChordOpenDom.mem_nhds hzn.1)))).prodMk
            ((contDiff_id.const_smul (ρ' / ρ)).contDiffAt.comp z
              (euc4SndCLM.contDiff.contDiffAt.comp z
                (contDiffOn_torusChordInv.contDiffAt (isOpen_torusChordOpenDom.mem_nhds hzn.1)))))
      have htn_cd : ContDiffAt ℝ ∞ (tubeNeck4D 1 L wScale) (neckArg ρ' z) :=
        (tubeNeck4D_contDiffOn 1 L wScale).contDiffAt
          ((isOpen_ne.preimage euc4FstCLM.continuous).mem_nhds
            (show (euc4ToEuc2Prod (neckArg ρ' z)).1 ≠ 0 from
              norm_pos_iff.mp (by rw [hna_z, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith [hun, hq_hi])))
      have hφ_cd_at := hφeuc_cd.contDiffAt (hUtube_open.mem_nhds htn_in)
      have hcomp_bij : Function.Bijective
          (fderiv ℝ (fun x => φ_euc (tubeNeck4D 1 L wScale (neckArg ρ' x))) z) := by
        rw [show (fun x => φ_euc (tubeNeck4D 1 L wScale (neckArg ρ' x))) =
            φ_euc ∘ (tubeNeck4D 1 L wScale ∘ neckArg ρ') from rfl,
          fderiv_comp z (hφ_cd_at.differentiableAt (by simp))
            ((htn_cd.comp z hna_cd).differentiableAt (by simp)),
          fderiv_comp z (htn_cd.differentiableAt (by simp)) (hna_cd.differentiableAt (by simp))]
        exact (hφeuc_bij _ htn_in).comp (htn_bij.comp (hna_bij hρ'0 z hzn))
      exact comp_bij_fderiv_mfld hUΨ_open hΨ_cd hΨ_bij
        (hφ_cd_at.comp z (htn_cd.comp z hna_cd))
        (hbox_sub ⟨hbox.2.1, hbox.2.2.1, hbox.2.2.2⟩) hcomp_bij
    hstart_local_disj := by
      intro ρ' hρ'0 hρ'le z hz ⟨hcd, hq_gt, hq_le⟩ u_s w_s hus1 hus2 hws hEq
      rcases hz with ⟨⟨⟨θ, φ⟩, v⟩, _, rfl⟩
      have hv : ‖v.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
      obtain ⟨_, _, k3, _⟩ := torusThickInv_leftInverse_open
        (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2)
        (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 0).trans hv).trans_lt (by norm_num))
        (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 1).trans hv).trans_lt (by norm_num))
      set p := torusThickMap θ.1 φ.1 v.1
      have hve : (euc4ToEuc2Prod (torusChordInv p)).2 = v.1 := by
        unfold torusChordInv; rw [euc4ToEuc2Prod_euc2ProdToEuc4, k3]
      have hpn : p ∈ U_neck := ⟨hcd, by linarith, by linarith, by rw [hve]; linarith⟩
      rw [hTm_neck hρ'0 hρ'le p hpn] at hEq
      set u := swarmNeckU b_q (euc4ToEuc2Prod (torusChordInv p)).1
      have hun := norm_swarmNeckU b_q (q := (euc4ToEuc2Prod (torusChordInv p)).1)
        (by linarith [hq_gt]) (by linarith [hq_le])
      set w := (ρ' / ρ) • v.1
      have hwn : ‖w‖ ≤ 1 := by
        dsimp only [w]; rw [norm_smul, Real.norm_of_nonneg (div_pos hρ'0 hρ_pos).le]
        have hrat := (div_le_one hρ_pos).mpr hρ'le
        nlinarith [hrat, div_pos hρ'0 hρ_pos, norm_nonneg v.1, hv]
      have hbox := hBox_bounds (euc2ProdToEuc4 (u, w))
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith [hun, hq_le])
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith [hun, hq_gt])
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith)
      have hmb_s : euc2ProdToEuc4 (u_s, w_s) ∈ Metric.ball (0 : Euc4) r_H := by
        rw [mem_ball_zero_iff]
        have hsq := glue_norm_euc2ProdToEuc4_le u_s w_s
        linarith [hus2, hws, hρ'le, hρ_rH4]
      dsimp only [fNeck, neckArg] at hEq
      rw [hve, ← (hHs_lift _ hmb_s).2] at hEq
      have hEuc := hΨ_inj (hbox_sub ⟨hbox.2.1, hbox.2.2.1, hbox.2.2.2⟩) (hHs_lift _ hmb_s).1 hEq
      exact hStart_disj u w u_s w_s (by linarith [hun, hq_le]) (by linarith [hun, hq_gt]) hwn
        hus1 hus2 (hws.trans hρ'le) hEuc
    hbasisA_eq := by
      intro ρ' _ _ p
      obtain ⟨hdom, hgt⟩ := torusBasisA_dist_sq_gt_half p
      have hfull : torusBasisAMap p ∈ swarmFullThickTorus4D := by
        unfold torusBasisAMap
        refine ⟨_, _, _, mem_sphere_zero_iff_norm.mp p.2, ?_, ?_, rfl⟩
        · rw [norm_rotAngle2D]; unfold torusAntiE0; simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
        · rw [norm_rotAngle2D, norm_torusBaseE0]
      exact hTm_ext (torusBasisAMap p) ⟨⟨hdom, hT_dom sgnV1 hfull⟩,
        by change (7 / 16 : ℝ) ^ 2 < _; linarith⟩
    hbasisB_eq := by
      intro ρ' _ _ p
      obtain ⟨hdom, hgt⟩ := torusBasisB_dist_sq_gt_half p
      have hfull : torusBasisBMap p ∈ swarmFullThickTorus4D := by
        unfold torusBasisBMap
        refine ⟨_, _, _, ?_, mem_sphere_zero_iff_norm.mp p.2, ?_, rfl⟩
        · rw [norm_rotAngle2D]; unfold torusAntiE0; simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
        · rw [norm_rotAngle2D]; unfold torusAntiE0; simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      exact hTm_ext (torusBasisBMap p) ⟨⟨hdom, hT_dom sgnV1 hfull⟩,
        by change (7 / 16 : ℝ) ^ 2 < _; linarith⟩
  }, hr_smax.trans (min_le_left _ _), hρ_le_in.trans (min_le_left _ _)⟩

/-- Specialization of `hT_flip` to `swarmLiftParTorus Qv hLift l`. -/
lemma swarmLiftParTorus_flip_eq
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (l : Qv.Q.S.κ) (sgnV1 : Bool) {α ρ_par : ℝ}
    (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ_par) (hρ : ρ_par ≤ 1 / 32)
    {θ φ w : Euc 2} (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hw : ‖w‖ ≤ 1) :
    (swarmLiftParTorus Qv hLift l false hα hρ0 hρ).torusMap
        (torusThickMap θ φ (tgReflY2D (!sgnV1) w)) =
      (swarmLiftParTorus Qv hLift l sgnV1 hα hρ0 hρ).torusMap
        (torusThickMap θ φ w) := by
  change (Qv.Q.cornerChart l).chart.scaledEmbed (swarmParTorusMap false α ρ_par _) =
    (Qv.Q.cornerChart l).chart.scaledEmbed (swarmParTorusMap sgnV1 α ρ_par _)
  rw [swarmParTorusMap_flip_eq sgnV1 α ρ_par hθ hφ hw]

end GluedNeckChart



end SwarmV5

end Poincare4DModern.Core
