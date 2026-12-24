/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.SmoothGropeSurgeryAndKirby13_2

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Path Alpha `V3B` Source-Local Regular Map Replacement & Radial Inner Thinning (`SwFPatch_01A1`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwFPatch_01A1_LocalCapReplace4D`)

Compact (`<25 KB`) pure-`SmoothGropeSurgeryAndKirby13_2` foundation for `SwFPatch_01`:
1. **`swFPatch_locally_inj_of_bijective_fderiv`**: local injectivity of any `C^∞` map `Euc4 → M`
   with bijective Fréchet derivative.
2. **`swFPatch_cap_local_replace_map`** (`_in`, `_out`): source-local replacement of
   `C : SmoothCap4D b` inside a single interior ball `ball u₀ δ₂ ⊂ OpenD2` by ANY smooth regular
   local map `G_loc : Euc4 → M` agreeing with `C.disc.extMap` on `δ₁ < ‖u - u₀‖ < δ₂` and
   avoiding `K ∪ Set.range b.map` (100% self-hit safe).
3. **`swFPatch_cap_radial_thin_inner`**: radial normal-bundle thinning fixing `{R_fix ≤ ‖u‖}` and
   preserving `C.disc.core` verbatim while clearing any closed set `Z` disjoint from
   `C.disc.core '' closedBall 0 R_in`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section SourceLocalReplace

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Local injectivity of any `C^∞` map `f : Euc4 → M` at a point `z₀` where its chart derivative
is bijective (via `HasStrictFDerivAt.toOpenPartialHomeomorph`). -/
lemma swFPatch_locally_inj_of_bijective_fderiv
    {f : Euc4 → M} {U : Set Euc4} (hU : IsOpen U) {z₀ : Euc4} (hz₀ : z₀ ∈ U)
    (hf_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ f U)
    (hf_bij : Function.Bijective (fderiv ℝ (chartAt Euc4 (f z₀) ∘ f) z₀)) :
    ∃ V ∈ 𝓝 z₀, Set.InjOn f V := by
  let c := chartAt Euc4 (f z₀)
  have hcd : ContDiffAt ℝ ∞ (c ∘ f) z₀ :=
    contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (c.open_source.mem_nhds (mem_chart_source Euc4 _))).comp z₀
        (hf_cd.contMDiffAt (hU.mem_nhds hz₀)))
  let L : Euc4 ≃L[ℝ] Euc4 :=
    (LinearEquiv.ofBijective (fderiv ℝ (c ∘ f) z₀).toLinearMap hf_bij).toContinuousLinearEquiv
  have hstrict : HasStrictFDerivAt (c ∘ f) (L : Euc4 →L[ℝ] Euc4) z₀ := by
    have hL : (L : Euc4 →L[ℝ] Euc4) = fderiv ℝ (c ∘ f) z₀ := by ext v; rfl
    rw [hL]; exact hcd.hasStrictFDerivAt_fderiv (by simp)
  let ph := hstrict.toOpenPartialHomeomorph (c ∘ f)
  refine ⟨ph.source, ph.open_source.mem_nhds (hstrict.mem_toOpenPartialHomeomorph_source),
    fun x hx y hy hEq => ?_⟩
  exact ph.injOn hx hy (congrArg c hEq)

/-- **Source-Local General Regular Map Replacement (`swFPatch_cap_local_replace_map`)**:
Replaces `C : SmoothCap4D b` strictly inside `ball u₀ δ₂ ⊂ OpenD2` by ANY `C^∞` regular local map
`G_loc : Euc4 → M` agreeing with `C.disc.extMap` on the transition annulus `δ₁ < ‖u - u₀‖ < δ₂`
and avoiding `K ∪ Set.range b.map` on `ball u₀ δ₂ × ClosedD2`. Works verbatim on self-hits! -/
def swFPatch_cap_local_replace_map
    {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) {u₀ : Euc 2} {δ₁ δ₂ : ℝ}
    (hδ₁₂ : δ₁ < δ₂) (hBall_open : Metric.closedBall u₀ δ₂ ⊆ OpenD2)
    (G_loc : Euc4 → M)
    (hG_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G_loc
      {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ Metric.ball u₀ δ₂})
    (hG_bij : ∀ p : StandardHandle, (p.1 : Euc 2) ∈ Metric.ball u₀ δ₂ →
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 (G_loc (handleToEuc4 p)) ∘ G_loc) (handleToEuc4 p)))
    (hG_ann : ∀ z : Euc4, δ₁ < ‖(euc4ToEuc2Prod z).1 - u₀‖ →
      ‖(euc4ToEuc2Prod z).1 - u₀‖ < δ₂ → G_loc z = C.disc.extMap z)
    (hG_K : ∀ p : StandardHandle, (p.1 : Euc 2) ∈ Metric.ball u₀ δ₂ →
      G_loc (handleToEuc4 p) ∉ K)
    (hG_bdy : ∀ p : StandardHandle, (p.1 : Euc 2) ∈ Metric.ball u₀ δ₂ →
      G_loc (handleToEuc4 p) ∉ Set.range b.map) :
    SmoothCap4D b := by
  classical
  let fExt : Euc4 → M := fun z =>
    if (euc4ToEuc2Prod z).1 ∈ Metric.ball u₀ δ₂ then G_loc z else C.disc.extMap z
  let U_in : Set Euc4 := {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ Metric.ball u₀ δ₂}
  let U_out : Set Euc4 := {z : Euc4 | δ₁ < ‖(euc4ToEuc2Prod z).1 - u₀‖}
  have hUin_open : IsOpen U_in := Metric.isOpen_ball.preimage euc4FstCLM.continuous
  have hUout_open : IsOpen U_out :=
    isOpen_lt continuous_const (euc4FstCLM.continuous.sub continuous_const).norm
  have hfExt_in : ∀ z ∈ U_in, fExt z = G_loc z := fun z hz => by
    dsimp only [fExt]; simp only [show (euc4ToEuc2Prod z).1 ∈ Metric.ball u₀ δ₂ from hz, ↓reduceIte]
  have hfExt_out : ∀ z ∈ U_out, fExt z = C.disc.extMap z := fun z hz => by
    dsimp only [fExt]; split_ifs with hb
    · exact hG_ann z hz (by simpa [Metric.mem_ball, dist_eq_norm] using hb)
    · rfl
  have hfExt_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ fExt := fun z => by
    by_cases hz : z ∈ U_in
    · have hev : fExt =ᶠ[𝓝 z] G_loc := Filter.eventually_of_mem (hUin_open.mem_nhds hz) hfExt_in
      exact (hG_cd.contMDiffAt (hUin_open.mem_nhds hz)).congr_of_eventuallyEq hev
    · have hz_out : z ∈ U_out :=
        lt_of_lt_of_le hδ₁₂ (not_lt.mp fun h => hz (by simpa [U_in, Metric.mem_ball, dist_eq_norm] using h))
      have hev : fExt =ᶠ[𝓝 z] C.disc.extMap :=
        Filter.eventually_of_mem (hUout_open.mem_nhds hz_out) hfExt_out
      exact C.disc.contMDiff_extMap.contMDiffAt.congr_of_eventuallyEq hev
  have hBall_not_bdy (p : attachingRegion) : (p.1.1 : Euc 2) ∉ Metric.ball u₀ δ₂ := fun hb => by
    have hlt := mem_ball_zero_iff.mp (hBall_open (Metric.ball_subset_closedBall hb))
    rw [mem_sphere_zero_iff_norm.mp p.2] at hlt
    exact lt_irrefl _ hlt
  have hbij : ∀ p : StandardHandle,
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 (fExt (handleToEuc4 p)) ∘ fExt) (handleToEuc4 p)) := fun p => by
    by_cases hp : (p.1 : Euc 2) ∈ Metric.ball u₀ δ₂
    · have hz : handleToEuc4 p ∈ U_in := by
        simpa [U_in, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hp
      have hev : (chartAt Euc4 (fExt (handleToEuc4 p)) ∘ fExt) =ᶠ[𝓝 (handleToEuc4 p)]
          (chartAt Euc4 (G_loc (handleToEuc4 p)) ∘ G_loc) :=
        Filter.eventually_of_mem (hUin_open.mem_nhds hz) fun w hw => by
          simp only [Function.comp, hfExt_in w hw, hfExt_in _ hz]
      rw [hev.fderiv_eq]; exact hG_bij p hp
    · have hz_out : handleToEuc4 p ∈ U_out := by
        have hge : δ₂ ≤ ‖(p.1 : Euc 2) - u₀‖ := by
          simpa [Metric.mem_ball, dist_eq_norm] using hp
        simpa [U_out, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using lt_of_lt_of_le hδ₁₂ hge
      have hev : (chartAt Euc4 (fExt (handleToEuc4 p)) ∘ fExt) =ᶠ[𝓝 (handleToEuc4 p)]
          (chartAt Euc4 (C.disc.extMap (handleToEuc4 p)) ∘ C.disc.extMap) :=
        Filter.eventually_of_mem (hUout_open.mem_nhds hz_out) fun w hw => by
          simp only [Function.comp, hfExt_out w hw, hfExt_out _ hz_out]
      rw [hev.fderiv_eq]; exact C.bij_fderiv p
  let fFram : C(StandardHandle, M) :=
    ⟨fun p => fExt (handleToEuc4 p), hfExt_cd.continuous.comp isEmbedding_handleToEuc4.continuous⟩
  exact
    { disc :=
        { framing := fFram
          agrees_boundary := fun p => by
            change fExt (handleToEuc4 p.1) = b.map p
            dsimp only [fExt]
            rw [C.disc.extMap_eq p.1, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
            simp only [hBall_not_bdy p, ↓reduceIte]
            exact C.disc.agrees_boundary p
          disjoint_K := by
            rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hK
            change fExt (handleToEuc4 p) ∈ K at hK
            dsimp only [fExt] at hK
            rw [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at hK
            split_ifs at hK with hb
            · exact hG_K p hb hK
            · change C.disc.extMap (handleToEuc4 p) ∈ K at hK
              rw [C.disc.extMap_eq p] at hK
              exact Set.disjoint_left.mp C.disc.disjoint_K ⟨p, rfl⟩ hK
          locally_injective := fun p => by
            obtain ⟨V, hVp, hVinj⟩ := swFPatch_locally_inj_of_bijective_fderiv isOpen_univ
              (Set.mem_univ (handleToEuc4 p)) hfExt_cd.contMDiffOn (hbij p)
            refine ⟨handleToEuc4 ⁻¹' V, isEmbedding_handleToEuc4.continuous.continuousAt.preimage_mem_nhds hVp,
              fun x hx y hy hEq => isEmbedding_handleToEuc4.injective (hVinj hx hy hEq)⟩
          extMap := fExt
          contMDiff_extMap := hfExt_cd
          extMap_eq := fun _ => rfl }
      bij_fderiv := hbij
      open_disj_bdy := by
        rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hb
        change fExt (handleToEuc4 p) ∈ Set.range b.map at hb
        dsimp only [fExt] at hb
        rw [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at hb
        split_ifs at hb with hball
        · exact hG_bdy p hball hb
        · change C.disc.extMap (handleToEuc4 p) ∈ Set.range b.map at hb
          rw [C.disc.extMap_eq p] at hb
          exact Set.disjoint_left.mp C.open_disj_bdy ⟨p, hp, rfl⟩ hb }

lemma swFPatch_cap_local_replace_map_in
    {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) {u₀ : Euc 2} {δ₁ δ₂ : ℝ}
    (hδ₁₂ : δ₁ < δ₂) (hBall_open : Metric.closedBall u₀ δ₂ ⊆ OpenD2)
    (G_loc : Euc4 → M)
    (hG_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G_loc
      {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ Metric.ball u₀ δ₂})
    (hG_bij : ∀ p : StandardHandle, (p.1 : Euc 2) ∈ Metric.ball u₀ δ₂ →
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 (G_loc (handleToEuc4 p)) ∘ G_loc) (handleToEuc4 p)))
    (hG_ann : ∀ z : Euc4, δ₁ < ‖(euc4ToEuc2Prod z).1 - u₀‖ →
      ‖(euc4ToEuc2Prod z).1 - u₀‖ < δ₂ → G_loc z = C.disc.extMap z)
    (hG_K : ∀ p : StandardHandle, (p.1 : Euc 2) ∈ Metric.ball u₀ δ₂ → G_loc (handleToEuc4 p) ∉ K)
    (hG_bdy : ∀ p : StandardHandle, (p.1 : Euc 2) ∈ Metric.ball u₀ δ₂ →
      G_loc (handleToEuc4 p) ∉ Set.range b.map)
    {z : Euc4} (hz : (euc4ToEuc2Prod z).1 ∈ Metric.ball u₀ δ₂) :
    (swFPatch_cap_local_replace_map C hδ₁₂ hBall_open G_loc hG_cd hG_bij hG_ann hG_K hG_bdy).disc.extMap z =
      G_loc z := by
  change (if (euc4ToEuc2Prod z).1 ∈ Metric.ball u₀ δ₂ then G_loc z else C.disc.extMap z) = G_loc z
  simp only [hz, ↓reduceIte]

lemma swFPatch_cap_local_replace_map_out
    {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) {u₀ : Euc 2} {δ₁ δ₂ : ℝ}
    (hδ₁₂ : δ₁ < δ₂) (hBall_open : Metric.closedBall u₀ δ₂ ⊆ OpenD2)
    (G_loc : Euc4 → M)
    (hG_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G_loc
      {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ Metric.ball u₀ δ₂})
    (hG_bij : ∀ p : StandardHandle, (p.1 : Euc 2) ∈ Metric.ball u₀ δ₂ →
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 (G_loc (handleToEuc4 p)) ∘ G_loc) (handleToEuc4 p)))
    (hG_ann : ∀ z : Euc4, δ₁ < ‖(euc4ToEuc2Prod z).1 - u₀‖ →
      ‖(euc4ToEuc2Prod z).1 - u₀‖ < δ₂ → G_loc z = C.disc.extMap z)
    (hG_K : ∀ p : StandardHandle, (p.1 : Euc 2) ∈ Metric.ball u₀ δ₂ → G_loc (handleToEuc4 p) ∉ K)
    (hG_bdy : ∀ p : StandardHandle, (p.1 : Euc 2) ∈ Metric.ball u₀ δ₂ →
      G_loc (handleToEuc4 p) ∉ Set.range b.map)
    {z : Euc4} (hz : (euc4ToEuc2Prod z).1 ∉ Metric.ball u₀ δ₂) :
    (swFPatch_cap_local_replace_map C hδ₁₂ hBall_open G_loc hG_cd hG_bij hG_ann hG_K hG_bdy).disc.extMap z =
      C.disc.extMap z := by
  change (if (euc4ToEuc2Prod z).1 ∈ Metric.ball u₀ δ₂ then G_loc z else C.disc.extMap z) = C.disc.extMap z
  simp only [hz, ↓reduceIte]

/-- Smooth radial normal-scaling diffeomorphism `(u, v) ↦ (u, ρ(‖u‖) • v)` on `Euc4`, with
`ρ(u) = ε` on `‖u‖ ≤ R_in` and `ρ(u) = 1` on `‖u‖ ≥ R_fix`. -/
def swFPatchRadScale (ε R_in R_fix : ℝ) (z : Euc4) : Euc4 :=
  let u := euc4FstCLM z
  let v := euc4SndCLM z
  let ρ := ε + (1 - ε) * Real.smoothTransition ((‖u‖ ^ 2 - R_in ^ 2) / (R_fix ^ 2 - R_in ^ 2))
  euc2ProdToEuc4 (u, ρ • v)

private lemma swFPatch_contDiff_euc2_norm_sq : ContDiff ℝ ∞ (fun u : Euc 2 => ‖u‖ ^ 2) := by
  have hEq : (fun u : Euc 2 => ‖u‖ ^ 2) = fun u => u 0 ^ 2 + u 1 ^ 2 := by
    funext u; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  rw [hEq]
  exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)

lemma swFPatchRadScale_contDiff (ε R_in R_fix : ℝ) : ContDiff ℝ ∞ (swFPatchRadScale ε R_in R_fix) := by
  unfold swFPatchRadScale
  have hρ : ContDiff ℝ ∞ (fun z : Euc4 =>
      ε + (1 - ε) * Real.smoothTransition
        ((‖euc4FstCLM z‖ ^ 2 - R_in ^ 2) / (R_fix ^ 2 - R_in ^ 2))) :=
    contDiff_const.add (contDiff_const.mul
      (Real.smoothTransition.contDiff.comp
        (((swFPatch_contDiff_euc2_norm_sq.comp euc4FstCLM.contDiff).sub contDiff_const).div_const _)))
  exact euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk (hρ.smul euc4SndCLM.contDiff))

lemma swFPatchRadScale_bijective_fderiv {ε R_in R_fix : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (z : Euc4) :
    Function.Bijective (fderiv ℝ (swFPatchRadScale ε R_in R_fix) z) := by
  let ρ : Euc 2 → ℝ := fun u =>
    ε + (1 - ε) * Real.smoothTransition ((‖u‖ ^ 2 - R_in ^ 2) / (R_fix ^ 2 - R_in ^ 2))
  have hρ_cd : ContDiff ℝ ∞ ρ :=
    contDiff_const.add (contDiff_const.mul
      (Real.smoothTransition.contDiff.comp
        ((swFPatch_contDiff_euc2_norm_sq.sub contDiff_const).div_const _)))
  have hρ_pos : ∀ u : Euc 2, 0 < ρ u := fun u => by
    have h0 := Real.smoothTransition.nonneg ((‖u‖ ^ 2 - R_in ^ 2) / (R_fix ^ 2 - R_in ^ 2))
    dsimp only [ρ]; nlinarith
  let invF : Euc4 → Euc4 := fun w =>
    euc2ProdToEuc4 (euc4FstCLM w, (ρ (euc4FstCLM w))⁻¹ • euc4SndCLM w)
  have hinv_cd : ContDiff ℝ ∞ invF :=
    euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk
      (((hρ_cd.comp euc4FstCLM.contDiff).inv fun w => (hρ_pos _).ne').smul euc4SndCLM.contDiff))
  have hleft : ∀ x : Euc4, invF (swFPatchRadScale ε R_in R_fix x) = x := fun x => by
    have hfst : euc4FstCLM (swFPatchRadScale ε R_in R_fix x) = euc4FstCLM x := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hsnd : euc4SndCLM (swFPatchRadScale ε R_in R_fix x) = ρ (euc4FstCLM x) • euc4SndCLM x := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    dsimp only [invF]
    rw [hfst, hsnd, smul_smul, inv_mul_cancel₀ (hρ_pos _).ne', one_smul]
    exact euc2ProdToEuc4_euc4ToEuc2Prod x
  have hcomp : (fderiv ℝ invF (swFPatchRadScale ε R_in R_fix z)).comp
      (fderiv ℝ (swFPatchRadScale ε R_in R_fix) z) = ContinuousLinearMap.id ℝ Euc4 := by
    rw [← fderiv_comp z (hinv_cd.differentiable (by simp) _)
      ((swFPatchRadScale_contDiff ε R_in R_fix).differentiable (by simp) z)]
    have hEq : invF ∘ swFPatchRadScale ε R_in R_fix = id := funext hleft
    rw [hEq, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ (swFPatchRadScale ε R_in R_fix) z) := fun a b hab => by
    have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hcomp
    have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hcomp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
    rw [hab] at ha; exact ha.symm.trans hb
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- **Radial Inner Normal-Bundle Thinning (`swFPatch_cap_radial_thin_inner`)**:
Thins the normal bundle of `C : SmoothCap4D b` inside `ball 0 R_fix` (`0 < R_in < R_fix < 1`),
preserving `C.disc.core` verbatim and fixing `{R_fix ≤ ‖u‖}` identically, so that ALL of
`closedBall 0 R_in × ClosedD2` avoids any closed obstacle `Z` disjoint from `C.disc.core '' closedBall 0 R_in`. -/
theorem swFPatch_cap_radial_thin_inner
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    {R_in R_fix : ℝ} (hRin0 : 0 < R_in) (hR : R_in < R_fix) (hRfix1 : R_fix < 1)
    {Z : Set M} (hZ_cl : IsClosed Z)
    (hCore_clear : ∀ u : ClosedD2, ‖(u : Euc 2)‖ ≤ R_in → C.disc.core u ∉ Z) :
    ∃ (ε : ℝ) (C' : SmoothCap4D b),
      0 < ε ∧ ε ≤ 1 ∧
      (∀ z : Euc4, C'.disc.extMap z = C.disc.extMap (swFPatchRadScale ε R_in R_fix z)) ∧
      (∀ u : ClosedD2, C'.disc.core u = C.disc.core u) ∧
      (∀ p : StandardHandle, R_fix ≤ ‖(p.1 : Euc 2)‖ → C'.disc.framing p = C.disc.framing p) ∧
      (∀ u : Euc 2, ‖u‖ ≤ R_in → ∀ v : ClosedD2,
        C'.disc.extMap (euc2ProdToEuc4 (u, v.1)) ∉ Z) := by
  let K_in : Set Euc4 := (fun u : Euc 2 => euc2ProdToEuc4 (u, 0)) '' Metric.closedBall (0 : Euc 2) R_in
  have hK_cpt : IsCompact K_in :=
    (isCompact_closedBall (0 : Euc 2) R_in).image
      (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const))
  have hU_open : IsOpen (C.disc.extMap ⁻¹' Zᶜ) :=
    hZ_cl.isOpen_compl.preimage C.disc.contMDiff_extMap.continuous
  have hK_sub : K_in ⊆ C.disc.extMap ⁻¹' Zᶜ := by
    rintro _ ⟨u, hu, rfl⟩
    have hu1 : ‖u‖ ≤ 1 := (mem_closedBall_zero_iff.mp hu).trans (hR.trans hRfix1).le
    let uD : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr hu1⟩
    change C.disc.extMap (handleToEuc4 (uD, ⟨0, mem_closedBall_self zero_le_one⟩)) ∉ Z
    rw [C.disc.extMap_eq]
    exact hCore_clear uD (mem_closedBall_zero_iff.mp hu)
  obtain ⟨δ, hδ0, hδ_sub⟩ := hK_cpt.exists_thickening_subset_open hU_open hK_sub
  let ε : ℝ := min 1 (δ / 2)
  have hε0 : 0 < ε := lt_min zero_lt_one (half_pos hδ0)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hε_lt : ε < δ := (min_le_right _ _).trans_lt (half_lt_self hδ0)
  let ρ : Euc 2 → ℝ := fun u =>
    ε + (1 - ε) * Real.smoothTransition ((‖u‖ ^ 2 - R_in ^ 2) / (R_fix ^ 2 - R_in ^ 2))
  have hρ_bounds : ∀ u : Euc 2, 0 ≤ ρ u ∧ ρ u ≤ 1 := fun u => by
    have h0 := Real.smoothTransition.nonneg ((‖u‖ ^ 2 - R_in ^ 2) / (R_fix ^ 2 - R_in ^ 2))
    have h1 := Real.smoothTransition.le_one ((‖u‖ ^ 2 - R_in ^ 2) / (R_fix ^ 2 - R_in ^ 2))
    dsimp only [ρ]; exact ⟨by nlinarith, by nlinarith⟩
  have hρ_in : ∀ u : Euc 2, ‖u‖ ≤ R_in → ρ u = ε := fun u hu => by
    have hden : 0 < R_fix ^ 2 - R_in ^ 2 := by nlinarith
    have hle : (‖u‖ ^ 2 - R_in ^ 2) / (R_fix ^ 2 - R_in ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg u]) hden.le
    dsimp only [ρ]; rw [Real.smoothTransition.zero_of_nonpos hle, mul_zero, add_zero]
  have hρ_fix : ∀ u : Euc 2, R_fix ≤ ‖u‖ → ρ u = 1 := fun u hu => by
    have hden : 0 < R_fix ^ 2 - R_in ^ 2 := by nlinarith
    have hge : 1 ≤ (‖u‖ ^ 2 - R_in ^ 2) / (R_fix ^ 2 - R_in ^ 2) :=
      (one_le_div hden).mpr (by nlinarith [norm_nonneg u])
    dsimp only [ρ]; rw [Real.smoothTransition.one_of_one_le hge]; ring
  let S := swFPatchRadScale ε R_in R_fix
  let fExt : Euc4 → M := C.disc.extMap ∘ S
  have hfExt_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ fExt :=
    C.disc.contMDiff_extMap.comp (swFPatchRadScale_contDiff ε R_in R_fix).contMDiff
  have hSp_handle (p : StandardHandle) :
      ∃ q : StandardHandle, q.1 = p.1 ∧ S (handleToEuc4 p) = handleToEuc4 q := by
    let q : StandardHandle :=
      (p.1, ⟨ρ p.1.1 • p.2.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hρ_bounds p.1.1).1]
        nlinarith [(hρ_bounds p.1.1).2, mem_closedBall_zero_iff.mp p.2.2, norm_nonneg p.2.1]⟩)
    refine ⟨q, rfl, ?_⟩
    simp [S, swFPatchRadScale, ρ, handleToEuc4, q, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hbij : ∀ p : StandardHandle,
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 (fExt (handleToEuc4 p)) ∘ fExt) (handleToEuc4 p)) := fun p => by
    obtain ⟨q, _, hSq⟩ := hSp_handle p
    have hD1 : DifferentiableAt ℝ (chartAt Euc4 (C.disc.extMap (S (handleToEuc4 p))) ∘ C.disc.extMap)
        (S (handleToEuc4 p)) :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
          C.disc.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
    have hD2 : DifferentiableAt ℝ S (handleToEuc4 p) :=
      (swFPatchRadScale_contDiff ε R_in R_fix).differentiable (by simp) _
    change Function.Bijective
      (fderiv ℝ ((chartAt Euc4 (C.disc.extMap (S (handleToEuc4 p))) ∘ C.disc.extMap) ∘ S) (handleToEuc4 p))
    rw [fderiv_comp (handleToEuc4 p) hD1 hD2]
    exact (hSq ▸ C.bij_fderiv q).comp (swFPatchRadScale_bijective_fderiv hε0 hε1 (handleToEuc4 p))
  let C' : SmoothCap4D b :=
    { disc :=
        { framing := ⟨fun p => fExt (handleToEuc4 p),
            hfExt_cd.continuous.comp isEmbedding_handleToEuc4.continuous⟩
          agrees_boundary := fun p => by
            have h1 : R_fix ≤ ‖(p.1.1 : Euc 2)‖ := by rw [mem_sphere_zero_iff_norm.mp p.2]; linarith
            change C.disc.extMap (S (handleToEuc4 p.1)) = b.map p
            have hS1 : S (handleToEuc4 p.1) = handleToEuc4 p.1 := by
              simp [S, swFPatchRadScale, handleToEuc4, euc4FstCLM, euc4SndCLM,
                euc4ToEuc2Prod_euc2ProdToEuc4, show ε + (1 - ε) * Real.smoothTransition
                  ((‖(p.1.1 : Euc 2)‖ ^ 2 - R_in ^ 2) / (R_fix ^ 2 - R_in ^ 2)) = 1 from hρ_fix _ h1]
            rw [hS1, C.disc.extMap_eq, C.disc.agrees_boundary]
          disjoint_K := by
            rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hK
            obtain ⟨q, _, hSq⟩ := hSp_handle p
            change C.disc.extMap (S (handleToEuc4 p)) ∈ K at hK
            rw [hSq, C.disc.extMap_eq] at hK
            exact Set.disjoint_left.mp C.disc.disjoint_K ⟨q, rfl⟩ hK
          locally_injective := fun p => by
            obtain ⟨V, hVp, hVinj⟩ := swFPatch_locally_inj_of_bijective_fderiv isOpen_univ
              (Set.mem_univ (handleToEuc4 p)) hfExt_cd.contMDiffOn (hbij p)
            refine ⟨handleToEuc4 ⁻¹' V, isEmbedding_handleToEuc4.continuous.continuousAt.preimage_mem_nhds hVp,
              fun x hx y hy hEq => isEmbedding_handleToEuc4.injective (hVinj hx hy hEq)⟩
          extMap := fExt
          contMDiff_extMap := hfExt_cd
          extMap_eq := fun _ => rfl }
      bij_fderiv := hbij
      open_disj_bdy := by
        rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hb
        obtain ⟨q, hq1, hSq⟩ := hSp_handle p
        change C.disc.extMap (S (handleToEuc4 p)) ∈ Set.range b.map at hb
        rw [hSq, C.disc.extMap_eq] at hb
        exact Set.disjoint_left.mp C.open_disj_bdy
          ⟨q, by change (q.1 : Euc 2) ∈ OpenD2; rw [hq1]; exact hp, rfl⟩ hb }
  refine ⟨ε, C', hε0, hε1, fun _ => rfl, ?_, ?_, ?_⟩
  · intro u
    change C.disc.extMap (S (handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩))) =
      C.disc.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hS0 : S (handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩)) =
        handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩) := by
      simp [S, swFPatchRadScale, handleToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hS0, C.disc.extMap_eq]
  · intro p hp
    change C.disc.extMap (S (handleToEuc4 p)) = C.disc.framing p
    have hS1 : S (handleToEuc4 p) = handleToEuc4 p := by
      simp [S, swFPatchRadScale, handleToEuc4, euc4FstCLM, euc4SndCLM,
        euc4ToEuc2Prod_euc2ProdToEuc4, show ε + (1 - ε) * Real.smoothTransition
          ((‖(p.1 : Euc 2)‖ ^ 2 - R_in ^ 2) / (R_fix ^ 2 - R_in ^ 2)) = 1 from hρ_fix _ hp]
    rw [hS1, C.disc.extMap_eq]
  · intro u hu v
    change C.disc.extMap (S (euc2ProdToEuc4 (u, v.1))) ∉ Z
    have hSu : S (euc2ProdToEuc4 (u, v.1)) = euc2ProdToEuc4 (u, ε • v.1) := by
      simp [S, swFPatchRadScale, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4,
        show ε + (1 - ε) * Real.smoothTransition ((‖u‖ ^ 2 - R_in ^ 2) / (R_fix ^ 2 - R_in ^ 2)) = ε
          from hρ_in u hu]
    rw [hSu]
    apply hδ_sub
    rw [Metric.mem_thickening_iff]
    refine ⟨euc2ProdToEuc4 (u, 0), ⟨u, mem_closedBall_zero_iff.mpr hu, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    have hsub : euc2ProdToEuc4 (u, ε • v.1) - euc2ProdToEuc4 (u, 0) = euc2ProdToEuc4 (0, ε • v.1) := by
      ext i; fin_cases i <;> simp [euc2ProdToEuc4]
    rw [hsub]
    have hsq : ‖euc2ProdToEuc4 (0, ε • v.1)‖ ^ 2 = (ε * ‖v.1‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs, mul_pow]; ring
    have hn : ‖euc2ProdToEuc4 (0, ε • v.1)‖ = ε * ‖v.1‖ := by
      nlinarith [norm_nonneg (euc2ProdToEuc4 (0, ε • v.1)), mul_nonneg hε0.le (norm_nonneg v.1)]
    rw [hn]
    have hv1 : ‖v.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
    nlinarith

end SourceLocalReplace

#print axioms swFPatch_locally_inj_of_bijective_fderiv
#print axioms swFPatch_cap_local_replace_map
#print axioms swFPatch_cap_radial_thin_inner

end Poincare4DModern.Core
