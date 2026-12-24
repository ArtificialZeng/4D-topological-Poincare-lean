/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwBBPush_05_AutoPullback2DCoreToV3B4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA5_ZeroWallAndPuncLowerLocal4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Group A0C1: Single-Patch Exact-Outside Reframing (`SwFinal_GroupA0C1`)

Wraps `swBBPush05_reframe_of_pure2DCore_injChart` with localized exterior un-scaling and tubular
thinning, preserving `C.disc.core`, `C.disc.extMap` outside `ball c R_un`, `#9`, and clearance.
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

section SinglePatchReframe

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private def swFinalA0CScale4 (f : Euc 2 → ℝ) (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 (euc4FstCLM z, f (euc4FstCLM z) • euc4SndCLM z)

private lemma swFinalA0C_fst (a b : Euc 2) : euc4FstCLM (euc2ProdToEuc4 (a, b)) = a := by
  change (euc4ToEuc2Prod (euc2ProdToEuc4 (a, b))).1 = a
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]

private lemma swFinalA0C_snd (a b : Euc 2) : euc4SndCLM (euc2ProdToEuc4 (a, b)) = b := by
  change (euc4ToEuc2Prod (euc2ProdToEuc4 (a, b))).2 = b
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]

private lemma swFinalA0C_fst_handle (p : StandardHandle) : euc4FstCLM (handleToEuc4 p) = p.1.1 :=
  swFinalA0C_fst _ _

private lemma swFinalA0C_snd_handle (p : StandardHandle) : euc4SndCLM (handleToEuc4 p) = p.2.1 :=
  swFinalA0C_snd _ _

private lemma swFinalA0C_recombine (z : Euc4) : euc2ProdToEuc4 (euc4FstCLM z, euc4SndCLM z) = z :=
  euc2ProdToEuc4_euc4ToEuc2Prod z

private lemma swFinalA0C_fst_scale4 (f : Euc 2 → ℝ) (z : Euc4) :
    euc4FstCLM (swFinalA0CScale4 f z) = euc4FstCLM z :=
  swFinalA0C_fst _ _

private lemma swFinalA0C_snd_scale4 (f : Euc 2 → ℝ) (z : Euc4) :
    euc4SndCLM (swFinalA0CScale4 f z) = f (euc4FstCLM z) • euc4SndCLM z :=
  swFinalA0C_snd _ _

private lemma swFinalA0C_scale4_cd {f : Euc 2 → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (swFinalA0CScale4 f) :=
  euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk
    ((hf.comp euc4FstCLM.contDiff).smul euc4SndCLM.contDiff))

private lemma swFinalA0C_scale4_bij {f : Euc 2 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf_pos : ∀ u, 0 < f u) (z : Euc4) :
    Function.Bijective (fderiv ℝ (swFinalA0CScale4 f) z) := by
  let invF : Euc4 → Euc4 := swFinalA0CScale4 (fun u => (f u)⁻¹)
  have hinv_cd : ContDiff ℝ ∞ invF := swFinalA0C_scale4_cd (hf.inv fun u => (hf_pos u).ne')
  have hleft : ∀ x : Euc4, invF (swFinalA0CScale4 f x) = x := fun x => by
    dsimp only [invF, swFinalA0CScale4]
    rw [swFinalA0C_fst, swFinalA0C_snd, smul_smul, inv_mul_cancel₀ (hf_pos _).ne', one_smul]
    exact swFinalA0C_recombine x
  have hcomp : (fderiv ℝ invF (swFinalA0CScale4 f z)).comp (fderiv ℝ (swFinalA0CScale4 f) z) =
      ContinuousLinearMap.id ℝ Euc4 := by
    rw [← fderiv_comp z (hinv_cd.differentiable (by simp) _)
      ((swFinalA0C_scale4_cd hf).differentiable (by simp) z)]
    have hEq : invF ∘ swFinalA0CScale4 f = id := funext hleft
    rw [hEq, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ (swFinalA0CScale4 f) z) := fun a b hab => by
    have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hcomp
    have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hcomp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
    rw [hab] at ha; exact ha.symm.trans hb
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

private lemma swFinalA0C_scale_cap_piecewise {L : Set M} {b : FramedDiskBoundary M L}
    (C C₁ : SmoothCap4D b) {c : Euc 2} {R_out : ℝ} {f g : Euc 2 → ℝ}
    (hf_cd : ContDiff ℝ ∞ f) (hf_pos : ∀ u, 0 < f u)
    (hf_in : ∀ u, ‖u - c‖ ≤ R_out → f u ≤ 1)
    (hg_cd : ContDiff ℝ ∞ g) (hg_bd : ∀ u, 0 < g u ∧ g u ≤ 1)
    (hg_bdy : ∀ u : Euc 2, ‖u‖ = 1 → g u = 1)
    (hR_bdy : ∀ u : Euc 2, ‖u‖ = 1 → R_out < ‖u - c‖)
    (hmatch : ∀ z : Euc4, R_out ≤ ‖euc4FstCLM z - c‖ →
      C₁.disc.extMap (swFinalA0CScale4 f z) = C.disc.extMap (swFinalA0CScale4 g z)) :
    ∃ C' : SmoothCap4D b,
      ∀ z : Euc4, C'.disc.extMap z = C₁.disc.extMap (swFinalA0CScale4 f z) := by
  let Sf := swFinalA0CScale4 f
  let Sg := swFinalA0CScale4 g
  let fExt : Euc4 → M := C₁.disc.extMap ∘ Sf
  have hfExt_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ fExt :=
    C₁.disc.contMDiff_extMap.comp (swFinalA0C_scale4_cd hf_cd).contMDiff
  have hmk (h : Euc 2 → ℝ) (p : StandardHandle) (hh0 : 0 < h p.1.1) (hh1 : h p.1.1 ≤ 1) :
      ∃ q : StandardHandle, q.1 = p.1 ∧ swFinalA0CScale4 h (handleToEuc4 p) = handleToEuc4 q := by
    let q : StandardHandle := (p.1, ⟨h p.1.1 • p.2.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hh0.le]
      nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg p.2.1]⟩)
    exact ⟨q, rfl, by simp [swFinalA0CScale4, handleToEuc4, q, swFinalA0C_fst, swFinalA0C_snd]⟩
  have hDchart : ∀ (C₀ : SmoothCap4D b) (x : Euc4) (y : M), C₀.disc.extMap x = y →
      DifferentiableAt ℝ (chartAt Euc4 y ∘ C₀.disc.extMap) x := fun C₀ x y hxy =>
    (contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞)
          (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        ((chartAt Euc4 y).open_source.mem_nhds (hxy ▸ mem_chart_source Euc4 y))).comp _
        C₀.disc.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
  have hbij : ∀ p : StandardHandle,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (fExt (handleToEuc4 p)) ∘ fExt) (handleToEuc4 p)) := fun p => by
    by_cases hp : ‖p.1.1 - c‖ ≤ R_out
    · obtain ⟨q, _, hSq⟩ := hmk f p (hf_pos p.1.1) (hf_in p.1.1 hp)
      change Function.Bijective
        (fderiv ℝ ((chartAt Euc4 (C₁.disc.extMap (Sf (handleToEuc4 p))) ∘ C₁.disc.extMap) ∘ Sf) (handleToEuc4 p))
      rw [fderiv_comp (handleToEuc4 p) (hDchart C₁ _ _ rfl) ((swFinalA0C_scale4_cd hf_cd).differentiable (by simp) _)]
      have hC1b : Function.Bijective
          (fderiv ℝ (chartAt Euc4 (C₁.disc.extMap (Sf (handleToEuc4 p))) ∘ C₁.disc.extMap) (Sf (handleToEuc4 p))) := by
        dsimp only [Sf]; rw [hSq]; exact C₁.bij_fderiv q
      exact hC1b.comp (swFinalA0C_scale4_bij hf_cd hf_pos (handleToEuc4 p))
    · push Not at hp
      let Uo : Set Euc4 := {z : Euc4 | R_out < ‖euc4FstCLM z - c‖}
      have hUo : IsOpen Uo := isOpen_lt continuous_const (euc4FstCLM.continuous.sub continuous_const).norm
      have hev : (chartAt Euc4 (fExt (handleToEuc4 p)) ∘ fExt) =ᶠ[𝓝 (handleToEuc4 p)]
          ((chartAt Euc4 (fExt (handleToEuc4 p)) ∘ C.disc.extMap) ∘ Sg) :=
        Filter.eventually_of_mem (hUo.mem_nhds (by change R_out < ‖euc4FstCLM (handleToEuc4 p) - c‖; rwa [swFinalA0C_fst_handle]))
          fun z hz => by change chartAt Euc4 _ (fExt z) = chartAt Euc4 _ (C.disc.extMap (Sg z)); exact congrArg _ (hmatch z hz.le)
      obtain ⟨q, _, hSq⟩ := hmk g p (hg_bd p.1.1).1 (hg_bd p.1.1).2
      have hEqp : C.disc.extMap (Sg (handleToEuc4 p)) = fExt (handleToEuc4 p) :=
        (hmatch (handleToEuc4 p) (by rw [swFinalA0C_fst_handle]; exact hp.le)).symm
      rw [hev.fderiv_eq, fderiv_comp (handleToEuc4 p) (hDchart C _ _ hEqp)
        ((swFinalA0C_scale4_cd hg_cd).differentiable (by simp) _)]
      have hCb : Function.Bijective (fderiv ℝ (chartAt Euc4 (fExt (handleToEuc4 p)) ∘ C.disc.extMap) (Sg (handleToEuc4 p))) := by
        rw [← hEqp]; dsimp only [Sg]; rw [hSq]; exact C.bij_fderiv q
      exact hCb.comp (swFinalA0C_scale4_bij hg_cd (fun u => (hg_bd u).1) (handleToEuc4 p))
  refine ⟨{
    disc :=
      { framing := ⟨fun p => fExt (handleToEuc4 p), hfExt_cd.continuous.comp isEmbedding_handleToEuc4.continuous⟩
        agrees_boundary := fun p => by
          have h1 : ‖p.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
          change fExt (handleToEuc4 p.1) = b.map p
          rw [show fExt (handleToEuc4 p.1) = C.disc.extMap (Sg (handleToEuc4 p.1)) from
            hmatch _ (by rw [swFinalA0C_fst_handle]; exact (hR_bdy _ h1).le)]
          have hSg : Sg (handleToEuc4 p.1) = handleToEuc4 p.1 := by
            dsimp only [Sg, swFinalA0CScale4]; rw [swFinalA0C_fst_handle, swFinalA0C_snd_handle, hg_bdy _ h1, one_smul]; rfl
          rw [hSg, C.disc.extMap_eq, C.disc.agrees_boundary]
        disjoint_K := by
          rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hK
          change fExt (handleToEuc4 p) ∈ L at hK
          by_cases hp : ‖p.1.1 - c‖ ≤ R_out
          · obtain ⟨q, _, hSq⟩ := hmk f p (hf_pos p.1.1) (hf_in p.1.1 hp)
            change C₁.disc.extMap (Sf (handleToEuc4 p)) ∈ L at hK
            dsimp only [Sf] at hK; rw [hSq, C₁.disc.extMap_eq] at hK
            exact Set.disjoint_left.mp C₁.disc.disjoint_K ⟨q, rfl⟩ hK
          · obtain ⟨q, _, hSq⟩ := hmk g p (hg_bd p.1.1).1 (hg_bd p.1.1).2
            rw [show fExt (handleToEuc4 p) = C.disc.extMap (Sg (handleToEuc4 p)) from
              hmatch _ (by rw [swFinalA0C_fst_handle]; exact le_of_not_ge hp)] at hK
            dsimp only [Sg] at hK; rw [hSq, C.disc.extMap_eq] at hK
            exact Set.disjoint_left.mp C.disc.disjoint_K ⟨q, rfl⟩ hK
        locally_injective := fun p => by
          obtain ⟨V, hVp, hVinj⟩ := swFPatch_locally_inj_of_bijective_fderiv isOpen_univ
            (Set.mem_univ (handleToEuc4 p)) hfExt_cd.contMDiffOn (hbij p)
          exact ⟨handleToEuc4 ⁻¹' V, isEmbedding_handleToEuc4.continuous.continuousAt.preimage_mem_nhds hVp,
            fun x hx y hy hEq => isEmbedding_handleToEuc4.injective (hVinj hx hy hEq)⟩
        extMap := fExt
        contMDiff_extMap := hfExt_cd
        extMap_eq := fun _ => rfl }
    bij_fderiv := hbij
    open_disj_bdy := by
      rw [Set.disjoint_left]; rintro _ ⟨p, hpO, rfl⟩ hb
      change fExt (handleToEuc4 p) ∈ Set.range b.map at hb
      by_cases hp : ‖p.1.1 - c‖ ≤ R_out
      · obtain ⟨q, hq1, hSq⟩ := hmk f p (hf_pos p.1.1) (hf_in p.1.1 hp)
        change C₁.disc.extMap (Sf (handleToEuc4 p)) ∈ Set.range b.map at hb
        dsimp only [Sf] at hb; rw [hSq, C₁.disc.extMap_eq] at hb
        exact Set.disjoint_left.mp C₁.open_disj_bdy ⟨q, by change (q.1 : Euc 2) ∈ OpenD2; rw [hq1]; exact hpO, rfl⟩ hb
      · obtain ⟨q, hq1, hSq⟩ := hmk g p (hg_bd p.1.1).1 (hg_bd p.1.1).2
        rw [show fExt (handleToEuc4 p) = C.disc.extMap (Sg (handleToEuc4 p)) from
          hmatch _ (by rw [swFinalA0C_fst_handle]; exact le_of_not_ge hp)] at hb
        dsimp only [Sg] at hb; rw [hSq, C.disc.extMap_eq] at hb
        exact Set.disjoint_left.mp C.open_disj_bdy ⟨q, by change (q.1 : Euc 2) ∈ OpenD2; rw [hq1]; exact hpO, rfl⟩ hb },
    fun _ => rfl⟩

/-- **Single-Patch Exact-Outside Localized Normal-Bundle Reframing (`swFinalA0C_singlePatch_localReframe_exactOutside`)**. -/
theorem swFinalA0C_singlePatch_localReframe_exactOutside
    {L : Set M} (hL_cl : IsClosed L) {b : FramedDiskBoundary M L} (C : SmoothCap4D b)
    {E_punc : Set (Euc 2)} (hEpunc_cl : IsClosed E_punc)
    (hC_inj : Set.InjOn C.disc.extMap (handleToEuc4 '' {p : StandardHandle | p.1.1 ∈ E_punc}))
    {c : Euc 2} {D R_mid R_out R_un R_bdy : ℝ}
    (hD0 : 0 < D) (hDR : D < R_mid) (hRo : R_mid < R_out) (hRun : R_out < R_un)
    (hR_in : ‖c‖ + R_un < R_bdy) (hRb1 : R_bdy < 1)
    (hSub_punc : Metric.closedBall c R_un ⊆ E_punc)
    {U_wall : Set Euc4} {F_wall : Euc4 → M}
    (hUw_open : IsOpen U_wall)
    (hFw_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_wall U_wall)
    (hFw_bij : ∀ z ∈ U_wall, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_wall z) ∘ F_wall) z))
    (hFw_inj : Set.InjOn F_wall U_wall)
    (hcore_in : ∀ u : Euc 2, ‖u - c‖ < R_out → euc2ProdToEuc4 (u, 0) ∈ U_wall)
    (hcore_eq : ∀ u : Euc 2, ‖u - c‖ < R_out →
      F_wall (euc2ProdToEuc4 (u, 0)) = C.disc.extMap (euc2ProdToEuc4 (u, 0)))
    {wall Z_avoid : Set M} (hwall_cl : IsClosed wall) (hZ_cl : IsClosed Z_avoid)
    (hwall_collar : ∀ u : ClosedD2, u.1 ∈ closedBall c R_mid \ ball c D → C.disc.core u ∉ wall)
    (hZ_core : ∀ u : ClosedD2, u.1 ∈ closedBall c R_out → C.disc.core u ∉ Z_avoid) :
    ∃ (C' : SmoothCap4D b) (sgn_n ε' : ℝ),
      (sgn_n = 1 ∨ sgn_n = -1) ∧ 0 < ε' ∧ ε' ≤ 1 ∧
      (∀ u : ClosedD2, C'.disc.core u = C.disc.core u) ∧
      (∀ u : ClosedD2, u.1 ∈ closedBall c D → ∀ v : ClosedD2,
        C'.disc.framing (u, v) =
          F_wall (euc2ProdToEuc4 (u.1, WithLp.toLp 2 ![sgn_n * (ε' * v.1 0), ε' * v.1 1]))) ∧
      (∀ u : ClosedD2, u.1 ∈ closedBall c R_mid \ ball c D → ∀ v : ClosedD2,
        C'.disc.framing (u, v) ∉ wall) ∧
      (∀ u : ClosedD2, u.1 ∈ closedBall c R_out → ∀ v : ClosedD2,
        C'.disc.framing (u, v) ∉ Z_avoid) ∧
      (∀ u : ClosedD2, R_mid ≤ ‖u.1 - c‖ → ∀ v : ClosedD2,
        ∃ v' : ClosedD2, C'.disc.framing (u, v) = C.disc.framing (u, v')) ∧
      (∀ z : Euc4, R_un ≤ ‖euc4FstCLM z - c‖ → C'.disc.extMap z = C.disc.extMap z) ∧
      Set.InjOn C'.disc.extMap (handleToEuc4 '' {p : StandardHandle | p.1.1 ∈ E_punc}) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace StandardHandle := instCompactSpaceProd
  obtain ⟨C₁, sgn_n, ε, ρ, hsgn, hε0, hε1, hρ_cd, hρ_bd, _, hC1_core, hC1_align, hC1_col, hC1_out, hC1_ext⟩ :=
    swBBPush05_reframe_of_pure2DCore_injChart hL_cl C hD0 hDR hRo (by linarith) hRb1
      hUw_open hFw_cd hFw_bij hFw_inj hcore_in hcore_eq hwall_cl hwall_collar
  have hρ_pos (u : Euc 2) : 0 < ρ u := lt_of_lt_of_le hε0 (hρ_bd u).1
  -- Step 1: Un-scale `C₁` outside `R_out` back to literal `C` outside `R_un`.
  let cut : Euc 2 → ℝ := fun u => swBBPush03RadCut R_out R_un (u - c)
  have hcut_cd : ContDiff ℝ ∞ cut := (swBBPush03RadCut_contDiff R_out R_un).comp (contDiff_id.sub contDiff_const)
  let μ : Euc 2 → ℝ := fun u => 1 + (1 - cut u) * ((ρ u)⁻¹ - 1)
  have hμ_cd : ContDiff ℝ ∞ μ :=
    contDiff_const.add ((contDiff_const.sub hcut_cd).mul ((hρ_cd.inv fun u => (hρ_pos u).ne').sub contDiff_const))
  have hμ_ge1 (u : Euc 2) : 1 ≤ μ u := by
    have hb := swBBPush03RadCut_bounds R_out R_un (u - c)
    have hinv : 1 ≤ (ρ u)⁻¹ := (one_le_inv₀ (hρ_pos u)).mpr (hρ_bd u).2
    dsimp only [μ, cut]; nlinarith
  have hμ_in (u : Euc 2) (hu : ‖u - c‖ ≤ R_out) : μ u = 1 := by
    dsimp only [μ, cut]; rw [swBBPush03RadCut_one_of_le (by linarith) hRun hu]; ring
  let τ : Euc 2 → ℝ := fun u => ρ u * μ u
  have hτ_bd (u : Euc 2) : 0 < τ u ∧ τ u ≤ 1 := by
    have hb := swBBPush03RadCut_bounds R_out R_un (u - c)
    have h1 : ρ u * ((ρ u)⁻¹ - 1) = 1 - ρ u := by rw [mul_sub, mul_inv_cancel₀ (hρ_pos u).ne', mul_one]
    have hτ_eq : τ u = ρ u + (1 - cut u) * (1 - ρ u) := by dsimp only [τ, μ]; linear_combination (1 - cut u) * h1
    exact ⟨mul_pos (hρ_pos u) (lt_of_lt_of_le zero_lt_one (hμ_ge1 u)), by rw [hτ_eq]; dsimp only [cut]; nlinarith [(hρ_bd u).2]⟩
  have hτ_un (u : Euc 2) (hu : R_un ≤ ‖u - c‖) : τ u = 1 := by
    dsimp only [τ, μ, cut]; rw [swBBPush03RadCut_zero_of_ge (by linarith) hRun hu, sub_zero, one_mul, add_sub_cancel,
      mul_inv_cancel₀ (hρ_pos u).ne']
  have hbdy_un (u : Euc 2) (hu1 : ‖u‖ = 1) : R_un < ‖u - c‖ := by
    have htri := norm_add_le (u - c) c; rw [sub_add_cancel] at htri; linarith
  have hmatch1 (z : Euc4) (hz : R_out ≤ ‖euc4FstCLM z - c‖) :
      C₁.disc.extMap (swFinalA0CScale4 μ z) = C.disc.extMap (swFinalA0CScale4 τ z) := by
    rw [hC1_ext _ (by rw [swFinalA0C_fst_scale4]; exact hz)]
    congr 1; rw [swFinalA0C_fst_scale4, swFinalA0C_snd_scale4, smul_smul]; rfl
  obtain ⟨C₂, hC2_ext⟩ := swFinalA0C_scale_cap_piecewise C C₁ hμ_cd (fun u => lt_of_lt_of_le zero_lt_one (hμ_ge1 u))
    (fun u hu => (hμ_in u hu).le) (hρ_cd.mul hμ_cd) hτ_bd (fun u hu => hτ_un u (hbdy_un u hu).le)
    (fun u hu => hRun.trans (hbdy_un u hu)) hmatch1
  have hC2_in (z : Euc4) (hz : ‖euc4FstCLM z - c‖ ≤ R_out) : C₂.disc.extMap z = C₁.disc.extMap z := by
    rw [hC2_ext z]; dsimp only [swFinalA0CScale4]; rw [hμ_in _ hz, one_smul, swFinalA0C_recombine]
  have hC2_out (z : Euc4) (hz : R_out ≤ ‖euc4FstCLM z - c‖) :
      C₂.disc.extMap z = C.disc.extMap (swFinalA0CScale4 τ z) := (hC2_ext z).trans (hmatch1 z hz)
  have hC2_un (z : Euc4) (hz : R_un ≤ ‖euc4FstCLM z - c‖) : C₂.disc.extMap z = C.disc.extMap z := by
    rw [hC2_out z (hRun.le.trans hz)]; dsimp only [swFinalA0CScale4]; rw [hτ_un _ hz, one_smul, swFinalA0C_recombine]
  have hC2_core (u : ClosedD2) : C₂.disc.core u = C.disc.core u := by
    let p0 : StandardHandle := (u, ⟨0, mem_closedBall_self zero_le_one⟩)
    show C₂.disc.framing p0 = C.disc.framing p0
    rw [← C₂.disc.extMap_eq p0, ← C.disc.extMap_eq p0]
    by_cases hu : ‖u.1 - c‖ ≤ R_out
    · rw [hC2_in _ (by rw [swFinalA0C_fst_handle]; exact hu), C₁.disc.extMap_eq, C.disc.extMap_eq]; exact hC1_core u
    · rw [hC2_out _ (by rw [swFinalA0C_fst_handle]; exact le_of_not_ge hu)]
      congr 1; simp [swFinalA0CScale4, handleToEuc4, p0, swFinalA0C_fst, swFinalA0C_snd]
  -- Step 2: Local tubular thinning `σ` on `R₂ = (R_out + R_un) / 2` preserving `#9 hC_inj` & avoiding `Z_avoid`.
  let R₂ : ℝ := (R_out + R_un) / 2
  have hRoR2 : R_out < R₂ := by dsimp [R₂]; linarith
  have hR2Run : R₂ < R_un := by dsimp [R₂]; linarith
  let K_R2 : Set ClosedD2 := {u : ClosedD2 | ‖u.1 - c‖ ≤ R₂}
  have hKR2_cpt : IsCompact K_R2 := (isClosed_le ((continuous_subtype_val.sub continuous_const).norm) continuous_const).isCompact
  have hC2_core_inj : Set.InjOn C₂.disc.core K_R2 := fun u₁ hu₁ u₂ hu₂ hEq => by
    rw [hC2_core u₁, hC2_core u₂] at hEq
    let p₁ : StandardHandle := (u₁, ⟨0, mem_closedBall_self zero_le_one⟩)
    let p₂ : StandardHandle := (u₂, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hp := hC_inj ⟨p₁, hSub_punc (by rw [mem_closedBall, dist_eq_norm]; exact hu₁.trans hR2Run.le), rfl⟩
      ⟨p₂, hSub_punc (by rw [mem_closedBall, dist_eq_norm]; exact hu₂.trans hR2Run.le), rfl⟩
      (by rw [C.disc.extMap_eq, C.disc.extMap_eq]; exact hEq)
    exact by simpa [p₁, p₂] using congrArg Prod.fst (isEmbedding_handleToEuc4.injective hp)
  obtain ⟨η₁, hη10, hη11, hC2_tubInj⟩ := swFinalGroupA5_exists_injOn_tubular_of_coreInj C₂ hKR2_cpt hC2_core_inj
  let K_out : Set ClosedD2 := {u : ClosedD2 | ‖u.1 - c‖ ≤ R_out}
  have hKout_cpt : IsCompact K_out := (isClosed_le ((continuous_subtype_val.sub continuous_const).norm) continuous_const).isCompact
  let H_far : Set StandardHandle := {p : StandardHandle | p.1.1 ∈ E_punc ∧ R₂ ≤ ‖p.1.1 - c‖}
  have hZfar_cl : IsClosed (C.disc.framing '' H_far) :=
    (((hEpunc_cl.preimage (continuous_subtype_val.comp continuous_fst)).inter
      (isClosed_le continuous_const (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm))).isCompact.image
      C.disc.framing.continuous).isClosed
  have hKout_disj : ∀ u ∈ K_out, C₂.disc.core u ∉ (C.disc.framing '' H_far) ∪ Z_avoid := fun u hu hmem => by
    rw [hC2_core u] at hmem
    rcases hmem with ⟨p, ⟨hpE, hpR2⟩, hpEq⟩ | hZ
    · let p₀ : StandardHandle := (u, ⟨0, mem_closedBall_self zero_le_one⟩)
      have hp := hC_inj ⟨p, hpE, rfl⟩
        ⟨p₀, hSub_punc (by rw [mem_closedBall, dist_eq_norm]; exact hu.trans hRun.le), rfl⟩
        (by rw [C.disc.extMap_eq, C.disc.extMap_eq]; exact hpEq)
      have hp1 : p.1 = u := by simpa [p₀] using congrArg Prod.fst (isEmbedding_handleToEuc4.injective hp)
      rw [hp1] at hpR2; linarith [show ‖u.1 - c‖ ≤ R_out from hu]
    · exact hZ_core u (by rw [mem_closedBall, dist_eq_norm]; exact hu) hZ
  obtain ⟨η₂, hη20, hη21, hC2_avoid⟩ :=
    swarmW13_disc_tube_avoid_closed_on_closedD2 C₂.disc hKout_cpt (hZfar_cl.union hZ_cl) hKout_disj
  let η : ℝ := min η₁ η₂
  have hη0 : 0 < η := lt_min hη10 hη20
  have hη1 : η ≤ 1 := (min_le_left _ _).trans hη11
  let σ : Euc 2 → ℝ := fun u => η + (1 - η) * (1 - swBBPush03RadCut R₂ R_un (u - c))
  have hσ_cd : ContDiff ℝ ∞ σ := contDiff_const.add (contDiff_const.mul (contDiff_const.sub
    ((swBBPush03RadCut_contDiff R₂ R_un).comp (contDiff_id.sub contDiff_const))))
  have hσ_bd (u : Euc 2) : 0 < σ u ∧ σ u ≤ 1 := by
    have hb := swBBPush03RadCut_bounds R₂ R_un (u - c); dsimp only [σ]; exact ⟨by nlinarith, by nlinarith⟩
  have hσ_in (u : Euc 2) (hu : ‖u - c‖ ≤ R₂) : σ u = η := by
    dsimp only [σ]; rw [swBBPush03RadCut_one_of_le (by linarith) hR2Run hu]; ring
  have hσ_un (u : Euc 2) (hu : R_un ≤ ‖u - c‖) : σ u = 1 := by
    dsimp only [σ]; rw [swBBPush03RadCut_zero_of_ge (by linarith) hR2Run hu]; ring
  obtain ⟨C', hC'_ext⟩ := swFinalA0C_scale_cap_piecewise C₂ C₂ hσ_cd (fun u => (hσ_bd u).1) (fun u _ => (hσ_bd u).2)
    hσ_cd hσ_bd (fun u hu => hσ_un u (hbdy_un u hu).le) (fun u hu => hRun.trans (hbdy_un u hu)) (fun _ _ => rfl)
  have hC'_out (z : Euc4) (hz : R_out ≤ ‖euc4FstCLM z - c‖) :
      C'.disc.extMap z = C.disc.extMap (swFinalA0CScale4 (fun u => τ u * σ u) z) := by
    rw [hC'_ext z, hC2_out _ (by rw [swFinalA0C_fst_scale4]; exact hz)]
    congr 1; dsimp only [swFinalA0CScale4]; rw [swFinalA0C_fst, swFinalA0C_snd, smul_smul]
  have hηv (v : ClosedD2) : η • v.1 ∈ ClosedD2 := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hη0.le]
    nlinarith [mem_closedBall_zero_iff.mp v.2, norm_nonneg v.1]
  have hC'_inR2 (u : ClosedD2) (hu : ‖u.1 - c‖ ≤ R₂) (v : ClosedD2) :
      C'.disc.framing (u, v) = C₂.disc.framing (u, ⟨η • v.1, hηv v⟩) := by
    rw [← C'.disc.extMap_eq, hC'_ext, ← C₂.disc.extMap_eq]
    congr 1; simp [swFinalA0CScale4, handleToEuc4, swFinalA0C_fst, swFinalA0C_snd, hσ_in u.1 hu]
  have hC'_inRo (u : ClosedD2) (hu : ‖u.1 - c‖ ≤ R_out) (v : ClosedD2) :
      C'.disc.framing (u, v) = C₁.disc.framing (u, ⟨η • v.1, hηv v⟩) := by
    rw [hC'_inR2 u (hu.trans hRoR2.le) v, ← C₂.disc.extMap_eq, ← C₁.disc.extMap_eq]
    exact hC2_in _ (by rw [swFinalA0C_fst_handle]; exact hu)
  have hτσ_bd (u : Euc 2) : 0 < τ u * σ u ∧ τ u * σ u ≤ 1 :=
    ⟨mul_pos (hτ_bd u).1 (hσ_bd u).1, by nlinarith [(hτ_bd u).1, (hτ_bd u).2, (hσ_bd u).1, (hσ_bd u).2]⟩
  have hτσv (u : ClosedD2) (v : ClosedD2) : (τ u.1 * σ u.1) • v.1 ∈ ClosedD2 := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hτσ_bd u.1).1.le]
    nlinarith [(hτσ_bd u.1).2, mem_closedBall_zero_iff.mp v.2, norm_nonneg v.1]
  refine ⟨C', sgn_n, ε * η, hsgn, mul_pos hε0 hη0, by nlinarith, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u; show C'.disc.framing (u, ⟨0, _⟩) = C.disc.core u
    rw [← C'.disc.extMap_eq, hC'_ext]
    have h0 : swFinalA0CScale4 σ (handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩)) =
        handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩) := by
      simp [swFinalA0CScale4, handleToEuc4, swFinalA0C_fst, swFinalA0C_snd]
    rw [h0, C₂.disc.extMap_eq]; exact hC2_core u
  · intro u hu v
    rw [hC'_inRo u ((by simpa [mem_closedBall, dist_eq_norm] using hu : ‖u.1 - c‖ ≤ D).trans (hDR.le.trans hRo.le)) v,
      hC1_align u hu]
    congr 1; ext k; fin_cases k
    · rfl
    · rfl
    · change sgn_n * (ε * (η • v.1) 0) = sgn_n * (ε * η * v.1 0); simp only [PiLp.smul_apply, smul_eq_mul]; ring
    · change ε * (η • v.1) 1 = ε * η * v.1 1; simp only [PiLp.smul_apply, smul_eq_mul]; ring
  · intro u hu v
    rw [hC'_inRo u ((by simpa [mem_closedBall, dist_eq_norm] using hu.1 : ‖u.1 - c‖ ≤ R_mid).trans hRo.le) v]
    exact hC1_col u hu _
  · intro u hu v hZ
    have huR : ‖u.1 - c‖ ≤ R_out := by simpa [mem_closedBall, dist_eq_norm] using hu
    rw [hC'_inR2 u (huR.trans hRoR2.le) v] at hZ
    refine Set.disjoint_left.mp hC2_avoid ⟨(u, ⟨η • v.1, hηv v⟩), ⟨huR, ?_⟩, rfl⟩ (Or.inr hZ)
    rw [norm_smul, Real.norm_of_nonneg hη0.le]; nlinarith [mem_closedBall_zero_iff.mp v.2, norm_nonneg v.1, min_le_right η₁ η₂]
  · intro u hu v
    by_cases hle : ‖u.1 - c‖ ≤ R_out
    · rw [hC'_inRo u hle v]; exact hC1_out u hu _
    · push Not at hle
      refine ⟨⟨(τ u.1 * σ u.1) • v.1, hτσv u v⟩, ?_⟩
      rw [← C'.disc.extMap_eq, hC'_out _ (by rw [swFinalA0C_fst_handle]; exact hle.le), ← C.disc.extMap_eq]
      congr 1; simp [swFinalA0CScale4, handleToEuc4, swFinalA0C_fst, swFinalA0C_snd]
  · intro z hz; rw [hC'_ext z]; dsimp only [swFinalA0CScale4]; rw [hσ_un _ hz, one_smul, swFinalA0C_recombine]; exact hC2_un z hz
  · rintro _ ⟨p₁, hp1E, rfl⟩ _ ⟨p₂, hp2E, rfl⟩ hEq
    have hCase2 : ∀ (q₁ q₂ : StandardHandle), q₁.1.1 ∈ E_punc → q₂.1.1 ∈ E_punc →
        R_out ≤ ‖q₁.1.1 - c‖ → R_out ≤ ‖q₂.1.1 - c‖ →
        C'.disc.extMap (handleToEuc4 q₁) = C'.disc.extMap (handleToEuc4 q₂) →
        handleToEuc4 q₁ = handleToEuc4 q₂ := fun q₁ q₂ hq1E hq2E hq1 hq2 hQ => by
      rw [hC'_out _ (by rw [swFinalA0C_fst_handle]; exact hq1), hC'_out _ (by rw [swFinalA0C_fst_handle]; exact hq2)] at hQ
      let r₁ : StandardHandle := (q₁.1, ⟨(τ q₁.1.1 * σ q₁.1.1) • q₁.2.1, hτσv q₁.1 q₁.2⟩)
      let r₂ : StandardHandle := (q₂.1, ⟨(τ q₂.1.1 * σ q₂.1.1) • q₂.2.1, hτσv q₂.1 q₂.2⟩)
      have hrEq := hC_inj ⟨r₁, hq1E, rfl⟩ ⟨r₂, hq2E, rfl⟩
        (by simpa [swFinalA0CScale4, handleToEuc4, r₁, r₂, swFinalA0C_fst, swFinalA0C_snd] using hQ)
      have hpq : r₁ = r₂ := isEmbedding_handleToEuc4.injective hrEq
      have h1eq : q₁.1 = q₂.1 := by simpa [r₁, r₂] using congrArg Prod.fst hpq
      have h2eq : (τ q₁.1.1 * σ q₁.1.1) • q₁.2.1 = (τ q₂.1.1 * σ q₂.1.1) • q₂.2.1 := by
        simpa [r₁, r₂] using congrArg (fun p : StandardHandle => p.2.1) hpq
      rw [h1eq] at h2eq
      exact congrArg handleToEuc4 (Prod.ext h1eq (Subtype.ext (smul_right_injective (Euc 2) (hτσ_bd q₂.1.1).1.ne' h2eq)))
    have hCase3 : ∀ (q₁ q₂ : StandardHandle), q₁.1.1 ∈ E_punc → q₂.1.1 ∈ E_punc →
        ‖q₁.1.1 - c‖ < R_out → R₂ < ‖q₂.1.1 - c‖ →
        C'.disc.extMap (handleToEuc4 q₁) ≠ C'.disc.extMap (handleToEuc4 q₂) := fun q₁ q₂ _ hq2E hq1 hq2 hQ => by
      rw [C'.disc.extMap_eq, hC'_inR2 q₁.1 (hq1.le.trans hRoR2.le) q₁.2,
          hC'_out _ (by rw [swFinalA0C_fst_handle]; exact (hRoR2.trans hq2).le)] at hQ
      let r₂ : StandardHandle := (q₂.1, ⟨(τ q₂.1.1 * σ q₂.1.1) • q₂.2.1, hτσv q₂.1 q₂.2⟩)
      have hr2 : C.disc.extMap (swFinalA0CScale4 (fun u => τ u * σ u) (handleToEuc4 q₂)) = C.disc.framing r₂ := by
        rw [← C.disc.extMap_eq]; congr 1; simp [swFinalA0CScale4, handleToEuc4, r₂, swFinalA0C_fst, swFinalA0C_snd]
      rw [hr2] at hQ
      refine Set.disjoint_left.mp hC2_avoid ⟨(q₁.1, ⟨η • q₁.2.1, hηv q₁.2⟩), ⟨hq1.le, ?_⟩, rfl⟩
        (Or.inl ⟨r₂, ⟨hq2E, hq2.le⟩, hQ.symm⟩)
      rw [norm_smul, Real.norm_of_nonneg hη0.le]; nlinarith [mem_closedBall_zero_iff.mp q₁.2.2, norm_nonneg q₁.2.1, min_le_right η₁ η₂]
    by_cases h1 : ‖p₁.1.1 - c‖ ≤ R₂
    · by_cases h2 : ‖p₂.1.1 - c‖ ≤ R₂
      · rw [C'.disc.extMap_eq, C'.disc.extMap_eq, hC'_inR2 p₁.1 h1 p₁.2, hC'_inR2 p₂.1 h2 p₂.2] at hEq
        let q₁ : StandardHandle := (p₁.1, ⟨η • p₁.2.1, hηv p₁.2⟩)
        let q₂ : StandardHandle := (p₂.1, ⟨η • p₂.2.1, hηv p₂.2⟩)
        have hη_le1 (v : ClosedD2) : ‖η • v.1‖ ≤ η₁ := by
          rw [norm_smul, Real.norm_of_nonneg hη0.le]; nlinarith [mem_closedBall_zero_iff.mp v.2, norm_nonneg v.1, min_le_left η₁ η₂]
        have hq1_mem : q₁ ∈ {p : StandardHandle | p.1 ∈ K_R2 ∧ ‖(p.2 : Euc 2)‖ ≤ η₁} := ⟨h1, hη_le1 p₁.2⟩
        have hq2_mem : q₂ ∈ {p : StandardHandle | p.1 ∈ K_R2 ∧ ‖(p.2 : Euc 2)‖ ≤ η₁} := ⟨h2, hη_le1 p₂.2⟩
        have hpEq : q₁ = q₂ := hC2_tubInj hq1_mem hq2_mem hEq
        have h1eq : p₁.1 = p₂.1 := by simpa [q₁, q₂] using congrArg Prod.fst hpEq
        have h2eq : η • p₁.2.1 = η • p₂.2.1 := by
          simpa [q₁, q₂] using congrArg (fun p : StandardHandle => p.2.1) hpEq
        exact congrArg handleToEuc4 (Prod.ext h1eq (Subtype.ext (smul_right_injective (Euc 2) hη0.ne' h2eq)))
      · push Not at h2
        by_cases h1o : ‖p₁.1.1 - c‖ < R_out
        · exact (hCase3 p₁ p₂ hp1E hp2E h1o h2 hEq).elim
        · exact hCase2 p₁ p₂ hp1E hp2E (le_of_not_gt h1o) (hRoR2.trans h2).le hEq
    · push Not at h1
      by_cases h2o : ‖p₂.1.1 - c‖ < R_out
      · exact (hCase3 p₂ p₁ hp2E hp1E h2o h1 hEq.symm).elim
      · exact hCase2 p₁ p₂ hp1E hp2E (hRoR2.trans h1).le (le_of_not_gt h2o) hEq

end SinglePatchReframe

#print axioms Poincare4DModern.Core.swFinalA0C_singlePatch_localReframe_exactOutside

end Poincare4DModern.Core
