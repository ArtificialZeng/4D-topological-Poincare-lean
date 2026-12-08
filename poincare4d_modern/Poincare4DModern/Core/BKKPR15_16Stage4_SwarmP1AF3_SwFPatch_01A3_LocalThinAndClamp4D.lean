/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFPatch_01A1_LocalCapReplace4D

/-!
# Path Alpha `V3B` Local Normal-Clamp, Local Thinning & Convex Wall-Segment Helpers (`SwFPatch_01A3`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwFPatch_01A3_LocalThinAndClamp4D`)

Compact (`<20 KB`) geometric utility module built strictly on `SwFPatch_01A1`:
1. `swFPatchClampV` (`_contDiff`, `_eq_self`, `_norm_le`) & `swFPatchClampCap`:
   globally `C^∞` normal-coordinate clamp equal to `id` on `{‖v‖² ≤ 17/16}` (open neighborhood of
   `ClosedD2`) with `‖swFPatchClampV v‖ ≤ 5/4` on all of `Euc 2`.
2. `swFPatchLocalRadScale` (`_diffeo`) & `swFPatchLocalThinCap`:
   locally thins a `SmoothCap4D b` inside `ball c₀ r_fix ⊂ OpenD2` without modifying a single point
   outside `ball c₀ r_fix`.
3. `swFPatchRescaleBall` (`_contDiff`, `_bij_fderiv`),
   `swFPatch_norm_add_lt_one_of_closedBall_sub_openD2`,
   `swFPatch_cos_ratio_bounds`, `swFPatch_signedNormal_mem_closedD2`, `swFPatch_convex_wallSeg`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1200000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section LocalThinAndClamp

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

lemma swFPatch_norm_sq_contDiff : ContDiff ℝ ∞ (fun u : Euc 2 => ‖u‖ ^ 2) := by
  have hEq : (fun u : Euc 2 => ‖u‖ ^ 2) = fun u => u 0 ^ 2 + u 1 ^ 2 := by
    funext u; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  rw [hEq]
  exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)

/-- Global `C^∞` normal-coordinate clamp equal to `id` on `‖v‖² ≤ 17/16` (open neighborhood of
`ClosedD2`) and satisfying `‖swFPatchClampV v‖ ≤ 5/4` for ALL `v : Euc 2`. -/
def swFPatchClampV (v : Euc 2) : Euc 2 :=
  let q := Real.smoothTransition ((‖v‖ ^ 2 - (17 / 16 : ℝ)) / (1 / 16 : ℝ))
  ((1 - q) + q * (1 / Real.sqrt (‖v‖ ^ 2 + 1))) • v

lemma swFPatchClampV_contDiff : ContDiff ℝ ∞ swFPatchClampV := by
  unfold swFPatchClampV
  have hq : ContDiff ℝ ∞ (fun v : Euc 2 =>
      Real.smoothTransition ((‖v‖ ^ 2 - (17 / 16 : ℝ)) / (1 / 16 : ℝ))) :=
    Real.smoothTransition.contDiff.comp ((swFPatch_norm_sq_contDiff.sub contDiff_const).div_const _)
  have hsq : ContDiff ℝ ∞ (fun v : Euc 2 => Real.sqrt (‖v‖ ^ 2 + 1)) :=
    (swFPatch_norm_sq_contDiff.add contDiff_const).sqrt fun v => by positivity
  have hinv : ContDiff ℝ ∞ (fun v : Euc 2 => 1 / Real.sqrt (‖v‖ ^ 2 + 1)) :=
    contDiff_const.div hsq fun v => (Real.sqrt_pos.mpr (by positivity)).ne'
  exact ((contDiff_const.sub hq).add (hq.mul hinv)).smul contDiff_id

lemma swFPatchClampV_eq_self {v : Euc 2} (hv : ‖v‖ ^ 2 ≤ 17 / 16) : swFPatchClampV v = v := by
  unfold swFPatchClampV
  have hle : (‖v‖ ^ 2 - (17 / 16 : ℝ)) / (1 / 16 : ℝ) ≤ 0 := by linarith
  rw [Real.smoothTransition.zero_of_nonpos hle]; simp

lemma swFPatchClampV_norm_le (v : Euc 2) : ‖swFPatchClampV v‖ ≤ 5 / 4 := by
  unfold swFPatchClampV
  set t := (‖v‖ ^ 2 - (17 / 16 : ℝ)) / (1 / 16 : ℝ)
  set q := Real.smoothTransition t
  set s := Real.sqrt (‖v‖ ^ 2 + 1)
  have hq0 : 0 ≤ q := Real.smoothTransition.nonneg t
  have hq1 : q ≤ 1 := Real.smoothTransition.le_one t
  have hs1 : 1 ≤ s := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖v‖])
  have hinv0 : 0 < 1 / s := div_pos zero_lt_one (by linarith)
  have hinv1 : 1 / s ≤ 1 := (div_le_one (by linarith)).mpr hs1
  have hc0 : 0 ≤ (1 - q) + q * (1 / s) := by nlinarith
  have hc1 : (1 - q) + q * (1 / s) ≤ 1 := by nlinarith
  rw [norm_smul, Real.norm_of_nonneg hc0]
  by_cases hv : ‖v‖ ^ 2 ≤ 9 / 8
  · have hvn : ‖v‖ ≤ 5 / 4 := by nlinarith [norm_nonneg v]
    nlinarith [norm_nonneg v]
  · have ht1 : 1 ≤ t := by dsimp only [t]; linarith
    have hq_eq : q = 1 := Real.smoothTransition.one_of_one_le ht1
    rw [hq_eq, sub_self, zero_add, one_mul, one_div_mul_eq_div]
    have hv_le_s : ‖v‖ ≤ s := by
      rw [← Real.sqrt_sq (norm_nonneg v)]
      exact Real.sqrt_le_sqrt (by linarith)
    exact ((div_le_one (by linarith)).mpr hv_le_s).trans (by norm_num)

/-- Precomposes `C.disc.extMap` with `swFPatchClampV` in the normal slot, preserving `C.disc.framing`
and all `StandardHandle` properties verbatim while clamping `‖v‖ ≤ 5/4` globally on `Euc4`. -/
def swFPatchClampCap {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b) : SmoothCap4D b :=
  let clamp4 : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (euc4FstCLM z, swFPatchClampV (euc4SndCLM z))
  let fExt : Euc4 → M := C.disc.extMap ∘ clamp4
  have hcl_cd : ContDiff ℝ ∞ clamp4 :=
    euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk (swFPatchClampV_contDiff.comp euc4SndCLM.contDiff))
  have hf_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ fExt := C.disc.contMDiff_extMap.comp hcl_cd.contMDiff
  have hcl_handle (p : StandardHandle) : clamp4 (handleToEuc4 p) = handleToEuc4 p := by
    have hv : ‖(p.2 : Euc 2)‖ ^ 2 ≤ 17 / 16 := by
      have h1 : ‖(p.2 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.2.2
      nlinarith [norm_nonneg (p.2 : Euc 2)]
    dsimp only [clamp4, handleToEuc4]
    change euc2ProdToEuc4 ((euc4ToEuc2Prod (euc2ProdToEuc4 _)).1,
      swFPatchClampV (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2) = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, swFPatchClampV_eq_self hv]
  have hEq_nhds (p : StandardHandle) : fExt =ᶠ[𝓝 (handleToEuc4 p)] C.disc.extMap := by
    let U : Set Euc4 := {z : Euc4 | ‖euc4SndCLM z‖ ^ 2 < 17 / 16}
    have hU : IsOpen U := isOpen_lt ((euc4SndCLM.continuous.norm).pow 2) continuous_const
    have hpU : handleToEuc4 p ∈ U := by
      change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (p.1.1, p.2.1))).2‖ ^ 2 < 17 / 16
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have h1 : ‖(p.2 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.2.2
      nlinarith [norm_nonneg (p.2 : Euc 2)]
    exact Filter.eventually_of_mem (hU.mem_nhds hpU) fun z hz => by
      change C.disc.extMap (euc2ProdToEuc4 (euc4FstCLM z, swFPatchClampV (euc4SndCLM z))) = C.disc.extMap z
      rw [swFPatchClampV_eq_self (le_of_lt hz)]
      exact congrArg C.disc.extMap (euc2ProdToEuc4_euc4ToEuc2Prod z)
  have hbij (p : StandardHandle) :
      Function.Bijective (fderiv ℝ (chartAt Euc4 (fExt (handleToEuc4 p)) ∘ fExt) (handleToEuc4 p)) := by
    have hfp : fExt (handleToEuc4 p) = C.disc.extMap (handleToEuc4 p) :=
      congrArg C.disc.extMap (hcl_handle p)
    rw [hfp, ((hEq_nhds p).fun_comp (chartAt Euc4 (C.disc.extMap (handleToEuc4 p)))).fderiv_eq]
    exact C.bij_fderiv p
  { disc :=
      { framing := ⟨fun p => fExt (handleToEuc4 p),
          hf_cd.continuous.comp isEmbedding_handleToEuc4.continuous⟩
        agrees_boundary := fun p => by
          change C.disc.extMap (clamp4 (handleToEuc4 p.1)) = b.map p
          rw [hcl_handle p.1, C.disc.extMap_eq, C.disc.agrees_boundary]
        disjoint_K := by
          rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hK
          change C.disc.extMap (clamp4 (handleToEuc4 p)) ∈ K at hK
          rw [hcl_handle p, C.disc.extMap_eq] at hK
          exact Set.disjoint_left.mp C.disc.disjoint_K ⟨p, rfl⟩ hK
        locally_injective := fun p => by
          obtain ⟨V, hVp, hVinj⟩ := swFPatch_locally_inj_of_bijective_fderiv isOpen_univ
            (Set.mem_univ (handleToEuc4 p)) hf_cd.contMDiffOn (hbij p)
          refine ⟨handleToEuc4 ⁻¹' V, isEmbedding_handleToEuc4.continuous.continuousAt.preimage_mem_nhds hVp,
            fun x hx y hy hEq => isEmbedding_handleToEuc4.injective (hVinj hx hy hEq)⟩
        extMap := fExt
        contMDiff_extMap := hf_cd
        extMap_eq := fun _ => rfl }
    bij_fderiv := hbij
    open_disj_bdy := by
      rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hb
      change C.disc.extMap (clamp4 (handleToEuc4 p)) ∈ Set.range b.map at hb
      rw [hcl_handle p, C.disc.extMap_eq] at hb
      exact Set.disjoint_left.mp C.open_disj_bdy ⟨p, hp, rfl⟩ hb }

/-- Local ball-centered normal scaling `(u, v) ↦ (u, ρ(‖u - c₀‖) • v)` equal to `c_thin` on
`‖u - c₀‖ ≤ r_in` and `1` on `r_fix ≤ ‖u - c₀‖`. -/
def swFPatchLocalRadScale (c₀ : Euc 2) (c_thin r_in r_fix : ℝ) (z : Euc4) : Euc4 :=
  let u := euc4FstCLM z
  let v := euc4SndCLM z
  let ρ := c_thin + (1 - c_thin) *
    Real.smoothTransition ((‖u - c₀‖ ^ 2 - r_in ^ 2) / (r_fix ^ 2 - r_in ^ 2))
  euc2ProdToEuc4 (u, ρ • v)

lemma swFPatchLocalRadScale_diffeo (c₀ : Euc 2) {c_thin r_in r_fix : ℝ}
    (hc0 : 0 < c_thin) (hc1 : c_thin ≤ 1) :
    ContDiff ℝ ∞ (swFPatchLocalRadScale c₀ c_thin r_in r_fix) ∧
    ∀ z, Function.Bijective (fderiv ℝ (swFPatchLocalRadScale c₀ c_thin r_in r_fix) z) := by
  let ρ : Euc 2 → ℝ := fun u =>
    c_thin + (1 - c_thin) *
      Real.smoothTransition ((‖u - c₀‖ ^ 2 - r_in ^ 2) / (r_fix ^ 2 - r_in ^ 2))
  have hρ_cd : ContDiff ℝ ∞ ρ :=
    contDiff_const.add (contDiff_const.mul
      (Real.smoothTransition.contDiff.comp
        (((swFPatch_norm_sq_contDiff.comp (contDiff_id.sub contDiff_const)).sub contDiff_const).div_const _)))
  have hρ_pos (u : Euc 2) : 0 < ρ u := by
    have h0 := Real.smoothTransition.nonneg ((‖u - c₀‖ ^ 2 - r_in ^ 2) / (r_fix ^ 2 - r_in ^ 2))
    dsimp only [ρ]; nlinarith
  have hcd : ContDiff ℝ ∞ (swFPatchLocalRadScale c₀ c_thin r_in r_fix) :=
    euc2ProdToEuc4CLM.contDiff.comp
      (euc4FstCLM.contDiff.prodMk ((hρ_cd.comp euc4FstCLM.contDiff).smul euc4SndCLM.contDiff))
  let invF : Euc4 → Euc4 := fun w =>
    euc2ProdToEuc4 (euc4FstCLM w, (ρ (euc4FstCLM w))⁻¹ • euc4SndCLM w)
  have hinv_cd : ContDiff ℝ ∞ invF :=
    euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk
      (((hρ_cd.comp euc4FstCLM.contDiff).inv fun w => (hρ_pos _).ne').smul euc4SndCLM.contDiff))
  have hleft : invF ∘ swFPatchLocalRadScale c₀ c_thin r_in r_fix = id := by
    funext x
    have hfst : euc4FstCLM (swFPatchLocalRadScale c₀ c_thin r_in r_fix x) = euc4FstCLM x := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hsnd : euc4SndCLM (swFPatchLocalRadScale c₀ c_thin r_in r_fix x) =
        ρ (euc4FstCLM x) • euc4SndCLM x := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    change euc2ProdToEuc4 (euc4FstCLM (swFPatchLocalRadScale c₀ c_thin r_in r_fix x),
      (ρ (euc4FstCLM (swFPatchLocalRadScale c₀ c_thin r_in r_fix x)))⁻¹ •
        euc4SndCLM (swFPatchLocalRadScale c₀ c_thin r_in r_fix x)) = x
    rw [hfst, hsnd, smul_smul, inv_mul_cancel₀ (hρ_pos _).ne', one_smul]
    exact euc2ProdToEuc4_euc4ToEuc2Prod x
  refine ⟨hcd, fun z => ?_⟩
  have hcomp : (fderiv ℝ invF (swFPatchLocalRadScale c₀ c_thin r_in r_fix z)).comp
      (fderiv ℝ (swFPatchLocalRadScale c₀ c_thin r_in r_fix) z) = ContinuousLinearMap.id ℝ Euc4 := by
    rw [← fderiv_comp z (hinv_cd.differentiable (by simp) _) (hcd.differentiable (by simp) z),
      hleft, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ (swFPatchLocalRadScale c₀ c_thin r_in r_fix) z) := fun a b hab => by
    have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hcomp
    have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hcomp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
    rw [hab] at ha; exact ha.symm.trans hb
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- Locally thins `C : SmoothCap4D b` inside `ball c₀ r_fix ⊂ OpenD2` without touching a single
point outside `ball c₀ r_fix`. -/
def swFPatchLocalThinCap {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    {c₀ : Euc 2} {c_thin r_in r_fix : ℝ} (hc0 : 0 < c_thin) (hc1 : c_thin ≤ 1)
    (hrin0 : 0 < r_in) (hr : r_in < r_fix) (hBall_open : Metric.closedBall c₀ r_fix ⊆ OpenD2) :
    SmoothCap4D b :=
  let ρ : Euc 2 → ℝ := fun u =>
    c_thin + (1 - c_thin) *
      Real.smoothTransition ((‖u - c₀‖ ^ 2 - r_in ^ 2) / (r_fix ^ 2 - r_in ^ 2))
  have hρ_bd (u : Euc 2) : 0 ≤ ρ u ∧ ρ u ≤ 1 := by
    have h0 := Real.smoothTransition.nonneg ((‖u - c₀‖ ^ 2 - r_in ^ 2) / (r_fix ^ 2 - r_in ^ 2))
    have h1 := Real.smoothTransition.le_one ((‖u - c₀‖ ^ 2 - r_in ^ 2) / (r_fix ^ 2 - r_in ^ 2))
    dsimp only [ρ]; exact ⟨by nlinarith, by nlinarith⟩
  have hρ_fix (u : Euc 2) (hu : r_fix ≤ ‖u - c₀‖) : ρ u = 1 := by
    have hden : 0 < r_fix ^ 2 - r_in ^ 2 := by nlinarith
    have hge : 1 ≤ (‖u - c₀‖ ^ 2 - r_in ^ 2) / (r_fix ^ 2 - r_in ^ 2) :=
      (one_le_div hden).mpr (by nlinarith [norm_nonneg (u - c₀)])
    dsimp only [ρ]; rw [Real.smoothTransition.one_of_one_le hge]; ring
  let S := swFPatchLocalRadScale c₀ c_thin r_in r_fix
  let hSd := swFPatchLocalRadScale_diffeo c₀ hc0 hc1
  let fExt : Euc4 → M := C.disc.extMap ∘ S
  have hf_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ fExt :=
    C.disc.contMDiff_extMap.comp hSd.1.contMDiff
  have hSp (p : StandardHandle) : ∃ q : StandardHandle, q.1 = p.1 ∧ S (handleToEuc4 p) = handleToEuc4 q := by
    let q : StandardHandle :=
      (p.1, ⟨ρ p.1.1 • p.2.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hρ_bd p.1.1).1]
        nlinarith [(hρ_bd p.1.1).2, mem_closedBall_zero_iff.mp p.2.2, norm_nonneg p.2.1]⟩)
    refine ⟨q, rfl, ?_⟩
    simp [S, swFPatchLocalRadScale, ρ, handleToEuc4, q, euc4FstCLM, euc4SndCLM,
      euc4ToEuc2Prod_euc2ProdToEuc4]
  have hbij (p : StandardHandle) :
      Function.Bijective (fderiv ℝ (chartAt Euc4 (fExt (handleToEuc4 p)) ∘ fExt) (handleToEuc4 p)) := by
    obtain ⟨q, _, hSq⟩ := hSp p
    have hD1 : DifferentiableAt ℝ (chartAt Euc4 (C.disc.extMap (S (handleToEuc4 p))) ∘ C.disc.extMap)
        (S (handleToEuc4 p)) :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
          C.disc.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
    change Function.Bijective
      (fderiv ℝ ((chartAt Euc4 (C.disc.extMap (S (handleToEuc4 p))) ∘ C.disc.extMap) ∘ S) (handleToEuc4 p))
    rw [fderiv_comp (handleToEuc4 p) hD1 (hSd.1.differentiable (by simp) _)]
    exact (hSq ▸ C.bij_fderiv q).comp (hSd.2 (handleToEuc4 p))
  { disc :=
      { framing := ⟨fun p => fExt (handleToEuc4 p),
          hf_cd.continuous.comp isEmbedding_handleToEuc4.continuous⟩
        agrees_boundary := fun p => by
          have hout : r_fix ≤ ‖(p.1.1 : Euc 2) - c₀‖ := by
            by_contra hlt; push Not at hlt
            have hmem : (p.1.1 : Euc 2) ∈ OpenD2 :=
              hBall_open (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hlt.le))
            have h1 : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
            have hlt1 : ‖(p.1.1 : Euc 2)‖ < 1 := by simpa [OpenD2, Metric.mem_ball, dist_eq_norm] using hmem
            linarith
          change C.disc.extMap (S (handleToEuc4 p.1)) = b.map p
          have hS1 : S (handleToEuc4 p.1) = handleToEuc4 p.1 := by
            simp [S, swFPatchLocalRadScale, handleToEuc4, euc4FstCLM, euc4SndCLM,
              euc4ToEuc2Prod_euc2ProdToEuc4, show c_thin + (1 - c_thin) * Real.smoothTransition
                ((‖(p.1.1 : Euc 2) - c₀‖ ^ 2 - r_in ^ 2) / (r_fix ^ 2 - r_in ^ 2)) = 1 from hρ_fix _ hout]
          rw [hS1, C.disc.extMap_eq, C.disc.agrees_boundary]
        disjoint_K := by
          rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hK
          obtain ⟨q, _, hSq⟩ := hSp p
          change C.disc.extMap (S (handleToEuc4 p)) ∈ K at hK
          rw [hSq, C.disc.extMap_eq] at hK
          exact Set.disjoint_left.mp C.disc.disjoint_K ⟨q, rfl⟩ hK
        locally_injective := fun p => by
          obtain ⟨V, hVp, hVinj⟩ := swFPatch_locally_inj_of_bijective_fderiv isOpen_univ
            (Set.mem_univ (handleToEuc4 p)) hf_cd.contMDiffOn (hbij p)
          refine ⟨handleToEuc4 ⁻¹' V, isEmbedding_handleToEuc4.continuous.continuousAt.preimage_mem_nhds hVp,
            fun x hx y hy hEq => isEmbedding_handleToEuc4.injective (hVinj hx hy hEq)⟩
        extMap := fExt
        contMDiff_extMap := hf_cd
        extMap_eq := fun _ => rfl }
    bij_fderiv := hbij
    open_disj_bdy := by
      rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hb
      obtain ⟨q, hq1, hSq⟩ := hSp p
      change C.disc.extMap (S (handleToEuc4 p)) ∈ Set.range b.map at hb
      rw [hSq, C.disc.extMap_eq] at hb
      exact Set.disjoint_left.mp C.open_disj_bdy
        ⟨q, by change (q.1 : Euc 2) ∈ OpenD2; rw [hq1]; exact hp, rfl⟩ hb }

/-- Affine rescaling map `(u, v) ↦ (r_s⁻¹ • (u - c₀), v)` on `Euc4`. -/
def swFPatchRescaleBall (c₀ : Euc 2) (r_s : ℝ) (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 (r_s⁻¹ • (euc4FstCLM z - c₀), euc4SndCLM z)

lemma swFPatchRescaleBall_contDiff (c₀ : Euc 2) (r_s : ℝ) :
    ContDiff ℝ ∞ (swFPatchRescaleBall c₀ r_s) :=
  euc2ProdToEuc4CLM.contDiff.comp
    (((euc4FstCLM.contDiff.sub contDiff_const).const_smul r_s⁻¹).prodMk euc4SndCLM.contDiff)

lemma swFPatchRescaleBall_bij_fderiv (c₀ : Euc 2) {r_s : ℝ} (hrs : r_s ≠ 0) (z : Euc4) :
    Function.Bijective (fderiv ℝ (swFPatchRescaleBall c₀ r_s) z) := by
  let invR : Euc4 → Euc4 := fun w => euc2ProdToEuc4 (c₀ + r_s • euc4FstCLM w, euc4SndCLM w)
  have hinv_cd : ContDiff ℝ ∞ invR :=
    euc2ProdToEuc4CLM.contDiff.comp
      ((contDiff_const.add (euc4FstCLM.contDiff.const_smul r_s)).prodMk euc4SndCLM.contDiff)
  have hleft : invR ∘ swFPatchRescaleBall c₀ r_s = id := by
    funext w
    change euc2ProdToEuc4 (c₀ + r_s • (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1,
      (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2) = w
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul,
      mul_inv_cancel₀ hrs, one_smul, add_sub_cancel]
    exact euc2ProdToEuc4_euc4ToEuc2Prod w
  have hcomp : (fderiv ℝ invR (swFPatchRescaleBall c₀ r_s z)).comp
      (fderiv ℝ (swFPatchRescaleBall c₀ r_s) z) = ContinuousLinearMap.id ℝ Euc4 := by
    rw [← fderiv_comp z (hinv_cd.differentiable (by simp) _)
      ((swFPatchRescaleBall_contDiff c₀ r_s).differentiable (by simp) z), hleft, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ (swFPatchRescaleBall c₀ r_s) z) := fun a b hab => by
    have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hcomp
    have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hcomp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
    rw [hab] at ha; exact ha.symm.trans hb
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

lemma swFPatch_norm_add_lt_one_of_closedBall_sub_openD2 {c : Euc 2} {r : ℝ} (hr : 0 < r)
    (hsub : Metric.closedBall c r ⊆ OpenD2) : ‖c‖ + r < 1 := by
  by_cases hc : c = 0
  · subst hc
    let e0 : Euc 2 := WithLp.toLp 2 ![r, (0 : ℝ)]
    have he0_sq : ‖e0‖ ^ 2 = r ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e0, Real.norm_eq_abs, sq_abs]
    have he0_n : ‖e0‖ = r := by nlinarith [norm_nonneg e0]
    have hlt : ‖e0‖ < 1 := by
      simpa [OpenD2, Metric.mem_ball, dist_eq_norm] using
        hsub (mem_closedBall_zero_iff.mpr he0_n.le)
    rw [norm_zero, zero_add]; linarith
  · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    let w : Euc 2 := (1 + r / ‖c‖) • c
    have hw_mem : w ∈ Metric.closedBall c r := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hsub_w : w - c = (r / ‖c‖) • c := by
        dsimp only [w]; rw [add_smul, one_smul, add_sub_cancel_left]
      rw [hsub_w, norm_smul, Real.norm_of_nonneg (div_pos hr hc_pos).le, div_mul_cancel₀ _ hc_pos.ne']
    have hw_lt : ‖w‖ < 1 := by simpa [OpenD2, Metric.mem_ball, dist_eq_norm] using hsub hw_mem
    have hw_n : ‖w‖ = ‖c‖ + r := by
      dsimp only [w]
      rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 1 + r / ‖c‖), add_mul, one_mul,
        div_mul_cancel₀ _ hc_pos.ne']
    linarith

lemma swFPatch_cos_ratio_bounds {θ d : ℝ} (hθ : |θ| ≤ 1 / 2) (hd : |d| ≤ 1 / 32) :
    0 < Real.cos θ ∧ 0 < Real.cos (θ + d) ∧
    (15 / 16 : ℝ) ≤ Real.cos (θ + d) / Real.cos θ ∧
    Real.cos (θ + d) / Real.cos θ ≤ 17 / 16 := by
  have hcosθ : (7 / 8 : ℝ) ≤ Real.cos θ := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := θ)
    have h2 : θ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg θ]
    linarith
  have hdiff : |Real.cos (θ + d) - Real.cos θ| ≤ 1 / 32 := by
    have h1 := Real.abs_sin_sub_sin_le (θ + d + Real.pi / 2) (θ + Real.pi / 2)
    rw [Real.sin_add_pi_div_two, Real.sin_add_pi_div_two,
      show (θ + d + Real.pi / 2) - (θ + Real.pi / 2) = d by ring] at h1
    exact h1.trans hd
  have hcosθ_pos : 0 < Real.cos θ := by linarith
  have hcos_d_pos : 0 < Real.cos (θ + d) := by linarith [(abs_le.mp hdiff).1]
  refine ⟨hcosθ_pos, hcos_d_pos, ?_, ?_⟩
  · rw [le_div_iff₀ hcosθ_pos]; linarith [(abs_le.mp hdiff).1]
  · rw [div_le_iff₀ hcosθ_pos]; linarith [(abs_le.mp hdiff).2]

lemma swFPatch_signedNormal_mem_closedD2 (v : ClosedD2) {σ₀ σ₁ : ℝ}
    (hσ₀ : σ₀ = 1 ∨ σ₀ = -1) (hσ₁ : σ₁ = 1 ∨ σ₁ = -1) :
    (WithLp.toLp 2 ![σ₀ * v.1 0, σ₁ * v.1 1] : Euc 2) ∈ Metric.closedBall (0 : Euc 2) 1 := by
  rw [mem_closedBall_zero_iff]
  have hs0 : σ₀ ^ 2 = 1 := by rcases hσ₀ with rfl | rfl <;> norm_num
  have hs1 : σ₁ ^ 2 = 1 := by rcases hσ₁ with rfl | rfl <;> norm_num
  have hsq : ‖(WithLp.toLp 2 ![σ₀ * v.1 0, σ₁ * v.1 1] : Euc 2)‖ ^ 2 = ‖v.1‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h0 : (σ₀ * v.1 0) ^ 2 = (v.1 0) ^ 2 := by nlinarith [hs0]
    have h1 : (σ₁ * v.1 1) ^ 2 = (v.1 1) ^ 2 := by nlinarith [hs1]
    linarith
  have hv1 : ‖v.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
  nlinarith [norm_nonneg (WithLp.toLp 2 ![σ₀ * v.1 0, σ₁ * v.1 1] : Euc 2), norm_nonneg v.1]

lemma swFPatch_convex_wallSeg (c_p : Euc 2) (r_p θ_p s_w : ℝ) :
    Convex ℝ {u : Euc 2 | u ∈ Metric.closedBall c_p r_p ∧
      u 1 = c_p 1 ∧ (s_w * (u 0 - c_p 0)) ^ 2 + Real.sin θ_p ^ 2 ≤ 1} := by
  intro x hx y hy a b ha hb hab
  refine ⟨convex_closedBall c_p r_p hx.1 hy.1 ha hb hab, ?_, ?_⟩
  · change a * x 1 + b * y 1 = c_p 1
    rw [hx.2.1, hy.2.1]; linear_combination hab * c_p 1
  · have hlin : s_w * ((a • x + b • y) 0 - c_p 0) =
        a * (s_w * (x 0 - c_p 0)) + b * (s_w * (y 0 - c_p 0)) := by
      change s_w * (a * x 0 + b * y 0 - c_p 0) = _
      linear_combination (s_w * c_p 0) * hab
    rw [hlin]
    have hcvx : (a * (s_w * (x 0 - c_p 0)) + b * (s_w * (y 0 - c_p 0))) ^ 2 ≤
        a * (s_w * (x 0 - c_p 0)) ^ 2 + b * (s_w * (y 0 - c_p 0)) ^ 2 := by
      have hsq : 0 ≤ a * b * (s_w * (x 0 - c_p 0) - s_w * (y 0 - c_p 0)) ^ 2 := by positivity
      have hId : (a + b) * (a * (s_w * (x 0 - c_p 0)) ^ 2 + b * (s_w * (y 0 - c_p 0)) ^ 2) -
          (a * (s_w * (x 0 - c_p 0)) + b * (s_w * (y 0 - c_p 0))) ^ 2 =
          a * b * (s_w * (x 0 - c_p 0) - s_w * (y 0 - c_p 0)) ^ 2 := by ring
      rw [hab, one_mul] at hId
      linarith
    have hbd : a * (s_w * (x 0 - c_p 0)) ^ 2 + b * (s_w * (y 0 - c_p 0)) ^ 2 + Real.sin θ_p ^ 2 ≤ 1 := by
      have hax : a * ((s_w * (x 0 - c_p 0)) ^ 2 + Real.sin θ_p ^ 2) ≤ a * 1 :=
        mul_le_mul_of_nonneg_left hx.2.2 ha
      have hby : b * ((s_w * (y 0 - c_p 0)) ^ 2 + Real.sin θ_p ^ 2) ≤ b * 1 :=
        mul_le_mul_of_nonneg_left hy.2.2 hb
      linear_combination hax + hby + (1 - Real.sin θ_p ^ 2) * hab
    linarith

end LocalThinAndClamp

#print axioms swFPatchClampV_contDiff
#print axioms swFPatchClampV_norm_le
#print axioms swFPatchLocalRadScale_diffeo
#print axioms swFPatch_convex_wallSeg

end Poincare4DModern.Core
