/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02Y3_OrientedSourceGerms4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolV3B_16_ExpandedSourceLocalFullFrames4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwRSplice_02A_NormalReflPrimitives4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Seal_03_MultiCrossingV3BAssembly4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Universal Chart Germ Flattening, Full-Frame Multi-Crossing Source-Local Expansion & Zero-Wall `V3B` Pre-Puncture Closure (`SwMultiGlue_04`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwMultiGlue_04_UniversalGermExpandAndZeroWallP1Base4D`)

Compact (`≤ 18 KB`), zero-overlap Path Alpha unified A/B actual-torus `#235` connector built strictly
on ALREADY-COMPILED `.olean`s (`CdxAstraV3B_02Y3`, `CdxSolV3B_16`, `SwRSplice_02A`, `Sub24Seal_03`):

1. **`swMultiGlue04_universal_chart_pointHit_to_fullFramed_germ`**:
   For ANY `C₀ : SmoothCap4D b`, `u₀ : ClosedD2`, `Φ_pre : SmoothDiffeo4D M`, and ANY regular injective
   4D manifold chart `(U, F)` (`closedBall z₀ R_fl ⊆ U`, `0 < R_fl`) with point-to-point hit
   `Φ_pre (C₀.disc.core u₀) = F z₀` — covering BOTH A-partner (`SwAlphaBody_07/08/09`) AND B-partner
   (`SwV3BGlue_06`) actual-torus docking charts — produces `(σ : Bool, Φ_flat : SmoothDiffeo4D M, d_germ > 0)`
   supported strictly inside `F '' ball z₀ R_fl` realizing the **EXACT FULL-4D FRAMED GERM**:
   `(Φ_pre.trans Φ_flat) (C₀.disc.extMap (euc2ProdToEuc4 (u₀.1, 0) + x)) = F (z₀ + cdxAstraV3B_normalFlip σ x)`
   for all `x ∈ ball 0 d_germ` (preserving the 2D core AND 1st normal coordinate identically, flipping
   only `v 1` via `swRSpliceReflY2D (!σ)`!).
2. **`swMultiGlue04_multiCrossing_pointHits_to_fullFramed_pushedDocks`**:
   Self-hit-safe simultaneous `Fin k` source-local realization on ONE `SmoothCap4D b` across ALL
   mixed A+B crossings of a branch: chains Theorem 1 + `CdxSolV3B_14.cdxSolV3B_expand_regular_dock` +
   arbitrary per-crossing finger pushes `Φ_push i` (e.g., `SwAlphaBody_08` A-partner 2-hit finger AND
   `SwV3BGlue_06` B-partner actual-torus finger!) inside ONE single
   `CdxSolV3B_16.cdxSolV3B_source_local_fullFrame_push` call, emitting ONE `D : SmoothCap4D b` with:
   - literal full-`ClosedD2` 4D framing on EVERY pushed dock and EVERY `#235` exit rim:
     `D.disc.extMap (euc2ProdToEuc4 ((u₀ i).1 + k_exp i • u, v.1)) = Φ_push i (F i (z₀ i + euc2ProdToEuc4 (u, swRSpliceReflY2D (!σ i) (scale i • v.1))))`,
   - exact outer collar preservation (`2 * a i ≤ ‖p.1 - (u₀ i).1‖ → D.disc.framing p = C₀.disc.framing p`),
   - exact range containment `range D.disc.framing ⊆ range C₀.disc.framing ∪ ⋃ i, (S_pre i ∪ F i '' closedBall (z₀ i) (R i) ∪ S_push i)`!
3. **`swMultiGlue04_zeroWallHit_puncturedBase_to_V3BPreInvariants`**:
   For ANY `C' : SmoothCap4D b` whose punctured open base `{u | ‖u‖ < 1 ∧ ∀ j, δ j ≤ ‖u - u_p j‖}`
   is 100% `Z_wall`-free across full `ClosedD2` (e.g., `Z_wall = v6StepDKbB Qv` on the `#429/#432`
   unified zero-wall-hit A+B actual-torus route via `SwP1LinkB_02` / `SwAlphaBody_09` exterior gate!),
   immediately discharges ALL THREE `V3B` pre-puncture invariants (`hOuter_pre`, full-`ClosedD2`
   `hFiber_pre`, and `hPath_pre`) via `Sub24Seal_03` at `m = 0`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Normal-Flip / `swRSpliceReflY2D` Exact Identity & Isometry -/

private lemma swMultiGlue04_normalFlip_euc2Prod (σ : Bool) (u v : Euc 2) :
    cdxAstraV3B_normalFlip σ (euc2ProdToEuc4 (u, v)) =
      euc2ProdToEuc4 (u, swRSpliceReflY2D (!σ) v) := by
  have hrel := swRSpliceReflY2D_apply (!σ) v
  cases σ
  · ext i; fin_cases i
    · rfl
    · rfl
    · change v 0 = (swRSpliceReflY2D true v) 0
      have h1 := hrel.1
      simpa only [Bool.not_false] using h1.symm
    · simpa [cdxAstraV3B_normalFlip, cdxAstraV3B_coordinateFlip, euc2ProdToEuc4, mkEuc4] using hrel.2.symm
  · ext i; fin_cases i
    · rfl
    · rfl
    · change v 0 = (swRSpliceReflY2D false v) 0
      have h1 := hrel.1
      simpa only [Bool.not_true] using h1.symm
    · change -((euc2ProdToEuc4 (u, v)) 3) = (swRSpliceReflY2D false v) 1
      have h2 := hrel.2
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h2
      rw [h2]; rfl

private lemma swMultiGlue04_normalFlip_norm (σ : Bool) (z : Euc4) :
    ‖cdxAstraV3B_normalFlip σ z‖ = ‖z‖ := by
  have hsq : ‖cdxAstraV3B_normalFlip σ z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_four]
    cases σ
    · rfl
    · change ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 + ‖z 2‖ ^ 2 + ‖-(z 3)‖ ^ 2 = _
      rw [norm_neg]
  nlinarith [norm_nonneg (cdxAstraV3B_normalFlip σ z), norm_nonneg z]

private lemma swMultiGlue04_norm_euc2Prod_le (u v : Euc 2) :
    ‖euc2ProdToEuc4 (u, v)‖ ≤ ‖u‖ + ‖v‖ := by
  have hsq : ‖euc2ProdToEuc4 (u, v)‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
    change ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 + ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 = _
    ring
  nlinarith [norm_nonneg (euc2ProdToEuc4 (u, v)), norm_nonneg u, norm_nonneg v,
    mul_nonneg (norm_nonneg u) (norm_nonneg v)]

/-! ## Section 2: Universal Regular-Chart Point-Hit → Full-4D Framed Germ Flattening -/

section UniversalGermFlatten

variable {M : Type} [MetricSpace M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- **Theorem 1 (`swMultiGlue04_universal_chart_pointHit_to_fullFramed_germ`)**:
For ANY `C₀ : SmoothCap4D b`, `u₀ : ClosedD2`, `Φ_pre : SmoothDiffeo4D M`, and ANY regular injective
4D manifold chart `(U, F)` with `closedBall z₀ R_fl ⊆ U` (`0 < R_fl`) and `Φ_pre (C₀.disc.core u₀) = F z₀`,
constructs a sign `σ : Bool`, a compactly-supported global `SmoothDiffeo4D M` `Φ_flat` supported
strictly inside `F '' ball z₀ R_fl`, and `d_germ > 0` such that for ALL `x ∈ ball (0 : Euc4) d_germ`:
`(Φ_pre.trans Φ_flat) (C₀.disc.extMap (euc2ProdToEuc4 (u₀.1, 0) + x)) = F (z₀ + cdxAstraV3B_normalFlip σ x)`! -/
theorem swMultiGlue04_universal_chart_pointHit_to_fullFramed_germ
    {L : Set M} {b : FramedDiskBoundary M L} (C₀ : SmoothCap4D b)
    (u₀ : ClosedD2) (Φ_pre : SmoothDiffeo4D M)
    {U : Set Euc4} {F : Euc4 → M} (hU_open : IsOpen U)
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F U)
    (hF_bij : ∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z))
    (hF_inj : Set.InjOn F U)
    {z₀ : Euc4} {R_fl : ℝ} (hRfl0 : 0 < R_fl) (hRoom : Metric.closedBall z₀ R_fl ⊆ U)
    (hHit : Φ_pre (C₀.disc.core u₀) = F z₀) :
    ∃ (σ : Bool) (Φ_flat : SmoothDiffeo4D M) (d_germ : ℝ),
      0 < d_germ ∧
      (∀ y : M, y ∉ F '' Metric.ball z₀ R_fl → Φ_flat y = y) ∧
      (∀ x ∈ Metric.ball (0 : Euc4) d_germ,
        (Φ_pre.trans Φ_flat) (C₀.disc.extMap (euc2ProdToEuc4 (u₀.1, 0) + x)) =
          F (z₀ + cdxAstraV3B_normalFlip σ x)) := by
  have hz₀_U : z₀ ∈ U := hRoom (Metric.mem_closedBall_self hRfl0.le)
  let ch := chartAt Euc4 (F z₀)
  let W_f : Set Euc4 := U ∩ F ⁻¹' ch.source
  have hWf_open : IsOpen W_f := hF_cd.continuousOn.isOpen_inter_preimage hU_open ch.open_source
  have hz₀_Wf : z₀ ∈ W_f := ⟨hz₀_U, mem_chart_source Euc4 _⟩
  have hF_ch_on : ContDiffOn ℝ ∞ (ch ∘ F) W_f :=
    contMDiffOn_iff_contDiffOn.mp
      ((contMDiffOn_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas _)).comp
        (hF_cd.mono Set.inter_subset_left) fun _ hz => hz.2)
  have hF_ch_cd : ContDiffAt ℝ ∞ (ch ∘ F) z₀ := hF_ch_on.contDiffAt (hWf_open.mem_nhds hz₀_Wf)
  let L_f : Euc4 ≃L[ℝ] Euc4 :=
    (LinearEquiv.ofBijective (fderiv ℝ (ch ∘ F) z₀).toLinearMap (hF_bij z₀ hz₀_U)).toContinuousLinearEquiv
  have hfd_f : HasFDerivAt (ch ∘ F) (L_f : Euc4 →L[ℝ] Euc4) z₀ := by
    have hL : (L_f : Euc4 →L[ℝ] Euc4) = fderiv ℝ (ch ∘ F) z₀ := ContinuousLinearMap.ext fun _ => rfl
    rw [hL]; exact (hF_ch_cd.differentiableAt (by simp)).hasFDerivAt
  let ph := hF_ch_cd.toOpenPartialHomeomorph (ch ∘ F) hfd_f (by simp)
  have hz₀_ph : z₀ ∈ ph.source := hF_ch_cd.mem_toOpenPartialHomeomorph_source hfd_f (by simp)
  have hph_inv_cd : ContDiffAt ℝ ∞ ph.symm (ch (F z₀)) := hF_ch_cd.to_localInverse hfd_f (by simp)
  -- `ph.symm` is `ContDiffOn ℝ ∞` on the open neighborhood `V_inv := ph.target ∩ ph.symm ⁻¹' (ph.source ∩ W_f)`:
  let V_inv : Set Euc4 := ph.target ∩ ph.symm ⁻¹' (ph.source ∩ W_f)
  have hVinv_open : IsOpen V_inv :=
    ph.continuousOn_invFun.isOpen_inter_preimage ph.open_target (ph.open_source.inter hWf_open)
  have hVinv_mem : ch (F z₀) ∈ V_inv :=
    ⟨ph.map_source hz₀_ph, by
      show ph.symm (ph z₀) ∈ ph.source ∩ W_f
      rw [ph.left_inv hz₀_ph]; exact ⟨hz₀_ph, hz₀_Wf⟩⟩
  have hph_inv_on : ContDiffOn ℝ ∞ ph.symm V_inv := by
    intro y hy
    let z : Euc4 := ph.symm y
    have hz_src : z ∈ ph.source := hy.2.1
    have hz_w : z ∈ W_f := hy.2.2
    have hphz_eq : ch (F z) = y := ph.right_inv hy.1
    have hFz_cd : ContDiffAt ℝ ∞ (ch ∘ F) z := hF_ch_on.contDiffAt (hWf_open.mem_nhds hz_w)
    have hFz_bij : Function.Bijective (fderiv ℝ (ch ∘ F) z) := by
      let chz := chartAt Euc4 (F z)
      have htr_cd : ContDiffAt ℝ ∞ (ch ∘ chz.symm) (chz (F z)) :=
        contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            (ch.open_source.mem_nhds (by rw [chz.left_inv (mem_chart_source Euc4 _)]; exact hz_w.2))).comp _
            ((contMDiffOn_symm_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
              (chz.open_target.mem_nhds (mem_chart_target Euc4 _))))
      have htri_cd : ContDiffAt ℝ ∞ (chz ∘ ch.symm) (ch (F z)) :=
        contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            (chz.open_source.mem_nhds (by rw [ch.left_inv hz_w.2]; exact mem_chart_source Euc4 _))).comp _
            ((contMDiffOn_symm_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
              (ch.open_target.mem_nhds (ch.map_source hz_w.2))))
      have hEv_tr : ((chz ∘ ch.symm) ∘ (ch ∘ chz.symm)) =ᶠ[𝓝 (chz (F z))] id := by
        have hU : chz.target ∩ chz.symm ⁻¹' ch.source ∈ 𝓝 (chz (F z)) :=
          Filter.inter_mem (chz.open_target.mem_nhds (mem_chart_target Euc4 _))
            ((chz.continuousOn_symm.continuousAt (chz.open_target.mem_nhds (mem_chart_target Euc4 _))).preimage_mem_nhds
              (ch.open_source.mem_nhds (by rw [chz.left_inv (mem_chart_source Euc4 _)]; exact hz_w.2)))
        filter_upwards [hU] with w ⟨hw1, hw2⟩
        simp only [Function.comp_apply, id_eq]; rw [ch.left_inv hw2, chz.right_inv hw1]
      have htr_bij : Function.Bijective (fderiv ℝ (ch ∘ chz.symm) (chz (F z))) := by
        have hpt : (ch ∘ chz.symm) (chz (F z)) = ch (F z) := by
          simp only [Function.comp_apply]; rw [chz.left_inv (mem_chart_source Euc4 _)]
        have hcomp : (fderiv ℝ (chz ∘ ch.symm) (ch (F z))).comp
            (fderiv ℝ (ch ∘ chz.symm) (chz (F z))) = ContinuousLinearMap.id ℝ Euc4 := by
          rw [← hpt, ← fderiv_comp _ (hpt ▸ htri_cd.differentiableAt (by simp))
            (htr_cd.differentiableAt (by simp)), hEv_tr.fderiv_eq, fderiv_id]
        have hinj : Function.Injective (fderiv ℝ (ch ∘ chz.symm) (chz (F z))) := fun u v huv => by
          have h1 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L u) hcomp
          have h2 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v) hcomp
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
          rw [← h1, ← h2, huv]
        exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
      have hEv_fw : (ch ∘ F) =ᶠ[𝓝 z] ((ch ∘ chz.symm) ∘ (chz ∘ F)) := by
        have hU : F ⁻¹' chz.source ∈ 𝓝 z :=
          (hF_cd.continuousOn.continuousAt (hU_open.mem_nhds hz_w.1)).preimage_mem_nhds
            (chz.open_source.mem_nhds (mem_chart_source Euc4 _))
        filter_upwards [hU] with w hw
        simp only [Function.comp_apply]; rw [chz.left_inv hw]
      have hchz_diff : DifferentiableAt ℝ (chz ∘ F) z :=
        (contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            (chz.open_source.mem_nhds (mem_chart_source Euc4 _))).comp z
            (hF_cd.contMDiffAt (hU_open.mem_nhds hz_w.1)))).differentiableAt (by simp)
      rw [hEv_fw.fderiv_eq, fderiv_comp z (htr_cd.differentiableAt (by simp)) hchz_diff]
      exact htr_bij.comp (hF_bij z hz_w.1)
    let Lz : Euc4 ≃L[ℝ] Euc4 :=
      (LinearEquiv.ofBijective (fderiv ℝ (ch ∘ F) z).toLinearMap hFz_bij).toContinuousLinearEquiv
    have hfdz : HasFDerivAt (ch ∘ F) (Lz : Euc4 →L[ℝ] Euc4) z := by
      have hL : (Lz : Euc4 →L[ℝ] Euc4) = fderiv ℝ (ch ∘ F) z := ContinuousLinearMap.ext fun _ => rfl
      rw [hL]; exact (hFz_cd.differentiableAt (by simp)).hasFDerivAt
    let phz := hFz_cd.toOpenPartialHomeomorph (ch ∘ F) hfdz (by simp)
    have hcd_loc : ContDiffAt ℝ ∞ phz.symm y := hphz_eq ▸ hFz_cd.to_localInverse hfdz (by simp)
    have hEv_loc : ph.symm =ᶠ[𝓝 y] phz.symm := by
      have hopen : IsOpen (ph.target ∩ (phz.target ∩ phz.symm ⁻¹' ph.source)) :=
        ph.open_target.inter (phz.continuousOn_invFun.isOpen_inter_preimage phz.open_target ph.open_source)
      have hmem : y ∈ ph.target ∩ (phz.target ∩ phz.symm ⁻¹' ph.source) :=
        ⟨hy.1, hphz_eq ▸ hFz_cd.image_mem_toOpenPartialHomeomorph_target hfdz (by simp), by
          rw [← hphz_eq]; show phz.symm (phz z) ∈ ph.source
          rw [phz.left_inv (hFz_cd.mem_toOpenPartialHomeomorph_source hfdz (by simp))]; exact hz_src⟩
      filter_upwards [hopen.mem_nhds hmem] with w ⟨_, hw_t, hw_s⟩
      have h1 : ph (phz.symm w) = w :=
        (congrFun (hF_ch_cd.toOpenPartialHomeomorph_coe hfd_f (by simp)) _).trans
          ((congrFun (hFz_cd.toOpenPartialHomeomorph_coe hfdz (by simp)) _).symm.trans (phz.right_inv hw_t))
      calc ph.symm w = ph.symm (ph (phz.symm w)) := congrArg ph.symm h1.symm
        _ = phz.symm w := ph.left_inv hw_s
    exact (hcd_loc.congr_of_eventuallyEq hEv_loc).contDiffWithinAt
  -- Local source germ `f₀ x := ph.symm (ch ((Φ_pre ∘ C₀.disc.extMap) (q₀ + x))) - z₀`:
  let q₀ : Euc4 := euc2ProdToEuc4 (u₀.1, 0)
  have hH_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ_pre ∘ C₀.disc.extMap) :=
    Φ_pre.contMDiff_fwd.comp C₀.disc.contMDiff_extMap
  have hHq₀ : (Φ_pre ∘ C₀.disc.extMap) q₀ = F z₀ := by
    change Φ_pre (C₀.disc.extMap (handleToEuc4 (u₀, ⟨0, mem_closedBall_self zero_le_one⟩))) = _
    rw [C₀.disc.extMap_eq]; exact hHit
  let g_ch : Euc4 → Euc4 := fun x => ch ((Φ_pre ∘ C₀.disc.extMap) (q₀ + x))
  let U_g : Set Euc4 := (fun x : Euc4 => (Φ_pre ∘ C₀.disc.extMap) (q₀ + x)) ⁻¹' ch.source
  have hUg_open : IsOpen U_g :=
    ch.open_source.preimage (hH_cd.continuous.comp (continuous_const.add continuous_id))
  have h0_Ug : (0 : Euc4) ∈ U_g := by
    show (Φ_pre ∘ C₀.disc.extMap) (q₀ + 0) ∈ ch.source
    rw [add_zero, hHq₀]; exact mem_chart_source Euc4 _
  have hg_ch_on : ContDiffOn ℝ ∞ g_ch U_g := by
    have htr : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (fun x : Euc4 => q₀ + x) :=
      (contDiff_const.add contDiff_id : ContDiff ℝ ∞ (fun x : Euc4 => q₀ + x)).contMDiff
    exact contMDiffOn_iff_contDiffOn.mp
      ((contMDiffOn_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas _)).comp
        (hH_cd.comp htr).contMDiffOn fun _ hx => hx)
  have hg_ch_cd : ContDiffAt ℝ ∞ g_ch 0 := hg_ch_on.contDiffAt (hUg_open.mem_nhds h0_Ug)
  have hg_ch0 : g_ch 0 = ch (F z₀) := by dsimp only [g_ch]; rw [add_zero, hHq₀]
  have hH_bij : Function.Bijective (fderiv ℝ g_ch 0) := by
    have h1 : fderiv ℝ g_ch 0 = fderiv ℝ (ch ∘ (Φ_pre ∘ C₀.disc.extMap)) q₀ := by
      have hD_H : DifferentiableAt ℝ (ch ∘ (Φ_pre ∘ C₀.disc.extMap)) ((fun x : Euc4 => q₀ + x) 0) := by
        dsimp only; rw [add_zero]
        exact (contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            (ch.open_source.mem_nhds (by rw [hHq₀]; exact mem_chart_source Euc4 _))).comp q₀
            hH_cd.contMDiffAt)).differentiableAt (by simp)
      have hD_tr : DifferentiableAt ℝ (fun x : Euc4 => q₀ + x) 0 :=
        ((contDiff_const.add contDiff_id : ContDiff ℝ ∞ (fun x : Euc4 => q₀ + x)).differentiable (by simp) 0)
      have hid : fderiv ℝ (fun x : Euc4 => q₀ + x) 0 = ContinuousLinearMap.id ℝ Euc4 := by
        simpa using (hasFDerivAt_id (0 : Euc4)).const_add q₀ |>.fderiv
      change fderiv ℝ ((ch ∘ (Φ_pre ∘ C₀.disc.extMap)) ∘ (fun x : Euc4 => q₀ + x)) 0 = _
      rw [fderiv_comp (0 : Euc4) hD_H hD_tr, add_zero, hid, ContinuousLinearMap.comp_id]
    rw [h1]
    let ch₀ := chartAt Euc4 (C₀.disc.extMap q₀)
    have hC0_bij := C₀.bij_fderiv (u₀, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hΦ_ch : ContDiffAt ℝ ∞ (ch ∘ Φ_pre ∘ ch₀.symm) (ch₀ (C₀.disc.extMap q₀)) :=
      contMDiffAt_iff_contDiffAt.mp
        ((((contMDiffOn_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (ch.open_source.mem_nhds (by
            rw [ch₀.left_inv (mem_chart_source Euc4 _)]
            change (Φ_pre ∘ C₀.disc.extMap) q₀ ∈ ch.source
            rw [hHq₀]; exact mem_chart_source Euc4 _))).comp _
          Φ_pre.contMDiff_fwd.contMDiffAt).comp _
          ((contMDiffOn_symm_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            (ch₀.open_target.mem_nhds (mem_chart_target Euc4 _))))
    have hΦinv_ch : ContDiffAt ℝ ∞ (ch₀ ∘ Φ_pre.toHomeomorph.symm ∘ ch.symm) (ch (F z₀)) :=
      contMDiffAt_iff_contDiffAt.mp
        ((((contMDiffOn_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (ch₀.open_source.mem_nhds (by
            have : Φ_pre.toHomeomorph.symm (ch.symm (ch (F z₀))) = C₀.disc.extMap q₀ := by
              rw [ch.left_inv (mem_chart_source Euc4 _), ← hHq₀]; exact Φ_pre.toHomeomorph.symm_apply_apply _
            rw [this]; exact mem_chart_source Euc4 _))).comp _
          Φ_pre.contMDiff_bwd.contMDiffAt).comp _
          ((contMDiffOn_symm_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            (ch.open_target.mem_nhds (mem_chart_target Euc4 _))))
    have hEv_id : ((ch₀ ∘ Φ_pre.toHomeomorph.symm ∘ ch.symm) ∘ (ch ∘ Φ_pre ∘ ch₀.symm)) =ᶠ[𝓝 (ch₀ (C₀.disc.extMap q₀))] id := by
      have hU : ch₀.target ∩ ch₀.symm ⁻¹' (Φ_pre ⁻¹' ch.source) ∈ 𝓝 (ch₀ (C₀.disc.extMap q₀)) :=
        Filter.inter_mem (ch₀.open_target.mem_nhds (mem_chart_target Euc4 _))
          ((ch₀.continuousOn_symm.continuousAt (ch₀.open_target.mem_nhds (mem_chart_target Euc4 _))).preimage_mem_nhds
            (Φ_pre.continuous.continuousAt.preimage_mem_nhds
              (ch.open_source.mem_nhds (by
                rw [ch₀.left_inv (mem_chart_source Euc4 _)]
                change (Φ_pre ∘ C₀.disc.extMap) q₀ ∈ ch.source
                rw [hHq₀]; exact mem_chart_source Euc4 _))))
      filter_upwards [hU] with w ⟨hw1, hw2⟩
      simp only [Function.comp_apply, id_eq]
      rw [ch.left_inv hw2, Φ_pre.toHomeomorph.symm_apply_apply, ch₀.right_inv hw1]
    have hΦ_bij : Function.Bijective (fderiv ℝ (ch ∘ Φ_pre ∘ ch₀.symm) (ch₀ (C₀.disc.extMap q₀))) := by
      have hpt : (ch ∘ Φ_pre ∘ ch₀.symm) (ch₀ (C₀.disc.extMap q₀)) = ch (F z₀) := by
        simp only [Function.comp_apply]; rw [ch₀.left_inv (mem_chart_source Euc4 _), ← hHq₀]; rfl
      have hcomp : (fderiv ℝ (ch₀ ∘ Φ_pre.toHomeomorph.symm ∘ ch.symm) (ch (F z₀))).comp
          (fderiv ℝ (ch ∘ Φ_pre ∘ ch₀.symm) (ch₀ (C₀.disc.extMap q₀))) = ContinuousLinearMap.id ℝ Euc4 := by
        rw [← hpt, ← fderiv_comp _ (hpt ▸ hΦinv_ch.differentiableAt (by simp)) (hΦ_ch.differentiableAt (by simp)),
          hEv_id.fderiv_eq, fderiv_id]
      have hinj : Function.Injective (fderiv ℝ (ch ∘ Φ_pre ∘ ch₀.symm) (ch₀ (C₀.disc.extMap q₀))) := fun u v huv => by
        have h1 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L u) hcomp
        have h2 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v) hcomp
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
        rw [← h1, ← h2, huv]
      exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    have hEv_c : (ch ∘ (Φ_pre ∘ C₀.disc.extMap)) =ᶠ[𝓝 q₀] ((ch ∘ Φ_pre ∘ ch₀.symm) ∘ (ch₀ ∘ C₀.disc.extMap)) := by
      have hU : C₀.disc.extMap ⁻¹' ch₀.source ∈ 𝓝 q₀ :=
        C₀.disc.contMDiff_extMap.continuous.continuousAt.preimage_mem_nhds
          (ch₀.open_source.mem_nhds (mem_chart_source Euc4 _))
      filter_upwards [hU] with w hw
      simp only [Function.comp_apply]; rw [ch₀.left_inv hw]
    have hC0_diff : DifferentiableAt ℝ (ch₀ ∘ C₀.disc.extMap) q₀ :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (ch₀.open_source.mem_nhds (mem_chart_source Euc4 _))).comp q₀
          C₀.disc.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
    rw [hEv_c.fderiv_eq, fderiv_comp q₀ (hΦ_ch.differentiableAt (by simp)) hC0_diff]
    exact hΦ_bij.comp hC0_bij
  let f₀ : Euc4 → Euc4 := fun x => ph.symm (g_ch x) - z₀
  let U_f0 : Set Euc4 := U_g ∩ g_ch ⁻¹' V_inv
  have hUf0_open : IsOpen U_f0 := hg_ch_on.continuousOn.isOpen_inter_preimage hUg_open hVinv_open
  have hUf0_mem : U_f0 ∈ 𝓝 (0 : Euc4) := hUf0_open.mem_nhds ⟨h0_Ug, by simpa [hg_ch0] using hVinv_mem⟩
  have hUf0_cd : ContDiffOn ℝ ∞ f₀ U_f0 :=
    (hph_inv_on.comp (hg_ch_on.mono Set.inter_subset_left) fun _ hx => hx.2).sub contDiffOn_const
  have hf₀0 : f₀ 0 = 0 := by
    dsimp only [f₀]; rw [hg_ch0]
    have hl := ph.left_inv hz₀_ph
    have hval : ph z₀ = ch (F z₀) := rfl
    rw [← hval, hl, sub_self]
  have hf₀_bij : Function.Bijective (fderiv ℝ f₀ 0) := by
    have hph_bij : Function.Bijective (fderiv ℝ ph.symm (ch (F z₀))) := by
      have hEv : (ph.symm ∘ (ch ∘ F)) =ᶠ[𝓝 z₀] id := by
        filter_upwards [ph.open_source.mem_nhds hz₀_ph] with w hw
        exact ph.left_inv hw
      have hcomp : (fderiv ℝ ph.symm (ch (F z₀))).comp (fderiv ℝ (ch ∘ F) z₀) =
          ContinuousLinearMap.id ℝ Euc4 := by
        change (fderiv ℝ ph.symm ((ch ∘ F) z₀)).comp (fderiv ℝ (ch ∘ F) z₀) = _
        rw [← fderiv_comp z₀ (hph_inv_cd.differentiableAt (by simp)) (hF_ch_cd.differentiableAt (by simp)),
          hEv.fderiv_eq, fderiv_id]
      have hsurj : Function.Surjective (fderiv ℝ ph.symm (ch (F z₀))) := fun y =>
        ⟨fderiv ℝ (ch ∘ F) z₀ y, by
          have h := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L y) hcomp
          simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using h⟩
      exact ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩
    have hf₀_fd : fderiv ℝ f₀ 0 = (fderiv ℝ ph.symm (ch (F z₀))).comp (fderiv ℝ g_ch 0) := by
      have h1 : fderiv ℝ (fun x => ph.symm (g_ch x) - z₀) 0 = fderiv ℝ (ph.symm ∘ g_ch) 0 := by
        simpa using ((((hg_ch0 ▸ hph_inv_cd).comp 0 hg_ch_cd).differentiableAt (by simp)).hasFDerivAt.sub_const z₀).fderiv
      rw [show f₀ = fun x => ph.symm (g_ch x) - z₀ from rfl, h1,
        fderiv_comp 0 ((hg_ch0 ▸ hph_inv_cd).differentiableAt (by simp)) (hg_ch_cd.differentiableAt (by simp)), hg_ch0]
    rw [hf₀_fd]; exact hph_bij.comp hH_bij
  -- Supported germ diffeomorphism via `CdxAstraV3B_02Y3.cdxAstraV3B_supported_source_germ`:
  obtain ⟨σ, ψ, hψ_fix, hψ_ev⟩ := cdxAstraV3B_supported_source_germ hUf0_mem hUf0_cd hf₀0 hf₀_bij hRfl0
  let h_fl0 : SmoothEucDiffeo 4 :=
    { toEquiv :=
        { toFun := fun y => z₀ + ψ.toEquiv.symm (y - z₀)
          invFun := fun y => z₀ + ψ.toEquiv (y - z₀)
          left_inv := fun y => by simp
          right_inv := fun y => by simp }
      contDiff_toFun := contDiff_const.add (ψ.contDiff_invFun.comp (contDiff_id.sub contDiff_const))
      contDiff_invFun := contDiff_const.add (ψ.contDiff_toFun.comp (contDiff_id.sub contDiff_const)) }
  have hhfl_id : ∀ y : Euc4, y ∉ Metric.ball z₀ R_fl → h_fl0.toEquiv y = y := fun y hy => by
    have hge : R_fl ≤ ‖y - z₀‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    have hinv : ψ.toEquiv.symm (y - z₀) = y - z₀ :=
      (ψ.toEquiv.symm_apply_eq).mpr (hψ_fix (y - z₀) hge).symm
    change z₀ + ψ.toEquiv.symm (y - z₀) = y
    rw [hinv, add_sub_cancel]
  obtain ⟨Φ_flat, hΦ_on, hΦ_out, _⟩ :=
    exists_smoothDiffeo4D_of_compact_supported hU_open Metric.isOpen_ball
      (isCompact_closedBall z₀ R_fl) Metric.ball_subset_closedBall hRoom hF_cd hF_bij hF_inj h_fl0 hhfl_id
  have hEv_good : ∀ᶠ x in 𝓝 (0 : Euc4),
      ψ.toEquiv (cdxAstraV3B_normalFlip σ x) = f₀ x ∧
      (Φ_pre ∘ C₀.disc.extMap) (q₀ + x) ∈ ch.source ∧
      g_ch x ∈ ph.target ∧
      ph.symm (g_ch x) ∈ Metric.closedBall z₀ R_fl ∧
      F (ph.symm (g_ch x)) ∈ ch.source := by
    have hflip_ev : ∀ᶠ x in 𝓝 (0 : Euc4), ψ.toEquiv (cdxAstraV3B_normalFlip σ x) = f₀ x := by
      have htend : Tendsto (cdxAstraV3B_normalFlip σ) (𝓝 (0 : Euc4)) (𝓝 (0 : Euc4)) := by
        simpa using (cdxAstraV3B_normalFlip σ).continuous.tendsto (0 : Euc4)
      filter_upwards [htend.eventually hψ_ev] with x hx
      have hinv : cdxAstraV3B_normalFlip σ (cdxAstraV3B_normalFlip σ x) = x := by
        have h1 : ∀ u v : Euc 2, cdxAstraV3B_normalFlip σ (cdxAstraV3B_normalFlip σ (euc2ProdToEuc4 (u, v))) =
            euc2ProdToEuc4 (u, v) := fun u v => by
          rw [swMultiGlue04_normalFlip_euc2Prod, swMultiGlue04_normalFlip_euc2Prod, swRSpliceReflY2D_invol]
        have hx_eq : euc2ProdToEuc4 ((euc4ToEuc2Prod x).1, (euc4ToEuc2Prod x).2) = x :=
          euc2ProdToEuc4_euc4ToEuc2Prod x
        simpa only [hx_eq] using h1 (euc4ToEuc2Prod x).1 (euc4ToEuc2Prod x).2
      simpa only [Function.comp_apply, hinv] using hx
    have h1 : (fun x => (Φ_pre ∘ C₀.disc.extMap) (q₀ + x)) ⁻¹' ch.source ∈ 𝓝 (0 : Euc4) :=
      (hH_cd.continuous.comp (continuous_const.add continuous_id)).continuousAt.preimage_mem_nhds
        (ch.open_source.mem_nhds (by
          change (Φ_pre ∘ C₀.disc.extMap) (q₀ + 0) ∈ ch.source
          rw [add_zero, hHq₀]; exact mem_chart_source Euc4 _))
    have h2 : g_ch ⁻¹' ph.target ∈ 𝓝 (0 : Euc4) :=
      hg_ch_cd.continuousAt.preimage_mem_nhds
        (ph.open_target.mem_nhds (by rw [hg_ch0]; exact ph.map_source hz₀_ph))
    have h3 : (fun x => ph.symm (g_ch x)) ⁻¹' Metric.ball z₀ R_fl ∈ 𝓝 (0 : Euc4) :=
      ((hg_ch0 ▸ hph_inv_cd).continuousAt.comp hg_ch_cd.continuousAt).preimage_mem_nhds
        (Metric.isOpen_ball.mem_nhds (by
          change ph.symm (g_ch 0) ∈ Metric.ball z₀ R_fl
          have hl : ph.symm (g_ch 0) = z₀ := by rw [hg_ch0]; exact ph.left_inv hz₀_ph
          rw [hl]; exact Metric.mem_ball_self hRfl0))
    have h4 : (fun x => F (ph.symm (g_ch x))) ⁻¹' ch.source ∈ 𝓝 (0 : Euc4) := by
      have hl : ph.symm (g_ch 0) = z₀ := by rw [hg_ch0]; exact ph.left_inv hz₀_ph
      have hc1 : ContinuousAt F ((fun x => ph.symm (g_ch x)) 0) := by
        dsimp only; rw [hl]; exact hF_cd.continuousOn.continuousAt (hU_open.mem_nhds hz₀_U)
      have hc2 : ContinuousAt (fun x => ph.symm (g_ch x)) 0 :=
        (hg_ch0 ▸ hph_inv_cd).continuousAt.comp hg_ch_cd.continuousAt
      exact (ContinuousAt.comp (g := F) (f := fun x => ph.symm (g_ch x)) hc1 hc2).preimage_mem_nhds
        (ch.open_source.mem_nhds (by change F (ph.symm (g_ch 0)) ∈ ch.source; rw [hl]; exact mem_chart_source Euc4 _))
    filter_upwards [hflip_ev, h1, h2, h3, h4] with x hx1 hx2 hx3 hx4 hx5
    exact ⟨hx1, hx2, hx3, Metric.ball_subset_closedBall hx4, hx5⟩
  obtain ⟨d_germ, hd0, hdg⟩ := Metric.eventually_nhds_iff.mp hEv_good
  refine ⟨σ, Φ_flat, d_germ, hd0, hΦ_out, fun x hx => ?_⟩
  have hgd := hdg (by simpa [Metric.mem_ball, dist_zero_right] using hx)
  have hH_eq_F : (Φ_pre ∘ C₀.disc.extMap) (q₀ + x) = F (ph.symm (g_ch x)) :=
    ch.injOn hgd.2.1 hgd.2.2.2.2 (ph.right_inv hgd.2.2.1).symm
  change Φ_flat ((Φ_pre ∘ C₀.disc.extMap) (q₀ + x)) = _
  rw [hH_eq_F, hΦ_on _ hgd.2.2.2.1]
  congr 1
  change z₀ + ψ.toEquiv.symm (f₀ x) = z₀ + cdxAstraV3B_normalFlip σ x
  rw [← hgd.1, ψ.toEquiv.symm_apply_apply]

end UniversalGermFlatten

/-! ## Section 3: Simultaneous Multi-Crossing Full-Frame Pushed Dock Realization -/

section MultiCrossingFullFrameDocks

variable {M : Type} [MetricSpace M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- **Theorem 2 (`swMultiGlue04_multiCrossing_pointHits_to_fullFramed_pushedDocks`)**:
Self-hit-safe simultaneous `Fin k` source-local realization on ONE `SmoothCap4D b` across ANY mixed
A+B crossings: combines Theorem 1 + `CdxSolV3B_14.cdxSolV3B_expand_regular_dock` + arbitrary
per-crossing finger pushes `Φ_push i` (e.g., `SwAlphaBody_08` A-partner AND `SwV3BGlue_06` B-partner!)
inside ONE `CdxSolV3B_16.cdxSolV3B_source_local_fullFrame_push` call, emitting ONE `D : SmoothCap4D b`
carrying literal full-`ClosedD2` 4D framing on EVERY pushed dock and EVERY `#235` exit rim (zero
`u`-flip, exact `swRSpliceReflY2D (!σ i)` normal reflection), exact outer collar preservation, and
exact support-union range containment! -/
theorem swMultiGlue04_multiCrossing_pointHits_to_fullFramed_pushedDocks
    {L : Set M} {b : FramedDiskBoundary M L} (C₀ : SmoothCap4D b)
    {k : ℕ} (u₀ : Fin k → ClosedD2) (a : Fin k → ℝ)
    (ha0 : ∀ i, 0 < a i)
    (hInt : ∀ i, Metric.ball (u₀ i).1 (2 * a i) ⊆ OpenD2)
    (hSep : Pairwise fun i j : Fin k => Disjoint (Metric.ball (u₀ i).1 (2 * a i)) (Metric.ball (u₀ j).1 (2 * a j)))
    (U : Fin k → Set Euc4) (F : Fin k → Euc4 → M)
    (hU_open : ∀ i, IsOpen (U i))
    (hF_cd : ∀ i, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (F i) (U i))
    (hF_bij : ∀ i z, z ∈ U i → Function.Bijective (fderiv ℝ (chartAt Euc4 (F i z) ∘ F i) z))
    (hF_inj : ∀ i, Set.InjOn (F i) (U i))
    (z₀ : Fin k → Euc4) (r R rb rn : Fin k → ℝ)
    (hrb0 : ∀ i, 0 < rb i) (hrn0 : ∀ i, 0 < rn i)
    (hrfit : ∀ i, rb i + rn i ≤ r i) (hrR : ∀ i, r i < R i)
    (hRoom : ∀ i, Metric.closedBall (z₀ i) (R i) ⊆ U i)
    (Φ_pre Φ_push : Fin k → SmoothDiffeo4D M) (S_pre S_push : Fin k → Set M)
    (hSpre_cl : ∀ i, IsClosed (S_pre i)) (hSpush_cl : ∀ i, IsClosed (S_push i))
    (hSpre_fix : ∀ i y, y ∉ S_pre i → Φ_pre i y = y)
    (hSpush_fix : ∀ i y, y ∉ S_push i → Φ_push i y = y)
    (hHit : ∀ i, Φ_pre i (C₀.disc.core (u₀ i)) = F i (z₀ i))
    (hClean : ∀ i, Disjoint (S_pre i ∪ F i '' Metric.closedBall (z₀ i) (R i) ∪ S_push i) (L ∪ Set.range b.map))
    (hAnn : ∀ i (u : ClosedD2), a i / 2 ≤ ‖u.1 - (u₀ i).1‖ → ‖u.1 - (u₀ i).1‖ ≤ a i →
      C₀.disc.core u ∉ (S_pre i ∪ F i '' Metric.closedBall (z₀ i) (R i) ∪ S_push i)) :
    ∃ (D : SmoothCap4D b) (σ : Fin k → Bool) (k_exp scale : Fin k → ℝ),
      (∀ i, 0 < k_exp i ∧ k_exp i ≤ 1 ∧ 0 < scale i ∧ scale i ≤ rn i ∧ k_exp i * rb i < a i / 2) ∧
      (∀ i (u : Euc 2) (v : ClosedD2), ‖u‖ ≤ rb i →
        D.disc.extMap (euc2ProdToEuc4 ((u₀ i).1 + k_exp i • u, v.1)) =
          Φ_push i (F i (z₀ i + euc2ProdToEuc4 (u, swRSpliceReflY2D (!σ i) (scale i • v.1))))) ∧
      (∀ (u : ClosedD2), (∀ i, a i ≤ ‖u.1 - (u₀ i).1‖) → D.disc.core u = C₀.disc.core u) ∧
      (∀ p : StandardHandle, (∀ i, 2 * a i ≤ ‖(p.1 : Euc 2) - (u₀ i).1‖) → D.disc.framing p = C₀.disc.framing p) ∧
      Set.range D.disc.framing ⊆
        Set.range C₀.disc.framing ∪ ⋃ i, (S_pre i ∪ F i '' Metric.closedBall (z₀ i) (R i) ∪ S_push i) := by
  classical
  have hr0 (i : Fin k) : 0 < r i := by linarith [hrb0 i, hrn0 i, hrfit i]
  have hR0 (i : Fin k) : 0 < R i := (hr0 i).trans (hrR i)
  have hFlat_ex (i : Fin k) :=
    swMultiGlue04_universal_chart_pointHit_to_fullFramed_germ C₀ (u₀ i) (Φ_pre i)
      (hU_open i) (hF_cd i) (hF_bij i) (hF_inj i) (hR0 i) (hRoom i) (hHit i)
  choose σ Φ_flat d_germ hd0 hFlat_out hFlat_germ using hFlat_ex
  -- Shifted chart `F_sh i w := F i (z₀ i + w)` on `U_sh i := (z₀ i + ·) ⁻¹' U i`:
  let U_sh (i : Fin k) : Set Euc4 := (fun w : Euc4 => z₀ i + w) ⁻¹' U i
  let F_sh (i : Fin k) : Euc4 → M := fun w => F i (z₀ i + w)
  have hUsh_open (i : Fin k) : IsOpen (U_sh i) := (hU_open i).preimage (continuous_const.add continuous_id)
  have hFsh_cd (i : Fin k) : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (F_sh i) (U_sh i) :=
    (hF_cd i).comp (contDiff_const.add contDiff_id : ContDiff ℝ ∞ (fun w : Euc4 => z₀ i + w)).contMDiff.contMDiffOn
      (fun _ hw => hw)
  have hFsh_bij (i : Fin k) (w : Euc4) (hw : w ∈ U_sh i) :
      Function.Bijective (fderiv ℝ (chartAt Euc4 (F_sh i w) ∘ F_sh i) w) := by
    let e := chartAt Euc4 (F_sh i w)
    have hD1 : DifferentiableAt ℝ (e ∘ F i) ((fun x : Euc4 => z₀ i + x) w) :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp (z₀ i + w)
          ((hF_cd i).contMDiffAt ((hU_open i).mem_nhds hw)))).differentiableAt (by simp)
    have hD2 : DifferentiableAt ℝ (fun x : Euc4 => z₀ i + x) w :=
      ((contDiff_const.add contDiff_id : ContDiff ℝ ∞ (fun x : Euc4 => z₀ i + x)).differentiable (by simp) w)
    have hid : fderiv ℝ (fun x : Euc4 => z₀ i + x) w = ContinuousLinearMap.id ℝ Euc4 := by
      simpa using (hasFDerivAt_id w).const_add (z₀ i) |>.fderiv
    change Function.Bijective (fderiv ℝ ((e ∘ F i) ∘ (fun x : Euc4 => z₀ i + x)) w)
    rw [fderiv_comp w hD1 hD2, hid, ContinuousLinearMap.comp_id]
    exact hF_bij i (z₀ i + w) hw
  have hFsh_inj (i : Fin k) : Set.InjOn (F_sh i) (U_sh i) := fun w₁ hw₁ w₂ hw₂ hEq =>
    add_left_cancel (hF_inj i hw₁ hw₂ hEq)
  have hRoom_sh (i : Fin k) : Metric.closedBall (0 : Euc4) (R i) ⊆ U_sh i := fun w hw => by
    apply hRoom i
    simpa [Metric.mem_closedBall, dist_eq_norm] using hw
  let ε (i : Fin k) : ℝ := min (d_germ i) (a i / 2)
  have hε0 (i : Fin k) : 0 < ε i := lt_min (hd0 i) (half_pos (ha0 i))
  choose k_exp Φ_exp hk0 hk1 hsmall hExp_eq hExp_out _ using fun i =>
    cdxSolV3B_expand_regular_dock (hUsh_open i) (hFsh_cd i) (hFsh_bij i) (hFsh_inj i)
      (hr0 i) (hrR i) (hε0 i) (hRoom_sh i)
  let S_all (i : Fin k) : Set M := S_pre i ∪ F i '' Metric.closedBall (z₀ i) (R i) ∪ S_push i
  let Φ_all (i : Fin k) : SmoothDiffeo4D M :=
    (Φ_pre i).trans ((Φ_flat i).trans ((Φ_exp i).trans (Φ_push i)))
  have hSall_cl (i : Fin k) : IsClosed (S_all i) := by
    have hBall_cl : IsClosed (F i '' Metric.closedBall (z₀ i) (R i)) :=
      ((isCompact_closedBall (z₀ i) (R i)).image_of_continuousOn
        ((hF_cd i).continuousOn.mono (hRoom i))).isClosed
    exact ((hSpre_cl i).union hBall_cl).union (hSpush_cl i)
  have hBall_sh_eq (i : Fin k) : F_sh i '' Metric.ball (0 : Euc4) (R i) = F i '' Metric.ball (z₀ i) (R i) := by
    ext y; constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨z₀ i + w, by simpa [Metric.mem_ball, dist_eq_norm] using hw, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w - z₀ i, by simpa [Metric.mem_ball, dist_eq_norm] using hw, by simp [F_sh]⟩
  have hFall_fix (i : Fin k) (y : M) (hy : y ∉ S_all i) : Φ_all i y = y := by
    have h1 : y ∉ S_pre i := fun h => hy (Or.inl (Or.inl h))
    have h2 : y ∉ F i '' Metric.ball (z₀ i) (R i) := fun h =>
      hy (Or.inl (Or.inr (Set.image_mono Metric.ball_subset_closedBall h)))
    have h3 : y ∉ S_push i := fun h => hy (Or.inr h)
    change Φ_push i (Φ_exp i (Φ_flat i (Φ_pre i y))) = y
    rw [hSpre_fix i y h1, hFlat_out i y h2, hExp_out i y (by rwa [hBall_sh_eq i]), hSpush_fix i y h3]
  obtain ⟨D, ρ, hρ, hD_fr, _, hD_core_out, hD_fr_out, hD_range⟩ :=
    cdxSolV3B_source_local_fullFrame_push C₀ (fun i => (u₀ i).1) a ha0 hInt hSep
      S_all Φ_all hSall_cl hClean hFall_fix hAnn (fun i => k_exp i * rn i) (fun i => mul_pos (hk0 i) (hrn0 i))
  let scale (i : Fin k) : ℝ := ρ i / k_exp i
  have hscale0 (i : Fin k) : 0 < scale i := div_pos (hρ i).1 (hk0 i)
  have hscale_le (i : Fin k) : scale i ≤ rn i :=
    (div_le_iff₀ (hk0 i)).mpr (by simpa only [mul_comm] using (hρ i).2.2)
  have hkrb (i : Fin k) : k_exp i * rb i < a i / 2 := by
    have hle : rb i ≤ r i := by linarith [hrfit i, hrn0 i]
    exact (mul_le_mul_of_nonneg_left hle (hk0 i).le).trans_lt ((hsmall i).trans_le (min_le_right _ _))
  refine ⟨D, σ, k_exp, scale, fun i => ⟨hk0 i, hk1 i, hscale0 i, hscale_le i, hkrb i⟩, ?_, hD_core_out, hD_fr_out, hD_range⟩
  intro i u v hu
  let z_raw : Euc4 := euc2ProdToEuc4 (u, scale i • v.1)
  have hz_raw_le : ‖z_raw‖ ≤ r i := by
    have hv : ‖scale i • v.1‖ ≤ rn i := by
      rw [norm_smul, Real.norm_of_nonneg (hscale0 i).le]
      exact (mul_le_of_le_one_right (hscale0 i).le (mem_closedBall_zero_iff.mp v.2)).trans (hscale_le i)
    exact (swMultiGlue04_norm_euc2Prod_le u (scale i • v.1)).trans ((add_le_add hu hv).trans (hrfit i))
  let z_fl : Euc4 := cdxAstraV3B_normalFlip (σ i) z_raw
  have hzfl_le : z_fl ∈ Metric.closedBall (0 : Euc4) (r i) :=
    mem_closedBall_zero_iff.mpr (by rw [swMultiGlue04_normalFlip_norm]; exact hz_raw_le)
  have hkz_lt : k_exp i • z_raw ∈ Metric.ball (0 : Euc4) (d_germ i) := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (hk0 i).le]
    exact (mul_le_mul_of_nonneg_left hz_raw_le (hk0 i).le).trans_lt ((hsmall i).trans_le (min_le_left _ _))
  have hsrc : ‖(u₀ i).1 + k_exp i • u - (u₀ i).1‖ < a i := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hk0 i).le]
    exact (mul_le_mul_of_nonneg_left hu (hk0 i).le).trans_lt ((hkrb i).trans (half_lt_self (ha0 i)))
  let q : StandardHandle :=
    (⟨(u₀ i).1 + k_exp i • u, Metric.ball_subset_closedBall (hInt i
      (Metric.mem_ball.mpr (by rw [dist_eq_norm]; linarith [ha0 i])))⟩, v)
  have hcoord : euc2ProdToEuc4 ((u₀ i).1 + k_exp i • u, ρ i • v.1) =
      euc2ProdToEuc4 ((u₀ i).1, 0) + k_exp i • z_raw := by
    have hmul : k_exp i * scale i = ρ i := by dsimp only [scale]; field_simp [(hk0 i).ne']
    ext j; fin_cases j <;> simp [z_raw, euc2ProdToEuc4, mkEuc4, smul_eq_mul, ← mul_assoc, hmul]
  change D.disc.extMap (handleToEuc4 q) = _
  rw [D.disc.extMap_eq, hD_fr i q hsrc]
  change Φ_push i (Φ_exp i ((Φ_pre i |>.trans (Φ_flat i))
    (C₀.disc.extMap (euc2ProdToEuc4 ((u₀ i).1 + k_exp i • u, ρ i • v.1))))) = _
  rw [hcoord, hFlat_germ i (k_exp i • z_raw) hkz_lt, map_smul]
  have hexp := hExp_eq i z_fl hzfl_le
  dsimp only [F_sh] at hexp
  rw [hexp, show z_fl = euc2ProdToEuc4 (u, swRSpliceReflY2D (!σ i) (scale i • v.1)) from
    swMultiGlue04_normalFlip_euc2Prod (σ i) u (scale i • v.1)]

end MultiCrossingFullFrameDocks

/-! ## Section 4: Zero-Wall-Hit Punctured Base → All 3 `V3B` Pre-Puncture Invariants -/

section ZeroWallPreInvariants

variable {M : Type} [MetricSpace M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- **Theorem 3 (`swMultiGlue04_zeroWallHit_puncturedBase_to_V3BPreInvariants`)**:
On the `#429/#432` unified zero-wall-hit A+B actual-torus route, any `C' : SmoothCap4D b` whose
punctured open base `{u' | ‖u'‖ < 1 ∧ ∀ j, δ j ≤ ‖u' - u_p j‖}` avoids `Z_wall` across full
`ClosedD2` immediately satisfies ALL THREE `V3B` pre-puncture invariants (`hOuter_pre`, full-`ClosedD2`
`hFiber_pre`, and `hPath_pre`) with zero wall patches (`m = 0`)! -/
theorem swMultiGlue04_zeroWallHit_puncturedBase_to_V3BPreInvariants
    {L : Set M} {b : FramedDiskBoundary M L} (C' : SmoothCap4D b)
    (Z_wall : Set M) {g : ℕ} {R_src : ℝ} (hRsrc1 : R_src < 1)
    (u_p : Fin g → Euc 2) (δ : Fin g → ℝ)
    (hδ0 : ∀ j, 0 < δ j) (hu_in : ∀ j, ‖u_p j‖ + δ j < R_src)
    (hu_disj : Pairwise fun j₁ j₂ : Fin g => δ j₁ + δ j₂ < ‖u_p j₁ - u_p j₂‖)
    (hClear_punc : ∀ (u' : Euc 2), ‖u'‖ < 1 → (∀ j : Fin g, δ j ≤ ‖u' - u_p j‖) →
      ∀ v : ClosedD2, C'.disc.extMap (euc2ProdToEuc4 (u', v.1)) ∉ Z_wall) :
    (∀ (u' : Euc 2) (v : ClosedD2), R_src ≤ ‖u'‖ → ‖u'‖ < 1 →
      C'.disc.extMap (euc2ProdToEuc4 (u', v.1)) ∉ Z_wall) ∧
    (∀ (u' : Euc 2), ‖u'‖ < 1 → (∀ j : Fin g, δ j ≤ ‖u' - u_p j‖) →
      ∀ v : ClosedD2,
        C'.disc.extMap (euc2ProdToEuc4 (u', v.1)) ∈ Z_wall ↔
          C'.disc.extMap (euc2ProdToEuc4 (u', 0)) ∈ Z_wall) ∧
    (∀ (u₀' u₁' : Euc 2), ‖u₀'‖ < 1 → ‖u₁'‖ < 1 →
      (∀ j : Fin g, δ j < ‖u₀' - u_p j‖) → (∀ j : Fin g, δ j < ‖u₁' - u_p j‖) →
      C'.disc.extMap (euc2ProdToEuc4 (u₀', 0)) ∉ Z_wall →
      C'.disc.extMap (euc2ProdToEuc4 (u₁', 0)) ∉ Z_wall →
      ∃ β : C(unitInterval, Euc 2), β 0 = u₀' ∧ β 1 = u₁' ∧
        ∀ s : unitInterval, ‖β s‖ < 1 ∧ (∀ j : Fin g, δ j < ‖β s - u_p j‖) ∧
          C'.disc.extMap (euc2ProdToEuc4 (β s, 0)) ∉ Z_wall) := by
  let z0 : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
  refine ⟨?_, ?_, ?_⟩
  · intro u' v hge hlt
    refine hClear_punc u' hlt (fun j => ?_) v
    have htri := norm_add_le (u' - u_p j) (u_p j); rw [sub_add_cancel] at htri
    linarith [hu_in j]
  · intro u' hlt hup v
    exact ⟨fun h => (hClear_punc u' hlt hup v h).elim,
      fun h => (hClear_punc u' hlt hup z0 h).elim⟩
  · intro u₀' u₁' h0lt h1lt h0p h1p _ _
    obtain ⟨β, hβ0, hβ1, hβok⟩ :=
      sub24Seal_puncturedDisk_path_avoiding_convex_patches (m := 0)
        u_p δ hδ0 (fun j => (hu_in j).trans hRsrc1) hu_disj
        Fin.elim0 Fin.elim0 Fin.elim0 (fun i => i.elim0) (fun i => i.elim0)
        (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
        Fin.elim0 (fun i => i.elim0) (fun i => i.elim0)
        h0lt h1lt h0p h1p (fun i => i.elim0) (fun i => i.elim0)
    exact ⟨β, hβ0, hβ1, fun s => ⟨(hβok s).1, (hβok s).2.1,
      hClear_punc (β s) (hβok s).1 (fun j => ((hβok s).2.1 j).le) z0⟩⟩

end ZeroWallPreInvariants

#print axioms swMultiGlue04_universal_chart_pointHit_to_fullFramed_germ
#print axioms swMultiGlue04_multiCrossing_pointHits_to_fullFramed_pushedDocks
#print axioms swMultiGlue04_zeroWallHit_puncturedBase_to_V3BPreInvariants

end Poincare4DModern.Core
