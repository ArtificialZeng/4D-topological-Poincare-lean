/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwBBPush_05_AutoPullback2DCoreToV3B4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1LinkA_01A_MasterChartAndStretch4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02Z1_FramedPatchDisks4D

/-!
# SwBBPush Module 07: Unified A+B Torus-Dock Pre-Hit 2D Stretch, 2-Hit Finger Push & Exact `#235` Full-Fiber Seam Framing
(`BKKPR15_16Stage4_SwarmP1AF3_SwBBPush_07_TorusDockStretchAndExactRims4D`)

Compact (`≤ 26 KB`) A/B-unified Link-A geometric closing engine built strictly on ALREADY-COMPILED
`.olean`s (`SwBBPush_01/05`, `SwP1LinkA_01A`, `CdxAstraV3B_02Z1`). Works identically for BOTH
A-partner (`SwAlphaBody_07/08/09/10`, `isB = false`) AND B-partner (`SwV3BGlue_06`, `isB = true`,
zero `v6StepDKbB` hits!) actual Stage-1 torus-docking charts `Φ_sub : U_sub → M`:

1. **`swBBPush07_centerMatch_to_framedGerm`** & **`swBBPush07_centerMatches_to_flatFramedDisks`**:
   4D IFT (`ContDiffAt.to_localInverse`) + `CdxAstraV3B_02Z1` upgrading pointwise front-door center
   matches `F_chart i (z₀ i) = C.disc.extMap (c i, 0)` on `Fin m` disjoint balls into exact flat
   framed discs with `range D.disc.framing ⊆ range C.disc.framing`.
2. **`swBBPush07_pushCap`**:
   Postcomposes any `SmoothCap4D b` with a global `SmoothDiffeo4D M` fixing `L ∪ Set.range b.map`.
3. **`swBBPush07_preHit_2DStretch_and_twoHitFinger_in_torusDock`**:
   Composes TWO zero-ODE pre-hit linear stretches (`z₁` with `R_b = 5/8, R_c = 21/32` and `z₃` with
   `R_b = 35/288, R_c = 1/8`, uniform scale `lam = 9 * ρ_s`) with `SwBBPush_01`'s conformal 2-hit
   finger push (`R = 9/8, R₁ = 35/32, r_a = 1/4, r₀ = 9/16, R_b = 9/8, R_c = 19/16`, giving exact
   `8 * R = lam⁻¹ = 9`!) into ONE compactly-supported global `SmoothDiffeo4D M` `Φ_tor` supported
   strictly inside `Φ_sub '' B_tot ⊆ Φ_sub '' U_sub` (preserving `v6StepDKbB Qv` clearance globally!).
   Maps ANY tiny flat pre-hit disc `‖u‖ ≤ d_loc` onto TWO exact round flat meridian discs
   `closedBall c_± ((35/32) * ρ_s)` while keeping `‖euc4SndCLM‖ > 17/16 > 1` everywhere else in
   `closedBall 0 d_loc`!
4. **`swBBPush07_reframe_flatMeridianDisc_to_quarterBend`**:
   Reframes any flat meridian disc `ball c_m ((35/32) * ρ_s)` via `SwBBPush_05` and builds the
   exact matching lifted `SwBBPush_01` quarter-circle exterior bend `A_bend : Cdx25B2RegularAnnulus M`
   satisfying:
   - verbatim full-4D-fiber `Sub24_08D.hRim_in` seam equality
     `A_bend.F (handleToEuc4 q.1) = C'.disc.extMap (c_m + ((17/16) * ρ_s) • q.1.1.1, q.1.2.1)`,
   - exact `#235` exterior normal-shell exit rim at `s = 3/2` (ready for `SwP1Wire_02/03`),
   - strict two-sided separation `‖euc4SndCLM (A_bend.F z)‖ < 17/16` on `1 < ‖fst z‖` (vs `≥ 17/16`
     on the kept base collar), directly discharging `Sub24_08D.hDisj_tube_base`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

private lemma swBBPush07_fst_norm_sq (z : Euc4) :
    ‖euc4FstCLM z‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have h0 : (euc4FstCLM z) 0 = z 0 := rfl
  have h1 : (euc4FstCLM z) 1 = z 1 := rfl
  rw [h0, h1]; simp only [Real.norm_eq_abs, sq_abs]

private lemma swBBPush07_snd_norm_sq (z : Euc4) :
    ‖euc4SndCLM z‖ ^ 2 = (z 2) ^ 2 + (z 3) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have h0 : (euc4SndCLM z) 0 = z 2 := rfl
  have h1 : (euc4SndCLM z) 1 = z 3 := rfl
  rw [h0, h1]; simp only [Real.norm_eq_abs, sq_abs]

/-! ## Section 1: 4D IFT Center-Match → Flat Framed Discs & Ambient Cap Push -/

section CenterMatchAndPushCap

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- **4D IFT Pointwise Center-Match → `CdxAstraV3B_02Z1` Germ**:
From pointwise agreement `F_chart z₀ = C.disc.extMap (euc2ProdToEuc4 (c, 0))` between a
`SmoothCap4D b` and ANY regular 4D chart `(U_chart, F_chart)`, builds the local `C^∞` germ `(d, A)`. -/
theorem swBBPush07_centerMatch_to_framedGerm
    {L : Set M} {b : FramedDiskBoundary M L} (C : SmoothCap4D b)
    {c : Euc 2} (hc : c ∈ OpenD2)
    {U_chart : Set Euc4} (hU_open : IsOpen U_chart)
    {F_chart : Euc4 → M}
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_chart U_chart)
    (hF_bij : ∀ z ∈ U_chart, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_chart z) ∘ F_chart) z))
    {z₀ : Euc4} (hz₀ : z₀ ∈ U_chart)
    (hEq : F_chart z₀ = C.disc.extMap (euc2ProdToEuc4 (c, 0))) :
    ∃ (d : ℝ) (A : Euc4 → Euc4),
      0 < d ∧ A 0 = 0 ∧ ContDiffOn ℝ ∞ A (Metric.ball 0 d) ∧
      Function.Bijective (fderiv ℝ A 0) ∧
      ∀ z ∈ Metric.ball 0 d, C.disc.extMap (euc2ProdToEuc4 (c, 0) + A z) = F_chart (z₀ + z) := by
  let x₀ : Euc4 := euc2ProdToEuc4 (c, 0)
  let p₀ : StandardHandle := (⟨c, Metric.ball_subset_closedBall hc⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
  let e := chartAt Euc4 (C.disc.extMap x₀)
  let f : Euc4 → Euc4 := e ∘ C.disc.extMap
  have hf_at : ContDiffAt ℝ ∞ f x₀ :=
    contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (C.disc.extMap x₀))).contMDiffAt
        (e.open_source.mem_nhds (mem_chart_source Euc4 (C.disc.extMap x₀)))).comp x₀
        C.disc.contMDiff_extMap.contMDiffAt)
  have hf_bij : Function.Bijective (fderiv ℝ f x₀) := C.bij_fderiv p₀
  let Lf : Euc4 ≃L[ℝ] Euc4 :=
    (LinearEquiv.ofBijective (fderiv ℝ f x₀).toLinearMap hf_bij).toContinuousLinearEquiv
  have hfd : HasFDerivAt f (Lf : Euc4 →L[ℝ] Euc4) x₀ := by
    have hLeq : (Lf : Euc4 →L[ℝ] Euc4) = fderiv ℝ f x₀ := ContinuousLinearMap.ext fun _ => rfl
    rw [hLeq]; exact (hf_at.differentiableAt (by simp)).hasFDerivAt
  let ph := hf_at.toOpenPartialHomeomorph f hfd (by simp)
  have hx₀_src : x₀ ∈ ph.source := hf_at.mem_toOpenPartialHomeomorph_source hfd (by simp)
  have hloc_cd : ContDiffAt ℝ ∞ ph.symm (f x₀) := hf_at.to_localInverse hfd (by simp)
  let g : Euc4 → Euc4 := fun z => e (F_chart (z₀ + z))
  have hg_at : ContDiffAt ℝ ∞ g 0 := by
    have hshift : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (fun z : Euc4 => z₀ + z) 0 :=
      (contDiff_const.add contDiff_id).contMDiff.contMDiffAt
    have hF_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_chart (z₀ + 0) :=
      hF_cd.contMDiffAt (hU_open.mem_nhds (by simpa using hz₀))
    have he_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (F_chart (z₀ + 0)) :=
      (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (C.disc.extMap x₀))).contMDiffAt
        (e.open_source.mem_nhds (by rw [add_zero, hEq]; exact mem_chart_source Euc4 (C.disc.extMap x₀)))
    exact contMDiffAt_iff_contDiffAt.mp ((he_at.comp (z₀ + 0) hF_at).comp 0 hshift)
  have hg0 : g 0 = f x₀ := by simp [g, f, x₀, hEq]
  let A : Euc4 → Euc4 := fun z => ph.symm (g z) - x₀
  have hA0 : A 0 = 0 := by
    dsimp only [A]
    have h1 : ph.symm (f x₀) = x₀ := ph.left_inv hx₀_src
    rw [hg0, h1, sub_self]
  have hA_at : ContDiffAt ℝ ∞ A 0 := ((by rw [hg0]; exact hloc_cd : ContDiffAt ℝ ∞ ph.symm (g 0)).comp 0 hg_at).sub
    contDiffAt_const
  have hS1_nhds : {z : Euc4 | z₀ + z ∈ U_chart} ∈ 𝓝 (0 : Euc4) :=
    (hU_open.preimage (continuous_const.add continuous_id)).mem_nhds (by simpa using hz₀)
  have hS2_nhds : {z : Euc4 | F_chart (z₀ + z) ∈ e.source} ∈ 𝓝 (0 : Euc4) := by
    have hcont : ContinuousAt (fun z : Euc4 => F_chart (z₀ + z)) 0 :=
      (hF_cd.continuousOn.continuousAt (hU_open.mem_nhds (by simpa using hz₀))).comp
        (continuousAt_const.add continuousAt_id)
    exact hcont.preimage_mem_nhds (e.open_source.mem_nhds (by
      rw [add_zero, hEq]; exact mem_chart_source Euc4 _))
  have hS3_nhds : g ⁻¹' ph.target ∈ 𝓝 (0 : Euc4) :=
    hg_at.continuousAt.preimage_mem_nhds (ph.open_target.mem_nhds (by rw [hg0]; exact ph.map_source hx₀_src))
  have hS4_nhds : (fun z => x₀ + A z) ⁻¹' (C.disc.extMap ⁻¹' e.source) ∈ 𝓝 (0 : Euc4) :=
    (continuousAt_const.add hA_at.continuousAt).preimage_mem_nhds
      ((e.open_source.preimage C.disc.contMDiff_extMap.continuous).mem_nhds
        (by change C.disc.extMap (x₀ + A 0) ∈ e.source; rw [hA0, add_zero]; exact mem_chart_source Euc4 _))
  -- Open interior neighborhood of `x₀` inside `C.disc.extMap ⁻¹' e.source`, where `C.bij_fderiv` makes `fderiv ℝ f x` bijective:
  have hOint_open : IsOpen ((euc4FstCLM ⁻¹' OpenD2 ∩ euc4SndCLM ⁻¹' OpenD2) ∩ (C.disc.extMap ⁻¹' e.source)) :=
    ((isOpen_ball.preimage euc4FstCLM.continuous).inter (isOpen_ball.preimage euc4SndCLM.continuous)).inter
      (e.open_source.preimage C.disc.contMDiff_extMap.continuous)
  have hf_on : ContDiffOn ℝ ∞ f (C.disc.extMap ⁻¹' e.source) :=
    contMDiffOn_iff_contDiffOn.mp
      ((contMDiffOn_of_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞)
        (IsManifold.chart_mem_maximalAtlas (C.disc.extMap x₀))).comp
        C.disc.contMDiff_extMap.contMDiffOn fun _ hz => hz)
  have hS5_nhds : (fun z => x₀ + A z) ⁻¹'
      ((euc4FstCLM ⁻¹' OpenD2 ∩ euc4SndCLM ⁻¹' OpenD2) ∩ (C.disc.extMap ⁻¹' e.source)) ∈ 𝓝 (0 : Euc4) :=
    (continuousAt_const.add hA_at.continuousAt).preimage_mem_nhds
      (hOint_open.mem_nhds ⟨⟨by
          change euc4FstCLM (x₀ + A 0) ∈ OpenD2; rw [hA0, add_zero]
          have : euc4FstCLM x₀ = c := by change (euc4ToEuc2Prod (euc2ProdToEuc4 (c, 0))).1 = c; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
          rw [this]; exact hc,
        by
          change euc4SndCLM (x₀ + A 0) ∈ OpenD2; rw [hA0, add_zero]
          have : euc4SndCLM x₀ = 0 := by change (euc4ToEuc2Prod (euc2ProdToEuc4 (c, 0))).2 = 0; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
          rw [this]; exact mem_ball_self zero_lt_one⟩,
        by change C.disc.extMap (x₀ + A 0) ∈ e.source; rw [hA0, add_zero]; exact mem_chart_source Euc4 _⟩)
  obtain ⟨d, hd0, hd_sub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (inter_mem (inter_mem (inter_mem hS1_nhds hS2_nhds) hS3_nhds) hS4_nhds) hS5_nhds)
  have hEq_ball : ∀ z ∈ Metric.ball (0 : Euc4) d, C.disc.extMap (x₀ + A z) = F_chart (z₀ + z) := fun z hz => by
    have hmem := hd_sub hz
    refine e.injOn hmem.1.2 hmem.1.1.1.2 ?_
    change e (C.disc.extMap (x₀ + A z)) = e (F_chart (z₀ + z))
    have hxA : x₀ + A z = ph.symm (g z) := by dsimp only [A]; abel
    rw [hxA]; exact ph.right_inv hmem.1.1.2
  have hA_cd : ContDiffOn ℝ ∞ A (Metric.ball (0 : Euc4) d) := by
    intro z hz
    have hmem := hd_sub hz
    let x_z : Euc4 := x₀ + A z
    have hxz_eq : x_z = ph.symm (g z) := by dsimp only [x_z, A]; abel
    have hxz_src : x_z ∈ C.disc.extMap ⁻¹' e.source := hmem.2.2
    have hf_xz : ContDiffAt ℝ ∞ f x_z :=
      hf_on.contDiffAt ((e.open_source.preimage C.disc.contMDiff_extMap.continuous).mem_nhds hxz_src)
    have hbij_xz : Function.Bijective (fderiv ℝ f x_z) := by
      let p_z : StandardHandle :=
        (⟨euc4FstCLM x_z, Metric.ball_subset_closedBall hmem.2.1.1⟩,
         ⟨euc4SndCLM x_z, Metric.ball_subset_closedBall hmem.2.1.2⟩)
      have hpz_eq : handleToEuc4 p_z = x_z := euc2ProdToEuc4_euc4ToEuc2Prod x_z
      let e_x := chartAt Euc4 (C.disc.extMap x_z)
      have hC_bij : Function.Bijective (fderiv ℝ (e_x ∘ C.disc.extMap) x_z) := by
        dsimp only [e_x]; rw [← hpz_eq]; exact C.bij_fderiv p_z
      have hCx_diff : DifferentiableAt ℝ (e_x ∘ C.disc.extMap) x_z :=
        (contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_of_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞)
            (IsManifold.chart_mem_maximalAtlas (C.disc.extMap x_z))).contMDiffAt
            (e_x.open_source.mem_nhds (mem_chart_source Euc4 _))).comp x_z
            C.disc.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
      have htr_diff : DifferentiableAt ℝ (e ∘ e_x.symm) (e_x (C.disc.extMap x_z)) :=
        (contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_of_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞)
            (IsManifold.chart_mem_maximalAtlas (C.disc.extMap x₀))).contMDiffAt
            (e.open_source.mem_nhds (by rw [e_x.left_inv (mem_chart_source Euc4 _)]; exact hxz_src))).comp
            (e_x (C.disc.extMap x_z))
            ((contMDiffOn_symm_of_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞)
              (IsManifold.chart_mem_maximalAtlas (C.disc.extMap x_z))).contMDiffAt
              (e_x.open_target.mem_nhds (mem_chart_target Euc4 _))))).differentiableAt (by simp)
      have htr_inv_diff : DifferentiableAt ℝ (e_x ∘ e.symm) (e (C.disc.extMap x_z)) :=
        (contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_of_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞)
            (IsManifold.chart_mem_maximalAtlas (C.disc.extMap x_z))).contMDiffAt
            (e_x.open_source.mem_nhds (by rw [e.left_inv hxz_src]; exact mem_chart_source Euc4 _))).comp
            (e (C.disc.extMap x_z))
            ((contMDiffOn_symm_of_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞)
              (IsManifold.chart_mem_maximalAtlas (C.disc.extMap x₀))).contMDiffAt
              (e.open_target.mem_nhds (e.map_source hxz_src))))).differentiableAt (by simp)
      have htr_ev : ((e_x ∘ e.symm) ∘ (e ∘ e_x.symm)) =ᶠ[𝓝 (e_x (C.disc.extMap x_z))] id := by
        have hT1 : e_x.target ∈ 𝓝 (e_x (C.disc.extMap x_z)) := e_x.open_target.mem_nhds (mem_chart_target Euc4 _)
        have hT2 : e_x.symm ⁻¹' e.source ∈ 𝓝 (e_x (C.disc.extMap x_z)) :=
          (e_x.continuousOn_symm.continuousAt hT1).preimage_mem_nhds
            (e.open_source.mem_nhds (by rw [e_x.left_inv (mem_chart_source Euc4 _)]; exact hxz_src))
        filter_upwards [hT1, hT2] with w hw1 hw2
        change e_x (e.symm (e (e_x.symm w))) = w
        rw [e.left_inv hw2, e_x.right_inv hw1]
      have htr_bij : Function.Bijective (fderiv ℝ (e ∘ e_x.symm) (e_x (C.disc.extMap x_z))) := by
        have hval : (e ∘ e_x.symm) (e_x (C.disc.extMap x_z)) = e (C.disc.extMap x_z) := by
          change e (e_x.symm (e_x (C.disc.extMap x_z))) = _; rw [e_x.left_inv (mem_chart_source Euc4 _)]
        have hfc := fderiv_comp (e_x (C.disc.extMap x_z)) (hval.symm ▸ htr_inv_diff) htr_diff
        rw [hval] at hfc
        have hcomp : (fderiv ℝ (e_x ∘ e.symm) (e (C.disc.extMap x_z))).comp
            (fderiv ℝ (e ∘ e_x.symm) (e_x (C.disc.extMap x_z))) = ContinuousLinearMap.id ℝ Euc4 := by
          rw [← hfc, htr_ev.fderiv_eq, fderiv_id]
        have hinj : Function.Injective (fderiv ℝ (e ∘ e_x.symm) (e_x (C.disc.extMap x_z))) := fun v₁ v₂ hv => by
          have h1 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₁) hcomp
          have h2 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₂) hcomp
          have h3 := congrArg (fderiv ℝ (e_x ∘ e.symm) (e (C.disc.extMap x_z))) hv
          simpa [ContinuousLinearMap.comp_apply] using h1.symm.trans (h3.trans h2)
        exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
      have hf_ev : f =ᶠ[𝓝 x_z] ((e ∘ e_x.symm) ∘ (e_x ∘ C.disc.extMap)) := by
        filter_upwards [(e_x.open_source.preimage C.disc.contMDiff_extMap.continuous).mem_nhds
          (mem_chart_source Euc4 _)] with w hw
        change e (C.disc.extMap w) = e (e_x.symm (e_x (C.disc.extMap w)))
        rw [e_x.left_inv hw]
      rw [hf_ev.fderiv_eq, fderiv_comp x_z htr_diff hCx_diff]
      exact htr_bij.comp hC_bij
    let Lz : Euc4 ≃L[ℝ] Euc4 :=
      (LinearEquiv.ofBijective (fderiv ℝ f x_z).toLinearMap hbij_xz).toContinuousLinearEquiv
    have hfd_z : HasFDerivAt f (Lz : Euc4 →L[ℝ] Euc4) x_z := by
      have hLeq : (Lz : Euc4 →L[ℝ] Euc4) = fderiv ℝ f x_z := ContinuousLinearMap.ext fun _ => rfl
      rw [hLeq]; exact (hf_xz.differentiableAt (by simp)).hasFDerivAt
    let ph_z := hf_xz.toOpenPartialHomeomorph f hfd_z (by simp)
    have hxz_phz : x_z ∈ ph_z.source := hf_xz.mem_toOpenPartialHomeomorph_source hfd_z (by simp)
    have hfxz_eq : f x_z = g z := by rw [hxz_eq]; exact ph.right_inv hmem.1.1.2
    have hloc_z : ContDiffAt ℝ ∞ ph_z.symm (g z) := by
      rw [← hfxz_eq]; exact hf_xz.to_localInverse hfd_z (by simp)
    have hph_ev : ph.symm =ᶠ[𝓝 (g z)] ph_z.symm := by
      have hT1 : ph.target ∈ 𝓝 (g z) := ph.open_target.mem_nhds hmem.1.1.2
      have hT2 : ph.symm ⁻¹' ph_z.source ∈ 𝓝 (g z) :=
        (ph.continuousOn_symm.continuousAt hT1).preimage_mem_nhds
          (ph_z.open_source.mem_nhds (by rw [← hxz_eq]; exact hxz_phz))
      filter_upwards [hT1, hT2] with w hw1 hw2
      have h1 : f (ph.symm w) = w := ph.right_inv hw1
      exact (ph_z.left_inv hw2).symm.trans (by change ph_z.symm (f (ph.symm w)) = ph_z.symm w; rw [h1])
    have hph_cd_z : ContDiffAt ℝ ∞ ph.symm (g z) := hloc_z.congr_of_eventuallyEq hph_ev
    have hg_z : ContDiffAt ℝ ∞ g z := by
      have hsh : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (fun w : Euc4 => z₀ + w) z :=
        (contDiff_const.add contDiff_id).contMDiff.contMDiffAt
      have hF_z : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_chart (z₀ + z) :=
        hF_cd.contMDiffAt (hU_open.mem_nhds hmem.1.1.1.1)
      have he_z : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (F_chart (z₀ + z)) :=
        (contMDiffOn_of_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞)
          (IsManifold.chart_mem_maximalAtlas (C.disc.extMap x₀))).contMDiffAt
          (e.open_source.mem_nhds hmem.1.1.1.2)
      exact contMDiffAt_iff_contDiffAt.mp ((he_z.comp (z₀ + z) hF_z).comp z hsh)
    exact ((hph_cd_z.comp z hg_z).sub contDiffAt_const).contDiffWithinAt
  have hA_bij : Function.Bijective (fderiv ℝ A 0) := by
    have hEv : (f ∘ fun z => x₀ + A z) =ᶠ[𝓝 (0 : Euc4)] g :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hd0) fun z hz => by
        change e (C.disc.extMap (x₀ + A z)) = e (F_chart (z₀ + z)); rw [hEq_ball z hz]
    have hfd_eq : (fderiv ℝ f x₀).comp (fderiv ℝ A 0) = fderiv ℝ g 0 := by
      have hshiftA : DifferentiableAt ℝ (fun z : Euc4 => x₀ + A z) 0 :=
        (hA_at.differentiableAt (by simp)).const_add x₀
      have h2 := fderiv_comp (0 : Euc4)
        (by change DifferentiableAt ℝ f (x₀ + A 0); rw [hA0, add_zero]; exact hf_at.differentiableAt (by simp))
        hshiftA
      rw [hA0, add_zero, fderiv_const_add x₀] at h2
      exact h2.symm.trans hEv.fderiv_eq
    have hg_bij : Function.Bijective (fderiv ℝ g 0) := by
      have hF_diff : DifferentiableAt ℝ (e ∘ F_chart) z₀ :=
        (contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_of_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞)
            (IsManifold.chart_mem_maximalAtlas (C.disc.extMap x₀))).contMDiffAt
            (e.open_source.mem_nhds (by rw [hEq]; exact mem_chart_source Euc4 _))).comp z₀
            (hF_cd.contMDiffAt (hU_open.mem_nhds hz₀)))).differentiableAt (by simp)
      have hsh_diff : DifferentiableAt ℝ (fun z : Euc4 => z₀ + z) 0 := differentiableAt_id.const_add z₀
      have hsh_eq : g = (e ∘ F_chart) ∘ fun z : Euc4 => z₀ + z := rfl
      rw [hsh_eq, fderiv_comp (0 : Euc4) (by change DifferentiableAt ℝ (e ∘ F_chart) (z₀ + 0); rw [add_zero]; exact hF_diff)
        hsh_diff, add_zero, fderiv_const_add z₀, fderiv_fun_id, ContinuousLinearMap.comp_id]
      have he_eq : e = chartAt Euc4 (F_chart z₀) := by dsimp only [e]; rw [hEq]
      rw [he_eq]; exact hF_bij z₀ hz₀
    have hinj : Function.Injective (fderiv ℝ A 0) := fun v₁ v₂ hv =>
      hg_bij.1 (by rw [← hfd_eq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hv])
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  exact ⟨d, A, hd0, hA0, hA_cd, hA_bij, hEq_ball⟩

/-- **Multi-Site Pointwise Center Match → Flat Framed Discs (`swBBPush07_centerMatches_to_flatFramedDisks`)**. -/
theorem swBBPush07_centerMatches_to_flatFramedDisks
    {L : Set M} {b : FramedDiskBoundary M L} (C : SmoothCap4D b)
    {m : ℕ} (c : Fin m → Euc 2) (a : Fin m → ℝ) (ha : ∀ i, 0 < a i)
    (hInt : ∀ i, Metric.ball (c i) (a i) ⊆ OpenD2)
    (hSep : Pairwise fun i j : Fin m => Disjoint (Metric.ball (c i) (a i)) (Metric.ball (c j) (a j)))
    (U_chart : Fin m → Set Euc4) (F_chart : Fin m → Euc4 → M) (z₀ : Fin m → Euc4)
    (hU_open : ∀ i, IsOpen (U_chart i))
    (hF_cd : ∀ i, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (F_chart i) (U_chart i))
    (hF_bij : ∀ i, ∀ z ∈ U_chart i,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (F_chart i z) ∘ F_chart i) z))
    (hz₀ : ∀ i, z₀ i ∈ U_chart i)
    (hEq : ∀ i, F_chart i (z₀ i) = C.disc.extMap (euc2ProdToEuc4 (c i, 0))) :
    ∃ (D : SmoothCap4D b) (σ : Fin m → Bool) (d scale : Fin m → ℝ),
      (∀ i, 0 < d i ∧ d i ≤ a i / 2 ∧ 0 < scale i ∧ scale i ≤ 1) ∧
      Set.range D.disc.framing ⊆ Set.range C.disc.framing ∧
      (∀ q : StandardHandle, (∀ i, a i ≤ ‖q.1.1 - c i‖) → D.disc.framing q = C.disc.framing q) ∧
      ∀ i (u v : Euc 2), ‖u‖ ≤ d i → ‖v‖ ≤ 1 →
        D.disc.extMap (euc2ProdToEuc4 (c i + u, v)) =
          F_chart i (z₀ i + cdxAstraV3B_coordinateFlip 0 (σ i) (euc2ProdToEuc4 (u, scale i • v))) :=
  cdxAstraV3B_prescribe_framed_patch_disks C c a ha hInt hSep
    (fun i z => F_chart i (z₀ i + z))
    (fun i => swBBPush07_centerMatch_to_framedGerm C (hInt i (Metric.mem_ball_self (ha i)))
      (hU_open i) (hF_cd i) (hF_bij i) (hz₀ i) (hEq i))

/-- Postcompose a `SmoothCap4D b` with any global `SmoothDiffeo4D M` fixing `L ∪ Set.range b.map`. -/
def swBBPush07_pushCap {L : Set M} {b : FramedDiskBoundary M L}
    (C : SmoothCap4D b) (Φ : SmoothDiffeo4D M)
    (hFix_L : ∀ y ∈ L, Φ y = y) (hFix_b : ∀ y ∈ Set.range b.map, Φ y = y) : SmoothCap4D b where
  disc :=
    { framing := ⟨fun p => Φ (C.disc.framing p), Φ.toHomeomorph.continuous.comp C.disc.framing.continuous⟩
      agrees_boundary := fun p => by
        change Φ (C.disc.framing p.1) = b.map p
        rw [C.disc.agrees_boundary p, hFix_b _ ⟨p, rfl⟩]
      disjoint_K := by
        rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hyL
        have hyL' : Φ (C.disc.framing p) ∈ L := hyL
        have hEq : Φ (C.disc.framing p) = C.disc.framing p := Φ.toHomeomorph.injective (hFix_L _ hyL')
        exact Set.disjoint_left.mp C.disc.disjoint_K ⟨p, rfl⟩ (hEq ▸ hyL')
      locally_injective := fun p => by
        obtain ⟨U, hU, hinj⟩ := C.disc.locally_injective p
        exact ⟨U, hU, fun x hx y hy h => hinj hx hy (Φ.toHomeomorph.injective h)⟩
      extMap := Φ ∘ C.disc.extMap
      contMDiff_extMap := Φ.contMDiff_fwd.comp C.disc.contMDiff_extMap
      extMap_eq := fun p => by change Φ (C.disc.extMap (handleToEuc4 p)) = Φ (C.disc.framing p); rw [C.disc.extMap_eq] }
  bij_fderiv := fun p => by
    let z := handleToEuc4 p
    let y := C.disc.extMap z
    let e₁ := chartAt Euc4 y
    let e₂ := chartAt Euc4 (Φ y)
    have hf1 : DifferentiableAt ℝ (e₁ ∘ C.disc.extMap) z :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas y)).contMDiffAt
          (e₁.open_source.mem_nhds (mem_chart_source Euc4 y))).comp z
          C.disc.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
    have hf2 : DifferentiableAt ℝ (e₂ ∘ Φ ∘ e₁.symm) (e₁ y) := by
      have he1s : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₁.symm (e₁ y) :=
        (contMDiffOn_symm_of_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞)
          (IsManifold.chart_mem_maximalAtlas y)).contMDiffAt
          (e₁.open_target.mem_nhds (mem_chart_target Euc4 y))
      have he2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₂ (Φ (e₁.symm (e₁ y))) :=
        (contMDiffOn_of_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞)
          (IsManifold.chart_mem_maximalAtlas (Φ y))).contMDiffAt
          (e₂.open_source.mem_nhds (by rw [e₁.left_inv (mem_chart_source Euc4 y)]; exact mem_chart_source Euc4 (Φ y)))
      exact (contMDiffAt_iff_contDiffAt.mp
        ((he2.comp _ (by rw [e₁.left_inv (mem_chart_source Euc4 y)]; exact Φ.contMDiff_fwd.contMDiffAt)).comp
          (e₁ y) he1s)).differentiableAt (by simp)
    have hf2_bij : Function.Bijective (fderiv ℝ (e₂ ∘ Φ ∘ e₁.symm) (e₁ y)) := by
      have hf3 : DifferentiableAt ℝ (e₁ ∘ Φ.toHomeomorph.symm ∘ e₂.symm) (e₂ (Φ y)) := by
        have he2s : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₂.symm (e₂ (Φ y)) :=
          (contMDiffOn_symm_of_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞)
            (IsManifold.chart_mem_maximalAtlas (Φ y))).contMDiffAt
            (e₂.open_target.mem_nhds (mem_chart_target Euc4 (Φ y)))
        have he1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₁ (Φ.toHomeomorph.symm (e₂.symm (e₂ (Φ y)))) :=
          (contMDiffOn_of_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞)
            (IsManifold.chart_mem_maximalAtlas y)).contMDiffAt
          (e₁.open_source.mem_nhds (by
            rw [e₂.left_inv (mem_chart_source Euc4 (Φ y)), Φ.toHomeomorph.symm_apply_apply]; exact mem_chart_source Euc4 y))
        exact (contMDiffAt_iff_contDiffAt.mp
          ((he1.comp _ (by rw [e₂.left_inv (mem_chart_source Euc4 (Φ y))]; exact Φ.contMDiff_bwd.contMDiffAt)).comp
            (e₂ (Φ y)) he2s)).differentiableAt (by simp)
      have hEv : ((e₁ ∘ Φ.toHomeomorph.symm ∘ e₂.symm) ∘ (e₂ ∘ Φ ∘ e₁.symm)) =ᶠ[𝓝 (e₁ y)] id := by
        have hS1 : e₁.target ∈ 𝓝 (e₁ y) := e₁.open_target.mem_nhds (mem_chart_target Euc4 y)
        have hS2 : (Φ ∘ e₁.symm) ⁻¹' e₂.source ∈ 𝓝 (e₁ y) :=
          (Φ.toHomeomorph.continuous.continuousAt.comp (e₁.continuousOn_symm.continuousAt hS1)).preimage_mem_nhds
            (e₂.open_source.mem_nhds (by
              change Φ (e₁.symm (e₁ y)) ∈ e₂.source
              rw [e₁.left_inv (mem_chart_source Euc4 y)]; exact mem_chart_source Euc4 (Φ y)))
        filter_upwards [hS1, hS2] with w hw1 hw2
        have hw2' : Φ (e₁.symm w) ∈ e₂.source := hw2
        change e₁ (Φ.toHomeomorph.symm (e₂.symm (e₂ (Φ (e₁.symm w))))) = w
        rw [e₂.left_inv hw2', Φ.toHomeomorph.symm_apply_apply, e₁.right_inv hw1]
      have hcomp : (fderiv ℝ (e₁ ∘ Φ.toHomeomorph.symm ∘ e₂.symm) (e₂ (Φ y))).comp
          (fderiv ℝ (e₂ ∘ Φ ∘ e₁.symm) (e₁ y)) = ContinuousLinearMap.id ℝ Euc4 := by
        have hval : (e₂ ∘ Φ ∘ e₁.symm) (e₁ y) = e₂ (Φ y) := by
          change e₂ (Φ (e₁.symm (e₁ y))) = e₂ (Φ y); rw [e₁.left_inv (mem_chart_source Euc4 y)]
        have hfc := fderiv_comp (e₁ y) (hval.symm ▸ hf3) hf2
        rw [hval] at hfc
        rw [← hfc, hEv.fderiv_eq, fderiv_id]
      have hinj : Function.Injective (fderiv ℝ (e₂ ∘ Φ ∘ e₁.symm) (e₁ y)) := fun v₁ v₂ hv => by
        have h1 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₁) hcomp
        have h2 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₂) hcomp
        have h3 := congrArg (fderiv ℝ (e₁ ∘ Φ.toHomeomorph.symm ∘ e₂.symm) (e₂ (Φ y))) hv
        simpa [ContinuousLinearMap.comp_apply] using h1.symm.trans (h3.trans h2)
      exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    have hEv_main : (e₂ ∘ (Φ ∘ C.disc.extMap)) =ᶠ[𝓝 z] ((e₂ ∘ Φ ∘ e₁.symm) ∘ (e₁ ∘ C.disc.extMap)) := by
      filter_upwards [(e₁.open_source.preimage C.disc.contMDiff_extMap.continuous).mem_nhds
        (mem_chart_source Euc4 y)] with w hw
      change e₂ (Φ (C.disc.extMap w)) = e₂ (Φ (e₁.symm (e₁ (C.disc.extMap w))))
      rw [e₁.left_inv hw]
    change Function.Bijective (fderiv ℝ (e₂ ∘ (Φ ∘ C.disc.extMap)) z)
    rw [hEv_main.fderiv_eq, fderiv_comp z hf2 hf1]
    exact hf2_bij.comp (C.bij_fderiv p)
  open_disj_bdy := by
    rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hb
    have hb' : Φ (C.disc.framing p) ∈ Set.range b.map := hb
    have hEq : Φ (C.disc.framing p) = C.disc.framing p := Φ.toHomeomorph.injective (hFix_b _ hb')
    exact Set.disjoint_left.mp C.open_disj_bdy ⟨p, hp, rfl⟩ (hEq ▸ hb')

end CenterMatchAndPushCap

/-! ## Section 2: Unified A+B Pre-Hit 2D Stretch + Conformal 2-Hit Finger Push Inside Any Torus Dock -/

section TorusDockStretchAndFinger

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private def swBBPush07Swap13 : SmoothEucDiffeo 4 where
  toEquiv :=
    { toFun := fun z => WithLp.toLp 2 ![z 0, z 3, z 2, z 1]
      invFun := fun z => WithLp.toLp 2 ![z 0, z 3, z 2, z 1]
      left_inv := fun z => by ext i; fin_cases i <;> rfl
      right_inv := fun z => by ext i; fin_cases i <;> rfl }
  contDiff_toFun :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.contDiff.comp (contDiff_pi.mpr fun i => by
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff)
  contDiff_invFun :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.contDiff.comp (contDiff_pi.mpr fun i => by
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff)

/-- **Unified A+B Pre-Hit 2D Stretch + Conformal 2-Hit Finger Push (`swBBPush07_preHit_2DStretch_and_twoHitFinger_in_torusDock`)**:
Inside ANY regular injective 4D torus-docking chart `Φ_sub : U_sub → M` on
`U_sub = {|z 0| < 3/16, |z 1| < 11/16, ‖euc4SndCLM z‖ < 2}` (covering BOTH `SwAlphaBody_08/09`
A-partner docks AND `SwV3BGlue_06` B-partner docks!), builds ONE global `SmoothDiffeo4D M` `Φ_tor`
supported strictly in `Φ_sub '' B_tot ⊆ Φ_sub '' U_sub` that maps ANY tiny flat pre-hit disc
`‖u‖ ≤ d_loc` (`ρ_s := d_loc / 64`, `pt := Φ_sub ![0, ±u 0, 9/8, u 1]`) onto:
- TWO exact round flat meridian discs `closedBall cP_σ ((35/32) * ρ_s)` and `closedBall cM_σ ((35/32) * ρ_s)`
  (with conformal scale `8 * R = lam⁻¹ = 9`!),
- and strictly into `{z ∈ U_sub | 17/16 < ‖euc4SndCLM z‖}` (hence disjoint from `modelPuncturedTorus4D`!)
  everywhere else in `closedBall 0 d_loc` outside the two round excised discs `closedBall c_± ((17/16) * ρ_s)`! -/
theorem swBBPush07_preHit_2DStretch_and_twoHitFinger_in_torusDock
    (Φ_sub : Euc4 → M)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_sub
      {z : Euc4 | |z 0| < 3 / 16 ∧ |z 1| < 11 / 16 ∧ ‖euc4SndCLM z‖ < 2})
    (hΦ_bij : ∀ z ∈ {z : Euc4 | |z 0| < 3 / 16 ∧ |z 1| < 11 / 16 ∧ ‖euc4SndCLM z‖ < 2},
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_sub z) ∘ Φ_sub) z))
    (hΦ_inj : Set.InjOn Φ_sub {z : Euc4 | |z 0| < 3 / 16 ∧ |z 1| < 11 / 16 ∧ ‖euc4SndCLM z‖ < 2})
    {d_loc : ℝ} (hd0 : 0 < d_loc) (hd64 : d_loc ≤ 1 / 64) :
    let U_sub : Set Euc4 := {z : Euc4 | |z 0| < 3 / 16 ∧ |z 1| < 11 / 16 ∧ ‖euc4SndCLM z‖ < 2}
    let B_tot : Set Euc4 := {z : Euc4 | |z 0| < 1 / 8 ∧ |z 1| < 21 / 32 ∧ |z 2| < 73 / 64 ∧ |z 3| < 19 / 16}
    let ρ_s : ℝ := d_loc / 64
    ∃ Φ_tor : SmoothDiffeo4D M,
      B_tot ⊆ U_sub ∧
      (∀ x : M, x ∉ Φ_sub '' B_tot → Φ_tor x = x) ∧
      MapsTo Φ_tor (Φ_sub '' B_tot) (Φ_sub '' B_tot) ∧
      (∀ (σ : Bool) (u : Euc 2),
        let u_s : ℝ := if σ then -u 0 else u 0
        let cP : Euc 2 := WithLp.toLp 2 ![(if σ then -(9 / 2) * ρ_s else (9 / 2) * ρ_s), 0]
        let cM : Euc 2 := WithLp.toLp 2 ![(if σ then (9 / 2) * ρ_s else -(9 / 2) * ρ_s), 0]
        let pt : M := Φ_sub (WithLp.toLp 2 ![0, u_s, 9 / 8, u 1])
        (u ∈ closedBall cP ((35 / 32) * ρ_s) →
          Φ_tor pt = Φ_sub (WithLp.toLp 2 ![0, 1 / 2, (u_s - (9 / 2) * ρ_s) / ρ_s, u 1 / ρ_s])) ∧
        (u ∈ closedBall cM ((35 / 32) * ρ_s) →
          Φ_tor pt = Φ_sub (WithLp.toLp 2 ![0, -(1 / 2), -((u_s + (9 / 2) * ρ_s) / ρ_s), u 1 / ρ_s])) ∧
        (‖u‖ ≤ d_loc → u ∉ closedBall cP ((17 / 16) * ρ_s) → u ∉ closedBall cM ((17 / 16) * ρ_s) →
          ∃ z ∈ U_sub, Φ_tor pt = Φ_sub z ∧ (17 / 16 : ℝ) < ‖euc4SndCLM z‖)) := by
  intro U_sub B_tot ρ_s
  have hρ0 : 0 < ρ_s := by dsimp only [ρ_s]; positivity
  have hρ_le : ρ_s ≤ 1 / 4096 := by dsimp only [ρ_s]; linarith
  have hlam0 : 0 < 9 * ρ_s := by positivity
  have hlam1 : 9 * ρ_s < 1 := by linarith
  have hU_open : IsOpen U_sub :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  let K_tot : Set Euc4 := {z : Euc4 | |z 0| ≤ 1 / 8 ∧ |z 1| ≤ 21 / 32 ∧ |z 2| ≤ 73 / 64 ∧ |z 3| ≤ 19 / 16}
  have hBtot_open : IsOpen B_tot :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const).inter
        ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous.abs continuous_const).inter
          (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.abs continuous_const)))
  have hKtot_cl : IsClosed K_tot :=
    (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
      ((isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const).inter
        ((isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous.abs continuous_const).inter
          (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.abs continuous_const)))
  have hKtot_cpt : IsCompact K_tot := by
    refine (isCompact_closedBall (0 : Euc4) 3).of_isClosed_subset hKtot_cl fun z hz => ?_
    rw [mem_closedBall_zero_iff]
    have hsq : ‖z‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 + (z 2) ^ 2 + (z 3) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [Real.norm_eq_abs, sq_abs]
    have h0 : (z 0) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 0), hz.1]
    have h1 : (z 1) ^ 2 ≤ (21 / 32 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 1), hz.2.1]
    have h2 : (z 2) ^ 2 ≤ (73 / 64 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 2), hz.2.2.1]
    have h3 : (z 3) ^ 2 ≤ (19 / 16 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 3), hz.2.2.2]
    nlinarith [norm_nonneg z]
  have hBK : B_tot ⊆ K_tot := fun _ h => ⟨h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.le⟩
  have hKU : K_tot ⊆ U_sub := fun z hz => by
    refine ⟨hz.1.trans_lt (by norm_num), hz.2.1.trans_lt (by norm_num), ?_⟩
    have hsq : ‖euc4SndCLM z‖ ^ 2 = (z 2) ^ 2 + (z 3) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [euc4SndCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]
    have h2 : (z 2) ^ 2 ≤ (73 / 64 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 2), hz.2.2.1]
    have h3 : (z 3) ^ 2 ≤ (19 / 16 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 3), hz.2.2.2]
    nlinarith [norm_nonneg (euc4SndCLM z)]
  -- Step 1: Pre-hit `z₁`-stretch (`lam = 9 * ρ_s`, `R_b = 5/8, R_c = 21/32`).
  obtain ⟨g₁, hg₁_keep, hg₁_fix, hg₁_lin⟩ := swP1LinkA_coord1_preWall_stretch_euc4
    (lam := 9 * ρ_s) (R_b := 5 / 8) (R_c := 21 / 32)
    (a₀ := -(1 / 16)) (b₀ := 1 / 16) (δ₀ := 1 / 16)
    (a₂ := 143 / 128) (b₂ := 145 / 128) (δ₂ := 1 / 128)
    (a₃ := -(1 / 8)) (b₃ := 1 / 8) (δ₃ := 1 / 64)
    hlam0 hlam1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  -- Step 2: Pre-hit `z₃`-stretch (`lam = 9 * ρ_s`, `R_b = 35/288, R_c = 1/8`) via `swBBPush07Swap13`.
  obtain ⟨g₃0, hg₃0_keep, hg₃0_fix, hg₃0_lin⟩ := swP1LinkA_coord1_preWall_stretch_euc4
    (lam := 9 * ρ_s) (R_b := 35 / 288) (R_c := 1 / 8)
    (a₀ := -(1 / 16)) (b₀ := 1 / 16) (δ₀ := 1 / 16)
    (a₂ := 143 / 128) (b₂ := 145 / 128) (δ₂ := 1 / 128)
    (a₃ := -(5 / 8)) (b₃ := 5 / 8) (δ₃ := 1 / 32)
    hlam0 hlam1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let g₃ : SmoothEucDiffeo 4 := (swBBPush07Swap13.trans g₃0).trans swBBPush07Swap13
  -- Step 3: Conformal `SwBBPush_01` 2-hit finger push (`8 * R = lam⁻¹ = 9`, `lam * R_b = 1/8`!).
  obtain ⟨Φ_euc, hΦe_cd, hΦe_symm, hΦe_fix, _, hΦe_pos, hΦe_neg, hΦe_out⟩ :=
    swBBPush_model2HitFingerDiffeo4D (R := 9 / 8) (R₁ := 35 / 32) (δ_v := 1 / 64) (ρ₁ := 1 / 16)
      (r_a := 1 / 4) (r₀ := 9 / 16) (R_b := 9 / 8) (R_c := 19 / 16)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let g_fin : SmoothEucDiffeo 4 := ⟨Φ_euc.toEquiv, hΦe_cd, hΦe_symm⟩
  let g_tot : SmoothEucDiffeo 4 := (g₁.trans g₃).trans g_fin
  have hg₁_id : ∀ z : Euc4, z ∉ B_tot → g₁.toEquiv z = z := fun z hz =>
    hg₁_fix z fun hs => hz ⟨abs_lt.mpr ⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩,
      hs.2.1, abs_lt.mpr ⟨by linarith [hs.2.2.1.1], by linarith [hs.2.2.1.2]⟩,
      abs_lt.mpr ⟨by linarith [hs.2.2.2.1], by linarith [hs.2.2.2.2]⟩⟩
  have hg₃_id : ∀ z : Euc4, z ∉ B_tot → g₃.toEquiv z = z := fun z hz => by
    change swBBPush07Swap13.toEquiv (g₃0.toEquiv (swBBPush07Swap13.toEquiv z)) = z
    have hfix : g₃0.toEquiv (swBBPush07Swap13.toEquiv z) = swBBPush07Swap13.toEquiv z :=
      hg₃0_fix _ fun hs => by
        have h0 : z 0 ∈ Set.Ioo (-(1 / 16) - 1 / 16) (1 / 16 + 1 / 16) := hs.1
        have h1 : |z 3| < 1 / 8 := hs.2.1
        have h2 : z 2 ∈ Set.Ioo (143 / 128 - 1 / 128) (145 / 128 + 1 / 128) := hs.2.2.1
        have h3 : z 1 ∈ Set.Ioo (-(5 / 8) - 1 / 32) (5 / 8 + 1 / 32) := hs.2.2.2
        exact hz ⟨abs_lt.mpr ⟨by linarith [h0.1], by linarith [h0.2]⟩,
          abs_lt.mpr ⟨by linarith [h3.1], by linarith [h3.2]⟩,
          abs_lt.mpr ⟨by linarith [h2.1], by linarith [h2.2]⟩, by linarith⟩
    rw [hfix]; exact swBBPush07Swap13.toEquiv.left_inv z
  have hgfin_id : ∀ z : Euc4, z ∉ B_tot → g_fin.toEquiv z = z := fun z hz =>
    (hΦe_fix z (by
      by_contra hnot; push Not at hnot
      exact hz ⟨by linarith [hnot.1], by linarith [hnot.2.1], by linarith [hnot.2.2.1], hnot.2.2.2⟩)).1
  have hgtot_id : ∀ z : Euc4, z ∉ B_tot → g_tot.toEquiv z = z := fun z hz => by
    change g_fin.toEquiv (g₃.toEquiv (g₁.toEquiv z)) = z
    rw [hg₁_id z hz, hg₃_id z hz, hgfin_id z hz]
  obtain ⟨Φ_tor, hΦ_on, hΦ_out, hΦ_maps⟩ := exists_smoothDiffeo4D_of_compact_supported
    hU_open hBtot_open hKtot_cpt hBK hKU hΦ_cd hΦ_bij hΦ_inj g_tot hgtot_id
  -- Helper lemmas for `g₃`, `g₁`, and `g₁.trans g₃`:
  have hg₃_keep : ∀ z : Euc4, (g₃.toEquiv z) 0 = z 0 ∧ (g₃.toEquiv z) 1 = z 1 ∧ (g₃.toEquiv z) 2 = z 2 := fun z => by
    have hk := hg₃0_keep (swBBPush07Swap13.toEquiv z); exact ⟨hk.1, hk.2.2, hk.2.1⟩
  have hg₃_lin : ∀ z : Euc4, z 0 ∈ Set.Icc (-(1 / 16)) (1 / 16) → |z 1| ≤ 5 / 8 →
      z 2 ∈ Set.Icc (143 / 128) (145 / 128) → |z 3| ≤ 9 * ρ_s * (35 / 288) →
      g₃.toEquiv z = WithLp.toLp 2 ![z 0, z 1, z 2, (9 * ρ_s)⁻¹ * z 3] := fun z h0 h1 h2 h3 => by
    change swBBPush07Swap13.toEquiv (g₃0.toEquiv (swBBPush07Swap13.toEquiv z)) = _
    have h0' : (swBBPush07Swap13.toEquiv z) 0 ∈ Set.Icc (-(1 / 16)) (1 / 16) := h0
    have h1' : |(swBBPush07Swap13.toEquiv z) 1| ≤ 9 * ρ_s * (35 / 288) := h3
    have h2' : (swBBPush07Swap13.toEquiv z) 2 ∈ Set.Icc (143 / 128) (145 / 128) := h2
    have h3' : (swBBPush07Swap13.toEquiv z) 3 ∈ Set.Icc (-(5 / 8)) (5 / 8) := abs_le.mp h1
    rw [hg₃0_lin _ h0' h1' h2' h3']; ext k; fin_cases k <;> rfl
  have hgst_lin : ∀ (u_s u₁ : ℝ), |u_s| ≤ 9 * ρ_s * (5 / 8) → |u₁| ≤ 9 * ρ_s * (35 / 288) →
      g₃.toEquiv (g₁.toEquiv (WithLp.toLp 2 ![0, u_s, 9 / 8, u₁])) =
        WithLp.toLp 2 ![0, u_s / (9 * ρ_s), 9 / 8, u₁ / (9 * ρ_s)] := fun u_s u₁ hus hu1 => by
    have hu1_18 : |u₁| ≤ 1 / 8 := hu1.trans (by linarith)
    have h1 : g₁.toEquiv (WithLp.toLp 2 ![0, u_s, 9 / 8, u₁]) =
        WithLp.toLp 2 ![0, (9 * ρ_s)⁻¹ * u_s, 9 / 8, u₁] :=
      hg₁_lin _ ⟨by norm_num, by norm_num⟩ hus ⟨by norm_num, by norm_num⟩ (abs_le.mp hu1_18)
    have h1_le : |(9 * ρ_s)⁻¹ * u_s| ≤ 5 / 8 := by
      rw [abs_mul, abs_inv, abs_of_pos hlam0]
      have : (9 * ρ_s)⁻¹ * (9 * ρ_s * (5 / 8)) = 5 / 8 := by field_simp [hlam0.ne']
      nlinarith [inv_pos.mpr hlam0]
    rw [h1, hg₃_lin _ ⟨by norm_num, by norm_num⟩ h1_le ⟨by norm_num, by norm_num⟩ hu1]
    ext k; fin_cases k <;> simp [div_eq_inv_mul]
  have hg₁_out : ∀ (u_s u₁ : ℝ), 9 * ρ_s * (5 / 8) < |u_s| → |u_s| < 21 / 32 → |u₁| ≤ 1 / 8 →
      5 / 8 < |(g₁.toEquiv (WithLp.toLp 2 ![0, u_s, 9 / 8, u₁])) 1| ∧
      |(g₁.toEquiv (WithLp.toLp 2 ![0, u_s, 9 / 8, u₁])) 1| < 21 / 32 := fun u_s u₁ hlo hhi hu1 => by
    let z : Euc4 := WithLp.toLp 2 ![0, u_s, 9 / 8, u₁]
    have hk := hg₁_keep z
    refine ⟨?_, ?_⟩
    · by_contra hle; push Not at hle
      let w : Euc4 := WithLp.toLp 2 ![0, 9 * ρ_s * (g₁.toEquiv z) 1, 9 / 8, u₁]
      have hw1 : |9 * ρ_s * (g₁.toEquiv z) 1| ≤ 9 * ρ_s * (5 / 8) := by
        rw [abs_mul, abs_of_pos hlam0]; nlinarith
      have hgw : g₁.toEquiv w = g₁.toEquiv z := by
        rw [hg₁_lin w ⟨by dsimp only [w]; norm_num, by dsimp only [w]; norm_num⟩ hw1
          ⟨by dsimp only [w]; norm_num, by dsimp only [w]; norm_num⟩ (abs_le.mp hu1)]
        ext i; fin_cases i
        · exact hk.1.symm
        · change (9 * ρ_s)⁻¹ * (9 * ρ_s * (g₁.toEquiv z) 1) = (g₁.toEquiv z) 1; field_simp [hlam0.ne']
        · exact hk.2.1.symm
        · exact hk.2.2.symm
      have hEq1 : w 1 = z 1 := congrArg (fun q : Euc4 => q 1) (g₁.toEquiv.injective hgw)
      change 9 * ρ_s * (g₁.toEquiv z) 1 = u_s at hEq1; linarith [hEq1 ▸ hw1]
    · by_contra hge; push Not at hge
      have hEq := g₁.toEquiv.injective (hg₁_fix (g₁.toEquiv z) (fun hs => by linarith [hs.2.1]))
      have hEq1 : (g₁.toEquiv z) 1 = u_s := congrArg (fun q : Euc4 => q 1) hEq
      rw [hEq1] at hge; linarith
  have hg₃_out : ∀ (s₂ u₁ : ℝ), |s₂| ≤ 5 / 8 → 9 * ρ_s * (35 / 288) < |u₁| → |u₁| < 1 / 8 →
      35 / 288 < |(g₃.toEquiv (WithLp.toLp 2 ![0, s₂, 9 / 8, u₁])) 3| ∧
      |(g₃.toEquiv (WithLp.toLp 2 ![0, s₂, 9 / 8, u₁])) 3| < 1 / 8 := fun s₂ u₁ hs2 hlo hhi => by
    let z : Euc4 := WithLp.toLp 2 ![0, s₂, 9 / 8, u₁]
    have hk := hg₃_keep z
    refine ⟨?_, ?_⟩
    · by_contra hle; push Not at hle
      let q : Euc4 := WithLp.toLp 2 ![0, s₂, 9 / 8, 9 * ρ_s * (g₃.toEquiv z) 3]
      have hq3 : |9 * ρ_s * (g₃.toEquiv z) 3| ≤ 9 * ρ_s * (35 / 288) := by
        rw [abs_mul, abs_of_pos hlam0]; nlinarith
      have hgq : g₃.toEquiv q = g₃.toEquiv z := by
        rw [hg₃_lin q ⟨by dsimp only [q]; norm_num, by dsimp only [q]; norm_num⟩ hs2
          ⟨by dsimp only [q]; norm_num, by dsimp only [q]; norm_num⟩ hq3]
        ext i; fin_cases i
        · exact hk.1.symm
        · exact hk.2.1.symm
        · exact hk.2.2.symm
        · change (9 * ρ_s)⁻¹ * (9 * ρ_s * (g₃.toEquiv z) 3) = (g₃.toEquiv z) 3; field_simp [hlam0.ne']
      have hEq3 : q 3 = z 3 := congrArg (fun t : Euc4 => t 3) (g₃.toEquiv.injective hgq)
      change 9 * ρ_s * (g₃.toEquiv z) 3 = u₁ at hEq3; linarith [hEq3 ▸ hq3]
    · by_contra hge; push Not at hge
      have hfix : g₃.toEquiv (g₃.toEquiv z) = g₃.toEquiv z := by
        change swBBPush07Swap13.toEquiv (g₃0.toEquiv (swBBPush07Swap13.toEquiv (g₃.toEquiv z))) = g₃.toEquiv z
        rw [hg₃0_fix _ (fun hs => by
          have h1' : |(g₃.toEquiv z) 3| < 1 / 8 := hs.2.1
          linarith)]
        exact swBBPush07Swap13.toEquiv.left_inv _
      have hEq3 : (g₃.toEquiv z) 3 = u₁ := congrArg (fun t : Euc4 => t 3) (g₃.toEquiv.injective hfix)
      rw [hEq3] at hge; linarith
  have hgtot_pres_B : ∀ z ∈ B_tot, g_tot.toEquiv z ∈ B_tot := fun z hz => by
    by_contra hnot
    exact hnot ((g_tot.toEquiv.injective (hgtot_id (g_tot.toEquiv z) hnot)).symm ▸ hz)
  refine ⟨Φ_tor, hBK.trans hKU, hΦ_out, hΦ_maps, fun σ u => ?_⟩
  intro u_s cP cM pt
  have hus_abs : |u_s| = |u 0| := by dsimp only [u_s]; cases σ <;> simp
  have hsub_P : u_s - (9 / 2) * ρ_s = if σ then -(u 0 - cP 0) else u 0 - cP 0 := by
    dsimp only [u_s, cP]; cases σ
    · simp
    · simp; ring
  have hsub_M : u_s + (9 / 2) * ρ_s = if σ then -(u 0 - cM 0) else u 0 - cM 0 := by
    dsimp only [u_s, cM]; cases σ
    · simp
    · simp; ring
  have hnorm_P : (u_s - (9 / 2) * ρ_s) ^ 2 + (u 1) ^ 2 = ‖u - cP‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hsub_P]
    simp only [cP, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, sub_zero]
    cases σ
    · simp
    · simp; ring
  have hnorm_M : (u_s + (9 / 2) * ρ_s) ^ 2 + (u 1) ^ 2 = ‖u - cM‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hsub_M]
    simp only [cM, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, sub_zero]
    cases σ
    · simp
    · simp; ring
  refine ⟨?_, ?_, ?_⟩
  · -- Top flat meridian disc `closedBall cP ((35/32) * ρ_s)`
    intro hu
    have hdu : ‖u - cP‖ ≤ (35 / 32) * ρ_s := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
    have hu0 : |u_s - (9 / 2) * ρ_s| ≤ (35 / 32) * ρ_s := by
      have h : |u 0 - cP 0| ≤ (35 / 32) * ρ_s :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u - cP) 0).trans hdu
      rw [hsub_P]; cases σ <;> simpa [abs_sub_comm] using h
    have hu1 : |u 1| ≤ (35 / 32) * ρ_s := by
      have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u - cP) 1).trans hdu
      simpa [cP] using h
    have hus_le : |u_s| ≤ 9 * ρ_s * (5 / 8) :=
      abs_le.mpr ⟨by linarith [(abs_le.mp hu0).1], by linarith [(abs_le.mp hu0).2]⟩
    have hu1_le : |u 1| ≤ 9 * ρ_s * (35 / 288) := by linarith
    have hzK : (WithLp.toLp 2 ![0, u_s, 9 / 8, u 1] : Euc4) ∈ K_tot :=
      ⟨by norm_num, hus_le.trans (by linarith), by norm_num, hu1.trans (by linarith)⟩
    rw [hΦ_on _ hzK]
    change Φ_sub (Φ_euc (g₃.toEquiv (g₁.toEquiv (WithLp.toLp 2 ![0, u_s, 9 / 8, u 1])))) = _
    rw [hgst_lin u_s (u 1) hus_le hu1_le]
    have hs2_fl : |u_s / (9 * ρ_s) - 1 / 2| ≤ (35 / 32 : ℝ) / (8 * (9 / 8)) := by
      have hEq : u_s / (9 * ρ_s) - 1 / 2 = (u_s - (9 / 2) * ρ_s) / (9 * ρ_s) := by field_simp [hρ0.ne']
      rw [hEq, abs_div, abs_of_pos hlam0, div_le_iff₀ hlam0]; linarith
    have hv2_fl : |u 1 / (9 * ρ_s)| ≤ (1 / 4) / (2 * (9 / 8)) * (9 / 8) := by
      rw [abs_div, abs_of_pos hlam0, div_le_iff₀ hlam0]; linarith
    rw [hΦe_pos _ _ hs2_fl hv2_fl]
    congr 1; ext k; fin_cases k
    · rfl
    · rfl
    · change 8 * (9 / 8) * (u_s / (9 * ρ_s) - 1 / 2) = (u_s - (9 / 2) * ρ_s) / ρ_s; field_simp [hρ0.ne']
    · change ((1 / 4 : ℝ) / (2 * (9 / 8)))⁻¹ * (u 1 / (9 * ρ_s)) = u 1 / ρ_s; field_simp [hρ0.ne']; ring
  · -- Bottom flat meridian disc `closedBall cM ((35/32) * ρ_s)`
    intro hu
    have hdu : ‖u - cM‖ ≤ (35 / 32) * ρ_s := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
    have hu0 : |u_s + (9 / 2) * ρ_s| ≤ (35 / 32) * ρ_s := by
      have h : |u 0 - cM 0| ≤ (35 / 32) * ρ_s :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u - cM) 0).trans hdu
      rw [hsub_M]; cases σ <;> simpa [abs_sub_comm] using h
    have hu1 : |u 1| ≤ (35 / 32) * ρ_s := by
      have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u - cM) 1).trans hdu
      simpa [cM] using h
    have hus_le : |u_s| ≤ 9 * ρ_s * (5 / 8) :=
      abs_le.mpr ⟨by linarith [(abs_le.mp hu0).1], by linarith [(abs_le.mp hu0).2]⟩
    have hu1_le : |u 1| ≤ 9 * ρ_s * (35 / 288) := by linarith
    have hzK : (WithLp.toLp 2 ![0, u_s, 9 / 8, u 1] : Euc4) ∈ K_tot :=
      ⟨by norm_num, hus_le.trans (by linarith), by norm_num, hu1.trans (by linarith)⟩
    rw [hΦ_on _ hzK]
    change Φ_sub (Φ_euc (g₃.toEquiv (g₁.toEquiv (WithLp.toLp 2 ![0, u_s, 9 / 8, u 1])))) = _
    rw [hgst_lin u_s (u 1) hus_le hu1_le]
    have hs2_fl : |u_s / (9 * ρ_s) + 1 / 2| ≤ (35 / 32 : ℝ) / (8 * (9 / 8)) := by
      have hEq : u_s / (9 * ρ_s) + 1 / 2 = (u_s + (9 / 2) * ρ_s) / (9 * ρ_s) := by field_simp [hρ0.ne']
      rw [hEq, abs_div, abs_of_pos hlam0, div_le_iff₀ hlam0]; linarith
    have hv2_fl : |u 1 / (9 * ρ_s)| ≤ (1 / 4) / (2 * (9 / 8)) * (9 / 8) := by
      rw [abs_div, abs_of_pos hlam0, div_le_iff₀ hlam0]; linarith
    rw [hΦe_neg _ _ hs2_fl hv2_fl]
    congr 1; ext k; fin_cases k
    · rfl
    · rfl
    · change -(8 * (9 / 8) * (u_s / (9 * ρ_s) + 1 / 2)) = -((u_s + (9 / 2) * ρ_s) / ρ_s); field_simp [hρ0.ne']
    · change ((1 / 4 : ℝ) / (2 * (9 / 8)))⁻¹ * (u 1 / (9 * ρ_s)) = u 1 / ρ_s; field_simp [hρ0.ne']; ring
  · -- Everywhere else in `‖u‖ ≤ d_loc` outside `closedBall cP/cM ((17/16) * ρ_s)`: `17/16 < ‖euc4SndCLM z‖`!
    intro hu_le hnP hnM
    have hu0_d : |u_s| ≤ d_loc := hus_abs ▸ (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 0).trans hu_le
    have hu1_d : |u 1| ≤ d_loc := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 1).trans hu_le
    have hzB : (WithLp.toLp 2 ![0, u_s, 9 / 8, u 1] : Euc4) ∈ B_tot :=
      ⟨by norm_num, hu0_d.trans_lt (by linarith), by norm_num, hu1_d.trans_lt (by linarith)⟩
    refine ⟨g_tot.toEquiv (WithLp.toLp 2 ![0, u_s, 9 / 8, u 1]), hKU (hBK (hgtot_pres_B _ hzB)),
      hΦ_on _ (hBK hzB), ?_⟩
    have hgtP : (17 / 16) * ρ_s < ‖u - cP‖ := by
      rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hnP; exact hnP
    have hgtM : (17 / 16) * ρ_s < ‖u - cM‖ := by
      rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hnM; exact hnM
    by_cases h1 : |u_s| ≤ 9 * ρ_s * (5 / 8)
    · by_cases h3 : |u 1| ≤ 9 * ρ_s * (35 / 288)
      · change (17 / 16 : ℝ) < ‖euc4SndCLM (Φ_euc (g₃.toEquiv (g₁.toEquiv _)))‖
        rw [hgst_lin u_s (u 1) h1 h3]
        -- Check whether inside the `(35/32)*ρ_s` linear discs or outside via `hΦe_out`:
        by_cases hInP : ‖u - cP‖ ≤ (35 / 32) * ρ_s
        · have hs2_fl : |u_s / (9 * ρ_s) - 1 / 2| ≤ (35 / 32 : ℝ) / (8 * (9 / 8)) := by
            have hu0 : |u_s - (9 / 2) * ρ_s| ≤ (35 / 32) * ρ_s := by
              have h : |u 0 - cP 0| ≤ (35 / 32) * ρ_s :=
                (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u - cP) 0).trans hInP
              rw [hsub_P]; cases σ <;> simpa [abs_sub_comm] using h
            have hEq : u_s / (9 * ρ_s) - 1 / 2 = (u_s - (9 / 2) * ρ_s) / (9 * ρ_s) := by field_simp [hρ0.ne']
            rw [hEq, abs_div, abs_of_pos hlam0, div_le_iff₀ hlam0]; linarith
          have hv2_fl : |u 1 / (9 * ρ_s)| ≤ (1 / 4) / (2 * (9 / 8)) * (9 / 8) := by
            rw [abs_div, abs_of_pos hlam0, div_le_iff₀ hlam0]; linarith
          rw [hΦe_pos _ _ hs2_fl hv2_fl]
          have hsq : ‖euc4SndCLM (WithLp.toLp 2 ![(0 : ℝ), 1 / 2, 8 * (9 / 8) * (u_s / (9 * ρ_s) - 1 / 2),
              ((1 / 4) / (2 * (9 / 8)))⁻¹ * (u 1 / (9 * ρ_s))])‖ ^ 2 = ‖u - cP‖ ^ 2 / ρ_s ^ 2 := by
            rw [swBBPush07_snd_norm_sq, ← hnorm_P]
            change (8 * (9 / 8) * (u_s / (9 * ρ_s) - 1 / 2)) ^ 2 +
                (((1 / 4) / (2 * (9 / 8)))⁻¹ * (u 1 / (9 * ρ_s))) ^ 2 = _
            field_simp [hρ0.ne']; ring
          have hlt_sq : (17 / 16 : ℝ) ^ 2 < ‖u - cP‖ ^ 2 / ρ_s ^ 2 := by
            rw [lt_div_iff₀ (sq_pos_of_pos hρ0)]; nlinarith [norm_nonneg (u - cP)]
          nlinarith [norm_nonneg (euc4SndCLM (WithLp.toLp 2 ![(0 : ℝ), 1 / 2,
            8 * (9 / 8) * (u_s / (9 * ρ_s) - 1 / 2), ((1 / 4) / (2 * (9 / 8)))⁻¹ * (u 1 / (9 * ρ_s))]))]
        · by_cases hInM : ‖u - cM‖ ≤ (35 / 32) * ρ_s
          · have hs2_fl : |u_s / (9 * ρ_s) + 1 / 2| ≤ (35 / 32 : ℝ) / (8 * (9 / 8)) := by
              have hu0 : |u_s + (9 / 2) * ρ_s| ≤ (35 / 32) * ρ_s := by
                have h : |u 0 - cM 0| ≤ (35 / 32) * ρ_s :=
                  (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u - cM) 0).trans hInM
                rw [hsub_M]; cases σ <;> simpa [abs_sub_comm] using h
              have hEq : u_s / (9 * ρ_s) + 1 / 2 = (u_s + (9 / 2) * ρ_s) / (9 * ρ_s) := by field_simp [hρ0.ne']
              rw [hEq, abs_div, abs_of_pos hlam0, div_le_iff₀ hlam0]; linarith
            have hv2_fl : |u 1 / (9 * ρ_s)| ≤ (1 / 4) / (2 * (9 / 8)) * (9 / 8) := by
              rw [abs_div, abs_of_pos hlam0, div_le_iff₀ hlam0]; linarith
            rw [hΦe_neg _ _ hs2_fl hv2_fl]
            have hsq : ‖euc4SndCLM (WithLp.toLp 2 ![(0 : ℝ), -(1 / 2), -(8 * (9 / 8) * (u_s / (9 * ρ_s) + 1 / 2)),
                ((1 / 4) / (2 * (9 / 8)))⁻¹ * (u 1 / (9 * ρ_s))])‖ ^ 2 = ‖u - cM‖ ^ 2 / ρ_s ^ 2 := by
              rw [swBBPush07_snd_norm_sq, ← hnorm_M]
              change (-(8 * (9 / 8) * (u_s / (9 * ρ_s) + 1 / 2))) ^ 2 +
                  (((1 / 4) / (2 * (9 / 8)))⁻¹ * (u 1 / (9 * ρ_s))) ^ 2 = _
              field_simp [hρ0.ne']; ring
            have hlt_sq : (17 / 16 : ℝ) ^ 2 < ‖u - cM‖ ^ 2 / ρ_s ^ 2 := by
              rw [lt_div_iff₀ (sq_pos_of_pos hρ0)]; nlinarith [norm_nonneg (u - cM)]
            nlinarith [norm_nonneg (euc4SndCLM (WithLp.toLp 2 ![(0 : ℝ), -(1 / 2),
              -(8 * (9 / 8) * (u_s / (9 * ρ_s) + 1 / 2)), ((1 / 4) / (2 * (9 / 8)))⁻¹ * (u 1 / (9 * ρ_s))]))]
          · push Not at hInP hInM
            have hv2_fl : |u 1 / (9 * ρ_s)| ≤ (1 / 4) / (2 * (9 / 8)) * (9 / 8) := by
              rw [abs_div, abs_of_pos hlam0, div_le_iff₀ hlam0]; linarith
            have houtP : (35 / 32 : ℝ) ^ 2 < (8 * (9 / 8) * (u_s / (9 * ρ_s) - 1 / 2)) ^ 2 +
                (((1 / 4) / (2 * (9 / 8)))⁻¹ * (u 1 / (9 * ρ_s))) ^ 2 := by
              have hEq : (8 * (9 / 8) * (u_s / (9 * ρ_s) - 1 / 2)) ^ 2 +
                  (((1 / 4) / (2 * (9 / 8)))⁻¹ * (u 1 / (9 * ρ_s))) ^ 2 = ‖u - cP‖ ^ 2 / ρ_s ^ 2 := by
                rw [← hnorm_P]; field_simp [hρ0.ne']; ring
              rw [hEq, lt_div_iff₀ (sq_pos_of_pos hρ0)]; nlinarith [norm_nonneg (u - cP)]
            have houtM : (35 / 32 : ℝ) ^ 2 < (8 * (9 / 8) * (u_s / (9 * ρ_s) + 1 / 2)) ^ 2 +
                (((1 / 4) / (2 * (9 / 8)))⁻¹ * (u 1 / (9 * ρ_s))) ^ 2 := by
              have hEq : (8 * (9 / 8) * (u_s / (9 * ρ_s) + 1 / 2)) ^ 2 +
                  (((1 / 4) / (2 * (9 / 8)))⁻¹ * (u 1 / (9 * ρ_s))) ^ 2 = ‖u - cM‖ ^ 2 / ρ_s ^ 2 := by
                rw [← hnorm_M]; field_simp [hρ0.ne']; ring
              rw [hEq, lt_div_iff₀ (sq_pos_of_pos hρ0)]; nlinarith [norm_nonneg (u - cM)]
            have hsq := hΦe_out (u_s / (9 * ρ_s)) (u 1 / (9 * ρ_s)) hv2_fl (Or.inr houtP) (Or.inr houtM)
            have hnsq := swBBPush07_snd_norm_sq (Φ_euc (WithLp.toLp 2 ![0, u_s / (9 * ρ_s), 9 / 8, u 1 / (9 * ρ_s)]))
            nlinarith [norm_nonneg (euc4SndCLM (Φ_euc (WithLp.toLp 2 ![0, u_s / (9 * ρ_s), 9 / 8, u 1 / (9 * ρ_s)])))]
      · push Not at h3
        have h1_eq : g₁.toEquiv (WithLp.toLp 2 ![0, u_s, 9 / 8, u 1]) =
            WithLp.toLp 2 ![0, (9 * ρ_s)⁻¹ * u_s, 9 / 8, u 1] :=
          hg₁_lin _ ⟨by norm_num, by norm_num⟩ h1 ⟨by norm_num, by norm_num⟩ (abs_le.mp (hu1_d.trans (by linarith)))
        have hs2_le : |(9 * ρ_s)⁻¹ * u_s| ≤ 5 / 8 := by
          rw [abs_mul, abs_inv, abs_of_pos hlam0]
          have : (9 * ρ_s)⁻¹ * (9 * ρ_s * (5 / 8)) = 5 / 8 := by field_simp [hlam0.ne']
          nlinarith [inv_pos.mpr hlam0]
        set z_st := g₃.toEquiv (WithLp.toLp 2 ![0, (9 * ρ_s)⁻¹ * u_s, 9 / 8, u 1])
        have hk3 := hg₃_keep (WithLp.toLp 2 ![0, (9 * ρ_s)⁻¹ * u_s, 9 / 8, u 1])
        obtain ⟨h3_gt, h3_lt⟩ := hg₃_out ((9 * ρ_s)⁻¹ * u_s) (u 1) hs2_le h3 (hu1_d.trans_lt (by linarith))
        have hzst_eq : g₃.toEquiv (g₁.toEquiv (WithLp.toLp 2 ![0, u_s, 9 / 8, u 1])) =
            WithLp.toLp 2 ![0, (9 * ρ_s)⁻¹ * u_s, 9 / 8, z_st 3] := by
          rw [h1_eq]; ext k; fin_cases k
          · exact hk3.1
          · exact hk3.2.1
          · exact hk3.2.2
          · rfl
        change (17 / 16 : ℝ) < ‖euc4SndCLM (Φ_euc (g₃.toEquiv (g₁.toEquiv _)))‖
        rw [hzst_eq]
        have hv2_fl : |z_st 3| ≤ (1 / 4) / (2 * (9 / 8)) * (9 / 8) := by linarith
        have hv_sq_gt : (35 / 32 : ℝ) ^ 2 < (((1 / 4) / (2 * (9 / 8)))⁻¹ * z_st 3) ^ 2 := by
          have h9 : ((1 / 4 : ℝ) / (2 * (9 / 8)))⁻¹ = 9 := by norm_num
          rw [h9, mul_pow, ← sq_abs (z_st 3)]; nlinarith [abs_nonneg (z_st 3)]
        have hsq := hΦe_out ((9 * ρ_s)⁻¹ * u_s) (z_st 3) hv2_fl
          (Or.inr (by nlinarith [sq_nonneg (8 * (9 / 8) * ((9 * ρ_s)⁻¹ * u_s - 1 / 2))]))
          (Or.inr (by nlinarith [sq_nonneg (8 * (9 / 8) * ((9 * ρ_s)⁻¹ * u_s + 1 / 2))]))
        have hnsq := swBBPush07_snd_norm_sq (Φ_euc (WithLp.toLp 2 ![0, (9 * ρ_s)⁻¹ * u_s, 9 / 8, z_st 3]))
        nlinarith [norm_nonneg (euc4SndCLM (Φ_euc (WithLp.toLp 2 ![0, (9 * ρ_s)⁻¹ * u_s, 9 / 8, z_st 3])))]
    · push Not at h1
      set z1 := g₁.toEquiv (WithLp.toLp 2 ![0, u_s, 9 / 8, u 1])
      obtain ⟨h1_gt, _⟩ := hg₁_out u_s (u 1) h1 (hu0_d.trans_lt (by linarith)) (hu1_d.trans (by linarith))
      have hk1 := hg₁_keep (WithLp.toLp 2 ![0, u_s, 9 / 8, u 1])
      set z_st := g₃.toEquiv z1
      have hk3 := hg₃_keep z1
      have hfix : Φ_euc z_st = z_st :=
        (hΦe_fix z_st (Or.inr (Or.inl (by rw [hk3.2.1]; exact h1_gt.le)))).1
      change (17 / 16 : ℝ) < ‖euc4SndCLM (Φ_euc z_st)‖
      rw [hfix]
      have hz2 : z_st 2 = 9 / 8 := by rw [hk3.2.2, hk1.2.1]; rfl
      have hnsq := swBBPush07_snd_norm_sq z_st
      rw [hz2] at hnsq
      nlinarith [sq_nonneg (z_st 3), norm_nonneg (euc4SndCLM z_st)]

end TorusDockStretchAndFinger

/-! ## Section 3: Exact Full-Fiber Meridian Reframing ↔ Lifted Quarter-Circle Bend (`Sub24_08D.hRim_in`) -/

section ExactQuarterBendSeam

variable {M : Type} [MetricSpace M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- **Exact Flat Meridian Disc Reframing ↔ Matching `#235` Quarter-Circle Exterior Bend**:
Given ANY `C : SmoothCap4D b` (`IsClosed K`), ANY regular injective 4D torus-docking chart
`Φ_sub : U_sub → M` (`U_sub = {|z 0| < 3/16, |z 1| < 11/16, ‖euc4SndCLM z‖ < 2}`), and pure
2D-core agreement on `ball c_m ((35/32) * ρ_s)` with a flat meridian disc
`Φ_sub ![0, s₂₀, s_u * ((u 0 - c_m 0) / ρ_s), (u 1 - c_m 1) / ρ_s]` (`s_u ∈ {1, -1}`, `|s₂₀| = 1/2`),
reframes the normal fibers via `SwBBPush_05` and constructs a lifted `SwBBPush_01` quarter-circle
exterior bend `A_bend : Cdx25B2RegularAnnulus M` matching `C'` **verbatim on the FULL 4D fiber**
(`Sub24_08D.hRim_in`), landing on the exact `#235` exterior normal-shell rim at `s = 3/2`, clearing
`Z_obs` on the collar, AND satisfying strict two-sided separation `‖euc4SndCLM (A_bend.F z)‖ < 17/16`
on `1 < ‖euc4FstCLM z‖` (directly discharging `Sub24_08D.hDisj_tube_base`)! -/
theorem swBBPush07_reframe_flatMeridianDisc_to_quarterBend
    {K : Set M} (hK_cl : IsClosed K) {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    (Φ_sub : Euc4 → M)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_sub
      {z : Euc4 | |z 0| < 3 / 16 ∧ |z 1| < 11 / 16 ∧ ‖euc4SndCLM z‖ < 2})
    (hΦ_bij : ∀ z ∈ {z : Euc4 | |z 0| < 3 / 16 ∧ |z 1| < 11 / 16 ∧ ‖euc4SndCLM z‖ < 2},
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_sub z) ∘ Φ_sub) z))
    (hΦ_inj : Set.InjOn Φ_sub {z : Euc4 | |z 0| < 3 / 16 ∧ |z 1| < 11 / 16 ∧ ‖euc4SndCLM z‖ < 2})
    {c_m : Euc 2} {ρ_s R_bdy s_u s₂₀ : ℝ} (sgn_qb : Bool)
    (hρ0 : 0 < ρ_s) (hIn : ‖c_m‖ + (35 / 32) * ρ_s < R_bdy) (hRb1 : R_bdy < 1)
    (hsu : s_u = 1 ∨ s_u = -1) (hs₂₀ : |s₂₀| = 1 / 2)
    (hcore_eq : ∀ u : Euc 2, ‖u - c_m‖ < (35 / 32) * ρ_s →
      Φ_sub (WithLp.toLp 2 ![0, s₂₀, s_u * ((u 0 - c_m 0) / ρ_s), (u 1 - c_m 1) / ρ_s]) =
        C.disc.extMap (euc2ProdToEuc4 (u, 0)))
    {Z_obs : Set M} (hZ_cl : IsClosed Z_obs)
    (hZ_collar : ∀ u : ClosedD2, u.1 ∈ closedBall c_m ((69 / 64) * ρ_s) \ ball c_m ((17 / 16) * ρ_s) →
      C.disc.core u ∉ Z_obs) :
    let U_sub : Set Euc4 := {z : Euc4 | |z 0| < 3 / 16 ∧ |z 1| < 11 / 16 ∧ ‖euc4SndCLM z‖ < 2}
    let s_dir : ℝ := if sgn_qb then 1 else -1
    ∃ (C' : SmoothCap4D b) (sgn_n ε : ℝ) (ρ : Euc 2 → ℝ) (A_bend : Cdx25B2RegularAnnulus M),
      (sgn_n = 1 ∨ sgn_n = -1) ∧ 0 < ε ∧ ε ≤ 1 ∧
      ContDiff ℝ ∞ ρ ∧ (∀ u, ε ≤ ρ u ∧ ρ u ≤ 1) ∧ (∀ u, R_bdy ≤ ‖u‖ → ρ u = 1) ∧
      (∀ u : ClosedD2, C'.disc.core u = C.disc.core u) ∧
      (∀ u : ClosedD2, u.1 ∈ closedBall c_m ((69 / 64) * ρ_s) \ ball c_m ((17 / 16) * ρ_s) →
        ∀ v : ClosedD2, C'.disc.framing (u, v) ∉ Z_obs) ∧
      (∀ u : ClosedD2, (69 / 64) * ρ_s ≤ ‖u.1 - c_m‖ → ∀ v : ClosedD2,
        ∃ v' : ClosedD2, C'.disc.framing (u, v) = C.disc.framing (u, v')) ∧
      (∀ z : Euc4, (35 / 32) * ρ_s ≤ ‖euc4FstCLM z - c_m‖ →
        C'.disc.extMap z = C.disc.extMap (euc2ProdToEuc4 (euc4FstCLM z, ρ (euc4FstCLM z) • euc4SndCLM z))) ∧
      (∀ u : ClosedD2, u.1 ∈ closedBall c_m ((17 / 16) * ρ_s) → ∀ v : ClosedD2,
        C'.disc.framing (u, v) =
          Φ_sub (WithLp.toLp 2 ![sgn_n * (ε / 32) * v.1 0, s₂₀ + s_dir * (ε / 256) * v.1 1,
            s_u * ((u.1 0 - c_m 0) / ρ_s), (u.1 1 - c_m 1) / ρ_s])) ∧
      -- Exact full-4D-fiber `Sub24_08D.hRim_in` equality!
      (∀ q : attachingRegion,
        A_bend.F (handleToEuc4 q.1) =
          C'.disc.extMap (euc2ProdToEuc4 (c_m + ((17 / 16) * ρ_s) • q.1.1.1, q.1.2.1))) ∧
      -- Exact `#235` exterior normal-shell rim at `s = 3/2`!
      (∀ q : attachingRegion,
        A_bend.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          Φ_sub (euc2ProdToEuc4
            (WithLp.toLp 2 ![sgn_n * (ε / 32) * q.1.2.1 0, s₂₀ + s_dir * (1 / 64)],
             (67 / 64 + (ε / 256) * q.1.2.1 1) • WithLp.toLp 2 ![s_u * q.1.1.1 0, q.1.1.1 1]))) ∧
      -- Clean containment + `‖euc4SndCLM‖ > 1` + strict `< 17/16` two-sided separation on `1 < ‖fst z‖`!
      (∀ z ∈ cdx25B_annulus, ∃ w ∈ U_sub, A_bend.F z = Φ_sub w ∧
        |w 0| ≤ 1 / 32 ∧ |w 1 - s₂₀| ≤ 5 / 256 ∧ 1 < ‖euc4SndCLM w‖ ∧
        (1 < ‖euc4FstCLM z‖ → ‖euc4SndCLM w‖ < 17 / 16)) := by
  intro U_sub s_dir
  have hsu_sq : s_u ^ 2 = 1 := by rcases hsu with rfl | rfl <;> norm_num
  have hsu_ne : s_u ≠ 0 := by rcases hsu with rfl | rfl <;> norm_num
  have hsdir_sq : s_dir ^ 2 = 1 := by cases sgn_qb <;> norm_num [s_dir]
  have hsdir_ne : s_dir ≠ 0 := by cases sgn_qb <;> norm_num [s_dir]
  have hsdir_abs : |s_dir| = 1 := by cases sgn_qb <;> norm_num [s_dir]
  have hU_open : IsOpen U_sub :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  -- Step 1: Affine meridian chart `F_mer = Φ_sub ∘ L_mer` on `U_mer`:
  let L_mer : Euc4 → Euc4 := fun z =>
    WithLp.toLp 2 ![(1 / 32) * z 2, s₂₀ + s_dir * (1 / 256) * z 3,
      s_u * ((z 0 - c_m 0) / ρ_s), (z 1 - c_m 1) / ρ_s]
  let L_inv : Euc4 → Euc4 := fun w =>
    WithLp.toLp 2 ![c_m 0 + s_u * ρ_s * w 2, c_m 1 + ρ_s * w 3,
      32 * w 0, s_dir * 256 * (w 1 - s₂₀)]
  let U_mer : Set Euc4 := {z : Euc4 | ‖euc4FstCLM z - c_m‖ < (35 / 32) * ρ_s ∧ ‖euc4SndCLM z‖ < 2}
  have hUmer_open : IsOpen U_mer :=
    (isOpen_lt (euc4FstCLM.continuous.sub continuous_const).norm continuous_const).inter
      (isOpen_lt euc4SndCLM.continuous.norm continuous_const)
  have hLmer_cd : ContDiff ℝ ∞ L_mer :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.contDiff.comp (contDiff_pi.mpr fun i => by
      have hp (k : Fin 4) : ContDiff ℝ ∞ (fun z : Euc4 => z k) := (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
      fin_cases i
      · exact contDiff_const.mul (hp 2)
      · exact contDiff_const.add (contDiff_const.mul (hp 3))
      · exact contDiff_const.mul (((hp 0).sub contDiff_const).div_const ρ_s)
      · exact ((hp 1).sub contDiff_const).div_const ρ_s)
  have hLinv_cd : ContDiff ℝ ∞ L_inv :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.contDiff.comp (contDiff_pi.mpr fun i => by
      have hp (k : Fin 4) : ContDiff ℝ ∞ (fun z : Euc4 => z k) := (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
      fin_cases i
      · exact contDiff_const.add (contDiff_const.mul (hp 2))
      · exact contDiff_const.add (contDiff_const.mul (hp 3))
      · exact contDiff_const.mul (hp 0)
      · exact contDiff_const.mul ((hp 1).sub contDiff_const))
  have hLinv_left : ∀ z : Euc4, L_inv (L_mer z) = z := fun z => by
    ext k; fin_cases k
    · change c_m 0 + s_u * ρ_s * (s_u * ((z 0 - c_m 0) / ρ_s)) = z 0
      field_simp [hρ0.ne']; linear_combination (z 0 - c_m 0) * hsu_sq
    · change c_m 1 + ρ_s * ((z 1 - c_m 1) / ρ_s) = z 1; field_simp [hρ0.ne']; ring
    · change 32 * ((1 / 32) * z 2) = z 2; ring
    · change s_dir * 256 * (s₂₀ + s_dir * (1 / 256) * z 3 - s₂₀) = z 3
      linear_combination z 3 * hsdir_sq
  have hLmer_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ L_mer z) := fun z => by
    have hcomp : fderiv ℝ L_inv (L_mer z) ∘L fderiv ℝ L_mer z = ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp z (hLinv_cd.differentiable (by simp) _) (hLmer_cd.differentiable (by simp) _),
        show L_inv ∘ L_mer = id from funext hLinv_left, fderiv_id]
    have hinj : Function.Injective (fderiv ℝ L_mer z) := fun v₁ v₂ hv => by
      have h1 := congrArg (fun T : Euc4 →L[ℝ] Euc4 => T v₁) hcomp
      have h2 := congrArg (fun T : Euc4 →L[ℝ] Euc4 => T v₂) hcomp
      have h3 := congrArg (fderiv ℝ L_inv (L_mer z)) hv
      simpa [ContinuousLinearMap.comp_apply] using h1.symm.trans (h3.trans h2)
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  have hLmer_maps : MapsTo L_mer U_mer U_sub := fun z hz => by
    have h2 : |z 2| < 2 := lt_of_le_of_lt (by simpa [euc4SndCLM, euc4ToEuc2Prod] using
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM z) 0)) hz.2
    have h3 : |z 3| < 2 := lt_of_le_of_lt (by simpa [euc4SndCLM, euc4ToEuc2Prod] using
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM z) 1)) hz.2
    refine ⟨?_, ?_, ?_⟩
    · change |(1 / 32 : ℝ) * z 2| < 3 / 16
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 32)]; linarith
    · change |s₂₀ + s_dir * (1 / 256) * z 3| < 11 / 16
      have htri := abs_add_le s₂₀ (s_dir * (1 / 256) * z 3)
      rw [hs₂₀, abs_mul, abs_mul, hsdir_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 256)] at htri
      linarith
    · have hsq : ‖euc4SndCLM (L_mer z)‖ ^ 2 = ‖euc4FstCLM z - c_m‖ ^ 2 / ρ_s ^ 2 := by
        rw [swBBPush07_snd_norm_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        have hf0 : (euc4FstCLM z - c_m) 0 = z 0 - c_m 0 := rfl
        have hf1 : (euc4FstCLM z - c_m) 1 = z 1 - c_m 1 := rfl
        rw [hf0, hf1]
        simp only [Real.norm_eq_abs, sq_abs]
        change (s_u * ((z 0 - c_m 0) / ρ_s)) ^ 2 + ((z 1 - c_m 1) / ρ_s) ^ 2 = _
        field_simp [hρ0.ne']
        linear_combination ((z 0 - c_m 0) ^ 2) * hsu_sq
      have hlt_sq : ‖euc4FstCLM z - c_m‖ ^ 2 / ρ_s ^ 2 < 2 ^ 2 := by
        rw [div_lt_iff₀ (sq_pos_of_pos hρ0)]
        have : ‖euc4FstCLM z - c_m‖ ^ 2 < ((35 / 32) * ρ_s) ^ 2 := by
          nlinarith [norm_nonneg (euc4FstCLM z - c_m), hz.1]
        nlinarith [sq_pos_of_pos hρ0]
      nlinarith [norm_nonneg (euc4SndCLM (L_mer z))]
  let F_mer : Euc4 → M := Φ_sub ∘ L_mer
  have hFmer_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_mer U_mer :=
    hΦ_cd.comp hLmer_cd.contMDiff.contMDiffOn hLmer_maps
  have hFmer_bij : ∀ z ∈ U_mer, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_mer z) ∘ F_mer) z) := fun z hz => by
    have hΦd : DifferentiableAt ℝ (chartAt Euc4 (Φ_sub (L_mer z)) ∘ Φ_sub) (L_mer z) :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (Φ_sub (L_mer z)))).contMDiffAt
          ((chartAt Euc4 (Φ_sub (L_mer z))).open_source.mem_nhds (mem_chart_source Euc4 _))).comp (L_mer z)
          (hΦ_cd.contMDiffAt (hU_open.mem_nhds (hLmer_maps hz))))).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (Φ_sub (L_mer z)) ∘ Φ_sub) ∘ L_mer) z)
    rw [fderiv_comp z hΦd (hLmer_cd.differentiable (by simp) z)]
    exact (hΦ_bij (L_mer z) (hLmer_maps hz)).comp (hLmer_bij z)
  have hFmer_inj : Set.InjOn F_mer U_mer := fun z₁ hz₁ z₂ hz₂ hEq => by
    have h1 := hΦ_inj (hLmer_maps hz₁) (hLmer_maps hz₂) hEq
    rw [← hLinv_left z₁, ← hLinv_left z₂, h1]
  -- Step 2: Apply `SwBBPush_05.swBBPush05_reframe_of_pure2DCore_injChart`!
  obtain ⟨C', sgn_n, ε, ρ, hsgn, hε0, hε1, hρ_cd, hρ_bd, hρ_bdy, hcore', hfr_in, hcol_clear, hmid_rot, hout_ext⟩ :=
    swBBPush05_reframe_of_pure2DCore_injChart hK_cl C
      (D := (17 / 16) * ρ_s) (R_mid := (69 / 64) * ρ_s) (R_out := (35 / 32) * ρ_s) (R_bdy := R_bdy)
      (by positivity) (by linarith) (by linarith) hIn hRb1
      hUmer_open hFmer_cd hFmer_bij hFmer_inj
      (fun u hu => by
        have hfst : euc4FstCLM (euc2ProdToEuc4 (u, 0)) = u := by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 (u, 0))).1 = u; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        have hsnd : euc4SndCLM (euc2ProdToEuc4 (u, 0)) = 0 := by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 (u, 0))).2 = 0; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        exact ⟨by rw [hfst]; exact hu, by rw [hsnd, norm_zero]; norm_num⟩)
      (fun u hu => by
        change Φ_sub (L_mer (euc2ProdToEuc4 (u, 0))) = C.disc.extMap (euc2ProdToEuc4 (u, 0))
        have hL0 : L_mer (euc2ProdToEuc4 (u, 0)) =
            WithLp.toLp 2 ![0, s₂₀, s_u * ((u 0 - c_m 0) / ρ_s), (u 1 - c_m 1) / ρ_s] := by
          ext k; fin_cases k
          · change (1 / 32 : ℝ) * 0 = 0; ring
          · change s₂₀ + s_dir * (1 / 256) * 0 = s₂₀; ring
          · rfl
          · rfl
        rw [hL0]; exact hcore_eq u hu) hZ_cl hZ_collar
  -- Step 3: Build matching lifted `SwBBPush_01` quarter-circle exterior bend `A_bend` with `q₁ = ε/32, δ_r = ε/256`!
  have hsgn_sq : sgn_n ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hsgn_abs : |sgn_n| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hsu_abs : |s_u| = 1 := by rcases hsu with rfl | rfl <;> norm_num
  obtain ⟨Aq_euc, hAq_eq, hAq_in, hAq_out, hAq_bds⟩ := swBBPush_quarterBend_regularAnnulus
    (R_v := 67 / 64) (a := 1 / 64) (q₁ := ε / 32) (δ_r := ε / 256) s₂₀ sgn_qb
    (by norm_num) (by norm_num) (by norm_num) (by positivity) (by positivity) (by linarith)
  let R_sign : Euc4 ≃L[ℝ] Euc4 :=
    { toFun := fun z => WithLp.toLp 2 ![s_u * z 0, z 1, sgn_n * z 2, z 3]
      invFun := fun z => WithLp.toLp 2 ![s_u * z 0, z 1, sgn_n * z 2, z 3]
      map_add' := fun x y => by ext k; fin_cases k <;> simp <;> ring
      map_smul' := fun r x => by ext k; fin_cases k <;> simp <;> ring
      left_inv := fun z => by
        ext k; fin_cases k
        · change s_u * (s_u * z 0) = z 0; linear_combination z 0 * hsu_sq
        · rfl
        · change sgn_n * (sgn_n * z 2) = z 2; linear_combination z 2 * hsgn_sq
        · rfl
      right_inv := fun z => by
        ext k; fin_cases k
        · change s_u * (s_u * z 0) = z 0; linear_combination z 0 * hsu_sq
        · rfl
        · change sgn_n * (sgn_n * z 2) = z 2; linear_combination z 2 * hsgn_sq
        · rfl }
  have hR_fst_norm : ∀ z : Euc4, ‖euc4FstCLM (R_sign z)‖ = ‖euc4FstCLM z‖ := fun z => by
    have hsq : ‖euc4FstCLM (R_sign z)‖ ^ 2 = ‖euc4FstCLM z‖ ^ 2 := by
      rw [swBBPush07_fst_norm_sq, swBBPush07_fst_norm_sq]
      change (s_u * z 0) ^ 2 + (z 1) ^ 2 = (z 0) ^ 2 + (z 1) ^ 2
      linear_combination (z 0) ^ 2 * hsu_sq
    nlinarith [norm_nonneg (euc4FstCLM (R_sign z)), norm_nonneg (euc4FstCLM z)]
  have hR_snd_norm : ∀ z : Euc4, ‖euc4SndCLM (R_sign z)‖ = ‖euc4SndCLM z‖ := fun z => by
    have hsq : ‖euc4SndCLM (R_sign z)‖ ^ 2 = ‖euc4SndCLM z‖ ^ 2 := by
      rw [swBBPush07_snd_norm_sq, swBBPush07_snd_norm_sq]
      change (sgn_n * z 2) ^ 2 + (z 3) ^ 2 = (z 2) ^ 2 + (z 3) ^ 2
      linear_combination (z 2) ^ 2 * hsgn_sq
    nlinarith [norm_nonneg (euc4SndCLM (R_sign z)), norm_nonneg (euc4SndCLM z)]
  have hR_ann : MapsTo R_sign cdx25B_annulus cdx25B_annulus := fun z hz => by
    refine ⟨?_, ?_, ?_⟩
    · change 1 ≤ ‖euc4FstCLM (R_sign z)‖; rw [hR_fst_norm]; exact hz.1
    · change ‖euc4FstCLM (R_sign z)‖ ≤ 3 / 2; rw [hR_fst_norm]; exact hz.2.1
    · change ‖euc4SndCLM (R_sign z)‖ ≤ 1; rw [hR_snd_norm]; exact hz.2.2
  have hAq_in_U : ∀ z ∈ cdx25B_annulus, Aq_euc.F (R_sign z) ∈ U_sub := fun z hz => by
    obtain ⟨h0, h1, _, hhi⟩ := hAq_bds (R_sign z) (hR_ann hz)
    have hs1 : |Aq_euc.F (R_sign z) 1| < 11 / 16 := by
      have htri := abs_add_le (Aq_euc.F (R_sign z) 1 - s₂₀) s₂₀
      rw [sub_add_cancel, hs₂₀] at htri; linarith
    exact ⟨by linarith, hs1, by linarith⟩
  let g_bend : Euc4 → Euc4 := Aq_euc.F ∘ R_sign
  let U_g : Set Euc4 := R_sign ⁻¹' Aq_euc.U
  have hUg_open : IsOpen U_g := Aq_euc.hU.preimage R_sign.continuous
  have hg_cd : ContDiffOn ℝ ∞ g_bend U_g :=
    (contMDiffOn_iff_contDiffOn.mp Aq_euc.hcd).comp R_sign.contDiff.contDiffOn (fun _ hz => hz)
  have hg_bij : ∀ z ∈ U_g, Function.Bijective (fderiv ℝ g_bend z) := fun z hz => by
    have hAq_cd : ContDiffOn ℝ ∞ Aq_euc.F Aq_euc.U := contMDiffOn_iff_contDiffOn.mp Aq_euc.hcd
    have hAd : DifferentiableAt ℝ Aq_euc.F (R_sign z) :=
      (hAq_cd.differentiableOn (by simp)).differentiableAt (Aq_euc.hU.mem_nhds hz)
    change Function.Bijective (fderiv ℝ (Aq_euc.F ∘ R_sign) z)
    rw [fderiv_comp z hAd R_sign.differentiableAt]
    have hAb : Function.Bijective (fderiv ℝ Aq_euc.F (R_sign z)) := by
      simpa [chartAt_self_eq] using Aq_euc.hbij (R_sign z) hz
    have hRb : Function.Bijective (fderiv ℝ (R_sign : Euc4 → Euc4) z) := by
      rw [R_sign.hasFDerivAt.fderiv]; exact R_sign.bijective
    exact hAb.comp hRb
  obtain ⟨hW_open, hComp_cd, hComp_bij⟩ :=
    cdx25B2_precomp_regular hUg_open hU_open hΦ_cd hΦ_bij hg_cd hg_bij
  let A_bend : Cdx25B2RegularAnnulus M :=
    { U := U_g ∩ g_bend ⁻¹' U_sub
      F := Φ_sub ∘ g_bend
      hU := hW_open
      hSub := fun z hz => ⟨Aq_euc.hSub (hR_ann hz), hAq_in_U z hz⟩
      hcd := hComp_cd
      hbij := hComp_bij
      hinj := fun z₁ hz₁ z₂ hz₂ hEq =>
        R_sign.injective (Aq_euc.hinj (hR_ann hz₁) (hR_ann hz₂)
          (hΦ_inj (hAq_in_U z₁ hz₁) (hAq_in_U z₂ hz₂) hEq)) }
  refine ⟨C', sgn_n, ε, ρ, A_bend, hsgn, hε0, hε1, hρ_cd, hρ_bd, hρ_bdy, hcore', hcol_clear, hmid_rot, hout_ext,
    fun u hu v => ?_, fun q => ?_, fun q => ?_, fun z hz => ?_⟩
  · -- Exact framed disc formula on `closedBall c_m ((17/16)*ρ_s)`
    rw [hfr_in u hu v]
    change Φ_sub (L_mer (euc2ProdToEuc4 (u.1, WithLp.toLp 2 ![sgn_n * (ε * v.1 0), ε * v.1 1]))) = _
    congr 1; ext k; fin_cases k
    · change (1 / 32) * (sgn_n * (ε * v.1 0)) = sgn_n * (ε / 32) * v.1 0; ring
    · change s₂₀ + s_dir * (1 / 256) * (ε * v.1 1) = s₂₀ + s_dir * (ε / 256) * v.1 1; ring
    · rfl
    · rfl
  · -- Verbatim `Sub24_08D.hRim_in` on FULL 4D normal fiber!
    let q' : attachingRegion :=
      ⟨(⟨WithLp.toLp 2 ![s_u * q.1.1.1 0, q.1.1.1 1], by
          rw [mem_closedBall_zero_iff]
          have hsq : ‖(WithLp.toLp 2 ![s_u * q.1.1.1 0, q.1.1.1 1] : Euc 2)‖ ^ 2 = ‖q.1.1.1‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
            linear_combination (q.1.1.1 0) ^ 2 * hsu_sq
          rw [mem_sphere_zero_iff_norm.mp q.2] at hsq
          nlinarith [norm_nonneg (WithLp.toLp 2 ![s_u * q.1.1.1 0, q.1.1.1 1] : Euc 2)]⟩,
        ⟨WithLp.toLp 2 ![sgn_n * q.1.2.1 0, q.1.2.1 1], by
          rw [mem_closedBall_zero_iff]
          have hsq : ‖(WithLp.toLp 2 ![sgn_n * q.1.2.1 0, q.1.2.1 1] : Euc 2)‖ ^ 2 = ‖q.1.2.1‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
            linear_combination (q.1.2.1 0) ^ 2 * hsgn_sq
          have hv1 : ‖q.1.2.1‖ ≤ 1 := mem_closedBall_zero_iff.mp q.1.2.2
          nlinarith [norm_nonneg (WithLp.toLp 2 ![sgn_n * q.1.2.1 0, q.1.2.1 1] : Euc 2), norm_nonneg q.1.2.1]⟩),
        by
          change (WithLp.toLp 2 ![s_u * q.1.1.1 0, q.1.1.1 1] : Euc 2) ∈ Metric.sphere 0 1
          rw [mem_sphere_zero_iff_norm]
          have hsq : ‖(WithLp.toLp 2 ![s_u * q.1.1.1 0, q.1.1.1 1] : Euc 2)‖ ^ 2 = ‖q.1.1.1‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
            linear_combination (q.1.1.1 0) ^ 2 * hsu_sq
          rw [mem_sphere_zero_iff_norm.mp q.2] at hsq
          nlinarith [norm_nonneg (WithLp.toLp 2 ![s_u * q.1.1.1 0, q.1.1.1 1] : Euc 2)]⟩
    have hRq : R_sign (handleToEuc4 q.1) = handleToEuc4 q'.1 := by ext k; fin_cases k <;> rfl
    let uD : ClosedD2 := ⟨c_m + ((17 / 16) * ρ_s) • q.1.1.1, by
      rw [mem_closedBall_zero_iff]
      calc ‖c_m + ((17 / 16) * ρ_s) • q.1.1.1‖
          ≤ ‖c_m‖ + ‖((17 / 16) * ρ_s) • q.1.1.1‖ := norm_add_le _ _
        _ = ‖c_m‖ + (17 / 16) * ρ_s := by
            rw [norm_smul, Real.norm_of_nonneg (by positivity), mem_sphere_zero_iff_norm.mp q.2, mul_one]
        _ ≤ 1 := by linarith⟩
    have huD_mem : uD.1 ∈ closedBall c_m ((17 / 16) * ρ_s) := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      simp [uD, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (17 / 16) * ρ_s),
        mem_sphere_zero_iff_norm.mp q.2]
    change Φ_sub (Aq_euc.F (R_sign (handleToEuc4 q.1))) = C'.disc.extMap (handleToEuc4 (uD, q.1.2))
    rw [hRq, hAq_in q', C'.disc.extMap_eq, hfr_in uD huD_mem q.1.2]
    change Φ_sub _ = Φ_sub (L_mer (euc2ProdToEuc4 (uD.1, WithLp.toLp 2 ![sgn_n * (ε * q.1.2.1 0), ε * q.1.2.1 1])))
    congr 1; ext k; fin_cases k
    · change (ε / 32) * (sgn_n * q.1.2.1 0) = (1 / 32) * (sgn_n * (ε * q.1.2.1 0)); ring
    · change s₂₀ + s_dir * (ε / 256) * q.1.2.1 1 = s₂₀ + s_dir * (1 / 256) * (ε * q.1.2.1 1); ring
    · change (67 / 64 + 1 / 64) * (s_u * q.1.1.1 0) =
        s_u * ((c_m 0 + (17 / 16) * ρ_s * q.1.1.1 0 - c_m 0) / ρ_s)
      field_simp [hρ0.ne']; ring
    · change (67 / 64 + 1 / 64) * q.1.1.1 1 =
        (c_m 1 + (17 / 16) * ρ_s * q.1.1.1 1 - c_m 1) / ρ_s
      field_simp [hρ0.ne']; ring
  · -- Exact `#235` exterior normal-shell rim at `s = 3/2`!
    let q' : attachingRegion :=
      ⟨(⟨WithLp.toLp 2 ![s_u * q.1.1.1 0, q.1.1.1 1], by
          rw [mem_closedBall_zero_iff]
          have hsq : ‖(WithLp.toLp 2 ![s_u * q.1.1.1 0, q.1.1.1 1] : Euc 2)‖ ^ 2 = ‖q.1.1.1‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
            linear_combination (q.1.1.1 0) ^ 2 * hsu_sq
          rw [mem_sphere_zero_iff_norm.mp q.2] at hsq
          nlinarith [norm_nonneg (WithLp.toLp 2 ![s_u * q.1.1.1 0, q.1.1.1 1] : Euc 2)]⟩,
        ⟨WithLp.toLp 2 ![sgn_n * q.1.2.1 0, q.1.2.1 1], by
          rw [mem_closedBall_zero_iff]
          have hsq : ‖(WithLp.toLp 2 ![sgn_n * q.1.2.1 0, q.1.2.1 1] : Euc 2)‖ ^ 2 = ‖q.1.2.1‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
            linear_combination (q.1.2.1 0) ^ 2 * hsgn_sq
          have hv1 : ‖q.1.2.1‖ ≤ 1 := mem_closedBall_zero_iff.mp q.1.2.2
          nlinarith [norm_nonneg (WithLp.toLp 2 ![sgn_n * q.1.2.1 0, q.1.2.1 1] : Euc 2), norm_nonneg q.1.2.1]⟩),
        by
          change (WithLp.toLp 2 ![s_u * q.1.1.1 0, q.1.1.1 1] : Euc 2) ∈ Metric.sphere 0 1
          rw [mem_sphere_zero_iff_norm]
          have hsq : ‖(WithLp.toLp 2 ![s_u * q.1.1.1 0, q.1.1.1 1] : Euc 2)‖ ^ 2 = ‖q.1.1.1‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
            linear_combination (q.1.1.1 0) ^ 2 * hsu_sq
          rw [mem_sphere_zero_iff_norm.mp q.2] at hsq
          nlinarith [norm_nonneg (WithLp.toLp 2 ![s_u * q.1.1.1 0, q.1.1.1 1] : Euc 2)]⟩
    have hRq : R_sign (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        euc2ProdToEuc4 ((3 / 2 : ℝ) • q'.1.1.1, q'.1.2.1) := by
      ext k; fin_cases k
      · change s_u * ((3 / 2) * q.1.1.1 0) = (3 / 2) * (s_u * q.1.1.1 0); ring
      · rfl
      · rfl
      · rfl
    change Φ_sub (Aq_euc.F (R_sign _)) = _
    rw [hRq, hAq_out q']
    congr 1; ext k; fin_cases k
    · change (ε / 32) * (sgn_n * q.1.2.1 0) = sgn_n * (ε / 32) * q.1.2.1 0; ring
    · rfl
    · rfl
    · rfl
  · -- Containment + `1 < ‖euc4SndCLM w‖` + strict `< 17/16` two-sided separation on `1 < ‖fst z‖`!
    obtain ⟨h0, h1, hlo, _⟩ := hAq_bds (R_sign z) (hR_ann hz)
    refine ⟨Aq_euc.F (R_sign z), hAq_in_U z hz, rfl, h0.trans (by linarith), by linarith, by linarith, fun hgt => ?_⟩
    rw [hAq_eq]
    unfold swBBPushQuarterBendMap
    have hρ_gt : 1 < ‖euc4FstCLM (R_sign z)‖ := by rw [hR_fst_norm]; exact hgt
    have hρ_le : ‖euc4FstCLM (R_sign z)‖ ≤ 3 / 2 := by rw [hR_fst_norm]; exact hz.2.1
    have hθ_pos : 0 < Real.pi * (‖euc4FstCLM (R_sign z)‖ - 1) := mul_pos Real.pi_pos (by linarith)
    have hθ_lt : Real.pi * (‖euc4FstCLM (R_sign z)‖ - 1) < Real.pi := by
      nlinarith [Real.pi_pos]
    have hsin_pos : 0 < Real.sin (Real.pi * (‖euc4FstCLM (R_sign z)‖ - 1)) :=
      Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
    have hn1 : |(euc4SndCLM (R_sign z)) 1| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM (R_sign z)) 1).trans
        (by rw [hR_snd_norm]; exact hz.2.2)
    have hrb_pos : 0 < (1 / 64 : ℝ) - (ε / 256) * (euc4SndCLM (R_sign z)) 1 := by
      nlinarith [(abs_le.mp hn1).1, (abs_le.mp hn1).2]
    have hrad_pos : 0 ≤ (67 / 64 + 1 / 64 : ℝ) -
        ((1 / 64) - (ε / 256) * (euc4SndCLM (R_sign z)) 1) * Real.sin (Real.pi * (‖euc4FstCLM (R_sign z)‖ - 1)) := by
      have hsin_le1 : Real.sin (Real.pi * (‖euc4FstCLM (R_sign z)‖ - 1)) ≤ 1 := Real.sin_le_one _
      nlinarith [(abs_le.mp hn1).1, (abs_le.mp hn1).2]
    have hunit : ‖‖euc4FstCLM (R_sign z)‖⁻¹ • euc4FstCLM (R_sign z)‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by linarith)]
    have hsnd_eq : euc4SndCLM (euc2ProdToEuc4
        (WithLp.toLp 2 ![(ε / 32) * (euc4SndCLM (R_sign z)) 0,
          s₂₀ + s_dir * ((1 / 64) - ((1 / 64) - (ε / 256) * (euc4SndCLM (R_sign z)) 1) *
            Real.cos (Real.pi * (‖euc4FstCLM (R_sign z)‖ - 1)))],
         ((67 / 64 + 1 / 64) - ((1 / 64) - (ε / 256) * (euc4SndCLM (R_sign z)) 1) *
           Real.sin (Real.pi * (‖euc4FstCLM (R_sign z)‖ - 1))) •
           (‖euc4FstCLM (R_sign z)‖⁻¹ • euc4FstCLM (R_sign z)))) =
        ((67 / 64 + 1 / 64) - ((1 / 64) - (ε / 256) * (euc4SndCLM (R_sign z)) 1) *
           Real.sin (Real.pi * (‖euc4FstCLM (R_sign z)‖ - 1))) •
           (‖euc4FstCLM (R_sign z)‖⁻¹ • euc4FstCLM (R_sign z)) := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hsnd_eq, norm_smul, Real.norm_of_nonneg hrad_pos, hunit, mul_one]
    nlinarith

end ExactQuarterBendSeam

#print axioms swBBPush07_centerMatch_to_framedGerm
#print axioms swBBPush07_centerMatches_to_flatFramedDisks
#print axioms swBBPush07_pushCap
#print axioms swBBPush07_preHit_2DStretch_and_twoHitFinger_in_torusDock
#print axioms swBBPush07_reframe_flatMeridianDisc_to_quarterBend

end Poincare4DModern.Core
