import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDrv_M2_04A_DiscPatchGropeTubing4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_L17_5_BaseTubeGropes4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1E_03D1_Stage3ClearCore4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 — Prop. 18.1 Step 1 `P₂` Planar-Patch Tubing & Exact Collar Engines (`M2_04B`)
(`OAI_SwarmP1BDirect_Step3_UniDrv_M2_04B_PatchMultiTubeAndCopies4D`)

Provides three reusable, interface-independent engines for BKKPR Prop. 18.1 Step 1 `P₂`
(converting unembedded `(+)`-side Stage-7 caps into globally pairwise-disjoint height-4/height-2
`P1BStep3OutletHeight2Grope` families via planar patches `F_patch` on Stage-3 surfaces):

1. **`p1bStep3_uniDrv_grope_restore_exactCollar_subDisc`** (Section 1):
   Zero-expansion normal-clamp restoration (`Φ_cl(u, v) = (u, (1 - t(u)) v + t(u) sub1E_clamp2D (η⁻¹ v))`)
   turning ANY `G_thin : SmoothModelGrope4D (b₀.subDisc 0 η) (a + 1)` agreeing with `C₀.subCap 0 η`
   near `‖u‖ = 1` into `G_ex : SmoothModelGrope4D b_ex (a + 1)` with:
   - exact `=ᶠ[𝓝ˢ attachingCircle]` outer-collar germ matching `C₀.disc.extMap` (hence OAI `Φ ∘ g.chart`),
   - **ZERO geometric expansion**: `G_ex.bodyCarrier ⊆ G_thin.bodyCarrier`, `G_ex.capsCarrier = G_thin.capsCarrier`,
     `G_ex.openCapsCarrier = G_thin.openCapsCarrier`, and definitionally identical child sub-gropes!

2. **`p1bStep3_uniDrv_patch_parallelCopies`** (Section 2):
   Generic IFT + Banach-fixed-point bump-recentering parallel-copy extractor: given ANY embedded
   `(T_ext : SmoothModelGrope4D b_ext (a + 1), D_ext : SmoothCap4D b_ext)` hitting ANY embedded
   planar disc `F_patch : CInfFramedDisc b_F` uniquely and 4D-transversely at `(0, u₀)` (`u₀ ∈ OpenD2`),
   extracts `m` pairwise framing-disjoint embedded meridian discs `D_e k` and `m` pairwise
   body-disjoint height-`(a + 1)` gropes `T_e k` hitting `F_patch.core` uniquely & 4D-transversely
   at `m` distinct points `u_e k ∈ OpenD2 \ Z_u`!

3. **`p1bStep3_uniDrv_patch_singleHandle_necks_and_gropes`** (Section 3):
   Exact planar-patch (`CInfFramedDisc`) twin of `step1_l17_5_singleHandle_necks_and_gropes`
   (`Step1_L17_5_BaseTubeSingle4D`), assembling Section 2 + `M2_04A.p1bStep3_uniDrv_patch_build_matched_necks`
   + `step1_thin_meridAnnulus_clear_core` + `step1_meridAnnulus_glue_grope`!

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology BigOperators Real
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

open private sub1E_clampDeriv sub1E_clampDeriv_pos_le_one sub1E_clamp1D sub1E_clamp1D_hasDerivAt
  sub1E_clamp1D_contDiff sub1E_clamp1D_strictMono sub1E_clamp1D_eq_self
  sub1E_clamp2D sub1E_clamp2D_norm_lt_one sub1E_clamp2D_zero sub1E_clamp2D_eq_self
  sub1E_clamp2D_contDiff from
  Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1E_03D1_Stage3ClearCore4D

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-! ## Section 1 — Zero-Expansion Normal-Clamp Collar Restoration -/

section ZeroExpCollarRestore

private def m2_04b_proj4 (i : Fin 4) : Euc4 →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) i

private def m2_04b_clampBlend1D (η t x : ℝ) : ℝ :=
  (1 - t) * x + t * sub1E_clamp1D (η⁻¹ * x)

private lemma m2_04b_clampBlend1D_hasDerivAt {η : ℝ} (t x : ℝ) :
    HasDerivAt (m2_04b_clampBlend1D η t) ((1 - t) + t * (sub1E_clampDeriv (η⁻¹ * x) * η⁻¹)) x := by
  unfold m2_04b_clampBlend1D
  have h1 : HasDerivAt (fun y : ℝ => (1 - t) * y) ((1 - t) * 1) x :=
    (hasDerivAt_id x).const_mul (1 - t)
  have h2 : HasDerivAt (fun y : ℝ => η⁻¹ * y) (η⁻¹ * 1) x :=
    (hasDerivAt_id x).const_mul η⁻¹
  have h3 : HasDerivAt (fun y : ℝ => sub1E_clamp1D (η⁻¹ * y))
      (sub1E_clampDeriv (η⁻¹ * x) * (η⁻¹ * 1)) x :=
    (sub1E_clamp1D_hasDerivAt (η⁻¹ * x)).comp x h2
  have h4 := h1.add (h3.const_mul t)
  convert h4 using 1; ring

private lemma m2_04b_clampBlend1D_deriv_pos {η t : ℝ} (hη0 : 0 < η) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (x : ℝ) :
    0 < (1 - t) + t * (sub1E_clampDeriv (η⁻¹ * x) * η⁻¹) := by
  have hdp : 0 < sub1E_clampDeriv (η⁻¹ * x) := (sub1E_clampDeriv_pos_le_one _).1
  have hinv : 0 < η⁻¹ := inv_pos.mpr hη0
  have hprod : 0 < sub1E_clampDeriv (η⁻¹ * x) * η⁻¹ := mul_pos hdp hinv
  by_cases ht : t = 0
  · subst ht; linarith
  · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
    have h1 : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have h2 : 0 < t * (sub1E_clampDeriv (η⁻¹ * x) * η⁻¹) := mul_pos ht_pos hprod
    linarith

private lemma m2_04b_clampBlend1D_strictMono {η t : ℝ} (hη0 : 0 < η) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    StrictMono (m2_04b_clampBlend1D η t) :=
  strictMono_of_deriv_pos fun x => by
    rw [(m2_04b_clampBlend1D_hasDerivAt t x).deriv]
    exact m2_04b_clampBlend1D_deriv_pos hη0 ht0 ht1 x

private lemma m2_04b_isOpen_image_localDiffeo
    {f : Euc4 → M} {U V : Set Euc4}
    (hU_open : IsOpen U) (hV_open : IsOpen V) (hV_sub : V ⊆ U)
    (hf_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ f U)
    (hf_bij : ∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (f z) ∘ f) z)) :
    IsOpen (f '' V) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z, hzV, rfl⟩
  have hzU : z ∈ U := hV_sub hzV
  let ch := chartAt Euc4 (f z)
  have hfz_src : f z ∈ ch.source := mem_chart_source Euc4 (f z)
  have hf_cont : ContinuousAt f z := (hf_cd.continuousOn.continuousAt (hU_open.mem_nhds hzU))
  have hpre_nhds : f ⁻¹' ch.source ∈ 𝓝 z := hf_cont.preimage_mem_nhds (ch.open_source.mem_nhds hfz_src)
  let W : Set Euc4 := V ∩ (f ⁻¹' ch.source)
  have hW_nhds : W ∈ 𝓝 z := Filter.inter_mem (hV_open.mem_nhds hzV) hpre_nhds
  have hch_cd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ch (f z) :=
    (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
      (ch.open_source.mem_nhds hfz_src)
  have hg_cd : ContDiffAt ℝ ∞ (ch ∘ f) z :=
    (hch_cd.comp z (hf_cd.contMDiffAt (hU_open.mem_nhds hzU))).contDiffAt
  let L : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective (fderiv ℝ (ch ∘ f) z)
    (LinearMap.ker_eq_bot.mpr (hf_bij z hzU).1) (LinearMap.range_eq_top.mpr (hf_bij z hzU).2)
  have hstrict : HasStrictFDerivAt (ch ∘ f) (L : Euc4 →L[ℝ] Euc4) z :=
    (hg_cd.hasStrictFDerivAt_fderiv (by simp))
  let loc := hstrict.toOpenPartialHomeomorph (ch ∘ f)
  have hz_loc : z ∈ loc.source := hstrict.mem_toOpenPartialHomeomorph_source
  have hW' : W ∩ loc.source ∈ 𝓝 z := Filter.inter_mem hW_nhds (loc.open_source.mem_nhds hz_loc)
  obtain ⟨r, hr0, hball⟩ := Metric.mem_nhds_iff.mp hW'
  have himg_open : IsOpen (loc '' Metric.ball z r) :=
    loc.isOpen_image_of_subset_source Metric.isOpen_ball (hball.trans inter_subset_right)
  have hsub_tgt : loc '' Metric.ball z r ⊆ ch.target := by
    rintro _ ⟨w, hw, rfl⟩
    have hw_src : f w ∈ ch.source := (hball hw).1.2
    exact ch.map_source hw_src
  have hM_open : IsOpen (ch.symm '' (loc '' Metric.ball z r)) := by
    have hpre : IsOpen (ch.source ∩ ch ⁻¹' (loc '' Metric.ball z r)) :=
      ch.continuousOn.isOpen_inter_preimage ch.open_source himg_open
    have hEq : ch.symm '' (loc '' Metric.ball z r) = ch.source ∩ ch ⁻¹' (loc '' Metric.ball z r) := by
      ext y; constructor
      · rintro ⟨u, hu, rfl⟩
        have huT : u ∈ ch.target := hsub_tgt hu
        exact ⟨ch.map_target huT, by simpa [ch.right_inv huT] using hu⟩
      · rintro ⟨hyS, hyU⟩
        exact ⟨ch y, hyU, ch.left_inv hyS⟩
    rwa [hEq]
  have hM_mem : f z ∈ ch.symm '' (loc '' Metric.ball z r) := by
    refine ⟨loc z, ⟨z, Metric.mem_ball_self hr0, rfl⟩, ?_⟩
    exact ch.left_inv hfz_src
  refine Filter.mem_of_superset (hM_open.mem_nhds hM_mem) ?_
  rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
  have hwV : w ∈ V := (hball hw).1.1
  have hwS : f w ∈ ch.source := (hball hw).1.2
  change ch.symm (ch (f w)) ∈ f '' V
  rw [ch.left_inv hwS]
  exact ⟨w, hwV, rfl⟩

set_option maxHeartbeats 2400000 in
/-- **Zero-Expansion Normal-Clamp Collar Restoration (`p1bStep3_uniDrv_grope_restore_exactCollar_subDisc`)**:
Given `C₀ : SmoothCap4D b₀`, `η ∈ (0, 1/32]`, and ANY height-`(a + 1)` grope
`G_thin : SmoothModelGrope4D (b₀.subDisc 0 η) (a + 1)` whose `stage.baseMap` agrees with
`C₀.disc.extMap (u, η • v)` on `{R_col < ‖u‖}` (`R_col < 1`), applies the smooth separable normal
clamp `Φ_cl(u, v) = (u, (1 - t(u)) v + t(u) sub1E_clamp2D (η⁻¹ v))` on the outer base annulus
`{R₁ ≤ ‖u‖ ≤ 1}` (strictly outside all punctures `{‖u‖ < 1/4}`!), producing
`G_ex : SmoothModelGrope4D b_ex (a + 1)` with:
- exact `=ᶠ[𝓝ˢ attachingCircle]` outer-collar germ matching `C₀.disc.extMap`,
- **ZERO geometric expansion**: `G_ex.bodyCarrier ⊆ G_thin.bodyCarrier`,
  `G_ex.capsCarrier = G_thin.capsCarrier`, `G_ex.openCapsCarrier = G_thin.openCapsCarrier`,
  `Set.range b_ex.map ⊆ Set.range (b₀.subDisc 0 η).map`, and definitionally identical child sub-gropes! -/
theorem p1bStep3_uniDrv_grope_restore_exactCollar_subDisc
    {K : Set M} {a : ℕ} {b₀ : FramedDiskBoundary M K}
    (C₀ : SmoothCap4D b₀)
    {η R_col : ℝ} (hη0 : 0 < η) (hη32 : η ≤ 1 / 32) (hRcol_lt : R_col < 1)
    (G_thin : SmoothModelGrope4D (b₀.subDisc (α := 0) (by norm_num) hη0 hη32) (a + 1))
    (hCol_thin : ∀ z : Euc4, R_col < ‖(euc4ToEuc2Prod z).1‖ →
      G_thin.stage.baseMap z =
        C₀.disc.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, η • (euc4ToEuc2Prod z).2))) :
    ∃ (b_ex : FramedDiskBoundary M K) (G_ex : SmoothModelGrope4D b_ex (a + 1)),
      ((G_ex.stage.baseMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (C₀.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
      Set.range b_ex.map ⊆ Set.range (b₀.subDisc (α := 0) (by norm_num) hη0 hη32).map ∧
      SmoothModelGrope4D.bodyCarrier G_ex ⊆ SmoothModelGrope4D.bodyCarrier G_thin ∧
      SmoothModelGrope4D.bodyCarrier G_ex \ Set.range b_ex.map ⊆
        SmoothModelGrope4D.bodyCarrier G_thin \ Set.range (b₀.subDisc (α := 0) (by norm_num) hη0 hη32).map ∧
      SmoothModelGrope4D.capsCarrier G_ex = SmoothModelGrope4D.capsCarrier G_thin ∧
      SmoothModelGrope4D.openCapsCarrier G_ex = SmoothModelGrope4D.openCapsCarrier G_thin ∧
      (∃ hG : G_ex.stage.toThickened.genus = G_thin.stage.toThickened.genus,
        (∀ j : Fin G_ex.stage.toThickened.genus,
          G_ex.stage.toThickened.basisA j = G_thin.stage.toThickened.basisA (j.cast hG) ∧
          G_ex.stage.toThickened.basisB j = G_thin.stage.toThickened.basisB (j.cast hG)) ∧
        (∀ j : Fin G_ex.stage.toThickened.genus,
          SmoothModelGrope4D.carrier (G_ex.childA j) =
            SmoothModelGrope4D.carrier (G_thin.childA (j.cast hG)) ∧
          SmoothModelGrope4D.carrier (G_ex.childB j) =
            SmoothModelGrope4D.carrier (G_thin.childB (j.cast hG)))) := by
  let S := G_thin.stage
  let g := S.toThickened.genus
  have hg : 1 ≤ g := S.genus_pos
  let R₁ : ℝ := max R_col (3 / 4)
  have hR1_gt_q : (1 / 4 : ℝ) < R₁ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hR1_ge : R_col ≤ R₁ := le_max_left _ _
  have hR1_lt1 : R₁ < 1 := max_lt hRcol_lt (by norm_num)
  let R₂ : ℝ := (R₁ + 1) / 2
  have hR12 : R₁ < R₂ := by dsimp [R₂]; linarith
  have hR2_lt1 : R₂ < 1 := by dsimp [R₂]; linarith
  have hd_pos : 0 < R₂ ^ 2 - R₁ ^ 2 := by nlinarith [hR1_gt_q, hR12]
  let tFun : Euc2 → ℝ := fun u => Real.smoothTransition ((‖u‖ ^ 2 - R₁ ^ 2) / (R₂ ^ 2 - R₁ ^ 2))
  have hsq_cd : ContDiff ℝ ∞ (fun u : Euc2 => ‖u‖ ^ 2) := by
    rw [show (fun u : Euc2 => ‖u‖ ^ 2) = fun u => u 0 ^ 2 + u 1 ^ 2 from funext euc2_norm_sq_expand]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)
  have ht_cd : ContDiff ℝ ∞ tFun :=
    Real.smoothTransition.contDiff.comp ((hsq_cd.sub contDiff_const).div_const _)
  have ht_bounds : ∀ u : Euc2, 0 ≤ tFun u ∧ tFun u ≤ 1 := fun u =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have ht_zero : ∀ u : Euc2, ‖u‖ ≤ R₁ → tFun u = 0 := fun u hu =>
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg u, hR1_gt_q]) hd_pos.le)
  have ht_one : ∀ u : Euc2, R₂ ≤ ‖u‖ → tFun u = 1 := fun u hu =>
    Real.smoothTransition.one_of_one_le
      ((one_le_div hd_pos).mpr (by nlinarith [norm_nonneg u, hR1_gt_q, hR12]))
  let φ_v (u v : Euc2) : Euc2 := (1 - tFun u) • v + tFun u • sub1E_clamp2D (η⁻¹ • v)
  let Φ_cl (z : Euc4) : Euc4 := euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, φ_v (euc4ToEuc2Prod z).1 (euc4ToEuc2Prod z).2)
  have hΦ_coords (z : Euc4) :
      Φ_cl z = mkEuc4 (z 0) (z 1)
        (m2_04b_clampBlend1D η (tFun (euc4ToEuc2Prod z).1) (z 2))
        (m2_04b_clampBlend1D η (tFun (euc4ToEuc2Prod z).1) (z 3)) := by
    ext i; fin_cases i <;>
      simp [Φ_cl, φ_v, m2_04b_clampBlend1D, sub1E_clamp2D, euc2ProdToEuc4, euc4ToEuc2Prod,
        mkEuc4_apply_0, mkEuc4_apply_1, mkEuc4_apply_2, mkEuc4_apply_3, mkEuc2_apply_0, mkEuc2_apply_1]
  have hΦ_cd : ContDiff ℝ ∞ Φ_cl := by
    have h1 : ContDiff ℝ ∞ (fun z : Euc4 => (1 - tFun (euc4ToEuc2Prod z).1) • (euc4ToEuc2Prod z).2) :=
      (contDiff_const.sub (ht_cd.comp euc4FstCLM.contDiff)).smul euc4SndCLM.contDiff
    have h2 : ContDiff ℝ ∞ (fun z : Euc4 => tFun (euc4ToEuc2Prod z).1 • sub1E_clamp2D (η⁻¹ • (euc4ToEuc2Prod z).2)) :=
      (ht_cd.comp euc4FstCLM.contDiff).smul
        (sub1E_clamp2D_contDiff.comp ((contDiff_const (c := η⁻¹)).smul euc4SndCLM.contDiff))
    exact contDiff_euc2ProdToEuc4.comp (euc4FstCLM.contDiff.prodMk (h1.add h2))
  have hΦ_inj : Function.Injective Φ_cl := fun z₁ z₂ hEq => by
    rw [hΦ_coords z₁, hΦ_coords z₂] at hEq
    have h0 : z₁ 0 = z₂ 0 := by simpa [mkEuc4_apply_0] using congrArg (fun w : Euc4 => w 0) hEq
    have h1 : z₁ 1 = z₂ 1 := by simpa [mkEuc4_apply_1] using congrArg (fun w : Euc4 => w 1) hEq
    have hu : (euc4ToEuc2Prod z₁).1 = (euc4ToEuc2Prod z₂).1 := by
      ext i; fin_cases i <;> simp [euc4ToEuc2Prod, mkEuc2_apply_0, mkEuc2_apply_1, h0, h1]
    have hmono := m2_04b_clampBlend1D_strictMono hη0 (ht_bounds (euc4ToEuc2Prod z₁).1).1
      (ht_bounds (euc4ToEuc2Prod z₁).1).2
    have h2 : z₁ 2 = z₂ 2 := hmono.injective (by
      have := congrArg (fun w : Euc4 => w 2) hEq
      simpa [mkEuc4_apply_2, hu] using this)
    have h3 : z₁ 3 = z₂ 3 := hmono.injective (by
      have := congrArg (fun w : Euc4 => w 3) hEq
      simpa [mkEuc4_apply_3, hu] using this)
    ext i; fin_cases i <;> assumption
  have hΦ_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ Φ_cl z) := fun z => by
    have hinj : Function.Injective (fderiv ℝ Φ_cl z) := fun w₁ w₂ hEq => by
      have hsub : fderiv ℝ Φ_cl z (w₁ - w₂) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr hEq
      let d := w₁ - w₂
      have hΦ_d : DifferentiableAt ℝ Φ_cl z := (hΦ_cd.differentiable (by simp)) z
      have hcoord_fd (i : Fin 4) : fderiv ℝ (fun x : Euc4 => Φ_cl x i) z d = 0 := by
        change fderiv ℝ ((m2_04b_proj4 i) ∘ Φ_cl) z d = 0
        rw [fderiv_comp z (m2_04b_proj4 i).differentiableAt hΦ_d, (m2_04b_proj4 i).fderiv,
          ContinuousLinearMap.comp_apply]
        change (fderiv ℝ Φ_cl z d) i = 0; rw [hsub]; rfl
      have h0_eq : (fun x : Euc4 => Φ_cl x 0) = m2_04b_proj4 0 := funext fun x => by
        rw [hΦ_coords x]; simp [mkEuc4_apply_0, m2_04b_proj4]
      have h1_eq : (fun x : Euc4 => Φ_cl x 1) = m2_04b_proj4 1 := funext fun x => by
        rw [hΦ_coords x]; simp [mkEuc4_apply_1, m2_04b_proj4]
      have hd0 : d 0 = 0 := by
        have h := hcoord_fd 0; rw [h0_eq, (m2_04b_proj4 0).fderiv] at h; exact h
      have hd1 : d 1 = 0 := by
        have h := hcoord_fd 1; rw [h1_eq, (m2_04b_proj4 1).fderiv] at h; exact h
      have hfst_d : euc4FstCLM d = 0 := by
        ext i; fin_cases i <;>
          change (euc4ToEuc2Prod d).1 _ = 0 <;>
          simp [euc4ToEuc2Prod, mkEuc2_apply_0, mkEuc2_apply_1, hd0, hd1]
      have htz_d : fderiv ℝ (fun x : Euc4 => tFun (euc4ToEuc2Prod x).1) z d = 0 := by
        change fderiv ℝ (tFun ∘ euc4FstCLM) z d = 0
        rw [fderiv_comp z ((ht_cd.differentiable (by simp)) _) euc4FstCLM.differentiableAt,
          euc4FstCLM.fderiv, ContinuousLinearMap.comp_apply, hfst_d, map_zero]
      have hcoord_v (i : Fin 4) (hi : i = 2 ∨ i = 3) : d i = 0 := by
        have hf_eq : (fun x : Euc4 => Φ_cl x i) = fun x : Euc4 =>
            (1 - tFun (euc4ToEuc2Prod x).1) * m2_04b_proj4 i x +
            tFun (euc4ToEuc2Prod x).1 * sub1E_clamp1D (η⁻¹ * m2_04b_proj4 i x) := by
          funext x; rw [hΦ_coords x]
          rcases hi with rfl | rfl <;>
            simp [mkEuc4_apply_2, mkEuc4_apply_3, m2_04b_clampBlend1D, m2_04b_proj4]
        let fT : Euc4 → ℝ := fun x => tFun (euc4ToEuc2Prod x).1
        have hfT_d : DifferentiableAt ℝ fT z :=
          ((ht_cd.comp euc4FstCLM.contDiff).differentiable (by simp)) z
        have h1T : HasFDerivAt (fun x : Euc4 => 1 - fT x) (-fderiv ℝ fT z) z := by
          have hsub0 : HasFDerivAt (fun x : Euc4 => (1 : ℝ) - fT x) ((0 : Euc4 →L[ℝ] ℝ) - fderiv ℝ fT z) z :=
            (hasFDerivAt_const (1 : ℝ) z).sub hfT_d.hasFDerivAt
          rwa [zero_sub] at hsub0
        have hp1 : HasFDerivAt (fun x : Euc4 => (1 - fT x) * m2_04b_proj4 i x)
            ((1 - fT z) • m2_04b_proj4 i + (m2_04b_proj4 i z) • (-fderiv ℝ fT z)) z :=
          h1T.mul (m2_04b_proj4 i).hasFDerivAt
        have hcl : HasFDerivAt (fun x : Euc4 => sub1E_clamp1D (η⁻¹ * m2_04b_proj4 i x))
            ((sub1E_clampDeriv (η⁻¹ * z i) * η⁻¹) • m2_04b_proj4 i) z := by
          have hlin : HasFDerivAt (fun x : Euc4 => η⁻¹ * m2_04b_proj4 i x) (η⁻¹ • m2_04b_proj4 i) z :=
            (m2_04b_proj4 i).hasFDerivAt.const_mul η⁻¹
          have hcomp := (sub1E_clamp1D_hasDerivAt (η⁻¹ * z i)).comp_hasFDerivAt z hlin
          rwa [smul_smul] at hcomp
        have hp2 : HasFDerivAt (fun x : Euc4 => fT x * sub1E_clamp1D (η⁻¹ * m2_04b_proj4 i x))
            (fT z • ((sub1E_clampDeriv (η⁻¹ * z i) * η⁻¹) • m2_04b_proj4 i) +
              (sub1E_clamp1D (η⁻¹ * z i)) • fderiv ℝ fT z) z :=
          hfT_d.hasFDerivAt.mul hcl
        have hsum : HasFDerivAt (fun x : Euc4 => (1 - fT x) * m2_04b_proj4 i x +
            fT x * sub1E_clamp1D (η⁻¹ * m2_04b_proj4 i x))
            (((1 - fT z) • m2_04b_proj4 i + (m2_04b_proj4 i z) • (-fderiv ℝ fT z)) +
              (fT z • ((sub1E_clampDeriv (η⁻¹ * z i) * η⁻¹) • m2_04b_proj4 i) +
                (sub1E_clamp1D (η⁻¹ * z i)) • fderiv ℝ fT z)) z := hp1.add hp2
        have hval := hcoord_fd i
        rw [hf_eq, hsum.fderiv] at hval
        simp only [add_apply, smul_apply, neg_apply, smul_eq_mul, fT, htz_d, neg_zero, mul_zero, add_zero] at hval
        have hproj_d : m2_04b_proj4 i d = d i := rfl
        rw [hproj_d] at hval
        have hfac : ((1 - tFun (euc4ToEuc2Prod z).1) +
            tFun (euc4ToEuc2Prod z).1 * (sub1E_clampDeriv (η⁻¹ * z i) * η⁻¹)) * d i = 0 := by
          linarith
        have hpos := m2_04b_clampBlend1D_deriv_pos hη0 (ht_bounds (euc4ToEuc2Prod z).1).1
          (ht_bounds (euc4ToEuc2Prod z).1).2 (z i)
        exact (mul_eq_zero.mp hfac).resolve_left hpos.ne'
      have hd2 : d 2 = 0 := hcoord_v 2 (Or.inl rfl)
      have hd3 : d 3 = 0 := hcoord_v 3 (Or.inr rfl)
      have hd_zero : d = 0 := by ext i; fin_cases i <;> assumption
      exact sub_eq_zero.mp hd_zero
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hΦ_id_in : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ R₁ → Φ_cl z = z := fun z hz => by
    have ht0 : tFun (euc4ToEuc2Prod z).1 = 0 := ht_zero _ hz
    dsimp only [Φ_cl, φ_v]; rw [ht0, sub_zero, one_smul, zero_smul, add_zero, euc2ProdToEuc4_euc4ToEuc2Prod]
  have hφ_le_one : ∀ u v : Euc2, ‖v‖ ≤ 1 → ‖φ_v u v‖ ≤ 1 := fun u v hv => by
    have htb := ht_bounds u
    have hcl := (sub1E_clamp2D_norm_lt_one (η⁻¹ • v)).le
    calc ‖(1 - tFun u) • v + tFun u • sub1E_clamp2D (η⁻¹ • v)‖
          ≤ ‖(1 - tFun u) • v‖ + ‖tFun u • sub1E_clamp2D (η⁻¹ • v)‖ := norm_add_le _ _
        _ = (1 - tFun u) * ‖v‖ + tFun u * ‖sub1E_clamp2D (η⁻¹ • v)‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg (sub_nonneg.mpr htb.2), abs_of_nonneg htb.1]
        _ ≤ (1 - tFun u) * 1 + tFun u * 1 := by nlinarith [htb.1, htb.2, norm_nonneg v]
        _ = 1 := by ring
  have hφ_lt_one : ∀ u v : Euc2, ‖v‖ < 1 → ‖φ_v u v‖ < 1 := fun u v hv => by
    have htb := ht_bounds u
    have hcl := sub1E_clamp2D_norm_lt_one (η⁻¹ • v)
    calc ‖(1 - tFun u) • v + tFun u • sub1E_clamp2D (η⁻¹ • v)‖
          ≤ ‖(1 - tFun u) • v‖ + ‖tFun u • sub1E_clamp2D (η⁻¹ • v)‖ := norm_add_le _ _
        _ = (1 - tFun u) * ‖v‖ + tFun u * ‖sub1E_clamp2D (η⁻¹ • v)‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg (sub_nonneg.mpr htb.2), abs_of_nonneg htb.1]
        _ < (1 - tFun u) * 1 + tFun u * 1 := by
            by_cases ht : tFun u = 0
            · rw [ht]; linarith
            · have ht_pos : 0 < tFun u := lt_of_le_of_ne htb.1 (Ne.symm ht)
              nlinarith [htb.2, norm_nonneg v]
        _ = 1 := by ring
  have hφ_zero : ∀ u : Euc2, φ_v u 0 = 0 := fun u => by
    dsimp only [φ_v]; rw [smul_zero, smul_zero, sub1E_clamp2D_zero, smul_zero, add_zero]
  have hΦ_punct : Φ_cl '' (handleToEuc4 '' puncturedDiscBase g hg) ⊆
      handleToEuc4 '' puncturedDiscBase g hg := by
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    let q : StandardHandle :=
      (p.1, ⟨φ_v p.1.1 p.2.1, mem_closedBall_zero_iff.mpr (hφ_le_one p.1.1 p.2.1 (mem_closedBall_zero_iff.mp p.2.2))⟩)
    refine ⟨q, hp, ?_⟩
    simp [Φ_cl, handleToEuc4, q]
  let b_ex_map : attachingRegion → M := fun p => S.baseMap (Φ_cl (handleToEuc4 p.1))
  have hbex_att : ∀ p : attachingRegion, ∃ q : attachingRegion,
      Φ_cl (handleToEuc4 p.1) = handleToEuc4 q.1 ∧ b_ex_map p = (b₀.subDisc (α := 0) (by norm_num) hη0 hη32).map q := fun p => by
    let q : attachingRegion :=
      ⟨(p.1.1, ⟨φ_v p.1.1.1 p.1.2.1, mem_closedBall_zero_iff.mpr
        (hφ_le_one p.1.1.1 p.1.2.1 (mem_closedBall_zero_iff.mp p.1.2.2))⟩), p.2⟩
    refine ⟨q, by simp [Φ_cl, handleToEuc4, q], ?_⟩
    dsimp only [b_ex_map]
    rw [show Φ_cl (handleToEuc4 p.1) = handleToEuc4 q.1 by simp [Φ_cl, handleToEuc4, q], S.agrees_b q]
  have hbex_rng_sub : Set.range b_ex_map ⊆ Set.range (b₀.subDisc (α := 0) (by norm_num) hη0 hη32).map := by
    rintro _ ⟨p, rfl⟩; obtain ⟨q, -, hq⟩ := hbex_att p; exact ⟨q, hq.symm⟩
  let b_ex : FramedDiskBoundary M K :=
    { map := b_ex_map
      isEmbedding := by
        let : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
          ((isCompact_sphere (0 : Euc2) 1).isClosed.preimage (continuous_subtype_val.comp continuous_fst)).isCompact
        have hcont : Continuous b_ex_map := by
          have hsub : Set.range (fun p : attachingRegion => Φ_cl (handleToEuc4 p.1)) ⊆ S.baseOpenDom := by
            rintro _ ⟨p, rfl⟩
            exact S.base_subset_dom (hΦ_punct ⟨handleToEuc4 p.1, ⟨p.1, fun j => by
              by_contra hlt; push Not at hlt
              have hq := punctureBall_norm_lt_quarter hg j hlt.le
              have h1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
              linarith, rfl⟩, rfl⟩)
          have hmap_cont : Continuous (fun p : attachingRegion => Φ_cl (handleToEuc4 p.1)) :=
            hΦ_cd.continuous.comp ((contDiff_euc2ProdToEuc4.continuous).comp
              ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).prodMk
                (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))))
          exact S.contMDiffOn_baseMap.continuousOn.comp_continuous hmap_cont (fun p => hsub ⟨p, rfl⟩)
        have hinj : Function.Injective b_ex_map := fun p₁ p₂ hEq => by
          have hp_mem (p : attachingRegion) : handleToEuc4 p.1 ∈ handleToEuc4 '' puncturedDiscBase g hg :=
            ⟨p.1, fun j => by
              by_contra hlt; push Not at hlt
              have hq := punctureBall_norm_lt_quarter hg j hlt.le
              have h1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
              linarith, rfl⟩
          have h1 := S.injOn_base (hΦ_punct ⟨_, hp_mem p₁, rfl⟩) (hΦ_punct ⟨_, hp_mem p₂, rfl⟩) hEq
          have h2 := hΦ_inj h1
          exact Subtype.ext (isEmbedding_handleToEuc4.injective h2)
        exact (hcont.isClosedEmbedding hinj).isEmbedding
      disjoint_obstacle := (b₀.subDisc (α := 0) (by norm_num) hη0 hη32).disjoint_obstacle.mono_left hbex_rng_sub }
  let baseMap_ex : Euc4 → M := S.baseMap ∘ Φ_cl
  let baseDom_ex : Set Euc4 := Φ_cl ⁻¹' S.baseOpenDom
  have hdom_open : IsOpen baseDom_ex := S.isOpen_baseOpenDom.preimage hΦ_cd.continuous
  have hdom_sub : handleToEuc4 '' puncturedDiscBase g hg ⊆ baseDom_ex :=
    fun z hz => S.base_subset_dom (hΦ_punct ⟨z, hz, rfl⟩)
  have hbm_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ baseMap_ex baseDom_ex :=
    S.contMDiffOn_baseMap.comp hΦ_cd.contMDiff.contMDiffOn (fun _ hz => hz)
  have hbm_bij : ∀ x ∈ baseDom_ex, Function.Bijective (fderiv ℝ (chartAt Euc4 (baseMap_ex x) ∘ baseMap_ex) x) :=
    fun x hx => by
      have h1 : DifferentiableAt ℝ (chartAt Euc4 (S.baseMap (Φ_cl x)) ∘ S.baseMap) (Φ_cl x) := by
        have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (S.baseMap (Φ_cl x))) _ :=
          (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
        exact ((hch.comp (Φ_cl x) (S.contMDiffOn_baseMap.contMDiffAt
          (S.isOpen_baseOpenDom.mem_nhds hx))).contDiffAt).differentiableAt (by simp)
      have h2 : DifferentiableAt ℝ Φ_cl x := (hΦ_cd.differentiable (by simp)) x
      change Function.Bijective (fderiv ℝ ((chartAt Euc4 (S.baseMap (Φ_cl x)) ∘ S.baseMap) ∘ Φ_cl) x)
      rw [fderiv_comp x h1 h2]
      exact (S.bij_fderiv_baseMap (Φ_cl x) hx).comp (hΦ_bij x)
  have hbm_inj : Set.InjOn baseMap_ex (handleToEuc4 '' puncturedDiscBase g hg) :=
    fun z₁ hz₁ z₂ hz₂ hEq => hΦ_inj (S.injOn_base (hΦ_punct ⟨z₁, hz₁, rfl⟩) (hΦ_punct ⟨z₂, hz₂, rfl⟩) hEq)
  have hbm_img_sub : baseMap_ex '' (handleToEuc4 '' puncturedDiscBase g hg) ⊆
      S.baseMap '' (handleToEuc4 '' puncturedDiscBase g hg) := by
    rintro _ ⟨z, hz, rfl⟩; exact ⟨Φ_cl z, hΦ_punct ⟨z, hz, rfl⟩, rfl⟩
  have hbm_seam_eq : ∀ j : Fin g, ∀ p : StandardHandle, p ∈ punctureSeam g j →
      baseMap_ex (handleToEuc4 p) = S.baseMap (handleToEuc4 p) := fun j p hp => by
    have hlt : ‖(p.1 : Euc2)‖ < 1 / 4 := punctureBall_norm_lt_quarter hg j (le_of_eq hp)
    dsimp only [baseMap_ex, Function.comp_apply]
    rw [hΦ_id_in (handleToEuc4 p) (by rw [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith)]
  have hbm_core_eq : baseMap_ex '' (handleToEuc4 '' (puncturedDiscBase g hg ∩ {p : StandardHandle | (p.2 : Euc2) = 0})) =
      S.baseMap '' (handleToEuc4 '' (puncturedDiscBase g hg ∩ {p : StandardHandle | (p.2 : Euc2) = 0})) := by
    have h0 : ∀ p : StandardHandle, (p.2 : Euc2) = 0 → Φ_cl (handleToEuc4 p) = handleToEuc4 p := fun p hp => by
      simp [Φ_cl, handleToEuc4, hp, hφ_zero]
    ext y; constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨handleToEuc4 p, ⟨p, hp, rfl⟩, by simp [baseMap_ex, h0 p hp.2]⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨handleToEuc4 p, ⟨p, hp, rfl⟩, by simp [baseMap_ex, h0 p hp.2]⟩
  let thick_ex : Set M :=
    baseMap_ex '' (handleToEuc4 '' puncturedDiscBase g hg) ∪
      ⋃ j : Fin g, S.torusMap j '' modelPuncturedTorus4D
  have hthick_sub : thick_ex ⊆ S.toThickened.thickening := by
    rw [S.thickening_eq]; exact union_subset_union_left _ hbm_img_sub
  let intBase_open : Set Euc4 :=
    handleToEuc4 '' (handleInterior ∩ {p : StandardHandle | ∀ j : Fin g, punctureRadius g < ‖(p.1 : Euc2) - punctureCenter g j‖})
  have hintBase_isOpen : IsOpen intBase_open := by
    have hEq : intBase_open = {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1 ∧ ‖(euc4ToEuc2Prod z).2‖ < 1 ∧
        ∀ j : Fin g, punctureRadius g < ‖(euc4ToEuc2Prod z).1 - punctureCenter g j‖} := by
      ext z; constructor
      · rintro ⟨p, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
        change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (p.1.1, p.2.1))).1‖ < 1 ∧
          ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (p.1.1, p.2.1))).2‖ < 1 ∧
          ∀ j : Fin g, punctureRadius g < ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (p.1.1, p.2.1))).1 - punctureCenter g j‖
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        exact ⟨mem_ball_zero_iff.mp h1, mem_ball_zero_iff.mp h2, h3⟩
      · rintro ⟨h1, h2, h3⟩
        refine ⟨(⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr h1.le⟩,
          ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr h2.le⟩),
          ⟨⟨mem_ball_zero_iff.mpr h1, mem_ball_zero_iff.mpr h2⟩, h3⟩, ?_⟩
        exact euc2ProdToEuc4_euc4ToEuc2Prod z
    rw [hEq]
    have hfor : {z : Euc4 | ∀ j : Fin g, punctureRadius g < ‖(euc4ToEuc2Prod z).1 - punctureCenter g j‖} =
        ⋂ j : Fin g, {z : Euc4 | punctureRadius g < ‖(euc4ToEuc2Prod z).1 - punctureCenter g j‖} := by
      ext z; simp
    refine IsOpen.inter (s := {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1}) (isOpen_lt euc4FstCLM.continuous.norm continuous_const)
      (IsOpen.inter (s := {z : Euc4 | ‖(euc4ToEuc2Prod z).2‖ < 1})
        (t := {z : Euc4 | ∀ j : Fin g, punctureRadius g < ‖(euc4ToEuc2Prod z).1 - punctureCenter g j‖})
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const) ?_)
    change IsOpen {z : Euc4 | ∀ j : Fin g, punctureRadius g < ‖(euc4ToEuc2Prod z).1 - punctureCenter g j‖}
    rw [hfor]
    exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const
      ((euc4FstCLM.continuous.sub continuous_const).norm)
  have hintBase_sub_dom : intBase_open ⊆ baseDom_ex :=
    (image_mono (fun _ h => fun j => (h.2 j).le)).trans hdom_sub
  let int_ex : Set M :=
    baseMap_ex '' intBase_open ∪
      (⋃ j : Fin g, S.torusMap j '' modelPuncturedTorus4DInt) ∪
      (⋃ j : Fin g, baseMap_ex '' (handleToEuc4 '' (punctureSeam g j ∩ {p : StandardHandle | (p.2 : Euc2) ∈ OpenD2})))
  have hseam_in_pb : ∀ (j : Fin g) (p : StandardHandle), p ∈ punctureSeam g j → p ∈ puncturedDiscBase g hg := by
    intro j p hpS l
    by_cases hlj : l = j
    · subst hlj; exact (show ‖(p.1 : Euc2) - punctureCenter g l‖ = punctureRadius g from hpS).symm.le
    · have hsep := punctureCenter_sep hg hlj
      have htri := norm_sub_norm_le (punctureCenter g l - punctureCenter g j) (p.1.1 - punctureCenter g j)
      have hsub : (punctureCenter g l - punctureCenter g j) - (p.1.1 - punctureCenter g j) =
          punctureCenter g l - p.1.1 := by abel
      rw [hsub, norm_sub_rev (punctureCenter g l) p.1.1] at htri
      have hpS' : ‖p.1.1 - punctureCenter g j‖ = punctureRadius g := hpS
      have hrad : 0 < punctureRadius g := punctureRadius_pos hg
      change punctureRadius g ≤ ‖p.1.1 - punctureCenter g l‖
      linarith
  have htorInt_sub : modelPuncturedTorus4DInt ⊆ modelPuncturedTorus4D := by
    rintro _ ⟨⟨q, v⟩, ⟨hq, _⟩, rfl⟩
    exact ⟨(q, v), ⟨torusPuncturedInt2D_subset hq, trivial⟩, rfl⟩
  have htorCore_sub : modelPuncturedTorusCore ⊆ modelPuncturedTorus4D := by
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨(q, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hq, trivial⟩, rfl⟩
  have hint_isOpen : IsOpen int_ex := by
    let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    let : CompactSpace StandardHandle := inferInstance
    let P_out : Set StandardHandle := {p : StandardHandle | 1 / 4 ≤ ‖(p.1 : Euc2)‖}
    have hPout_cpt : IsCompact P_out :=
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
    have hPout_sub_pb : P_out ⊆ puncturedDiscBase g hg := fun p hp j => by
      by_contra hlt; push Not at hlt
      have hq := punctureBall_norm_lt_quarter hg j hlt.le
      have hp' : (1 / 4 : ℝ) ≤ ‖(p.1 : Euc2)‖ := hp
      linarith
    have hKout_cpt : IsCompact (S.baseMap '' (handleToEuc4 '' P_out)) :=
      (hPout_cpt.image (contDiff_euc2ProdToEuc4.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)))).image_of_continuousOn
        (S.contMDiffOn_baseMap.continuousOn.mono ((image_mono hPout_sub_pb).trans S.base_subset_dom))
    have hEq_open : int_ex = baseMap_ex '' intBase_open ∪ (S.toThickened.intSet \ (S.baseMap '' (handleToEuc4 '' P_out))) := by
      ext y; constructor
      · rintro ((hB | hT) | hSeam)
        · exact Or.inl hB
        · right; refine ⟨by rw [S.intSet_eq]; exact Or.inl (Or.inr hT), ?_⟩
          rintro ⟨_, ⟨p, hp, rfl⟩, hpEq⟩
          rcases mem_iUnion.mp hT with ⟨j, hyTj⟩
          have hinter : S.baseMap (handleToEuc4 p) ∈
              (S.baseMap '' (handleToEuc4 '' puncturedDiscBase g hg)) ∩ (S.torusMap j '' modelPuncturedTorus4D) :=
            ⟨⟨_, ⟨p, hPout_sub_pb hp, rfl⟩, rfl⟩, hpEq.symm ▸ (Set.image_mono htorInt_sub hyTj)⟩
          rw [S.base_inter_torus j] at hinter
          rcases hinter with ⟨_, ⟨q, hq, rfl⟩, hqEq⟩
          have hpq := isEmbedding_handleToEuc4.injective
            (S.injOn_base ⟨q, hseam_in_pb j q hq, rfl⟩ ⟨p, hPout_sub_pb hp, rfl⟩ hqEq)
          have hlt := punctureBall_norm_lt_quarter hg j (le_of_eq hq)
          have hp' : (1 / 4 : ℝ) ≤ ‖(p.1 : Euc2)‖ := hp
          rw [← hpq] at hp'; linarith
        · right
          rcases mem_iUnion.mp hSeam with ⟨j, _, ⟨p, ⟨hpS, hpV⟩, rfl⟩, rfl⟩
          have hse : baseMap_ex (handleToEuc4 p) = S.baseMap (handleToEuc4 p) := hbm_seam_eq j p hpS
          rw [hse]
          refine ⟨by rw [S.intSet_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, ⟨_, ⟨p, ⟨hpS, hpV⟩, rfl⟩, rfl⟩⟩), ?_⟩
          rintro ⟨_, ⟨q, hq, hqEq⟩, hEq'⟩
          rw [← hqEq] at hEq'
          have hpq := isEmbedding_handleToEuc4.injective
            (S.injOn_base ⟨q, hPout_sub_pb hq, rfl⟩ ⟨p, hseam_in_pb j p hpS, rfl⟩ hEq')
          have hlt := punctureBall_norm_lt_quarter hg j (le_of_eq hpS)
          have hq' : (1 / 4 : ℝ) ≤ ‖(q.1 : Euc2)‖ := hq
          rw [hpq] at hq'; linarith
      · rintro (hB | ⟨hyInt, hyNotOut⟩)
        · exact Or.inl (Or.inl hB)
        · rw [S.intSet_eq] at hyInt
          rcases hyInt with (⟨_, ⟨p, hp, rfl⟩, rfl⟩ | hT) | hSeam
          · have hlt : ‖(p.1 : Euc2)‖ < 1 / 4 := by
              by_contra hge; push Not at hge
              exact hyNotOut ⟨_, ⟨p, hge, rfl⟩, rfl⟩
            left; left
            refine ⟨handleToEuc4 p, ⟨p, hp, rfl⟩, ?_⟩
            dsimp only [baseMap_ex, Function.comp_apply]
            rw [hΦ_id_in (handleToEuc4 p) (by rw [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith)]
          · exact Or.inl (Or.inr hT)
          · right
            rcases mem_iUnion.mp hSeam with ⟨j, _, ⟨p, ⟨hpS, hpV⟩, rfl⟩, rfl⟩
            exact mem_iUnion.mpr ⟨j, ⟨_, ⟨p, ⟨hpS, hpV⟩, rfl⟩, hbm_seam_eq j p hpS⟩⟩
    rw [hEq_open]
    exact (m2_04b_isOpen_image_localDiffeo hdom_open hintBase_isOpen hintBase_sub_dom hbm_cd hbm_bij).union
      (S.toThickened.isOpen_intSet.sdiff hKout_cpt.isClosed)
  have hint_sub_thick : int_ex ⊆ thick_ex := by
    rintro y ((⟨_, ⟨p, hp, rfl⟩, rfl⟩ | hT) | hSeam)
    · exact Or.inl ⟨_, ⟨p, fun j => (hp.2 j).le, rfl⟩, rfl⟩
    · rcases mem_iUnion.mp hT with ⟨j, hy⟩
      exact Or.inr (mem_iUnion.mpr ⟨j, Set.image_mono htorInt_sub hy⟩)
    · rcases mem_iUnion.mp hSeam with ⟨j, _, ⟨p, ⟨hpS, _⟩, rfl⟩, rfl⟩
      exact Or.inl ⟨_, ⟨p, hseam_in_pb j p hpS, rfl⟩, rfl⟩
  have hint_sub_orig : int_ex ⊆ S.toThickened.intSet := by
    rintro y ((⟨_, ⟨p, ⟨⟨hp1, hp2⟩, hp3⟩, rfl⟩, rfl⟩ | hT) | hSeam)
    · rw [S.intSet_eq]; left; left
      let q : StandardHandle := (p.1, ⟨φ_v p.1.1 p.2.1, mem_closedBall_zero_iff.mpr
        (hφ_le_one p.1.1 p.2.1 (mem_closedBall_zero_iff.mp p.2.2))⟩)
      refine ⟨handleToEuc4 q, ⟨q, ⟨⟨hp1, mem_ball_zero_iff.mpr (hφ_lt_one p.1.1 p.2.1 (mem_ball_zero_iff.mp hp2))⟩, hp3⟩, rfl⟩, ?_⟩
      simp [baseMap_ex, Φ_cl, handleToEuc4, q]
    · rw [S.intSet_eq]; exact Or.inl (Or.inr hT)
    · rw [S.intSet_eq]; right
      rcases mem_iUnion.mp hSeam with ⟨j, _, ⟨p, ⟨hpS, hpV⟩, rfl⟩, rfl⟩
      exact mem_iUnion.mpr ⟨j, ⟨_, ⟨p, ⟨hpS, hpV⟩, rfl⟩, (hbm_seam_eq j p hpS).symm⟩⟩
  let T_ex : ThickenedSurface4D b_ex :=
    { genus := g
      thickening := thick_ex
      isCompact_thickening := by
        let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
        let : CompactSpace StandardHandle := inferInstance
        have hpb_eq : puncturedDiscBase g hg =
            ⋂ j : Fin g, {p : StandardHandle | punctureRadius g ≤ ‖(p.1 : Euc2) - punctureCenter g j‖} := by
          ext p; simp [puncturedDiscBase]
        have hpb_cpt : IsCompact (puncturedDiscBase g hg) := by
          rw [hpb_eq]
          exact (isClosed_iInter fun j => isClosed_le continuous_const
            (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm)).isCompact
        have h1 : IsCompact (baseMap_ex '' (handleToEuc4 '' puncturedDiscBase g hg)) :=
          (hpb_cpt.image (contDiff_euc2ProdToEuc4.continuous.comp
            ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)))).image_of_continuousOn
            (hbm_cd.continuousOn.mono hdom_sub)
        have h2 : IsCompact (⋃ j : Fin g, S.torusMap j '' modelPuncturedTorus4D) :=
          isCompact_iUnion fun j => step1_isCompact_modelPuncturedTorus4D.image_of_continuousOn
            ((S.contMDiffOn_torusMap j).continuousOn.mono (S.torus_subset_dom j))
        exact h1.union h2
      disjoint_K := S.toThickened.disjoint_K.mono_left hthick_sub
      bdry_subset := by
        rintro _ ⟨p, rfl⟩
        exact Or.inl ⟨_, ⟨p.1, fun j => by
          by_contra hlt; push Not at hlt
          have hq := punctureBall_norm_lt_quarter hg j hlt.le
          have h1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
          linarith, rfl⟩, rfl⟩
      intSet := int_ex
      isOpen_intSet := hint_isOpen
      intSet_subset := hint_sub_thick
      coreSurface := S.toThickened.coreSurface
      isCompact_coreSurface := S.toThickened.isCompact_coreSurface
      coreSurface_subset := by
        rw [S.coreSurface_eq, ← hbm_core_eq]
        exact union_subset_union (image_mono (image_mono inter_subset_left))
          (iUnion_mono fun j => Set.image_mono htorCore_sub)
      isSmooth2DTrace_core := S.toThickened.isSmooth2DTrace_core
      core_bdry_subset := by
        rintro _ ⟨z, -, rfl⟩
        let pa : attachingRegion := ⟨(boundaryS1ToD2 z, ⟨0, mem_closedBall_self zero_le_one⟩), z.2⟩
        have h0 : b_ex.map pa = (b₀.subDisc (α := 0) (by norm_num) hη0 hη32).map pa := by
          change S.baseMap (Φ_cl (handleToEuc4 pa.1)) = _
          have hcl0 : Φ_cl (handleToEuc4 pa.1) = handleToEuc4 pa.1 := by
            simp [Φ_cl, handleToEuc4, pa, hφ_zero]
          rw [hcl0]; exact S.agrees_b pa
        change b_ex.map pa ∈ S.toThickened.coreSurface
        rw [h0]; exact S.toThickened.core_bdry_subset ⟨z, trivial, rfl⟩
      basisA := S.toThickened.basisA
      basisB := S.toThickened.basisB
      basisA_subset := fun j => ((S.basisA_subset_bdry j).trans sdiff_subset).trans
        ((subset_iUnion (fun l => S.torusMap l '' modelPuncturedTorus4D) j).trans subset_union_right)
      basisB_subset := fun j => ((S.basisB_subset_bdry j).trans sdiff_subset).trans
        ((subset_iUnion (fun l => S.torusMap l '' modelPuncturedTorus4D) j).trans subset_union_right)
      basis_pairwiseDisjoint := S.toThickened.basis_pairwiseDisjoint }
  let S_ex : SmoothModelSurfaceStage4D b_ex :=
    { toThickened := T_ex
      genus_pos := hg
      baseMap := baseMap_ex
      baseOpenDom := baseDom_ex
      isOpen_baseOpenDom := hdom_open
      contMDiffOn_baseMap := hbm_cd
      bij_fderiv_baseMap := hbm_bij
      base_subset_dom := hdom_sub
      injOn_base := hbm_inj
      agrees_b := fun _ => rfl
      torusMap := S.torusMap
      torusOpenDom := S.torusOpenDom
      isOpen_torusOpenDom := S.isOpen_torusOpenDom
      contMDiffOn_torusMap := S.contMDiffOn_torusMap
      bij_fderiv_torusMap := S.bij_fderiv_torusMap
      torus_subset_dom := S.torus_subset_dom
      injOn_torus := S.injOn_torus
      torus_pw_disjoint := S.torus_pw_disjoint
      seamParam := S.seamParam
      seam_glue := fun j p => by
        have hmem : punctureSeamMap g hg j p ∈ punctureSeam g j := by
          change ‖(punctureSeamMap g hg j p).1.1 - punctureCenter g j‖ = punctureRadius g
          simp [punctureSeamMap, norm_smul, Real.norm_eq_abs, abs_of_pos (punctureRadius_pos hg),
            mem_sphere_zero_iff_norm.mp p.2]
        rw [hbm_seam_eq j _ hmem, S.seam_glue j p]
      base_inter_torus := fun j => by
        ext y; constructor
        · rintro ⟨hyB, hyT⟩
          have hy0 : y ∈ (S.baseMap '' (handleToEuc4 '' puncturedDiscBase g hg)) ∩ (S.torusMap j '' modelPuncturedTorus4D) :=
            ⟨hbm_img_sub hyB, hyT⟩
          rw [S.base_inter_torus j] at hy0
          rcases hy0 with ⟨_, ⟨p, hp, rfl⟩, hyEq⟩
          exact ⟨handleToEuc4 p, ⟨p, hp, rfl⟩, (hbm_seam_eq j p hp).trans hyEq⟩
        · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
          have hmem : S.baseMap (handleToEuc4 p) ∈
              (S.baseMap '' (handleToEuc4 '' puncturedDiscBase g hg)) ∩ (S.torusMap j '' modelPuncturedTorus4D) := by
            rw [S.base_inter_torus j]; exact ⟨handleToEuc4 p, ⟨p, hp, rfl⟩, rfl⟩
          rw [hbm_seam_eq j p hp]
          exact ⟨⟨handleToEuc4 p, ⟨p, hseam_in_pb j p hp, rfl⟩, hbm_seam_eq j p hp⟩, hmem.2⟩
      thickening_eq := rfl
      intSet_eq := rfl
      coreSurface_eq := by dsimp only [T_ex]; rw [S.coreSurface_eq, ← hbm_core_eq]
      basisA_subset_bdry := fun j => (S.basisA_subset_bdry j).trans (sdiff_subset_sdiff_right hint_sub_orig)
      basisB_subset_bdry := fun j => (S.basisB_subset_bdry j).trans (sdiff_subset_sdiff_right hint_sub_orig)
      basisA_eq := S.basisA_eq
      basisB_eq := S.basisB_eq }
  let G_ex : SmoothModelGrope4D b_ex (a + 1) :=
    { stage := S_ex
      childA := G_thin.childA
      childB := G_thin.childB
      childA_inter_stage := fun j => Subset.antisymm
        ((inter_subset_inter_right _ hthick_sub).trans (G_thin.childA_inter_stage j).subset)
        (subset_inter (SmoothModelGrope4D.bdry_subset_bodyCarrier (G_thin.childA j)) (S_ex.toThickened.basisA_subset j))
      childB_inter_stage := fun j => Subset.antisymm
        ((inter_subset_inter_right _ hthick_sub).trans (G_thin.childB_inter_stage j).subset)
        (subset_inter (SmoothModelGrope4D.bdry_subset_bodyCarrier (G_thin.childB j)) (S_ex.toThickened.basisB_subset j))
      child_body_pw := G_thin.child_body_pw
      child_openCaps_disj_body := fun x =>
        (G_thin.child_openCaps_disj_body x).mono_right
          (union_subset_union_left _ (union_subset_union_left _ hthick_sub)) }
  have hCol_ex : (G_ex.stage.baseMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
      (C₀.disc.extMap ∘ complexTwoToEuc4CLE_A8) := by
    let U_col : Set complexTwoSpace :=
      {q : complexTwoSpace | R₂ < ‖q.1‖ ∧ ‖q.2‖ < η / 4}
    have hUcol_open : IsOpen U_col :=
      (isOpen_lt continuous_const continuous_fst.norm).inter
        (isOpen_lt continuous_snd.norm continuous_const)
    have hUcol_att : attachingCircle ⊆ U_col := fun q hq => by
      obtain ⟨h1, h2⟩ := attachingCircle_iff.mp hq
      refine ⟨by linarith, by rw [h2, norm_zero]; positivity⟩
    filter_upwards [hUcol_open.mem_nhdsSet.mpr hUcol_att] with q hq
    let z := complexTwoToEuc4CLE_A8 q
    have hz1 : ‖(euc4ToEuc2Prod z).1‖ = ‖q.1‖ := by
      simp [z, complexTwoToEuc4CLE_A8_apply]
    have hz2 : ‖(euc4ToEuc2Prod z).2‖ = ‖q.2‖ := by
      simp [z, complexTwoToEuc4CLE_A8_apply]
    have ht1 : tFun (euc4ToEuc2Prod z).1 = 1 := ht_one _ (by rw [hz1]; exact hq.1.le)
    have hv_small : ‖η⁻¹ • (euc4ToEuc2Prod z).2‖ ≤ 1 / 4 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hη0, hz2]
      have h1 : ‖q.2‖ < η / 4 := hq.2
      rw [inv_mul_le_iff₀ hη0]; linarith
    have hφ_eq : φ_v (euc4ToEuc2Prod z).1 (euc4ToEuc2Prod z).2 = η⁻¹ • (euc4ToEuc2Prod z).2 := by
      dsimp only [φ_v]; rw [ht1, sub_self, zero_smul, zero_add, one_smul, sub1E_clamp2D_eq_self hv_small]
    have hΦ_eq : Φ_cl z = euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, η⁻¹ • (euc4ToEuc2Prod z).2) := by
      dsimp only [Φ_cl]; rw [hφ_eq]
    change S.baseMap (Φ_cl z) = C₀.disc.extMap z
    rw [hΦ_eq, hCol_thin _ (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hz1]; linarith [hq.1]),
      euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, mul_inv_cancel₀ hη0.ne', one_smul,
      euc2ProdToEuc4_euc4ToEuc2Prod]
  have hbody_sdiff : SmoothModelGrope4D.bodyCarrier G_ex \ Set.range b_ex.map ⊆
      SmoothModelGrope4D.bodyCarrier G_thin \ Set.range (b₀.subDisc (α := 0) (by norm_num) hη0 hη32).map := by
    rintro y ⟨hyEx, hyNb⟩
    refine ⟨union_subset_union_left _ (union_subset_union_left _ hthick_sub) hyEx, fun hyB0 => ?_⟩
    rcases hyEx with (hySt | hyA) | hyB
    · rcases hySt with ⟨_, ⟨p, hp, rfl⟩, rfl⟩ | hyTor
      · rcases hyB0 with ⟨q, hq⟩
        rw [← S.agrees_b q] at hq
        have hq_pb : q.1 ∈ puncturedDiscBase g hg := fun l => by
          by_contra hlt; push Not at hlt
          have := punctureBall_norm_lt_quarter hg l hlt.le
          have h1 : ‖(q.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
          linarith
        have hp_q : Φ_cl (handleToEuc4 p) = handleToEuc4 q.1 :=
          S.injOn_base (hΦ_punct ⟨handleToEuc4 p, ⟨p, hp, rfl⟩, rfl⟩) ⟨q.1, hq_pb, rfl⟩ hq.symm
        have hp1 : ‖(p.1 : Euc2)‖ = 1 := by
          have hfst := congrArg (fun z : Euc4 => (euc4ToEuc2Prod z).1) hp_q
          simp only [Φ_cl, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at hfst
          rw [hfst]; exact mem_sphere_zero_iff_norm.mp q.2
        exact hyNb ⟨⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩, rfl⟩
      · rcases mem_iUnion.mp hyTor with ⟨j, hj⟩
        exact Set.disjoint_left.mp (torusMap_disjoint_bdy S j) hj hyB0
    · rcases mem_iUnion.mp hyA with ⟨j, hj⟩
      have hm : y ∈ SmoothModelGrope4D.bodyCarrier (G_thin.childA j) ∩ S.toThickened.thickening :=
        ⟨hj, S.toThickened.bdry_subset hyB0⟩
      rw [G_thin.childA_inter_stage j] at hm
      exact Set.disjoint_left.mp (torusMap_disjoint_bdy S j) (S.basisA_subset_bdry j hm).1 hyB0
    · rcases mem_iUnion.mp hyB with ⟨j, hj⟩
      have hm : y ∈ SmoothModelGrope4D.bodyCarrier (G_thin.childB j) ∩ S.toThickened.thickening :=
        ⟨hj, S.toThickened.bdry_subset hyB0⟩
      rw [G_thin.childB_inter_stage j] at hm
      exact Set.disjoint_left.mp (torusMap_disjoint_bdy S j) (S.basisB_subset_bdry j hm).1 hyB0
  exact ⟨b_ex, G_ex, hCol_ex, hbex_rng_sub,
    union_subset_union_left _ (union_subset_union_left _ hthick_sub), hbody_sdiff, rfl, rfl,
    ⟨rfl, fun j => ⟨rfl, rfl⟩, fun j => ⟨rfl, rfl⟩⟩⟩

end ZeroExpCollarRestore

/-! ## Section 2 — Generic IFT + Bump-Recentering Parallel Copies on a Planar Patch -/

section PlanarPatchParallelCopies

private def m2_04b_bump2D (u : Euc2) : ℝ :=
  1 - Real.smoothTransition ((‖u‖ ^ 2 - (1 / 4 : ℝ) ^ 2) / ((3 / 4 : ℝ) ^ 2 - (1 / 4 : ℝ) ^ 2))

private lemma m2_04b_bump2D_props :
    ContDiff ℝ ∞ m2_04b_bump2D ∧
    (∀ u : Euc2, 0 ≤ m2_04b_bump2D u ∧ m2_04b_bump2D u ≤ 1) ∧
    (∀ u : Euc2, ‖u‖ ≤ 1 / 4 → m2_04b_bump2D u = 1) ∧
    (∀ u : Euc2, 3 / 4 ≤ ‖u‖ → m2_04b_bump2D u = 0) ∧
    (∃ M_ψ : ℝ, 1 ≤ M_ψ ∧ ∀ u : Euc2, ‖fderiv ℝ m2_04b_bump2D u‖ ≤ M_ψ) := by
  have hsq_cd : ContDiff ℝ ∞ (fun u : Euc2 => ‖u‖ ^ 2) := by
    rw [show (fun u : Euc2 => ‖u‖ ^ 2) = fun u => u 0 ^ 2 + u 1 ^ 2 from funext euc2_norm_sq_expand]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)
  have hcd : ContDiff ℝ ∞ m2_04b_bump2D :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp ((hsq_cd.sub contDiff_const).div_const _))
  have hd_pos : (0 : ℝ) < (3 / 4 : ℝ) ^ 2 - (1 / 4 : ℝ) ^ 2 := by norm_num
  have h01 : ∀ u : Euc2, 0 ≤ m2_04b_bump2D u ∧ m2_04b_bump2D u ≤ 1 := fun u =>
    ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _), sub_le_self 1 (Real.smoothTransition.nonneg _)⟩
  have hone : ∀ u : Euc2, ‖u‖ ≤ 1 / 4 → m2_04b_bump2D u = 1 := fun u hu => by
    unfold m2_04b_bump2D
    rw [Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg u]) hd_pos.le), sub_zero]
  have hzero : ∀ u : Euc2, 3 / 4 ≤ ‖u‖ → m2_04b_bump2D u = 0 := fun u hu => by
    unfold m2_04b_bump2D
    rw [Real.smoothTransition.one_of_one_le
      ((one_le_div hd_pos).mpr (by nlinarith [norm_nonneg u])), sub_self]
  have hfd_cont : Continuous (fun u : Euc2 => ‖fderiv ℝ m2_04b_bump2D u‖) :=
    (hcd.continuous_fderiv (by simp)).norm
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : Euc2) 1).exists_bound_of_continuousOn hfd_cont.continuousOn
  refine ⟨hcd, h01, hone, hzero, max 1 M₀, le_max_left _ _, fun u => ?_⟩
  by_cases hu : ‖u‖ ≤ 1
  · have hb := hM₀ u (mem_closedBall_zero_iff.mpr hu)
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hb
    exact hb.trans (le_max_right _ _)
  · push Not at hu
    have hev : m2_04b_bump2D =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (show (3 / 4 : ℝ) < ‖u‖ by linarith)] with w hw
      exact hzero w hw.le
    rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]
    exact le_trans zero_le_one (le_max_left _ _)

/-- Smooth compactly-supported recentering of a `SmoothCap4D b` sending `0 ↦ x₀` (for tiny `x₀`)
while keeping `b`, `range disc.framing`, and `Injective disc.framing` IDENTICAL! -/
private lemma m2_04b_cap_recenter
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    (hC_inj : Set.InjOn C.disc.framing Set.univ)
    {M_ψ : ℝ} (hM1 : 1 ≤ M_ψ) (hM_bd : ∀ u : Euc2, ‖fderiv ℝ m2_04b_bump2D u‖ ≤ M_ψ)
    {x₀ : Euc2} (hx₀ : ‖x₀‖ ≤ min (1 / 8) (1 / (2 * M_ψ))) :
    ∃ C' : SmoothCap4D b,
      Set.range C'.disc.framing = Set.range C.disc.framing ∧
      Set.InjOn C'.disc.framing Set.univ ∧
      C'.disc.core ⟨0, mem_closedBall_self zero_le_one⟩ =
        C.disc.core ⟨x₀, mem_closedBall_zero_iff.mpr (hx₀.trans ((min_le_left _ _).trans (by norm_num)))⟩ ∧
      (∀ u : ClosedD2, ∃ w : ClosedD2, C'.disc.core u = C.disc.core w ∧
        (u = ⟨0, mem_closedBall_self zero_le_one⟩ ↔ w = ⟨x₀, mem_closedBall_zero_iff.mpr (hx₀.trans ((min_le_left _ _).trans (by norm_num)))⟩)) ∧
      (∀ w : Euc2, ‖w‖ < 1 / 4 → discCoreMap4D C'.disc w = discCoreMap4D C.disc (w + x₀)) := by
  obtain ⟨hψ_cd, hψ_01, hψ_one, hψ_zero, -⟩ := m2_04b_bump2D_props
  have hM0 : 0 < M_ψ := by linarith
  have hx18 : ‖x₀‖ ≤ 1 / 8 := hx₀.trans (min_le_left _ _)
  have hxM : ‖x₀‖ * M_ψ ≤ 1 / 2 := by
    have h := hx₀.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h; linarith
  let g : Euc2 → Euc2 := fun u => m2_04b_bump2D u • x₀
  have hg_cd : ContDiff ℝ ∞ g := hψ_cd.smul contDiff_const
  have hg_fd_le : ∀ u : Euc2, ‖fderiv ℝ g u‖ ≤ 1 / 2 := fun u => by
    have hfd : HasFDerivAt g ((fderiv ℝ m2_04b_bump2D u).smulRight x₀) u :=
      (hψ_cd.differentiable (by simp) u).hasFDerivAt.smul_const x₀
    rw [hfd.fderiv]
    calc ‖(fderiv ℝ m2_04b_bump2D u).smulRight x₀‖
          ≤ ‖fderiv ℝ m2_04b_bump2D u‖ * ‖x₀‖ := by
            refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun v => ?_
            simp only [ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs]
            calc |fderiv ℝ m2_04b_bump2D u v| * ‖x₀‖
                  ≤ (‖fderiv ℝ m2_04b_bump2D u‖ * ‖v‖) * ‖x₀‖ :=
                    mul_le_mul_of_nonneg_right (Real.norm_eq_abs _ ▸ ContinuousLinearMap.le_opNorm (fderiv ℝ m2_04b_bump2D u) v) (norm_nonneg _)
                _ = ‖fderiv ℝ m2_04b_bump2D u‖ * ‖x₀‖ * ‖v‖ := by ring
        _ ≤ M_ψ * ‖x₀‖ := mul_le_mul_of_nonneg_right (hM_bd u) (norm_nonneg _)
        _ ≤ 1 / 2 := by linarith
  have hg_lip : LipschitzWith (⟨1 / 2, by norm_num⟩ : NNReal) g :=
    lipschitzWith_of_nnnorm_fderiv_le (fun u => (hg_cd.differentiable (by simp)) u)
      (fun u => by change ‖fderiv ℝ g u‖ ≤ 1 / 2; exact hg_fd_le u)
  let σ : Euc2 → Euc2 := fun u => u + g u
  have hσ_cd : ContDiff ℝ ∞ σ := contDiff_id.add hg_cd
  have hσ_inj : Function.Injective σ := fun u₁ u₂ hEq => by
    have hsub : u₁ - u₂ = -(g u₁ - g u₂) := by
      have : u₁ + g u₁ = u₂ + g u₂ := hEq
      rw [eq_neg_iff_add_eq_zero]
      calc (u₁ - u₂) + (g u₁ - g u₂) = (u₁ + g u₁) - (u₂ + g u₂) := by abel
        _ = 0 := sub_eq_zero.mpr this
    have hnorm : ‖u₁ - u₂‖ ≤ (1 / 2 : ℝ) * ‖u₁ - u₂‖ := by
      calc ‖u₁ - u₂‖ = ‖-(g u₁ - g u₂)‖ := congrArg norm hsub
        _ = ‖g u₁ - g u₂‖ := norm_neg _
        _ ≤ (1 / 2 : ℝ) * ‖u₁ - u₂‖ := by
            have hlip := hg_lip.dist_le_mul u₁ u₂
            rw [dist_eq_norm, dist_eq_norm] at hlip
            exact le_trans hlip (le_of_eq (by rfl))
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith))
  have hσ_surj : Function.Surjective σ := fun y => by
    let T : Euc2 → Euc2 := fun u => y - g u
    have hT_c : ContractingWith (⟨1 / 2, by norm_num⟩ : NNReal) T :=
      ⟨NNReal.coe_lt_coe.mp (by norm_num : ((⟨1 / 2, by norm_num⟩ : NNReal) : ℝ) < (1 : NNReal)),
        LipschitzWith.of_dist_le_mul fun u₁ u₂ => by
        dsimp only [T]
        rw [dist_eq_norm, show (y - g u₁) - (y - g u₂) = -(g u₁ - g u₂) by abel, norm_neg, ← dist_eq_norm]
        exact hg_lip.dist_le_mul u₁ u₂⟩
    obtain ⟨u, hu, -, -⟩ := hT_c.exists_fixedPoint 0 (by simp)
    exact ⟨u, by
      change u + g u = y
      have hu' : y - g u = u := hu
      exact eq_sub_iff_add_eq.mp hu'.symm⟩
  have hσ_bij_fd : ∀ u : Euc2, Function.Bijective (fderiv ℝ σ u) := fun u => by
    have hinj : Function.Injective (fderiv ℝ σ u) := fun v₁ v₂ hEq => by
      have hfd : fderiv ℝ σ u = ContinuousLinearMap.id ℝ Euc2 + fderiv ℝ g u :=
        ((hasFDerivAt_id u).add ((hg_cd.differentiable (by simp) u).hasFDerivAt)).fderiv
      have hsub : fderiv ℝ σ u (v₁ - v₂) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr hEq
      rw [hfd, add_apply, ContinuousLinearMap.id_apply] at hsub
      have hle : ‖v₁ - v₂‖ ≤ (1 / 2 : ℝ) * ‖v₁ - v₂‖ := by
        have h1 : v₁ - v₂ = -(fderiv ℝ g u (v₁ - v₂)) := eq_neg_of_add_eq_zero_left hsub
        calc ‖v₁ - v₂‖ = ‖-(fderiv ℝ g u (v₁ - v₂))‖ := congrArg norm h1
          _ = ‖fderiv ℝ g u (v₁ - v₂)‖ := norm_neg _
          _ ≤ ‖fderiv ℝ g u‖ * ‖v₁ - v₂‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (1 / 2 : ℝ) * ‖v₁ - v₂‖ := mul_le_mul_of_nonneg_right (hg_fd_le u) (norm_nonneg _)
      exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith))
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hσ_out : ∀ u : Euc2, 3 / 4 ≤ ‖u‖ → σ u = u := fun u hu => by
    dsimp only [σ, g]; rw [hψ_zero u hu, zero_smul, add_zero]
  have hσ_in : ∀ u : Euc2, ‖u‖ ≤ 1 / 4 → σ u = u + x₀ := fun u hu => by
    dsimp only [σ, g]; rw [hψ_one u hu, one_smul]
  have hσ_closedD2 : ∀ u : Euc2, ‖u‖ ≤ 1 → ‖σ u‖ ≤ 1 := fun u hu => by
    by_cases h34 : 3 / 4 ≤ ‖u‖
    · rw [hσ_out u h34]; exact hu
    · push Not at h34
      calc ‖u + m2_04b_bump2D u • x₀‖ ≤ ‖u‖ + ‖m2_04b_bump2D u • x₀‖ := norm_add_le _ _
        _ = ‖u‖ + m2_04b_bump2D u * ‖x₀‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hψ_01 u).1]
        _ ≤ 3 / 4 + 1 * (1 / 8) := by nlinarith [(hψ_01 u).2, norm_nonneg x₀]
        _ ≤ 1 := by norm_num
  have hσ_openD2 : ∀ u : Euc2, ‖u‖ < 1 → ‖σ u‖ < 1 := fun u hu => by
    by_cases h34 : 3 / 4 ≤ ‖u‖
    · rw [hσ_out u h34]; exact hu
    · push Not at h34
      calc ‖u + m2_04b_bump2D u • x₀‖ ≤ ‖u‖ + ‖m2_04b_bump2D u • x₀‖ := norm_add_le _ _
        _ = ‖u‖ + m2_04b_bump2D u * ‖x₀‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hψ_01 u).1]
        _ ≤ 3 / 4 + 1 * (1 / 8) := by nlinarith [(hψ_01 u).2, norm_nonneg x₀]
        _ < 1 := by norm_num
  have hσ_pre_closedD2 : ∀ u : Euc2, ‖σ u‖ ≤ 1 → ‖u‖ ≤ 1 := fun u hsu => by
    by_contra hgt; push Not at hgt
    rw [hσ_out u (by linarith)] at hsu; linarith
  let sig4 : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (σ (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  have hsig4_cd : ContDiff ℝ ∞ sig4 :=
    contDiff_euc2ProdToEuc4.comp ((hσ_cd.comp euc4FstCLM.contDiff).prodMk euc4SndCLM.contDiff)
  have hsig4_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ sig4 z) := fun z => by
    have hinj : Function.Injective (fderiv ℝ sig4 z) := fun w₁ w₂ hEq => by
      have hfd : HasFDerivAt sig4 (euc2ProdToEuc4CLM.comp
          (((fderiv ℝ σ (euc4ToEuc2Prod z).1).comp euc4FstCLM).prod euc4SndCLM)) z :=
        euc2ProdToEuc4CLM.hasFDerivAt.comp z
          ((((hσ_cd.differentiable (by simp) _).hasFDerivAt).comp z euc4FstCLM.hasFDerivAt).prodMk
            euc4SndCLM.hasFDerivAt)
      rw [hfd.fderiv] at hEq
      have h1 := congrArg euc4FstCLM hEq
      have h2 := congrArg euc4SndCLM hEq
      have h1' : (fderiv ℝ σ (euc4ToEuc2Prod z).1) (euc4FstCLM w₁) =
          (fderiv ℝ σ (euc4ToEuc2Prod z).1) (euc4FstCLM w₂) := by
        simpa [ContinuousLinearMap.comp_apply, euc4FstCLM, euc2ProdToEuc4CLM] using h1
      have h2' : euc4SndCLM w₁ = euc4SndCLM w₂ := by
        simpa [ContinuousLinearMap.comp_apply, euc4SndCLM, euc2ProdToEuc4CLM] using h2
      have hf := (hσ_bij_fd (euc4ToEuc2Prod z).1).1 h1'
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod w₁, ← euc2ProdToEuc4_euc4ToEuc2Prod w₂]
      exact congrArg euc2ProdToEuc4 (Prod.ext hf h2')
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let toH (p : StandardHandle) : StandardHandle :=
    (⟨σ p.1.1, mem_closedBall_zero_iff.mpr (hσ_closedD2 p.1.1 (mem_closedBall_zero_iff.mp p.1.2))⟩, p.2)
  have htoH_eq (p : StandardHandle) : sig4 (handleToEuc4 p) = handleToEuc4 (toH p) := by
    simp [sig4, handleToEuc4, toH]
  have htoH_bij : Function.Bijective toH := by
    refine ⟨fun p₁ p₂ hEq => Prod.ext (Subtype.ext (hσ_inj (congrArg (fun q : StandardHandle => (q.1 : Euc2)) hEq)))
      (congrArg Prod.snd hEq : (toH p₁).2 = (toH p₂).2), fun q => ?_⟩
    obtain ⟨u, hu⟩ := hσ_surj q.1.1
    have hu1 : ‖u‖ ≤ 1 := hσ_pre_closedD2 u (hu.symm ▸ mem_closedBall_zero_iff.mp q.1.2)
    exact ⟨(⟨u, mem_closedBall_zero_iff.mpr hu1⟩, q.2), Prod.ext (Subtype.ext hu) rfl⟩
  let F' : CInfFramedDisc b :=
    { extMap := C.disc.extMap ∘ sig4
      contMDiff_extMap := C.disc.contMDiff_extMap.comp hsig4_cd.contMDiff
      framing := C.disc.framing.comp ⟨toH, (Continuous.prodMk
        ((hσ_cd.continuous.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _) continuous_snd)⟩
      extMap_eq := fun p => by
        change C.disc.extMap (sig4 (handleToEuc4 p)) = C.disc.framing (toH p)
        rw [htoH_eq p, C.disc.extMap_eq (toH p)]
      agrees_boundary := fun p => by
        have h1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
        have hp_eq : toH p.1 = p.1 := Prod.ext (Subtype.ext (hσ_out p.1.1 (by linarith))) rfl
        change C.disc.framing (toH p.1) = b.map p
        rw [hp_eq]; exact C.disc.agrees_boundary p
      disjoint_K := by
        have hrng : Set.range (C.disc.framing.comp ⟨toH, (Continuous.prodMk
            ((hσ_cd.continuous.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _) continuous_snd)⟩) =
            Set.range C.disc.framing := by
          ext y; constructor
          · rintro ⟨p, rfl⟩; exact ⟨toH p, rfl⟩
          · rintro ⟨q, rfl⟩; obtain ⟨p, rfl⟩ := htoH_bij.2 q; exact ⟨p, rfl⟩
        rw [hrng]; exact C.disc.disjoint_K
      locally_injective := fun _ => ⟨Set.univ, Filter.univ_mem, fun p₁ _ p₂ _ hEq =>
        htoH_bij.1 (hC_inj (mem_univ _) (mem_univ _) hEq)⟩ }
  let C' : SmoothCap4D b :=
    { disc := F'
      bij_fderiv := fun p => by
        have h1 : DifferentiableAt ℝ (chartAt Euc4 (C.disc.extMap (sig4 (handleToEuc4 p))) ∘ C.disc.extMap) (sig4 (handleToEuc4 p)) := by
          have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (C.disc.extMap (sig4 (handleToEuc4 p)))) _ :=
            (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
              ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
          exact ((hch.comp _ C.disc.contMDiff_extMap.contMDiffAt).contDiffAt).differentiableAt (by simp)
        have h2 : DifferentiableAt ℝ sig4 (handleToEuc4 p) := (hsig4_cd.differentiable (by simp)) _
        change Function.Bijective (fderiv ℝ ((chartAt Euc4 (C.disc.extMap (sig4 (handleToEuc4 p))) ∘ C.disc.extMap) ∘ sig4) (handleToEuc4 p))
        rw [fderiv_comp _ h1 h2, htoH_eq p]
        exact (C.bij_fderiv (toH p)).comp (hsig4_bij (handleToEuc4 p))
      open_disj_bdy := by
        rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hb
        have hopen : ((toH p).1 : Euc2) ∈ OpenD2 :=
          mem_ball_zero_iff.mpr (hσ_openD2 p.1.1 (mem_ball_zero_iff.mp hp))
        exact Set.disjoint_left.mp C.open_disj_bdy ⟨toH p, hopen, rfl⟩ hb }
  have hC'_rng : Set.range C'.disc.framing = Set.range C.disc.framing := by
    ext y; constructor
    · rintro ⟨p, rfl⟩; exact ⟨toH p, rfl⟩
    · rintro ⟨q, rfl⟩; obtain ⟨p, rfl⟩ := htoH_bij.2 q; exact ⟨p, rfl⟩
  have hC'_inj : Set.InjOn C'.disc.framing Set.univ := fun p₁ _ p₂ _ hEq =>
    htoH_bij.1 (hC_inj (mem_univ _) (mem_univ _) hEq)
  refine ⟨C', hC'_rng, hC'_inj, ?_, ?_, ?_⟩
  · change C.disc.core ⟨σ 0, _⟩ = C.disc.core ⟨x₀, _⟩
    congr 1; apply Subtype.ext; change σ 0 = x₀; rw [hσ_in 0 (by simp), zero_add]
  · intro u
    let w : ClosedD2 := ⟨σ u.1, mem_closedBall_zero_iff.mpr (hσ_closedD2 u.1 (mem_closedBall_zero_iff.mp u.2))⟩
    refine ⟨w, rfl, ⟨fun hu => ?_, fun hw => ?_⟩⟩
    · subst hu; apply Subtype.ext; change σ 0 = x₀; rw [hσ_in 0 (by simp), zero_add]
    · have h0 : σ u.1 = σ 0 := by
        rw [hσ_in 0 (by simp), zero_add]; exact congrArg Subtype.val hw
      exact Subtype.ext (hσ_inj h0)
  · intro w hw
    change C.disc.extMap (sig4 (euc2ProdToEuc4 (w, 0))) = C.disc.extMap (euc2ProdToEuc4 (w + x₀, 0))
    congr 1; simp only [sig4, euc4ToEuc2Prod_euc2ProdToEuc4, hσ_in w hw.le]

private lemma m2_04b_norm_fst_le (w : Euc4) : ‖(euc4ToEuc2Prod w).1‖ ≤ ‖w‖ := by
  have hsq : ‖(euc4ToEuc2Prod w).1‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [euc2_norm_sq_expand, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [euc4ToEuc2Prod, mkEuc2_apply_0, mkEuc2_apply_1, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (w 2), sq_nonneg (w 3)]
  nlinarith [norm_nonneg (euc4ToEuc2Prod w).1, norm_nonneg w]

set_option maxHeartbeats 4800000 in
/-- **Generic Planar-Patch Parallel Copies (`p1bStep3_uniDrv_patch_parallelCopies`)**:
Given ANY embedded planar disc `F_patch : CInfFramedDisc b_F` and ANY embedded height-`(a + 1)`
grope + meridian disc `(T_ext, D_ext)` hitting `Set.range F_patch.core` uniquely and 4D-transversely
at `(0, u₀)` (`u₀ ∈ OpenD2`), extracts `m` pairwise framing-disjoint embedded meridian discs
`D_e k : SmoothCap4D (b_e k)` and `m` pairwise body-disjoint height-`(a + 1)` gropes
`T_e k : SmoothModelGrope4D (b_e k) (a + 1)` inside `(T_ext, D_ext)` hitting `F_patch.core`
uniquely & 4D-transversely at `m` distinct points `u_e k ∈ OpenD2 \ Z_u`! -/
theorem p1bStep3_uniDrv_patch_parallelCopies
    {K : Set M} {a : ℕ} {b_F : FramedDiskBoundary M K}
    (F_patch : CInfFramedDisc b_F)
    (hF_inj : Function.Injective F_patch.framing)
    (hF_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (F_patch.extMap (handleToEuc4 p)) ∘ F_patch.extMap) (handleToEuc4 p)))
    {b_ext : FramedDiskBoundary M K}
    (T_ext : SmoothModelGrope4D b_ext (a + 1)) (D_ext : SmoothCap4D b_ext)
    (hT_inter_D : SmoothModelGrope4D.bodyCarrier T_ext ∩ Set.range D_ext.disc.framing = Set.range b_ext.map)
    (hD_inj : Set.InjOn D_ext.disc.framing Set.univ)
    {u₀ : Euc2} (hu₀_open : u₀ ∈ OpenD2)
    (hHit₀ : D_ext.disc.core ⟨0, mem_closedBall_self zero_le_one⟩ = F_patch.extMap (euc2ProdToEuc4 (u₀, 0)))
    (hUniq₀ : ∀ x : ClosedD2, D_ext.disc.core x ∈ Set.range F_patch.core →
      x = ⟨0, mem_closedBall_self zero_le_one⟩)
    (hTr₀ : IsManifoldTransverseAt 4 (discCoreMap4D D_ext.disc)
      (fun u : Euc2 => F_patch.extMap (euc2ProdToEuc4 (u, 0))) 0 u₀)
    (m : ℕ) {Z_u : Set Euc2} (hZu_fin : Z_u.Finite) :
    ∃ (b_e : Fin m → FramedDiskBoundary M K)
      (D_e : ∀ k : Fin m, SmoothCap4D (b_e k))
      (T_e : ∀ k : Fin m, SmoothModelGrope4D (b_e k) (a + 1))
      (u_e : Fin m → Euc2),
      (∀ k, Set.range (D_e k).disc.framing ⊆ Set.range D_ext.disc.framing) ∧
      (∀ k, Set.InjOn (D_e k).disc.framing Set.univ) ∧
      (Pairwise fun k₁ k₂ => Disjoint (Set.range (D_e k₁).disc.framing) (Set.range (D_e k₂).disc.framing)) ∧
      (∀ k, SmoothModelGrope4D.bodyCarrier (T_e k) ⊆ SmoothModelGrope4D.bodyCarrier T_ext) ∧
      (∀ k, SmoothModelGrope4D.capsCarrier (T_e k) ⊆ SmoothModelGrope4D.capsCarrier T_ext) ∧
      (∀ k, SmoothModelGrope4D.openCapsCarrier (T_e k) ⊆ SmoothModelGrope4D.openCapsCarrier T_ext) ∧
      (Pairwise fun k₁ k₂ => Disjoint (SmoothModelGrope4D.bodyCarrier (T_e k₁))
        (SmoothModelGrope4D.bodyCarrier (T_e k₂))) ∧
      (∀ k, SmoothModelGrope4D.bodyCarrier (T_e k) ∩ Set.range (D_e k).disc.framing = Set.range (b_e k).map) ∧
      (∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (SmoothModelGrope4D.bodyCarrier (T_e k₁)) (Set.range (D_e k₂).disc.framing)) ∧
      (∀ k, u_e k ∈ OpenD2) ∧
      Function.Injective u_e ∧
      (∀ k, u_e k ∉ Z_u) ∧
      (∀ k, (D_e k).disc.core ⟨0, mem_closedBall_self zero_le_one⟩ = F_patch.extMap (euc2ProdToEuc4 (u_e k, 0))) ∧
      (∀ k (x : ClosedD2), (D_e k).disc.core x ∈ Set.range F_patch.core →
        x = ⟨0, mem_closedBall_self zero_le_one⟩) ∧
      (∀ k, IsManifoldTransverseAt 4 (discCoreMap4D (D_e k).disc)
        (fun u : Euc2 => F_patch.extMap (euc2ProdToEuc4 (u, 0))) 0 (u_e k)) := by
  classical
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : CompactSpace StandardHandle := inferInstance
  -- Step 1: Local smooth pullback `H : B(0, r_H) → Euc4` through `Ψ(w) = F_patch.extMap (w.2 + u₀, w.1)`!
  -- Wait: swap `(v_F, u_F)` so `Ψ(0, s) = F_patch.extMap (s, 0)` matches `exists_local_pullback_germ_transverse` directly!
  let swap4 : Euc4 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp (euc4SndCLM.prod euc4FstCLM)
  have hswap_sq : ∀ z : Euc4, swap4 (swap4 z) = z := fun z => by
    ext i; fin_cases i <;>
      change (euc2ProdToEuc4 ((euc4ToEuc2Prod (euc2ProdToEuc4 ((euc4ToEuc2Prod z).2, (euc4ToEuc2Prod z).1))).2,
        (euc4ToEuc2Prod (euc2ProdToEuc4 ((euc4ToEuc2Prod z).2, (euc4ToEuc2Prod z).1))).1)) _ = _ <;>
      simp [euc2ProdToEuc4, euc4ToEuc2Prod, mkEuc4_apply_0, mkEuc4_apply_1, mkEuc4_apply_2, mkEuc4_apply_3,
        mkEuc2_apply_0, mkEuc2_apply_1]
  have hswap_bij : Function.Bijective swap4 :=
    ⟨fun x y h => by simpa [hswap_sq] using congrArg swap4 h, fun y => ⟨swap4 y, hswap_sq y⟩⟩
  let Ψ : Euc4 → M := F_patch.extMap ∘ swap4
  let U_Ψ : Set Euc4 := {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1 ∧ ‖(euc4ToEuc2Prod z).2‖ < 1}
  have hUΨ_open : IsOpen U_Ψ :=
    (isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
      (isOpen_lt euc4SndCLM.continuous.norm continuous_const)
  have hz0_UΨ : euc2ProdToEuc4 (0, u₀) ∈ U_Ψ := by
    simp [U_Ψ, mem_ball_zero_iff.mp hu₀_open]
  have hΨ_bij0 : Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ (euc2ProdToEuc4 (0, u₀))) ∘ Ψ) (euc2ProdToEuc4 (0, u₀))) := by
    let p₀ : StandardHandle := (⟨u₀, Metric.ball_subset_closedBall hu₀_open⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hsw0 : swap4 (euc2ProdToEuc4 (0, u₀)) = handleToEuc4 p₀ := by
      ext i; fin_cases i <;>
        change (euc2ProdToEuc4 ((euc4ToEuc2Prod (euc2ProdToEuc4 (0, u₀))).2,
          (euc4ToEuc2Prod (euc2ProdToEuc4 (0, u₀))).1)) _ = _ <;>
        simp [handleToEuc4, p₀, euc2ProdToEuc4, euc4ToEuc2Prod, mkEuc4_apply_0, mkEuc4_apply_1,
          mkEuc4_apply_2, mkEuc4_apply_3, mkEuc2_apply_0, mkEuc2_apply_1]
    have h1 : DifferentiableAt ℝ (chartAt Euc4 (F_patch.extMap (handleToEuc4 p₀)) ∘ F_patch.extMap) (handleToEuc4 p₀) := by
      have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (F_patch.extMap (handleToEuc4 p₀))) _ :=
        (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
      exact ((hch.comp _ F_patch.contMDiff_extMap.contMDiffAt).contDiffAt).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (F_patch.extMap (swap4 (euc2ProdToEuc4 (0, u₀)))) ∘ F_patch.extMap) ∘ swap4) _)
    rw [fderiv_comp _ (hsw0 ▸ h1) swap4.differentiableAt, hsw0, swap4.fderiv]
    exact (hF_bij p₀).comp hswap_bij
  have hΨ_eq_core : ∀ s : Euc2, Ψ (euc2ProdToEuc4 (0, s)) = F_patch.extMap (euc2ProdToEuc4 (s, 0)) := fun s =>
    congrArg F_patch.extMap (by
      ext i; fin_cases i <;>
        simp [swap4, euc2ProdToEuc4CLM, euc4FstCLM, euc4SndCLM, euc2ProdToEuc4, euc4ToEuc2Prod,
          mkEuc4_apply_0, mkEuc4_apply_1, mkEuc4_apply_2, mkEuc4_apply_3, mkEuc2_apply_0, mkEuc2_apply_1])
  have hD_bij0 : Function.Bijective (fderiv ℝ (chartAt Euc4 (D_ext.disc.extMap 0) ∘ D_ext.disc.extMap) 0) := by
    let p₀ : StandardHandle := (⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    have h0 : handleToEuc4 p₀ = 0 := by ext i; fin_cases i <;> simp [handleToEuc4, p₀, euc2ProdToEuc4]
    simpa [h0] using D_ext.bij_fderiv p₀
  have hHit_0 : D_ext.disc.extMap 0 = Ψ (euc2ProdToEuc4 (0, u₀)) := by
    rw [hΨ_eq_core u₀]
    have h0 : (0 : Euc4) = handleToEuc4 (⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩) := by
      ext i; fin_cases i <;> simp [handleToEuc4, euc2ProdToEuc4]
    rw [h0, D_ext.disc.extMap_eq]; exact hHit₀
  have hTr_0 : IsManifoldTransverseAt 4 (fun u : Euc2 => D_ext.disc.extMap (euc2ProdToEuc4 (u, 0)))
      (fun s : Euc2 => Ψ (euc2ProdToEuc4 (0, s))) 0 u₀ := by
    have heq2 : (fun s : Euc2 => Ψ (euc2ProdToEuc4 (0, s))) = fun u : Euc2 => F_patch.extMap (euc2ProdToEuc4 (u, 0)) :=
      funext hΨ_eq_core
    rw [heq2]; exact hTr₀
  obtain ⟨r_H, H, hrH0, -, hH_cd, hH0, hH_bij0, hA_bij0, -, hH_all⟩ :=
    exists_local_pullback_germ_transverse hUΨ_open hz0_UΨ
      (F_patch.contMDiff_extMap.comp swap4.contMDiff).contMDiffOn hΨ_bij0
      isOpen_univ (mem_univ 0) D_ext.disc.contMDiff_extMap.contMDiffOn hD_bij0 hHit_0 hTr_0
  have hH_UΨ : ∀ w ∈ Metric.ball (0 : Euc4) r_H, euc2ProdToEuc4 (0, u₀) + H w ∈ U_Ψ := fun w hw => (hH_all w hw).1
  have hH_eq : ∀ w ∈ Metric.ball (0 : Euc4) r_H, Ψ (euc2ProdToEuc4 (0, u₀) + H w) = D_ext.disc.extMap w := fun w hw => (hH_all w hw).2
  -- Note: `H(x, v) = (v_F(x, v), u_F(x, v) - u₀)` where `D_ext(x, v) = F_patch(u₀ + (H(x, v)).2, (H(x, v)).1)`!
  -- And `hA_bij0 : Bijective (∂v_F/∂x (0, 0))`!
  -- Step 2: Invert `G(x, v) := ((H(x, v)).1, v) : Euc4 → Euc4` at `0` using `HasStrictFDerivAt.toOpenPartialHomeomorph`!
  let G : Euc4 → Euc4 := fun w => euc2ProdToEuc4 ((euc4ToEuc2Prod (H w)).1, (euc4ToEuc2Prod w).2)
  have hG_cd : ContDiffOn ℝ ∞ G (Metric.ball (0 : Euc4) r_H) :=
    (contDiff_euc2ProdToEuc4.contDiffOn (s := Set.univ)).comp
      (((euc4FstCLM.contDiff.contDiffOn (s := Set.univ)).comp hH_cd (fun _ _ => Set.mem_univ _)).prodMk
        euc4SndCLM.contDiff.contDiffOn)
      (fun _ _ => Set.mem_univ _)
  have hG_at0 : ContDiffAt ℝ ∞ G 0 := hG_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrH0))
  have hG0 : G 0 = 0 := by
    ext i; fin_cases i <;> simp [G, hH0, euc2ProdToEuc4, euc4ToEuc2Prod, mkEuc4_apply_0, mkEuc4_apply_1,
      mkEuc4_apply_2, mkEuc4_apply_3, mkEuc2_apply_0, mkEuc2_apply_1]
  have hG_bij0 : Function.Bijective (fderiv ℝ G 0) := by
    have hH_d0 : DifferentiableAt ℝ H 0 :=
      (hH_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrH0))).differentiableAt (by simp)
    have hG_fd : HasFDerivAt G (euc2ProdToEuc4CLM.comp ((euc4FstCLM.comp (fderiv ℝ H 0)).prod euc4SndCLM)) 0 :=
      euc2ProdToEuc4CLM.hasFDerivAt.comp 0 ((euc4FstCLM.hasFDerivAt.comp 0 hH_d0.hasFDerivAt).prodMk euc4SndCLM.hasFDerivAt)
    rw [hG_fd.fderiv]
    have hinj : Function.Injective (euc2ProdToEuc4CLM.comp ((euc4FstCLM.comp (fderiv ℝ H 0)).prod euc4SndCLM)) := by
      intro w₁ w₂ hEq
      have h1 := congrArg euc4FstCLM hEq
      have h2 := congrArg euc4SndCLM hEq
      have h2' : (euc4ToEuc2Prod w₁).2 = (euc4ToEuc2Prod w₂).2 := by
        simpa [ContinuousLinearMap.comp_apply, euc4SndCLM, euc2ProdToEuc4CLM] using h2
      let d := w₁ - w₂
      have hd2 : (euc4ToEuc2Prod d).2 = 0 := by
        have : euc4SndCLM d = 0 := by rw [map_sub]; exact sub_eq_zero.mpr h2'
        exact this
      have hd_eq : d = euc2ProdToEuc4CLM ((ContinuousLinearMap.id ℝ Euc2).prod (0 : Euc2 →L[ℝ] Euc2) (euc4ToEuc2Prod d).1) := by
        change d = euc2ProdToEuc4 ((euc4ToEuc2Prod d).1, 0)
        rw [← hd2, euc2ProdToEuc4_euc4ToEuc2Prod]
      have h1' : euc4FstCLM (fderiv ℝ H 0 d) = 0 := by
        rw [map_sub, map_sub]; exact sub_eq_zero.mpr (by
          simpa [ContinuousLinearMap.comp_apply, euc4FstCLM, euc2ProdToEuc4CLM] using h1)
      have hd1 : (euc4ToEuc2Prod d).1 = 0 := by
        apply hA_bij0.1
        rw [map_zero]
        change euc4FstCLM (fderiv ℝ H 0 (euc2ProdToEuc4CLM
          (((ContinuousLinearMap.id ℝ Euc2).prod (0 : Euc2 →L[ℝ] Euc2)) (euc4ToEuc2Prod d).1))) = 0
        rw [← hd_eq]; exact h1'
      have hd0 : d = 0 := by rw [hd_eq, hd1, map_zero, map_zero]
      exact sub_eq_zero.mp hd0
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let LG : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective (fderiv ℝ G 0)
    (LinearMap.ker_eq_bot.mpr hG_bij0.1) (LinearMap.range_eq_top.mpr hG_bij0.2)
  have hG_strict : HasStrictFDerivAt G (LG : Euc4 →L[ℝ] Euc4) 0 := hG_at0.hasStrictFDerivAt_fderiv (by simp)
  let locG := hG_at0.toOpenPartialHomeomorph G hG_strict.hasFDerivAt (by simp)
  have h0_locS : (0 : Euc4) ∈ locG.source := hG_at0.mem_toOpenPartialHomeomorph_source hG_strict.hasFDerivAt (by simp)
  have h0_locT : (0 : Euc4) ∈ locG.target := hG0 ▸ locG.map_source h0_locS
  -- Step 3: Extract smooth `x(v)` and `u(v) = u₀ + (H(x(v), v)).2` with `u` locally injective near `0`!
  let iV : Euc2 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp ((0 : Euc2 →L[ℝ] Euc2).prod (ContinuousLinearMap.id ℝ Euc2))
  let uMap : Euc2 → Euc2 := fun v => u₀ + (euc4ToEuc2Prod (H (locG.symm (iV v)))).2
  let xMap : Euc2 → Euc2 := fun v => (euc4ToEuc2Prod (locG.symm (iV v))).1
  have hlocInv_cd : ContDiffAt ℝ ∞ locG.symm 0 := by
    have h := hG_at0.to_localInverse hG_strict.hasFDerivAt (by simp)
    rwa [hG0] at h
  have hlocInv_0 : locG.symm 0 = 0 := by
    have := locG.left_inv h0_locS; rwa [show locG 0 = 0 from hG0] at this
  have hlocInv_fd0 : fderiv ℝ locG.symm 0 = (LG.symm : Euc4 →L[ℝ] Euc4) := by
    have hcomp_ev : (G ∘ locG.symm) =ᶠ[𝓝 (0 : Euc4)] id := by
      filter_upwards [locG.open_target.mem_nhds h0_locT] with w hw
      exact locG.right_inv hw
    have hfd_comp : HasFDerivAt (G ∘ locG.symm) ((LG : Euc4 →L[ℝ] Euc4).comp (fderiv ℝ locG.symm 0)) 0 :=
      (hlocInv_0.symm ▸ hG_strict.hasFDerivAt).comp 0 (hlocInv_cd.differentiableAt (by simp)).hasFDerivAt
    have hEq_id : (LG : Euc4 →L[ℝ] Euc4).comp (fderiv ℝ locG.symm 0) = ContinuousLinearMap.id ℝ Euc4 := by
      rw [← hfd_comp.fderiv, hcomp_ev.fderiv_eq, fderiv_id]
    apply ContinuousLinearMap.ext; intro w
    have := congrArg (fun L : Euc4 →L[ℝ] Euc4 => LG.symm (L w)) hEq_id
    simpa using this
  have huMap_cd0 : ContDiffAt ℝ ∞ uMap 0 := by
    have h1 : ContDiffAt ℝ ∞ (fun v : Euc2 => locG.symm (iV v)) 0 := by
      have hiV0 : iV 0 = 0 := map_zero iV
      exact (hiV0.symm ▸ hlocInv_cd).comp 0 iV.contDiff.contDiffAt
    have hH_at0 : ContDiffAt ℝ ∞ H 0 := hH_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrH0))
    have hloc0 : locG.symm (iV 0) = 0 := by rw [map_zero, hlocInv_0]
    exact contDiffAt_const.add (euc4SndCLM.contDiff.contDiffAt.comp 0
      ((hloc0.symm ▸ hH_at0).comp 0 h1))
  have huMap_bij0 : Function.Bijective (fderiv ℝ uMap 0) := by
    have hinj : Function.Injective (fderiv ℝ uMap 0) := fun v₁ v₂ hEq => by
      have hH_d0 : DifferentiableAt ℝ H 0 :=
        (hH_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrH0))).differentiableAt (by simp)
      have hfd_u : HasFDerivAt uMap (euc4SndCLM.comp ((fderiv ℝ H 0).comp ((LG.symm : Euc4 →L[ℝ] Euc4).comp iV))) 0 := by
        have h1 : HasFDerivAt (fun v : Euc2 => locG.symm (iV v)) ((LG.symm : Euc4 →L[ℝ] Euc4).comp iV) 0 := by
          have hli : HasFDerivAt locG.symm (LG.symm : Euc4 →L[ℝ] Euc4) (iV 0) := by
            rw [map_zero, ← hlocInv_fd0]
            exact (hlocInv_cd.differentiableAt (by simp)).hasFDerivAt
          exact hli.comp 0 iV.hasFDerivAt
        have h2 : HasFDerivAt (fun v : Euc2 => H (locG.symm (iV v))) ((fderiv ℝ H 0).comp ((LG.symm : Euc4 →L[ℝ] Euc4).comp iV)) 0 := by
          have hHd : HasFDerivAt H (fderiv ℝ H 0) (locG.symm (iV 0)) := by
            rw [map_zero, hlocInv_0]; exact hH_d0.hasFDerivAt
          exact hHd.comp 0 h1
        have h3 := (hasFDerivAt_const u₀ (0 : Euc2)).add (euc4SndCLM.hasFDerivAt.comp 0 h2)
        rw [zero_add] at h3
        exact h3
      rw [hfd_u.fderiv] at hEq
      let d := v₁ - v₂
      have h2_zero : euc4SndCLM (fderiv ℝ H 0 (LG.symm (iV d))) = 0 := by
        rw [map_sub, map_sub, map_sub, map_sub]; exact sub_eq_zero.mpr hEq
      -- Also `G (locG.symm (iV v)) = iV v` near `0`, so `(fderiv H 0 (LG.symm (iV d))).1 = 0`!
      have hG_fd_comp : euc4FstCLM (fderiv ℝ H 0 (LG.symm (iV d))) = 0 := by
        have hG_id : G (locG.symm (iV 0)) = iV 0 := by rw [map_zero, hlocInv_0, hG0]
        have hG_ev : (fun w : Euc4 => G (locG.symm w)) =ᶠ[𝓝 (0 : Euc4)] id := by
          filter_upwards [locG.open_target.mem_nhds h0_locT] with w hw
          exact locG.right_inv hw
        have hG_fd0 : fderiv ℝ G 0 (LG.symm (iV d)) = iV d := by
          have h1 : fderiv ℝ G 0 = (LG : Euc4 →L[ℝ] Euc4) := rfl
          rw [h1]; exact LG.apply_symm_apply (iV d)
        have hG_fst : euc4FstCLM (fderiv ℝ G 0 (LG.symm (iV d))) = euc4FstCLM (fderiv ℝ H 0 (LG.symm (iV d))) := by
          have hG_fd : HasFDerivAt G (euc2ProdToEuc4CLM.comp ((euc4FstCLM.comp (fderiv ℝ H 0)).prod euc4SndCLM)) 0 :=
            euc2ProdToEuc4CLM.hasFDerivAt.comp 0 ((euc4FstCLM.hasFDerivAt.comp 0 hH_d0.hasFDerivAt).prodMk euc4SndCLM.hasFDerivAt)
          rw [hG_fd.fderiv]
          rfl
        rw [← hG_fst, hG_fd0]
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (0, d))).1 = 0
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have hH_zero : fderiv ℝ H 0 (LG.symm (iV d)) = 0 := by
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod (fderiv ℝ H 0 (LG.symm (iV d)))]
        change euc2ProdToEuc4 (euc4FstCLM (fderiv ℝ H 0 (LG.symm (iV d))),
          euc4SndCLM (fderiv ℝ H 0 (LG.symm (iV d)))) = 0
        rw [hG_fd_comp, h2_zero]; ext i; fin_cases i <;> simp [euc2ProdToEuc4]
      have hLG_zero : LG.symm (iV d) = 0 := hH_bij0.1 (hH_zero.trans (map_zero _).symm)
      have hiV_zero : iV d = 0 := by
        have := congrArg LG hLG_zero; simpa using this
      have hd_zero : d = 0 := by
        have := congrArg euc4SndCLM hiV_zero
        have h0 := congrArg (fun x : Euc2 => x 0) this
        have h1 := congrArg (fun x : Euc2 => x 1) this
        ext i; fin_cases i
        · simpa [iV, euc4SndCLM, euc2ProdToEuc4CLM, euc4ToEuc2Prod, euc2ProdToEuc4,
            mkEuc4_apply_0, mkEuc4_apply_1, mkEuc4_apply_2, mkEuc4_apply_3, mkEuc2_apply_0, mkEuc2_apply_1] using h0
        · simpa [iV, euc4SndCLM, euc2ProdToEuc4CLM, euc4ToEuc2Prod, euc2ProdToEuc4,
            mkEuc4_apply_0, mkEuc4_apply_1, mkEuc4_apply_2, mkEuc4_apply_3, mkEuc2_apply_0, mkEuc2_apply_1] using h1
      exact sub_eq_zero.mp hd_zero
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let Lu : Euc2 ≃L[ℝ] Euc2 := ContinuousLinearEquiv.ofBijective (fderiv ℝ uMap 0)
    (LinearMap.ker_eq_bot.mpr huMap_bij0.1) (LinearMap.range_eq_top.mpr huMap_bij0.2)
  have hu_strict : HasStrictFDerivAt uMap (Lu : Euc2 →L[ℝ] Euc2) 0 := huMap_cd0.hasStrictFDerivAt_fderiv (by simp)
  let locU := hu_strict.toOpenPartialHomeomorph uMap
  have h0_locU : (0 : Euc2) ∈ locU.source := hu_strict.mem_toOpenPartialHomeomorph_source
  -- Step 4: Find tiny `δ_v > 0` so ALL hits of `D_ext(·, v)` on `F_patch.core` for `‖v‖ < δ_v` lie inside `locG.source ∩ B(0, r_H)`
  -- and are unique, inside `OpenD2`, 4D-transverse, with `‖xMap v‖` small enough for recentering!
  obtain ⟨-, -, -, -, M_ψ, hM1, hM_bd⟩ := m2_04b_bump2D_props
  let r_xMax : ℝ := min (1 / 8) (1 / (2 * M_ψ))
  have hrxMax0 : 0 < r_xMax := lt_min (by norm_num) (by positivity)
  -- Local injectivity/openness radius `r_loc` in `Euc4` inside `locG.source ∩ B(0, r_H)` with `‖x‖ < r_xMax` and `det ∂v_F/∂x ≠ 0`:
  have hA_open : {w : Euc4 | w ∈ Metric.ball (0 : Euc4) r_H ∧
      Function.Bijective (euc4FstCLM.comp ((fderiv ℝ H w).comp (euc2ProdToEuc4CLM.comp
        ((ContinuousLinearMap.id ℝ Euc2).prod (0 : Euc2 →L[ℝ] Euc2)))))} ∈ 𝓝 (0 : Euc4) := by
    let Mfun : Euc4 → Matrix (Fin 2) (Fin 2) ℝ := fun w =>
      Matrix.of fun i j => (euc4FstCLM (fderiv ℝ H w (euc2ProdToEuc4 (EuclideanSpace.single j (1 : ℝ), 0)))) i
    have hM_cont : ContinuousAt (fun w => (Mfun w).det) 0 := by
      have hfd_c : ContinuousAt (fderiv ℝ H) 0 :=
        (hH_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrH0))).continuousAt_fderiv (by simp)
      have hentry (i j : Fin 2) : ContinuousAt (fun w => Mfun w i j) 0 := by
        have h1 : ContinuousAt (fun w => fderiv ℝ H w (euc2ProdToEuc4 (EuclideanSpace.single j (1 : ℝ), 0))) 0 :=
          (ContinuousLinearMap.apply ℝ Euc4 _).continuous.continuousAt.comp hfd_c
        exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp euc4FstCLM.continuous).continuousAt.comp h1
      have hdet_eq : (fun w => (Mfun w).det) = fun w => Mfun w 0 0 * Mfun w 1 1 - Mfun w 0 1 * Mfun w 1 0 :=
        funext fun w => Matrix.det_fin_two (Mfun w)
      rw [hdet_eq]
      exact ((hentry 0 0).mul (hentry 1 1)).sub ((hentry 0 1).mul (hentry 1 0))
    have hM0_ne : (Mfun 0).det ≠ 0 := by
      intro hdet
      obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
      let u : Euc2 := WithLp.toLp 2 v
      have hu_eq : u = ∑ j : Fin 2, v j • EuclideanSpace.single j (1 : ℝ) := by
        ext i; rw [Fin.sum_univ_two]; fin_cases i <;> simp [u, EuclideanSpace.single]
      have h0 : euc4FstCLM (fderiv ℝ H 0 (euc2ProdToEuc4 (u, 0))) = 0 := by
        have hlin : euc2ProdToEuc4 (u, 0) = ∑ j : Fin 2, v j • euc2ProdToEuc4 (EuclideanSpace.single j (1 : ℝ), 0) := by
          ext i; rw [Fin.sum_univ_two]; fin_cases i <;>
            simp [u, euc2ProdToEuc4, mkEuc4_apply_0, mkEuc4_apply_1, mkEuc4_apply_2, mkEuc4_apply_3, EuclideanSpace.single]
        rw [hlin, map_sum, map_sum]
        ext i
        have hi := congrFun hv0 i
        simpa [Mfun, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using hi
      have hu0 : u = 0 := hA_bij0.1 (by
        change euc4FstCLM (fderiv ℝ H 0 (euc2ProdToEuc4 (u, 0))) =
          euc4FstCLM (fderiv ℝ H 0 (euc2ProdToEuc4 (0, 0)))
        rw [h0, show euc2ProdToEuc4 (0, 0) = 0 by ext i; fin_cases i <;> simp [euc2ProdToEuc4],
          map_zero, map_zero])
      exact hv_ne (funext fun i => congrArg (fun x : Euc2 => x i) hu0)
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrH0),
      hM_cont.preimage_mem_nhds (isOpen_ne.mem_nhds hM0_ne)] with w hwB hdet
    refine ⟨hwB, ?_⟩
    have hinj : Function.Injective (euc4FstCLM.comp ((fderiv ℝ H w).comp (euc2ProdToEuc4CLM.comp
        ((ContinuousLinearMap.id ℝ Euc2).prod (0 : Euc2 →L[ℝ] Euc2))))) := fun u₁ u₂ hEq => by
      let d := u₁ - u₂
      have hd0 : euc4FstCLM (fderiv ℝ H w (euc2ProdToEuc4 (d, 0))) = 0 := by
        rw [show euc2ProdToEuc4 (d, 0) = euc2ProdToEuc4 (u₁, 0) - euc2ProdToEuc4 (u₂, 0) by
          ext i; fin_cases i <;> simp [d, euc2ProdToEuc4], map_sub, map_sub]
        exact sub_eq_zero.mpr hEq
      have hmul : (Mfun w).mulVec (fun j => d j) = 0 := by
        ext i
        have hlin : euc2ProdToEuc4 (d, 0) = ∑ j : Fin 2, d j • euc2ProdToEuc4 (EuclideanSpace.single j (1 : ℝ), 0) := by
          ext k; rw [Fin.sum_univ_two]; fin_cases k <;>
            simp [euc2ProdToEuc4, mkEuc4_apply_0, mkEuc4_apply_1, mkEuc4_apply_2, mkEuc4_apply_3, EuclideanSpace.single]
        have := congrArg (fun x : Euc2 => x i) hd0
        rw [hlin, map_sum, map_sum] at this
        simpa [Mfun, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using this
      have hunit : IsUnit (Mfun w).det := isUnit_iff_ne_zero.mpr hdet
      have hv0 := congrArg (Matrix.mulVec (Mfun w)⁻¹) hmul
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec, Matrix.mulVec_zero] at hv0
      have hd_z : d = 0 := by ext i; exact congrFun hv0 i
      exact sub_eq_zero.mp hd_z
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  obtain ⟨r_loc, hrloc0, hrloc_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (locG.open_source.mem_nhds h0_locS)
      (Filter.inter_mem hA_open (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrxMax0))))
  -- Compactness outside `ball 0 (r_loc / 2)` on `ClosedD2`: for `‖v‖ < δ_out`, `D_ext(x, v) ∉ range F_patch.core` when `‖x‖ ≥ r_loc / 2`!
  let P_out : Set ClosedD2 := {x : ClosedD2 | r_loc / 2 ≤ ‖(x : Euc2)‖}
  have hPout_cpt : IsCompact P_out := (isClosed_le continuous_const continuous_subtype_val.norm).isCompact
  have hFcore_cl : IsClosed (Set.range F_patch.core) := (isCompact_range F_patch.core.continuous).isClosed
  have hPout_disj0 : ∀ x ∈ P_out, D_ext.disc.framing (x, ⟨0, mem_closedBall_self zero_le_one⟩) ∉ Set.range F_patch.core := fun x hx hF => by
    have hx0 := hUniq₀ x hF
    have hlo : r_loc / 2 ≤ ‖(x : Euc2)‖ := hx
    rw [hx0] at hlo; simp at hlo; linarith
  obtain ⟨δ_out, hδout0, hδout1, hδout⟩ := step1_exists_normal_thin_avoid_closed
    (P := P_out ×ˢ (Set.univ : Set ClosedD2))
    (hPout_cpt.prod isCompact_univ)
    D_ext.disc.framing.continuous hFcore_cl
    (fun p hp hp0 hF => hPout_disj0 p.1 hp.1 (by
      have hp_eq : p = (p.1, ⟨0, mem_closedBall_self zero_le_one⟩) := Prod.ext rfl (Subtype.ext hp0)
      rwa [← hp_eq]))
  -- Choose `δ_v > 0` small enough that for `‖v‖ < δ_v`:
  -- (i) `v ∈ locU.source`, `iV v ∈ locG.target`, `locG.symm (iV v) ∈ ball 0 (r_loc / 2)`, `uMap v ∈ OpenD2`,
  -- (ii) `‖v‖ < min δ_out (r_loc / 2)` and `‖v‖ ≤ 1`.
  have hgoodV : {v : Euc2 | v ∈ locU.source ∧ iV v ∈ locG.target ∧
      locG.symm (iV v) ∈ Metric.ball (0 : Euc4) (r_loc / 2) ∧
      uMap v ∈ OpenD2 ∧ ‖v‖ < min δ_out (r_loc / 2) ∧ ‖v‖ < 1} ∈ 𝓝 (0 : Euc2) := by
    have h1 : locU.source ∈ 𝓝 (0 : Euc2) := locU.open_source.mem_nhds h0_locU
    have h2 : iV ⁻¹' locG.target ∈ 𝓝 (0 : Euc2) :=
      iV.continuous.continuousAt.preimage_mem_nhds (by rw [map_zero]; exact locG.open_target.mem_nhds h0_locT)
    have h3 : (fun v => locG.symm (iV v)) ⁻¹' Metric.ball (0 : Euc4) (r_loc / 2) ∈ 𝓝 (0 : Euc2) := by
      have hli0 : ContinuousAt locG.symm (iV 0) := by rw [map_zero]; exact hlocInv_cd.continuousAt
      exact (hli0.comp iV.continuous.continuousAt).preimage_mem_nhds (by
        change Metric.ball (0 : Euc4) (r_loc / 2) ∈ 𝓝 (locG.symm (iV 0))
        rw [map_zero, hlocInv_0]
        exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity)))
    have h4 : uMap ⁻¹' OpenD2 ∈ 𝓝 (0 : Euc2) :=
      huMap_cd0.continuousAt.preimage_mem_nhds (by
        have hu0 : uMap 0 = u₀ := by
          ext i; fin_cases i <;>
            simp [uMap, map_zero, hlocInv_0, hH0, euc4ToEuc2Prod, mkEuc2_apply_0, mkEuc2_apply_1]
        rw [hu0]; exact Metric.isOpen_ball.mem_nhds hu₀_open)
    have h5 : {v : Euc2 | ‖v‖ < min δ_out (r_loc / 2)} ∈ 𝓝 (0 : Euc2) :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds
        (show ‖(0 : Euc2)‖ < min δ_out (r_loc / 2) by rw [norm_zero]; exact lt_min hδout0 (half_pos hrloc0))
    have h6 : {v : Euc2 | ‖v‖ < 1} ∈ 𝓝 (0 : Euc2) :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds (by simp)
    exact Filter.inter_mem h1 (Filter.inter_mem h2 (Filter.inter_mem h3 (Filter.inter_mem h4 (Filter.inter_mem h5 h6))))
  obtain ⟨δ_v, hδv0, hδv_sub⟩ := Metric.mem_nhds_iff.mp hgoodV
  -- Step 5: Pick `m` distinct `α_k` in `Ioo (-α_max) α_max` whose `u_e k = uMap (0, sin α_k) ∉ Z_u`!
  let α_max : ℝ := min (gropeShiftBound (a + 1)) (δ_v / 2)
  have hαmax0 : 0 < α_max := lt_min (by unfold gropeShiftBound; positivity) (half_pos hδv0)
  let sVec (α : ℝ) : Euc2 := WithLp.toLp 2 ![0, Real.sin α]
  have hsVec_norm (α : ℝ) : ‖sVec α‖ = |Real.sin α| := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), euc2_norm_sq_expand]
    simp [sVec, sq_abs]
  have hsVec_mem (α : ℝ) (hα : |α| < α_max) : sVec α ∈ Metric.ball (0 : Euc2) δ_v := by
    rw [Metric.mem_ball, dist_zero_right, hsVec_norm]
    have hsin : |Real.sin α| ≤ |α| := Real.abs_sin_le_abs
    have hle : α_max ≤ δ_v / 2 := min_le_right _ _
    linarith
  have hsVec_inj : Set.InjOn (fun α : ℝ => uMap (sVec α)) (Set.Ioo (-α_max) α_max) := by
    intro α₁ hα₁ α₂ hα₂ hEq
    have h1 : |α₁| < α_max := abs_lt.mpr hα₁
    have h2 : |α₂| < α_max := abs_lt.mpr hα₂
    have hv1 : sVec α₁ ∈ locU.source := (hδv_sub (hsVec_mem α₁ h1)).1
    have hv2 : sVec α₂ ∈ locU.source := (hδv_sub (hsVec_mem α₂ h2)).1
    have hvEq : sVec α₁ = sVec α₂ := locU.injOn hv1 hv2 hEq
    have hsinEq : Real.sin α₁ = Real.sin α₂ := by
      simpa [sVec] using congrArg (fun v : Euc2 => v 1) hvEq
    have hα_pi (α : ℝ) (h : |α| < α_max) : α ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      have h200 : α_max ≤ 1 / 200 := (min_le_left _ _).trans (gropeShiftBound_le_200 (a + 1))
      have ha := abs_lt.mp h
      exact ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
    exact Real.injOn_sin (hα_pi α₁ h1) (hα_pi α₂ h2) hsinEq
  have hGoodα_inf : {α ∈ Set.Ioo (-α_max) α_max | uMap (sVec α) ∉ Z_u}.Infinite := by
    have hBad_fin : ({α ∈ Set.Ioo (-α_max) α_max | uMap (sVec α) ∈ Z_u}).Finite :=
      Set.Finite.of_finite_image (hZu_fin.subset (image_subset_iff.mpr fun _ h => h.2))
        (hsVec_inj.mono fun _ h => h.1)
    have hIoo_inf : (Set.Ioo (-α_max) α_max).Infinite := Set.Ioo_infinite (by linarith)
    refine (hIoo_inf.sdiff hBad_fin).mono ?_
    intro α h
    exact ⟨h.1, fun hZ => h.2 ⟨h.1, hZ⟩⟩
  obtain ⟨S_fin, hSfin_sub, hSfin_card⟩ := hGoodα_inf.exists_subset_card_eq m
  let eFin : Fin m ≃ {α : ℝ // α ∈ S_fin} := (Fintype.equivFinOfCardEq (by simp [hSfin_card])).symm
  let α_c : Fin m → ℝ := fun k => (eFin k).1
  have hαc_mem (k : Fin m) : α_c k ∈ Set.Ioo (-α_max) α_max ∧ uMap (sVec (α_c k)) ∉ Z_u :=
    hSfin_sub (eFin k).2
  have hαc_inj : Function.Injective α_c := fun k₁ k₂ h => eFin.injective (Subtype.ext h)
  have hαc_bd (k : Fin m) : |α_c k| ≤ gropeShiftBound (a + 1) :=
    (abs_lt.mpr (hαc_mem k).1).le.trans (min_le_left _ _)
  have hαc_16 (k : Fin m) : |α_c k| ≤ 1 / 16 :=
    ((hαc_bd k).trans (gropeShiftBound_le_200 (a + 1))).trans (by norm_num)
  -- Pick uniform `ρ_c ∈ (0, 1/32]` separating all `α_c k` by `5 * ρ_c ≤ |α_c k₁ - α_c k₂|`!
  have hρc_ex : ∃ ρ_c : ℝ, 0 < ρ_c ∧ ρ_c ≤ 1 / 32 ∧
      ∀ k₁ k₂ : Fin m, k₁ ≠ k₂ → 5 * ρ_c ≤ |α_c k₁ - α_c k₂| := by
    let P_ne : Finset (Fin m × Fin m) := Finset.univ.filter fun p => p.1 ≠ p.2
    by_cases hne : P_ne.Nonempty
    · obtain ⟨p₀, hp₀, hp₀min⟩ := P_ne.exists_min_image (fun p => |α_c p.1 - α_c p.2|) hne
      have hpos : 0 < |α_c p₀.1 - α_c p₀.2| :=
        abs_pos.mpr (sub_ne_zero.mpr fun h => (Finset.mem_filter.mp hp₀).2 (hαc_inj h))
      refine ⟨min (1 / 32) (|α_c p₀.1 - α_c p₀.2| / 6), lt_min (by norm_num) (by positivity), min_le_left _ _,
        fun k₁ k₂ hk => ?_⟩
      have hle : |α_c p₀.1 - α_c p₀.2| ≤ |α_c k₁ - α_c k₂| := hp₀min (k₁, k₂) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)
      have hm := min_le_right (1 / 32 : ℝ) (|α_c p₀.1 - α_c p₀.2| / 6)
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨1 / 32, by norm_num, le_rfl, fun k₁ k₂ hk => ?_⟩
      have : (k₁, k₂) ∈ P_ne := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
      rw [hne] at this; exact absurd this (Finset.notMem_empty _)
  obtain ⟨ρ_c, hρc0, hρc32, hρc_sep⟩ := hρc_ex
  -- Step 6: Build `b_e k`, `T_e k`, `D_e0 k`, and recenter `D_e0 k` from `xMap (sVec (α_c k))` to `0`!
  let b_e (k : Fin m) : FramedDiskBoundary M K := b_ext.subDisc (hαc_16 k) hρc0 hρc32
  let T_e_sub (k : Fin m) := SmoothModelGrope4D.subGrope T_ext (hαc_bd k) hρc0 hρc32
  let T_e (k : Fin m) : SmoothModelGrope4D (b_e k) (a + 1) := (T_e_sub k).1
  let D_e0 (k : Fin m) : SmoothCap4D (b_e k) := D_ext.subCap (hαc_16 k) hρc0 hρc32
  have hDe0_inj (k : Fin m) : Set.InjOn (D_e0 k).disc.framing Set.univ := fun p₁ _ p₂ _ hEq => by
    let toQ (p : StandardHandle) : StandardHandle :=
      (p.1, ⟨WithLp.toLp 2 ![ρ_c * (p.2 : Euc2) 0, Real.sin (α_c k) + ρ_c * (p.2 : Euc2) 1],
        mem_closedBall_zero_iff.mpr (by
          have h1 : |(p.2 : Euc2) 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 0).trans (mem_closedBall_zero_iff.mp p.2.2)
          have h2 : |(p.2 : Euc2) 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 1).trans (mem_closedBall_zero_iff.mp p.2.2)
          have hsin : |Real.sin (α_c k)| ≤ 1 / 16 := Real.abs_sin_le_abs.trans (hαc_16 k)
          have hsq : ‖(WithLp.toLp 2 ![ρ_c * (p.2 : Euc2) 0, Real.sin (α_c k) + ρ_c * (p.2 : Euc2) 1] : Euc2)‖ ^ 2 ≤ 1 := by
            rw [euc2_norm_sq_expand]; simp
            have ha : |ρ_c * (p.2 : Euc2) 0| ≤ 1 / 32 := by rw [abs_mul, abs_of_pos hρc0]; nlinarith
            have hb : |Real.sin (α_c k) + ρ_c * (p.2 : Euc2) 1| ≤ 1 / 16 + 1 / 32 := by
              calc |Real.sin (α_c k) + ρ_c * (p.2 : Euc2) 1|
                    ≤ |Real.sin (α_c k)| + |ρ_c * (p.2 : Euc2) 1| := abs_add_le _ _
                  _ ≤ 1 / 16 + 1 / 32 := by rw [abs_mul, abs_of_pos hρc0]; nlinarith
            nlinarith [abs_le.mp ha, abs_le.mp hb]
          nlinarith [norm_nonneg (WithLp.toLp 2 ![ρ_c * (p.2 : Euc2) 0, Real.sin (α_c k) + ρ_c * (p.2 : Euc2) 1] : Euc2)])⟩)
    have hq_eq (p : StandardHandle) : (D_e0 k).disc.framing p = D_ext.disc.framing (toQ p) := by
      rw [← (D_e0 k).disc.extMap_eq p, ← D_ext.disc.extMap_eq (toQ p)]; rfl
    rw [hq_eq p₁, hq_eq p₂] at hEq
    have hq := hD_inj (mem_univ _) (mem_univ _) hEq
    have hfst : p₁.1 = p₂.1 := by simpa [toQ] using congrArg Prod.fst hq
    have hv0 : ρ_c * (p₁.2 : Euc2) 0 = ρ_c * (p₂.2 : Euc2) 0 := by
      simpa [toQ] using congrArg (fun x : StandardHandle => (x.2 : Euc2) 0) hq
    have hv1 : Real.sin (α_c k) + ρ_c * (p₁.2 : Euc2) 1 = Real.sin (α_c k) + ρ_c * (p₂.2 : Euc2) 1 := by
      simpa [toQ] using congrArg (fun x : StandardHandle => (x.2 : Euc2) 1) hq
    exact Prod.ext hfst (Subtype.ext (by
      ext i; fin_cases i
      · exact mul_left_cancel₀ hρc0.ne' hv0
      · exact mul_left_cancel₀ hρc0.ne' (add_left_cancel hv1)))
  have hDe0_pw : Pairwise fun k₁ k₂ => Disjoint (Set.range (D_e0 k₁).disc.framing) (Set.range (D_e0 k₂).disc.framing) := by
    intro k₁ k₂ hne; rw [Set.disjoint_left]; rintro _ ⟨p₁, rfl⟩ ⟨p₂, hEq⟩
    let toQ (k : Fin m) (p : StandardHandle) : StandardHandle :=
      (p.1, ⟨WithLp.toLp 2 ![ρ_c * (p.2 : Euc2) 0, Real.sin (α_c k) + ρ_c * (p.2 : Euc2) 1],
        mem_closedBall_zero_iff.mpr (by
          have h1 : |(p.2 : Euc2) 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 0).trans (mem_closedBall_zero_iff.mp p.2.2)
          have h2 : |(p.2 : Euc2) 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 1).trans (mem_closedBall_zero_iff.mp p.2.2)
          have hsin : |Real.sin (α_c k)| ≤ 1 / 16 := Real.abs_sin_le_abs.trans (hαc_16 k)
          have hsq : ‖(WithLp.toLp 2 ![ρ_c * (p.2 : Euc2) 0, Real.sin (α_c k) + ρ_c * (p.2 : Euc2) 1] : Euc2)‖ ^ 2 ≤ 1 := by
            rw [euc2_norm_sq_expand]; simp
            have ha : |ρ_c * (p.2 : Euc2) 0| ≤ 1 / 32 := by rw [abs_mul, abs_of_pos hρc0]; nlinarith
            have hb : |Real.sin (α_c k) + ρ_c * (p.2 : Euc2) 1| ≤ 1 / 16 + 1 / 32 := by
              calc |Real.sin (α_c k) + ρ_c * (p.2 : Euc2) 1|
                    ≤ |Real.sin (α_c k)| + |ρ_c * (p.2 : Euc2) 1| := abs_add_le _ _
                  _ ≤ 1 / 16 + 1 / 32 := by rw [abs_mul, abs_of_pos hρc0]; nlinarith
            nlinarith [abs_le.mp ha, abs_le.mp hb]
          nlinarith [norm_nonneg (WithLp.toLp 2 ![ρ_c * (p.2 : Euc2) 0, Real.sin (α_c k) + ρ_c * (p.2 : Euc2) 1] : Euc2)])⟩)
    have hq_eq (k : Fin m) (p : StandardHandle) : (D_e0 k).disc.framing p = D_ext.disc.framing (toQ k p) := by
      rw [← (D_e0 k).disc.extMap_eq p, ← D_ext.disc.extMap_eq (toQ k p)]; rfl
    rw [hq_eq k₁ p₁, hq_eq k₂ p₂] at hEq
    have hq := hD_inj (mem_univ _) (mem_univ _) hEq
    have hv1 : Real.sin (α_c k₂) + ρ_c * (p₂.2 : Euc2) 1 = Real.sin (α_c k₁) + ρ_c * (p₁.2 : Euc2) 1 := by
      simpa [toQ] using congrArg (fun x : StandardHandle => (x.2 : Euc2) 1) hq
    have hw1 : |(p₁.2 : Euc2) 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p₁.2.1 1).trans (mem_closedBall_zero_iff.mp p₁.2.2)
    have hw2 : |(p₂.2 : Euc2) 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p₂.2.1 1).trans (mem_closedBall_zero_iff.mp p₂.2.2)
    have h1 : |(Real.sin (α_c k₁) + ρ_c * (p₁.2 : Euc2) 1) - Real.sin (α_c k₁)| ≤ 2 * ρ_c := by
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hρc0]; nlinarith
    have h2 : |(Real.sin (α_c k₂) + ρ_c * (p₂.2 : Euc2) 1) - Real.sin (α_c k₂)| ≤ 2 * ρ_c := by
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hρc0]; nlinarith
    exact sin_band_disjoint (hαc_16 k₁) (hαc_16 k₂) hρc0 (hρc_sep k₁ k₂ hne) h1 (hv1 ▸ h2)
  have hDe0_core (k : Fin m) (x : ClosedD2) :
      (D_e0 k).disc.core x = D_ext.disc.extMap (euc2ProdToEuc4 (x.1, sVec (α_c k))) := by
    change (D_e0 k).disc.framing (x, ⟨0, mem_closedBall_self zero_le_one⟩) = _
    rw [← (D_e0 k).disc.extMap_eq]
    change D_ext.disc.extMap (euc2ProdToEuc4 (x.1, WithLp.toLp 2 ![ρ_c * 0, Real.sin (α_c k) + ρ_c * 0])) = _
    congr 1; apply congrArg euc2ProdToEuc4; refine Prod.ext rfl ?_
    ext i; fin_cases i <;> simp [sVec]
  -- Verify hit properties of `D_e0 k` at `x_k := xMap (sVec (α_c k))`:
  have hwk_props (k : Fin m) :
      let vk := sVec (α_c k)
      let wk := locG.symm (iV vk)
      wk ∈ Metric.ball (0 : Euc4) (r_loc / 2) ∧
      wk = euc2ProdToEuc4 (xMap vk, vk) ∧
      (euc4ToEuc2Prod (H wk)).1 = 0 ∧
      ‖xMap vk‖ ≤ r_xMax ∧
      (D_e0 k).disc.core ⟨xMap vk, mem_closedBall_zero_iff.mpr (by
        have h := hrloc_sub (Metric.ball_subset_ball (by linarith) (hδv_sub (hsVec_mem (α_c k) (abs_lt.mpr (hαc_mem k).1))).2.2.1)
        have hlt : ‖xMap vk‖ < r_xMax := lt_of_le_of_lt (m2_04b_norm_fst_le wk) (mem_ball_zero_iff.mp h.2.2)
        exact hlt.le.trans ((min_le_left _ _).trans (by norm_num)))⟩ =
        F_patch.extMap (euc2ProdToEuc4 (uMap vk, 0)) ∧
      (∀ x : ClosedD2, (D_e0 k).disc.core x ∈ Set.range F_patch.core → x.1 = xMap vk) ∧
      IsManifoldTransverseAt 4 (fun u : Euc2 => D_ext.disc.extMap (euc2ProdToEuc4 (u, vk)))
        (fun u : Euc2 => F_patch.extMap (euc2ProdToEuc4 (u, 0))) (xMap vk) (uMap vk) := by
    intro vk wk
    have hvk := hδv_sub (hsVec_mem (α_c k) (abs_lt.mpr (hαc_mem k).1))
    have hwk_ball : wk ∈ Metric.ball (0 : Euc4) (r_loc / 2) := hvk.2.2.1
    have hwk_loc : wk ∈ Metric.ball (0 : Euc4) r_loc := Metric.ball_subset_ball (by linarith) hwk_ball
    have hwk_good := hrloc_sub hwk_loc
    have hG_wk : G wk = iV vk := locG.right_inv hvk.2.1
    have hG_1 : (euc4ToEuc2Prod (H wk)).1 = 0 := by
      have := congrArg euc4FstCLM hG_wk
      simpa [G, iV, euc4FstCLM, euc2ProdToEuc4CLM] using this
    have hG_2 : (euc4ToEuc2Prod wk).2 = vk := by
      have := congrArg euc4SndCLM hG_wk
      simpa [G, iV, euc4SndCLM, euc2ProdToEuc4CLM] using this
    have hwk_eq : wk = euc2ProdToEuc4 (xMap vk, vk) := by
      change wk = euc2ProdToEuc4 ((euc4ToEuc2Prod wk).1, vk)
      rw [← hG_2]; exact (euc2ProdToEuc4_euc4ToEuc2Prod wk).symm
    have hxk_bd : ‖xMap vk‖ ≤ r_xMax :=
      (m2_04b_norm_fst_le wk).trans (mem_ball_zero_iff.mp hwk_good.2.2).le
    have hHit_wk : D_ext.disc.extMap wk = F_patch.extMap (euc2ProdToEuc4 (uMap vk, 0)) := by
      rw [← hH_eq wk hwk_good.2.1.1, ← hΨ_eq_core (uMap vk)]
      congr 1
      have hH_decomp : H wk = euc2ProdToEuc4 (0, (euc4ToEuc2Prod (H wk)).2) := by
        rw [← hG_1]; exact (euc2ProdToEuc4_euc4ToEuc2Prod (H wk)).symm
      rw [hH_decomp]
      change euc2ProdToEuc4CLM (0, u₀) + euc2ProdToEuc4CLM (0, (euc4ToEuc2Prod (H wk)).2) =
        euc2ProdToEuc4CLM (0, u₀ + (euc4ToEuc2Prod (H wk)).2)
      rw [← map_add, Prod.mk_add_mk, zero_add]
    refine ⟨hwk_ball, hwk_eq, hG_1, hxk_bd, ?_, ?_, ?_⟩
    · rw [hDe0_core, ← hwk_eq]; exact hHit_wk
    · intro x hxF
      have hx_lt : ‖(x : Euc2)‖ < r_loc / 2 := by
        by_contra hge; push Not at hge
        have hv_le : ‖vk‖ ≤ δ_out := (lt_of_lt_of_le hvk.2.2.2.2.1 (min_le_left _ _)).le
        have hmem := hδout (x, ⟨vk, mem_closedBall_zero_iff.mpr hvk.2.2.2.2.2.le⟩) ⟨hge, trivial⟩ hv_le
        rw [← D_ext.disc.extMap_eq, handleToEuc4] at hmem
        exact hmem (hDe0_core k x ▸ hxF)
      let wx : Euc4 := euc2ProdToEuc4 (x.1, vk)
      have hwx_ball : wx ∈ Metric.ball (0 : Euc4) r_loc := by
        rw [Metric.mem_ball, dist_zero_right]
        have hv_lt : ‖vk‖ < r_loc / 2 := lt_of_lt_of_le hvk.2.2.2.2.1 (min_le_right _ _)
        have hsq : ‖wx‖ ^ 2 = ‖x.1‖ ^ 2 + ‖vk‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, euc2_norm_sq_expand, euc2_norm_sq_expand, Fin.sum_univ_four]
          simp [wx, euc2ProdToEuc4, mkEuc4_apply_0, mkEuc4_apply_1, mkEuc4_apply_2, mkEuc4_apply_3,
            Real.norm_eq_abs, sq_abs]; ring
        nlinarith [norm_nonneg wx, norm_nonneg x.1, norm_nonneg vk]
      have hwx_good := hrloc_sub hwx_ball
      have hwx_eq := hH_eq wx hwx_good.2.1.1
      rcases hxF with ⟨uF, huF_eq⟩
      rw [hDe0_core] at huF_eq
      have hΨ_eq' : Ψ (euc2ProdToEuc4 (0, u₀) + H wx) = F_patch.extMap (euc2ProdToEuc4 (uF.1, 0)) := by
        rw [hwx_eq, ← huF_eq]; exact (F_patch.extMap_eq (uF, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
      have hsw_in : swap4 (euc2ProdToEuc4 (0, u₀) + H wx) ∈ Set.range handleToEuc4 := by
        have hmemU := hH_UΨ wx hwx_good.2.1.1
        refine ⟨(⟨(euc4ToEuc2Prod (euc2ProdToEuc4 (0, u₀) + H wx)).2, mem_closedBall_zero_iff.mpr hmemU.2.le⟩,
          ⟨(euc4ToEuc2Prod (euc2ProdToEuc4 (0, u₀) + H wx)).1, mem_closedBall_zero_iff.mpr hmemU.1.le⟩), ?_⟩
        ext i; fin_cases i <;>
          change _ = (euc2ProdToEuc4 ((euc4ToEuc2Prod _).2, (euc4ToEuc2Prod _).1)) _ <;>
          simp [handleToEuc4, euc2ProdToEuc4, euc4ToEuc2Prod, mkEuc4_apply_0, mkEuc4_apply_1,
            mkEuc4_apply_2, mkEuc4_apply_3, mkEuc2_apply_0, mkEuc2_apply_1]
      rcases hsw_in with ⟨pH, hpH⟩
      have hEq_p : pH = (uF, ⟨0, mem_closedBall_self zero_le_one⟩) := by
        apply hF_inj
        rw [← F_patch.extMap_eq pH, ← F_patch.extMap_eq, hpH]
        exact hΨ_eq'
      have hHwx_1 : (euc4ToEuc2Prod (H wx)).1 = 0 := by
        have hsw_2 := congrArg (fun z : Euc4 => (euc4ToEuc2Prod z).2) (hpH.symm.trans (congrArg handleToEuc4 hEq_p))
        have h1 : (euc4ToEuc2Prod (swap4 (euc2ProdToEuc4 (0, u₀) + H wx))).2 = (euc4ToEuc2Prod (H wx)).1 := by
          ext i; fin_cases i <;>
            change (euc4ToEuc2Prod (euc2ProdToEuc4 ((euc4ToEuc2Prod _).2, (euc4ToEuc2Prod _).1))).2 _ = _ <;>
            simp [euc2ProdToEuc4, euc4ToEuc2Prod, mkEuc4_apply_0, mkEuc4_apply_1, mkEuc4_apply_2, mkEuc4_apply_3,
              mkEuc2_apply_0, mkEuc2_apply_1]
        rw [h1] at hsw_2
        simpa [handleToEuc4] using hsw_2
      have hG_wx : G wx = G wk := by
        rw [hG_wk]; dsimp only [G, iV]; rw [hHwx_1]
        change euc2ProdToEuc4 (0, (euc4ToEuc2Prod (euc2ProdToEuc4 (x.1, vk))).2) = euc2ProdToEuc4 (0, vk)
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have hwx_eq_wk : wx = wk := locG.injOn hwx_good.1 hwk_good.1 hG_wx
      have := congrArg (fun z : Euc4 => (euc4ToEuc2Prod z).1) hwx_eq_wk
      simpa [wx, xMap] using this
    · -- Transversality at `(xMap vk, uMap vk)` directly from `hwk_good.2.1.2 : Bijective (∂v_F/∂x at wk)`!
      intro _
      let pU : StandardHandle := (⟨uMap vk, Metric.ball_subset_closedBall hvk.2.2.2.1⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
      let ch := chartAt Euc4 (D_ext.disc.extMap wk)
      have hpt : D_ext.disc.extMap (euc2ProdToEuc4 (xMap vk, vk)) = F_patch.extMap (euc2ProdToEuc4 (uMap vk, 0)) := by
        rw [← hwk_eq]; exact hHit_wk
      have hU_eq_H : euc2ProdToEuc4 (0, u₀) + H wk = euc2ProdToEuc4 (0, uMap vk) := by
        have hH_decomp : H wk = euc2ProdToEuc4 (0, (euc4ToEuc2Prod (H wk)).2) := by
          rw [← hG_1]; exact (euc2ProdToEuc4_euc4ToEuc2Prod (H wk)).symm
        rw [hH_decomp]
        change euc2ProdToEuc4CLM (0, u₀) + euc2ProdToEuc4CLM (0, (euc4ToEuc2Prod (H wk)).2) =
          euc2ProdToEuc4CLM (0, u₀ + (euc4ToEuc2Prod (H wk)).2)
        rw [← map_add, Prod.mk_add_mk, zero_add]
      have hch_cd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ch (D_ext.disc.extMap wk) :=
        (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (ch.open_source.mem_nhds (mem_chart_source Euc4 _))
      have hΨ_d : DifferentiableAt ℝ (ch ∘ Ψ) (euc2ProdToEuc4 (0, uMap vk)) := by
        have hΨ_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ (euc2ProdToEuc4 (0, uMap vk)) :=
          (F_patch.contMDiff_extMap.comp swap4.contMDiff).contMDiffAt
        have hpt' : Ψ (euc2ProdToEuc4 (0, uMap vk)) = D_ext.disc.extMap wk := by
          rw [hΨ_eq_core, ← hHit_wk]
        exact (((hpt'.symm ▸ hch_cd).comp _ hΨ_at).contDiffAt).differentiableAt (by simp)
      have hΨ_bij : Function.Bijective (fderiv ℝ (ch ∘ Ψ) (euc2ProdToEuc4 (0, uMap vk))) := by
        have hsw : swap4 (euc2ProdToEuc4 (0, uMap vk)) = handleToEuc4 pU := by
          ext i; fin_cases i <;>
            change (euc2ProdToEuc4 ((euc4ToEuc2Prod _).2, (euc4ToEuc2Prod _).1)) _ = _ <;>
            simp [pU, handleToEuc4, euc2ProdToEuc4, euc4ToEuc2Prod, mkEuc4_apply_0, mkEuc4_apply_1,
              mkEuc4_apply_2, mkEuc4_apply_3, mkEuc2_apply_0, mkEuc2_apply_1]
        have h1 : DifferentiableAt ℝ (ch ∘ F_patch.extMap) (handleToEuc4 pU) := by
          have hpt' : F_patch.extMap (handleToEuc4 pU) = D_ext.disc.extMap wk := by
            change F_patch.extMap (euc2ProdToEuc4 (uMap vk, 0)) = _; exact hHit_wk.symm
          exact (((hpt'.symm ▸ hch_cd).comp _ F_patch.contMDiff_extMap.contMDiffAt).contDiffAt).differentiableAt (by simp)
        change Function.Bijective (fderiv ℝ ((ch ∘ F_patch.extMap) ∘ swap4) _)
        rw [fderiv_comp _ (hsw ▸ h1) swap4.differentiableAt, hsw, swap4.fderiv]
        have hch_eq : ch = chartAt Euc4 (F_patch.extMap (handleToEuc4 pU)) := by
          dsimp only [ch]; rw [hHit_wk]; rfl
        rw [hch_eq]; exact (hF_bij pU).comp hswap_bij
      -- Pull back `ch ∘ D_ext(·, vk)` and `ch ∘ F_patch(·, 0)` through `(fderiv (ch ∘ Ψ))⁻¹`!
      let LΨ := fderiv ℝ (ch ∘ Ψ) (euc2ProdToEuc4 (0, uMap vk))
      have hD_ev : (fun u : Euc2 => ch (D_ext.disc.extMap (euc2ProdToEuc4 (u, vk)))) =ᶠ[𝓝 (xMap vk)]
          (fun u : Euc2 => (ch ∘ Ψ) (euc2ProdToEuc4 (0, u₀) + H (euc2ProdToEuc4 (u, vk)))) := by
        have hopen : IsOpen {u : Euc2 | euc2ProdToEuc4 (u, vk) ∈ Metric.ball (0 : Euc4) r_H} :=
          Metric.isOpen_ball.preimage (contDiff_euc2ProdToEuc4.continuous.comp (continuous_id.prodMk continuous_const))
        have hmem_open : xMap vk ∈ {u : Euc2 | euc2ProdToEuc4 (u, vk) ∈ Metric.ball (0 : Euc4) r_H} := by
          change euc2ProdToEuc4 (xMap vk, vk) ∈ Metric.ball (0 : Euc4) r_H
          rw [← hwk_eq]; exact hwk_good.2.1.1
        filter_upwards [hopen.mem_nhds hmem_open] with u hu
        dsimp only [Function.comp_apply]; rw [hH_eq _ hu]
      have hD_fd : fderiv ℝ (fun u : Euc2 => ch (D_ext.disc.extMap (euc2ProdToEuc4 (u, vk)))) (xMap vk) =
          LΨ.comp ((fderiv ℝ H wk).comp (euc2ProdToEuc4CLM.comp
            ((ContinuousLinearMap.id ℝ Euc2).prod (0 : Euc2 →L[ℝ] Euc2)))) := by
        rw [hD_ev.fderiv_eq]
        have hH_d : DifferentiableAt ℝ H wk :=
          (hH_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hwk_good.2.1.1)).differentiableAt (by simp)
        let f1 : Euc2 → Euc4 := fun u => euc2ProdToEuc4 (u, vk)
        have hf1 : HasFDerivAt f1 (euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ Euc2).prod (0 : Euc2 →L[ℝ] Euc2))) (xMap vk) :=
          euc2ProdToEuc4CLM.hasFDerivAt.comp _ ((hasFDerivAt_id _).prodMk (hasFDerivAt_const vk _))
        have hf2 : HasFDerivAt (fun u => euc2ProdToEuc4 (0, u₀) + H (f1 u))
            ((fderiv ℝ H wk).comp (euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ Euc2).prod (0 : Euc2 →L[ℝ] Euc2)))) (xMap vk) := by
          have : f1 (xMap vk) = wk := hwk_eq.symm
          have h3 := (hasFDerivAt_const (euc2ProdToEuc4 (0, u₀)) (xMap vk)).add ((this ▸ hH_d.hasFDerivAt).comp (xMap vk) hf1)
          rw [zero_add, this] at h3
          exact h3
        have hf3 : HasFDerivAt (ch ∘ Ψ) LΨ (euc2ProdToEuc4 (0, u₀) + H (f1 (xMap vk))) := by
          rw [show f1 (xMap vk) = wk from hwk_eq.symm, hU_eq_H]; exact hΨ_d.hasFDerivAt
        exact (hf3.comp (xMap vk) hf2).fderiv
      have hF_fd : fderiv ℝ (fun u : Euc2 => ch (F_patch.extMap (euc2ProdToEuc4 (u, 0)))) (uMap vk) =
          LΨ.comp iV := by
        have heq : (fun u : Euc2 => ch (F_patch.extMap (euc2ProdToEuc4 (u, 0)))) = fun u => (ch ∘ Ψ) (iV u) := by
          funext u; dsimp only [Function.comp_apply, iV]; rw [← hΨ_eq_core u]; rfl
        rw [heq]
        exact (hΨ_d.hasFDerivAt.comp (uMap vk) iV.hasFDerivAt).fderiv
      -- Check `sup` of ranges equals `⊤` by applying `LΨ` to `(v_F, u_F)`!
      rw [eq_top_iff]; intro y _
      obtain ⟨z, rfl⟩ := hΨ_bij.2 y
      obtain ⟨v1, hv1⟩ := hwk_good.2.1.2.2 (euc4FstCLM z)
      let w1 := (fderiv ℝ H wk) (euc2ProdToEuc4 (v1, 0))
      let v2 := euc4SndCLM z - euc4SndCLM w1
      have hz_eq : z = w1 + iV v2 := by
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod z, ← euc2ProdToEuc4_euc4ToEuc2Prod (w1 + iV v2)]
        apply congrArg euc2ProdToEuc4
        refine Prod.ext ?_ ?_
        · change euc4FstCLM z = euc4FstCLM (w1 + iV v2)
          have h1 : euc4FstCLM w1 = euc4FstCLM z := hv1
          rw [map_add, h1]
          have h0 : euc4FstCLM (iV v2) = 0 := by
            change (euc4ToEuc2Prod (euc2ProdToEuc4 (0, v2))).1 = 0
            rw [euc4ToEuc2Prod_euc2ProdToEuc4]
          rw [h0, add_zero]
        · change euc4SndCLM z = euc4SndCLM (w1 + iV v2)
          rw [map_add]
          have h2 : euc4SndCLM (iV v2) = v2 := by
            change (euc4ToEuc2Prod (euc2ProdToEuc4 (0, v2))).2 = v2
            rw [euc4ToEuc2Prod_euc2ProdToEuc4]
          rw [h2]; dsimp only [v2]; abel
      have hch_wk : chartAt (Euc 4) (D_ext.disc.extMap (euc2ProdToEuc4 (xMap vk, vk))) = ch :=
        congrArg (fun p => chartAt (Euc 4) (D_ext.disc.extMap p)) hwk_eq.symm
      rw [hz_eq, map_add]
      refine Submodule.add_mem_sup ?_ ?_
      · refine ⟨v1, ?_⟩
        change fderiv ℝ (chartAt (Euc 4) (D_ext.disc.extMap (euc2ProdToEuc4 (xMap vk, vk))) ∘
          fun u : Euc2 => D_ext.disc.extMap (euc2ProdToEuc4 (u, vk))) (xMap vk) v1 = LΨ w1
        rw [hch_wk]
        change fderiv ℝ (fun u : Euc2 => ch (D_ext.disc.extMap (euc2ProdToEuc4 (u, vk)))) (xMap vk) v1 = LΨ w1
        rw [hD_fd]; rfl
      · refine ⟨v2, ?_⟩
        change fderiv ℝ (chartAt (Euc 4) (D_ext.disc.extMap (euc2ProdToEuc4 (xMap vk, vk))) ∘
          fun u : Euc2 => F_patch.extMap (euc2ProdToEuc4 (u, 0))) (uMap vk) v2 = LΨ (iV v2)
        rw [hch_wk]
        change fderiv ℝ (fun u : Euc2 => ch (F_patch.extMap (euc2ProdToEuc4 (u, 0)))) (uMap vk) v2 = LΨ (iV v2)
        rw [hF_fd]; rfl
  -- Recenter each `D_e0 k` from `xMap (sVec (α_c k))` to `0`!
  have hRec_ex : ∀ k : Fin m, ∃ D_e : SmoothCap4D (b_e k),
      Set.range D_e.disc.framing = Set.range (D_e0 k).disc.framing ∧
      Set.InjOn D_e.disc.framing Set.univ ∧
      D_e.disc.core ⟨0, mem_closedBall_self zero_le_one⟩ = F_patch.extMap (euc2ProdToEuc4 (uMap (sVec (α_c k)), 0)) ∧
      (∀ x : ClosedD2, D_e.disc.core x ∈ Set.range F_patch.core → x = ⟨0, mem_closedBall_self zero_le_one⟩) ∧
      IsManifoldTransverseAt 4 (discCoreMap4D D_e.disc)
        (fun u : Euc2 => F_patch.extMap (euc2ProdToEuc4 (u, 0))) 0 (uMap (sVec (α_c k))) := fun k => by
    obtain ⟨-, -, -, hxk_bd, hHit_k, hUniq_k, hTr_k⟩ := hwk_props k
    obtain ⟨D_e, hDrng, hDinj, hD0, hDcore, hDnear⟩ :=
      m2_04b_cap_recenter (D_e0 k) (hDe0_inj k) hM1 hM_bd hxk_bd
    refine ⟨D_e, hDrng, hDinj, hD0.trans hHit_k, fun x hxF => ?_, ?_⟩
    · obtain ⟨w, hw_eq, hw_iff⟩ := hDcore x
      rw [hw_eq] at hxF
      exact hw_iff.mpr (Subtype.ext (hUniq_k w hxF))
    · intro hEq
      have hEv : discCoreMap4D D_e.disc =ᶠ[𝓝 (0 : Euc2)]
          fun w : Euc2 => D_ext.disc.extMap (euc2ProdToEuc4 (w + xMap (sVec (α_c k)), sVec (α_c k))) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4))] with w hw
        rw [hDnear w (mem_ball_zero_iff.mp hw)]
        change D_ext.disc.extMap (euc2ProdToEuc4 (w + xMap (sVec (α_c k)),
          WithLp.toLp 2 ![ρ_c * 0, Real.sin (α_c k) + ρ_c * 0])) = _
        congr 1; apply congrArg euc2ProdToEuc4; refine Prod.ext rfl ?_
        ext i; fin_cases i <;> simp [sVec]
      let ch := chartAt (Euc 4) (discCoreMap4D D_e.disc 0)
      have hpt : discCoreMap4D D_e.disc 0 = D_ext.disc.extMap (euc2ProdToEuc4 (xMap (sVec (α_c k)), sVec (α_c k))) := by
        simpa using hEv.eq_of_nhds
      have hfd_eq : fderiv ℝ (ch ∘ discCoreMap4D D_e.disc) 0 =
          fderiv ℝ (ch ∘ fun u : Euc2 => D_ext.disc.extMap (euc2ProdToEuc4 (u, sVec (α_c k)))) (xMap (sVec (α_c k))) := by
        have hEvC : (ch ∘ discCoreMap4D D_e.disc) =ᶠ[𝓝 (0 : Euc2)]
            (fun w => ch (D_ext.disc.extMap (euc2ProdToEuc4 (w + xMap (sVec (α_c k)), sVec (α_c k))))) :=
          hEv.mono fun w hw => congrArg ch hw
        rw [hEvC.fderiv_eq]
        have hTr_d : DifferentiableAt ℝ (ch ∘ fun u : Euc2 => D_ext.disc.extMap (euc2ProdToEuc4 (u, sVec (α_c k)))) (xMap (sVec (α_c k))) := by
          have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ch (D_ext.disc.extMap (euc2ProdToEuc4 (xMap (sVec (α_c k)), sVec (α_c k)))) :=
            (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
              (ch.open_source.mem_nhds (hpt ▸ mem_chart_source Euc4 _))
          have hmap : ContMDiff (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (fun u : Euc2 => D_ext.disc.extMap (euc2ProdToEuc4 (u, sVec (α_c k)))) :=
            D_ext.disc.contMDiff_extMap.comp (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff
          exact ((hch.comp (xMap (sVec (α_c k))) hmap.contMDiffAt).contDiffAt).differentiableAt (by simp)
        have hsh : HasFDerivAt (fun w : Euc2 => w + xMap (sVec (α_c k))) (ContinuousLinearMap.id ℝ Euc2) 0 :=
          (hasFDerivAt_id (0 : Euc2)).add_const _
        change fderiv ℝ ((ch ∘ fun u : Euc2 => D_ext.disc.extMap (euc2ProdToEuc4 (u, sVec (α_c k)))) ∘
          (fun w : Euc2 => w + xMap (sVec (α_c k)))) 0 = _
        rw [fderiv_comp 0 (by simpa using hTr_d) hsh.differentiableAt, hsh.fderiv, zero_add,
          ContinuousLinearMap.comp_id]
      have hch_eq : ch = chartAt (Euc 4) (D_ext.disc.extMap (euc2ProdToEuc4 (xMap (sVec (α_c k)), sVec (α_c k)))) :=
        congrArg (chartAt (Euc 4)) hpt
      have hTr_spec := hTr_k (hpt.symm.trans hEq)
      dsimp only [IsManifoldTransverseAt] at hTr_spec ⊢
      rw [show chartAt (Euc 4) (discCoreMap4D D_e.disc 0) = ch from rfl, hfd_eq, hch_eq]
      exact hTr_spec
  choose D_e hDe_rng hDe_inj hDe_hit hDe_uniq hDe_tr using hRec_ex
  let u_e : Fin m → Euc2 := fun k => uMap (sVec (α_c k))
  refine ⟨b_e, D_e, T_e, u_e,
    fun k => (hDe_rng k).symm ▸ (D_ext.subCap_range_subset (hαc_16 k) hρc0 hρc32),
    hDe_inj,
    fun k₁ k₂ hne => by dsimp only; rw [hDe_rng k₁, hDe_rng k₂]; exact hDe0_pw hne,
    fun k => (T_e_sub k).2.1,
    fun k => (T_e_sub k).2.2.1,
    fun k => (T_e_sub k).2.2.2.1,
    fun k₁ k₂ hne => SmoothModelGrope4D.subGrope_body_disjoint T_ext (hαc_bd k₁) (hαc_bd k₂) hρc0 hρc32 (hρc_sep k₁ k₂ hne),
    fun k => ?_,
    fun k₁ k₂ hne => ?_,
    fun k => (hδv_sub (hsVec_mem (α_c k) (abs_lt.mpr (hαc_mem k).1))).2.2.2.1,
    fun k₁ k₂ hEq => hαc_inj (hsVec_inj (hαc_mem k₁).1 (hαc_mem k₂).1 hEq),
    fun k => (hαc_mem k).2,
    hDe_hit, hDe_uniq, hDe_tr⟩
  · apply Subset.antisymm
    · intro y ⟨hyT, hyD⟩
      rw [hDe_rng k] at hyD
      have hy0 : y ∈ SmoothModelGrope4D.bodyCarrier T_ext ∩ Set.range D_ext.disc.framing :=
        ⟨(T_e_sub k).2.1 hyT, D_ext.subCap_range_subset (hαc_16 k) hρc0 hρc32 hyD⟩
      rw [hT_inter_D] at hy0
      have hy1 : y ∈ SmoothModelGrope4D.bodyCarrier (T_e k) ∩ Set.range b_ext.map := ⟨hyT, hy0⟩
      rwa [(T_e_sub k).2.2.2.2] at hy1
    · exact subset_inter (SmoothModelGrope4D.bdry_subset_bodyCarrier (T_e k))
        (fun _ ⟨pa, hpa⟩ => hpa ▸ ⟨pa.1, (D_e k).disc.agrees_boundary pa⟩)
  · rw [Set.disjoint_left]; intro y hyT hyD
    rw [hDe_rng k₂] at hyD
    have hy0 : y ∈ SmoothModelGrope4D.bodyCarrier T_ext ∩ Set.range D_ext.disc.framing :=
      ⟨(T_e_sub k₁).2.1 hyT, D_ext.subCap_range_subset (hαc_16 k₂) hρc0 hρc32 hyD⟩
    rw [hT_inter_D] at hy0
    have hy1 : y ∈ SmoothModelGrope4D.bodyCarrier (T_e k₁) ∩ Set.range b_ext.map := ⟨hyT, hy0⟩
    rw [(T_e_sub k₁).2.2.2.2] at hy1
    rcases hy1 with ⟨pa, rfl⟩
    exact Set.disjoint_left.mp (hDe0_pw hne) ⟨pa.1, (D_e0 k₁).disc.agrees_boundary pa⟩ hyD

end PlanarPatchParallelCopies

/-! ## Section 3 — Single-Patch Matched Necks & Pairwise-Body-Disjoint Target Gropes -/

section SinglePatchNecksAndGropes

/-- Flat data bundle for per-planar-patch matched necks & pairwise-body-disjoint glued target gropes. -/
structure M2PatchGropeTubeData
    {K : Set M} {a : ℕ} {b_F : FramedDiskBoundary M K} (F_patch : CInfFramedDisc b_F)
    {b_ext : FramedDiskBoundary M K}
    (T_ext : SmoothModelGrope4D b_ext (a + 1)) (D_ext : SmoothCap4D b_ext)
    (W_h V_ext_h O_F Z_core Z_forb Z_capsA Z_allC Z_otherF Z_otherExt : Set M)
    {N m : ℕ} {b_C : Fin N → FramedDiskBoundary M K} (C_fam : ∀ i : Fin N, SmoothCap4D (b_C i))
    (own : Fin m → Fin N) (x_s : Fin m → ClosedD2) (r_0 : Fin m → ℝ) where
  r_k : Fin m → ℝ
  ρ_k : Fin m → ℝ
  wScale : Fin m → ℝ
  U_tube : Fin m → Set Euc4
  φ_tube : Fin m → Euc4 → M
  b_tgt : Fin m → FramedDiskBoundary M K
  G_tgt : ∀ k : Fin m, SmoothModelGrope4D (b_tgt k) (a + 1)
  hrk0 : ∀ k, 0 < r_k k
  hrk_lt : ∀ k, r_k k < r_0 k / 4
  hρk0 : ∀ k, 0 < ρ_k k
  hρk1 : ∀ k, ρ_k k ≤ 1
  hw0 : ∀ k, 0 < wScale k
  hwMax : ∀ k, wScale k ≤ tubeMaxWidth
  hUt_open : ∀ k, IsOpen (U_tube k)
  hUt_sub : ∀ k, tubeNeck4D 1 1 (wScale k) '' {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
    ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ U_tube k
  hφ_cd : ∀ k, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (φ_tube k) (U_tube k)
  hφ_bij : ∀ k, ∀ w ∈ U_tube k, Function.Bijective (fderiv ℝ (chartAt Euc4 (φ_tube k w) ∘ φ_tube k) w)
  hφ_inj : ∀ k, Set.InjOn (φ_tube k) (tubeNeck4D 1 1 (wScale k) '' {z : Euc4 |
    1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1})
  hOuter : ∀ k (z : Euc4), ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
    φ_tube k (tubeNeck4D 1 1 (wScale k) z) =
      (C_fam (own k)).disc.extMap (euc2ProdToEuc4
        ((x_s k : Euc2) + r_k k • (euc4ToEuc2Prod z).1, ρ_k k • (euc4ToEuc2Prod z).2))
  hInner : ∀ k (p : attachingRegion),
    (b_tgt k).flipV.map p =
      φ_tube k (tubeNeck4D 1 1 (wScale k) (euc2ProdToEuc4 ((1 / 2 : ℝ) • p.1.1.1, p.1.2.1)))
  hTube_sub : ∀ k, φ_tube k '' (tubeNeck4D 1 1 (wScale k) '' {z : Euc4 |
    1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) ⊆
    (O_F ∩ F_patch.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) \
      (Set.range F_patch.core ∪ Z_forb ∪ Z_capsA ∪ Set.range b_F.map)
  hTube_pw : Pairwise fun k₁ k₂ => Disjoint
    (φ_tube k₁ '' (tubeNeck4D 1 1 (wScale k₁) '' {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}))
    (φ_tube k₂ '' (tubeNeck4D 1 1 (wScale k₂) '' {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}))
  hStart_disj : ∀ (k : Fin m) (i : Fin N) (u v : Euc2), ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
    (∀ k' : Fin m, own k' = i → r_k k' ≤ ‖u - (x_s k' : Euc2)‖) →
    (∀ k' : Fin m, own k' = i → ‖u - (x_s k' : Euc2)‖ ≤ r_0 k' → ‖v‖ ≤ ρ_k k') →
    (own k ≠ i → (C_fam i).disc.extMap (euc2ProdToEuc4 (u, v)) ∉
      φ_tube k '' (tubeNeck4D 1 1 (wScale k) '' {z : Euc4 |
        1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1})) ∧
    (own k = i → (C_fam i).disc.extMap (euc2ProdToEuc4 (u, v)) ∉
      φ_tube k '' (tubeNeck4D 1 1 (wScale k) '' {z : Euc4 |
        1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}))
  hStart_near : ∀ k (u v : Euc2), r_k k ≤ ‖u - (x_s k : Euc2)‖ →
    ‖u - (x_s k : Euc2)‖ ≤ (129 / 128 : ℝ) * r_k k → ‖v‖ ≤ ρ_k k →
    (C_fam (own k)).disc.extMap (euc2ProdToEuc4 (u, v)) ∉ Set.range F_patch.core
  hGtgt_sub_W : ∀ k, SmoothModelGrope4D.bodyCarrier (G_tgt k) ⊆ W_h \ (Z_core ∪ Z_forb)
  hGtgt_pieces : ∀ k, SmoothModelGrope4D.bodyCarrier (G_tgt k) ⊆
    Set.range D_ext.disc.framing ∪ SmoothModelGrope4D.bodyCarrier T_ext ∪ V_ext_h
  hGtgt_capsA_out : ∀ k, SmoothModelGrope4D.bodyCarrier (G_tgt k) ⊆
    SmoothModelGrope4D.bodyCarrier T_ext ∪ Z_capsAᶜ
  hGtgt_caps : ∀ k, SmoothModelGrope4D.capsCarrier (G_tgt k) ⊆ SmoothModelGrope4D.capsCarrier T_ext
  hGtgt_openCaps : ∀ k,
    SmoothModelGrope4D.openCapsCarrier (G_tgt k) ⊆ SmoothModelGrope4D.openCapsCarrier T_ext
  hGtgt_pw : Pairwise fun k₁ k₂ =>
    Disjoint (SmoothModelGrope4D.bodyCarrier (G_tgt k₁)) (SmoothModelGrope4D.bodyCarrier (G_tgt k₂))
  hGtgt_inter_tube : ∀ k, SmoothModelGrope4D.bodyCarrier (G_tgt k) ∩
    (φ_tube k '' (tubeNeck4D 1 1 (wScale k) '' {z : Euc4 |
      1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1})) =
    Set.range (b_tgt k).map
  hGtgt_disj_other_tube : ∀ k₁ k₂, k₁ ≠ k₂ →
    Disjoint (SmoothModelGrope4D.bodyCarrier (G_tgt k₁))
      (φ_tube k₂ '' (tubeNeck4D 1 1 (wScale k₂) '' {z : Euc4 |
        1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}))
  hGtgt_disj_allC : ∀ k, Disjoint (SmoothModelGrope4D.bodyCarrier (G_tgt k)) Z_allC
  hGtgt_disj_otherF : ∀ k, Disjoint (SmoothModelGrope4D.bodyCarrier (G_tgt k)) Z_otherF
  hGtgt_disj_otherExt : ∀ k, Disjoint (SmoothModelGrope4D.bodyCarrier (G_tgt k)) Z_otherExt

set_option maxHeartbeats 2400000 in
/-- **Single-Patch Matched Necks & Pairwise-Body-Disjoint Target Gropes (`p1bStep3_uniDrv_patch_singleHandle_necks_and_gropes`)**:
Exact `CInfFramedDisc` planar-patch twin of `step1_l17_5_singleHandle_necks_and_gropes`! -/
theorem p1bStep3_uniDrv_patch_singleHandle_necks_and_gropes
    {K : Set M} {a : ℕ} {b_F : FramedDiskBoundary M K}
    (F_patch : CInfFramedDisc b_F)
    (hF_inj : Function.Injective F_patch.framing)
    (hF_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (F_patch.extMap (handleToEuc4 p)) ∘ F_patch.extMap) (handleToEuc4 p)))
    {b_ext : FramedDiskBoundary M K}
    (T_ext : SmoothModelGrope4D b_ext (a + 1)) (D_ext : SmoothCap4D b_ext)
    (hT_inter_D : SmoothModelGrope4D.bodyCarrier T_ext ∩ Set.range D_ext.disc.framing = Set.range b_ext.map)
    (hD_inj : Set.InjOn D_ext.disc.framing Set.univ)
    {u₀ : Euc2} (hu₀_open : u₀ ∈ OpenD2)
    (hHit₀ : D_ext.disc.core ⟨0, mem_closedBall_self zero_le_one⟩ = F_patch.extMap (euc2ProdToEuc4 (u₀, 0)))
    (hUniq₀ : ∀ x : ClosedD2, D_ext.disc.core x ∈ Set.range F_patch.core →
      x = ⟨0, mem_closedBall_self zero_le_one⟩)
    (hTr₀ : IsManifoldTransverseAt 4 (discCoreMap4D D_ext.disc)
      (fun u : Euc2 => F_patch.extMap (euc2ProdToEuc4 (u, 0))) 0 u₀)
    {W_h V_ext_h O_F Z_core Z_forb Z_capsA Z_allC Z_otherF Z_otherExt : Set M}
    (hWh_K : Disjoint W_h K)
    (hVext_open : IsOpen V_ext_h) (hVext_sub_W : V_ext_h ⊆ W_h)
    (hOF_open : IsOpen O_F) (hCore_sub_OF : Set.range F_patch.core ⊆ O_F) (hOF_sub_W : O_F ⊆ W_h)
    (hZcore_cl : IsClosed Z_core) (hZforb_cl : IsClosed Z_forb)
    (hZcapsA_cl : IsClosed Z_capsA) (hZallC_cl : IsClosed Z_allC)
    (hZotherF_cl : IsClosed Z_otherF) (hZotherExt_cl : IsClosed Z_otherExt)
    (hCore_sub_Zcore : Set.range F_patch.core ⊆ Z_core)
    (hZforb_disj_core : Disjoint Z_forb (Set.range F_patch.core))
    (hZcapsA_disj_core : Disjoint Z_capsA (Set.range F_patch.core))
    (hD_sub_Vext : Set.range D_ext.disc.framing ⊆ V_ext_h)
    (hD_disj_bad : Disjoint (Set.range D_ext.disc.framing) (Z_forb ∪ Z_capsA))
    (hD_disj_allC : Disjoint (Set.range D_ext.disc.framing) Z_allC)
    (hD_disj_otherF : Disjoint (Set.range D_ext.disc.framing) Z_otherF)
    (hD_disj_otherExt : Disjoint (Set.range D_ext.disc.framing) Z_otherExt)
    (hD_inter_Zcore : Set.range D_ext.disc.framing ∩ Z_core ⊆ Set.range F_patch.core)
    (hT_sub_W : SmoothModelGrope4D.bodyCarrier T_ext ⊆ W_h)
    (hT_disj_bad : Disjoint (SmoothModelGrope4D.bodyCarrier T_ext) (Z_core ∪ Z_forb))
    (hT_disj_allC : Disjoint (SmoothModelGrope4D.bodyCarrier T_ext) Z_allC)
    (hT_disj_otherF : Disjoint (SmoothModelGrope4D.bodyCarrier T_ext) Z_otherF)
    (hT_disj_otherExt : Disjoint (SmoothModelGrope4D.bodyCarrier T_ext) Z_otherExt)
    (hT_open_sub_capsA : SmoothModelGrope4D.openCapsCarrier T_ext ⊆ Z_capsA)
    {N m : ℕ} {b_C : Fin N → FramedDiskBoundary M K} (C_fam : ∀ i : Fin N, SmoothCap4D (b_C i))
    (own : Fin m → Fin N) (x_s : Fin m → ClosedD2) (u_s : Fin m → Euc2) (r_0 : Fin m → ℝ)
    (hr0_pos : ∀ k, 0 < r_0 k) (hx_in : ∀ k, ‖(x_s k : Euc2)‖ + 6 * r_0 k < 1)
    (hx_disj : ∀ k₁ k₂, k₁ ≠ k₂ → own k₁ = own k₂ → 6 * r_0 k₁ + 6 * r_0 k₂ < ‖(x_s k₁ : Euc2) - (x_s k₂ : Euc2)‖)
    (hus_open : ∀ k, u_s k ∈ OpenD2)
    (hus_inj : Function.Injective u_s)
    (hHit_s : ∀ k, (C_fam (own k)).disc.core (x_s k) = F_patch.extMap (euc2ProdToEuc4 (u_s k, 0)))
    (hTr_s : ∀ k, IsManifoldTransverseAt 4 (discCoreMap4D (C_fam (own k)).disc)
      (fun u : Euc2 => F_patch.extMap (euc2ProdToEuc4 (u, 0))) (x_s k).1 (u_s k))
    (hC_core_hits : ∀ (i : Fin N) (x : ClosedD2), (C_fam i).disc.core x ∈ Set.range F_patch.core →
      ∃ k : Fin m, own k = i ∧ x = x_s k)
    (hC_far_disj : ∀ i : Fin N,
      Disjoint ((C_fam i).disc.framing '' {p : StandardHandle |
        ∀ k : Fin m, own k = i → r_0 k ≤ ‖(p.1 : Euc2) - (x_s k : Euc2)‖})
        (Set.range F_patch.core)) :
    Nonempty (M2PatchGropeTubeData F_patch T_ext D_ext W_h V_ext_h O_F
      Z_core Z_forb Z_capsA Z_allC Z_otherF Z_otherExt C_fam own x_s r_0) := by
  classical
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : CompactSpace StandardHandle := inferInstance
  let : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    ((isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact)
  have hD_sub_W : Set.range D_ext.disc.framing ⊆ W_h := hD_sub_Vext.trans hVext_sub_W
  obtain ⟨b_e, D_e, T_e, u_e, hDe_sub, hDe_inj, hDe_pw, hTe_sub, hTe_caps, hTe_open,
      hTe_pw, hTe_inter_De, hTe_disj_otherDe, hue_open, hue_inj, hue_notUs,
      hDe_hit, hDe_uniq, hDe_tr⟩ :=
    p1bStep3_uniDrv_patch_parallelCopies F_patch hF_inj hF_bij T_ext D_ext hT_inter_D hD_inj
      hu₀_open hHit₀ hUniq₀ hTr₀ m (Set.finite_range u_s)
  let A_ext : Set M := Z_forb ∪ Z_capsA ∪ SmoothModelGrope4D.bodyCarrier T_ext
  have hAext_cl : IsClosed A_ext :=
    (hZforb_cl.union hZcapsA_cl).union (SmoothModelGrope4D.isCompact_bodyCarrier T_ext).isClosed
  have hAext_disj : Disjoint A_ext (Set.range F_patch.core) :=
    (hZforb_disj_core.union_left hZcapsA_disj_core).union_left
      (hT_disj_bad.mono_right (hCore_sub_Zcore.trans subset_union_left))
  obtain ⟨b_q, sgnV1, r_k, r_mid_s, r_mid_e, ρ_k, ρ_e_thin, wScale, hρe0, hρe32, U_tube, φ_tube,
      hbds, hUt_open, hUt_sub, hφ_cd, hφ_bij, hφ_inj, hOuter, hInner, hTube_sub, hTube_pw,
      hStart_disj, hEnd_disj_other, -, hEnd_disj, hStart_near, hEnd_near, hEnd_far⟩ :=
    p1bStep3_uniDrv_patch_build_matched_necks F_patch hF_inj hF_bij
      hOF_open hCore_sub_OF (hWh_K.mono_left hOF_sub_W) hAext_cl hAext_disj
      C_fam own x_s u_s r_0 hr0_pos hx_in hx_disj hus_open hus_inj hHit_s hTr_s
      Set.finite_empty (empty_subset _) (fun _ h => h)
      (fun i x hx => Or.inl (hC_core_hits i x hx)) hC_far_disj
      D_e hDe_inj hDe_pw u_e hue_open hue_inj (fun _ h => h) (fun k₁ k₂ hEq => hue_notUs k₂ ⟨k₁, hEq⟩)
      hDe_hit hDe_uniq hDe_tr
  let K_ann : Set Euc4 := {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
    ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
  let tubeImg (k : Fin m) : Set M := φ_tube k '' (tubeNeck4D 1 1 (wScale k) '' K_ann)
  have h0_le : |(0 : ℝ)| ≤ gropeShiftBound (a + 1) := by
    rw [abs_zero]; unfold gropeShiftBound; positivity
  let b_e_th (k : Fin m) : FramedDiskBoundary M K :=
    (b_e k).subDisc ((h0_le.trans (gropeShiftBound_le_200 (a + 1))).trans (by norm_num)) (hρe0 k) (hρe32 k)
  let D_e_th (k : Fin m) : SmoothCap4D (b_e_th k) :=
    (D_e k).subCap ((h0_le.trans (gropeShiftBound_le_200 (a + 1))).trans (by norm_num)) (hρe0 k) (hρe32 k)
  let T_e_th_sub (k : Fin m) := SmoothModelGrope4D.subGrope (T_e k) h0_le (hρe0 k) (hρe32 k)
  let T_e_th (k : Fin m) : SmoothModelGrope4D (b_e_th k) (a + 1) := (T_e_th_sub k).1
  have hDeth_ext (k : Fin m) (w : Euc4) : (D_e_th k).disc.extMap w =
      (D_e k).disc.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod w).1, ρ_e_thin k • (euc4ToEuc2Prod w).2)) := by
    change (D_e k).disc.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod w).1,
      WithLp.toLp 2 ![ρ_e_thin k * (euc4ToEuc2Prod w).2 0, Real.sin 0 + ρ_e_thin k * (euc4ToEuc2Prod w).2 1])) = _
    congr 1; rw [Real.sin_zero, zero_add]
    apply congrArg euc2ProdToEuc4; refine Prod.ext rfl ?_
    ext i; fin_cases i <;> simp
  have hDeth_sub_De (k : Fin m) : Set.range (D_e_th k).disc.framing ⊆ Set.range (D_e k).disc.framing :=
    (D_e k).subCap_range_subset _ _ _
  have hDeth_sub (k : Fin m) : Set.range (D_e_th k).disc.framing ⊆ Set.range D_ext.disc.framing :=
    (hDeth_sub_De k).trans (hDe_sub k)
  have hTeth_sub_Te (k : Fin m) : SmoothModelGrope4D.bodyCarrier (T_e_th k) ⊆ SmoothModelGrope4D.bodyCarrier (T_e k) :=
    (T_e_th_sub k).2.1
  have hTeth_sub (k : Fin m) : SmoothModelGrope4D.bodyCarrier (T_e_th k) ⊆ SmoothModelGrope4D.bodyCarrier T_ext :=
    (hTeth_sub_Te k).trans (hTe_sub k)
  have hTeth_caps (k : Fin m) : SmoothModelGrope4D.capsCarrier (T_e_th k) ⊆ SmoothModelGrope4D.capsCarrier T_ext :=
    (T_e_th_sub k).2.2.1.trans (hTe_caps k)
  have hTeth_open (k : Fin m) : SmoothModelGrope4D.openCapsCarrier (T_e_th k) ⊆ SmoothModelGrope4D.openCapsCarrier T_ext :=
    (T_e_th_sub k).2.2.2.1.trans (hTe_open k)
  have hDeth_inj (k : Fin m) : Set.InjOn (D_e_th k).disc.framing Set.univ := fun p₁ _ p₂ _ hEq => by
    rw [← (D_e_th k).disc.extMap_eq p₁, ← (D_e_th k).disc.extMap_eq p₂, hDeth_ext k, hDeth_ext k] at hEq
    let mkQ : StandardHandle → StandardHandle := fun s =>
      (s.1, ⟨ρ_e_thin k • s.2.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hρe0 k)]
        nlinarith only [hρe0 k, hρe32 k, norm_nonneg s.2.1, mem_closedBall_zero_iff.mp s.2.2])⟩)
    have hm (s : StandardHandle) :
        euc2ProdToEuc4 ((euc4ToEuc2Prod (handleToEuc4 s)).1, ρ_e_thin k • (euc4ToEuc2Prod (handleToEuc4 s)).2) =
        handleToEuc4 (mkQ s) := by rw [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
    rw [hm p₁, hm p₂, (D_e k).disc.extMap_eq, (D_e k).disc.extMap_eq] at hEq
    have hqEq := hDe_inj k (mem_univ _) (mem_univ _) hEq
    have h1 : p₁.1 = p₂.1 := by simpa [mkQ] using congrArg Prod.fst hqEq
    have h2 : ρ_e_thin k • p₁.2.1 = ρ_e_thin k • p₂.2.1 :=
      congrArg (fun x : StandardHandle => (x.2 : Euc2)) hqEq
    exact Prod.ext h1 (Subtype.ext (smul_right_injective Euc2 (hρe0 k).ne' h2))
  have htube_cl (k : Fin m) : IsClosed (tubeImg k) := by
    have hTneck_cpt : IsCompact (tubeNeck4D 1 1 (wScale k) '' K_ann) :=
      step1_isCompact_K_ann.image_of_continuousOn
        ((tubeNeck4D_contDiffOn 1 1 (wScale k)).continuousOn.mono fun z hz => by
          change (euc4ToEuc2Prod z).1 ≠ 0; intro h0
          have := hz.1; rw [h0, norm_zero] at this; norm_num at this)
    exact (hTneck_cpt.image_of_continuousOn ((hφ_cd k).continuousOn.mono (hUt_sub k))).isClosed
  let Seam (k : Fin m) : Set M := Set.range (b_e_th k).map
  have hSeam_sub_De (k : Fin m) : Seam k ⊆ Set.range (D_e k).disc.framing :=
    Subset.trans (fun _ ⟨pa, hpa⟩ => hpa ▸ ⟨pa.1, (D_e_th k).disc.agrees_boundary pa⟩) (hDeth_sub_De k)
  let Z_allTubes : Set M := ⋃ k' : Fin m, tubeImg k'
  have hZallTubes_cl : IsClosed Z_allTubes := isClosed_iUnion_of_finite htube_cl
  let Z_othCopy (k : Fin m) : Set M :=
    ⋃ k' : Fin m, if k' = k then ∅ else Set.range (D_e k').disc.framing ∪ SmoothModelGrope4D.bodyCarrier (T_e k')
  have hZothCopy_cl (k : Fin m) : IsClosed (Z_othCopy k) := by
    refine isClosed_iUnion_of_finite fun k' => ?_
    split_ifs
    · exact isClosed_empty
    · exact (isCompact_range (D_e k').disc.framing.continuous).isClosed.union
        (SmoothModelGrope4D.isCompact_bodyCarrier (T_e k')).isClosed
  let Z_glob : Set M := Z_core ∪ Z_forb ∪ Z_capsA ∪ Z_allC ∪ Z_otherF ∪ Z_otherExt ∪ Z_allTubes
  have hZglob_cl : IsClosed Z_glob :=
    ((((((hZcore_cl.union hZforb_cl).union hZcapsA_cl).union hZallC_cl).union hZotherF_cl).union hZotherExt_cl).union hZallTubes_cl)
  let U_merid (k : Fin m) : Set M := V_ext_h \ (Z_glob ∪ Z_othCopy k)
  have hSeam_sub_U (k : Fin m) : Seam k ⊆ U_merid k := by
    rintro _ ⟨pa, rfl⟩
    have hp_eq : (b_e_th k).map pa = (D_e_th k).disc.framing pa.1 := ((D_e_th k).disc.agrees_boundary pa).symm
    have hInDe : (D_e_th k).disc.framing pa.1 ∈ Set.range (D_e k).disc.framing := hDeth_sub_De k ⟨pa.1, rfl⟩
    have hInD : (D_e_th k).disc.framing pa.1 ∈ Set.range D_ext.disc.framing := hDeth_sub k ⟨pa.1, rfl⟩
    have h1 : ‖(pa.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp pa.2
    rw [hp_eq]; refine ⟨hD_sub_Vext hInD, ?_⟩
    rintro (((((((hC | hZ) | hCA) | hAllC) | hOF') | hOExt) | hTb) | hOth)
    · exact hEnd_far k pa.1 (by linarith only [h1, (hbds k).2.2.2.2.1]) (hD_inter_Zcore ⟨hInD, hC⟩)
    · exact Set.disjoint_left.mp hD_disj_bad hInD (Or.inl hZ)
    · exact Set.disjoint_left.mp hD_disj_bad hInD (Or.inr hCA)
    · exact Set.disjoint_left.mp hD_disj_allC hInD hAllC
    · exact Set.disjoint_left.mp hD_disj_otherF hInD hOF'
    · exact Set.disjoint_left.mp hD_disj_otherExt hInD hOExt
    · rcases mem_iUnion.mp hTb with ⟨k', hk'⟩
      by_cases hkk : k' = k
      · subst hkk
        exact Set.disjoint_left.mp (hEnd_disj k') hk' ⟨pa.1, Or.inr (by linarith only [h1, (hbds k').2.2.2.2.1]), rfl⟩
      · exact Set.disjoint_left.mp (hEnd_disj_other k' k hkk) hk' ⟨pa.1, rfl⟩
    · rcases mem_iUnion.mp hOth with ⟨k', hk'⟩
      split_ifs at hk' with hkk
      · exact hk'
      · rcases hk' with hDk' | hTk'
        · exact Set.disjoint_left.mp (hDe_pw (Ne.symm hkk)) hInDe hDk'
        · exact Set.disjoint_left.mp (hTe_disj_otherDe k' k hkk) hTk' hInDe
  obtain ⟨V_merid, hVm_open, hVm_seam, hVm_sub, hVm_pw⟩ :=
    step1_locallyFinite_disjoint_open_nbhds Seam U_merid
      (fun k => isCompact_range (b_e_th k).isEmbedding.continuous)
      (fun k => hVext_open.sdiff (hZglob_cl.union (hZothCopy_cl k)))
      hSeam_sub_U
      (fun k₁ k₂ hne => (hDe_pw hne).mono (hSeam_sub_De k₁) (hSeam_sub_De k₂))
      (locallyFinite_of_finite _)
  have hTgt_ex : ∀ k : Fin m, Nonempty (Step1TgtGropeData (D_e_th k) (T_e_th k)
      (b_q k) (sgnV1 k) (r_k k) (ρ_k k) W_h (V_merid k)
      (Z_core ∪ Z_forb) Z_capsA Z_allC Z_otherF Z_otherExt (tubeImg k)) := fun k => by
    have hUniq_th (u : ClosedD2) (hu : (D_e_th k).disc.core u ∈ Set.range F_patch.core) :
        u = ⟨0, mem_closedBall_self zero_le_one⟩ := by
      have hEq : (D_e_th k).disc.core u = (D_e k).disc.core u := by
        change (D_e_th k).disc.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩) =
          (D_e k).disc.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩)
        rw [← (D_e_th k).disc.extMap_eq, hDeth_ext k, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, smul_zero]
        exact (D_e k).disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)
      rw [hEq] at hu; exact hDe_uniq k u hu
    obtain ⟨D_cl, hDcl_sub, hDcl_inj, hDcl_near, hDcl_pt, hDcl_clear⟩ :=
      step1_thin_meridAnnulus_clear_core (D_e_th k) (hbds k).1 (hbds k).2.2.2.1 (hbds k).2.2.2.2.1
        (hbds k).2.2.2.2.2.1 (hbds k).2.2.2.2.2.2.1 (Set.range F_patch.core)
        (isCompact_range F_patch.core.continuous).isClosed hUniq_th
        (fun u v hlo hhi hv hC => (hEnd_near k u v hlo hhi hv).2 (Or.inl hC)) (hEnd_far k)
    have hDcl_sub_Dext : Set.range D_cl.disc.framing ⊆ Set.range D_ext.disc.framing :=
      hDcl_sub.trans (hDeth_sub k)
    have hTeth_inter_Dcl : SmoothModelGrope4D.bodyCarrier (T_e_th k) ∩ Set.range D_cl.disc.framing =
        Set.range (b_e_th k).map := by
      apply Subset.antisymm
      · intro y ⟨hyT, hyD⟩
        have hy0 : y ∈ SmoothModelGrope4D.bodyCarrier (T_e k) ∩ Set.range (D_e k).disc.framing :=
          ⟨hTeth_sub_Te k hyT, hDeth_sub_De k (hDcl_sub hyD)⟩
        rw [hTe_inter_De k] at hy0
        have hy1 : y ∈ SmoothModelGrope4D.bodyCarrier (T_e_th k) ∩ Set.range (b_e k).map := ⟨hyT, hy0⟩
        rwa [(T_e_th_sub k).2.2.2.2] at hy1
      · rintro _ ⟨pa, rfl⟩
        exact ⟨SmoothModelGrope4D.bdry_subset_bodyCarrier (T_e_th k) ⟨pa, rfl⟩,
          ⟨pa.1, D_cl.disc.agrees_boundary pa⟩⟩
    have hTeth_open_disj_Dcl : Disjoint (SmoothModelGrope4D.openCapsCarrier (T_e_th k))
        (Set.range D_cl.disc.framing) :=
      (hD_disj_bad.mono_right subset_union_right).symm.mono
        ((hTeth_open k).trans hT_open_sub_capsA) hDcl_sub_Dext
    let V_amb : Set M := V_merid k \ (D_cl.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ r_k k})
    have hVamb_open : IsOpen V_amb :=
      (hVm_open k).sdiff ((isClosed_le (continuous_subtype_val.comp continuous_fst).norm continuous_const).isCompact.image
        D_cl.disc.framing.continuous).isClosed
    have hVamb_seam : Set.range (b_e_th k).map ⊆ V_amb := by
      rintro _ ⟨pa, rfl⟩
      refine ⟨hVm_seam k ⟨pa, rfl⟩, ?_⟩
      rintro ⟨q, hq_le, hqEq⟩
      rw [← D_cl.disc.agrees_boundary pa] at hqEq
      have hpq := hDcl_inj (hDeth_inj k) (mem_univ _) (mem_univ _) hqEq
      have hq_le' : ‖(q.1 : Euc2)‖ ≤ r_k k := hq_le
      rw [hpq] at hq_le'
      have h1 : ‖(pa.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp pa.2
      linarith only [h1, hq_le', (hbds k).2.2.2.1, (hbds k).2.2.2.2.1]
    obtain ⟨b_tgt, G_tgt, hbtgt_eq, hGtgt_body, hGtgt_inter_r, hGtgt_caps, hGtgt_open⟩ :=
      step1_meridAnnulus_glue_grope D_cl (hDcl_inj (hDeth_inj k)) (T_e_th k)
        hTeth_inter_Dcl hTeth_open_disj_Dcl
        (b_q k) (sgnV1 k) (hbds k).1 (by linarith only [(hbds k).2.2.2.1, (hbds k).1])
        (hbds k).2.2.2.2.1 (hbds k).2.2.2.2.2.1 (hbds k).2.2.2.2.2.2.1
        V_amb hVamb_open hVamb_seam
        (hWh_K.mono_left ((sdiff_subset.trans (hVm_sub k)).trans (sdiff_subset.trans hVext_sub_W)))
        (Set.disjoint_left.mpr fun y hyV hyO =>
          (hVm_sub k hyV.1).2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
            (hT_open_sub_capsA (hTeth_open k hyO)))))))))
        disjoint_sdiff_left
    refine ⟨{
      b_tgt := b_tgt, G_tgt := G_tgt
      hbdy := fun p => by
        rw [hbtgt_eq p]; apply hDcl_near
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hbds k).1, tgReflX2D_norm,
          mem_sphere_zero_iff_norm.mp p.2, mul_one]
        linarith only [(hbds k).1]
      hsub_pieces := fun y hy => by
        rcases hGtgt_body hy with (⟨p, -, rfl⟩ | hT) | hV
        · exact Or.inl (Or.inl (hDcl_sub ⟨p, rfl⟩))
        · exact Or.inl (Or.inr hT)
        · exact Or.inr hV.1
      hsub_W := fun y hy => by
        rcases hGtgt_body hy with (⟨p, hp, rfl⟩ | hT) | hV
        · have hInD : D_cl.disc.framing p ∈ Set.range D_ext.disc.framing := hDcl_sub_Dext ⟨p, rfl⟩
          refine ⟨hD_sub_W hInD, ?_⟩
          rintro (hC | hZ)
          · exact Set.disjoint_left.mp hDcl_clear ⟨p, hp, rfl⟩ (hD_inter_Zcore ⟨hInD, hC⟩)
          · exact Set.disjoint_left.mp hD_disj_bad hInD (Or.inl hZ)
        · exact ⟨hT_sub_W (hTeth_sub k hT), fun hBad => Set.disjoint_left.mp hT_disj_bad (hTeth_sub k hT) hBad⟩
        · have hv := hVm_sub k hV.1
          exact ⟨hVext_sub_W hv.1, fun hBad => hv.2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hBad))))))⟩
      hcapsA_out := fun y hy => by
        rcases hGtgt_body hy with (⟨p, -, rfl⟩ | hT) | hV
        · exact Or.inr fun hCA => Set.disjoint_left.mp hD_disj_bad (hDcl_sub_Dext ⟨p, rfl⟩) (Or.inr hCA)
        · exact Or.inl hT
        · exact Or.inr fun hCA => (hVm_sub k hV.1).2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hCA))))))
      hcaps := hGtgt_caps
      hopenCaps := hGtgt_open
      hinter_tube := by
        apply Subset.antisymm
        · intro y ⟨hyG, hyTb⟩
          rcases hGtgt_body hyG with (⟨p, hp, rfl⟩ | hT) | hV
          · obtain ⟨w, hw_le, hpEq⟩ := hDcl_pt p
            let q : StandardHandle := (p.1, w)
            by_cases hEqr : ‖(p.1 : Euc2)‖ = r_k k
            · have hy_in : D_cl.disc.framing p ∈
                  SmoothModelGrope4D.bodyCarrier G_tgt ∩ (D_cl.disc.framing '' {s : StandardHandle | ‖(s.1 : Euc2)‖ ≤ r_k k}) :=
                ⟨hyG, ⟨p, hEqr.le, rfl⟩⟩
              rwa [hGtgt_inter_r] at hy_in
            · have hq_mem : (r_k k < ‖(q.1 : Euc2)‖ ∧ ‖(q.1 : Euc2)‖ ≤ r_mid_e k ∧ ‖(q.2 : Euc2)‖ ≤ ρ_k k) ∨
                  r_mid_e k ≤ ‖(q.1 : Euc2)‖ := by
                rcases hp with ⟨hlo, hhi, hv⟩ | hfar
                · exact Or.inl ⟨lt_of_le_of_ne hlo (Ne.symm hEqr), hhi, hw_le.trans hv⟩
                · exact Or.inr hfar
              rw [hpEq] at hyTb
              exact False.elim (Set.disjoint_left.mp (hEnd_disj k) hyTb ⟨q, hq_mem, rfl⟩)
          · exact False.elim ((hTube_sub k hyTb).2 (Or.inl (Or.inr (Or.inr (hTeth_sub k hT)))))
          · exact False.elim ((hVm_sub k hV.1).2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨k, hyTb⟩))))
        · rintro _ ⟨pa, rfl⟩
          refine ⟨SmoothModelGrope4D.bdry_subset_bodyCarrier G_tgt ⟨pa, rfl⟩, ?_⟩
          let q_flip : attachingRegion := ⟨(pa.1.1, ⟨flipV2 pa.1.2.1, mem_closedBall_zero_iff.mpr (by
            have hsq : ‖flipV2 pa.1.2.1‖ ^ 2 = ‖pa.1.2.1‖ ^ 2 := by
              rw [euc2_norm_sq_expand, euc2_norm_sq_expand]; simp [flipV2]
            nlinarith [norm_nonneg (flipV2 pa.1.2.1), norm_nonneg pa.1.2.1, mem_closedBall_zero_iff.mp pa.1.2.2])⟩), pa.2⟩
          have hbf : b_tgt.flipV.map q_flip = b_tgt.map pa := by
            change b_tgt.map _ = b_tgt.map pa
            congr 1; apply Subtype.ext
            exact Prod.ext rfl (Subtype.ext (by ext i; fin_cases i <;> simp [flipVAttachingCoord, q_flip, flipV2]))
          let z_in : Euc4 := euc2ProdToEuc4 ((1 / 2 : ℝ) • q_flip.1.1.1, q_flip.1.2.1)
          have hzin_1 : ‖(euc4ToEuc2Prod z_in).1‖ = 1 / 2 := by
            simp [z_in, norm_smul, mem_sphere_zero_iff_norm.mp q_flip.2]
          have hzin_2 : ‖(euc4ToEuc2Prod z_in).2‖ ≤ 1 := by
            simp [z_in, mem_closedBall_zero_iff.mp q_flip.1.2.2]
          have hEq_tb : φ_tube k (tubeNeck4D 1 1 (wScale k) z_in) = b_tgt.map pa := by
            rw [hInner k z_in hzin_1 hzin_2]
            rw [← hbf, hbtgt_eq q_flip, hDcl_near _ _ (by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hbds k).1, tgReflX2D_norm,
                mem_sphere_zero_iff_norm.mp q_flip.2, mul_one]; linarith only [(hbds k).1])]
            congr 1; apply congrArg euc2ProdToEuc4
            simp only [z_in, euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul]; norm_num
          exact ⟨tubeNeck4D 1 1 (wScale k) z_in, ⟨z_in, ⟨hzin_1.ge, by linarith, hzin_2⟩, rfl⟩, hEq_tb⟩
      hdisj_allC := Set.disjoint_left.mpr fun y hyG hC => by
        rcases hGtgt_body hyG with (⟨p, -, rfl⟩ | hT) | hV
        · exact Set.disjoint_left.mp hD_disj_allC (hDcl_sub_Dext ⟨p, rfl⟩) hC
        · exact Set.disjoint_left.mp hT_disj_allC (hTeth_sub k hT) hC
        · exact (hVm_sub k hV.1).2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hC)))))
      hdisj_otherSB := Set.disjoint_left.mpr fun y hyG hF' => by
        rcases hGtgt_body hyG with (⟨p, -, rfl⟩ | hT) | hV
        · exact Set.disjoint_left.mp hD_disj_otherF (hDcl_sub_Dext ⟨p, rfl⟩) hF'
        · exact Set.disjoint_left.mp hT_disj_otherF (hTeth_sub k hT) hF'
        · exact (hVm_sub k hV.1).2 (Or.inl (Or.inl (Or.inl (Or.inr hF'))))
      hdisj_otherExt := Set.disjoint_left.mpr fun y hyG hE => by
        rcases hGtgt_body hyG with (⟨p, -, rfl⟩ | hT) | hV
        · exact Set.disjoint_left.mp hD_disj_otherExt (hDcl_sub_Dext ⟨p, rfl⟩) hE
        · exact Set.disjoint_left.mp hT_disj_otherExt (hTeth_sub k hT) hE
        · exact (hVm_sub k hV.1).2 (Or.inl (Or.inl (Or.inr hE))) }⟩
  obtain ⟨Tgt⟩ : Nonempty (∀ k : Fin m, Step1TgtGropeData (D_e_th k) (T_e_th k)
      (b_q k) (sgnV1 k) (r_k k) (ρ_k k) W_h (V_merid k)
      (Z_core ∪ Z_forb) Z_capsA Z_allC Z_otherF Z_otherExt (tubeImg k)) :=
    ⟨fun k => Classical.choice (hTgt_ex k)⟩
  refine ⟨{
    r_k := r_k, ρ_k := ρ_k, wScale := wScale, U_tube := U_tube, φ_tube := φ_tube
    b_tgt := fun k => (Tgt k).b_tgt, G_tgt := fun k => (Tgt k).G_tgt
    hrk0 := fun k => (hbds k).1
    hrk_lt := fun k => by linarith only [(hbds k).2.1, (hbds k).2.2.1]
    hρk0 := fun k => (hbds k).2.2.2.2.2.1
    hρk1 := fun k => (hbds k).2.2.2.2.2.2.1
    hw0 := fun k => (hbds k).2.2.2.2.2.2.2.1
    hwMax := fun k => (hbds k).2.2.2.2.2.2.2.2
    hUt_open := hUt_open, hUt_sub := hUt_sub, hφ_cd := hφ_cd, hφ_bij := hφ_bij, hφ_inj := hφ_inj
    hOuter := hOuter
    hInner := fun k p => by
      have h1 : ‖(euc4ToEuc2Prod (euc2ProdToEuc4 ((1 / 2 : ℝ) • p.1.1.1, p.1.2.1))).1‖ = 1 / 2 := by
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
          mem_sphere_zero_iff_norm.mp p.2, mul_one]
      have h2 : ‖(euc4ToEuc2Prod (euc2ProdToEuc4 ((1 / 2 : ℝ) • p.1.1.1, p.1.2.1))).2‖ ≤ 1 := by
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_closedBall_zero_iff.mp p.1.2.2
      rw [hInner k _ h1 h2, (Tgt k).hbdy p]
      congr 1; apply congrArg euc2ProdToEuc4
      simp only [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul]; norm_num
    hTube_sub := fun k y hy => by
      have h := hTube_sub k hy
      refine ⟨h.1, ?_⟩
      rintro (((hC | hZ) | hCA) | hB)
      · exact h.2 (Or.inl (Or.inl hC))
      · exact h.2 (Or.inl (Or.inr (Or.inl (Or.inl hZ))))
      · exact h.2 (Or.inl (Or.inr (Or.inl (Or.inr hCA))))
      · exact h.2 (Or.inr hB)
    hTube_pw := hTube_pw
    hStart_disj := hStart_disj
    hStart_near := fun k u v hlo hhi hv hC => (hStart_near k u v hlo hhi hv).2 (Or.inl hC)
    hGtgt_sub_W := fun k => (Tgt k).hsub_W
    hGtgt_pieces := fun k y hy => by
      rcases (Tgt k).hsub_pieces hy with (hD | hT) | hV
      · exact Or.inl (Or.inl (hDeth_sub k hD))
      · exact Or.inl (Or.inr (hTeth_sub k hT))
      · exact Or.inr (hVm_sub k hV).1
    hGtgt_capsA_out := fun k y hy => by
      rcases (Tgt k).hcapsA_out hy with hT | hN
      · exact Or.inl (hTeth_sub k hT)
      · exact Or.inr hN
    hGtgt_caps := fun k => (Tgt k).hcaps.subset.trans (hTeth_caps k)
    hGtgt_openCaps := fun k => (Tgt k).hopenCaps.subset.trans (hTeth_open k)
    hGtgt_pw := fun k₁ k₂ hne => Set.disjoint_left.mpr fun y hy₁ hy₂ => by
      rcases (Tgt k₁).hsub_pieces hy₁ with (hD₁ | hT₁) | hV₁ <;>
        rcases (Tgt k₂).hsub_pieces hy₂ with (hD₂ | hT₂) | hV₂
      · exact Set.disjoint_left.mp (hDe_pw hne) (hDeth_sub_De k₁ hD₁) (hDeth_sub_De k₂ hD₂)
      · exact Set.disjoint_left.mp (hTe_disj_otherDe k₂ k₁ (Ne.symm hne)) (hTeth_sub_Te k₂ hT₂) (hDeth_sub_De k₁ hD₁)
      · exact (hVm_sub k₂ hV₂).2 (Or.inr (mem_iUnion.mpr ⟨k₁, by simp only [hne, ↓reduceIte]; exact Or.inl (hDeth_sub_De k₁ hD₁)⟩))
      · exact Set.disjoint_left.mp (hTe_disj_otherDe k₁ k₂ hne) (hTeth_sub_Te k₁ hT₁) (hDeth_sub_De k₂ hD₂)
      · exact Set.disjoint_left.mp (hTe_pw hne) (hTeth_sub_Te k₁ hT₁) (hTeth_sub_Te k₂ hT₂)
      · exact (hVm_sub k₂ hV₂).2 (Or.inr (mem_iUnion.mpr ⟨k₁, by simp only [hne, ↓reduceIte]; exact Or.inr (hTeth_sub_Te k₁ hT₁)⟩))
      · exact (hVm_sub k₁ hV₁).2 (Or.inr (mem_iUnion.mpr ⟨k₂, by simp only [Ne.symm hne, ↓reduceIte]; exact Or.inl (hDeth_sub_De k₂ hD₂)⟩))
      · exact (hVm_sub k₁ hV₁).2 (Or.inr (mem_iUnion.mpr ⟨k₂, by simp only [Ne.symm hne, ↓reduceIte]; exact Or.inr (hTeth_sub_Te k₂ hT₂)⟩))
      · exact Set.disjoint_left.mp (hVm_pw hne) hV₁ hV₂
    hGtgt_inter_tube := fun k => (Tgt k).hinter_tube
    hGtgt_disj_other_tube := fun k₁ k₂ hne => Set.disjoint_left.mpr fun y hyG hyTb => by
      rcases (Tgt k₁).hsub_pieces hyG with (hD | hT) | hV
      · exact Set.disjoint_left.mp (hEnd_disj_other k₂ k₁ (Ne.symm hne)) hyTb hD
      · exact (hTube_sub k₂ hyTb).2 (Or.inl (Or.inr (Or.inr (hTeth_sub k₁ hT))))
      · exact (hVm_sub k₁ hV).2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨k₂, hyTb⟩)))
    hGtgt_disj_allC := fun k => (Tgt k).hdisj_allC
    hGtgt_disj_otherF := fun k => (Tgt k).hdisj_otherSB
    hGtgt_disj_otherExt := fun k => (Tgt k).hdisj_otherExt }⟩

end SinglePatchNecksAndGropes

#print axioms p1bStep3_uniDrv_grope_restore_exactCollar_subDisc
#print axioms p1bStep3_uniDrv_patch_parallelCopies
#print axioms p1bStep3_uniDrv_patch_singleHandle_necks_and_gropes

end Poincare4DModern.Core
