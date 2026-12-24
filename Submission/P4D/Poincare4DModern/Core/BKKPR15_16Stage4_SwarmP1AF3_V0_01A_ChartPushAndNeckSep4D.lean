import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AExtra_05C_Sub3Reduction4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusRound2Prod_01B_ExactCoreUpdate_V5
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusV5Geom_02B_ManifoldPushOut4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Stage-4 `Sub3.1` Helper Module A: First-Factor Chart Push-Off & Exact Neck/Slab Separation
(`BKKPR15_16Stage4_SwarmP1AF3_V0_01A_ChartPushAndNeckSep4D`)

Provides the clean, modular analytic engine for the unconditional BKKPR Prop. 16.2 Fig. 16.13
second transverse sphere factory (`SwarmP1AF3_V0_01_SecondSphereFactory4D`):

1. **Compactly supported `C^∞` first-factor radial contraction (`v0Scale1`, `v0ChartPush`)**:
   - `v0Scale1 δ (z₁, z₂) = ((1 - δ * χ(‖z‖²)) • z₁, z₂)` on `Euc4`, leaving `z₂` identically fixed,
     acting as `((1 - δ) • z₁, z₂)` on `‖z‖ ≤ 2` and as `id` on `‖z‖ ≥ 3`.
   - `exists_v0Scale1_diffeo_thresh`: upgrades `v0Scale1 δ` to a global `SmoothEucDiffeo 4` for
     `0 ≤ δ ≤ δ₀` via `banachContractionDiffeoEuc`.
   - `v0ChartPush_diffeo`: lifts `v0Scale1 δ` through any `SmoothChart4D` (`4 * C.scale < C.radius`)
     to a global `SmoothDiffeo4D M` fixing `M \ C.scaledEmbed '' closedBall 0 3` and preserving
     `C.imgBall`.
   - `v0ChartPush_continuousOn_Icc` & `v0ChartPush_compact_avoids_closed`: joint continuity on
     `Set.Icc 0 1 ×ˢ Set.univ` and uniform closed-obstacle clearance for small `δ > 0`.
2. **Exact algebraic separation of `v0ModelNeckAndSlab` under `v0Scale1 δ` (`0 < δ < 1`)**:
   - `v0ModelNeckAndSlab_norm_bounds`: every `z ∈ v0ModelNeckAndSlab` satisfies
     `63 / 64 ≤ ‖euc4FstCLM z‖` and `63 / 128 ≤ ‖euc4SndCLM z‖`.
   - `v0Scale1_neckAndSlab_disjoint_self`: `Disjoint (v0Scale1 δ '' v0ModelNeckAndSlab) v0ModelNeckAndSlab`
     for every `0 < δ < 1`.
3. **Inner-collar radial `‖z₂‖ < 63/128` estimate & two-step slab-preserving thinning**:
   - `exists_capB_innerCollar_sndNorm_lt`: for any `M_B` matching `C.scaledEmbed ∘ swarmModelMeridianB`
     on `{1/2 ≤ ‖p.1‖}`, gives uniform `r₀ ∈ (0, 1/4)` so `{1/2 - r₀ ≤ ‖u‖ < 1/2}` on the `w 1 = 0`
     slab lies in `C.scaledEmbed '' ball 0 2` with `‖z₂‖ < 63 / 128`.
   - `exists_capB_twoStep_slabThin`: two-step outer-half-collar-preserving thinning clearing all
     closed external obstacles `Z_ext` on the full `w 1 = 0` slab and clearing `Z_ns` on
     `{‖u‖ ≤ 1/2 - r₀}` while preserving `‖z₂‖ < 63 / 128` on `{1/2 - r₀ ≤ ‖u‖ < 1/2}`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators Classical

/-! ## Section 1: Compactly Supported `C^∞` First-Factor Contraction in `Euc4` & `SmoothChart4D` -/

section V0FirstFactorScaleDiffeo

def v0BumpSq (s : ℝ) : ℝ :=
  1 - Real.smoothTransition ((s - 4) / 5)

lemma contDiff_v0BumpSq : ContDiff ℝ ∞ v0BumpSq :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const 5))

lemma v0BumpSq_eq_one {s : ℝ} (hs : s ≤ 4) : v0BumpSq s = 1 := by
  unfold v0BumpSq
  rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; ring

lemma v0BumpSq_eq_zero {s : ℝ} (hs : 9 ≤ s) : v0BumpSq s = 0 := by
  unfold v0BumpSq
  rw [Real.smoothTransition.one_of_one_le (by linarith)]; ring

lemma v0BumpSq_bounds (s : ℝ) : 0 ≤ v0BumpSq s ∧ v0BumpSq s ≤ 1 := by
  unfold v0BumpSq
  constructor <;> linarith [Real.smoothTransition.nonneg ((s - 4) / 5),
    Real.smoothTransition.le_one ((s - 4) / 5)]

def v0Pert (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 ((-(v0BumpSq (‖z‖ ^ 2))) • euc4FstCLM z, 0)

def v0Scale1 (δ : ℝ) (z : Euc4) : Euc4 :=
  z + δ • v0Pert z

lemma contDiff_norm_sq_euc4 : ContDiff ℝ ∞ (fun z : Euc4 => ‖z‖ ^ 2) := by
  have heq : (fun z : Euc4 => ‖z‖ ^ 2) = fun z => ∑ i : Fin 4, (z i) ^ 2 := by
    funext z; rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  rw [heq]
  exact ContDiff.sum fun i _ => ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).pow 2

lemma contDiff_v0Pert : ContDiff ℝ ∞ v0Pert :=
  euc2ProdToEuc4CLM.contDiff.comp
    (((contDiff_v0BumpSq.comp contDiff_norm_sq_euc4).neg.smul euc4FstCLM.contDiff).prodMk contDiff_const)

lemma contDiff_v0Scale1_joint :
    ContDiff ℝ ∞ (fun p : ℝ × Euc4 => v0Scale1 p.1 p.2) :=
  contDiff_snd.add (contDiff_fst.smul (contDiff_v0Pert.comp contDiff_snd))

lemma contDiff_v0Scale1 (δ : ℝ) : ContDiff ℝ ∞ (v0Scale1 δ) :=
  contDiff_id.add (contDiff_v0Pert.const_smul δ)

lemma v0Scale1_zero (z : Euc4) : v0Scale1 0 z = z := by
  simp [v0Scale1]

lemma v0Scale1_fst (δ : ℝ) (z : Euc4) :
    euc4FstCLM (v0Scale1 δ z) = (1 - δ * v0BumpSq (‖z‖ ^ 2)) • euc4FstCLM z := by
  unfold v0Scale1 v0Pert
  rw [map_add, map_smul]
  have h1 : euc4FstCLM (euc2ProdToEuc4 ((-(v0BumpSq (‖z‖ ^ 2))) • euc4FstCLM z, 0)) =
      (-(v0BumpSq (‖z‖ ^ 2))) • euc4FstCLM z := by
    change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  rw [h1, smul_smul, sub_smul, one_smul]; abel_nf; simp [mul_neg, neg_smul]

lemma v0Scale1_snd (δ : ℝ) (z : Euc4) :
    euc4SndCLM (v0Scale1 δ z) = euc4SndCLM z := by
  unfold v0Scale1 v0Pert
  rw [map_add, map_smul]
  have h2 : euc4SndCLM (euc2ProdToEuc4 ((-(v0BumpSq (‖z‖ ^ 2))) • euc4FstCLM z, 0)) = 0 := by
    change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  rw [h2, smul_zero, add_zero]

lemma v0Scale1_fst_of_le2 (δ : ℝ) {z : Euc4} (hz : ‖z‖ ≤ 2) :
    euc4FstCLM (v0Scale1 δ z) = (1 - δ) • euc4FstCLM z := by
  rw [v0Scale1_fst, v0BumpSq_eq_one (by nlinarith [norm_nonneg z]), mul_one]

lemma v0Pert_eq_zero_of_ge3 {z : Euc4} (hz : 3 ≤ ‖z‖) : v0Pert z = 0 := by
  unfold v0Pert
  rw [v0BumpSq_eq_zero (by nlinarith [norm_nonneg z]), neg_zero, zero_smul]
  exact map_zero euc2ProdToEuc4CLM

lemma v0Scale1_eq_self_of_ge3 (δ : ℝ) {z : Euc4} (hz : 3 ≤ ‖z‖) :
    v0Scale1 δ z = z := by
  rw [v0Scale1, v0Pert_eq_zero_of_ge3 hz, smul_zero, add_zero]

lemma v0_euc4_norm_sq_split (z : Euc4) :
    ‖z‖ ^ 2 = ‖euc4FstCLM z‖ ^ 2 + ‖euc4SndCLM z‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]
  ring

lemma v0Scale1_norm_le {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (z : Euc4) :
    ‖v0Scale1 δ z‖ ≤ ‖z‖ := by
  have hb := v0BumpSq_bounds (‖z‖ ^ 2)
  have hc0 : 0 ≤ 1 - δ * v0BumpSq (‖z‖ ^ 2) := by nlinarith
  have hc1 : 1 - δ * v0BumpSq (‖z‖ ^ 2) ≤ 1 := by nlinarith
  have hsq : ‖v0Scale1 δ z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [v0_euc4_norm_sq_split (v0Scale1 δ z), v0_euc4_norm_sq_split z,
      v0Scale1_fst, v0Scale1_snd, norm_smul, Real.norm_of_nonneg hc0, mul_pow]
    have hc_sq : (1 - δ * v0BumpSq (‖z‖ ^ 2)) ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg ‖euc4FstCLM z‖]
  nlinarith [norm_nonneg (v0Scale1 δ z), norm_nonneg z]

/-- Uniform threshold `δ₀ ∈ (0, 1/64]` below which `v0Scale1 δ` is a global `SmoothEucDiffeo 4`
via `banachContractionDiffeoEuc`. -/
theorem exists_v0Scale1_diffeo_thresh :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 / 64 ∧
      ∀ δ : ℝ, 0 ≤ δ → δ ≤ δ₀ →
        ∃ ψ : SmoothEucDiffeo 4, ∀ z : Euc4, ψ.toEquiv z = v0Scale1 δ z := by
  have hcont : Continuous (fun z : Euc4 => ‖fderiv ℝ v0Pert z‖) :=
    (contDiff_v0Pert.continuous_fderiv (by simp)).norm
  obtain ⟨zmax, -, hzmax⟩ :=
    (isCompact_closedBall (0 : Euc4) 3).exists_isMaxOn
      (nonempty_closedBall.mpr (by norm_num)) hcont.continuousOn
  let L : ℝ := max 1 ‖fderiv ℝ v0Pert zmax‖
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hbound : ∀ z : Euc4, ‖fderiv ℝ v0Pert z‖ ≤ L := fun z => by
    by_cases hz : ‖z‖ ≤ 3
    · exact (hzmax (mem_closedBall_zero_iff.mpr hz)).trans (le_max_right _ _)
    · have hev : v0Pert =ᶠ[𝓝 z] fun _ => (0 : Euc4) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (not_le.mp hz)]
          with w hw
        exact v0Pert_eq_zero_of_ge3 hw.le
      rw [hev.fderiv_eq, fderiv_fun_const]; simp [hL_pos.le]
  refine ⟨min (1 / 64) (1 / (2 * L)), lt_min (by norm_num) (by positivity), min_le_left _ _,
    fun δ hδ0 hδle => ?_⟩
  have hδL : δ * L ≤ 1 / 2 := by
    have h1 : δ ≤ 1 / (2 * L) := hδle.trans (min_le_right _ _)
    have h2 : 0 < 2 * L := by positivity
    have h3 := (le_div_iff₀ h2).mp h1
    linarith
  have hpert_bd (z : Euc4) : ‖fderiv ℝ (fun w => δ • v0Pert w) z‖ ≤ 1 / 2 := by
    have hd2 : DifferentiableAt ℝ v0Pert z := (contDiff_v0Pert.differentiable (by simp)) z
    rw [fderiv_fun_const_smul hd2, norm_smul, Real.norm_of_nonneg hδ0]
    exact (mul_le_mul_of_nonneg_left (hbound z) hδ0).trans hδL
  let ψ : SmoothEucDiffeo 4 :=
    banachContractionDiffeoEuc (fun w => δ • v0Pert w) (contDiff_v0Pert.const_smul δ) hpert_bd
  refine ⟨ψ, fun z => ?_⟩
  rfl

variable {M : Type} [MetricSpace M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {K : Set M}

def v0ChartUnscale (C : SmoothChart4D M K) (x : M) : Euc4 :=
  C.scale⁻¹ • (C.e x - C.center)

lemma v0ChartUnscale_scaledEmbed (C : SmoothChart4D M K) {R : ℝ}
    (hR : R * C.scale ≤ C.radius) {z : Euc4} (hz : z ∈ Metric.closedBall (0 : Euc4) R) :
    v0ChartUnscale C (C.scaledEmbed z) = z := by
  have hmem : C.scaledAffine z ∈ Metric.closedBall C.center C.radius := by
    rw [Metric.mem_closedBall, SmoothChart4D.scaledAffine, dist_eq_norm, add_sub_cancel_left,
      norm_smul, Real.norm_of_nonneg C.scale_pos.le]
    have hz' : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp hz
    nlinarith [C.scale_pos]
  unfold v0ChartUnscale SmoothChart4D.scaledEmbed
  rw [C.e.right_inv (C.closedBall_subset_target hmem), SmoothChart4D.scaledAffine,
    add_sub_cancel_left, smul_smul, inv_mul_cancel₀ C.scale_pos.ne', one_smul]

lemma v0Chart_scaledEmbed_unscale (C : SmoothChart4D M K) {x : M}
    (hx : x ∈ C.imgOpenBall) :
    C.scaledEmbed (v0ChartUnscale C x) = x := by
  rcases hx with ⟨y, hy, rfl⟩
  have hyt : y ∈ C.e.target := C.closedBall_subset_target (Metric.ball_subset_closedBall hy)
  unfold SmoothChart4D.scaledEmbed SmoothChart4D.scaledAffine v0ChartUnscale
  rw [C.e.right_inv hyt, smul_smul, mul_inv_cancel₀ C.scale_pos.ne', one_smul, add_sub_cancel]

lemma v0Chart_isOpen_scaledEmbed_ball (C : SmoothChart4D M K) {R : ℝ}
    (_hR : 0 < R) (hRR : R * C.scale ≤ C.radius) :
    IsOpen (C.scaledEmbed '' Metric.ball (0 : Euc4) R) := by
  have heq : C.scaledEmbed '' Metric.ball (0 : Euc4) R =
      C.e.source ∩ C.e ⁻¹' Metric.ball C.center (R * C.scale) := by
    ext x; constructor
    · rintro ⟨z, hz, rfl⟩
      have hz' : ‖z‖ < R := mem_ball_zero_iff.mp hz
      have hy : C.scaledAffine z ∈ Metric.ball C.center (R * C.scale) := by
        rw [Metric.mem_ball, SmoothChart4D.scaledAffine, dist_eq_norm, add_sub_cancel_left,
          norm_smul, Real.norm_of_nonneg C.scale_pos.le]
        nlinarith [C.scale_pos]
      have hyt := C.closedBall_subset_target
        (Metric.ball_subset_closedBall (Metric.ball_subset_ball hRR hy))
      exact ⟨C.e.map_target hyt, by simpa [SmoothChart4D.scaledEmbed, C.e.right_inv hyt] using hy⟩
    · rintro ⟨hxs, hxb⟩
      refine ⟨v0ChartUnscale C x, ?_, ?_⟩
      · rw [mem_ball_zero_iff, v0ChartUnscale, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr C.scale_pos.le)]
        change C.e x ∈ Metric.ball C.center (R * C.scale) at hxb
        rw [Metric.mem_ball, dist_eq_norm] at hxb
        have hmul := mul_lt_mul_of_pos_left hxb (inv_pos.mpr C.scale_pos)
        have hRmul : C.scale⁻¹ * (R * C.scale) = R := by
          rw [mul_comm R C.scale, ← mul_assoc, inv_mul_cancel₀ C.scale_pos.ne', one_mul]
        linarith
      · unfold SmoothChart4D.scaledEmbed SmoothChart4D.scaledAffine v0ChartUnscale
        rw [smul_smul, mul_inv_cancel₀ C.scale_pos.ne', one_smul, add_sub_cancel, C.e.left_inv hxs]
  rw [heq]
  exact C.e.continuousOn_toFun.isOpen_inter_preimage C.e.open_source Metric.isOpen_ball

def v0ChartPush (C : SmoothChart4D M K) (δ : ℝ) (x : M) : M :=
  if x ∈ C.imgOpenBall then C.scaledEmbed (v0Scale1 δ (v0ChartUnscale C x)) else x

lemma v0ChartPush_zero (C : SmoothChart4D M K) (x : M) :
    v0ChartPush C 0 x = x := by
  unfold v0ChartPush
  split_ifs with hx
  · rw [v0Scale1_zero, v0Chart_scaledEmbed_unscale C hx]
  · rfl

lemma v0ChartPush_scaledEmbed (C : SmoothChart4D M K) (hR : 4 * C.scale < C.radius)
    (δ : ℝ) {z : Euc4} (hz : z ∈ Metric.closedBall (0 : Euc4) 4) :
    v0ChartPush C δ (C.scaledEmbed z) = C.scaledEmbed (v0Scale1 δ z) := by
  have hx : C.scaledEmbed z ∈ C.imgOpenBall := by
    refine ⟨C.scaledAffine z, ?_, rfl⟩
    rw [Metric.mem_ball, SmoothChart4D.scaledAffine, dist_eq_norm, add_sub_cancel_left,
      norm_smul, Real.norm_of_nonneg C.scale_pos.le]
    nlinarith [mem_closedBall_zero_iff.mp hz, C.scale_pos]
  simp only [v0ChartPush, hx, ↓reduceIte, v0ChartUnscale_scaledEmbed C hR.le hz]

lemma v0ChartPush_eq_self_outside (C : SmoothChart4D M K) (_hR : 4 * C.scale < C.radius)
    (δ : ℝ) {x : M} (hx : x ∉ C.scaledEmbed '' Metric.closedBall (0 : Euc4) 3) :
    v0ChartPush C δ x = x := by
  unfold v0ChartPush
  split_ifs with hmem
  · have hge : 3 ≤ ‖v0ChartUnscale C x‖ := by
      by_contra hlt
      exact hx ⟨v0ChartUnscale C x, mem_closedBall_zero_iff.mpr (not_le.mp hlt).le,
        v0Chart_scaledEmbed_unscale C hmem⟩
    rw [v0Scale1_eq_self_of_ge3 δ hge, v0Chart_scaledEmbed_unscale C hmem]
  · rfl

lemma v0ChartPush_maps_imgBall (C : SmoothChart4D M K) (hR : 4 * C.scale < C.radius)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {x : M} (hx : x ∈ C.imgBall) :
    v0ChartPush C δ x ∈ C.imgBall := by
  by_cases h3 : x ∈ C.scaledEmbed '' Metric.closedBall (0 : Euc4) 3
  · rcases h3 with ⟨z, hz, rfl⟩
    have hz4 : z ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.closedBall_subset_closedBall (by norm_num) hz
    rw [v0ChartPush_scaledEmbed C hR δ hz4]
    have hzn : v0Scale1 δ z ∈ Metric.closedBall (0 : Euc4) 4 := by
      rw [mem_closedBall_zero_iff]
      exact (v0Scale1_norm_le hδ0 hδ1 z).trans (mem_closedBall_zero_iff.mp hz4)
    exact C.scaledEmbed_subset_imgBall hR.le ⟨_, hzn, rfl⟩
  · rwa [v0ChartPush_eq_self_outside C hR δ h3]

/-- Lift `v0Scale1 δ` through `C : SmoothChart4D M K` to a global `SmoothDiffeo4D M` agreeing
pointwise with `v0ChartPush C δ`. -/
theorem v0ChartPush_diffeo (C : SmoothChart4D M K) (hR : 4 * C.scale < C.radius)
    {δ : ℝ} (ψ : SmoothEucDiffeo 4) (hψ : ∀ z : Euc4, ψ.toEquiv z = v0Scale1 δ z) :
    ∃ Ψ : SmoothDiffeo4D M, ∀ x : M, Ψ x = v0ChartPush C δ x := by
  let ch := OpenChart4D_A4.ofSmoothChart4D C hR
  have hΦ_inj : Set.InjOn C.scaledEmbed (Metric.ball (0 : Euc4) 4) :=
    (C.scaledEmbed_injOn hR.le).mono Metric.ball_subset_closedBall
  have hBK : Metric.ball (0 : Euc4) (7 / 2) ⊆ Metric.closedBall (0 : Euc4) (7 / 2) :=
    Metric.ball_subset_closedBall
  have hKU : Metric.closedBall (0 : Euc4) (7 / 2) ⊆ Metric.ball (0 : Euc4) 4 :=
    Metric.closedBall_subset_ball (by norm_num)
  have hψ_id : ∀ z : Euc4, z ∉ Metric.ball (0 : Euc4) (7 / 2) → ψ.toEquiv z = z := fun z hz => by
    rw [hψ z]
    have hge : (7 / 2 : ℝ) ≤ ‖z‖ := le_of_not_gt (by simpa [mem_ball_zero_iff] using hz)
    exact v0Scale1_eq_self_of_ge3 δ (by linarith)
  obtain ⟨Ψ, hΨ_K, hΨ_out, -⟩ :=
    SwarmV5.exists_smoothDiffeo4D_of_compact_supported (Φ := C.scaledEmbed)
      Metric.isOpen_ball Metric.isOpen_ball
      (isCompact_closedBall (0 : Euc4) (7 / 2)) hBK hKU ch.smooth_on ch.regular hΦ_inj ψ hψ_id
  refine ⟨Ψ, fun x => ?_⟩
  by_cases hx : x ∈ C.scaledEmbed '' Metric.ball (0 : Euc4) (7 / 2)
  · rcases hx with ⟨z, hz, rfl⟩
    have hzK : z ∈ Metric.closedBall (0 : Euc4) (7 / 2) := hBK hz
    have hz4 : z ∈ Metric.closedBall (0 : Euc4) 4 := Metric.ball_subset_closedBall (hKU hzK)
    rw [hΨ_K z hzK, hψ z, v0ChartPush_scaledEmbed C hR δ hz4]
  · have hx3 : x ∉ C.scaledEmbed '' Metric.closedBall (0 : Euc4) 3 := fun h3 =>
      hx (Set.image_mono (Metric.closedBall_subset_ball (by norm_num : (3 : ℝ) < 7 / 2)) h3)
    rw [hΨ_out x hx, v0ChartPush_eq_self_outside C hR δ hx3]

/-- Joint continuity of `(δ, x) ↦ v0ChartPush C δ x` on `[0, 1] × M`. -/
lemma v0ChartPush_continuousOn_Icc (C : SmoothChart4D M K) (hR : 4 * C.scale < C.radius) :
    ContinuousOn (fun p : ℝ × M => v0ChartPush C p.1 p.2) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) := by
  intro ⟨δ, x⟩ ⟨hδ, _⟩
  have hK3_cl : IsClosed (C.scaledEmbed '' Metric.closedBall (0 : Euc4) 3) :=
    ((isCompact_closedBall (0 : Euc4) 3).image_of_continuousOn
      (C.scaledEmbed_continuousOn (by nlinarith [C.scale_pos] : 3 * C.scale ≤ C.radius))).isClosed
  by_cases hx : x ∈ C.scaledEmbed '' Metric.ball (0 : Euc4) 4
  · have hU_open : IsOpen (C.scaledEmbed '' Metric.ball (0 : Euc4) 4) :=
      v0Chart_isOpen_scaledEmbed_ball C (by norm_num) hR.le
    have hU_sub : C.scaledEmbed '' Metric.ball (0 : Euc4) 4 ⊆ C.imgOpenBall := by
      rintro _ ⟨z, hz, rfl⟩
      refine ⟨C.scaledAffine z, ?_, rfl⟩
      rw [Metric.mem_ball, SmoothChart4D.scaledAffine, dist_eq_norm, add_sub_cancel_left,
        norm_smul, Real.norm_of_nonneg C.scale_pos.le]
      nlinarith [mem_ball_zero_iff.mp hz, C.scale_pos]
    have hUn_cont : ContinuousAt (v0ChartUnscale C) x := by
      have hxs : x ∈ C.e.source := by
        rcases hU_sub hx with ⟨y, hy, rfl⟩
        exact C.e.map_target (C.closedBall_subset_target (Metric.ball_subset_closedBall hy))
      have he_at : ContinuousAt C.e x :=
        C.e.continuousOn_toFun.continuousAt (C.e.open_source.mem_nhds hxs)
      exact (he_at.sub continuousAt_const).const_smul C.scale⁻¹
    have hz_mem : v0ChartUnscale C x ∈ Metric.ball (0 : Euc4) 4 := by
      rcases hx with ⟨z, hz, rfl⟩
      rwa [v0ChartUnscale_scaledEmbed C hR.le (Metric.ball_subset_closedBall hz)]
    have hz_scaled_mem : v0Scale1 δ (v0ChartUnscale C x) ∈ Metric.ball (0 : Euc4) 4 := by
      rw [mem_ball_zero_iff]
      exact (v0Scale1_norm_le hδ.1 hδ.2 _).trans_lt (mem_ball_zero_iff.mp hz_mem)
    have h1 : ContinuousAt (fun p : ℝ × M => v0Scale1 p.1 (v0ChartUnscale C p.2)) (δ, x) := by
      have hUn2 : ContinuousAt (fun p : ℝ × M => v0ChartUnscale C p.2) (δ, x) :=
        ContinuousAt.comp (g := v0ChartUnscale C) (f := Prod.snd) hUn_cont continuousAt_snd
      have harg : ContinuousAt (fun p : ℝ × M => (p.1, v0ChartUnscale C p.2)) (δ, x) :=
        continuousAt_fst.prodMk hUn2
      exact ContinuousAt.comp (g := fun q : ℝ × Euc4 => v0Scale1 q.1 q.2)
        (f := fun p : ℝ × M => (p.1, v0ChartUnscale C p.2))
        (contDiff_v0Scale1_joint.continuous.continuousAt (x := (δ, v0ChartUnscale C x))) harg
    have hse_at : ContinuousAt C.scaledEmbed (v0Scale1 δ (v0ChartUnscale C x)) :=
      (C.scaledEmbed_continuousOn hR.le).continuousAt
        (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hz_scaled_mem) Metric.ball_subset_closedBall)
    have hF_cont : ContinuousAt (fun p : ℝ × M =>
        C.scaledEmbed (v0Scale1 p.1 (v0ChartUnscale C p.2))) (δ, x) :=
      ContinuousAt.comp (g := C.scaledEmbed)
        (f := fun p : ℝ × M => v0Scale1 p.1 (v0ChartUnscale C p.2)) hse_at h1
    have hPush_at : ContinuousAt (fun p : ℝ × M => v0ChartPush C p.1 p.2) (δ, x) := by
      refine hF_cont.congr ?_
      filter_upwards [(isOpen_univ.prod hU_open).mem_nhds ⟨trivial, hx⟩] with p hp
      simp only [v0ChartPush, hU_sub hp.2, ↓reduceIte]
    exact hPush_at.continuousWithinAt
  · have hPush_at : ContinuousAt (fun p : ℝ × M => v0ChartPush C p.1 p.2) (δ, x) := by
      refine continuousAt_snd.congr ?_
      have hnx : x ∉ C.scaledEmbed '' Metric.closedBall (0 : Euc4) 3 := fun h3 =>
        hx ((Set.image_mono (Metric.closedBall_subset_ball (by norm_num : (3 : ℝ) < 4))) h3)
      filter_upwards [(isOpen_univ.prod hK3_cl.isOpen_compl).mem_nhds ⟨trivial, hnx⟩] with p hp
      exact (v0ChartPush_eq_self_outside C hR p.1 hp.2).symm
    exact hPush_at.continuousWithinAt

/-- Compact closed-obstacle clearance under `v0ChartPush C δ`: if compact `A` avoids closed `Z` at
`δ = 0`, then `v0ChartPush C δ '' A` avoids `Z` for all `δ ∈ [0, δ₁]`. -/
lemma v0ChartPush_compact_avoids_closed (C : SmoothChart4D M K) (hR : 4 * C.scale < C.radius)
    {A Z : Set M} (hA_cpt : IsCompact A) (hZ_cl : IsClosed Z) (hDisj : Disjoint A Z) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ ≤ 1 ∧
      ∀ δ : ℝ, 0 ≤ δ → δ ≤ δ₁ → Disjoint (v0ChartPush C δ '' A) Z := by
  let S : Set (ℝ × M) := {p ∈ Set.Icc (0 : ℝ) 1 ×ˢ A | v0ChartPush C p.1 p.2 ∈ Z}
  have hS_cpt : IsCompact S := by
    have hProd_cpt : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ A) := isCompact_Icc.prod hA_cpt
    have hcont : ContinuousOn (fun p : ℝ × M => v0ChartPush C p.1 p.2) (Set.Icc (0 : ℝ) 1 ×ˢ A) :=
      (v0ChartPush_continuousOn_Icc C hR).mono (Set.prod_mono Subset.rfl (subset_univ _))
    exact hProd_cpt.of_isClosed_subset
      (hcont.preimage_isClosed_of_isClosed (isClosed_Icc.prod hA_cpt.isClosed) hZ_cl)
      (fun _ hp => hp.1)
  by_cases hne : S.Nonempty
  · obtain ⟨pmin, hpmin, hmin⟩ := hS_cpt.exists_isMinOn hne continuous_fst.continuousOn
    have hp_pos : 0 < pmin.1 := by
      refine lt_of_le_of_ne hpmin.1.1.1 fun h0 => ?_
      have hZ : pmin.2 ∈ Z := by
        have := hpmin.2; rw [← h0, v0ChartPush_zero] at this; exact this
      exact Set.disjoint_left.mp hDisj hpmin.1.2 hZ
    refine ⟨min 1 (pmin.1 / 2), lt_min zero_lt_one (half_pos hp_pos), min_le_left _ _,
      fun δ hδ0 hδle => ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨a, haA, rfl⟩ hZ
    have hmem : (δ, a) ∈ S := ⟨⟨⟨hδ0, hδle.trans (min_le_left _ _)⟩, haA⟩, hZ⟩
    have hle := hmin hmem
    have hlt : δ < pmin.1 := lt_of_le_of_lt (hδle.trans (min_le_right _ _)) (by linarith)
    exact not_lt_of_ge hle hlt
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨1, zero_lt_one, le_rfl, fun δ hδ0 hδ1 => ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨a, haA, rfl⟩ hZ
    have hmem : (δ, a) ∈ S := ⟨⟨⟨hδ0, hδ1⟩, haA⟩, hZ⟩
    rw [hne] at hmem; exact hmem

end V0FirstFactorScaleDiffeo

/-! ## Section 2: Exact Algebraic Separation of `v0ModelNeckAndSlab` under `v0Scale1 δ` -/

section V0ExactNeckSlabSeparation

def v0ModelExactNeck : Set Euc4 :=
  (fun u : SphereS2 => swarmBlendNeckShifted (1 / 16) (u.1, 0)) '' swarmContractionNeck

def v0ModelOuterSlab : Set Euc4 :=
  swarmModelMeridianB.framing ''
    {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0}

def v0ModelNeckAndSlab : Set Euc4 :=
  v0ModelExactNeck ∪ v0ModelOuterSlab

lemma v0ModelExactNeck_fst_snd {u : SphereS2} (hu : u ∈ swarmContractionNeck) :
    let s := u.1 2
    let r2 := 1 - swarmBeta s * (1 - swarmG s)
    euc4FstCLM (swarmBlendNeckShifted (1 / 16) (u.1, 0)) =
      swarmR1 s • rotAngle2D (swarmShiftAngle (swarmThetaPreLong s)) torusBaseE0 ∧
    ‖euc4FstCLM (swarmBlendNeckShifted (1 / 16) (u.1, 0))‖ = swarmR1 s ∧
    ‖euc4SndCLM (swarmBlendNeckShifted (1 / 16) (u.1, 0))‖ = r2 ∧
    63 / 64 ≤ r2 ∧ r2 ≤ 1 ∧
    swarmBlendNeckShifted (1 / 16) (u.1, 0) ∈ Metric.ball (0 : Euc4) 2 := by
  intro s r2
  have hs_le : |s| ≤ 1 / 2 := hu
  have hs_sq : s ^ 2 ≤ 1 / 4 := by rw [← sq_abs]; nlinarith [abs_nonneg s]
  have hu_sq : u.1 0 ^ 2 + u.1 1 ^ 2 + s ^ 2 = 1 := by
    have h := mem_sphere_zero_iff_norm.mp u.2
    have hn : ‖u.1‖ ^ 2 = 1 := by rw [h, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hn
    simpa [s, Real.norm_eq_abs, sq_abs] using hn
  have hxy_sq : ‖swarmXY u.1‖ ^ 2 = 1 - s ^ 2 := by rw [norm_swarmXY_sq]; linarith
  have hxy_ge : (3 / 4 : ℝ) ≤ ‖swarmXY u.1‖ := by nlinarith [norm_nonneg (swarmXY u.1)]
  have hxy_pos : 0 < ‖swarmXY u.1‖ := by linarith
  have hxy_eq : ‖swarmXY u.1‖ = Real.sqrt (1 - s ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg (swarmXY u.1)), hxy_sq]
  have hg_eq : (63 / 64 : ℝ) * (2 / Real.sqrt 3) * ‖swarmXY u.1‖ = swarmG s := by
    unfold swarmG; rw [hxy_eq]
  have hg_ge : 63 / 64 ≤ swarmG s := swarmG_ge_63_64_of_sq_le hs_sq
  have hg_le : swarmG s ≤ (63 / 64 : ℝ) * (2 / Real.sqrt 3) := by
    unfold swarmG
    have h1 : Real.sqrt (1 - s ^ 2) ≤ 1 :=
      (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg s] : 1 - s ^ 2 ≤ 1)).trans_eq Real.sqrt_one
    have h2 : (0 : ℝ) ≤ (63 / 64 : ℝ) * (2 / Real.sqrt 3) := by positivity
    nlinarith
  have hr2_bounds : 63 / 64 ≤ r2 ∧ r2 ≤ 1 := by
    dsimp only [r2]
    obtain ⟨hb0, hb1⟩ := swarmBeta_bounds s
    by_cases hgt : 235 / 1000 < s ^ 2
    · have hglt : swarmG s < 1 := swarmG_lt_one_of_sq_gt hgt (by linarith)
      constructor <;> nlinarith
    · rw [swarmBeta_eq_zero (not_lt.mp hgt)]; norm_num
  have hr1b := swarmR1_bounds s
  have hR1_pos : 0 < swarmR1 s +
      (1 - Real.cos ((1 / 16 : ℝ) * (swarmClamp2D 0) 1 / 8) -
        Real.sin ((1 / 16 : ℝ) * (swarmClamp2D 0) 1 / 8)) / 64 := by
    rw [swarmClamp2D_eq_self (by simp)]; simp; linarith [hr1b.1]
  have hR2_pos : 0 < (1 - swarmBeta s * (1 - (63 / 64 : ℝ) * (2 / Real.sqrt 3) * ‖swarmXY u.1‖)) *
      ((1 - (Real.cos ((1 / 16 : ℝ) * (swarmClamp2D 0) 1 / 8) -
        Real.sin ((1 / 16 : ℝ) * (swarmClamp2D 0) 1 / 8)) / 64) / (63 / 64)) -
      (1 / 16 : ℝ) / 8 * swarmMu s * (swarmClamp2D 0) 0 := by
    rw [swarmClamp2D_eq_self (by simp), hg_eq]
    simp only [PiLp.zero_apply, mul_zero, zero_div, Real.cos_zero, Real.sin_zero, sub_zero,
      show (1 - (1 : ℝ) / 64) / (63 / 64) = 1 by norm_num, mul_one]
    linarith [hr2_bounds.1]
  have hpsi := swarmBlendNeckShifted_eq_psi_raw (1 / 16) (u.1, 0) hxy_ge hR1_pos hR2_pos
  have hfst : euc4FstCLM (swarmBlendNeckShifted (1 / 16) (u.1, 0)) =
      swarmR1 s • rotAngle2D (swarmShiftAngle (swarmThetaPreLong s)) torusBaseE0 := by
    rw [hpsi]
    dsimp only [swarmPsiShift, swarmBlendNeckRaw, euc4FstCLM]
    rw [swarmChiXY_eq_one hxy_ge, swarmClamp2D_eq_self (by simp)]
    simp only [ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      euc4ToEuc2Prod_euc2ProdToEuc4, PiLp.zero_apply, mul_zero, zero_div, Real.cos_zero,
      Real.sin_zero, sub_zero, sub_self, add_zero, one_mul, add_sub_cancel]
    exact swarmAngleShift2D_smul_rotBase (by linarith [hr1b.1]) _
  have hfst_n : ‖euc4FstCLM (swarmBlendNeckShifted (1 / 16) (u.1, 0))‖ = swarmR1 s := by
    rw [hfst, norm_smul, Real.norm_of_nonneg (by linarith [hr1b.1]), norm_rotAngle2D,
      norm_torusBaseE0, mul_one]
  have hsnd : euc4SndCLM (swarmBlendNeckShifted (1 / 16) (u.1, 0)) =
      (r2 / ‖swarmXY u.1‖) • swarmAngleShift2D (swarmXY u.1) := by
    rw [hpsi]
    dsimp only [swarmPsiShift, swarmBlendNeckRaw, euc4SndCLM]
    rw [swarmChiXY_eq_one hxy_ge, swarmClamp2D_eq_self (by simp), hg_eq]
    simp only [ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      euc4ToEuc2Prod_euc2ProdToEuc4, PiLp.zero_apply, mul_zero, zero_div, Real.cos_zero,
      Real.sin_zero, sub_zero, show (1 - (1 : ℝ) / 64) / (63 / 64) = 1 by norm_num,
      one_mul, mul_one, add_sub_cancel]
    exact swarmAngleShift2D_smul_pos (div_pos (by linarith [hr2_bounds.1]) hxy_pos) _
  have hsnd_n : ‖euc4SndCLM (swarmBlendNeckShifted (1 / 16) (u.1, 0))‖ = r2 := by
    rw [hsnd, norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith [hr2_bounds.1]) hxy_pos.le),
      norm_swarmAngleShift2D, div_mul_cancel₀ _ hxy_pos.ne']
  have hball2 : swarmBlendNeckShifted (1 / 16) (u.1, 0) ∈ Metric.ball (0 : Euc4) 2 := by
    rw [mem_ball_zero_iff]
    have hsq : ‖swarmBlendNeckShifted (1 / 16) (u.1, 0)‖ ^ 2 < 4 := by
      rw [v0_euc4_norm_sq_split, hfst_n, hsnd_n]
      nlinarith [hr1b.1, hr1b.2, hr2_bounds.1, hr2_bounds.2]
    nlinarith [norm_nonneg (swarmBlendNeckShifted (1 / 16) (u.1, 0))]
  exact ⟨hfst, hfst_n, hsnd_n, hr2_bounds.1, hr2_bounds.2, hball2⟩

lemma v0ModelMeridianB_w1Zero_snd_norm (p : StandardHandle) (hw1 : (p.2 : Euc 2) 1 = 0) :
    ‖euc4SndCLM (swarmModelMeridianB.framing p)‖ = (63 / 64 : ℝ) * ‖(p.1 : Euc 2)‖ := by
  change ‖euc4SndCLM (swarmMeridianBExt (handleToEuc4 p))‖ = _
  unfold swarmMeridianBExt
  have hsnd : euc4SndCLM (euc2ProdToEuc4 ((1 - (Real.cos ((euc4SndCLM (handleToEuc4 p)) 1 / 8) +
      Real.sin ((euc4SndCLM (handleToEuc4 p)) 1 / 8)) / 64) •
      rotAngle2D (swarmShiftAngle ((euc4SndCLM (handleToEuc4 p)) 0 / 8)) torusBaseE0,
      (1 - (Real.cos ((euc4SndCLM (handleToEuc4 p)) 1 / 8) -
      Real.sin ((euc4SndCLM (handleToEuc4 p)) 1 / 8)) / 64) •
      swarmDiskShift2D (-euc4FstCLM (handleToEuc4 p)))) =
      (1 - (Real.cos ((p.2 : Euc 2) 1 / 8) - Real.sin ((p.2 : Euc 2) 1 / 8)) / 64) •
        swarmDiskShift2D (-(p.1 : Euc 2)) := by
    simp [handleToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
  rw [hsnd, hw1, zero_div, Real.cos_zero, Real.sin_zero, norm_smul, norm_swarmDiskShift2D,
    norm_neg, Real.norm_eq_abs]
  norm_num

lemma v0ModelNeckAndSlab_subset_ball2 :
    v0ModelNeckAndSlab ⊆ Metric.ball (0 : Euc4) 2 := by
  rintro _ (⟨u, hu, rfl⟩ | ⟨p, -, rfl⟩)
  · exact (v0ModelExactNeck_fst_snd hu).2.2.2.2.2
  · exact swarmModelMeridianB_framing_subset_ball2 ⟨p, rfl⟩

lemma v0ModelNeckAndSlab_norm_bounds {z : Euc4} (hz : z ∈ v0ModelNeckAndSlab) :
    63 / 64 ≤ ‖euc4FstCLM z‖ ∧ 63 / 128 ≤ ‖euc4SndCLM z‖ := by
  rcases hz with ⟨u, hu, rfl⟩ | ⟨p, ⟨hp1, hp2⟩, rfl⟩
  · obtain ⟨-, hfst_n, hsnd_n, hr2_ge, -, -⟩ := v0ModelExactNeck_fst_snd hu
    rw [hfst_n, hsnd_n]
    exact ⟨(swarmR1_bounds _).1, by linarith⟩
  · rw [SwarmV5.swarm_round2Prod_modelMeridianB_w1Zero_fst_norm p hp2,
      v0ModelMeridianB_w1Zero_snd_norm p hp2]
    exact ⟨le_rfl, by linarith⟩

private lemma v0Scale1_neck_disjoint_neck {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {u u' : SphereS2} (hu : u ∈ swarmContractionNeck) (hu' : u' ∈ swarmContractionNeck) :
    v0Scale1 δ (swarmBlendNeckShifted (1 / 16) (u.1, 0)) ≠
      swarmBlendNeckShifted (1 / 16) (u'.1, 0) := by
  intro hEq
  obtain ⟨hfst_u, _, _, _, _, hball2⟩ := v0ModelExactNeck_fst_snd hu
  obtain ⟨hfst_u', _, _, _, _, _⟩ := v0ModelExactNeck_fst_snd hu'
  have hz2 : ‖swarmBlendNeckShifted (1 / 16) (u.1, 0)‖ ≤ 2 :=
    (mem_ball_zero_iff.mp hball2).le
  have hfst_sc : euc4FstCLM (v0Scale1 δ (swarmBlendNeckShifted (1 / 16) (u.1, 0))) =
      (1 - δ) • euc4FstCLM (swarmBlendNeckShifted (1 / 16) (u.1, 0)) :=
    v0Scale1_fst_of_le2 δ hz2
  have h1d_pos : 0 < 1 - δ := by linarith
  have hfst_eq := congrArg euc4FstCLM hEq
  rw [hfst_sc, hfst_u, hfst_u', smul_smul] at hfst_eq
  have hr1_nn : 0 ≤ swarmR1 (u.1 2) := by linarith [(swarmR1_bounds (u.1 2)).1]
  have hr1'_pos : 0 < swarmR1 (u'.1 2) := by linarith [(swarmR1_bounds (u'.1 2)).1]
  have hnorm_eq : (1 - δ) * swarmR1 (u.1 2) = swarmR1 (u'.1 2) := by
    have h := congrArg norm hfst_eq
    rw [norm_smul, norm_smul, norm_rotAngle2D, norm_rotAngle2D, norm_torusBaseE0, mul_one,
      mul_one, Real.norm_of_nonneg (mul_nonneg h1d_pos.le hr1_nn),
      Real.norm_of_nonneg hr1'_pos.le] at h
    exact h
  have hrot_eq :
      rotAngle2D (swarmShiftAngle (swarmThetaPreLong (u.1 2))) torusBaseE0 =
      rotAngle2D (swarmShiftAngle (swarmThetaPreLong (u'.1 2))) torusBaseE0 := by
    rw [hnorm_eq] at hfst_eq
    have h := congrArg ((swarmR1 (u'.1 2))⁻¹ • ·) hfst_eq
    simpa [smul_smul, inv_mul_cancel₀ hr1'_pos.ne'] using h
  set α := swarmShiftAngle (swarmThetaPreLong (u.1 2))
  set β := swarmShiftAngle (swarmThetaPreLong (u'.1 2))
  have hcos_eq : Real.cos α = Real.cos β := by
    have h0 := congrArg (fun v : Euc 2 => v 0) hrot_eq
    simpa [rotAngle2D, torusBaseE0] using h0
  have hsin_eq : Real.sin α = Real.sin β := by
    have h1 := congrArg (fun v : Euc 2 => v 1) hrot_eq
    simpa [rotAngle2D, torusBaseE0] using h1
  have hsub_sin : Real.sin (α - β) = 0 := by
    rw [Real.sin_sub, hsin_eq, hcos_eq]; ring
  have hsub_cos : Real.cos (α - β) = 1 := by
    rw [Real.cos_sub, hcos_eq, hsin_eq]; linarith [Real.cos_sq_add_sin_sq β]
  have hdiff_lt : |α - β| < 2 * Real.pi := by
    have hlo_a : swarmShiftAngle (1 / 16 - 2 * Real.pi) ≤ α :=
      strictMono_swarmShiftAngle.monotone (swarmThetaPreLong_bounds (u.1 2)).1
    have hhi_a : α ≤ swarmShiftAngle (-(1 / 16)) :=
      strictMono_swarmShiftAngle.monotone (swarmThetaPreLong_bounds (u.1 2)).2
    have hlo_b : swarmShiftAngle (1 / 16 - 2 * Real.pi) ≤ β :=
      strictMono_swarmShiftAngle.monotone (swarmThetaPreLong_bounds (u'.1 2)).1
    have hhi_b : β ≤ swarmShiftAngle (-(1 / 16)) :=
      strictMono_swarmShiftAngle.monotone (swarmThetaPreLong_bounds (u'.1 2)).2
    have hper : swarmShiftAngle (1 / 16 - 2 * Real.pi) =
        swarmShiftAngle (1 / 16) - 2 * Real.pi := by
      have h := swarmShiftAngle_add_two_pi (1 / 16 - 2 * Real.pi)
      rw [sub_add_cancel] at h; linarith
    have hlt : swarmShiftAngle (-(1 / 16)) < swarmShiftAngle (1 / 16) :=
      strictMono_swarmShiftAngle (by norm_num)
    rw [abs_lt]; constructor <;> linarith
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsub_sin
  have hk_eq0 : k = 0 := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have hab : |(k : ℝ) * Real.pi| < 2 * Real.pi := by rwa [hk]
    rw [abs_mul, abs_of_pos hpi] at hab
    have hkl : |(k : ℝ)| < 2 := by nlinarith
    have hki : -2 < k ∧ k < 2 := by
      constructor
      · by_contra hle; push Not at hle
        have : (k : ℝ) ≤ -2 := by exact_mod_cast hle
        linarith [(abs_lt.mp hkl).1]
      · by_contra hge; push Not at hge
        have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hge
        linarith [(abs_lt.mp hkl).2]
    have hcases : k = -1 ∨ k = 0 ∨ k = 1 := by omega
    rcases hcases with rfl | rfl | rfl
    · rw [← hk] at hsub_cos; simp at hsub_cos; linarith
    · rfl
    · rw [← hk] at hsub_cos; simp at hsub_cos; linarith
  have hαβ : α = β := by
    have : α - β = 0 := by rw [← hk, hk_eq0]; simp
    linarith
  have hpre_eq : swarmThetaPreLong (u.1 2) = swarmThetaPreLong (u'.1 2) :=
    strictMono_swarmShiftAngle.injective hαβ
  have hanti : StrictAntiOn swarmThetaPreLong (Set.Icc (-(495 / 1000 : ℝ)) (495 / 1000)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      contDiff_swarmThetaPreLong.continuous.continuousOn fun t ht => ?_
    rw [interior_Icc] at ht
    exact deriv_swarmThetaPreLong_neg (abs_lt.mpr ht)
  have hcl_eq : ∀ s₁ s₂ : ℝ, swarmThetaPreLong s₁ = swarmThetaPreLong s₂ →
      swarmR1 s₁ = swarmR1 s₂ := fun s₁ s₂ hEq_th => by
    by_cases h1 : 495 / 1000 ≤ |s₁|
    · by_cases h2 : 495 / 1000 ≤ |s₂|
      · have hsq1 : (23 / 100 : ℝ) ≤ s₁ ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg s₁]
        have hsq2 : (23 / 100 : ℝ) ≤ s₂ ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg s₂]
        rw [swarmR1_eq_63_64 hsq1, swarmR1_eq_63_64 hsq2]
      · push Not at h2
        rcases le_abs.mp h1 with hp | hn
        · rw [swarmThetaPreLong_eq_pos (s := s₁) hp] at hEq_th
          have hlt := hanti ⟨(abs_lt.mp h2).1.le, (abs_lt.mp h2).2.le⟩
            ⟨by norm_num, by norm_num⟩ (abs_lt.mp h2).2
          rw [swarmThetaPreLong_eq_pos (s := (495 / 1000 : ℝ)) le_rfl] at hlt; linarith
        · rw [swarmThetaPreLong_eq_neg (s := s₁) (by linarith)] at hEq_th
          have hlt := hanti ⟨by norm_num, by norm_num⟩
            ⟨(abs_lt.mp h2).1.le, (abs_lt.mp h2).2.le⟩ (abs_lt.mp h2).1
          rw [swarmThetaPreLong_eq_neg (s := -(495 / 1000 : ℝ)) le_rfl] at hlt; linarith
    · push Not at h1
      by_cases h2 : 495 / 1000 ≤ |s₂|
      · rcases le_abs.mp h2 with hp | hn
        · rw [swarmThetaPreLong_eq_pos (s := s₂) hp] at hEq_th
          have hlt := hanti ⟨(abs_lt.mp h1).1.le, (abs_lt.mp h1).2.le⟩
            ⟨by norm_num, by norm_num⟩ (abs_lt.mp h1).2
          rw [swarmThetaPreLong_eq_pos (s := (495 / 1000 : ℝ)) le_rfl] at hlt; linarith
        · rw [swarmThetaPreLong_eq_neg (s := s₂) (by linarith)] at hEq_th
          have hlt := hanti ⟨by norm_num, by norm_num⟩
            ⟨(abs_lt.mp h1).1.le, (abs_lt.mp h1).2.le⟩ (abs_lt.mp h1).1
          rw [swarmThetaPreLong_eq_neg (s := -(495 / 1000 : ℝ)) le_rfl] at hlt; linarith
      · push Not at h2
        have hs_eq : s₁ = s₂ := hanti.injOn
          ⟨(abs_lt.mp h1).1.le, (abs_lt.mp h1).2.le⟩
          ⟨(abs_lt.mp h2).1.le, (abs_lt.mp h2).2.le⟩ hEq_th
        rw [hs_eq]
  have hr1_eq := hcl_eq (u.1 2) (u'.1 2) hpre_eq
  rw [← hr1_eq] at hnorm_eq
  nlinarith [(swarmR1_bounds (u.1 2)).1]

private lemma v0Scale1_neck_disjoint_slab {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {u : SphereS2} (hu : u ∈ swarmContractionNeck)
    {p' : StandardHandle} (hp'2 : (p'.2 : Euc 2) 1 = 0) :
    v0Scale1 δ (swarmBlendNeckShifted (1 / 16) (u.1, 0)) ≠
      swarmModelMeridianB.framing p' := by
  intro hEq
  obtain ⟨_, hfst_un, hsnd_un, hr2_ge, _, hball2⟩ := v0ModelExactNeck_fst_snd hu
  have hz2 : ‖swarmBlendNeckShifted (1 / 16) (u.1, 0)‖ ≤ 2 :=
    (mem_ball_zero_iff.mp hball2).le
  have h1d_pos : 0 < 1 - δ := by linarith
  have hfst_norm_sc : ‖euc4FstCLM (v0Scale1 δ (swarmBlendNeckShifted (1 / 16) (u.1, 0)))‖ =
      (1 - δ) * ‖euc4FstCLM (swarmBlendNeckShifted (1 / 16) (u.1, 0))‖ := by
    rw [v0Scale1_fst_of_le2 δ hz2, norm_smul, Real.norm_of_nonneg h1d_pos.le]
  have hsnd_eq : ‖euc4SndCLM (v0Scale1 δ (swarmBlendNeckShifted (1 / 16) (u.1, 0)))‖ =
      ‖euc4SndCLM (swarmModelMeridianB.framing p')‖ := congrArg (fun v => ‖euc4SndCLM v‖) hEq
  rw [v0Scale1_snd, hsnd_un, v0ModelMeridianB_w1Zero_snd_norm p' hp'2] at hsnd_eq
  have hp'1_le : ‖(p'.1 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p'.1.2
  have hr2_le : 1 - swarmBeta (u.1 2) * (1 - swarmG (u.1 2)) ≤ 63 / 64 := by
    rw [hsnd_eq]; exact mul_le_of_le_one_right (by norm_num) hp'1_le
  have hr2_eq : 1 - swarmBeta (u.1 2) * (1 - swarmG (u.1 2)) = 63 / 64 :=
    le_antisymm hr2_le hr2_ge
  have hs_sq_gt : 23 / 100 ≤ (u.1 2) ^ 2 := by
    by_contra hle; push Not at hle
    rw [swarmBeta_eq_zero (hle.le.trans (by norm_num : (23 / 100 : ℝ) ≤ 235 / 1000)),
      zero_mul, sub_zero] at hr2_eq
    norm_num at hr2_eq
  have hr1_63 : swarmR1 (u.1 2) = 63 / 64 := swarmR1_eq_63_64 hs_sq_gt
  have hfst_eq : ‖euc4FstCLM (v0Scale1 δ (swarmBlendNeckShifted (1 / 16) (u.1, 0)))‖ =
      ‖euc4FstCLM (swarmModelMeridianB.framing p')‖ := congrArg (fun v => ‖euc4FstCLM v‖) hEq
  rw [hfst_norm_sc, hfst_un, hr1_63,
    SwarmV5.swarm_round2Prod_modelMeridianB_w1Zero_fst_norm p' hp'2] at hfst_eq
  have hlt : (1 - δ) * (63 / 64 : ℝ) < 63 / 64 := by linarith only [hδ0]
  exact hlt.ne hfst_eq

/-- **Exact algebraic separation of `v0ModelNeckAndSlab` under `v0Scale1 δ`**:
for every `0 < δ < 1`, `v0Scale1 δ '' v0ModelNeckAndSlab` is strictly disjoint from
`v0ModelNeckAndSlab`! -/
theorem v0Scale1_neckAndSlab_disjoint_self {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Disjoint (v0Scale1 δ '' v0ModelNeckAndSlab) v0ModelNeckAndSlab := by
  rw [Set.disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ hw
  rcases hz with ⟨u, hu, rfl⟩ | ⟨p, ⟨_, hp2⟩, rfl⟩
  · rcases hw with ⟨u', hu', hEq'⟩ | ⟨p', ⟨_, hp'2⟩, hEq'⟩
    · exact v0Scale1_neck_disjoint_neck hδ0 hδ1 hu hu' hEq'.symm
    · exact v0Scale1_neck_disjoint_slab hδ0 hδ1 hu hp'2 hEq'.symm
  · have hz2 : ‖swarmModelMeridianB.framing p‖ ≤ 2 :=
      (mem_ball_zero_iff.mp (swarmModelMeridianB_framing_subset_ball2 ⟨p, rfl⟩)).le
    have h1d_pos : 0 < 1 - δ := by linarith
    have hfst_w : 63 / 64 ≤ ‖euc4FstCLM (v0Scale1 δ (swarmModelMeridianB.framing p))‖ :=
      (v0ModelNeckAndSlab_norm_bounds hw).1
    rw [v0Scale1_fst_of_le2 δ hz2, norm_smul, Real.norm_of_nonneg h1d_pos.le,
      SwarmV5.swarm_round2Prod_modelMeridianB_w1Zero_fst_norm p hp2] at hfst_w
    have hlt : (1 - δ) * (63 / 64 : ℝ) < 63 / 64 := by linarith only [hδ0]
    exact hlt.not_ge hfst_w

end V0ExactNeckSlabSeparation

/-! ## Section 3: Inner-Collar Radial `‖z₂‖ < 63/128` Estimate & Two-Step Slab Thinning -/

section V0InnerCollarAndTwoStepThin

variable {M : Type} [MetricSpace M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {K : Set M}

/-- For ANY `M_B : SmoothCap4D b` agreeing with `C.scaledEmbed ∘ swarmModelMeridianB` on
`{1/2 ≤ ‖p.1‖}`, there exists a uniform inner-collar width `r₀ ∈ (0, 1/4)` such that for ALL
`u : ClosedD2` with `1/2 - r₀ ≤ ‖u‖ < 1/2` and ALL `t ∈ [-1, 1]`:
`M_B.disc.framing (u, ![t, 0]) ∈ C.scaledEmbed '' Metric.ball (0 : Euc4) 2` AND
`‖euc4SndCLM (v0ChartUnscale C (M_B.disc.framing (u, ![t, 0])))‖ < 63 / 128`. -/
theorem exists_capB_innerCollar_sndNorm_lt
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothChart4D M K) (hR : 4 * C.scale < C.radius)
    (M_B : SmoothCap4D b)
    (hCollar : ∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      M_B.disc.framing p = C.scaledEmbed (swarmModelMeridianB.framing p)) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < 1 / 4 ∧
      ∀ (u : ClosedD2) (t : ℝ) (ht : |t| ≤ 1),
        1 / 2 - r₀ ≤ ‖(u : Euc 2)‖ → ‖(u : Euc 2)‖ < 1 / 2 →
        let wt : ClosedD2 := ⟨WithLp.toLp 2 ![t, 0], by
          rw [mem_closedBall_zero_iff]
          have hsq : ‖(WithLp.toLp 2 ![t, 0] : Euc 2)‖ ^ 2 = t ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
          nlinarith [sq_abs t, abs_nonneg t, norm_nonneg (WithLp.toLp 2 ![t, 0] : Euc 2)]⟩
        M_B.disc.framing (u, wt) ∈ C.scaledEmbed '' Metric.ball (0 : Euc4) 2 ∧
        ‖euc4SndCLM (v0ChartUnscale C (M_B.disc.framing (u, wt)))‖ < 63 / 128 := by
  let U2 : Set M := C.scaledEmbed '' Metric.ball (0 : Euc4) 2
  have hU2_open : IsOpen U2 :=
    v0Chart_isOpen_scaledEmbed_ball C (by norm_num) (by nlinarith [C.scale_pos])
  let hMap : (ℝ × Euc 2) × ℝ → M := fun q =>
    M_B.disc.extMap (euc2ProdToEuc4 (q.1.1 • q.1.2, WithLp.toLp 2 ![q.2, 0]))
  have hhMap_sm : ContMDiff (𝓘(ℝ, (ℝ × Euc 2) × ℝ)) (𝓘(ℝ, Euc4)) ∞ hMap := by
    have harg : ContDiff ℝ ∞ (fun q : (ℝ × Euc 2) × ℝ =>
        euc2ProdToEuc4 (q.1.1 • q.1.2, WithLp.toLp 2 ![q.2, 0])) := by
      refine euc2ProdToEuc4CLM.contDiff.comp
        (((contDiff_fst.comp contDiff_fst).smul (contDiff_snd.comp contDiff_fst)).prodMk ?_)
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
      fin_cases i
      · exact contDiff_snd
      · exact contDiff_const
    exact M_B.disc.contMDiff_extMap.comp harg.contMDiff
  have hhMap_eq_model : ∀ (r : ℝ) (v : Euc 2) (t : ℝ),
      1 / 2 ≤ r → r ≤ 1 → ‖v‖ = 1 → |t| ≤ 1 →
      hMap ((r, v), t) ∈ U2 ∧
      ‖euc4SndCLM (v0ChartUnscale C (hMap ((r, v), t)))‖ ^ 2 = (63 / 64 : ℝ) ^ 2 * r ^ 2 := by
    intro r v t hr1 hr2 hv ht
    have hrv_n : ‖r • v‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), hv, mul_one]
    let u_d : ClosedD2 := ⟨r • v, mem_closedBall_zero_iff.mpr (by linarith)⟩
    let wt : ClosedD2 := ⟨WithLp.toLp 2 ![t, 0], by
      rw [mem_closedBall_zero_iff]
      have hsq : ‖(WithLp.toLp 2 ![t, 0] : Euc 2)‖ ^ 2 = t ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      nlinarith [sq_abs t, abs_nonneg t, norm_nonneg (WithLp.toLp 2 ![t, 0] : Euc 2)]⟩
    have hEq : hMap ((r, v), t) = C.scaledEmbed (swarmModelMeridianB.framing (u_d, wt)) := by
      change M_B.disc.extMap (handleToEuc4 (u_d, wt)) = _
      rw [M_B.disc.extMap_eq, hCollar (u_d, wt) (by change 1 / 2 ≤ ‖r • v‖; linarith)]
    have hmb2 : swarmModelMeridianB.framing (u_d, wt) ∈ Metric.ball (0 : Euc4) 2 :=
      swarmModelMeridianB_framing_subset_ball2 ⟨(u_d, wt), rfl⟩
    refine ⟨by rw [hEq]; exact ⟨_, hmb2, rfl⟩, ?_⟩
    rw [hEq, v0ChartUnscale_scaledEmbed C (by nlinarith [C.scale_pos])
      (Metric.ball_subset_closedBall hmb2),
      v0ModelMeridianB_w1Zero_snd_norm (u_d, wt) (by simp [wt])]
    change ((63 / 64 : ℝ) * ‖r • v‖) ^ 2 = _
    rw [hrv_n]; ring
  let g : (ℝ × Euc 2) × ℝ → ℝ := fun q => ‖euc4SndCLM (v0ChartUnscale C (hMap q))‖ ^ 2
  let Ω : Set ((ℝ × Euc 2) × ℝ) := hMap ⁻¹' U2
  have hΩ_open : IsOpen Ω := hU2_open.preimage hhMap_sm.continuous
  have hg_cd : ContDiffOn ℝ ∞ g Ω := by
    intro q hq
    have hU2_src : U2 ⊆ C.e.source := by
      rintro _ ⟨z, hz, rfl⟩
      exact C.e.map_target (C.closedBall_subset_target (Metric.ball_subset_closedBall (by
        rw [Metric.mem_ball, SmoothChart4D.scaledAffine, dist_eq_norm, add_sub_cancel_left,
          norm_smul, Real.norm_of_nonneg C.scale_pos.le]
        nlinarith [mem_ball_zero_iff.mp hz, C.scale_pos])))
    have hUn_cd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (v0ChartUnscale C) (hMap q) := by
      have he := (contMDiffOn_of_mem_maximalAtlas C.e_mem_atlas).contMDiffAt
        (C.e.open_source.mem_nhds (hU2_src hq))
      exact (((contDiff_id.sub contDiff_const).const_smul C.scale⁻¹).contMDiff.contMDiffAt).comp _ he
    have hcomp : ContDiffAt ℝ ∞ (fun p => v0ChartUnscale C (hMap p)) q :=
      contMDiffAt_iff_contDiffAt.mp (hUn_cd.comp q (hhMap_sm q))
    have hsq : ContDiff ℝ ∞ (fun z : Euc4 => ‖euc4SndCLM z‖ ^ 2) := by
      have heq : (fun z : Euc4 => ‖euc4SndCLM z‖ ^ 2) = fun z =>
          (euc4SndCLM z 0) ^ 2 + (euc4SndCLM z 1) ^ 2 := by
        funext z; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [Real.norm_eq_abs, sq_abs]
      rw [heq]
      exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp euc4SndCLM.contDiff).pow 2).add
        (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp euc4SndCLM.contDiff).pow 2)
    exact (hsq.contDiffAt.comp q hcomp).contDiffWithinAt
  -- Directional derivative in `r`: `d(q) = fderiv ℝ g q ((1, 0), 0)`
  let dirR : (ℝ × Euc 2) × ℝ := ((1, 0), 0)
  let dg : (ℝ × Euc 2) × ℝ → ℝ := fun q => fderiv ℝ g q dirR
  have hdg_cont : ContinuousOn dg Ω :=
    ((hg_cd.continuousOn_fderiv_of_isOpen hΩ_open (by simp)).clm_apply continuousOn_const)
  have hdg_at_half : ∀ (v : Euc 2) (t : ℝ), ‖v‖ = 1 → |t| ≤ 1 →
      ((1 / 2 : ℝ), v) ∈ {p : ℝ × Euc 2 | ((p.1, p.2), t) ∈ Ω} ∧
      dg (((1 / 2 : ℝ), v), t) = (63 / 64 : ℝ) ^ 2 := by
    intro v t hv ht
    have hmem : (((1 / 2 : ℝ), v), t) ∈ Ω := (hhMap_eq_model (1 / 2) v t le_rfl (by norm_num) hv ht).1
    refine ⟨hmem, ?_⟩
    let γ : ℝ → (ℝ × Euc 2) × ℝ := fun r => ((r, v), t)
    have hγ_d : HasDerivAt γ dirR (1 / 2) := by
      have h1 : HasDerivAt (fun r : ℝ => (r, v)) (1, (0 : Euc 2)) (1 / 2) :=
        (hasDerivAt_id (1 / 2)).prodMk (hasDerivAt_const (1 / 2) v)
      exact h1.prodMk (hasDerivAt_const (1 / 2) t)
    have hgd : HasDerivAt (g ∘ γ) (dg (((1 / 2 : ℝ), v), t)) (1 / 2) :=
      ((hg_cd.contDiffAt (hΩ_open.mem_nhds hmem)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
        (1 / 2) hγ_d
    have hright : (g ∘ γ) =ᶠ[𝓝[>] (1 / 2 : ℝ)] fun r => (63 / 64 : ℝ) ^ 2 * r ^ 2 := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 / 2 : ℝ) < 1)] with r hr
      exact (hhMap_eq_model r v t hr.1.le hr.2.le hv ht).2
    have hd_model : HasDerivWithinAt (fun r : ℝ => (63 / 64 : ℝ) ^ 2 * r ^ 2)
        ((63 / 64 : ℝ) ^ 2) (Set.Ioi (1 / 2)) (1 / 2) := by
      have h1 : HasDerivAt (fun r : ℝ => (63 / 64 : ℝ) ^ 2 * r ^ 2)
          ((63 / 64 : ℝ) ^ 2 * ((2 : ℕ) * (1 / 2 : ℝ) ^ (2 - 1))) (1 / 2) :=
        (hasDerivAt_pow 2 (1 / 2 : ℝ)).const_mul _
      have h2 : (63 / 64 : ℝ) ^ 2 * ((2 : ℕ) * (1 / 2 : ℝ) ^ (2 - 1)) = (63 / 64 : ℝ) ^ 2 := by
        norm_num
      rw [h2] at h1; exact h1.hasDerivWithinAt
    have hd_g_within : HasDerivWithinAt (g ∘ γ) (dg (((1 / 2 : ℝ), v), t)) (Set.Ioi (1 / 2)) (1 / 2) :=
      hgd.hasDerivWithinAt
    have hd_g_model : HasDerivWithinAt (g ∘ γ) ((63 / 64 : ℝ) ^ 2) (Set.Ioi (1 / 2)) (1 / 2) :=
      hd_model.congr_of_eventuallyEq hright
        (hhMap_eq_model (1 / 2) v t le_rfl (by norm_num) hv ht).2
    rw [← hd_g_within.derivWithin (uniqueDiffWithinAt_Ioi (1 / 2)),
      hd_g_model.derivWithin (uniqueDiffWithinAt_Ioi (1 / 2))]
  let K_s1t : Set (Euc 2 × ℝ) := Metric.sphere (0 : Euc 2) 1 ×ˢ Set.Icc (-1 : ℝ) 1
  have hK_cpt : IsCompact K_s1t := (isCompact_sphere (0 : Euc 2) 1).prod isCompact_Icc
  let G_open : Set ((ℝ × Euc 2) × ℝ) := Ω ∩ {q | 0 < dg q}
  have hG_open : IsOpen G_open :=
    hdg_cont.isOpen_inter_preimage hΩ_open isOpen_Ioi
  let φ : ℝ × (Euc 2 × ℝ) → (ℝ × Euc 2) × ℝ := fun q => ((q.1, q.2.1), q.2.2)
  have hφ_cont : Continuous φ :=
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd)
  have hSlice_sub : {((1 / 2 : ℝ))} ×ˢ K_s1t ⊆ φ ⁻¹' G_open := by
    rintro ⟨r, ⟨v, t⟩⟩ ⟨hr, hv, ht⟩
    rcases Set.mem_singleton_iff.mp hr with rfl
    have h := hdg_at_half v t (mem_sphere_zero_iff_norm.mp hv) (abs_le.mpr ht)
    exact ⟨h.1, show 0 < dg (((1 / 2 : ℝ), v), t) by rw [h.2]; positivity⟩
  obtain ⟨U_r, V_k, hUr_open, hVk_open, hhalf_Ur, hK_Vk, hProd_sub⟩ :=
    generalized_tube_lemma isCompact_singleton hK_cpt (hG_open.preimage hφ_cont) hSlice_sub
  obtain ⟨ε, hε, hε_sub⟩ := Metric.isOpen_iff.mp hUr_open (1 / 2) (hhalf_Ur rfl)
  let r₀ : ℝ := min (1 / 8) (ε / 2)
  have hr₀_pos : 0 < r₀ := lt_min (by norm_num) (half_pos hε)
  have hr₀_lt : r₀ < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  refine ⟨r₀, hr₀_pos, hr₀_lt, fun u t ht hu_ge hu_lt => ?_⟩
  intro wt
  have hu_pos : 0 < ‖(u : Euc 2)‖ := by linarith
  let v : Euc 2 := ‖(u : Euc 2)‖⁻¹ • (u : Euc 2)
  have hv1 : ‖v‖ = 1 := by
    dsimp only [v]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le),
      inv_mul_cancel₀ hu_pos.ne']
  have huv : ‖(u : Euc 2)‖ • v = (u : Euc 2) := by
    dsimp only [v]; rw [smul_smul, mul_inv_cancel₀ hu_pos.ne', one_smul]
  have hIcc_G : ∀ r ∈ Set.Icc (1 / 2 - r₀) (1 / 2), ((r, v), t) ∈ G_open := by
    intro r hr
    have hrUr : r ∈ U_r := hε_sub (by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (by linarith [hr.2])]
      have : r₀ ≤ ε / 2 := min_le_right _ _
      linarith [hr.1])
    have hvtVk : (v, t) ∈ V_k := hK_Vk (Set.mk_mem_prod (mem_sphere_zero_iff_norm.mpr hv1) (abs_le.mp ht))
    exact hProd_sub (Set.mk_mem_prod hrUr hvtVk)
  have hu_eq_hMap : M_B.disc.framing (u, wt) = hMap ((‖(u : Euc 2)‖, v), t) := by
    change M_B.disc.framing (u, wt) = M_B.disc.extMap (euc2ProdToEuc4 (‖(u : Euc 2)‖ • v, wt.1))
    rw [huv]; exact (M_B.disc.extMap_eq (u, wt)).symm
  refine ⟨by rw [hu_eq_hMap]; exact (hIcc_G ‖(u : Euc 2)‖ ⟨hu_ge, hu_lt.le⟩).1, ?_⟩
  let γ : ℝ → (ℝ × Euc 2) × ℝ := fun r => ((r, v), t)
  have hmono : StrictMonoOn (g ∘ γ) (Set.Icc (1 / 2 - r₀) (1 / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ ?_
    · intro r hr
      have hγ_c : ContinuousAt γ r :=
        (continuousAt_id.prodMk continuousAt_const).prodMk continuousAt_const
      have hg_c : ContinuousAt g (γ r) :=
        (hg_cd.contDiffAt (hΩ_open.mem_nhds (hIcc_G r hr).1)).continuousAt
      exact (hg_c.comp hγ_c).continuousWithinAt
    · intro r hr
      rw [interior_Icc] at hr
      have hG := hIcc_G r ⟨hr.1.le, hr.2.le⟩
      have hγ_d : HasDerivAt γ dirR r :=
        ((hasDerivAt_id r).prodMk (hasDerivAt_const r v)).prodMk (hasDerivAt_const r t)
      have hgd : HasDerivAt (g ∘ γ) (dg ((r, v), t)) r :=
        ((hg_cd.contDiffAt (hΩ_open.mem_nhds hG.1)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
          r hγ_d
      rw [hgd.deriv]; exact hG.2
  have hlt_sq : g ((‖(u : Euc 2)‖, v), t) < g (((1 / 2 : ℝ), v), t) :=
    hmono ⟨hu_ge, hu_lt.le⟩ ⟨by linarith, le_rfl⟩ hu_lt
  have hhalf_val : g (((1 / 2 : ℝ), v), t) = (63 / 128 : ℝ) ^ 2 := by
    change ‖euc4SndCLM (v0ChartUnscale C (hMap (((1 / 2 : ℝ), v), t)))‖ ^ 2 = _
    rw [(hhMap_eq_model (1 / 2) v t le_rfl (by norm_num) hv1 ht).2]; ring
  rw [hhalf_val] at hlt_sq
  have hsq' : ‖euc4SndCLM (v0ChartUnscale C (M_B.disc.framing (u, wt)))‖ ^ 2 < (63 / 128 : ℝ) ^ 2 := by
    rwa [hu_eq_hMap]
  nlinarith [norm_nonneg (euc4SndCLM (v0ChartUnscale C (M_B.disc.framing (u, wt))))]

/-- **Two-step slab-preserving outer-half-collar thinning (`exists_capB_twoStep_slabThin`)**:
1. Thins `M_B` against closed external obstacle `Z_ext` on the entire `w 1 = 0` slab;
2. Extracts uniform `r₀ ∈ (0, 1/4)` from `exists_capB_innerCollar_sndNorm_lt` on `M_B1`;
3. Applies a second `thinHalfCollar_v5` at `a = 1/2 - r₀/2` to clear closed `Z_ns` on `{‖u‖ ≤ 1/2 - r₀}`
   while keeping `{1/2 ≤ ‖p.1‖}` verbatim, keeping `Z_ext` clear on all of `swarmRound2W1ZeroSlab`,
   and keeping `‖z₂‖ < 63/128` on `{1/2 - r₀ ≤ ‖u‖ < 1/2}`! -/
theorem exists_capB_twoStep_slabThin
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothChart4D M K) (hR : 4 * C.scale < C.radius)
    (M_B : SmoothCap4D b)
    (hCollar : ∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      M_B.disc.framing p = C.scaledEmbed (swarmModelMeridianB.framing p))
    {Z_ext Z_ns : Set M} (hZext_cl : IsClosed Z_ext) (hZns_cl : IsClosed Z_ns)
    (hOuter_ext : Disjoint
      (M_B.disc.framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0})
      Z_ext)
    (hCore_ext : Disjoint (Set.range M_B.disc.core) Z_ext)
    (hInner_ns : Disjoint (M_B.disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2}) Z_ns) :
    ∃ (M_B' : SmoothCap4D b) (r₀ : ℝ),
      0 < r₀ ∧ r₀ < 1 / 4 ∧
      (∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
        M_B'.disc.framing p = C.scaledEmbed (swarmModelMeridianB.framing p)) ∧
      Set.range M_B'.disc.framing ⊆ Set.range M_B.disc.framing ∧
      (∀ s : Bool, Disjoint
        (Set.range fun u : ClosedD2 => M_B'.disc.framing (u, swarmContractionOffset s)) Z_ext) ∧
      (∀ (s : Bool) (u : ClosedD2), ‖(u : Euc 2)‖ ≤ 1 / 2 - r₀ →
        M_B'.disc.framing (u, swarmContractionOffset s) ∉ Z_ns) ∧
      (∀ (s : Bool) (u : ClosedD2), 1 / 2 - r₀ ≤ ‖(u : Euc 2)‖ → ‖(u : Euc 2)‖ < 1 / 2 →
        M_B'.disc.framing (u, swarmContractionOffset s) ∈ C.scaledEmbed '' Metric.ball (0 : Euc4) 2 ∧
        ‖euc4SndCLM (v0ChartUnscale C (M_B'.disc.framing (u, swarmContractionOffset s)))‖ < 63 / 128) := by
  -- Step 1: Clear `Z_ext` on the entire `w 1 = 0` slab
  obtain ⟨M_B1, hCol1, hSlab1_ext, -, hSub1, hCore1, -⟩ :=
    M_B.exists_thinHalfCollar_slab_avoids_closed_v5 hZext_cl hOuter_ext hCore_ext
  have hCol1_model : ∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      M_B1.disc.framing p = C.scaledEmbed (swarmModelMeridianB.framing p) :=
    fun p hp => (hCol1 p hp).trans (hCollar p hp)
  -- Step 2: Uniform `r₀ ∈ (0, 1/4)` on `M_B1`
  obtain ⟨r₀, hr₀0, hr₀4, hInner_snd⟩ :=
    exists_capB_innerCollar_sndNorm_lt C hR M_B1 hCol1_model
  -- Step 3: Thin `M_B1` on `{‖u‖ ≤ 1/2 - r₀}` against closed `Z_ns`
  let a : ℝ := 1 / 2 - r₀ / 2
  have ha0 : 0 < a := by dsimp only [a]; linarith
  have ha1 : a < 1 / 2 := by dsimp only [a]; linarith
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let S_ns : Set StandardHandle :=
    {p : StandardHandle | ‖(p.1 : Euc 2)‖ ≤ 1 / 2 - r₀ ∧ M_B1.disc.framing p ∈ Z_ns}
  have hSns_cpt : IsCompact S_ns :=
    ((isClosed_le (continuous_subtype_val.comp continuous_fst).norm continuous_const).inter
      (hZns_cl.preimage M_B1.disc.framing.continuous)).isCompact
  obtain ⟨ρ, hρ0, hρ1, hρ_clear⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ p : StandardHandle, ‖(p.1 : Euc 2)‖ ≤ 1 / 2 - r₀ → ‖(p.2 : Euc 2)‖ ≤ ρ →
        M_B1.disc.framing p ∉ Z_ns := by
    by_cases hne : S_ns.Nonempty
    · obtain ⟨pmin, hpmin, hmin⟩ := hSns_cpt.exists_isMinOn hne
        ((continuous_subtype_val.comp continuous_snd).norm).continuousOn
      have hpv_pos : 0 < ‖(pmin.2 : Euc 2)‖ := by
        refine lt_of_le_of_ne (norm_nonneg _) fun h0 => ?_
        have hv0 : (pmin.2 : Euc 2) = 0 := norm_eq_zero.mp h0.symm
        have hp_eq : pmin = (pmin.1, ⟨0, mem_closedBall_self zero_le_one⟩) :=
          Prod.ext rfl (Subtype.ext hv0)
        have hcore_mem : M_B1.disc.framing pmin = M_B.disc.core pmin.1 := by
          rw [hp_eq]; exact hCore1 pmin.1
        exact Set.disjoint_left.mp hInner_ns ⟨pmin.1, show ‖(pmin.1 : Euc 2)‖ < 1 / 2 by
            have h1 : ‖(pmin.1 : Euc 2)‖ ≤ 1 / 2 - r₀ := hpmin.1
            linarith, rfl⟩
          (hcore_mem ▸ hpmin.2)
      refine ⟨min 1 (‖(pmin.2 : Euc 2)‖ / 2), lt_min zero_lt_one (half_pos hpv_pos), min_le_left _ _,
        fun p hp1 hp2 hpZ => ?_⟩
      have hge := hmin ⟨hp1, hpZ⟩
      have hlt : ‖(p.2 : Euc 2)‖ < ‖(pmin.2 : Euc 2)‖ :=
        lt_of_le_of_lt (hp2.trans (min_le_right _ _)) (by linarith)
      exact not_lt_of_ge hge hlt
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨1, zero_lt_one, le_rfl, fun p hp1 _ hpZ => ?_⟩
      have hmem : p ∈ S_ns := ⟨hp1, hpZ⟩
      rw [hne] at hmem; exact hmem
  let M_B' := M_B1.thinHalfCollar_v5 hρ0 hρ1 ha0 ha1
  refine ⟨M_B', r₀, hr₀0, hr₀4,
    fun p hp => (M_B1.thinHalfCollar_eq_of_half_v5 hρ0 hρ1 ha0 ha1 p hp).trans (hCol1_model p hp),
    (M_B1.thinHalfCollar_range_subset_v5 hρ0 hρ1 ha0 ha1).trans hSub1, ?_, ?_, ?_⟩
  · intro s
    rw [Set.disjoint_left]
    rintro _ ⟨u, rfl⟩ hZ
    let sc : ℝ := thinNormalScale ρ (2 * a) (2 * ‖(u : Euc 2)‖)
    have hsc0 : 0 ≤ sc := le_trans hρ0.le (thinNormalScale_bounds hρ1 _).1
    have hsc1 : sc ≤ 1 := (thinNormalScale_bounds hρ1 _).2
    let q : StandardHandle := (u, ⟨sc • (swarmContractionOffset s).1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hsc0]
      nlinarith [mem_closedBall_zero_iff.mp (swarmContractionOffset s).2]⟩)
    have hq_slab : q ∈ SwarmV5.swarmRound2W1ZeroSlab := by
      change (sc • (swarmContractionOffset s : Euc 2)) 1 = 0
      simp [PiLp.smul_apply, swarmContractionOffset]
    exact Set.disjoint_left.mp hSlab1_ext ⟨q, hq_slab, rfl⟩ hZ
  · intro s u hu
    let sc : ℝ := thinNormalScale ρ (2 * a) (2 * ‖(u : Euc 2)‖)
    have hsc_eq : sc = ρ :=
      thinNormalScale_eq_rho (by dsimp only [a]; linarith) (by dsimp only [a]; linarith)
    let q : StandardHandle := (u, ⟨sc • (swarmContractionOffset s).1, by
      rw [mem_closedBall_zero_iff, hsc_eq, norm_smul, Real.norm_of_nonneg hρ0.le]
      nlinarith [mem_closedBall_zero_iff.mp (swarmContractionOffset s).2]⟩)
    have hqn : ‖(q.2 : Euc 2)‖ ≤ ρ := by
      change ‖sc • (swarmContractionOffset s : Euc 2)‖ ≤ ρ
      rw [hsc_eq, norm_smul, Real.norm_of_nonneg hρ0.le]
      exact mul_le_of_le_one_right hρ0.le (mem_closedBall_zero_iff.mp (swarmContractionOffset s).2)
    exact hρ_clear q hu hqn
  · intro s u hu_ge hu_lt
    let sc : ℝ := thinNormalScale ρ (2 * a) (2 * ‖(u : Euc 2)‖)
    have hsc0 : 0 ≤ sc := le_trans hρ0.le (thinNormalScale_bounds hρ1 _).1
    have hsc1 : sc ≤ 1 := (thinNormalScale_bounds hρ1 _).2
    let t : ℝ := sc * (if s then (1 / 2 : ℝ) else -(1 / 2 : ℝ))
    have ht : |t| ≤ 1 := by
      dsimp only [t]; rw [abs_mul, abs_of_nonneg hsc0]
      cases s <;> simp <;> linarith
    have hpt : M_B'.disc.framing (u, swarmContractionOffset s) =
        M_B1.disc.framing (u, ⟨WithLp.toLp 2 ![t, 0], by
          rw [mem_closedBall_zero_iff]
          have hsq : ‖(WithLp.toLp 2 ![t, 0] : Euc 2)‖ ^ 2 = t ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
          nlinarith [sq_abs t, abs_nonneg t, norm_nonneg (WithLp.toLp 2 ![t, 0] : Euc 2)]⟩) := by
      change M_B1.disc.framing (u, _) = M_B1.disc.framing (u, _)
      congr 1; refine Prod.ext rfl (Subtype.ext ?_)
      ext i; fin_cases i
      · cases s <;> simp [t, sc, swarmContractionOffset, PiLp.smul_apply]
      · cases s <;> simp [swarmContractionOffset, PiLp.smul_apply]
    rw [hpt]
    exact hInner_snd u t ht hu_ge hu_lt

end V0InnerCollarAndTwoStepThin

#print axioms exists_v0Scale1_diffeo_thresh
#print axioms v0ChartPush_diffeo
#print axioms v0ChartPush_continuousOn_Icc
#print axioms v0Scale1_neckAndSlab_disjoint_self
#print axioms exists_capB_innerCollar_sndNorm_lt
#print axioms exists_capB_twoStep_slabThin

end Poincare4DModern.Core
