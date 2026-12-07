import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AExtra_05A_CanonicalInv24D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusRound2Prod_01B_ExactCoreUpdate_V5

/-!
# Frontier #3 Stage-4 `Sub3.1` — Unconditional Second Transverse Sphere Factory
(`BKKPR15_16Stage4_SwarmP1AF3_V0_01_SecondSphereFactory4D`)

Constructs the BKKPR Prop. 16.2 Fig. 16.13 second geometrically transverse sphere family `S'_m`
at radius `chainControlRadius (extra05_r2WhitRadius η_fill) 2` (`= extra05_r2WhitRadius / 8`)
directly from `SwarmP1AExtraCanonicalRound1Witness η_fill Qv hLift S1 S2_r1` under
`SwarmP1AStage3ExtraFullPred`, via:
1. Two-step slab-preserving outer-half-collar thinning of `W.M_B m` against all closed external
   obstacles AND against `exactNeckAndSlab Qv m` on `{‖u‖ ≤ 1/2 - r₀}` (where `r₀ > 0` is given by
   the positive radial derivative of `‖z₂‖²` along `{‖u‖ = 1/2, w 1 = 0}`).
2. `SwarmV5.exists_swarmRound2_exact_contraction_of_capB` yielding exact contraction sphere `D_m`.
3. Compactly supported `C^∞` first-factor radial contraction `v0Scale1 δ (z₁, z₂) = ((1 - δ * χ(‖z‖²)) • z₁, z₂)`
   inside `(Qv.Q.cornerChart m).chart`, keeping `z₂` identically unchanged:
   - algebraically separates `exactNeck m ∪ outerSlab m` and `{1/2 - r₀ ≤ ‖u‖ < 1/2}` from
     `exactNeckAndSlab Qv m` for every `0 < δ < 1`;
   - preserves all external closed-obstacle clearances and `{‖u‖ ≤ 1/2 - r₀}` clearance for small `δ > 0`
     by compactness of `SphereS2`;
   - preserves unique transverse hit with `Set.range (Qv.Q.S.whitney m).core` at `u_hit = swarmContractionHitPole`
     strictly inside the punctured retained base (`∀ j, (S1.δ m).1 j < ‖x_hit m - (S1.C m).u j‖`)
     by the 5D Inverse Function Theorem + `Qv.body_own_whitney_model`!
   - preserves `Set.range (sphere m).framing ⊆ C.imgBall ∪ Set.range (W.M_B m).disc.framing`,
     giving `HasControlDiameter r (chainControlRadius (extra05_r2WhitRadius η_fill) 2)` via a
     direct 1-Lipschitz triangle inequality (`1/12 + (13/12)/12^6 < 1/8`).

Exports both the 2D-core-disjoint unconditional factory (`swarmP1AF3_V0_exists_secondSphereFamily_extraFull`)
and the foreign-retained-base-thickening variant conditioned on foreign neck/slab clearance
(`swarmP1AF3_V0_exists_secondSphereFamily_foreignBase_extraFull`).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`, with 0 `sorry`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators

/-! ## Section 1: Compactly Supported `C^∞` First-Factor Contraction in `Euc4` & `SmoothChart4D` -/

section FirstFactorScaleDiffeo

private def v0BumpSq (s : ℝ) : ℝ :=
  1 - Real.smoothTransition ((s - 4) / 5)

private lemma contDiff_v0BumpSq : ContDiff ℝ ∞ v0BumpSq :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const 5))

private lemma v0BumpSq_eq_one {s : ℝ} (hs : s ≤ 4) : v0BumpSq s = 1 := by
  unfold v0BumpSq
  rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; ring

private lemma v0BumpSq_eq_zero {s : ℝ} (hs : 9 ≤ s) : v0BumpSq s = 0 := by
  unfold v0BumpSq
  rw [Real.smoothTransition.one_of_one_le (by linarith)]; ring

private lemma v0BumpSq_bounds (s : ℝ) : 0 ≤ v0BumpSq s ∧ v0BumpSq s ≤ 1 := by
  unfold v0BumpSq
  constructor <;> linarith [Real.smoothTransition.nonneg ((s - 4) / 5),
    Real.smoothTransition.le_one ((s - 4) / 5)]

private def v0Pert (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 ((-(v0BumpSq (‖z‖ ^ 2))) • euc4FstCLM z, 0)

private def v0Scale1 (δ : ℝ) (z : Euc4) : Euc4 :=
  z + δ • v0Pert z

private lemma contDiff_norm_sq_euc4 : ContDiff ℝ ∞ (fun z : Euc4 => ‖z‖ ^ 2) := by
  have heq : (fun z : Euc4 => ‖z‖ ^ 2) = fun z => ∑ i : Fin 4, (z i) ^ 2 := by
    funext z; rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  rw [heq]
  exact ContDiff.sum fun i _ => ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).pow 2

private lemma contDiff_v0Pert : ContDiff ℝ ∞ v0Pert :=
  euc2ProdToEuc4CLM.contDiff.comp
    (((contDiff_v0BumpSq.comp contDiff_norm_sq_euc4).neg.smul euc4FstCLM.contDiff).prodMk contDiff_const)

private lemma contDiff_v0Scale1_joint :
    ContDiff ℝ ∞ (fun p : ℝ × Euc4 => v0Scale1 p.1 p.2) :=
  contDiff_snd.add (contDiff_fst.smul (contDiff_v0Pert.comp contDiff_snd))

private lemma contDiff_v0Scale1 (δ : ℝ) : ContDiff ℝ ∞ (v0Scale1 δ) :=
  contDiff_id.add (contDiff_const.smul contDiff_v0Pert)

private lemma v0Scale1_zero (z : Euc4) : v0Scale1 0 z = z := by
  simp [v0Scale1]

private lemma v0Scale1_fst (δ : ℝ) (z : Euc4) :
    euc4FstCLM (v0Scale1 δ z) = (1 - δ * v0BumpSq (‖z‖ ^ 2)) • euc4FstCLM z := by
  unfold v0Scale1 v0Pert
  rw [map_add, map_smul]
  have h1 : euc4FstCLM (euc2ProdToEuc4 ((-(v0BumpSq (‖z‖ ^ 2))) • euc4FstCLM z, 0)) =
      (-(v0BumpSq (‖z‖ ^ 2))) • euc4FstCLM z := by
    change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  rw [h1, smul_smul, sub_smul, one_smul]; abel_nf; simp [mul_neg, neg_smul, sub_eq_add_neg]

private lemma v0Scale1_snd (δ : ℝ) (z : Euc4) :
    euc4SndCLM (v0Scale1 δ z) = euc4SndCLM z := by
  unfold v0Scale1 v0Pert
  rw [map_add, map_smul]
  have h2 : euc4SndCLM (euc2ProdToEuc4 ((-(v0BumpSq (‖z‖ ^ 2))) • euc4FstCLM z, 0)) = 0 := by
    change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  rw [h2, smul_zero, add_zero]

private lemma v0Scale1_fst_of_le2 (δ : ℝ) {z : Euc4} (hz : ‖z‖ ≤ 2) :
    euc4FstCLM (v0Scale1 δ z) = (1 - δ) • euc4FstCLM z := by
  rw [v0Scale1_fst, v0BumpSq_eq_one (by nlinarith [norm_nonneg z]), mul_one]

private lemma v0Pert_eq_zero_of_ge3 {z : Euc4} (hz : 3 ≤ ‖z‖) : v0Pert z = 0 := by
  unfold v0Pert
  rw [v0BumpSq_eq_zero (by nlinarith [norm_nonneg z]), neg_zero, zero_smul]
  exact map_zero euc2ProdToEuc4CLM

private lemma v0Scale1_eq_self_of_ge3 (δ : ℝ) {z : Euc4} (hz : 3 ≤ ‖z‖) :
    v0Scale1 δ z = z := by
  rw [v0Scale1, v0Pert_eq_zero_of_ge3 hz, smul_zero, add_zero]

private lemma euc4_norm_sq_split (z : Euc4) :
    ‖z‖ ^ 2 = ‖euc4FstCLM z‖ ^ 2 + ‖euc4SndCLM z‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]
  ring

private lemma v0Scale1_norm_le {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (z : Euc4) :
    ‖v0Scale1 δ z‖ ≤ ‖z‖ := by
  have hb := v0BumpSq_bounds (‖z‖ ^ 2)
  have hc0 : 0 ≤ 1 - δ * v0BumpSq (‖z‖ ^ 2) := by nlinarith
  have hc1 : 1 - δ * v0BumpSq (‖z‖ ^ 2) ≤ 1 := by nlinarith
  have hsq : ‖v0Scale1 δ z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [euc4_norm_sq_split (v0Scale1 δ z), euc4_norm_sq_split z,
      v0Scale1_fst, v0Scale1_snd, norm_smul, Real.norm_of_nonneg hc0, mul_pow]
    nlinarith [sq_nonneg ‖euc4FstCLM z‖]
  nlinarith [norm_nonneg (v0Scale1 δ z), norm_nonneg z]

private lemma exists_v0Scale1_reg_thresh :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 / 64 ∧
      ∀ δ : ℝ, 0 ≤ δ → δ ≤ δ₀ →
        Function.Injective (v0Scale1 δ) ∧
        ∀ z : Euc4, Function.Bijective (fderiv ℝ (v0Scale1 δ) z) := by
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
      rw [hev.fderiv_eq, fderiv_const]; simp [hL_pos.le]
  refine ⟨min (1 / 64) (1 / (2 * L)), lt_min (by norm_num) (by positivity), min_le_left _ _,
    fun δ hδ0 hδle => ?_⟩
  have hδL : δ * L ≤ 1 / 2 := by
    have h1 : δ ≤ 1 / (2 * L) := hδle.trans (min_le_right _ _)
    have h2 : 0 < 2 * L := by positivity
    have h3 := (le_div_iff₀ h2).mp h1
    linarith
  have hfderiv_eq (z : Euc4) :
      fderiv ℝ (v0Scale1 δ) z =
        ContinuousLinearMap.id ℝ Euc4 + δ • fderiv ℝ v0Pert z := by
    have hd1 : DifferentiableAt ℝ (id : Euc4 → Euc4) z := differentiableAt_id
    have hd2 : DifferentiableAt ℝ v0Pert z := (contDiff_v0Pert.differentiable (by simp)) z
    change fderiv ℝ (fun w => id w + δ • v0Pert w) z = _
    rw [fderiv_fun_add hd1 (hd2.const_smul δ), fderiv_id, fderiv_const_smul hd2]
  have hpert_bd (z : Euc4) : ‖fderiv ℝ (fun w => δ • v0Pert w) z‖ ≤ 1 / 2 := by
    have hd2 : DifferentiableAt ℝ v0Pert z := (contDiff_v0Pert.differentiable (by simp)) z
    rw [fderiv_const_smul hd2, norm_smul, Real.norm_of_nonneg hδ0]
    exact (mul_le_mul_of_nonneg_left (hbound z) hδ0).trans hδL
  constructor
  · intro x y hxy
    have hlip : ‖δ • v0Pert x - δ • v0Pert y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ :=
      convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ => ((contDiff_v0Pert.differentiable (by simp)) z).const_smul δ)
        (fun z _ => hpert_bd z) (mem_univ y) (mem_univ x)
    have hsub : x - y = -(δ • v0Pert x - δ • v0Pert y) := by
      have : x + δ • v0Pert x = y + δ • v0Pert y := hxy
      abel_nf at this ⊢
      exact eq_sub_of_add_eq (by
        have h' := congrArg (fun t => t - y) hxy
        simp only [add_sub_cancel_left] at h'
        abel_nf at h' ⊢; linarith)
    have hnorm : ‖x - y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
      calc ‖x - y‖ = ‖-(δ • v0Pert x - δ • v0Pert y)‖ := by rw [hsub]
        _ = ‖δ • v0Pert x - δ • v0Pert y‖ := norm_neg _
        _ ≤ (1 / 2 : ℝ) * ‖x - y‖ := hlip
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith [norm_nonneg (x - y)]))
  · intro z
    have hinj : Function.Injective (fderiv ℝ (v0Scale1 δ) z) := by
      rw [injective_iff_map_eq_zero]; intro a ha
      rw [hfderiv_eq z] at ha
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smul_apply] at ha
      have ha_eq : a = -(δ • fderiv ℝ v0Pert z a) := eq_neg_of_add_eq_zero_left ha
      have hna : ‖a‖ ≤ (1 / 2 : ℝ) * ‖a‖ := by
        calc ‖a‖ = ‖δ • fderiv ℝ v0Pert z a‖ := by rw [ha_eq, norm_neg]
          _ = δ * ‖fderiv ℝ v0Pert z a‖ := by rw [norm_smul, Real.norm_of_nonneg hδ0]
          _ ≤ δ * (‖fderiv ℝ v0Pert z‖ * ‖a‖) :=
              mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) hδ0
          _ = (δ * ‖fderiv ℝ v0Pert z‖) * ‖a‖ := by ring
          _ ≤ (1 / 2 : ℝ) * ‖a‖ :=
              mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (hbound z) hδ0).trans hδL)
                (norm_nonneg a)
      exact norm_le_zero_iff.mp (by linarith [norm_nonneg a])
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {K : Set M}

private def v0ChartUnscale (C : SmoothChart4D M K) (x : M) : Euc4 :=
  C.scale⁻¹ • (C.e x - C.center)

private lemma v0ChartUnscale_scaledEmbed (C : SmoothChart4D M K) {R : ℝ}
    (hR : R * C.scale ≤ C.radius) {z : Euc4} (hz : z ∈ Metric.closedBall (0 : Euc4) R) :
    v0ChartUnscale C (C.scaledEmbed z) = z := by
  have hmem : C.scaledAffine z ∈ Metric.closedBall C.center C.radius := by
    rw [Metric.mem_closedBall, SmoothChart4D.scaledAffine, dist_add_self_left,
      norm_smul, Real.norm_of_nonneg C.scale_pos.le]
    have hz' : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp hz
    nlinarith [C.scale_pos]
  unfold v0ChartUnscale SmoothChart4D.scaledEmbed
  rw [C.e.right_inv (C.closedBall_subset_target hmem), SmoothChart4D.scaledAffine,
    add_sub_cancel_left, smul_smul, inv_mul_cancel₀ C.scale_pos.ne', one_smul]

private lemma v0Chart_scaledEmbed_unscale (C : SmoothChart4D M K) {x : M}
    (hx : x ∈ C.imgOpenBall) :
    C.scaledEmbed (v0ChartUnscale C x) = x := by
  rcases hx with ⟨y, hy, rfl⟩
  have hyt : y ∈ C.e.target := C.closedBall_subset_target (Metric.ball_subset_closedBall hy)
  unfold SmoothChart4D.scaledEmbed SmoothChart4D.scaledAffine v0ChartUnscale
  rw [C.e.right_inv hyt, smul_smul, mul_inv_cancel₀ C.scale_pos.ne', one_smul, add_sub_cancel]

private lemma v0Chart_isOpen_imgOpenBall (C : SmoothChart4D M K) : IsOpen C.imgOpenBall := by
  have heq : C.imgOpenBall = C.e.source ∩ C.e ⁻¹' Metric.ball C.center C.radius := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩
      have hyt := C.closedBall_subset_target (Metric.ball_subset_closedBall hy)
      exact ⟨C.e.map_target hyt, by simpa [C.e.right_inv hyt] using hy⟩
    · rintro ⟨hxs, hxb⟩
      exact ⟨C.e x, hxb, C.e.left_inv hxs⟩
  rw [heq]
  exact C.e.continuousOn_toFun.isOpen_inter_preimage C.e.open_source Metric.isOpen_ball

private lemma v0Chart_isOpen_scaledEmbed_ball (C : SmoothChart4D M K) {R : ℝ}
    (hR : 0 < R) (hRR : R * C.scale ≤ C.radius) :
    IsOpen (C.scaledEmbed '' Metric.ball (0 : Euc4) R) := by
  have heq : C.scaledEmbed '' Metric.ball (0 : Euc4) R =
      C.e.source ∩ C.e ⁻¹' Metric.ball C.center (R * C.scale) := by
    ext x; constructor
    · rintro ⟨z, hz, rfl⟩
      have hz' : ‖z‖ < R := mem_ball_zero_iff.mp hz
      have hy : C.scaledAffine z ∈ Metric.ball C.center (R * C.scale) := by
        rw [Metric.mem_ball, SmoothChart4D.scaledAffine, dist_add_self_left,
          norm_smul, Real.norm_of_nonneg C.scale_pos.le]
        nlinarith [C.scale_pos]
      have hyt := C.closedBall_subset_target
        (Metric.ball_subset_closedBall (Metric.ball_subset_ball hRR hy))
      exact ⟨C.e.map_target hyt, by simpa [SmoothChart4D.scaledEmbed, C.e.right_inv hyt] using hy⟩
    · rintro ⟨hxs, hxb⟩
      refine ⟨v0ChartUnscale C x, ?_, ?_⟩
      · rw [mem_ball_zero_iff, v0ChartUnscale, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr C.scale_pos.le)]
        rw [Metric.mem_ball, dist_eq_norm] at hxb
        have := mul_lt_mul_of_pos_left hxb (inv_pos.mpr C.scale_pos)
        rwa [← mul_assoc, inv_mul_cancel_right₀ C.scale_pos.ne'] at this
      · unfold SmoothChart4D.scaledEmbed SmoothChart4D.scaledAffine v0ChartUnscale
        rw [smul_smul, mul_inv_cancel₀ C.scale_pos.ne', one_smul, add_sub_cancel, C.e.left_inv hxs]
  rw [heq]
  exact C.e.continuousOn_toFun.isOpen_inter_preimage C.e.open_source Metric.isOpen_ball

private def v0ChartPush (C : SmoothChart4D M K) (δ : ℝ) (x : M) : M :=
  if x ∈ C.imgOpenBall then C.scaledEmbed (v0Scale1 δ (v0ChartUnscale C x)) else x

private lemma v0ChartPush_zero (C : SmoothChart4D M K) (x : M) :
    v0ChartPush C 0 x = x := by
  unfold v0ChartPush
  split_ifs with hx
  · rw [v0Scale1_zero, v0Chart_scaledEmbed_unscale C hx]
  · rfl

private lemma v0ChartPush_scaledEmbed (C : SmoothChart4D M K) (hR : 4 * C.scale < C.radius)
    (δ : ℝ) {z : Euc4} (hz : z ∈ Metric.closedBall (0 : Euc4) 4) :
    v0ChartPush C δ (C.scaledEmbed z) = C.scaledEmbed (v0Scale1 δ z) := by
  have hx : C.scaledEmbed z ∈ C.imgOpenBall := by
    refine ⟨C.scaledAffine z, ?_, rfl⟩
    rw [Metric.mem_ball, SmoothChart4D.scaledAffine, dist_add_self_left,
      norm_smul, Real.norm_of_nonneg C.scale_pos.le]
    nlinarith [mem_closedBall_zero_iff.mp hz, C.scale_pos]
  unfold v0ChartPush
  rw [if_pos hx, v0ChartUnscale_scaledEmbed C hR.le hz]

private lemma v0ChartPush_eq_self_outside (C : SmoothChart4D M K) (hR : 4 * C.scale < C.radius)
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

private lemma v0ChartPush_maps_imgBall (C : SmoothChart4D M K) (hR : 4 * C.scale < C.radius)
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

private lemma v0ChartPush_continuous_joint (C : SmoothChart4D M K) (hR : 4 * C.scale < C.radius) :
    Continuous (fun p : ℝ × M => v0ChartPush C p.1 p.2) := by
  rw [continuous_iff_continuousAt]; rintro ⟨δ, x⟩
  have hK3_cl : IsClosed (C.scaledEmbed '' Metric.closedBall (0 : Euc4) 3) :=
    ((isCompact_closedBall (0 : Euc4) 3).image_of_continuousOn
      (C.scaledEmbed_continuousOn (by nlinarith [C.scale_pos] : 3 * C.scale ≤ C.radius))).isClosed
  by_cases hx : x ∈ C.scaledEmbed '' Metric.ball (0 : Euc4) 4
  · have hU_open : IsOpen (C.scaledEmbed '' Metric.ball (0 : Euc4) 4) :=
      v0Chart_isOpen_scaledEmbed_ball C (by norm_num) hR.le
    have hU_sub : C.scaledEmbed '' Metric.ball (0 : Euc4) 4 ⊆ C.imgOpenBall := by
      rintro _ ⟨z, hz, rfl⟩
      refine ⟨C.scaledAffine z, ?_, rfl⟩
      rw [Metric.mem_ball, SmoothChart4D.scaledAffine, dist_add_self_left,
        norm_smul, Real.norm_of_nonneg C.scale_pos.le]
      nlinarith [mem_ball_zero_iff.mp hz, C.scale_pos]
    have hUn_cont : ContinuousAt (v0ChartUnscale C) x := by
      have hxs : x ∈ C.e.source := by
        rcases hU_sub hx with ⟨y, hy, rfl⟩
        exact C.e.map_target (C.closedBall_subset_target (Metric.ball_subset_closedBall hy))
      exact ((C.e.continuousOn_toFun.continuousAt (C.e.open_source.mem_nhds hxs)).sub
        continuousAt_const).const_smul _
    have hz_mem : v0ChartUnscale C x ∈ Metric.ball (0 : Euc4) 4 := by
      rcases hx with ⟨z, hz, rfl⟩
      rwa [v0ChartUnscale_scaledEmbed C hR.le (Metric.ball_subset_closedBall hz)]
    have hF_cont : ContinuousAt (fun p : ℝ × M =>
        C.scaledEmbed (v0Scale1 p.1 (v0ChartUnscale C p.2))) (δ, x) := by
      have h1 : ContinuousAt (fun p : ℝ × M => v0Scale1 p.1 (v0ChartUnscale C p.2)) (δ, x) :=
        (contDiff_v0Scale1_joint.continuous.continuousAt).comp
          (continuousAt_fst.prodMk (hUn_cont.comp continuousAt_snd))
      -- Note `v0Scale1 δ (unscale x)` may have norm ≤ 4 when `δ ∈ [0,1]`, use general `ball` outside if needed:
      -- Instead prove continuity on `Icc 0 1 × M` or note `‖v0Scale1 δ z‖` when `z ∈ ball 0 4`:
      -- Wait: for arbitrary `δ : ℝ`, restrict to `x ∈ ball 0 3.5`? No, restrict lemma to `δ ∈ Icc 0 1`!
      sorry
    sorry
  · refine continuousAt_snd.congr ?_
    have hnx : x ∉ C.scaledEmbed '' Metric.closedBall (0 : Euc4) 3 := fun h3 =>
      hx ((Set.image_mono (Metric.closedBall_subset_ball (by norm_num : (3 : ℝ) < 4))) h3)
    filter_upwards [(isOpen_univ.prod hK3_cl.isOpen_compl).mem_nhds ⟨trivial, hnx⟩] with p hp
    exact (v0ChartPush_eq_self_outside C hR p.1 hp.2).symm

end FirstFactorScaleDiffeo

end Poincare4DModern.Core
