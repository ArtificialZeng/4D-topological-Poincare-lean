import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AExtra_02_FullCleanExtra4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5Seal_03B2b_BodyDiscCore4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusV5Geom_02A_PolarPushOut4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusStage1Prep4D_V5

/-!
# Frontier #3 `Sub2.4` Parallel-Neck Repair — Module 01A: `9/64` Parametrized Body-Disc Extraction
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24Neck_01A_M2ExtBodyDisc4D`)

Zero-edit helper extending `SwarmV5Seal_03B2b.swarmV5Seal_exists_body_embeddedDisc_core` to export
an explicit `9/64`-radius smooth `EmbeddedDisc2D` `D_body ⊆ ball 0 (7/16)` directly on `m2.W' l`
with exact quarter parametrization `sub24NeckQuarterPt (9 / 64)` and exact body/puncture preimage
norm bound `≤ cliffR0 / (9 / 64)`, together with `EmbeddedDisc2D.rescale` and
`swarmModelPuncture_cliffRhoSq_le`.

Imports ONLY frozen upstream modules.
All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop SwarmV5Geom
open scoped Manifold ContDiff Classical

section RescaleEmbeddedDisc2D

/-- Smoothly rescale an `EmbeddedDisc2D` by `s ∈ (0, 1]` around the origin of its unit disc:
`φ_s u = D.φ (s • u)`. -/
def EmbeddedDisc2D.rescale (D : EmbeddedDisc2D) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    EmbeddedDisc2D where
  φ := fun u => D.φ (s • u)
  φ_inv := fun y => s⁻¹ • D.φ_inv y
  openImg := D.openImg ∩ D.φ_inv ⁻¹' Metric.ball (0 : Euc 2) (2 * s)
  isOpen_img := D.cd_inv.continuousOn.isOpen_inter_preimage D.isOpen_img Metric.isOpen_ball
  cd_φ := by
    refine D.cd_φ.comp (contDiff_id.const_smul s).contDiffOn fun u hu => ?_
    rw [mem_ball_zero_iff] at hu ⊢
    rw [norm_smul, Real.norm_of_nonneg hs0.le]
    nlinarith [norm_nonneg u]
  cd_inv := (D.cd_inv.mono Set.inter_subset_left).const_smul s⁻¹
  maps_to := by
    ext y; constructor
    · rintro ⟨u, hu, rfl⟩
      have hu2 : ‖u‖ < 2 := mem_ball_zero_iff.mp hu
      have hsu2 : s • u ∈ Metric.ball (0 : Euc 2) 2 := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hs0.le]
        nlinarith [norm_nonneg u]
      refine ⟨D.maps_to ▸ ⟨s • u, hsu2, rfl⟩, ?_⟩
      change D.φ_inv (D.φ (s • u)) ∈ Metric.ball (0 : Euc 2) (2 * s)
      rw [D.left_inv (s • u) hsu2, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hs0.le]
      nlinarith [norm_nonneg u]
    · rintro ⟨hyO, hyB⟩
      have hnb : ‖D.φ_inv y‖ < 2 * s := mem_ball_zero_iff.mp hyB
      refine ⟨s⁻¹ • D.φ_inv y, ?_, ?_⟩
      · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs0.le),
          inv_mul_lt_iff₀ hs0]
        linarith
      · dsimp only
        rw [smul_smul, mul_inv_cancel₀ hs0.ne', one_smul, D.right_inv y hyO]
  left_inv := fun u hu => by
    have hsu2 : s • u ∈ Metric.ball (0 : Euc 2) 2 := by
      rw [mem_ball_zero_iff] at hu ⊢
      rw [norm_smul, Real.norm_of_nonneg hs0.le]
      nlinarith [norm_nonneg u]
    rw [D.left_inv (s • u) hsu2, smul_smul, inv_mul_cancel₀ hs0.ne', one_smul]
  right_inv := fun y hy => by
    rw [smul_smul, mul_inv_cancel₀ hs0.ne', one_smul, D.right_inv y hy.1]

lemma EmbeddedDisc2D.rescale_disc_subset (D : EmbeddedDisc2D) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    (D.rescale hs0 hs1).disc ⊆ D.disc := by
  rintro _ ⟨u, hu, rfl⟩
  refine ⟨s • u, ?_, rfl⟩
  rw [mem_closedBall_zero_iff] at hu ⊢
  rw [norm_smul, Real.norm_of_nonneg hs0.le]
  nlinarith [norm_nonneg u]

lemma swarmModelPuncture_cliffRhoSq_le (p : StandardHandle) :
    cliffRhoSq (swarmModelPuncture.framing p) ≤ 2 / 64 ^ 2 := by
  obtain ⟨hn1, hn2, _⟩ := swarmModelPuncture_norms_and_dir p
  have hvsq : (p.2 : Euc 2) 0 ^ 2 + (p.2 : Euc 2) 1 ^ 2 ≤ 1 := by
    have h := EuclideanSpace.norm_sq_eq (p.2 : Euc 2); rw [Fin.sum_univ_two] at h
    have hv := mem_closedBall_zero_iff.mp p.2.2
    simp only [Real.norm_eq_abs, sq_abs] at h; nlinarith [norm_nonneg (p.2 : Euc 2)]
  unfold cliffRhoSq; rw [hn1, hn2]; nlinarith

end RescaleEmbeddedDisc2D

section BodyDisc964

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Exact model quarter point `![1 + r_eff * u 0, 0, 1 + r_eff * u 1, 0]` inside `Euc4`. -/
def sub24NeckQuarterPt (r_eff : ℝ) (u : Euc 2) : Euc4 :=
  WithLp.toLp 2 ![1 + r_eff * u 0, 0, 1 + r_eff * u 1, 0]

lemma sub24NeckQuarterPt_props {r_eff : ℝ} (hr0 : 0 < r_eff) (hrle : r_eff ≤ 9 / 64)
    {u : Euc 2} (hu : ‖u‖ ≤ 2) :
    sub24NeckQuarterPt r_eff u ∈ DiffTop.ModelWhitneyQuarter ∧
    sub24NeckQuarterPt r_eff u ∈ Metric.ball (0 : Euc4) 2 ∧
    cliffRhoSq (sub24NeckQuarterPt r_eff u) = r_eff ^ 2 * ‖u‖ ^ 2 := by
  have hu0 : |u 0| ≤ 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 0).trans hu
  have hu1 : |u 1| ≤ 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 1).trans hu
  have h0lo : 1 / 2 ≤ 1 + r_eff * u 0 := by nlinarith [(abs_le.mp hu0).1]
  have h0hi : 1 + r_eff * u 0 ≤ 21 / 16 := by nlinarith [(abs_le.mp hu0).2]
  have h2lo : 1 / 2 ≤ 1 + r_eff * u 1 := by nlinarith [(abs_le.mp hu1).1]
  have h2hi : 1 + r_eff * u 1 ≤ 21 / 16 := by nlinarith [(abs_le.mp hu1).2]
  have hfst : ‖euc4FstCLM (sub24NeckQuarterPt r_eff u)‖ = 1 + r_eff * u 0 := by
    have hsq : ‖euc4FstCLM (sub24NeckQuarterPt r_eff u)‖ ^ 2 = (1 + r_eff * u 0) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [sub24NeckQuarterPt, euc4FstCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg (euc4FstCLM (sub24NeckQuarterPt r_eff u))]
  have hsnd : ‖euc4SndCLM (sub24NeckQuarterPt r_eff u)‖ = 1 + r_eff * u 1 := by
    have hsq : ‖euc4SndCLM (sub24NeckQuarterPt r_eff u)‖ ^ 2 = (1 + r_eff * u 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [sub24NeckQuarterPt, euc4SndCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg (euc4SndCLM (sub24NeckQuarterPt r_eff u))]
  refine ⟨⟨by change 0 ≤ 1 + r_eff * u 0; linarith, rfl,
      by change 0 ≤ 1 + r_eff * u 1; linarith, rfl⟩, ?_, ?_⟩
  · rw [mem_ball_zero_iff]
    have hsq : ‖sub24NeckQuarterPt r_eff u‖ ^ 2 < 4 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp only [sub24NeckQuarterPt, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      nlinarith
    nlinarith [norm_nonneg (sub24NeckQuarterPt r_eff u)]
  · unfold cliffRhoSq
    rw [hfst, hsnd, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    ring

set_option maxHeartbeats 1600000 in
/-- Builds the exact parametrized `9/64`-radius smooth embedded 2-disc `D_body ⊆ ball 0 (7/16)`
on `m2.W' l` covering `ModelWhitneyQuarter ∩ {cliffRhoSq ≤ (9/64)²}`. -/
theorem sub24Neck_exists_bodyDisc_964
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A)
    (pre : SwarmV5FinalM1Pre fb)
    (m2 : SwarmV5FinalM2 fb pre)
    (l : fb.B.S3.S.κ) :
    ∃ D_body : EmbeddedDisc2D,
      D_body.disc ⊆ Metric.ball (0 : Euc 2) (7 / 16) ∧
      (∀ u ∈ Metric.closedBall (0 : Euc 2) 1,
        discCoreMap4D (m2.W' l) (D_body.φ u) =
          (fb.B.S3.pkg.CC.chart l).chart.scaledEmbed (sub24NeckQuarterPt (9 / 64) u)) ∧
      (∀ x : ClosedD2, (m2.W' l).core x ∈
          (fb.B.S3.pkg.lift l).model.toThickened.thickening ∪
            Set.range (fb.B.S3.pkg.lift l).punctureCap.disc.framing →
        x.1 ∈ D_body.disc ∧ ‖D_body.φ_inv x.1‖ ≤ cliffR0 / (9 / 64)) := by
  classical
  let C := (fb.B.S3.pkg.CC.chart l).chart
  have hR4 : 4 * C.scale < C.radius := (fb.B.S3.pkg.CC.chart l).scale_four
  let W₀ := fb.B.S3.S.whitney l
  let r_eff : ℝ := 9 / 64
  have hreff_pos : 0 < r_eff := by norm_num
  have hC_inj4 : Set.InjOn C.scaledEmbed (Metric.closedBall (0 : Euc4) 4) :=
    C.scaledEmbed_injOn hR4.le
  let OC : OpenChart4D_A4 M := OpenChart4D_A4.ofSmoothChart4D C hR4
  let affInv : Euc4 → Euc4 := fun v => C.scale⁻¹ • (v - C.center)
  let cInv : M → Euc4 := fun m => affInv (C.e m)
  have hC_tgt : ∀ z ∈ Metric.ball (0 : Euc4) 4, C.scaledAffine z ∈ C.e.target := fun z hz =>
    C.closedBall_subset_target (by
      rw [Metric.mem_closedBall, dist_eq_norm, SmoothChart4D.scaledAffine, add_sub_cancel_left,
        norm_smul, Real.norm_of_nonneg C.scale_pos.le]
      nlinarith [mem_ball_zero_iff.mp hz, C.scale_pos])
  have hC_src : ∀ z ∈ Metric.ball (0 : Euc4) 4, C.scaledEmbed z ∈ C.e.source :=
    fun z hz => C.e.map_target (hC_tgt z hz)
  have hcInv_left : ∀ z ∈ Metric.ball (0 : Euc4) 4, cInv (C.scaledEmbed z) = z := fun z hz => by
    dsimp only [cInv, affInv, SmoothChart4D.scaledEmbed]
    rw [C.e.right_inv (hC_tgt z hz), SmoothChart4D.scaledAffine, add_sub_cancel_left, smul_smul,
      inv_mul_cancel₀ C.scale_pos.ne', one_smul]
  let g : Euc 2 → Euc 2 := fun x =>
    let z := cInv (discCoreMap4D W₀ x)
    WithLp.toLp 2 ![r_eff⁻¹ * (z 0 - 1), r_eff⁻¹ * (z 2 - 1)]
  let imgB4 : Set M := C.scaledEmbed '' Metric.ball (0 : Euc4) 4
  have himgB4_open : IsOpen imgB4 := by
    have hsub : imgB4 = C.e.source ∩ C.e ⁻¹' (affInv ⁻¹' Metric.ball (0 : Euc4) 4) := by
      ext m; constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨hC_src z hz, by change cInv (C.scaledEmbed z) ∈ Metric.ball (0 : Euc4) 4; rw [hcInv_left z hz]; exact hz⟩
      · rintro ⟨hms, hmz⟩
        refine ⟨cInv m, hmz, ?_⟩
        dsimp only [SmoothChart4D.scaledEmbed, SmoothChart4D.scaledAffine, cInv, affInv]
        rw [smul_smul, mul_inv_cancel₀ C.scale_pos.ne', one_smul, add_sub_cancel]
        exact C.e.left_inv hms
    rw [hsub]
    exact C.e.isOpen_inter_preimage
      (isOpen_ball.preimage ((continuous_id.sub continuous_const).const_smul C.scale⁻¹))
  have hW₀_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D W₀) :=
    swarmW03_contMDiff_discCoreMap4D W₀
  have hcInv_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ cInv C.e.source :=
    ((contDiff_id.sub contDiff_const).const_smul C.scale⁻¹).contMDiff.comp_contMDiffOn
      (contMDiffOn_of_mem_maximalAtlas C.e_mem_atlas)
  let U₀ : Set (Euc 2) :=
    Metric.ball (0 : Euc 2) (7 / 16) ∩ (discCoreMap4D W₀ ⁻¹' imgB4) ∩ (g ⁻¹' Metric.ball (0 : Euc 2) 2)
  have hcomp_cd : ContDiffOn ℝ ∞ (fun x => cInv (discCoreMap4D W₀ x)) (discCoreMap4D W₀ ⁻¹' imgB4) :=
    contMDiffOn_iff_contDiffOn.mp (hcInv_sm.comp hW₀_sm.contMDiffOn fun x hx => by
      obtain ⟨z, hz, hze⟩ := hx; change discCoreMap4D W₀ x ∈ C.e.source; rw [← hze]; exact hC_src z hz)
  have hg_cd_pre : ContDiffOn ℝ ∞ g (discCoreMap4D W₀ ⁻¹' imgB4) := by
    let proj02 : Euc4 → Euc 2 := fun z => WithLp.toLp 2 ![r_eff⁻¹ * (z 0 - 1), r_eff⁻¹ * (z 2 - 1)]
    have hp_cd : ContDiff ℝ ∞ proj02 :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => by
        fin_cases i
        · exact contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.sub contDiff_const)
        · exact contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff.sub contDiff_const))
    exact hp_cd.comp_contDiffOn hcomp_cd
  have hU₀_open : IsOpen U₀ :=
    (hg_cd_pre.continuousOn.mono inter_subset_right).isOpen_inter_preimage
      (isOpen_ball.inter (himgB4_open.preimage hW₀_sm.continuous)) isOpen_ball
  let qPt : Euc 2 → Euc4 := sub24NeckQuarterPt r_eff
  have hqPt_props : ∀ u ∈ Metric.ball (0 : Euc 2) 2,
      qPt u ∈ DiffTop.ModelWhitneyQuarter ∧ qPt u ∈ Metric.ball (0 : Euc4) 4 ∧
      1 / 2 ≤ qPt u 0 ∧ qPt u 0 ≤ 3 / 2 ∧ 1 / 2 ≤ qPt u 2 ∧ qPt u 2 ≤ 3 / 2 := fun u hu => by
    have hu' : ‖u‖ < 2 := mem_ball_zero_iff.mp hu
    have hu0 := abs_lt.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 0).trans_lt hu')
    have hu1 := abs_lt.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 1).trans_lt hu')
    have hp := sub24NeckQuarterPt_props hreff_pos le_rfl hu'.le
    exact ⟨hp.1, Metric.ball_subset_ball (by norm_num) hp.2.1,
      by change 1 / 2 ≤ 1 + r_eff * u 0; dsimp only [r_eff]; linarith,
      by change 1 + r_eff * u 0 ≤ 3 / 2; dsimp only [r_eff]; linarith,
      by change 1 / 2 ≤ 1 + r_eff * u 1; dsimp only [r_eff]; linarith,
      by change 1 + r_eff * u 1 ≤ 3 / 2; dsimp only [r_eff]; linarith⟩
  have hU₀_qPt : ∀ x ∈ U₀, cInv (discCoreMap4D W₀ x) = qPt (g x) ∧
      discCoreMap4D W₀ x = C.scaledEmbed (qPt (g x)) := fun x hx => by
    obtain ⟨z, hz4, hze⟩ := hx.1.2
    have hx_cl : x ∈ ClosedD2 := Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) hx.1.1)
    have hzQ : z ∈ DiffTop.ModelWhitneyQuarter :=
      fb.Q.hQNF_own_sub l ⟨x, hx_cl⟩ z (Metric.ball_subset_closedBall hz4)
        ((discCoreMap4D_eq_core W₀ ⟨x, hx_cl⟩).symm.trans hze.symm)
    have hcz : cInv (discCoreMap4D W₀ x) = z := by rw [← hze]; exact hcInv_left z hz4
    have hzg : z = qPt (g x) := by
      ext i; fin_cases i
      · change z 0 = 1 + r_eff * (r_eff⁻¹ * (cInv (discCoreMap4D W₀ x) 0 - 1))
        rw [hcz]; field_simp [hreff_pos.ne']; ring
      · exact hzQ.2.1
      · change z 2 = 1 + r_eff * (r_eff⁻¹ * (cInv (discCoreMap4D W₀ x) 2 - 1))
        rw [hcz]; field_simp [hreff_pos.ne']; ring
      · exact hzQ.2.2.2
    exact ⟨hcz.trans hzg, hze.symm.trans (congrArg C.scaledEmbed hzg)⟩
  have hg_inj : Set.InjOn g U₀ := fun x₁ hx₁ x₂ hx₂ hEq => by
    have h1 := (hU₀_qPt x₁ hx₁).2; have h2 := (hU₀_qPt x₂ hx₂).2; rw [hEq] at h1
    have hx₁_cl : x₁ ∈ ClosedD2 := Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) hx₁.1.1)
    have hx₂_cl : x₂ ∈ ClosedD2 := Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) hx₂.1.1)
    have hq4 : qPt (g x₂) ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (hqPt_props _ hx₂.2).2.1
    exact congrArg Subtype.val (fb.hQNF_own_inj l ⟨x₁, hx₁_cl⟩ ⟨x₂, hx₂_cl⟩ (qPt (g x₂)) hq4
      ((discCoreMap4D_eq_core W₀ ⟨x₁, hx₁_cl⟩).symm.trans h1)
      ((discCoreMap4D_eq_core W₀ ⟨x₂, hx₂_cl⟩).symm.trans h2))
  have hg_img : g '' U₀ = Metric.ball (0 : Euc 2) 2 := by
    ext u; constructor
    · rintro ⟨x, hx, rfl⟩; exact hx.2
    · intro hu
      obtain ⟨hQ, hB4, h0lo, h0hi, h2lo, h2hi⟩ := hqPt_props u hu
      have hnot_th := swarmV5Seal_quarter_disc_not_thick
        (fb.B.setup.itemC (fb.B.eκ l)).hε_c_pos (fb.B.setup.itemC (fb.B.eκ l)).hε_c_le
        (fb.B.setup.hr_e_lt_corner (fb.B.eκ l)) hQ h0lo h0hi h2lo h2hi
      obtain ⟨x, _, hx_lt, hx_eq, _⟩ := fb.Q.hQNF_own_surj l (qPt u) ⟨hQ, Metric.ball_subset_closedBall hB4⟩ hnot_th
      have hdx : discCoreMap4D W₀ x.1 = C.scaledEmbed (qPt u) := (discCoreMap4D_eq_core W₀ x).trans hx_eq
      have hgx : g x.1 = u := by
        have hcz : cInv (discCoreMap4D W₀ x.1) = qPt u := by rw [hdx]; exact hcInv_left _ hB4
        ext i; fin_cases i
        · change r_eff⁻¹ * (cInv (discCoreMap4D W₀ x.1) 0 - 1) = u 0
          rw [hcz]; change r_eff⁻¹ * (1 + r_eff * u 0 - 1) = u 0; field_simp [hreff_pos.ne']; ring
        · change r_eff⁻¹ * (cInv (discCoreMap4D W₀ x.1) 2 - 1) = u 1
          rw [hcz]; change r_eff⁻¹ * (1 + r_eff * u 1 - 1) = u 1; field_simp [hreff_pos.ne']; ring
      exact ⟨x.1, ⟨⟨mem_ball_zero_iff.mpr hx_lt, ⟨qPt u, hB4, hdx.symm⟩⟩, by rwa [mem_preimage, hgx]⟩, hgx⟩
  have hg_bij : ∀ x ∈ U₀, Function.Bijective (fderiv ℝ g x) := fun x hx => by
    have hqPt_cd : ContDiff ℝ ∞ qPt :=
      (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => by
        fin_cases i
        · exact contDiff_const.add (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff)
        · exact contDiff_const
        · exact contDiff_const.add (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)
        · exact contDiff_const)
    have hev : (fun y => cInv (discCoreMap4D W₀ y)) =ᶠ[𝓝 x] (fun y => qPt (g y)) :=
      Filter.eventually_of_mem (hU₀_open.mem_nhds hx) fun y hy => (hU₀_qPt y hy).1
    have hg_diff : DifferentiableAt ℝ g x :=
      ((hg_cd_pre.mono fun y hy => hy.1.2).contDiffAt (hU₀_open.mem_nhds hx)).differentiableAt (by simp)
    have hfd_eq : fderiv ℝ (fun y => cInv (discCoreMap4D W₀ y)) x =
        (fderiv ℝ qPt (g x)).comp (fderiv ℝ g x) := by
      rw [hev.fderiv_eq]; exact ((hqPt_cd.differentiable (by simp) _).hasFDerivAt.comp x hg_diff.hasFDerivAt).fderiv
    have hx_cl : x ∈ ClosedD2 := Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) hx.1.1)
    let p0 : StandardHandle := (⟨x, hx_cl⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    let ι2 : Euc 2 →L[ℝ] Euc4 :=
      euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))
    have hι2_inj : Function.Injective ι2 := fun u v huv => by
      simpa [ι2, euc2ProdToEuc4CLM] using congrArg (fun w => (euc4ToEuc2Prod w).1) huv
    have hcore_inj : Function.Injective (fderiv ℝ (chartAt Euc4 (discCoreMap4D W₀ x) ∘ discCoreMap4D W₀) x) := by
      have hch_sm : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
          (chartAt Euc4 (W₀.extMap (handleToEuc4 p0))) (W₀.extMap (handleToEuc4 p0)) :=
        (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source _ _))
      have hdW : DifferentiableAt ℝ (chartAt Euc4 (W₀.extMap (handleToEuc4 p0)) ∘ W₀.extMap) (handleToEuc4 p0) :=
        (contMDiffAt_iff_contDiffAt.mp (hch_sm.comp _ W₀.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
      have hcomp_eq : (chartAt Euc4 (discCoreMap4D W₀ x) ∘ discCoreMap4D W₀) =
          (chartAt Euc4 (W₀.extMap (handleToEuc4 p0)) ∘ W₀.extMap) ∘ ι2 := funext fun _ => rfl
      rw [hcomp_eq, (hdW.hasFDerivAt.comp x ι2.hasFDerivAt).fderiv]
      exact (fb.B.S3.S.whitney_bij_fderiv l p0).1.comp hι2_inj
    set m := discCoreMap4D W₀ x
    obtain ⟨z0, hz0_4, hz0_eq⟩ := hx.1.2
    have hm_src : m ∈ C.e.source := by rw [show m = C.scaledEmbed z0 from hz0_eq.symm]; exact hC_src z0 hz0_4
    let τ : Euc4 → Euc4 := cInv ∘ (chartAt Euc4 m).symm
    let τ_inv : Euc4 → Euc4 := (chartAt Euc4 m) ∘ C.scaledEmbed
    have hτ_ev : (fun y => cInv (discCoreMap4D W₀ y)) =ᶠ[𝓝 x] τ ∘ (chartAt Euc4 m ∘ discCoreMap4D W₀) :=
      Filter.eventually_of_mem (hW₀_sm.continuous.continuousAt.preimage_mem_nhds
        ((chartAt Euc4 m).open_source.mem_nhds (mem_chart_source _ _))) fun y hy => by
          change cInv (discCoreMap4D W₀ y) = cInv ((chartAt Euc4 m).symm (chartAt Euc4 m (discCoreMap4D W₀ y)))
          rw [(chartAt Euc4 m).left_inv hy]
    have hτ_sm : ContDiffAt ℝ ∞ τ (chartAt Euc4 m m) :=
      contMDiffAt_iff_contDiffAt.mp
        ((by rw [(chartAt Euc4 m).left_inv (mem_chart_source _ _)]
             exact hcInv_sm.contMDiffAt (C.e.open_source.mem_nhds hm_src) :
            ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ cInv ((chartAt Euc4 m).symm (chartAt Euc4 m m))).comp _
          ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            ((chartAt Euc4 m).open_target.mem_nhds (mem_chart_target _ _))))
    have hτinv_sm : ContDiffAt ℝ ∞ τ_inv (cInv m) := by
      have hc0 : cInv m = z0 := by rw [show m = C.scaledEmbed z0 from hz0_eq.symm]; exact hcInv_left z0 hz0_4
      exact contMDiffAt_iff_contDiffAt.mp
        ((by rw [hc0, hz0_eq]
             exact (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
               ((chartAt Euc4 m).open_source.mem_nhds (mem_chart_source _ _)) :
            ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 m) (C.scaledEmbed (cInv m))).comp _
          (OC.smooth_on.contMDiffAt (isOpen_ball.mem_nhds (hc0 ▸ hz0_4))))
    have hτ_linv : τ_inv ∘ τ =ᶠ[𝓝 (chartAt Euc4 m m)] id := by
      have ho : IsOpen ((chartAt Euc4 m).target ∩ (chartAt Euc4 m).symm ⁻¹' imgB4) :=
        (chartAt Euc4 m).continuousOn_symm.isOpen_inter_preimage (chartAt Euc4 m).open_target himgB4_open
      exact Filter.eventually_of_mem (ho.mem_nhds ⟨mem_chart_target _ _, by
          rw [mem_preimage, (chartAt Euc4 m).left_inv (mem_chart_source _ _)]; exact hx.1.2⟩) fun v hv => by
        obtain ⟨zv, hzv4, hzv_eq⟩ := hv.2
        change chartAt Euc4 m (C.scaledEmbed (cInv ((chartAt Euc4 m).symm v))) = v
        rw [← hzv_eq, hcInv_left zv hzv4, hzv_eq, (chartAt Euc4 m).right_inv hv.1]
    have hτ_inj : Function.Injective (fderiv ℝ τ (chartAt Euc4 m m)) := by
      have hτpt : τ (chartAt Euc4 m m) = cInv m := by
        change cInv ((chartAt Euc4 m).symm (chartAt Euc4 m m)) = cInv m
        rw [(chartAt Euc4 m).left_inv (mem_chart_source _ _)]
      have hfd := ((hτpt ▸ hτinv_sm.differentiableAt (by simp)).hasFDerivAt.comp _
        (hτ_sm.differentiableAt (by simp)).hasFDerivAt).fderiv
      rw [hτ_linv.fderiv_eq, fderiv_id] at hfd
      intro u v huv
      simpa only [← ContinuousLinearMap.comp_apply, ← hfd, ContinuousLinearMap.id_apply] using
        congrArg (fderiv ℝ τ_inv (τ (chartAt Euc4 m m))) huv
    have hd_core : DifferentiableAt ℝ (chartAt Euc4 m ∘ discCoreMap4D W₀) x :=
      ((contMDiffAt_iff.mp (hW₀_sm.contMDiffAt (x := x))).2.contDiffAt
        (by simp [modelWithCornersSelf_coe])).differentiableAt (by simp)
    have hcinv_inj : Function.Injective (fderiv ℝ (fun y => cInv (discCoreMap4D W₀ y)) x) := by
      rw [hτ_ev.fderiv_eq, ((hτ_sm.differentiableAt (by simp)).hasFDerivAt.comp x hd_core.hasFDerivAt).fderiv]
      exact hτ_inj.comp hcore_inj
    have hg_fd_inj : Function.Injective (fderiv ℝ g x) := fun u v huv =>
      hcinv_inj (by rw [hfd_eq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, huv])
    exact ⟨hg_fd_inj, LinearMap.injective_iff_surjective.mp hg_fd_inj⟩
  -- Smoothly invert `g : U₀ → ball 0 2` via `G4 = g × id`.
  let G4 : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (g (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  let U4 : Set Euc4 := {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ U₀}
  have hU4_open : IsOpen U4 := hU₀_open.preimage (continuous_fst.comp euc4ProdCLE.continuous)
  have hG4_cd : ContDiffOn ℝ ∞ G4 U4 :=
    euc4ProdCLE.symm.contDiff.comp_contDiffOn
      (((hg_cd_pre.mono fun x hx => hx.1.2).comp
        (contDiff_fst.comp euc4ProdCLE.contDiff).contDiffOn fun _ hz => hz).prodMk
        (contDiff_snd.comp euc4ProdCLE.contDiff).contDiffOn)
  have hG4_inj : Set.InjOn G4 U4 := fun z₁ hz₁ z₂ hz₂ hEq => by
    have h1 := congrArg (fun w => (euc4ToEuc2Prod w).1) hEq
    have h2 := congrArg (fun w => (euc4ToEuc2Prod w).2) hEq
    simp only [G4, euc4ToEuc2Prod_euc2ProdToEuc4] at h1 h2
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂]
    exact congrArg euc2ProdToEuc4 (Prod.ext (hg_inj hz₁ hz₂ h1) h2)
  have hG4_bij : ∀ z ∈ U4, Function.Bijective (fderiv ℝ (chartAt Euc4 (G4 z) ∘ G4) z) := fun z hz => by
    have hgd : DifferentiableAt ℝ g (euc4ToEuc2Prod z).1 :=
      ((hg_cd_pre.mono fun x hx => hx.1.2).contDiffAt (hU₀_open.mem_nhds hz)).differentiableAt (by simp)
    have hfd : HasFDerivAt G4
        (euc2ProdToEuc4CLM.comp (((fderiv ℝ g (euc4ToEuc2Prod z).1).comp euc4FstCLM).prod euc4SndCLM)) z :=
      euc2ProdToEuc4CLM.hasFDerivAt.comp z ((hgd.hasFDerivAt.comp z euc4FstCLM.hasFDerivAt).prodMk euc4SndCLM.hasFDerivAt)
    have hch : chartAt Euc4 (G4 z) ∘ G4 = G4 := rfl
    rw [hch, hfd.fderiv]
    have hinj : Function.Injective
        (euc2ProdToEuc4CLM.comp (((fderiv ℝ g (euc4ToEuc2Prod z).1).comp euc4FstCLM).prod euc4SndCLM)) := fun a b hab => by
      have h1 := congrArg (fun w => (euc4ToEuc2Prod w).1) hab
      have h2 := congrArg (fun w => (euc4ToEuc2Prod w).2) hab
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, euc2ProdToEuc4CLM,
        ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4] at h1 h2
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod a, ← euc2ProdToEuc4_euc4ToEuc2Prod b]
      exact congrArg euc2ProdToEuc4 (Prod.ext ((hg_bij _ hz).1 h1) h2)
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  obtain ⟨e4, he4_atlas, _, he4_tgt, he4_symm, _⟩ :=
    openPartialHomeomorph_of_injOn_bijective_fderiv hU4_open hG4_cd.contMDiffOn hG4_inj hG4_bij
  have he4_src : ∀ u ∈ Metric.ball (0 : Euc 2) 2, euc2ProdToEuc4 (u, 0) ∈ e4.source := fun u hu => by
    obtain ⟨x, hxU, hgx⟩ := (hg_img.symm ▸ hu : u ∈ g '' U₀)
    have hzU : euc2ProdToEuc4 (x, 0) ∈ U4 := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 (x, 0))).1 ∈ U₀; simpa using hxU
    have hG4x : G4 (euc2ProdToEuc4 (x, 0)) = euc2ProdToEuc4 (u, 0) := by simp [G4, hgx]
    rw [← hG4x, ← he4_symm _ hzU]; exact e4.map_target (he4_tgt ▸ hzU)
  let e : Euc 2 → Euc 2 := fun u => (euc4ToEuc2Prod (e4 (euc2ProdToEuc4 (u, 0)))).1
  have he_mem_U₀ : ∀ u ∈ Metric.ball (0 : Euc 2) 2, e u ∈ U₀ := fun u hu => by
    change e4 (euc2ProdToEuc4 (u, 0)) ∈ U4; rw [← he4_tgt]; exact e4.map_source (he4_src u hu)
  have he_left : ∀ u ∈ Metric.ball (0 : Euc 2) 2, g (e u) = u := fun u hu => by
    have hs := he4_src u hu
    have ht : e4 (euc2ProdToEuc4 (u, 0)) ∈ U4 := he4_tgt ▸ e4.map_source hs
    simpa [G4, e] using congrArg (fun w => (euc4ToEuc2Prod w).1) ((he4_symm _ ht).symm.trans (e4.left_inv hs))
  have he_right : ∀ x ∈ U₀, e (g x) = x := fun x hx => by
    have hzU : euc2ProdToEuc4 (x, 0) ∈ U4 := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 (x, 0))).1 ∈ U₀; simpa using hx
    have h := e4.right_inv (he4_tgt ▸ hzU)
    rw [he4_symm _ hzU, show G4 (euc2ProdToEuc4 (x, 0)) = euc2ProdToEuc4 (g x, 0) by simp [G4]] at h
    simpa [e] using congrArg (fun w => (euc4ToEuc2Prod w).1) h
  let D_body : EmbeddedDisc2D := {
    φ := e, φ_inv := g, openImg := U₀, isOpen_img := hU₀_open
    cd_φ := (contDiff_fst.comp euc4ProdCLE.contDiff).comp_contDiffOn
      ((contMDiffOn_iff_contDiffOn.mp (contMDiffOn_of_mem_maximalAtlas he4_atlas)).comp
        (euc4ProdCLE.symm.contDiff.comp (contDiff_id.prodMk contDiff_const)).contDiffOn he4_src)
    cd_inv := hg_cd_pre.mono fun x hx => hx.1.2
    maps_to := by
      ext x; constructor
      · rintro ⟨u, hu, rfl⟩; exact he_mem_U₀ u hu
      · intro hx; exact ⟨g x, hx.2, he_right x hx⟩
    left_inv := he_left, right_inv := he_right }
  have hD_sub : D_body.disc ⊆ Metric.ball (0 : Euc 2) (7 / 16) := by
    rintro _ ⟨u, hu, rfl⟩
    exact (he_mem_U₀ u (Metric.closedBall_subset_ball (by norm_num) hu)).1.1
  have hW0_param : ∀ u ∈ Metric.closedBall (0 : Euc 2) 1,
      discCoreMap4D W₀ (D_body.φ u) = C.scaledEmbed (qPt u) := fun u hu => by
    have hu2 : u ∈ Metric.ball (0 : Euc 2) 2 := Metric.closedBall_subset_ball (by norm_num) hu
    rw [(hU₀_qPt (D_body.φ u) (he_mem_U₀ u hu2)).2, he_left u hu2]
  refine ⟨D_body, hD_sub, ?_, ?_⟩
  · intro u hu
    have hu2 : u ∈ Metric.ball (0 : Euc 2) 2 := Metric.closedBall_subset_ball (by norm_num) hu
    have hcl : D_body.φ u ∈ ClosedD2 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) (he_mem_U₀ u hu2).1.1)
    let xD : ClosedD2 := ⟨D_body.φ u, hcl⟩
    have hW0_eq : W₀.core xD = C.scaledEmbed (qPt u) := (discCoreMap4D_eq_core W₀ xD).symm.trans (hW0_param u hu)
    have hbm : W₀.core xD ∈ C.scaledEmbed '' swarmV5SealBodyModelDisc := by
      refine ⟨qPt u, ⟨(hqPt_props u hu2).1, ?_⟩, hW0_eq.symm⟩
      change (1 + r_eff * u 0 - 1) ^ 2 + (1 + r_eff * u 1 - 1) ^ 2 ≤ (9 / 64 : ℝ) ^ 2
      have husq : u 0 ^ 2 + u 1 ^ 2 ≤ 1 := by
        have h := sq_le_sq' (by linarith [norm_nonneg u]) (mem_closedBall_zero_iff.mp hu)
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
        simpa [Real.norm_eq_abs, sq_abs] using h
      have h1 : (1 + r_eff * u 0 - 1) ^ 2 + (1 + r_eff * u 1 - 1) ^ 2 =
          r_eff ^ 2 * (u 0 ^ 2 + u 1 ^ 2) := by ring
      rw [h1]; dsimp only [r_eff]; nlinarith
    rw [discCoreMap4D_eq_core (m2.W' l) xD, m2.hW'_bodyDisc_eq l xD hbm, hW0_eq]
  · intro x hCar
    have hWeq : (m2.W' l).core x = W₀.core x := m2.hW'_own_bodyPunc l x hCar
    rw [hWeq] at hCar
    obtain ⟨z, hz_bp, hze⟩ : ∃ z ∈ swarmModelStage.toThickened.thickening ∪
        Set.range swarmModelPuncture.framing, C.scaledEmbed z = W₀.core x := by
      rcases hCar with hB | ⟨p, hpe⟩
      · rw [fb.B.S3.pkg.lift_eq_canonical l] at hB
        obtain ⟨z, hz, hze⟩ := hB; exact ⟨z, Or.inl hz, hze⟩
      · rw [fb.B.S3.pkg.lift_eq_canonical l] at hpe
        exact ⟨swarmModelPuncture.framing p, Or.inr ⟨p, rfl⟩, hpe⟩
    have hz4 : z ∈ Metric.closedBall (0 : Euc4) 4 := by
      rcases hz_bp with hB | hP
      · exact swarmW05_body_subset_closedBall4 hB
      · exact swarmW05_puncture_subset_closedBall4 hP
    have hz_rho : cliffRhoSq z ≤ cliffR0 ^ 2 := by
      rw [cliffR0_sq]
      rcases hz_bp with hB | ⟨p, rfl⟩
      · exact swarmModelStage_thickening_cliffRhoSq_le hB
      · exact swarmModelPuncture_cliffRhoSq_le p
    have hzQ : z ∈ DiffTop.ModelWhitneyQuarter := fb.Q.hQNF_own_sub l x z hz4 hze.symm
    have hfst : ‖euc4FstCLM z‖ = z 0 := by
      have hsq : ‖euc4FstCLM z‖ ^ 2 = z 0 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [euc4FstCLM, euc4ToEuc2Prod, hzQ.2.1, Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg (euc4FstCLM z), hzQ.1]
    have hsnd : ‖euc4SndCLM z‖ = z 2 := by
      have hsq : ‖euc4SndCLM z‖ ^ 2 = z 2 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [euc4SndCLM, euc4ToEuc2Prod, hzQ.2.2.2, Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg (euc4SndCLM z), hzQ.2.2.1]
    unfold cliffRhoSq at hz_rho; rw [hfst, hsnd] at hz_rho
    let u : Euc 2 := WithLp.toLp 2 ![r_eff⁻¹ * (z 0 - 1), r_eff⁻¹ * (z 2 - 1)]
    have hu_norm : ‖u‖ ≤ cliffR0 / r_eff := by
      have hsq : ‖u‖ ^ 2 ≤ (cliffR0 / r_eff) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, div_pow]
        simp only [u, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
        have h1 : (r_eff⁻¹ * (z 0 - 1)) ^ 2 + (r_eff⁻¹ * (z 2 - 1)) ^ 2 =
            ((z 0 - 1) ^ 2 + (z 2 - 1) ^ 2) / r_eff ^ 2 := by field_simp [hreff_pos.ne']
        rw [h1]; exact div_le_div_of_nonneg_right hz_rho (sq_nonneg r_eff)
      nlinarith [norm_nonneg u, div_nonneg cliffR0_pos.le hreff_pos.le]
    have hcr_lt : cliffR0 / r_eff < 1 := by
      rw [div_lt_one hreff_pos]
      have : cliffR0 ^ 2 < r_eff ^ 2 := by rw [cliffR0_sq]; dsimp only [r_eff]; norm_num
      nlinarith [cliffR0_pos, hreff_pos]
    have hu_cl : u ∈ ClosedD2 := mem_closedBall_zero_iff.mpr (hu_norm.trans hcr_lt.le)
    have hu2 : u ∈ Metric.ball (0 : Euc 2) 2 := Metric.closedBall_subset_ball (by norm_num) hu_cl
    have hq_eq_z : qPt u = z := by
      ext i; fin_cases i
      · change 1 + r_eff * (r_eff⁻¹ * (z 0 - 1)) = z 0; field_simp [hreff_pos.ne']; ring
      · exact hzQ.2.1.symm
      · change 1 + r_eff * (r_eff⁻¹ * (z 2 - 1)) = z 2; field_simp [hreff_pos.ne']; ring
      · exact hzQ.2.2.2.symm
    have hcl_e : D_body.φ u ∈ ClosedD2 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) (he_mem_U₀ u hu2).1.1)
    have hW0_u : W₀.core ⟨D_body.φ u, hcl_e⟩ = C.scaledEmbed z := by
      rw [← discCoreMap4D_eq_core, hW0_param u hu_cl, hq_eq_z]
    have hxe : x.1 = D_body.φ u :=
      congrArg Subtype.val (fb.hQNF_own_inj l x ⟨D_body.φ u, hcl_e⟩ z hz4 hze.symm hW0_u)
    refine ⟨⟨u, hu_cl, hxe.symm⟩, ?_⟩
    rw [hxe, D_body.left_inv u hu2]; exact hu_norm

end BodyDisc964

#print axioms EmbeddedDisc2D.rescale
#print axioms swarmModelPuncture_cliffRhoSq_le
#print axioms sub24Neck_exists_bodyDisc_964

end Poincare4DModern.Core
