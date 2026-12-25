import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5Seal_03B2_M3PipeAndArc4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5FinalA1_01_SpecAndM44D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Swarm V5 Seal — Module 03B2b: `SwarmV5FinalM2Core` Body-Disc & Hit-Bound Helpers

Generalizes `swarmV5Seal_exists_body_embeddedDisc` (leaving `03B2` untouched so downstream
`.olean` caches are preserved) to `SwarmV5FinalM2Core fb pre`, plus the two 1-line core
hit-location lemmas `SwarmV5FinalM2Core.cap_whitney_hit_lt_half` and
`SwarmV5FinalM2Core.cap_whitney_hit_lt_band`, so `03B3` works verbatim for **both**
`SwarmV5FinalM2_A1` and `SwarmV5FinalM2`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section BodyDiscCore

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

lemma SwarmV5FinalM2Core.cap_whitney_hit_lt_half
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2Core fb pre)
    (k l : fb.B.S3.S.κ) (b : Bool) (x y : ClosedD2)
    (hHit : swarmV5FinalUCore fb k b x = (m2.W' l).core y) :
    ‖(x : Euc 2)‖ < 1 / 2 := by
  by_contra hge; push Not at hge
  let p0 : StandardHandle := (x, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hout : swarmV5FinalUCore fb k b x = fb.B.S3.pkg.rawMeridianFraming k b p0 := by
    cases b
    · exact fb.U.meridianA_tubed_outer_eq k p0 hge
    · exact fb.U.meridianB_tubed_outer_eq k p0 hge
  exact Set.disjoint_left.mp (m2.hW'_outer_meridian_disj k l b) ⟨y, hHit.symm.trans hout⟩ ⟨p0, hge, rfl⟩

lemma SwarmV5FinalM2Core.cap_whitney_hit_lt_band
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2Core fb pre)
    (k l : fb.B.S3.S.κ) (b : Bool) (x y : ClosedD2)
    (hHit : swarmV5FinalUCore fb k b x = (m2.W' l).core y) :
    ‖(y : Euc 2)‖ < fb.B.S3.bandStart l := by
  by_contra hge; push Not at hge
  let p0 : StandardHandle := (y, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hWeq : (m2.W' l).core y = (fb.B.S3.S.whitney l).framing p0 := m2.hW'_band_eq l p0 hge
  have hUmem : (fb.B.S3.S.whitney l).framing p0 ∈
      Set.range (if b then (fb.U.meridianB_tubed k).framing else (fb.U.meridianA_tubed k).framing) := by
    refine ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), ?_⟩
    cases b <;> exact hHit.trans hWeq
  exact Set.disjoint_left.mp (fb.U_cap_avoid_whitney_band k l b) hUmem ⟨p0, hge, rfl⟩

set_option maxHeartbeats 1600000 in
theorem swarmV5Seal_exists_body_embeddedDisc_core
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A)
    (pre : SwarmV5FinalM1Pre fb)
    (m2 : SwarmV5FinalM2Core fb pre)
    (l : fb.B.S3.S.κ)
    {x_sym' : ClosedD2} (hxsym_hit : (m2.W' l).core x_sym' = pre.sym_q l) :
    ∃ D_body : EmbeddedDisc2D,
      D_body.disc ⊆ Metric.ball (0 : Euc 2) (7 / 16) ∧
      (∀ x : ClosedD2, ‖(x : Euc 2)‖ < 7 / 16 →
        (m2.W' l).core x ∈ (fb.B.S3.pkg.lift l).model.toThickened.thickening ∪
          Set.range (fb.B.S3.pkg.lift l).punctureCap.disc.framing →
        x.1 ∈ D_body.disc) ∧
      x_sym'.1 ∉ D_body.disc ∧
      (∀ x : ClosedD2, x.1 ∈ D_body.disc →
        (m2.W' l).core x = (fb.B.S3.S.whitney l).core x ∧
        (fb.B.S3.S.whitney l).core x ∈
          (fb.B.S3.pkg.CC.chart l).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4) := by
  classical
  let C := (fb.B.S3.pkg.CC.chart l).chart
  have hR4 : 4 * C.scale < C.radius := (fb.B.S3.pkg.CC.chart l).scale_four
  let W₀ := fb.B.S3.S.whitney l
  have hC_inj4 : Set.InjOn C.scaledEmbed (Metric.closedBall (0 : Euc4) 4) :=
    C.scaledEmbed_injOn hR4.le
  -- Confirm `cliffordParam 1 (0, 0) ∈ swarmModelStage.toThickened.thickening`.
  have h1010_mem : DiffTop.cliffordParam 1 (0, 0) ∈ swarmModelStage.toThickened.thickening := by
    have hq_th : fb.B.S3.pkg.q l ∈ (fb.B.S3.pkg.lift l).model.toThickened.thickening := by
      have hbi := (fb.B.S3.pkg.lift l).body_core_inter_whitney
      have hmem : C.scaledEmbed (DiffTop.cliffordParam 1 (0, 0)) ∈
          (fb.B.S3.pkg.lift l).model.toThickened.coreSurface := by
        have : C.scaledEmbed (DiffTop.cliffordParam 1 (0, 0)) ∈
            {C.scaledEmbed (DiffTop.cliffordParam 1 (0, 0))} := Set.mem_singleton _
        rw [← hbi] at this; exact this.1
      rw [fb.B.S3.pkg.q_eq l]
      exact (fb.B.S3.pkg.lift l).model.toThickened.coreSurface_subset hmem
    rw [fb.B.S3.pkg.q_eq l] at hq_th
    have hB_eq : (fb.B.S3.pkg.lift l).model.toThickened.thickening =
        C.scaledEmbed '' swarmModelStage.toThickened.thickening := by
      rw [fb.B.S3.pkg.lift_eq_canonical l]; rfl
    rw [hB_eq] at hq_th
    obtain ⟨w, hw, hEq⟩ := hq_th
    have h1010_4 : DiffTop.cliffordParam 1 (0, 0) ∈ Metric.closedBall (0 : Euc4) 4 := by
      rw [mem_closedBall_zero_iff]
      have hsq : ‖DiffTop.cliffordParam 1 (0, 0)‖ ^ 2 = 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        simp [DiffTop.cliffordParam, Real.cos_zero, Real.sin_zero]; norm_num
      nlinarith [norm_nonneg (DiffTop.cliffordParam 1 (0, 0))]
    have hw_eq : w = DiffTop.cliffordParam 1 (0, 0) :=
      hC_inj4 (swarmW05_body_subset_closedBall4 hw) h1010_4 hEq
    exact hw_eq ▸ hw
  -- Locate `pre.sym_q l` in `C '' closedBall 0 4` and choose `r_eff ∈ (√(1/2048), 9/64]` avoiding it.
  have hsym_ball2 : DiffTop.cliffordParam 1 (0, 0) ∈ Metric.ball (0 : Euc4) 2 := by
    rw [mem_ball_zero_iff]
    have hsq : ‖DiffTop.cliffordParam 1 (0, 0)‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp [DiffTop.cliffordParam, Real.cos_zero, Real.sin_zero]; norm_num
    nlinarith [norm_nonneg (DiffTop.cliffordParam 1 (0, 0))]
  obtain ⟨z_s, hzs4, hzs_eq⟩ := pre.C_par_ball2_sub_corner4 l
    ⟨DiffTop.cliffordParam 1 (0, 0), Metric.ball_subset_closedBall hsym_ball2, rfl⟩
  have hzsQ : z_s ∈ DiffTop.ModelWhitneyQuarter :=
    fb.Q.hQNF_own_sub l (pre.x_sym l) z_s hzs4 ((pre.x_sym_hit l).trans hzs_eq.symm)
  have hzs_not_bp : z_s ∉ swarmModelStage.toThickened.thickening ∪ Set.range swarmModelPuncture.framing := by
    intro hmem
    have hmemM : pre.sym_q l ∈ (fb.B.S3.pkg.lift l).model.toThickened.thickening ∪
        Set.range (fb.B.S3.pkg.lift l).punctureCap.disc.framing := by
      change (pre.C_par l).scaledEmbed (DiffTop.cliffordParam 1 (0, 0)) ∈ _
      rw [← hzs_eq]
      rcases hmem with hB | hP
      · left; rw [fb.B.S3.pkg.lift_eq_canonical l]; exact ⟨z_s, hB, rfl⟩
      · right; rcases hP with ⟨p, rfl⟩; rw [fb.B.S3.pkg.lift_eq_canonical l]; exact ⟨p, rfl⟩
    exact Set.disjoint_left.mp (pre.chart_ball2_avoid_orig_body_punc l l)
      ⟨DiffTop.cliffordParam 1 (0, 0), hsym_ball2, rfl⟩ hmemM
  have hzs_gt : (1 / 2048 : ℝ) < (z_s 0 - 1) ^ 2 + (z_s 2 - 1) ^ 2 := by
    by_contra hle; push Not at hle
    exact hzs_not_bp ((swarmV5Seal_modelBody_inter_quarter_iff hzsQ h1010_mem).mpr hle)
  let r₀ : ℝ := Real.sqrt (1 / 2048)
  let r_s : ℝ := Real.sqrt ((z_s 0 - 1) ^ 2 + (z_s 2 - 1) ^ 2)
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr (by norm_num)
  have hr₀_sq : r₀ ^ 2 = 1 / 2048 := Real.sq_sqrt (by norm_num)
  have hr₀_lt_rs : r₀ < r_s := Real.sqrt_lt_sqrt (by norm_num) hzs_gt
  have hr₀_lt_964 : r₀ < 9 / 64 := by
    have : r₀ ^ 2 < (9 / 64 : ℝ) ^ 2 := by rw [hr₀_sq]; norm_num
    nlinarith [hr₀_pos]
  let r_eff : ℝ := min (9 / 64) ((r₀ + r_s) / 2)
  have hreff_gt : r₀ < r_eff := lt_min hr₀_lt_964 (by linarith)
  have hreff_pos : 0 < r_eff := hr₀_pos.trans hreff_gt
  have hreff_le : r_eff ≤ 9 / 64 := min_le_left _ _
  have hreff_lt_rs : r_eff < r_s := (min_le_right _ _).trans_lt (by linarith)
  have hreff_sq_gt : (1 / 2048 : ℝ) < r_eff ^ 2 := by rw [← hr₀_sq]; nlinarith
  have hreff_sq_lt : r_eff ^ 2 < (z_s 0 - 1) ^ 2 + (z_s 2 - 1) ^ 2 := by
    have hrs_sq : r_s ^ 2 = (z_s 0 - 1) ^ 2 + (z_s 2 - 1) ^ 2 := Real.sq_sqrt (by positivity)
    rw [← hrs_sq]; nlinarith
  -- Smooth inverse chart `OC.inv` on `C '' ball 0 4`
  let OC : OpenChart4D_A4 M := OpenChart4D_A4.ofSmoothChart4D C hR4
  let cInv : M → Euc4 := fun m => C.scale⁻¹ • (C.e m - C.center)
  have hC_src : ∀ z ∈ Metric.ball (0 : Euc4) 4, C.scaledEmbed z ∈ C.e.source := fun z hz => by
    have hz_r : C.center + C.scale • z ∈ Metric.closedBall C.center C.radius := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg C.scale_pos.le]
      nlinarith [mem_ball_zero_iff.mp hz, C.scale_pos]
    exact C.e.map_target (C.closedBall_subset_target hz_r)
  have hcInv_left : ∀ z ∈ Metric.ball (0 : Euc4) 4, cInv (C.scaledEmbed z) = z := fun z hz => by
    have hz_r : C.center + C.scale • z ∈ C.e.target :=
      C.closedBall_subset_target (by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg C.scale_pos.le]
        nlinarith [mem_ball_zero_iff.mp hz, C.scale_pos])
    dsimp only [cInv, SmoothChart4D.scaledEmbed, SmoothChart4D.scaledAffine]
    rw [C.e.right_inv hz_r, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ C.scale_pos.ne', one_smul]
  let g : Euc 2 → Euc 2 := fun x =>
    let z := cInv (discCoreMap4D W₀ x)
    WithLp.toLp 2 ![r_eff⁻¹ * (z 0 - 1), r_eff⁻¹ * (z 2 - 1)]
  let imgB4 : Set M := C.scaledEmbed '' Metric.ball (0 : Euc4) 4
  have himgB4_open : IsOpen imgB4 := by
    let affInv : Euc4 → Euc4 := fun v => C.scale⁻¹ • (v - C.center)
    have hsub : imgB4 = C.e.source ∩ C.e ⁻¹' (affInv ⁻¹' Metric.ball (0 : Euc4) 4) := by
      ext m; constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨hC_src z hz, by
          show cInv (C.scaledEmbed z) ∈ Metric.ball (0 : Euc4) 4
          rw [hcInv_left z hz]; exact hz⟩
      · rintro ⟨hms, hmz⟩
        refine ⟨cInv m, hmz, ?_⟩
        dsimp only [SmoothChart4D.scaledEmbed, SmoothChart4D.scaledAffine, cInv]
        rw [smul_smul, mul_inv_cancel₀ C.scale_pos.ne', one_smul, add_sub_cancel]
        exact C.e.left_inv hms
    rw [hsub]
    exact C.e.isOpen_inter_preimage
      (isOpen_ball.preimage ((continuous_id.sub continuous_const).const_smul C.scale⁻¹))
  have hW₀_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D W₀) :=
    swarmW03_contMDiff_discCoreMap4D W₀
  have hcInv_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ cInv C.e.source := by
    have hch : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ C.e C.e.source :=
      contMDiffOn_of_mem_maximalAtlas C.e_mem_atlas
    have haff : ContDiff ℝ ∞ (fun v : Euc4 => C.scale⁻¹ • (v - C.center)) :=
      (contDiff_id.sub contDiff_const).const_smul C.scale⁻¹
    exact haff.contMDiff.comp_contMDiffOn hch
  let U₀ : Set (Euc 2) :=
    Metric.ball (0 : Euc 2) (7 / 16) ∩ (discCoreMap4D W₀ ⁻¹' imgB4) ∩ (g ⁻¹' Metric.ball (0 : Euc 2) 2)
  have hU₀_img : ∀ x ∈ U₀, discCoreMap4D W₀ x ∈ imgB4 := fun _ hx => hx.1.2
  have hU₀_src : ∀ x ∈ U₀, discCoreMap4D W₀ x ∈ C.e.source := fun x hx => by
    obtain ⟨z, hz, hze⟩ := hU₀_img x hx; rw [← hze]; exact hC_src z hz
  have hW₀_open_pre : IsOpen (discCoreMap4D W₀ ⁻¹' imgB4) := himgB4_open.preimage hW₀_sm.continuous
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
  have hU₀_pre : U₀ ⊆ discCoreMap4D W₀ ⁻¹' imgB4 := fun y hy => hy.1.2
  have hU₀_open : IsOpen U₀ := by
    have h1 : IsOpen (Metric.ball (0 : Euc 2) (7 / 16) ∩ (discCoreMap4D W₀ ⁻¹' imgB4)) :=
      isOpen_ball.inter hW₀_open_pre
    have h2 : U₀ = (Metric.ball (0 : Euc 2) (7 / 16) ∩ (discCoreMap4D W₀ ⁻¹' imgB4)) ∩
        g ⁻¹' Metric.ball (0 : Euc 2) 2 := rfl
    rw [h2]
    exact (hg_cd_pre.continuousOn.mono inter_subset_right).isOpen_inter_preimage h1 isOpen_ball
  let qPt : Euc 2 → Euc4 := fun u => WithLp.toLp 2 ![1 + r_eff * u 0, 0, 1 + r_eff * u 1, 0]
  have hqPt_props : ∀ u ∈ Metric.ball (0 : Euc 2) 2,
      qPt u ∈ DiffTop.ModelWhitneyQuarter ∧ qPt u ∈ Metric.ball (0 : Euc4) 4 ∧
      1 / 2 ≤ qPt u 0 ∧ qPt u 0 ≤ 3 / 2 ∧ 1 / 2 ≤ qPt u 2 ∧ qPt u 2 ≤ 3 / 2 := fun u hu => by
    have hu' : ‖u‖ < 2 := mem_ball_zero_iff.mp hu
    have hu0 := abs_lt.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 0).trans_lt hu')
    have hu1 := abs_lt.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 1).trans_lt hu')
    have h0lo : 1 / 2 ≤ 1 + r_eff * u 0 := by nlinarith
    have h0hi : 1 + r_eff * u 0 ≤ 3 / 2 := by nlinarith
    have h2lo : 1 / 2 ≤ 1 + r_eff * u 1 := by nlinarith
    have h2hi : 1 + r_eff * u 1 ≤ 3 / 2 := by nlinarith
    refine ⟨⟨by change 0 ≤ 1 + r_eff * u 0; linarith, rfl, by change 0 ≤ 1 + r_eff * u 1; linarith, rfl⟩,
      ?_, h0lo, h0hi, h2lo, h2hi⟩
    rw [mem_ball_zero_iff]
    have hsq : ‖qPt u‖ ^ 2 < 16 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp only [qPt, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      nlinarith
    nlinarith [norm_nonneg (qPt u)]
  have hU₀_qPt : ∀ x ∈ U₀, cInv (discCoreMap4D W₀ x) = qPt (g x) ∧
      discCoreMap4D W₀ x = C.scaledEmbed (qPt (g x)) := fun x hx => by
    obtain ⟨z, hz4, hze⟩ := hU₀_img x hx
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
    have h1 := (hU₀_qPt x₁ hx₁).2
    have h2 := (hU₀_qPt x₂ hx₂).2
    rw [hEq] at h1
    have hx₁_cl : x₁ ∈ ClosedD2 := Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) hx₁.1.1)
    have hx₂_cl : x₂ ∈ ClosedD2 := Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) hx₂.1.1)
    have hq4 : qPt (g x₂) ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (hqPt_props _ hx₂.2).2.1
    have := fb.hQNF_own_inj l ⟨x₁, hx₁_cl⟩ ⟨x₂, hx₂_cl⟩ (qPt (g x₂)) hq4
      ((discCoreMap4D_eq_core W₀ ⟨x₁, hx₁_cl⟩).symm.trans h1)
      ((discCoreMap4D_eq_core W₀ ⟨x₂, hx₂_cl⟩).symm.trans h2)
    exact congrArg Subtype.val this
  have hg_img : g '' U₀ = Metric.ball (0 : Euc 2) 2 := by
    ext u; constructor
    · rintro ⟨x, hx, rfl⟩; exact hx.2
    · intro hu
      obtain ⟨hQ, hB4, h0lo, h0hi, h2lo, h2hi⟩ := hqPt_props u hu
      have hnot_th : close2CornerEmbedUnit true
          ((fb.B.setup.itemC (fb.B.eκ l)).ε_c • qPt u) ∉
          Metric.thickening ((fb.B.setup.itemR (fb.B.eκ l)).r_e) parabLensBdry4D :=
        swarmV5Seal_quarter_disc_not_thick
          (fb.B.setup.itemC (fb.B.eκ l)).hε_c_pos
          (fb.B.setup.itemC (fb.B.eκ l)).hε_c_le
          (fb.B.setup.hr_e_lt_corner (fb.B.eκ l)) hQ h0lo h0hi h2lo h2hi
      obtain ⟨x, _, hx_lt, hx_eq, _⟩ := fb.Q.hQNF_own_surj l (qPt u) ⟨hQ, Metric.ball_subset_closedBall hB4⟩ hnot_th
      have hdx : discCoreMap4D W₀ x.1 = C.scaledEmbed (qPt u) :=
        (discCoreMap4D_eq_core W₀ x).trans hx_eq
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
      ((hg_cd_pre.mono (fun y hy => hy.1.2)).contDiffAt (hU₀_open.mem_nhds hx)).differentiableAt (by simp)
    have hq_diff : DifferentiableAt ℝ qPt (g x) := hqPt_cd.differentiable (by simp) (g x)
    have hfd_eq : fderiv ℝ (fun y => cInv (discCoreMap4D W₀ y)) x =
        (fderiv ℝ qPt (g x)).comp (fderiv ℝ g x) := by
      rw [hev.fderiv_eq]; exact (hq_diff.hasFDerivAt.comp x hg_diff.hasFDerivAt).fderiv
    -- `fderiv (cInv ∘ discCoreMap4D W₀) x` is injective because `W₀` has `bij_fderiv` and `cInv` is a chart!
    have hx_cl : x ∈ ClosedD2 := Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) hx.1.1)
    let p0 : StandardHandle := (⟨x, hx_cl⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hW₀_bij : Function.Bijective
        (fderiv ℝ (chartAt Euc4 (W₀.extMap (handleToEuc4 p0)) ∘ W₀.extMap) (handleToEuc4 p0)) :=
      fb.B.S3.S.whitney_bij_fderiv l p0
    let ι2 : Euc 2 →L[ℝ] Euc4 :=
      euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))
    have hι2_inj : Function.Injective ι2 := fun u v huv => by
      have h := congrArg (fun w => (euc4ToEuc2Prod w).1) huv
      simpa [ι2, euc2ProdToEuc4CLM] using h
    have hcore_inj : Function.Injective
        (fderiv ℝ (chartAt Euc4 (discCoreMap4D W₀ x) ∘ discCoreMap4D W₀) x) := by
      have hch_sm : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
          (chartAt Euc4 (W₀.extMap (handleToEuc4 p0))) (W₀.extMap (handleToEuc4 p0)) :=
        (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source _ _))
      have hdW : DifferentiableAt ℝ
          (chartAt Euc4 (W₀.extMap (handleToEuc4 p0)) ∘ W₀.extMap) (handleToEuc4 p0) :=
        (contMDiffAt_iff_contDiffAt.mp (hch_sm.comp _ W₀.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
      have hcomp_eq : (chartAt Euc4 (discCoreMap4D W₀ x) ∘ discCoreMap4D W₀) =
          (chartAt Euc4 (W₀.extMap (handleToEuc4 p0)) ∘ W₀.extMap) ∘ ι2 := by
        funext u; rfl
      rw [hcomp_eq, (hdW.hasFDerivAt.comp x ι2.hasFDerivAt).fderiv]
      exact hW₀_bij.1.comp hι2_inj
    -- Transition `cInv ∘ (chartAt m).symm` has invertible derivative at `chartAt m m`.
    set m := discCoreMap4D W₀ x
    have hm_src : m ∈ C.e.source := hU₀_src x hx
    let τ : Euc4 → Euc4 := cInv ∘ (chartAt Euc4 m).symm
    let τ_inv : Euc4 → Euc4 := (chartAt Euc4 m) ∘ C.scaledEmbed
    have hτ_ev : (fun y => cInv (discCoreMap4D W₀ y)) =ᶠ[𝓝 x]
        τ ∘ (chartAt Euc4 m ∘ discCoreMap4D W₀) := by
      have hmem : ∀ᶠ y in 𝓝 x, discCoreMap4D W₀ y ∈ (chartAt Euc4 m).source :=
        hW₀_sm.continuous.continuousAt.preimage_mem_nhds
          ((chartAt Euc4 m).open_source.mem_nhds (mem_chart_source _ _))
      exact hmem.mono fun y hy => by
        change cInv (discCoreMap4D W₀ y) = cInv ((chartAt Euc4 m).symm (chartAt Euc4 m (discCoreMap4D W₀ y)))
        rw [(chartAt Euc4 m).left_inv hy]
    obtain ⟨z0, hz0_4, hz0_eq⟩ := hU₀_img x hx
    have hτ_sm : ContDiffAt ℝ ∞ τ (chartAt Euc4 m m) := by
      have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 m).symm (chartAt Euc4 m m) :=
        (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 m).open_target.mem_nhds (mem_chart_target _ _))
      have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ cInv ((chartAt Euc4 m).symm (chartAt Euc4 m m)) := by
        rw [(chartAt Euc4 m).left_inv (mem_chart_source _ _)]
        exact hcInv_sm.contMDiffAt (C.e.open_source.mem_nhds hm_src)
      exact contMDiffAt_iff_contDiffAt.mp (h2.comp _ h1)
    have hτinv_sm : ContDiffAt ℝ ∞ τ_inv (cInv m) := by
      have hc0 : cInv m = z0 := by rw [show m = C.scaledEmbed z0 from hz0_eq.symm]; exact hcInv_left z0 hz0_4
      have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ C.scaledEmbed (cInv m) :=
        OC.smooth_on.contMDiffAt (isOpen_ball.mem_nhds (hc0 ▸ hz0_4))
      have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 m) (C.scaledEmbed (cInv m)) := by
        rw [hc0, hz0_eq]
        exact (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 m).open_source.mem_nhds (mem_chart_source _ _))
      exact contMDiffAt_iff_contDiffAt.mp (h2.comp _ h1)
    have hτ_linv : τ_inv ∘ τ =ᶠ[𝓝 (chartAt Euc4 m m)] id := by
      have ho : IsOpen ((chartAt Euc4 m).target ∩ (chartAt Euc4 m).symm ⁻¹' imgB4) :=
        (chartAt Euc4 m).continuousOn_symm.isOpen_inter_preimage (chartAt Euc4 m).open_target himgB4_open
      have hmem : chartAt Euc4 m m ∈ (chartAt Euc4 m).target ∩ (chartAt Euc4 m).symm ⁻¹' imgB4 :=
        ⟨mem_chart_target _ _, by rw [mem_preimage, (chartAt Euc4 m).left_inv (mem_chart_source _ _)]; exact hU₀_img x hx⟩
      exact Filter.eventually_of_mem (ho.mem_nhds hmem) fun v hv => by
        obtain ⟨zv, hzv4, hzv_eq⟩ := hv.2
        change chartAt Euc4 m (C.scaledEmbed (cInv ((chartAt Euc4 m).symm v))) = v
        rw [← hzv_eq, hcInv_left zv hzv4, hzv_eq, (chartAt Euc4 m).right_inv hv.1]
    have hτ_inj : Function.Injective (fderiv ℝ τ (chartAt Euc4 m m)) := by
      have hτpt : τ (chartAt Euc4 m m) = cInv m := by
        change cInv ((chartAt Euc4 m).symm (chartAt Euc4 m m)) = cInv m
        rw [(chartAt Euc4 m).left_inv (mem_chart_source _ _)]
      have hfd := (((hτpt ▸ hτinv_sm.differentiableAt (by simp)).hasFDerivAt.comp _
        (hτ_sm.differentiableAt (by simp)).hasFDerivAt).fderiv)
      rw [hτ_linv.fderiv_eq, fderiv_id] at hfd
      intro u v huv
      have := congrArg (fderiv ℝ τ_inv (τ (chartAt Euc4 m m))) huv
      simpa only [← ContinuousLinearMap.comp_apply, ← hfd, ContinuousLinearMap.id_apply] using this
    have hd_core : DifferentiableAt ℝ (chartAt Euc4 m ∘ discCoreMap4D W₀) x := by
      have hcmd := (contMDiffAt_iff.mp (hW₀_sm.contMDiffAt (x := x))).2
      exact (hcmd.contDiffAt (by simp [modelWithCornersSelf_coe])).differentiableAt (by simp)
    have hcinv_inj : Function.Injective (fderiv ℝ (fun y => cInv (discCoreMap4D W₀ y)) x) := by
      rw [hτ_ev.fderiv_eq, ((hτ_sm.differentiableAt (by simp)).hasFDerivAt.comp x hd_core.hasFDerivAt).fderiv]
      exact hτ_inj.comp hcore_inj
    have hg_fd_inj : Function.Injective (fderiv ℝ g x) := fun u v huv =>
      hcinv_inj (by rw [hfd_eq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, huv])
    exact ⟨hg_fd_inj, LinearMap.injective_iff_surjective.mp hg_fd_inj⟩
  -- Invert 2D diffeomorphism `g : U₀ → ball 0 2` smoothly by crossing with `id : Euc 2 → Euc 2`.
  let G4 : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (g (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  let U4 : Set Euc4 := {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ U₀}
  have hU4_open : IsOpen U4 := hU₀_open.preimage (continuous_fst.comp euc4ProdCLE.continuous)
  have hG4_cd : ContDiffOn ℝ ∞ G4 U4 :=
    euc4ProdCLE.symm.contDiff.comp_contDiffOn
      (((hg_cd_pre.mono hU₀_pre).comp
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
      ((hg_cd_pre.mono hU₀_pre).contDiffAt (hU₀_open.mem_nhds hz)).differentiableAt (by simp)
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
    have hG4x : G4 (euc2ProdToEuc4 (x, 0)) = euc2ProdToEuc4 (u, 0) := by
      simp [G4, hgx]
    rw [← hG4x, ← he4_symm _ hzU]; exact e4.map_target (he4_tgt ▸ hzU)
  let e : Euc 2 → Euc 2 := fun u => (euc4ToEuc2Prod (e4 (euc2ProdToEuc4 (u, 0)))).1
  have he_mem_U₀ : ∀ u ∈ Metric.ball (0 : Euc 2) 2, e u ∈ U₀ := fun u hu => by
    change e4 (euc2ProdToEuc4 (u, 0)) ∈ U4
    rw [← he4_tgt]; exact e4.map_source (he4_src u hu)
  have he_left : ∀ u ∈ Metric.ball (0 : Euc 2) 2, g (e u) = u := fun u hu => by
    have hs := he4_src u hu
    have ht : e4 (euc2ProdToEuc4 (u, 0)) ∈ U4 := he4_tgt ▸ e4.map_source hs
    have h := (he4_symm _ ht).symm.trans (e4.left_inv hs)
    have h1 := congrArg (fun w => (euc4ToEuc2Prod w).1) h
    simpa [G4, e] using h1
  have he_right : ∀ x ∈ U₀, e (g x) = x := fun x hx => by
    have hzU : euc2ProdToEuc4 (x, 0) ∈ U4 := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 (x, 0))).1 ∈ U₀; simpa using hx
    have hG4x : G4 (euc2ProdToEuc4 (x, 0)) = euc2ProdToEuc4 (g x, 0) := by simp [G4]
    have h := e4.right_inv (he4_tgt ▸ hzU)
    rw [he4_symm _ hzU, hG4x] at h
    have h1 := congrArg (fun w => (euc4ToEuc2Prod w).1) h
    simpa [e] using h1
  let D_body : EmbeddedDisc2D := {
    φ := e
    φ_inv := g
    openImg := U₀
    isOpen_img := hU₀_open
    cd_φ := by
      have he4_cd : ContDiffOn ℝ ∞ e4 e4.source :=
        contMDiffOn_iff_contDiffOn.mp (contMDiffOn_of_mem_maximalAtlas he4_atlas)
      have hinc : ContDiff ℝ ∞ (fun u : Euc 2 => euc2ProdToEuc4 (u, 0)) :=
        euc4ProdCLE.symm.contDiff.comp (contDiff_id.prodMk contDiff_const)
      exact (contDiff_fst.comp euc4ProdCLE.contDiff).comp_contDiffOn
        (he4_cd.comp hinc.contDiffOn he4_src)
    cd_inv := hg_cd_pre.mono hU₀_pre
    maps_to := by
      ext x; constructor
      · rintro ⟨u, hu, rfl⟩; exact he_mem_U₀ u hu
      · intro hx; exact ⟨g x, hx.2, he_right x hx⟩
    left_inv := he_left
    right_inv := he_right }
  have hD_sub : D_body.disc ⊆ Metric.ball (0 : Euc 2) (7 / 16) := by
    rintro x ⟨u, hu, rfl⟩
    exact (he_mem_U₀ u (Metric.closedBall_subset_ball (by norm_num) hu)).1.1
  have hD_bodyModel : ∀ x : ClosedD2, x.1 ∈ D_body.disc →
      W₀.core x ∈ C.scaledEmbed '' swarmV5SealBodyModelDisc := by
    rintro x ⟨u, hu, hux⟩
    have hu2 : u ∈ Metric.ball (0 : Euc 2) 2 := Metric.closedBall_subset_ball (by norm_num) hu
    have hxU : x.1 ∈ U₀ := hux ▸ he_mem_U₀ u hu2
    have hgx : g x.1 = u := by rw [← hux]; exact D_body.left_inv u hu2
    refine ⟨qPt u, ⟨(hqPt_props u hu2).1, ?_⟩, ?_⟩
    · change (1 + r_eff * u 0 - 1) ^ 2 + (1 + r_eff * u 1 - 1) ^ 2 ≤ (9 / 64 : ℝ) ^ 2
      have husq : u 0 ^ 2 + u 1 ^ 2 ≤ 1 := by
        have h := sq_le_sq' (by linarith [norm_nonneg u]) (mem_closedBall_zero_iff.mp hu)
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
        simpa [Real.norm_eq_abs, sq_abs] using h
      have h1 : (1 + r_eff * u 0 - 1) ^ 2 + (1 + r_eff * u 1 - 1) ^ 2 = r_eff ^ 2 * (u 0 ^ 2 + u 1 ^ 2) := by ring
      rw [h1]; nlinarith [sq_nonneg r_eff]
    · rw [← discCoreMap4D_eq_core W₀ x, (hU₀_qPt x.1 hxU).2, hgx]
  refine ⟨D_body, hD_sub, ?_, ?_, ?_⟩
  · intro x hx_lt hx_bp
    have hWeq : (m2.W' l).core x = W₀.core x := m2.hW'_own_bodyPunc l x hx_bp
    rw [hWeq] at hx_bp
    have hx_mod : ∃ z ∈ swarmModelStage.toThickened.thickening ∪ Set.range swarmModelPuncture.framing,
        C.scaledEmbed z = W₀.core x := by
      rcases hx_bp with hB | hP
      · rw [fb.B.S3.pkg.lift_eq_canonical l] at hB
        obtain ⟨z, hz, hze⟩ := hB; exact ⟨z, Or.inl hz, hze⟩
      · rcases hP with ⟨p, hpe⟩; rw [fb.B.S3.pkg.lift_eq_canonical l] at hpe
        exact ⟨swarmModelPuncture.framing p, Or.inr ⟨p, rfl⟩, hpe⟩
    obtain ⟨z, hz_bp, hze⟩ := hx_mod
    have hz4 : z ∈ Metric.ball (0 : Euc4) 4 := by
      rcases hz_bp with hB | hP
      · exact Metric.ball_subset_ball (by norm_num) (swarmModelStage_thickening_subset_ball2 hB)
      · rcases hP with ⟨p, rfl⟩
        have hmem2 : C.scaledEmbed (swarmModelPuncture.framing p) ∈ C.scaledEmbed '' Metric.ball (0 : Euc4) 2 := by
          apply (fb.B.S3.pkg.lift l).puncture_in_ball2
          rw [fb.B.S3.pkg.lift_eq_canonical l]; exact ⟨p, rfl⟩
        obtain ⟨z', hz'2, hz'eq⟩ := hmem2
        have hzeq : swarmModelPuncture.framing p = z' :=
          hC_inj4 (swarmW05_puncture_subset_closedBall4 ⟨p, rfl⟩)
            (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) hz'2)) hz'eq.symm
        exact hzeq ▸ Metric.ball_subset_ball (by norm_num) hz'2
    have hzQ : z ∈ DiffTop.ModelWhitneyQuarter :=
      fb.Q.hQNF_own_sub l x z (Metric.ball_subset_closedBall hz4) hze.symm
    have hz_sq : (z 0 - 1) ^ 2 + (z 2 - 1) ^ 2 ≤ 1 / 2048 :=
      (swarmV5Seal_modelBody_inter_quarter_iff hzQ h1010_mem).mp hz_bp
    let u : Euc 2 := WithLp.toLp 2 ![r_eff⁻¹ * (z 0 - 1), r_eff⁻¹ * (z 2 - 1)]
    have hu_cl : u ∈ ClosedD2 := by
      rw [mem_closedBall_zero_iff]
      have husq : ‖u‖ ^ 2 ≤ 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [u, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
        have : (r_eff⁻¹ * (z 0 - 1)) ^ 2 + (r_eff⁻¹ * (z 2 - 1)) ^ 2 =
            ((z 0 - 1) ^ 2 + (z 2 - 1) ^ 2) / r_eff ^ 2 := by field_simp [hreff_pos.ne']
        rw [this, div_le_one (sq_pos_of_pos hreff_pos)]; linarith
      nlinarith [norm_nonneg u]
    have hgx : g x.1 = u := by
      have hcz : cInv (discCoreMap4D W₀ x.1) = z := by
        rw [discCoreMap4D_eq_core W₀ x, ← hze]; exact hcInv_left z hz4
      ext i; fin_cases i <;> simp [g, u, hcz]
    have hxU : x.1 ∈ U₀ :=
      ⟨⟨mem_ball_zero_iff.mpr hx_lt, ⟨z, hz4, hze.trans (discCoreMap4D_eq_core W₀ x).symm⟩⟩,
        by rw [mem_preimage, hgx]; exact Metric.closedBall_subset_ball (by norm_num) hu_cl⟩
    exact ⟨u, hu_cl, by rw [← hgx]; exact D_body.right_inv x.1 hxU⟩
  · intro hxs
    obtain ⟨z, ⟨hzQ, hz_sq⟩, hze⟩ := hD_bodyModel x_sym' hxs
    have hWeq : (m2.W' l).core x_sym' = W₀.core x_sym' := m2.hW'_bodyDisc_eq l x_sym' ⟨z, ⟨hzQ, hz_sq⟩, hze⟩
    obtain ⟨u, hu_cl, hux⟩ := hxs
    have hu2 : u ∈ Metric.ball (0 : Euc 2) 2 := Metric.closedBall_subset_ball (by norm_num) hu_cl
    have hxU : x_sym'.1 ∈ U₀ := hux ▸ he_mem_U₀ u hu2
    have hgx : g x_sym'.1 = u := by rw [← hux]; exact D_body.left_inv u hu2
    have hqeq : C.scaledEmbed (qPt u) = C.scaledEmbed z_s := by
      rw [← hgx, ← (hU₀_qPt x_sym'.1 hxU).2, discCoreMap4D_eq_core W₀ x_sym', ← hWeq, hxsym_hit, hzs_eq]
    have hqz : qPt u = z_s :=
      hC_inj4 (Metric.ball_subset_closedBall (hqPt_props u hu2).2.1) hzs4 hqeq
    have husq : u 0 ^ 2 + u 1 ^ 2 ≤ 1 := by
      have h := sq_le_sq' (by linarith [norm_nonneg u]) (mem_closedBall_zero_iff.mp hu_cl)
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
      simpa [Real.norm_eq_abs, sq_abs] using h
    have hdist_eq : (z_s 0 - 1) ^ 2 + (z_s 2 - 1) ^ 2 = r_eff ^ 2 * (u 0 ^ 2 + u 1 ^ 2) := by
      rw [← hqz]; change (1 + r_eff * u 0 - 1) ^ 2 + (1 + r_eff * u 1 - 1) ^ 2 = _; ring
    nlinarith [sq_nonneg r_eff]
  · intro x hx
    have hbm := hD_bodyModel x hx
    refine ⟨m2.hW'_bodyDisc_eq l x hbm, ?_⟩
    obtain ⟨z, ⟨hzQ, hz_sq⟩, hze⟩ := hbm
    refine ⟨z, ?_, hze⟩
    rw [mem_closedBall_zero_iff]
    have hsq : ‖z‖ ^ 2 ≤ 16 := by
      have h0 : z 0 ≤ 2 := by nlinarith [sq_nonneg (z 2 - 1)]
      have h2 : z 2 ≤ 2 := by nlinarith [sq_nonneg (z 0 - 1)]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp only [Real.norm_eq_abs, sq_abs, hzQ.2.1, hzQ.2.2.2]
      nlinarith [hzQ.1, hzQ.2.2.1]
    nlinarith [norm_nonneg z]


end BodyDiscCore

end Poincare4DModern.Core
