import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney09C_Part6A1_QNFAndSymScale4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney12_ThinFToSeal_CapsAndClause64D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #2 Final Assembly (Part 6A2) — Scale `3/5` Clearances, Universal Core Box & Raw Aux Meridians

Builds the self-contained `s = 3 / 5` rescaled symmetric corner chart `swarmW09CSymChart35`
atop `SwarmW09CStage3BundleWithQNF` (`Part6A1`) with:
1. Universal `ε`-independent compact core box `swarmW09CSymCoreUnivBox ⊂ Metric.ball 0 2`
   disjoint from `PlaneA ∪ PlaneB` and containing `symModel ε η (q, w)` for ALL
   `0 < ε ≤ 1 / 64`, `0 ≤ η ≤ 1 / 128`, `1 / 128 ≤ symRadSqB q`, `1 / 128 ≤ symRadSqA q`.
2. Global body, puncture, canonical raw-meridian, outer-collar, and Whitney-band (`7/16 ≤ ‖p.1‖`)
   clearances for `symModel ε η`, `symFlatMeridian{A,B} (1/16)`, `K_rib`, and `symHitPole`.
3. Flat raw auxiliary meridians `swarmW09CSymRawMerA` and `swarmW09CSymRawMerB` inside
   `swarmW09CSymChart35`, with injectivity, `bij_fderiv`, unique transverse sheet hits on `F'`
   avoiding all double points and all strip boxes `swarmW04HStripDiffeo ... '' {δ_s}`, and global
   Whitney-core disjointness.
4. Unique transverse Whitney intersection `x_sym k` (`0 < ‖x_sym k‖ < 7/16`) at `symHitPole`.

All results use strictly standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators RealInnerProductSpace

section Sym35Geometry

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Scale factor `3 / 5` for the auxiliary symmetric contraction corner chart. -/
def swarmW09CSymScale35 : ℝ := 3 / 5

/-- Fixed normal-framing radius `1 / 16` for the flat raw auxiliary meridians. -/
def swarmW09CSymEtaM : ℝ := 1 / 16

/-- Rescaled `SmoothChart4D M K` (`scale = (3 / 5) * C.scale`). -/
def swarmW09CSymChart35 (C : SmoothChart4D M K) : SmoothChart4D M K where
  e := C.e
  e_mem_atlas := C.e_mem_atlas
  center := C.center
  radius := C.radius
  radius_pos := C.radius_pos
  scale := swarmW09CSymScale35 * C.scale
  scale_pos := mul_pos (by norm_num [swarmW09CSymScale35]) C.scale_pos
  closedBall_subset_target := C.closedBall_subset_target
  disjoint_K := C.disjoint_K

omit [SecondCountableTopology M] in
lemma swarmW09CSymChart35_scale_four {C : SmoothChart4D M K} (hR : 4 * C.scale < C.radius) :
    4 * (swarmW09CSymChart35 C).scale < (swarmW09CSymChart35 C).radius := by
  change 4 * ((3 / 5 : ℝ) * C.scale) < C.radius
  linarith [C.scale_pos]

omit [SecondCountableTopology M] in
lemma swarmW09CSymChart35_scaledEmbed_eq (C : SmoothChart4D M K) (z : Euc4) :
    (swarmW09CSymChart35 C).scaledEmbed z = C.scaledEmbed (swarmW09CSymScale35 • z) := by
  unfold SmoothChart4D.scaledEmbed SmoothChart4D.scaledAffine swarmW09CSymChart35
  simp [smul_smul, mul_comm]

omit [SecondCountableTopology M] in
lemma swarmW09CSymChart35_imgBall_eq (C : SmoothChart4D M K) :
    (swarmW09CSymChart35 C).imgBall = C.imgBall := rfl

lemma swarmW09C_sym35_mem_closedBall4 {z : Euc4} (hz : z ∈ Metric.closedBall (0 : Euc4) 2) :
    swarmW09CSymScale35 • z ∈ Metric.closedBall (0 : Euc4) 4 := by
  rw [mem_closedBall_zero_iff] at hz ⊢
  rw [norm_smul, Real.norm_of_nonneg (by norm_num [swarmW09CSymScale35])]
  unfold swarmW09CSymScale35; linarith

lemma swarmW09C_sym35_ball2_norm_lt {z : Euc4} (hz : z ∈ Metric.ball (0 : Euc4) 2) :
    ‖swarmW09CSymScale35 • z‖ < 6 / 5 := by
  rw [mem_ball_zero_iff] at hz
  rw [norm_smul, Real.norm_of_nonneg (by norm_num [swarmW09CSymScale35])]
  unfold swarmW09CSymScale35; linarith

private lemma swarmW09C_fstCLM_norm_sq (z : Euc4) :
    ‖euc4FstCLM z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [euc4FstCLM, euc4ToEuc2Prod, mkEuc2, Real.norm_eq_abs, sq_abs]

private lemma swarmW09C_sndCLM_norm_sq (z : Euc4) :
    ‖euc4SndCLM z‖ ^ 2 = z 2 ^ 2 + z 3 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [euc4SndCLM, euc4ToEuc2Prod, mkEuc2, Real.norm_eq_abs, sq_abs]

private lemma swarmW09C_euc4_norm_sq_split (z : Euc4) :
    ‖z‖ ^ 2 = ‖euc4FstCLM z‖ ^ 2 + ‖euc4SndCLM z‖ ^ 2 := by
  rw [swarmW09C_fstCLM_norm_sq, swarmW09C_sndCLM_norm_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp [Real.norm_eq_abs, sq_abs]; ring

private lemma swarmW09C_torusThickMap_twist_norm_gt {a b v : Euc 2}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hv : ‖v‖ ≤ 1) :
    (6 / 5 : ℝ) < ‖swarmPsiShift (a4CliffordTwist (torusThickMap a b v))‖ := by
  have hv0 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv)
  have hv1 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv)
  have htw := a4CliffordTwist_torusThickMap ha hb
    (abs_lt.mpr ⟨by linarith [hv0.1], by linarith [hv0.2]⟩)
    (abs_lt.mpr ⟨by linarith [hv1.1], by linarith [hv1.2]⟩)
  have hsh := swarmPsiShift_norms (a4CliffordTwist (torusThickMap a b v))
  have hr1 : (15 / 16 : ℝ) ≤ 1 + (v 0 + v 1) / 64 := by linarith [hv0.1, hv1.1]
  have hr2 : (15 / 16 : ℝ) ≤ 1 + (v 0 - v 1) / 64 := by linarith [hv0.1, hv1.2]
  have hn1 : ‖euc4FstCLM (a4CliffordTwist (torusThickMap a b v))‖ = 1 + (v 0 + v 1) / 64 := by
    rw [htw]; change ‖(euc4ToEuc2Prod _).1‖ = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, norm_neg, ha, mul_one,
      Real.norm_of_nonneg (by linarith)]
  have hn2 : ‖euc4SndCLM (a4CliffordTwist (torusThickMap a b v))‖ = 1 + (v 0 - v 1) / 64 := by
    rw [htw]; change ‖(euc4ToEuc2Prod _).2‖ = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, norm_neg, hb, mul_one,
      Real.norm_of_nonneg (by linarith)]
  have h1 : (15 / 16 : ℝ) ≤ ‖euc4FstCLM (swarmPsiShift (a4CliffordTwist (torusThickMap a b v)))‖ := by
    rw [hsh.1, hn1]; exact hr1
  have h2 : (15 / 16 : ℝ) ≤ ‖euc4SndCLM (swarmPsiShift (a4CliffordTwist (torusThickMap a b v)))‖ := by
    rw [hsh.2, hn2]; exact hr2
  have hsq := swarmW09C_euc4_norm_sq_split (swarmPsiShift (a4CliffordTwist (torusThickMap a b v)))
  nlinarith [norm_nonneg (swarmPsiShift (a4CliffordTwist (torusThickMap a b v)))]

/-- Every point of `swarmModelStage.toThickened.thickening` has Euclidean norm `> 6 / 5`. -/
lemma swarmW09C_modelStage_thickening_norm_gt {z : Euc4}
    (hz : z ∈ swarmModelStage.toThickened.thickening) :
    (6 / 5 : ℝ) < ‖z‖ := by
  rcases hz with ⟨w, hw, rfl⟩
  change (6 / 5 : ℝ) < ‖swarmPsiShift w‖
  rw [a4ModelStage.thickening_eq] at hw
  rcases hw with ⟨_, ⟨q, hq, rfl⟩, rfl⟩ | hU
  · have hq1_ge : (1 / 16 : ℝ) ≤ ‖(q.1 : Euc 2)‖ := by
      have h0 := hq (0 : Fin 1)
      have hc : punctureCenter 1 (0 : Fin 1) = 0 := by ext i; fin_cases i <;> simp [punctureCenter]
      have hr : punctureRadius 1 = 1 / 16 := by unfold punctureRadius; norm_num
      simpa [hc, hr] using h0
    let invq := EuclideanGeometry.inversion (0 : Euc2) (1 / 8) (q.1 : Euc 2)
    have hinv_norm : ‖invq‖ = (1 / 64 : ℝ) / ‖(q.1 : Euc 2)‖ := by
      dsimp only [invq]
      have h := EuclideanGeometry.dist_inversion_center (0 : Euc2) (q.1 : Euc 2) (1 / 8 : ℝ)
      rw [dist_zero_right, dist_zero_right, show (1 / 8 : ℝ) ^ 2 = 1 / 64 by norm_num] at h
      exact h
    have hinv_le : ‖invq‖ ≤ 1 / 4 := by rw [hinv_norm, div_le_iff₀ (by linarith)]; linarith
    have hi0 : |invq 0| ≤ 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le invq 0).trans (by linarith)
    have hi1 : |invq 1| ≤ 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le invq 1).trans (by linarith)
    have hbm : a4ModelStage.baseMap (handleToEuc4 q) =
        a4CliffordTwist (torusThickMap (chordS1 (invq 0)) (chordS1 (invq 1)) (q.2 : Euc 2)) := by
      have hfst : euc4FstCLM (euc2ProdToEuc4 (q.1.1, q.2.1)) = q.1.1 := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (q.1.1, q.2.1))).1 = q.1.1; simp
      have hsnd : euc4SndCLM (euc2ProdToEuc4 (q.1.1, q.2.1)) = q.2.1 := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (q.1.1, q.2.1))).2 = q.2.1; simp
      have h1 : a4ModelStage.baseMap (handleToEuc4 q) =
          a4CliffordTwist (torusChordMap (euc2ProdToEuc4
            (EuclideanGeometry.inversion (0 : Euc2) (1 / 8) (euc4FstCLM (euc2ProdToEuc4 (q.1.1, q.2.1))),
             euc4SndCLM (euc2ProdToEuc4 (q.1.1, q.2.1))))) := rfl
      rw [h1, hfst, hsnd]; rfl
    rw [hbm]
    exact swarmW09C_torusThickMap_twist_norm_gt (norm_chordS1 hi0) (norm_chordS1 hi1)
      (mem_closedBall_zero_iff.mp q.2.2)
  · rcases mem_iUnion.mp hU with ⟨_, _, ⟨⟨⟨θ, φ⟩, v⟩, _, rfl⟩, rfl⟩
    exact swarmW09C_torusThickMap_twist_norm_gt (mem_sphere_zero_iff_norm.mp θ.2)
      (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)

/-- Every point of `Set.range swarmModelPuncture.framing` has Euclidean norm `> 6 / 5`. -/
lemma swarmW09C_modelPuncture_norm_gt {z : Euc4}
    (hz : z ∈ Set.range swarmModelPuncture.framing) :
    (6 / 5 : ℝ) < ‖z‖ := by
  rcases hz with ⟨p, rfl⟩
  change (6 / 5 : ℝ) < ‖swarmModelPunctureExt (handleToEuc4 p)‖
  rw [swarmModelPunctureExt_eq_a4]
  change (6 / 5 : ℝ) < ‖swarmPsiShift (a4ModelPunctureExt (handleToEuc4 p))‖
  rw [a4ModelPunctureExt_eq_twist]
  have hx := mem_closedBall_zero_iff.mp p.1.2
  have hq0 : |((1 / 64 : ℝ) • (p.1 : Euc 2)) 0| ≤ 2 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1 : Euc 2) 0).trans hx
    simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 64)]
    linarith
  have hq1 : |((1 / 64 : ℝ) • (p.1 : Euc 2)) 1| ≤ 2 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1 : Euc 2) 1).trans hx
    simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 64)]
    linarith
  have hch : torusChordMap (euc2ProdToEuc4 ((1 / 64 : ℝ) • (p.1 : Euc 2), (p.2 : Euc 2))) =
      torusThickMap (chordS1 (((1 / 64 : ℝ) • (p.1 : Euc 2)) 0))
        (chordS1 (((1 / 64 : ℝ) • (p.1 : Euc 2)) 1)) (p.2 : Euc 2) := rfl
  rw [hch]
  exact swarmW09C_torusThickMap_twist_norm_gt (norm_chordS1 hq0) (norm_chordS1 hq1)
    (mem_closedBall_zero_iff.mp p.2.2)

/-- `swarmW09CSymChart35 '' ball 0 2` is disjoint from ALL canonical bodies and punctures
(including `l = k`!). -/
theorem swarmW09C_sym35_ball2_disj_body_puncture
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (B : SwarmW12PreparedStage3Bundle η_fill P A) (k l : B.S3.S.κ) :
    Disjoint ((swarmW09CSymChart35 (B.S3.pkg.CC.chart k).chart).scaledEmbed '' Metric.ball (0 : Euc4) 2)
      ((B.S3.pkg.lift l).model.toThickened.thickening ∪
        Set.range (B.S3.pkg.lift l).punctureCap.disc.framing) := by
  by_cases hkl : k = l
  · subst hkl
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hBP
    rw [swarmW09CSymChart35_scaledEmbed_eq] at hBP
    have hInj := (B.S3.pkg.CC.chart k).chart.scaledEmbed_injOn (B.S3.pkg.CC.chart k).scale_four.le
    have hz4 : swarmW09CSymScale35 • z ∈ Metric.closedBall (0 : Euc4) 4 :=
      swarmW09C_sym35_mem_closedBall4 (Metric.ball_subset_closedBall hz)
    have hzn : ‖swarmW09CSymScale35 • z‖ < 6 / 5 := swarmW09C_sym35_ball2_norm_lt hz
    rcases hBP with hBody | hPunc
    · have hB_eq : (B.S3.pkg.lift k).model.toThickened.thickening =
          (B.S3.pkg.CC.chart k).chart.scaledEmbed '' swarmModelStage.toThickened.thickening := by
        rw [B.S3.pkg.lift_eq_canonical k]; rfl
      rw [hB_eq] at hBody
      obtain ⟨w, hw, hEq⟩ := hBody
      have hzw : swarmW09CSymScale35 • z = w := hInj hz4 (swarmW05_body_subset_closedBall4 hw) hEq.symm
      rw [hzw] at hzn; linarith [swarmW09C_modelStage_thickening_norm_gt hw]
    · have hP_eq : Set.range (B.S3.pkg.lift k).punctureCap.disc.framing =
          (B.S3.pkg.CC.chart k).chart.scaledEmbed '' Set.range swarmModelPuncture.framing := by
        rw [B.S3.pkg.lift_eq_canonical k]
        ext y; constructor
        · rintro ⟨p, rfl⟩; exact ⟨_, ⟨p, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨p, rfl⟩, rfl⟩; exact ⟨p, rfl⟩
      rw [hP_eq] at hPunc
      obtain ⟨w, hw, hEq⟩ := hPunc
      have hzw : swarmW09CSymScale35 • z = w := hInj hz4 (swarmW05_puncture_subset_closedBall4 hw) hEq.symm
      rw [hzw] at hzn; linarith [swarmW09C_modelPuncture_norm_gt hw]
  · refine (B.S3.pkg.CC.pairwise_disjoint hkl).mono ?_ (B.S3.pkg.body_and_puncture_subset_imgBall l)
    rintro _ ⟨z, hz, rfl⟩
    rw [swarmW09CSymChart35_scaledEmbed_eq]
    exact (B.S3.pkg.CC.chart k).chart.scaledEmbed_subset_imgBall (B.S3.pkg.CC.chart k).scale_four.le
      ⟨swarmW09CSymScale35 • z, swarmW09C_sym35_mem_closedBall4 (Metric.ball_subset_closedBall hz), rfl⟩

/-- `symFlatMeridianA (1/16)` at scale `3/5` lands strictly inside `Metric.ball 0 (7/8)`. -/
lemma swarmW09C_sym35_symFlatMerA_mem_ball_7_8 (p : StandardHandle) :
    swarmW09CSymScale35 • symFlatMeridianA swarmW09CSymEtaM p ∈ Metric.ball (0 : Euc4) (7 / 8) := by
  rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num [swarmW09CSymScale35])]
  have hu0 : |(p.1 : Euc 2) 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.1 0).trans (mem_closedBall_zero_iff.mp p.1.2)
  have hu1 : |(p.1 : Euc 2) 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.1 1).trans (mem_closedBall_zero_iff.mp p.1.2)
  have hw0 : |(p.2 : Euc 2) 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 0).trans (mem_closedBall_zero_iff.mp p.2.2)
  have hw1 : |(p.2 : Euc 2) 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 1).trans (mem_closedBall_zero_iff.mp p.2.2)
  have hsq : ‖symFlatMeridianA swarmW09CSymEtaM p‖ ^ 2 < 5 / 4 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [symFlatMeridianA, swarmW09CSymEtaM, Real.norm_eq_abs, sq_abs,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h0 := abs_le.mp hu0; have h1 := abs_le.mp hu1
    have h2 := abs_le.mp hw0; have h3 := abs_le.mp hw1
    nlinarith [sq_nonneg (p.1.1 0), sq_nonneg (p.1.1 1), sq_nonneg (p.2.1 0), sq_nonneg (p.2.1 1)]
  unfold swarmW09CSymScale35
  nlinarith [norm_nonneg (symFlatMeridianA swarmW09CSymEtaM p)]

/-- `symFlatMeridianB (1/16)` at scale `3/5` lands strictly inside `Metric.ball 0 (7/8)`. -/
lemma swarmW09C_sym35_symFlatMerB_mem_ball_7_8 (p : StandardHandle) :
    swarmW09CSymScale35 • symFlatMeridianB swarmW09CSymEtaM p ∈ Metric.ball (0 : Euc4) (7 / 8) := by
  rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num [swarmW09CSymScale35])]
  have hu0 : |(p.1 : Euc 2) 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.1 0).trans (mem_closedBall_zero_iff.mp p.1.2)
  have hu1 : |(p.1 : Euc 2) 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.1 1).trans (mem_closedBall_zero_iff.mp p.1.2)
  have hw0 : |(p.2 : Euc 2) 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 0).trans (mem_closedBall_zero_iff.mp p.2.2)
  have hw1 : |(p.2 : Euc 2) 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 1).trans (mem_closedBall_zero_iff.mp p.2.2)
  have hsq : ‖symFlatMeridianB swarmW09CSymEtaM p‖ ^ 2 < 5 / 4 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [symFlatMeridianB, swarmW09CSymEtaM, Real.norm_eq_abs, sq_abs,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h0 := abs_le.mp hu0; have h1 := abs_le.mp hu1
    have h2 := abs_le.mp hw0; have h3 := abs_le.mp hw1
    nlinarith [sq_nonneg (p.1.1 0), sq_nonneg (p.1.1 1), sq_nonneg (p.2.1 0), sq_nonneg (p.2.1 1)]
  unfold swarmW09CSymScale35
  nlinarith [norm_nonneg (symFlatMeridianB swarmW09CSymEtaM p)]

lemma swarmW09C_symFlatMerA_mem_ball2 (p : StandardHandle) :
    symFlatMeridianA swarmW09CSymEtaM p ∈ Metric.ball (0 : Euc4) 2 := by
  have h := mem_ball_zero_iff.mp (swarmW09C_sym35_symFlatMerA_mem_ball_7_8 p)
  rw [norm_smul, Real.norm_of_nonneg (by norm_num [swarmW09CSymScale35])] at h
  rw [mem_ball_zero_iff]; unfold swarmW09CSymScale35 at h; linarith

lemma swarmW09C_symFlatMerB_mem_ball2 (p : StandardHandle) :
    symFlatMeridianB swarmW09CSymEtaM p ∈ Metric.ball (0 : Euc4) 2 := by
  have h := mem_ball_zero_iff.mp (swarmW09C_sym35_symFlatMerB_mem_ball_7_8 p)
  rw [norm_smul, Real.norm_of_nonneg (by norm_num [swarmW09CSymScale35])] at h
  rw [mem_ball_zero_iff]; unfold swarmW09CSymScale35 at h; linarith

/-- Coordinate perturbation bound `|symModel ε η (q, w) i - symCore ε q i| ≤ 3 * η`
(and `≤ 2 * η` on coordinates 1 and 3 where `symN2 = 0`). -/
lemma swarmW09C_symModel_coord_diff {ε η : ℝ} (hη0 : 0 ≤ η)
    (q : SphereS2) {w : Euc 2} (hw : ‖w‖ ≤ 1) (i : Fin 4) :
    |symModel ε η (q.1, w) i - symCore ε q.1 i| ≤ 3 * η ∧
    ((i = 1 ∨ i = 3) → |symModel ε η (q.1, w) i - symCore ε q.1 i| ≤ 2 * η) := by
  have hsq := sphereS2_coord_sq_sum q
  have hw0 : |w 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 0).trans hw
  have hw1 : |w 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 1).trans hw
  have hN1_bound : |symN1 q.1 i| ≤ 2 := by
    have htz := symBn_bounds (q.1 2)
    have hty := symBn_bounds (q.1 1)
    have hle : symBn (q.1 2) + symBn (q.1 1) ≤ 1 := by
      by_cases hzm : 23 / 32 ≤ |q.1 2|
      · rw [symBn_eq_zero (sphereS2_y_small_of_z_ge hzm).le]; linarith
      · have hzm' : |q.1 2| < 23 / 32 := lt_of_not_ge hzm
        rw [symBn_eq_zero hzm'.le]; linarith
    have hcoef : |1 - symBn (q.1 2) - symBn (q.1 1)| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have hx_le : |q.1 0| ≤ 1 := abs_le_of_sq_le zero_le_one (by nlinarith [sq_nonneg (q.1 1), sq_nonneg (q.1 2)])
    have hy_le : |q.1 1| ≤ 1 := abs_le_of_sq_le zero_le_one (by nlinarith [sq_nonneg (q.1 0), sq_nonneg (q.1 2)])
    have hz_le : |q.1 2| ≤ 1 := abs_le_of_sq_le zero_le_one (by nlinarith [sq_nonneg (q.1 0), sq_nonneg (q.1 1)])
    fin_cases i
    · change |(1 - symBn (q.1 2) - symBn (q.1 1)) * q.1 0| ≤ 2
      rw [abs_mul]; nlinarith [abs_nonneg (q.1 0)]
    · change |(1 - symBn (q.1 2) - symBn (q.1 1)) * q.1 2 + symBn (q.1 2) * symSign (q.1 2)| ≤ 2
      calc _ ≤ |(1 - symBn (q.1 2) - symBn (q.1 1)) * q.1 2| + |symBn (q.1 2) * symSign (q.1 2)| := abs_add_le _ _
        _ = |1 - symBn (q.1 2) - symBn (q.1 1)| * |q.1 2| + symBn (q.1 2) := by
            rw [abs_mul, abs_mul (symBn _), abs_of_nonneg htz.1, abs_symSign, mul_one]
        _ ≤ 2 := by nlinarith [abs_nonneg (q.1 2)]
    · change |(1 - symBn (q.1 2) - symBn (q.1 1)) * q.1 0| ≤ 2
      rw [abs_mul]; nlinarith [abs_nonneg (q.1 0)]
    · change |(1 - symBn (q.1 2) - symBn (q.1 1)) * q.1 1 + symBn (q.1 1) * symSign (q.1 1)| ≤ 2
      calc _ ≤ |(1 - symBn (q.1 2) - symBn (q.1 1)) * q.1 1| + |symBn (q.1 1) * symSign (q.1 1)| := abs_add_le _ _
        _ = |1 - symBn (q.1 2) - symBn (q.1 1)| * |q.1 1| + symBn (q.1 1) := by
            rw [abs_mul, abs_mul (symBn _), abs_of_nonneg hty.1, abs_symSign, mul_one]
        _ ≤ 2 := by nlinarith [abs_nonneg (q.1 1)]
  have hN2_bound : |symN2 q.1 i| ≤ 1 := by
    have htz := symBn_bounds (q.1 2); have hty := symBn_bounds (q.1 1)
    fin_cases i
    · change |1 - symBn (q.1 1)| ≤ 1; rw [abs_le]; constructor <;> linarith
    · change |(0 : ℝ)| ≤ 1; norm_num
    · change |-(1 - symBn (q.1 2))| ≤ 1; rw [abs_neg, abs_le]; constructor <;> linarith
    · change |(0 : ℝ)| ≤ 1; norm_num
  have heq : symModel ε η (q.1, w) i - symCore ε q.1 i =
      (η * w 0) * symN2 q.1 i + (η * w 1) * symN1 q.1 i := by simp [symModel]; ring
  have h1 : |symModel ε η (q.1, w) i - symCore ε q.1 i| ≤
      η * |w 0| * |symN2 q.1 i| + η * |w 1| * |symN1 q.1 i| := by
    rw [heq]
    calc |(η * w 0) * symN2 q.1 i + (η * w 1) * symN1 q.1 i|
        ≤ |(η * w 0) * symN2 q.1 i| + |(η * w 1) * symN1 q.1 i| := abs_add_le _ _
      _ = η * |w 0| * |symN2 q.1 i| + η * |w 1| * |symN1 q.1 i| := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hη0]
  have ht0 : η * |w 0| * |symN2 q.1 i| ≤ η := by
    nlinarith [mul_nonneg hη0 (abs_nonneg (w 0)), abs_nonneg (symN2 q.1 i)]
  have ht1 : η * |w 1| * |symN1 q.1 i| ≤ 2 * η := by
    nlinarith [mul_nonneg hη0 (abs_nonneg (w 1)), abs_nonneg (symN1 q.1 i)]
  refine ⟨by linarith, fun hi => ?_⟩
  have hN2z : symN2 q.1 i = 0 := by rcases hi with rfl | rfl <;> rfl
  rw [hN2z, abs_zero, mul_zero, zero_add] at h1
  linarith

/-- **Universal `ε`-independent compact core box** containing `symModel ε η (q, w)` for ALL
`0 < ε ≤ 1 / 64`, `0 ≤ η ≤ 1 / 128`, `1 / 128 ≤ symRadSqB q`, `1 / 128 ≤ symRadSqA q`, `‖w‖ ≤ 1`,
and 100% disjoint from `PlaneA ∪ PlaneB`! -/
def swarmW09CSymCoreUnivBox : Set Euc4 :=
  Metric.closedBall (0 : Euc4) (15 / 8) ∩
    {z : Euc4 | (1 / 64 ≤ |z 0| ∨ 1 / 64 ≤ |z 1|) ∧ (1 / 64 ≤ |z 2| ∨ 1 / 64 ≤ |z 3|)}

lemma swarmW09C_isCompact_symCoreUnivBox : IsCompact swarmW09CSymCoreUnivBox := by
  have hcl : IsClosed {z : Euc4 | (1 / 64 ≤ |z 0| ∨ 1 / 64 ≤ |z 1|) ∧ (1 / 64 ≤ |z 2| ∨ 1 / 64 ≤ |z 3|)} := by
    have hc : ∀ i : Fin 4, IsClosed {z : Euc4 | (1 / 64 : ℝ) ≤ |z i|} := fun i =>
      isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.abs
    exact ((hc 0).union (hc 1)).inter ((hc 2).union (hc 3))
  exact (isCompact_closedBall (0 : Euc4) (15 / 8)).inter_right hcl

lemma swarmW09C_symCoreUnivBox_subset_ball2 :
    swarmW09CSymCoreUnivBox ⊆ Metric.ball (0 : Euc4) 2 :=
  fun _ hz => Metric.closedBall_subset_ball (by norm_num : (15 / 8 : ℝ) < 2) hz.1

lemma swarmW09C_symCoreUnivBox_disj_planes :
    Disjoint swarmW09CSymCoreUnivBox (PlaneA ∪ PlaneB) := by
  rw [Set.disjoint_left]
  rintro z ⟨_, h01, h23⟩ (⟨h2, h3⟩ | ⟨h0, h1⟩)
  · rcases h23 with h | h <;> simp [h2, h3] at h <;> linarith
  · rcases h01 with h | h <;> simp [h0, h1] at h <;> linarith

lemma swarmW09C_symModel_mem_symCoreUnivBox {ε η : ℝ}
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 64) (hη0 : 0 ≤ η) (hη : η ≤ 1 / 128)
    (q : SphereS2) (hB : 1 / 128 ≤ symRadSqB q.1) (hA : 1 / 128 ≤ symRadSqA q.1)
    {w : Euc 2} (hw : ‖w‖ ≤ 1) :
    symModel ε η (q.1, w) ∈ swarmW09CSymCoreUnivBox := by
  have hdiff := fun i => swarmW09C_symModel_coord_diff (ε := ε) hη0 q hw i
  have hcore_sq := symCore_norm_sq_lt_three hε0 (hε.trans (by norm_num)) q
  have hcore_le : ‖symCore ε q.1‖ ≤ 175 / 100 := by
    nlinarith [norm_nonneg (symCore ε q.1)]
  have hpert_sq : ‖symModel ε η (q.1, w) - symCore ε q.1‖ ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    have d0 : |(symModel ε η (q.1, w) - symCore ε q.1) 0| ≤ 3 / 128 := by
      simpa [PiLp.sub_apply] using (hdiff 0).1.trans (by linarith)
    have d1 : |(symModel ε η (q.1, w) - symCore ε q.1) 1| ≤ 2 / 128 := by
      simpa [PiLp.sub_apply] using ((hdiff 1).2 (Or.inl rfl)).trans (by linarith)
    have d2 : |(symModel ε η (q.1, w) - symCore ε q.1) 2| ≤ 3 / 128 := by
      simpa [PiLp.sub_apply] using (hdiff 2).1.trans (by linarith)
    have d3 : |(symModel ε η (q.1, w) - symCore ε q.1) 3| ≤ 2 / 128 := by
      simpa [PiLp.sub_apply] using ((hdiff 3).2 (Or.inr rfl)).trans (by linarith)
    simp only [Real.norm_eq_abs, sq_abs]
    have s0 := sq_le_sq_of_abs_le d0; have s1 := sq_le_sq_of_abs_le d1
    have s2 := sq_le_sq_of_abs_le d2; have s3 := sq_le_sq_of_abs_le d3
    nlinarith
  have hpert : ‖symModel ε η (q.1, w) - symCore ε q.1‖ ≤ 1 / 16 := by
    nlinarith [norm_nonneg (symModel ε η (q.1, w) - symCore ε q.1)]
  have hball : symModel ε η (q.1, w) ∈ Metric.closedBall (0 : Euc4) (15 / 8) := by
    rw [mem_closedBall_zero_iff]
    have htr : ‖symModel ε η (q.1, w)‖ ≤ ‖symModel ε η (q.1, w) - symCore ε q.1‖ + ‖symCore ε q.1‖ := by
      simpa using norm_add_le (symModel ε η (q.1, w) - symCore ε q.1) (symCore ε q.1)
    linarith
  refine ⟨hball, ?_, ?_⟩
  · by_contra hnot
    push Not at hnot
    have hsqS := sphereS2_coord_sq_sum q
    have hc0 : |symCore ε q.1 0| < 5 / 128 := by
      have := abs_le.mp ((hdiff 0).1.trans (by linarith : 3 * η ≤ 3 / 128))
      have := abs_lt.mp hnot.1; rw [abs_lt]; constructor <;> linarith
    have hc1 : |symCore ε q.1 1| < 1 / 32 := by
      have := abs_le.mp (((hdiff 1).2 (Or.inl rfl)).trans (by linarith : 2 * η ≤ 1 / 64))
      have := abs_lt.mp hnot.2; rw [abs_lt]; constructor <;> linarith
    have hq2_le : |q.1 2| ≤ 13 / 16 := by
      by_contra hgt
      have hc0_eq : symCore ε q.1 0 = -1 := by simp [symCore, symB1_eq_one (le_of_not_ge hgt)]
      rw [hc0_eq] at hc0; norm_num at hc0
    have hq2 : |q.1 2| < 1 / 32 := by
      have : symCore ε q.1 1 = q.1 2 := by simp [symCore, symB2_eq_zero hq2_le]
      rwa [this] at hc1
    have hq0 : |q.1 0| < 5 / 128 := by
      have : symCore ε q.1 0 = q.1 0 := by simp [symCore, symB1_eq_zero (by linarith : |q.1 2| ≤ 3 / 4)]
      rwa [this] at hc0
    have s0 : q.1 0 ^ 2 < (5 / 128 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (q.1 0)]
    have s2 : q.1 2 ^ 2 < (1 / 32 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (q.1 2)]
    have hq1_ge : 7 / 8 ≤ |q.1 1| := by
      have h1sq : (7 / 8 : ℝ) ^ 2 ≤ q.1 1 ^ 2 := by nlinarith only [hsqS, s0, s2]
      rw [← sq_abs (q.1 1)] at h1sq; nlinarith only [h1sq, abs_nonneg (q.1 1)]
    have haxA : symAxisA (q.1 1) = 0 := by simp [symAxisA, symB2_eq_one hq1_ge]
    have hsqA : symRadSqA q.1 < 1 / 128 := by
      unfold symRadSqA; rw [haxA, sub_zero]; linarith
    linarith
  · by_contra hnot
    push Not at hnot
    have hsqS := sphereS2_coord_sq_sum q
    have hc2 : |symCore ε q.1 2| < 5 / 128 := by
      have := abs_le.mp ((hdiff 2).1.trans (by linarith : 3 * η ≤ 3 / 128))
      have := abs_lt.mp hnot.1; rw [abs_lt]; constructor <;> linarith
    have hc3 : |symCore ε q.1 3| < 1 / 32 := by
      have := abs_le.mp (((hdiff 3).2 (Or.inr rfl)).trans (by linarith : 2 * η ≤ 1 / 64))
      have := abs_lt.mp hnot.2; rw [abs_lt]; constructor <;> linarith
    have hq1_le : |q.1 1| ≤ 13 / 16 := by
      by_contra hgt
      have hc2_eq : symCore ε q.1 2 = -1 := by simp [symCore, symB1_eq_one (le_of_not_ge hgt)]
      rw [hc2_eq] at hc2; norm_num at hc2
    have hq1 : |q.1 1| < 1 / 32 := by
      have : symCore ε q.1 3 = q.1 1 := by simp [symCore, symB2_eq_zero hq1_le]
      rwa [this] at hc3
    have hq0 : |q.1 0| < 5 / 128 := by
      have : symCore ε q.1 2 = q.1 0 := by simp [symCore, symB1_eq_zero (by linarith : |q.1 1| ≤ 3 / 4)]
      rwa [this] at hc2
    have s0 : q.1 0 ^ 2 < (5 / 128 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (q.1 0)]
    have s1 : q.1 1 ^ 2 < (1 / 32 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (q.1 1)]
    have hq2_ge : 7 / 8 ≤ |q.1 2| := by
      have h2sq : (7 / 8 : ℝ) ^ 2 ≤ q.1 2 ^ 2 := by nlinarith only [hsqS, s0, s1]
      rw [← sq_abs (q.1 2)] at h2sq; nlinarith only [h2sq, abs_nonneg (q.1 2)]
    have haxB : symAxisB (q.1 2) = 0 := by simp [symAxisB, symB2_eq_one hq2_ge]
    have hsqB : symRadSqB q.1 < 1 / 128 := by
      unfold symRadSqB; rw [haxB, sub_zero]; linarith
    linarith

/-- `swarmModelMeridianA` has `‖euc4SndCLM z‖ > 31 / 32`, `swarmModelMeridianB` has `‖euc4FstCLM z‖ > 31 / 32`. -/
lemma swarmW09C_rawMerA_snd_gt (p : StandardHandle) :
    (31 / 32 : ℝ) < ‖euc4SndCLM (swarmModelMeridianA.framing p)‖ := by
  have hw1 : |(p.2 : Euc 2) 1 / 8| ≤ 1 / 8 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc 2) 1).trans (mem_closedBall_zero_iff.mp p.2.2)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  have hcos_gt : (1 / 2 : ℝ) < Real.cos ((p.2 : Euc 2) 1 / 8) - Real.sin ((p.2 : Euc 2) 1 / 8) := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := (p.2 : Euc 2) 1 / 8)
    have h2 := (abs_le.mp (Real.abs_sin_le_abs.trans hw1)).2
    have hsq : ((p.2 : Euc 2) 1 / 8) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg ((p.2 : Euc 2) 1 / 8)]
    linarith
  have hrot : ‖rotAngle2D (swarmShiftAngle ((p.2 : Euc 2) 0 / 8)) torusBaseE0‖ = 1 := by
    rw [norm_rotAngle2D]; simp [torusBaseE0, EuclideanSpace.norm_eq]
  change (31 / 32 : ℝ) < ‖(euc4ToEuc2Prod (swarmMeridianAExt (handleToEuc4 p))).2‖
  unfold swarmMeridianAExt
  simp only [handleToEuc4, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
    AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, hrot, mul_one,
    Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ 1 + (Real.cos ((p.2 : Euc 2) 1 / 8) - Real.sin ((p.2 : Euc 2) 1 / 8)) / 64)]
  linarith

lemma swarmW09C_rawMerB_fst_gt (p : StandardHandle) :
    (31 / 32 : ℝ) < ‖euc4FstCLM (swarmModelMeridianB.framing p)‖ := by
  have hcos := (abs_le.mp (Real.abs_cos_le_one ((p.2 : Euc 2) 1 / 8))).2
  have hw1 : |(p.2 : Euc 2) 1 / 8| ≤ 1 / 8 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc 2) 1).trans (mem_closedBall_zero_iff.mp p.2.2)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  have hsin_le : Real.sin ((p.2 : Euc 2) 1 / 8) ≤ 1 / 8 := (abs_le.mp (Real.abs_sin_le_abs.trans hw1)).2
  have hrot : ‖rotAngle2D (swarmShiftAngle ((p.2 : Euc 2) 0 / 8)) torusBaseE0‖ = 1 := by
    rw [norm_rotAngle2D]; simp [torusBaseE0, EuclideanSpace.norm_eq]
  change (31 / 32 : ℝ) < ‖(euc4ToEuc2Prod (swarmMeridianBExt (handleToEuc4 p))).1‖
  unfold swarmMeridianBExt
  simp only [handleToEuc4, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
    AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, hrot, mul_one,
    Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - (Real.cos ((p.2 : Euc 2) 1 / 8) + Real.sin ((p.2 : Euc 2) 1 / 8)) / 64)]
  linarith

/-- `symModel ε η (q, w)` avoids `swarmModelMeridianA` and `swarmModelMeridianB` at scale `3 / 5`
for ALL `0 < ε ≤ 1 / 4`, `0 ≤ η ≤ 1 / 64`, `‖w‖ ≤ 1`. -/
lemma swarmW09C_sym35_symModel_disj_rawMeridians {ε η : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4)
    (hη0 : 0 ≤ η) (hη : η ≤ 1 / 64) (q : SphereS2) {w : Euc 2} (hw : ‖w‖ ≤ 1) :
    swarmW09CSymScale35 • symModel ε η (q.1, w) ∉ Set.range swarmModelMeridianA.framing ∧
    swarmW09CSymScale35 • symModel ε η (q.1, w) ∉ Set.range swarmModelMeridianB.framing := by
  have hsq := sphereS2_coord_sq_sum q
  have hdiff : ∀ i : Fin 4, |symModel ε η (q.1, w) i - symCore ε q.1 i| ≤ 3 / 64 := fun i =>
    (swarmW09C_symModel_coord_diff hη0 q hw i).1.trans (by linarith)
  have hcore_le1 : ∀ i : Fin 4, |symCore ε q.1 i| ≤ 1 := fun i => by
    have hx_le : |q.1 0| ≤ 1 := abs_le_of_sq_le zero_le_one (by nlinarith [sq_nonneg (q.1 1), sq_nonneg (q.1 2)])
    have hy_le : |q.1 1| ≤ 1 := abs_le_of_sq_le zero_le_one (by nlinarith [sq_nonneg (q.1 0), sq_nonneg (q.1 2)])
    have hz_le : |q.1 2| ≤ 1 := abs_le_of_sq_le zero_le_one (by nlinarith [sq_nonneg (q.1 0), sq_nonneg (q.1 1)])
    have hcoord2 : ∀ t : ℝ, |t| ≤ 1 → |(1 - symB2 t) * t + ε * (symB2 t * symSign t)| ≤ 1 := fun t ht => by
      have hB2 := symB2_bounds t
      calc _ ≤ |(1 - symB2 t) * t| + |ε * (symB2 t * symSign t)| := abs_add_le _ _
        _ = (1 - symB2 t) * |t| + ε * symB2 t := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by linarith [hB2.2]), abs_of_pos hε0,
              abs_of_nonneg hB2.1, abs_symSign, mul_one]
        _ ≤ (1 - symB2 t) * 1 + 1 * symB2 t := by nlinarith [hB2.1, hB2.2]
        _ = 1 := by ring
    fin_cases i
    · have hB1 := symB1_bounds (q.1 2)
      change |(1 - symB1 (q.1 2)) * q.1 0 - symB1 (q.1 2)| ≤ 1
      calc _ ≤ |(1 - symB1 (q.1 2)) * q.1 0| + |symB1 (q.1 2)| := abs_sub _ _
        _ = (1 - symB1 (q.1 2)) * |q.1 0| + symB1 (q.1 2) := by
            rw [abs_mul, abs_of_nonneg (by linarith [hB1.2]), abs_of_nonneg hB1.1]
        _ ≤ 1 := by nlinarith [hB1.1, hB1.2]
    · exact hcoord2 (q.1 2) hz_le
    · have hB1 := symB1_bounds (q.1 1)
      change |(1 - symB1 (q.1 1)) * q.1 0 - symB1 (q.1 1)| ≤ 1
      calc _ ≤ |(1 - symB1 (q.1 1)) * q.1 0| + |symB1 (q.1 1)| := abs_sub _ _
        _ = (1 - symB1 (q.1 1)) * |q.1 0| + symB1 (q.1 1) := by
            rw [abs_mul, abs_of_nonneg (by linarith [hB1.2]), abs_of_nonneg hB1.1]
        _ ≤ 1 := by nlinarith [hB1.1, hB1.2]
    · exact hcoord2 (q.1 1) hy_le
  constructor
  · rintro ⟨p, hp⟩
    have hgt := swarmW09C_rawMerA_snd_gt p; rw [hp] at hgt
    have hpos2 : 0 < (swarmW09CSymScale35 • symModel ε η (q.1, w)) 2 :=
      hp ▸ (swarmModelMeridianA_framing_pos p).1
    have hm2_pos : 0 < symModel ε η (q.1, w) 2 := by
      change 0 < (3 / 5 : ℝ) * symModel ε η (q.1, w) 2 at hpos2; linarith
    have hc2_gt : -(3 / 64 : ℝ) < symCore ε q.1 2 := by linarith [(abs_le.mp (hdiff 2)).2]
    have hc23_sq : symCore ε q.1 2 ^ 2 + symCore ε q.1 3 ^ 2 ≤ 11 / 10 := by
      have hB1 := symB1_bounds (q.1 1)
      have hc3_le : symCore ε q.1 3 ^ 2 ≤ q.1 1 ^ 2 + 1 / 16 := by
        by_cases hy : |q.1 1| ≤ 13 / 16
        · have : symCore ε q.1 3 = q.1 1 := by simp [symCore, symB2_eq_zero hy]
          rw [this]; linarith
        · have hc2 : symCore ε q.1 2 = -1 := by simp [symCore, symB1_eq_one (le_of_not_ge hy)]
          linarith
      have hc2_le : symCore ε q.1 2 ^ 2 ≤ q.1 0 ^ 2 + 1 / 100 := by
        change ((1 - symB1 (q.1 1)) * q.1 0 - symB1 (q.1 1)) ^ 2 ≤ q.1 0 ^ 2 + 1 / 100
        rcases le_or_gt 0 ((1 - symB1 (q.1 1)) * q.1 0 - symB1 (q.1 1)) with hnn | hneg
        · have hle : (1 - symB1 (q.1 1)) * q.1 0 - symB1 (q.1 1) ≤ |q.1 0| := by
            nlinarith [abs_nonneg (q.1 0), hB1.1, hB1.2, le_abs_self (q.1 0)]
          have hsq' : ((1 - symB1 (q.1 1)) * q.1 0 - symB1 (q.1 1)) ^ 2 ≤ |q.1 0| ^ 2 := by
            nlinarith [abs_nonneg (q.1 0)]
          rw [sq_abs] at hsq'; linarith
        · have h1 : -((1 - symB1 (q.1 1)) * q.1 0 - symB1 (q.1 1)) < 3 / 64 := by
            change -(symCore ε q.1 2) < 3 / 64; linarith
          nlinarith [sq_nonneg (q.1 0)]
      nlinarith only [hsq, hc2_le, hc3_le, sq_nonneg (q.1 2)]
    have hnorm_sq : ‖euc4SndCLM (swarmW09CSymScale35 • symModel ε η (q.1, w))‖ ^ 2 =
        (3 / 5 : ℝ) ^ 2 * (symModel ε η (q.1, w) 2 ^ 2 + symModel ε η (q.1, w) 3 ^ 2) := by
      rw [swarmW09C_sndCLM_norm_sq]; simp [swarmW09CSymScale35]; ring
    have hd2 := abs_le.mp (hdiff 2); have hd3 := abs_le.mp (hdiff 3)
    have h12 := abs_le.mp (hcore_le1 2); have h13 := abs_le.mp (hcore_le1 3)
    have hmsq : symModel ε η (q.1, w) 2 ^ 2 + symModel ε η (q.1, w) 3 ^ 2 ≤ 3 / 2 := by
      nlinarith only [hc23_sq, hd2.1, hd2.2, hd3.1, hd3.2, h12.1, h12.2, h13.1, h13.2]
    nlinarith only [hgt, hnorm_sq, hmsq, norm_nonneg (euc4SndCLM (swarmW09CSymScale35 • symModel ε η (q.1, w)))]
  · rintro ⟨p, hp⟩
    have hgt := swarmW09C_rawMerB_fst_gt p; rw [hp] at hgt
    have hpos0 : 0 < (swarmW09CSymScale35 • symModel ε η (q.1, w)) 0 :=
      hp ▸ (swarmModelMeridianB_framing_pos p).1
    have hm0_pos : 0 < symModel ε η (q.1, w) 0 := by
      change 0 < (3 / 5 : ℝ) * symModel ε η (q.1, w) 0 at hpos0; linarith
    have hc0_gt : -(3 / 64 : ℝ) < symCore ε q.1 0 := by linarith [(abs_le.mp (hdiff 0)).2]
    have hc01_sq : symCore ε q.1 0 ^ 2 + symCore ε q.1 1 ^ 2 ≤ 11 / 10 := by
      have hB1 := symB1_bounds (q.1 2)
      have hc1_le : symCore ε q.1 1 ^ 2 ≤ q.1 2 ^ 2 + 1 / 16 := by
        by_cases hz : |q.1 2| ≤ 13 / 16
        · have : symCore ε q.1 1 = q.1 2 := by simp [symCore, symB2_eq_zero hz]
          rw [this]; linarith
        · have hc0 : symCore ε q.1 0 = -1 := by simp [symCore, symB1_eq_one (le_of_not_ge hz)]
          linarith
      have hc0_le : symCore ε q.1 0 ^ 2 ≤ q.1 0 ^ 2 + 1 / 100 := by
        change ((1 - symB1 (q.1 2)) * q.1 0 - symB1 (q.1 2)) ^ 2 ≤ q.1 0 ^ 2 + 1 / 100
        rcases le_or_gt 0 ((1 - symB1 (q.1 2)) * q.1 0 - symB1 (q.1 2)) with hnn | hneg
        · have hle : (1 - symB1 (q.1 2)) * q.1 0 - symB1 (q.1 2) ≤ |q.1 0| := by
            nlinarith [abs_nonneg (q.1 0), hB1.1, hB1.2, le_abs_self (q.1 0)]
          have hsq' : ((1 - symB1 (q.1 2)) * q.1 0 - symB1 (q.1 2)) ^ 2 ≤ |q.1 0| ^ 2 := by
            nlinarith [abs_nonneg (q.1 0)]
          rw [sq_abs] at hsq'; linarith
        · have h1 : -((1 - symB1 (q.1 2)) * q.1 0 - symB1 (q.1 2)) < 3 / 64 := by
            change -(symCore ε q.1 0) < 3 / 64; linarith
          nlinarith [sq_nonneg (q.1 0)]
      nlinarith only [hsq, hc0_le, hc1_le, sq_nonneg (q.1 1)]
    have hnorm_sq : ‖euc4FstCLM (swarmW09CSymScale35 • symModel ε η (q.1, w))‖ ^ 2 =
        (3 / 5 : ℝ) ^ 2 * (symModel ε η (q.1, w) 0 ^ 2 + symModel ε η (q.1, w) 1 ^ 2) := by
      rw [swarmW09C_fstCLM_norm_sq]; simp [swarmW09CSymScale35]; ring
    have hd0 := abs_le.mp (hdiff 0); have hd1 := abs_le.mp (hdiff 1)
    have h10 := abs_le.mp (hcore_le1 0); have h11 := abs_le.mp (hcore_le1 1)
    have hmsq : symModel ε η (q.1, w) 0 ^ 2 + symModel ε η (q.1, w) 1 ^ 2 ≤ 3 / 2 := by
      nlinarith only [hc01_sq, hd0.1, hd0.2, hd1.1, hd1.2, h10.1, h10.2, h11.1, h11.2]
    nlinarith only [hgt, hnorm_sq, hmsq, norm_nonneg (euc4FstCLM (swarmW09CSymScale35 • symModel ε η (q.1, w)))]

/-! ## Section 2: Exact `parabLensBdry4D`-Avoidance Box at Scale `3 / 5` -/

lemma swarmW09C_meridianNormalA_snd_lt : swarmMeridianNormalA 1 < 65 / 1024 := by
  have h1 : swarmMeridianNormalA 1 = (1 + 1 / 64 : ℝ) * Real.sin (1 / 16) := by
    simp [swarmMeridianNormalA, rotAngle2D, torusBaseE0]
  have hsin : Real.sin (1 / 16) < 1 / 16 := Real.sin_lt (by norm_num)
  rw [h1]; nlinarith

lemma swarmW09C_meridianNormalB_snd_lt : swarmMeridianNormalB 1 < 65 / 1024 := by
  have h1 : swarmMeridianNormalB 1 = (1 - 1 / 64 : ℝ) * Real.sin (1 / 16) := by
    simp [swarmMeridianNormalB, rotAngle2D, torusBaseE0]
  have hsin : Real.sin (1 / 16) < 1 / 16 := Real.sin_lt (by norm_num)
  rw [h1]; nlinarith

/-- Uniform collar radius bound `(setup.itemR k).r_e < (setup.itemC k).ε_c / 30`. -/
lemma swarmW09C_itemR_re_lt_div30
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (setup : SwarmW12CollarCornerSetup A) (k : setup.C.F.D.κ) :
    (setup.itemR k).r_e < (setup.itemC k).ε_c / 30 := by
  have hr1 := setup.hr_1 k false
  have hδ := setup.hδ_s_lt_merA k
  have hε0 := (setup.itemC k).hε_c_pos
  have hA := swarmW09C_meridianNormalA_snd_lt
  nlinarith

/-- Any `z ∈ Metric.ball 0 2` whose `3/5`-scaled image lies in `Metric.thickening r_e parabLensBdry4D`
(with `r_e < ε_c / 30`, `ε_c ≤ 1 / 64`) lies in the tiny box
`|z 1| < 1/10 ∧ |z 3| < 1/10 ∧ ((|z 0| < 1/5 ∧ -1/5 < z 2) ∨ (|z 2| < 1/5 ∧ -1/5 < z 0))`! -/
theorem swarmW09C_sym35_thickening_box {ε_c r_e : ℝ}
    (hε0 : 0 < ε_c) (hεle : ε_c ≤ 1 / 64) (hre : r_e < ε_c / 30)
    {z : Euc4} (hz : z ∈ Metric.ball (0 : Euc4) 2)
    (hth : close2CornerEmbedUnit true (ε_c • (swarmW09CSymScale35 • z)) ∈
      Metric.thickening r_e parabLensBdry4D) :
    |z 1| < 1 / 10 ∧ |z 3| < 1 / 10 ∧
      ((|z 0| < 1 / 5 ∧ -(1 / 5 : ℝ) < z 2) ∨ (|z 2| < 1 / 5 ∧ -(1 / 5 : ℝ) < z 0)) := by
  set w : Euc4 := ε_c • (swarmW09CSymScale35 • z)
  set y : Euc4 := close2CornerEmbedUnit true w
  have hw_norm : ‖w‖ < 6 / 5 * ε_c := by
    dsimp only [w]; rw [norm_smul, Real.norm_of_nonneg hε0.le]
    linarith [mul_lt_mul_of_pos_left (swarmW09C_sym35_ball2_norm_lt hz) hε0]
  have hw0_abs : |w 0| < 6 / 5 * ε_c := lt_of_le_of_lt (by simpa using PiLp.norm_apply_le w 0) hw_norm
  have hw2_abs : |w 2| < 6 / 5 * ε_c := lt_of_le_of_lt (by simpa using PiLp.norm_apply_le w 2) hw_norm
  obtain ⟨yb, hyb_mem, hyb_dist⟩ := Metric.mem_thickening_iff.mp hth
  have hdist_lt : ‖y - yb‖ < ε_c / 30 := by rw [dist_eq_norm] at hyb_dist; exact lt_trans hyb_dist hre
  have hcoord_lt : ∀ i : Fin 4, |y i - yb i| < ε_c / 30 := fun i =>
    lt_of_le_of_lt (by simpa [PiLp.sub_apply] using PiLp.norm_apply_le (y - yb) i) hdist_lt
  have hz3 : |z 3| < 1 / 10 := by
    have h0 := hcoord_lt 0; rw [hyb_mem.1, sub_zero] at h0
    have hy0 : y 0 = ε_c * ((3 / 5 : ℝ) * z 3) := by simp [y, w, close2CornerEmbedUnit, swarmW09CSymScale35]
    rw [hy0, abs_mul, abs_mul, abs_of_pos hε0, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 5)] at h0
    nlinarith
  have hz1 : |z 1| < 1 / 10 := by
    have h3 := hcoord_lt 3; rw [hyb_mem.2.1, sub_zero] at h3
    have hy3 : y 3 = ε_c * ((3 / 5 : ℝ) * z 1) := by simp [y, w, close2CornerEmbedUnit, swarmW09CSymScale35]
    rw [hy3, abs_mul, abs_mul, abs_of_pos hε0, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 5)] at h3
    nlinarith
  refine ⟨hz1, hz3, ?_⟩
  have hy1_sq : y 1 ^ 2 = 1 - (w 0 + w 2) := by
    change ((1 : ℝ) * Real.sqrt (1 - (w 0 + w 2))) ^ 2 = 1 - (w 0 + w 2)
    rw [one_mul, Real.sq_sqrt (by have := (abs_lt.mp hw0_abs).2; have := (abs_lt.mp hw2_abs).2; linarith)]
  have hy1_le : |y 1| ≤ 5 / 4 := by
    have hsq_le : y 1 ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := by
      rw [hy1_sq]; have := (abs_lt.mp hw0_abs).1; have := (abs_lt.mp hw2_abs).1; linarith
    exact abs_le_of_sq_le (by norm_num) hsq_le
  have hy1_diff : |y 1 ^ 2 - yb 1 ^ 2| < (9 / 4 : ℝ) * (ε_c / 30) := by
    have hfac : y 1 ^ 2 - yb 1 ^ 2 = (y 1 - yb 1) * (y 1 + yb 1) := by ring
    rw [hfac, abs_mul]
    have hsum : |y 1 + yb 1| ≤ 9 / 4 := (abs_add_le _ _).trans (by linarith [hy1_le, hyb_mem.2.2.1])
    have hd1 := hcoord_lt 1
    nlinarith [abs_nonneg (y 1 - yb 1), abs_nonneg (y 1 + yb 1)]
  have hd2 := hcoord_lt 2
  have hy2 : y 2 = w 2 - w 0 := rfl
  have hw0_eq : w 0 = ε_c * ((3 / 5 : ℝ) * z 0) := by simp [w, swarmW09CSymScale35]
  have hw2_eq : w 2 = ε_c * ((3 / 5 : ℝ) * z 2) := by simp [w, swarmW09CSymScale35]
  have hyb_nn : 0 ≤ 1 - yb 1 ^ 2 := by have := sq_le_sq_of_abs_le hyb_mem.2.2.1; linarith
  rcases hyb_mem.2.2.2 with hF | hG
  · right
    have hw2_sm : |2 * w 2| < (13 / 4 : ℝ) * (ε_c / 30) := by
      have heq : 2 * w 2 = (y 2 - yb 2) - (y 1 ^ 2 - yb 1 ^ 2) := by rw [hy2, hF, hy1_sq]; ring
      rw [heq]
      calc |(y 2 - yb 2) - (y 1 ^ 2 - yb 1 ^ 2)|
          ≤ |y 2 - yb 2| + |y 1 ^ 2 - yb 1 ^ 2| := abs_sub _ _
        _ < ε_c / 30 + (9 / 4 : ℝ) * (ε_c / 30) := by linarith
        _ = (13 / 4 : ℝ) * (ε_c / 30) := by ring
    have hw0_lo : -(13 / 4 : ℝ) * (ε_c / 30) < 2 * w 0 := by
      have heq : 2 * w 0 = 2 * (1 - yb 1 ^ 2) - (y 1 ^ 2 - yb 1 ^ 2) - (y 2 - yb 2) := by
        rw [hy2, hF, hy1_sq]; ring
      rw [heq]; linarith [(abs_lt.mp hy1_diff).2, (abs_lt.mp hd2).2]
    rw [hw2_eq] at hw2_sm; rw [hw0_eq] at hw0_lo
    rw [show 2 * (ε_c * ((3 / 5 : ℝ) * z 2)) = (6 / 5 * ε_c) * z 2 by ring,
      abs_mul, abs_of_pos (by positivity : 0 < 6 / 5 * ε_c)] at hw2_sm
    exact ⟨by nlinarith, by nlinarith⟩
  · left
    have hw0_sm : |2 * w 0| < (13 / 4 : ℝ) * (ε_c / 30) := by
      have heq : 2 * w 0 = -(y 2 - yb 2) - (y 1 ^ 2 - yb 1 ^ 2) := by rw [hy2, hG, hy1_sq]; ring
      rw [heq]
      calc |-(y 2 - yb 2) - (y 1 ^ 2 - yb 1 ^ 2)|
          ≤ |-(y 2 - yb 2)| + |y 1 ^ 2 - yb 1 ^ 2| := abs_sub _ _
        _ = |y 2 - yb 2| + |y 1 ^ 2 - yb 1 ^ 2| := by rw [abs_neg]
        _ < ε_c / 30 + (9 / 4 : ℝ) * (ε_c / 30) := by linarith
        _ = (13 / 4 : ℝ) * (ε_c / 30) := by ring
    have hw2_lo : -(13 / 4 : ℝ) * (ε_c / 30) < 2 * w 2 := by
      have heq : 2 * w 2 = 2 * (1 - yb 1 ^ 2) - (y 1 ^ 2 - yb 1 ^ 2) + (y 2 - yb 2) := by
        rw [hy2, hG, hy1_sq]; ring
      rw [heq]; linarith [(abs_lt.mp hy1_diff).2, (abs_lt.mp hd2).1]
    rw [hw0_eq] at hw0_sm; rw [hw2_eq] at hw2_lo
    rw [show 2 * (ε_c * ((3 / 5 : ℝ) * z 0)) = (6 / 5 * ε_c) * z 0 by ring,
      abs_mul, abs_of_pos (by positivity : 0 < 6 / 5 * ε_c)] at hw0_sm
    exact ⟨by nlinarith, by nlinarith⟩

lemma swarmW09C_sym35_symModel_not_mem_thickening {ε η ε_c r_e : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hη0 : 0 ≤ η) (hη : η ≤ 1 / 64)
    (hεc0 : 0 < ε_c) (hεcle : ε_c ≤ 1 / 64) (hre : r_e < ε_c / 30)
    (q : SphereS2) {w : Euc 2} (hw : ‖w‖ ≤ 1) :
    close2CornerEmbedUnit true (ε_c • (swarmW09CSymScale35 • symModel ε η (q.1, w))) ∉
      Metric.thickening r_e parabLensBdry4D := by
  intro hth
  have hmem2 : symModel ε η (q.1, w) ∈ Metric.ball (0 : Euc4) 2 :=
    symModel_norm_lt_two_of_le hε0 hε1 hη0 hη q (by linarith)
  obtain ⟨hz1, hz3, hbox⟩ := swarmW09C_sym35_thickening_box hεc0 hεcle hre hmem2 hth
  have hsq := sphereS2_coord_sq_sum q
  have hdiff : ∀ i : Fin 4, |symModel ε η (q.1, w) i - symCore ε q.1 i| ≤ 3 / 64 := fun i =>
    (swarmW09C_symModel_coord_diff hη0 q hw i).1.trans (by linarith)
  have hc1 : |symCore ε q.1 1| < 1 / 5 := by
    have := abs_le.mp (hdiff 1); have := abs_lt.mp hz1; rw [abs_lt]; constructor <;> linarith
  have hc3 : |symCore ε q.1 3| < 1 / 5 := by
    have := abs_le.mp (hdiff 3); have := abs_lt.mp hz3; rw [abs_lt]; constructor <;> linarith
  by_cases hz : 3 / 4 ≤ |q.1 2|
  · by_cases hz13 : |q.1 2| ≤ 13 / 16
    · have : symCore ε q.1 1 = q.1 2 := by simp [symCore, symB2_eq_zero hz13]
      rw [this] at hc1; linarith
    · have hc0 : symCore ε q.1 0 = -1 := by simp [symCore, symB1_eq_one (le_of_not_ge hz13)]
      have hm0 : symModel ε η (q.1, w) 0 ≤ -1 + 3 / 64 := by linarith [(abs_le.mp (hdiff 0)).2]
      rcases hbox with ⟨h0, _⟩ | ⟨_, h0⟩
      · linarith [(abs_lt.mp h0).1]
      · linarith
  · have hz' : |q.1 2| < 3 / 4 := lt_of_not_ge hz
    by_cases hy : 3 / 4 ≤ |q.1 1|
    · by_cases hy13 : |q.1 1| ≤ 13 / 16
      · have : symCore ε q.1 3 = q.1 1 := by simp [symCore, symB2_eq_zero hy13]
        rw [this] at hc3; linarith
      · have hc2 : symCore ε q.1 2 = -1 := by simp [symCore, symB1_eq_one (le_of_not_ge hy13)]
        have hm2 : symModel ε η (q.1, w) 2 ≤ -1 + 3 / 64 := by linarith [(abs_le.mp (hdiff 2)).2]
        rcases hbox with ⟨_, h2⟩ | ⟨h2, _⟩
        · linarith
        · linarith [(abs_lt.mp h2).1]
    · have hy' : |q.1 1| < 3 / 4 := lt_of_not_ge hy
      have hc0 : symCore ε q.1 0 = q.1 0 := by simp [symCore, symB1_eq_zero hz'.le]
      have hc1' : symCore ε q.1 1 = q.1 2 := by simp [symCore, symB2_eq_zero (by linarith : |q.1 2| ≤ 13 / 16)]
      have hc2 : symCore ε q.1 2 = q.1 0 := by simp [symCore, symB1_eq_zero hy'.le]
      have hc3' : symCore ε q.1 3 = q.1 1 := by simp [symCore, symB2_eq_zero (by linarith : |q.1 1| ≤ 13 / 16)]
      rw [hc1'] at hc1; rw [hc3'] at hc3
      have hq0_sq : (1 / 2 : ℝ) ^ 2 < q.1 0 ^ 2 := by
        have h1 : q.1 1 ^ 2 < (1 / 5 : ℝ) ^ 2 := by rw [← sq_abs (q.1 1)]; nlinarith [abs_nonneg (q.1 1)]
        have h2 : q.1 2 ^ 2 < (1 / 5 : ℝ) ^ 2 := by rw [← sq_abs (q.1 2)]; nlinarith [abs_nonneg (q.1 2)]
        linarith
      have hq0_gt : (1 / 2 : ℝ) < |q.1 0| := by
        rw [← sq_abs (q.1 0)] at hq0_sq; nlinarith [abs_nonneg (q.1 0)]
      rcases hbox with ⟨h0, _⟩ | ⟨h2, _⟩
      · have := abs_lt.mp h0; have := abs_le.mp (hdiff 0); rw [hc0] at this
        rcases le_or_gt 0 (q.1 0) with hnn | hneg
        · rw [abs_of_nonneg hnn] at hq0_gt; linarith
        · rw [abs_of_neg hneg] at hq0_gt; linarith
      · have := abs_lt.mp h2; have := abs_le.mp (hdiff 2); rw [hc2] at this
        rcases le_or_gt 0 (q.1 0) with hnn | hneg
        · rw [abs_of_nonneg hnn] at hq0_gt; linarith
        · rw [abs_of_neg hneg] at hq0_gt; linarith

lemma swarmW09C_sym35_neg_quarter_not_mem_thickening {ε_c r_e : ℝ}
    (hεc0 : 0 < ε_c) (hεcle : ε_c ≤ 1 / 64) (hre : r_e < ε_c / 30)
    {z : Euc4} (hz : z ∈ Metric.ball (0 : Euc4) 2)
    (hneg : z 0 ≤ -(1 / 4 : ℝ) ∨ z 2 ≤ -(1 / 4 : ℝ)) :
    close2CornerEmbedUnit true (ε_c • (swarmW09CSymScale35 • z)) ∉
      Metric.thickening r_e parabLensBdry4D := by
  intro hth
  obtain ⟨_, _, hbox⟩ := swarmW09C_sym35_thickening_box hεc0 hεcle hre hz hth
  rcases hneg with h0 | h2
  · rcases hbox with ⟨ha, _⟩ | ⟨_, hb⟩
    · linarith [(abs_lt.mp ha).1]
    · linarith
  · rcases hbox with ⟨_, hb⟩ | ⟨ha, _⟩
    · linarith
    · linarith [(abs_lt.mp ha).1]

lemma swarmW09C_sym35_hitPole_not_mem_thickening {ε_c r_e : ℝ}
    (hεc0 : 0 < ε_c) (hεcle : ε_c ≤ 1 / 64) (hre : r_e < ε_c / 30) :
    close2CornerEmbedUnit true (ε_c • (swarmW09CSymScale35 • DiffTop.cliffordParam 1 (0, 0))) ∉
      Metric.thickening r_e parabLensBdry4D := by
  have hmem : DiffTop.cliffordParam 1 (0, 0) ∈ Metric.ball (0 : Euc4) 2 := by
    rw [mem_ball_zero_iff]
    have hsq : ‖DiffTop.cliffordParam 1 (0, 0)‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp [DiffTop.cliffordParam, Real.cos_zero, Real.sin_zero]; norm_num
    nlinarith [norm_nonneg (DiffTop.cliffordParam 1 (0, 0))]
  intro hth
  obtain ⟨_, _, hbox⟩ := swarmW09C_sym35_thickening_box hεc0 hεcle hre hmem hth
  have h0 : DiffTop.cliffordParam 1 (0, 0) 0 = 1 := by simp [DiffTop.cliffordParam]
  have h2 : DiffTop.cliffordParam 1 (0, 0) 2 = 1 := by simp [DiffTop.cliffordParam]
  rcases hbox with ⟨ha, _⟩ | ⟨ha, _⟩
  · rw [h0] at ha; norm_num at ha
  · rw [h2] at ha; norm_num at ha

/-! ## Section 3: Flat Raw Auxiliary Meridians `swarmW09CSymRawMerA` & `swarmW09CSymRawMerB` -/

/-- Global `C^∞` affine model extension for flat auxiliary A-meridian (`η_M = 1 / 16`). -/
def swarmW09CSymFlatMerAExt (z : Euc4) : Euc4 :=
  WithLp.toLp 2 ![(1 / 8 : ℝ) * z 0, (1 / 8 : ℝ) * z 1,
    -1 + swarmW09CSymEtaM * z 2, swarmW09CSymEtaM * z 3]

/-- Global `C^∞` affine model extension for flat auxiliary B-meridian (`η_M = 1 / 16`). -/
def swarmW09CSymFlatMerBExt (z : Euc4) : Euc4 :=
  WithLp.toLp 2 ![-1 + swarmW09CSymEtaM * z 2, swarmW09CSymEtaM * z 3,
    (1 / 8 : ℝ) * z 0, (1 / 8 : ℝ) * z 1]

lemma swarmW09C_symFlatMerAExt_handle (p : StandardHandle) :
    swarmW09CSymFlatMerAExt (handleToEuc4 p) = symFlatMeridianA swarmW09CSymEtaM p := by
  ext i; fin_cases i <;> rfl

lemma swarmW09C_symFlatMerBExt_handle (p : StandardHandle) :
    swarmW09CSymFlatMerBExt (handleToEuc4 p) = symFlatMeridianB swarmW09CSymEtaM p := by
  ext i; fin_cases i <;> rfl

private def swarmW09CSymFlatMerACLE : Euc4 ≃L[ℝ] Euc4 :=
  (LinearEquiv.ofLinearMap
    { toFun := fun z => WithLp.toLp 2 ![(1 / 8 : ℝ) * z 0, (1 / 8 : ℝ) * z 1,
        swarmW09CSymEtaM * z 2, swarmW09CSymEtaM * z 3]
      map_add' := fun x y => by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c x => by ext i; fin_cases i <;> simp [mul_left_comm] }
    { toFun := fun z => WithLp.toLp 2 ![(8 : ℝ) * z 0, (8 : ℝ) * z 1,
        (16 : ℝ) * z 2, (16 : ℝ) * z 3]
      map_add' := fun x y => by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c x => by ext i; fin_cases i <;> simp [mul_left_comm] }
    (by ext z i; fin_cases i <;> simp [swarmW09CSymEtaM])
    (by ext z i; fin_cases i <;> simp [swarmW09CSymEtaM])).toContinuousLinearEquiv

private def swarmW09CSymFlatMerBCLE : Euc4 ≃L[ℝ] Euc4 :=
  (LinearEquiv.ofLinearMap
    { toFun := fun z => WithLp.toLp 2 ![swarmW09CSymEtaM * z 2, swarmW09CSymEtaM * z 3,
        (1 / 8 : ℝ) * z 0, (1 / 8 : ℝ) * z 1]
      map_add' := fun x y => by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c x => by ext i; fin_cases i <;> simp [mul_left_comm] }
    { toFun := fun z => WithLp.toLp 2 ![(8 : ℝ) * z 2, (8 : ℝ) * z 3,
        (16 : ℝ) * z 0, (16 : ℝ) * z 1]
      map_add' := fun x y => by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c x => by ext i; fin_cases i <;> simp [mul_left_comm] }
    (by ext z i; fin_cases i <;> simp [swarmW09CSymEtaM])
    (by ext z i; fin_cases i <;> simp [swarmW09CSymEtaM])).toContinuousLinearEquiv

private lemma swarmW09C_symFlatMerAExt_eq_affine (z : Euc4) :
    swarmW09CSymFlatMerAExt z = WithLp.toLp 2 ![(0 : ℝ), 0, -1, 0] + swarmW09CSymFlatMerACLE z := by
  ext i; fin_cases i <;> simp [swarmW09CSymFlatMerAExt, swarmW09CSymFlatMerACLE]

private lemma swarmW09C_symFlatMerBExt_eq_affine (z : Euc4) :
    swarmW09CSymFlatMerBExt z = WithLp.toLp 2 ![(-1 : ℝ), 0, 0, 0] + swarmW09CSymFlatMerBCLE z := by
  ext i; fin_cases i <;> simp [swarmW09CSymFlatMerBExt, swarmW09CSymFlatMerBCLE]

lemma swarmW09C_contDiff_symFlatMerAExt : ContDiff ℝ ∞ swarmW09CSymFlatMerAExt := by
  have heq : swarmW09CSymFlatMerAExt = fun z =>
      WithLp.toLp 2 ![(0 : ℝ), 0, -1, 0] + swarmW09CSymFlatMerACLE z :=
    funext swarmW09C_symFlatMerAExt_eq_affine
  rw [heq]; exact contDiff_const.add swarmW09CSymFlatMerACLE.contDiff

lemma swarmW09C_contDiff_symFlatMerBExt : ContDiff ℝ ∞ swarmW09CSymFlatMerBExt := by
  have heq : swarmW09CSymFlatMerBExt = fun z =>
      WithLp.toLp 2 ![(-1 : ℝ), 0, 0, 0] + swarmW09CSymFlatMerBCLE z :=
    funext swarmW09C_symFlatMerBExt_eq_affine
  rw [heq]; exact contDiff_const.add swarmW09CSymFlatMerBCLE.contDiff

/-- Boundary of flat auxiliary A-meridian inside `swarmW09CSymChart35 C`. -/
def swarmW09CSymRawBdyA {C : SmoothChart4D M K} (hR : 4 * C.scale < C.radius) :
    FramedDiskBoundary M K where
  map := fun p => (swarmW09CSymChart35 C).scaledEmbed (symFlatMeridianA swarmW09CSymEtaM p.1)
  isEmbedding := by
    let C' := swarmW09CSymChart35 C
    have hR' := swarmW09CSymChart35_scale_four hR
    have : CompactSpace attachingRegion :=
      isCompact_iff_compactSpace.mp
        ((isClosed_sphere (x := (0 : Euc 2)) (ε := 1)).preimage
          (continuous_subtype_val.comp continuous_fst)).isCompact
    have hcont : Continuous (fun p : attachingRegion => C'.scaledEmbed (symFlatMeridianA swarmW09CSymEtaM p.1)) := by
      have hsm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (C'.scaledEmbed ∘ a4BallClamp ∘ swarmW09CSymFlatMerAExt) :=
        ((OpenChart4D_A4.ofSmoothChart4D C' hR').smooth_on.comp_contMDiff contDiff_a4BallClamp.contMDiff
          fun z => Metric.ball_subset_ball (by norm_num : (3 : ℝ) ≤ 4) (a4BallClamp_mem_ball3 z)).comp
            swarmW09C_contDiff_symFlatMerAExt.contMDiff
      have heq : (fun p : attachingRegion => C'.scaledEmbed (symFlatMeridianA swarmW09CSymEtaM p.1)) =
          (C'.scaledEmbed ∘ a4BallClamp ∘ swarmW09CSymFlatMerAExt) ∘ handleToEuc4 ∘ Subtype.val := by
        funext p; dsimp only [Function.comp_apply]
        rw [swarmW09C_symFlatMerAExt_handle,
          a4BallClamp_eq_self (Metric.ball_subset_closedBall (swarmW09C_symFlatMerA_mem_ball2 p.1))]
      rw [heq]; exact hsm.continuous.comp (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val)
    have hinj : Function.Injective (fun p : attachingRegion =>
        C'.scaledEmbed (symFlatMeridianA swarmW09CSymEtaM p.1)) := fun p q hEq => by
      have h1 := C'.scaledEmbed_injOn hR'.le
        (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (swarmW09C_symFlatMerA_mem_ball2 p.1)))
        (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (swarmW09C_symFlatMerA_mem_ball2 q.1))) hEq
      rw [← swarmW09C_symFlatMerAExt_handle, ← swarmW09C_symFlatMerAExt_handle,
        swarmW09C_symFlatMerAExt_eq_affine, swarmW09C_symFlatMerAExt_eq_affine] at h1
      exact Subtype.ext (isEmbedding_handleToEuc4.injective (swarmW09CSymFlatMerACLE.injective (add_left_cancel h1)))
    exact (hcont.isClosedEmbedding hinj).isEmbedding
  disjoint_obstacle := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ hK
    have hR' := swarmW09CSymChart35_scale_four hR
    exact Set.disjoint_left.mp (swarmW09CSymChart35 C).imgBall_disjoint_K
      ((swarmW09CSymChart35 C).scaledEmbed_subset_imgBall hR'.le
        ⟨_, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (swarmW09C_symFlatMerA_mem_ball2 p.1)), rfl⟩) hK

/-- Boundary of flat auxiliary B-meridian inside `swarmW09CSymChart35 C`. -/
def swarmW09CSymRawBdyB {C : SmoothChart4D M K} (hR : 4 * C.scale < C.radius) :
    FramedDiskBoundary M K where
  map := fun p => (swarmW09CSymChart35 C).scaledEmbed (symFlatMeridianB swarmW09CSymEtaM p.1)
  isEmbedding := by
    let C' := swarmW09CSymChart35 C
    have hR' := swarmW09CSymChart35_scale_four hR
    have : CompactSpace attachingRegion :=
      isCompact_iff_compactSpace.mp
        ((isClosed_sphere (x := (0 : Euc 2)) (ε := 1)).preimage
          (continuous_subtype_val.comp continuous_fst)).isCompact
    have hcont : Continuous (fun p : attachingRegion => C'.scaledEmbed (symFlatMeridianB swarmW09CSymEtaM p.1)) := by
      have hsm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (C'.scaledEmbed ∘ a4BallClamp ∘ swarmW09CSymFlatMerBExt) :=
        ((OpenChart4D_A4.ofSmoothChart4D C' hR').smooth_on.comp_contMDiff contDiff_a4BallClamp.contMDiff
          fun z => Metric.ball_subset_ball (by norm_num : (3 : ℝ) ≤ 4) (a4BallClamp_mem_ball3 z)).comp
            swarmW09C_contDiff_symFlatMerBExt.contMDiff
      have heq : (fun p : attachingRegion => C'.scaledEmbed (symFlatMeridianB swarmW09CSymEtaM p.1)) =
          (C'.scaledEmbed ∘ a4BallClamp ∘ swarmW09CSymFlatMerBExt) ∘ handleToEuc4 ∘ Subtype.val := by
        funext p; dsimp only [Function.comp_apply]
        rw [swarmW09C_symFlatMerBExt_handle,
          a4BallClamp_eq_self (Metric.ball_subset_closedBall (swarmW09C_symFlatMerB_mem_ball2 p.1))]
      rw [heq]; exact hsm.continuous.comp (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val)
    have hinj : Function.Injective (fun p : attachingRegion =>
        C'.scaledEmbed (symFlatMeridianB swarmW09CSymEtaM p.1)) := fun p q hEq => by
      have h1 := C'.scaledEmbed_injOn hR'.le
        (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (swarmW09C_symFlatMerB_mem_ball2 p.1)))
        (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (swarmW09C_symFlatMerB_mem_ball2 q.1))) hEq
      rw [← swarmW09C_symFlatMerBExt_handle, ← swarmW09C_symFlatMerBExt_handle,
        swarmW09C_symFlatMerBExt_eq_affine, swarmW09C_symFlatMerBExt_eq_affine] at h1
      exact Subtype.ext (isEmbedding_handleToEuc4.injective (swarmW09CSymFlatMerBCLE.injective (add_left_cancel h1)))
    exact (hcont.isClosedEmbedding hinj).isEmbedding
  disjoint_obstacle := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ hK
    have hR' := swarmW09CSymChart35_scale_four hR
    exact Set.disjoint_left.mp (swarmW09CSymChart35 C).imgBall_disjoint_K
      ((swarmW09CSymChart35 C).scaledEmbed_subset_imgBall hR'.le
        ⟨_, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (swarmW09C_symFlatMerB_mem_ball2 p.1)), rfl⟩) hK

/-- Flat raw auxiliary A-meridian `CInfFramedDisc` inside `swarmW09CSymChart35 C`. -/
def swarmW09CSymRawMerA {C : SmoothChart4D M K} (hR : 4 * C.scale < C.radius) :
    CInfFramedDisc (swarmW09CSymRawBdyA hR) where
  framing := ⟨fun p => (swarmW09CSymChart35 C).scaledEmbed (symFlatMeridianA swarmW09CSymEtaM p), by
    let C' := swarmW09CSymChart35 C
    have hR' := swarmW09CSymChart35_scale_four hR
    have hsm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (C'.scaledEmbed ∘ a4BallClamp ∘ swarmW09CSymFlatMerAExt) :=
      ((OpenChart4D_A4.ofSmoothChart4D C' hR').smooth_on.comp_contMDiff contDiff_a4BallClamp.contMDiff
        fun z => Metric.ball_subset_ball (by norm_num : (3 : ℝ) ≤ 4) (a4BallClamp_mem_ball3 z)).comp
          swarmW09C_contDiff_symFlatMerAExt.contMDiff
    have heq : (fun p : StandardHandle => C'.scaledEmbed (symFlatMeridianA swarmW09CSymEtaM p)) =
        (C'.scaledEmbed ∘ a4BallClamp ∘ swarmW09CSymFlatMerAExt) ∘ handleToEuc4 := by
      funext p; dsimp only [Function.comp_apply]
      rw [swarmW09C_symFlatMerAExt_handle,
        a4BallClamp_eq_self (Metric.ball_subset_closedBall (swarmW09C_symFlatMerA_mem_ball2 p))]
    rw [heq]; exact hsm.continuous.comp isEmbedding_handleToEuc4.continuous⟩
  agrees_boundary := fun _ => rfl
  disjoint_K := by
    rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hK
    exact Set.disjoint_left.mp (swarmW09CSymChart35 C).imgBall_disjoint_K
      ((swarmW09CSymChart35 C).scaledEmbed_subset_imgBall (swarmW09CSymChart35_scale_four hR).le
        ⟨_, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (swarmW09C_symFlatMerA_mem_ball2 p)), rfl⟩) hK
  locally_injective := fun _ => ⟨Set.univ, Filter.univ_mem, fun q₁ _ q₂ _ hEq => by
    have hR' := swarmW09CSymChart35_scale_four hR
    have h1 := (swarmW09CSymChart35 C).scaledEmbed_injOn hR'.le
      (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (swarmW09C_symFlatMerA_mem_ball2 q₁)))
      (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (swarmW09C_symFlatMerA_mem_ball2 q₂))) hEq
    rw [← swarmW09C_symFlatMerAExt_handle, ← swarmW09C_symFlatMerAExt_handle,
      swarmW09C_symFlatMerAExt_eq_affine, swarmW09C_symFlatMerAExt_eq_affine] at h1
    exact isEmbedding_handleToEuc4.injective (swarmW09CSymFlatMerACLE.injective (add_left_cancel h1))⟩
  extMap := fun z => (swarmW09CSymChart35 C).scaledEmbed (a4BallClamp (swarmW09CSymFlatMerAExt z))
  contMDiff_extMap :=
    ((OpenChart4D_A4.ofSmoothChart4D (swarmW09CSymChart35 C) (swarmW09CSymChart35_scale_four hR)).smooth_on.comp_contMDiff
      contDiff_a4BallClamp.contMDiff fun z =>
        Metric.ball_subset_ball (by norm_num : (3 : ℝ) ≤ 4) (a4BallClamp_mem_ball3 z)).comp
      swarmW09C_contDiff_symFlatMerAExt.contMDiff
  extMap_eq := fun p => by
    change (swarmW09CSymChart35 C).scaledEmbed (a4BallClamp (swarmW09CSymFlatMerAExt (handleToEuc4 p))) =
      (swarmW09CSymChart35 C).scaledEmbed (symFlatMeridianA swarmW09CSymEtaM p)
    rw [swarmW09C_symFlatMerAExt_handle,
      a4BallClamp_eq_self (Metric.ball_subset_closedBall (swarmW09C_symFlatMerA_mem_ball2 p))]

/-- Flat raw auxiliary B-meridian `CInfFramedDisc` inside `swarmW09CSymChart35 C`. -/
def swarmW09CSymRawMerB {C : SmoothChart4D M K} (hR : 4 * C.scale < C.radius) :
    CInfFramedDisc (swarmW09CSymRawBdyB hR) where
  framing := ⟨fun p => (swarmW09CSymChart35 C).scaledEmbed (symFlatMeridianB swarmW09CSymEtaM p), by
    let C' := swarmW09CSymChart35 C
    have hR' := swarmW09CSymChart35_scale_four hR
    have hsm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (C'.scaledEmbed ∘ a4BallClamp ∘ swarmW09CSymFlatMerBExt) :=
      ((OpenChart4D_A4.ofSmoothChart4D C' hR').smooth_on.comp_contMDiff contDiff_a4BallClamp.contMDiff
        fun z => Metric.ball_subset_ball (by norm_num : (3 : ℝ) ≤ 4) (a4BallClamp_mem_ball3 z)).comp
          swarmW09C_contDiff_symFlatMerBExt.contMDiff
    have heq : (fun p : StandardHandle => C'.scaledEmbed (symFlatMeridianB swarmW09CSymEtaM p)) =
        (C'.scaledEmbed ∘ a4BallClamp ∘ swarmW09CSymFlatMerBExt) ∘ handleToEuc4 := by
      funext p; dsimp only [Function.comp_apply]
      rw [swarmW09C_symFlatMerBExt_handle,
        a4BallClamp_eq_self (Metric.ball_subset_closedBall (swarmW09C_symFlatMerB_mem_ball2 p))]
    rw [heq]; exact hsm.continuous.comp isEmbedding_handleToEuc4.continuous⟩
  agrees_boundary := fun _ => rfl
  disjoint_K := by
    rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hK
    exact Set.disjoint_left.mp (swarmW09CSymChart35 C).imgBall_disjoint_K
      ((swarmW09CSymChart35 C).scaledEmbed_subset_imgBall (swarmW09CSymChart35_scale_four hR).le
        ⟨_, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (swarmW09C_symFlatMerB_mem_ball2 p)), rfl⟩) hK
  locally_injective := fun _ => ⟨Set.univ, Filter.univ_mem, fun q₁ _ q₂ _ hEq => by
    have hR' := swarmW09CSymChart35_scale_four hR
    have h1 := (swarmW09CSymChart35 C).scaledEmbed_injOn hR'.le
      (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (swarmW09C_symFlatMerB_mem_ball2 q₁)))
      (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (swarmW09C_symFlatMerB_mem_ball2 q₂))) hEq
    rw [← swarmW09C_symFlatMerBExt_handle, ← swarmW09C_symFlatMerBExt_handle,
      swarmW09C_symFlatMerBExt_eq_affine, swarmW09C_symFlatMerBExt_eq_affine] at h1
    exact isEmbedding_handleToEuc4.injective (swarmW09CSymFlatMerBCLE.injective (add_left_cancel h1))⟩
  extMap := fun z => (swarmW09CSymChart35 C).scaledEmbed (a4BallClamp (swarmW09CSymFlatMerBExt z))
  contMDiff_extMap :=
    ((OpenChart4D_A4.ofSmoothChart4D (swarmW09CSymChart35 C) (swarmW09CSymChart35_scale_four hR)).smooth_on.comp_contMDiff
      contDiff_a4BallClamp.contMDiff fun z =>
        Metric.ball_subset_ball (by norm_num : (3 : ℝ) ≤ 4) (a4BallClamp_mem_ball3 z)).comp
      swarmW09C_contDiff_symFlatMerBExt.contMDiff
  extMap_eq := fun p => by
    change (swarmW09CSymChart35 C).scaledEmbed (a4BallClamp (swarmW09CSymFlatMerBExt (handleToEuc4 p))) =
      (swarmW09CSymChart35 C).scaledEmbed (symFlatMeridianB swarmW09CSymEtaM p)
    rw [swarmW09C_symFlatMerBExt_handle,
      a4BallClamp_eq_self (Metric.ball_subset_closedBall (swarmW09C_symFlatMerB_mem_ball2 p))]

omit [SecondCountableTopology M] in
lemma swarmW09C_symRawMerA_inj {C : SmoothChart4D M K} (hR : 4 * C.scale < C.radius) :
    Function.Injective (swarmW09CSymRawMerA hR).framing := fun q₁ q₂ hEq => by
  have hR' := swarmW09CSymChart35_scale_four hR
  have h1 := (swarmW09CSymChart35 C).scaledEmbed_injOn hR'.le
    (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
      (swarmW09C_symFlatMerA_mem_ball2 q₁)))
    (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
      (swarmW09C_symFlatMerA_mem_ball2 q₂))) hEq
  rw [← swarmW09C_symFlatMerAExt_handle, ← swarmW09C_symFlatMerAExt_handle,
    swarmW09C_symFlatMerAExt_eq_affine, swarmW09C_symFlatMerAExt_eq_affine] at h1
  exact isEmbedding_handleToEuc4.injective (swarmW09CSymFlatMerACLE.injective (add_left_cancel h1))

omit [SecondCountableTopology M] in
lemma swarmW09C_symRawMerB_inj {C : SmoothChart4D M K} (hR : 4 * C.scale < C.radius) :
    Function.Injective (swarmW09CSymRawMerB hR).framing := fun q₁ q₂ hEq => by
  have hR' := swarmW09CSymChart35_scale_four hR
  have h1 := (swarmW09CSymChart35 C).scaledEmbed_injOn hR'.le
    (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
      (swarmW09C_symFlatMerB_mem_ball2 q₁)))
    (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
      (swarmW09C_symFlatMerB_mem_ball2 q₂))) hEq
  rw [← swarmW09C_symFlatMerBExt_handle, ← swarmW09C_symFlatMerBExt_handle,
    swarmW09C_symFlatMerBExt_eq_affine, swarmW09C_symFlatMerBExt_eq_affine] at h1
  exact isEmbedding_handleToEuc4.injective (swarmW09CSymFlatMerBCLE.injective (add_left_cancel h1))

omit [SecondCountableTopology M] in
private lemma swarmW09C_scaledEmbed_bij {C' : SmoothChart4D M K} (hR' : 4 * C'.scale < C'.radius)
    {z : Euc4} (hz : z ∈ Metric.ball (0 : Euc4) 4) :
    Function.Bijective (fderiv ℝ (chartAt Euc4 (C'.scaledEmbed z) ∘ C'.scaledEmbed) z) := by
  let x0 : M := C'.scaledEmbed z
  let c := chartAt Euc4 x0
  have hball : C'.scaledAffine z ∈ Metric.ball C'.center C'.radius := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hzn : ‖z‖ < 4 := mem_ball_zero_iff.mp hz
    change ‖C'.center + C'.scale • z - C'.center‖ < C'.radius
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg C'.scale_pos.le]
    nlinarith [C'.scale_pos]
  have htar : C'.scaledAffine z ∈ C'.e.target :=
    C'.closedBall_subset_target (Metric.ball_subset_closedBall hball)
  have hx0_src : x0 ∈ C'.e.source := C'.e.map_target htar
  have hinv_e : C'.e x0 = C'.scaledAffine z := C'.e.right_inv htar
  have hA_hfd : HasFDerivAt C'.scaledAffine (C'.scale • ContinuousLinearMap.id ℝ Euc4) z := by
    have h1 := (hasFDerivAt_const C'.center z).add ((hasFDerivAt_id (𝕜 := ℝ) z).const_smul C'.scale)
    rw [zero_add] at h1
    exact h1
  have hA_bij : Function.Bijective (fderiv ℝ C'.scaledAffine z) := by
    rw [hA_hfd.fderiv]
    exact ⟨fun u v h => by
      have : C'.scale • u = C'.scale • v := h
      exact smul_right_injective Euc4 C'.scale_pos.ne' this,
      fun w => ⟨C'.scale⁻¹ • w, by
        change C'.scale • (C'.scale⁻¹ • w) = w
        rw [smul_smul, mul_inv_cancel₀ C'.scale_pos.ne', one_smul]⟩⟩
  have hA_diff : DifferentiableAt ℝ C'.scaledAffine z := hA_hfd.differentiableAt
  have hcd_tr : ContDiffAt ℝ ∞ (c ∘ C'.e.symm) (C'.scaledAffine z) := by
    have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ C'.e.symm (C'.scaledAffine z) :=
      (contMDiffOn_symm_of_mem_maximalAtlas C'.e_mem_atlas).contMDiffAt (C'.e.open_target.mem_nhds htar)
    have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ c (C'.e.symm (C'.scaledAffine z)) :=
      (contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := x0)).contMDiffAt
        (c.open_source.mem_nhds (mem_chart_source Euc4 x0))
    exact contMDiffAt_iff_contDiffAt.mp (h2.comp _ h1)
  have hcd_inv : ContDiffAt ℝ ∞ (C'.e ∘ c.symm) (c x0) := by
    have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ c.symm (c x0) :=
      (contMDiffOn_chart_symm (I := 𝓘(ℝ, Euc4)) (x := x0)).contMDiffAt
        (c.open_target.mem_nhds (mem_chart_target Euc4 x0))
    have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ C'.e (c.symm (c x0)) := by
      rw [c.left_inv (mem_chart_source Euc4 x0)]
      exact (contMDiffOn_of_mem_maximalAtlas C'.e_mem_atlas).contMDiffAt (C'.e.open_source.mem_nhds hx0_src)
    exact contMDiffAt_iff_contDiffAt.mp (h2.comp _ h1)
  have hLR : ((C'.e ∘ c.symm) ∘ (c ∘ C'.e.symm)) =ᶠ[𝓝 (C'.scaledAffine z)] id := by
    have hU1 : C'.e.target ∈ 𝓝 (C'.scaledAffine z) := C'.e.open_target.mem_nhds htar
    have hU2 : C'.e.symm ⁻¹' c.source ∈ 𝓝 (C'.scaledAffine z) :=
      (C'.e.continuousOn_symm.continuousAt hU1).preimage_mem_nhds
        (c.open_source.mem_nhds (mem_chart_source Euc4 x0))
    filter_upwards [hU1, hU2] with w hw1 hw2
    simp only [Function.comp_apply, id_eq, c.left_inv hw2, C'.e.right_inv hw1]
  have hRL : ((c ∘ C'.e.symm) ∘ (C'.e ∘ c.symm)) =ᶠ[𝓝 (c x0)] id := by
    have hV1 : c.target ∈ 𝓝 (c x0) := c.open_target.mem_nhds (mem_chart_target Euc4 x0)
    have hV2 : c.symm ⁻¹' C'.e.source ∈ 𝓝 (c x0) :=
      (c.continuousOn_symm.continuousAt hV1).preimage_mem_nhds
        (by simpa [c.left_inv (mem_chart_source Euc4 x0)] using C'.e.open_source.mem_nhds hx0_src)
    filter_upwards [hV1, hV2] with w hw1 hw2
    simp only [Function.comp_apply, id_eq, C'.e.left_inv hw2, c.right_inv hw1]
  have hL : (fderiv ℝ (C'.e ∘ c.symm) (c x0)).comp (fderiv ℝ (c ∘ C'.e.symm) (C'.scaledAffine z)) =
      ContinuousLinearMap.id ℝ Euc4 := by
    have hv : (c ∘ C'.e.symm) (C'.scaledAffine z) = c x0 := rfl
    have h1 := fderiv_comp (C'.scaledAffine z) (g := C'.e ∘ c.symm) (f := c ∘ C'.e.symm)
      (hv.symm ▸ hcd_inv.differentiableAt (by simp)) (hcd_tr.differentiableAt (by simp))
    rw [hv] at h1
    rw [← h1, hLR.fderiv_eq, fderiv_id]
  have hR_clm : (fderiv ℝ (c ∘ C'.e.symm) (C'.scaledAffine z)).comp (fderiv ℝ (C'.e ∘ c.symm) (c x0)) =
      ContinuousLinearMap.id ℝ Euc4 := by
    have hv : (C'.e ∘ c.symm) (c x0) = C'.scaledAffine z := by
      simp [Function.comp_apply, c.left_inv (mem_chart_source Euc4 x0), hinv_e]
    have h1 := fderiv_comp (c x0) (g := c ∘ C'.e.symm) (f := C'.e ∘ c.symm)
      (hv.symm ▸ hcd_tr.differentiableAt (by simp)) (hcd_inv.differentiableAt (by simp))
    rw [hv] at h1
    rw [← h1, hRL.fderiv_eq, fderiv_id]
  have htr_bij : Function.Bijective (fderiv ℝ (c ∘ C'.e.symm) (C'.scaledAffine z)) := by
    constructor
    · intro u v h
      have h1 := congrArg (fun L => L u) hL; have h2 := congrArg (fun L => L v) hL
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
      rw [← h1, h, h2]
    · intro v; refine ⟨fderiv ℝ (C'.e ∘ c.symm) (c x0) v, ?_⟩
      simpa [ContinuousLinearMap.comp_apply] using congrArg (fun L => L v) hR_clm
  have hcomp_eq : (c ∘ C'.scaledEmbed) = (c ∘ C'.e.symm) ∘ C'.scaledAffine := rfl
  rw [hcomp_eq, fderiv_comp z (hcd_tr.differentiableAt (by simp)) hA_diff]
  exact htr_bij.comp hA_bij

omit [SecondCountableTopology M] in
private lemma swarmW09C_bij_chart_comp_affine {C' : SmoothChart4D M K} (hR' : 4 * C'.scale < C'.radius)
    (v₀ : Euc4) (L : Euc4 ≃L[ℝ] Euc4) {z₀ : Euc4} (hz₀ : v₀ + L z₀ ∈ Metric.ball (0 : Euc4) 2) :
    Function.Bijective (fderiv ℝ
      (chartAt Euc4 (C'.scaledEmbed (a4BallClamp (v₀ + L z₀))) ∘
        fun z => C'.scaledEmbed (a4BallClamp (v₀ + L z))) z₀) := by
  let g : Euc4 → Euc4 := fun z => v₀ + L z
  have hg_ev : (fun z => a4BallClamp (g z)) =ᶠ[𝓝 z₀] g := by
    have hcont : ContinuousAt g z₀ := (continuous_const.add L.continuous).continuousAt
    filter_upwards [hcont.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hz₀)] with z hz
    exact a4BallClamp_eq_self (Metric.ball_subset_closedBall hz)
  have hev : (chartAt Euc4 (C'.scaledEmbed (a4BallClamp (g z₀))) ∘
        fun z => C'.scaledEmbed (a4BallClamp (g z))) =ᶠ[𝓝 z₀]
      (chartAt Euc4 (C'.scaledEmbed (g z₀)) ∘ C'.scaledEmbed) ∘ g := by
    have h0 : a4BallClamp (g z₀) = g z₀ := a4BallClamp_eq_self (Metric.ball_subset_closedBall hz₀)
    filter_upwards [hg_ev] with z hz
    simp only [Function.comp_apply, h0, hz]
  rw [hev.fderiv_eq]
  have hz4 : g z₀ ∈ Metric.ball (0 : Euc4) 4 := Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hz₀
  have hC_bij : Function.Bijective
      (fderiv ℝ (chartAt Euc4 (C'.scaledEmbed (g z₀)) ∘ C'.scaledEmbed) (g z₀)) :=
    swarmW09C_scaledEmbed_bij hR' hz4
  have hC_diff : DifferentiableAt ℝ (chartAt Euc4 (C'.scaledEmbed (g z₀)) ∘ C'.scaledEmbed) (g z₀) := by
    have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (C'.scaledEmbed (g z₀)))
        (C'.scaledEmbed (g z₀)) :=
      (contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := C'.scaledEmbed (g z₀))).contMDiffAt
        ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
    exact (contMDiffAt_iff_contDiffAt.mp
      (hch.comp _ ((C'.scaledEmbed_contMDiffOn hR'.le).contMDiffAt
        (Metric.closedBall_mem_nhds_of_mem hz4)))).differentiableAt (by simp)
  have hg_hfd : HasFDerivAt g (L : Euc4 →L[ℝ] Euc4) z₀ := by
    have h1 := (hasFDerivAt_const v₀ z₀).add (L.hasFDerivAt (x := z₀))
    rw [zero_add] at h1
    exact h1
  rw [(hC_diff.hasFDerivAt.comp z₀ hg_hfd).fderiv]
  exact hC_bij.comp L.bijective

omit [SecondCountableTopology M] in
lemma swarmW09C_symRawMerA_bij {C : SmoothChart4D M K} (hR : 4 * C.scale < C.radius)
    (p : StandardHandle) :
    Function.Bijective (fderiv ℝ
      (chartAt Euc4 ((swarmW09CSymRawMerA hR).extMap (handleToEuc4 p)) ∘ (swarmW09CSymRawMerA hR).extMap)
      (handleToEuc4 p)) := by
  have heq : (swarmW09CSymRawMerA hR).extMap = fun z =>
      (swarmW09CSymChart35 C).scaledEmbed (a4BallClamp (WithLp.toLp 2 ![(0 : ℝ), 0, -1, 0] + swarmW09CSymFlatMerACLE z)) := by
    funext z; dsimp only [swarmW09CSymRawMerA]
    rw [swarmW09C_symFlatMerAExt_eq_affine]
  rw [heq]
  exact swarmW09C_bij_chart_comp_affine (swarmW09CSymChart35_scale_four hR) _ _ (by
    rw [← swarmW09C_symFlatMerAExt_eq_affine, swarmW09C_symFlatMerAExt_handle]
    exact swarmW09C_symFlatMerA_mem_ball2 p)

omit [SecondCountableTopology M] in
lemma swarmW09C_symRawMerB_bij {C : SmoothChart4D M K} (hR : 4 * C.scale < C.radius)
    (p : StandardHandle) :
    Function.Bijective (fderiv ℝ
      (chartAt Euc4 ((swarmW09CSymRawMerB hR).extMap (handleToEuc4 p)) ∘ (swarmW09CSymRawMerB hR).extMap)
      (handleToEuc4 p)) := by
  have heq : (swarmW09CSymRawMerB hR).extMap = fun z =>
      (swarmW09CSymChart35 C).scaledEmbed (a4BallClamp (WithLp.toLp 2 ![(-1 : ℝ), 0, 0, 0] + swarmW09CSymFlatMerBCLE z)) := by
    funext z; dsimp only [swarmW09CSymRawMerB]
    rw [swarmW09C_symFlatMerBExt_eq_affine]
  rw [heq]
  exact swarmW09C_bij_chart_comp_affine (swarmW09CSymChart35_scale_four hR) _ _ (by
    rw [← swarmW09C_symFlatMerBExt_eq_affine, swarmW09C_symFlatMerBExt_handle]
    exact swarmW09C_symFlatMerB_mem_ball2 p)

private def swarmW09CPlaneASubmodule : Submodule ℝ Euc4 where
  carrier := PlaneA
  add_mem' := fun ⟨a2, a3⟩ ⟨b2, b3⟩ => ⟨by simp [a2, b2], by simp [a3, b3]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' := fun _ _ ⟨a2, a3⟩ => ⟨by simp [a2], by simp [a3]⟩

private def swarmW09CPlaneBSubmodule : Submodule ℝ Euc4 where
  carrier := PlaneB
  add_mem' := fun ⟨a0, a1⟩ ⟨b0, b1⟩ => ⟨by simp [a0, b0], by simp [a1, b1]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' := fun _ _ ⟨a0, a1⟩ => ⟨by simp [a0], by simp [a1]⟩

private lemma swarmW09C_finrank_planeA : Module.finrank ℝ swarmW09CPlaneASubmodule = 2 := by
  let e : Euc 2 ≃ₗ[ℝ] swarmW09CPlaneASubmodule := {
    toFun := fun u => ⟨WithLp.toLp 2 ![u 0, u 1, 0, 0], ⟨rfl, rfl⟩⟩
    map_add' := fun u v => Subtype.ext (by ext i; fin_cases i <;> simp)
    map_smul' := fun c u => Subtype.ext (by ext i; fin_cases i <;> simp)
    invFun := fun z => WithLp.toLp 2 ![z.1 0, z.1 1]
    left_inv := fun u => by ext i; fin_cases i <;> simp
    right_inv := fun z => Subtype.ext (by ext i; fin_cases i <;> simp [z.2.1, z.2.2]) }
  rw [← e.finrank_eq, finrank_euclideanSpace_fin]

private lemma swarmW09C_finrank_planeB : Module.finrank ℝ swarmW09CPlaneBSubmodule = 2 := by
  let e : Euc 2 ≃ₗ[ℝ] swarmW09CPlaneBSubmodule := {
    toFun := fun u => ⟨WithLp.toLp 2 ![0, 0, u 0, u 1], ⟨rfl, rfl⟩⟩
    map_add' := fun u v => Subtype.ext (by ext i; fin_cases i <;> simp)
    map_smul' := fun c u => Subtype.ext (by ext i; fin_cases i <;> simp)
    invFun := fun z => WithLp.toLp 2 ![z.1 2, z.1 3]
    left_inv := fun u => by ext i; fin_cases i <;> simp
    right_inv := fun z => Subtype.ext (by ext i; fin_cases i <;> simp [z.2.1, z.2.2]) }
  rw [← e.finrank_eq, finrank_euclideanSpace_fin]

private lemma swarmW09C_sup_planeA_planeB :
    swarmW09CPlaneASubmodule ⊔ swarmW09CPlaneBSubmodule = ⊤ := by
  refine eq_top_iff.mpr fun w _ => Submodule.mem_sup.mpr
    ⟨WithLp.toLp 2 ![w 0, w 1, 0, 0], ⟨rfl, rfl⟩, WithLp.toLp 2 ![0, 0, w 2, w 3], ⟨rfl, rfl⟩,
      by ext i; fin_cases i <;> simp⟩

omit [SecondCountableTopology M] in
private lemma swarmW09C_discCore_inj_fderiv {b : FramedDiskBoundary M K} (D : CInfFramedDisc b)
    (hbij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (x : ClosedD2) :
    Function.Injective (fderiv ℝ (chartAt Euc4 (discCoreMap4D D x.1) ∘ discCoreMap4D D) x.1) := by
  let p0 : StandardHandle := (x, ⟨0, mem_closedBall_self zero_le_one⟩)
  let incl : Euc 2 →L[ℝ] Euc4 := {
    toFun := fun u => euc2ProdToEuc4 (u, 0)
    map_add' := fun u v => by ext i; fin_cases i <;> simp [euc2ProdToEuc4]
    map_smul' := fun c u => by ext i; fin_cases i <;> simp [euc2ProdToEuc4]
    cont := continuous_euc2ProdToEuc4.comp (continuous_id.prodMk continuous_const) }
  have hincl_inj : Function.Injective incl := fun u v h => by
    simpa [incl] using congrArg (fun z : Euc4 => (euc4ToEuc2Prod z).1) h
  have hch_sm : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
      (chartAt Euc4 (D.extMap (handleToEuc4 p0))) (D.extMap (handleToEuc4 p0)) :=
    (contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := D.extMap (handleToEuc4 p0))).contMDiffAt
      ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
  have hdiff_ext : DifferentiableAt ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p0)) ∘ D.extMap)
      (handleToEuc4 p0) :=
    (contMDiffAt_iff_contDiffAt.mp (hch_sm.comp _ (D.contMDiff_extMap _))).differentiableAt (by simp)
  change Function.Injective (fderiv ℝ ((chartAt Euc4 (D.extMap (handleToEuc4 p0)) ∘ D.extMap) ∘ incl) x.1)
  rw [(hdiff_ext.hasFDerivAt.comp x.1 incl.hasFDerivAt).fderiv]
  exact (hbij p0).1.comp hincl_inj

/-- Unique transverse sheet hit of `swarmW09CSymRawMerA` on `F' (secondDisc k)`, strictly outside
all double points and all strip boxes `swarmW04HStripDiffeo ... '' {δ_s}`! -/
theorem swarmW09C_symRawMerA_unique_hit
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (QNF : SwarmW09CStage3BundleWithQNF η_fill P A) (k : QNF.B.S3.S.κ) :
    let S := QNF.B.S3.S
    let D := swarmW09CSymRawMerA (QNF.B.S3.pkg.CC.chart k).scale_four
    let i := (S.whitneyPair k).secondDisc
    ∃ y_hit : ClosedD2,
      D.core ⟨0, mem_closedBall_self zero_le_one⟩ = (S.F' i).core y_hit ∧
      IsManifoldTransverseAt 4 (discCoreMap4D D) (discCoreMap4D (S.F' i)) 0 y_hit.1 ∧
      y_hit.1 ∈ OpenD2 ∧
      y_hit.1 ∉ swarmW07SheetDP S i ∧
      (∀ (l : QNF.B.setup.col.D.κ) (side : Bool),
        pairArcIndex A QNF.B.setup.col.D.pair (l, side) = i →
        y_hit.1 ∉ swarmW04HStripDiffeo QNF.B.setup.col l side ''
          {w : Euc 2 | |w 0| ≤ 1 / 4 + QNF.B.setup.δ_s l side ∧ |w 1| ≤ QNF.B.setup.δ_s l side}) ∧
      (∀ p : StandardHandle, (p.1 : Euc 2) ≠ 0 → D.framing p ∉ stage3WhitneyObstacle P S.F') ∧
      (∀ (j : ι) (x y : ClosedD2), D.core x = (S.F' j).core y →
        j = i ∧ x = ⟨0, mem_closedBall_self zero_le_one⟩ ∧ y = y_hit) := by
  intro S D i
  let B := QNF.B
  let pkg := B.S3.pkg
  let C := (pkg.CC.chart k).chart
  have hR := (pkg.CC.chart k).scale_four
  let x₀ : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
  let z₀ : Euc4 := WithLp.toLp 2 ![(0 : ℝ), 0, -(3 / 5 : ℝ), 0]
  have hz₀_core : D.core x₀ = C.scaledEmbed z₀ := by
    change (swarmW09CSymChart35 C).scaledEmbed (symFlatMeridianA swarmW09CSymEtaM (x₀, ⟨0, mem_closedBall_self zero_le_one⟩)) =
      C.scaledEmbed z₀
    rw [swarmW09CSymChart35_scaledEmbed_eq]; congr 1
    ext j; fin_cases j <;> simp [symFlatMeridianA, swarmW09CSymScale35, x₀, z₀]
  have hz₀_ball4 : z₀ ∈ Metric.ball (0 : Euc4) 4 := by
    rw [mem_ball_zero_iff]
    have hsq : ‖z₀‖ ^ 2 = (3 / 5 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [z₀]
    nlinarith [norm_nonneg z₀]
  have hz₀_cl4 : z₀ ∈ Metric.closedBall (0 : Euc4) 4 := Metric.ball_subset_closedBall hz₀_ball4
  have hz₀_ne0 : z₀ ≠ 0 := fun h => by
    have := congrArg (fun v : Euc4 => v 2) h; simp [z₀] at this
  have hoff0 : ∀ p : StandardHandle, (p.1 : Euc 2) ≠ 0 → D.framing p ∉ stage3WhitneyObstacle P S.F' := by
    intro p hp hobs
    have hcl4 : swarmW09CSymScale35 • symFlatMeridianA swarmW09CSymEtaM p ∈ Metric.closedBall (0 : Euc4) 4 :=
      swarmW09C_sym35_mem_closedBall4 (Metric.ball_subset_closedBall (swarmW09C_symFlatMerA_mem_ball2 p))
    have hobs' : C.scaledEmbed (swarmW09CSymScale35 • symFlatMeridianA swarmW09CSymEtaM p) ∈
        stage3WhitneyObstacle P S.F' := by
      simpa [D, swarmW09CSymRawMerA, swarmW09CSymChart35_scaledEmbed_eq] using hobs
    rcases pkg.CC.clean k _ hcl4 hobs' with ⟨h2, _⟩ | ⟨h0, h1⟩
    · change (3 / 5 : ℝ) * (-1 + (1 / 16 : ℝ) * (p.2 : Euc 2) 0) = 0 at h2
      have hw0 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 0).trans (mem_closedBall_zero_iff.mp p.2.2))
      linarith
    · change (3 / 5 : ℝ) * ((1 / 8 : ℝ) * (p.1 : Euc 2) 0) = 0 at h0
      change (3 / 5 : ℝ) * ((1 / 8 : ℝ) * (p.1 : Euc 2) 1) = 0 at h1
      exact hp (by ext j; fin_cases j <;> simp <;> linarith)
  obtain ⟨y₀, hy₀⟩ := pkg.CC.planeB k z₀ hz₀_cl4 ⟨rfl, rfl⟩
  have hhit : D.core x₀ = (S.F' i).core y₀ := hz₀_core.trans hy₀.symm
  have huniq : ∀ (j : ι) (x y : ClosedD2), D.core x = (S.F' j).core y → j = i ∧ x = x₀ ∧ y = y₀ := by
    intro j x y hEq
    have hx0 : x = x₀ := Subtype.ext (by
      by_contra hne
      exact hoff0 (x, ⟨0, mem_closedBall_self zero_le_one⟩) hne (hEq ▸ Or.inr (mem_iUnion.mpr ⟨j, y, rfl⟩)))
    subst hx0
    have hjy : (j, y) = (i, y₀) := by
      by_contra hne
      exact pkg.CC.no_other_dp k z₀ hz₀_cl4 hz₀_ne0 j i y y₀ hne (hEq.symm.trans hz₀_core) hy₀
    exact ⟨congrArg Prod.fst hjy, rfl, congrArg Prod.snd hjy⟩
  have hy₀_open : y₀.1 ∈ OpenD2 := by
    by_contra hnot
    exact Set.disjoint_left.mp (pkg.CC.avoids_K_bdy k)
      (hy₀ ▸ C.scaledEmbed_subset_imgBall hR.le ⟨z₀, hz₀_cl4, rfl⟩)
      (Or.inr (mem_iUnion.mpr ⟨i, swarmW03_core_mem_boundary_of_not_open (S.F' i) y₀ hnot⟩))
  have hy₀_notDP : y₀.1 ∉ swarmW07SheetDP S i := by
    rintro ⟨_, j, v, hne, hEq⟩
    obtain ⟨hj, _, hv⟩ := huniq j x₀ v (hhit.trans (by convert hEq))
    exact hne (Prod.ext hj (hv.trans (Subtype.ext rfl)))
  have htr : IsManifoldTransverseAt 4 (discCoreMap4D D) (discCoreMap4D (S.F' i)) 0 y₀.1 := by
    refine swarmW07_isManifoldTransverseAt_of_subspaces hR hz₀_ball4
      (swarmW03_contMDiff_discCoreMap4D D).contMDiffAt
      (swarmW03_contMDiff_discCoreMap4D (S.F' i)).contMDiffAt
      (by rw [show (0 : Euc 2) = x₀.1 from rfl, discCoreMap4D_eq_core, hz₀_core])
      (by rw [discCoreMap4D_eq_core, hy₀])
      (swarmW09C_discCore_inj_fderiv D (swarmW09C_symRawMerA_bij hR) x₀)
      (swarmW09C_discCore_inj_fderiv (S.F' i) (S.F'_bij i) y₀)
      swarmW09CPlaneASubmodule swarmW09CPlaneBSubmodule
      swarmW09C_finrank_planeA swarmW09C_finrank_planeB swarmW09C_sup_planeA_planeB ?_ ?_
    · filter_upwards [Metric.isOpen_ball.mem_nhds (show (0 : Euc 2) ∈ Metric.ball (0 : Euc 2) (1 / 2) by simp)] with u hu
      have hu1 : u ∈ ClosedD2 := mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp hu).le.trans (by norm_num))
      refine ⟨swarmW09CSymScale35 • symFlatMeridianA swarmW09CSymEtaM (⟨u, hu1⟩, ⟨0, mem_closedBall_self zero_le_one⟩),
        Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) (Metric.ball_subset_ball (by norm_num : (7 / 8 : ℝ) ≤ 2)
          (swarmW09C_sym35_symFlatMerA_mem_ball_7_8 _)),
        (discCoreMap4D_eq_core D ⟨u, hu1⟩).trans (swarmW09CSymChart35_scaledEmbed_eq C _), ?_⟩
      change (swarmW09CSymScale35 • symFlatMeridianA swarmW09CSymEtaM _ - z₀) 2 = 0 ∧
        (swarmW09CSymScale35 • symFlatMeridianA swarmW09CSymEtaM _ - z₀) 3 = 0
      simp [symFlatMeridianA, swarmW09CSymScale35, z₀]
    · have hopen_img : IsOpen (C.scaledEmbed '' {z : Euc4 | z ∈ Metric.ball (0 : Euc4) 4 ∧ z 2 < 0}) := by
        have h4lt : (4 : ℝ) < C.radius / C.scale := (lt_div_iff₀ C.scale_pos).mpr hR
        exact C.scaledEmbed_isOpen_of_subset_ball
          (Metric.isOpen_ball.inter (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous continuous_const))
          (Set.inter_subset_left.trans (Metric.ball_subset_ball h4lt.le))
      have hy₀_mem : discCoreMap4D (S.F' i) y₀.1 ∈
          C.scaledEmbed '' {z : Euc4 | z ∈ Metric.ball (0 : Euc4) 4 ∧ z 2 < 0} := by
        rw [discCoreMap4D_eq_core, hy₀]; exact ⟨z₀, ⟨hz₀_ball4, by simp [z₀]⟩, rfl⟩
      have hnhds := (swarmW03_contMDiff_discCoreMap4D (S.F' i)).continuous.continuousAt.preimage_mem_nhds
        (hopen_img.mem_nhds hy₀_mem)
      filter_upwards [Filter.inter_mem (Metric.isOpen_ball.mem_nhds hy₀_open) hnhds] with v ⟨hv_open, z, ⟨hz4, hz2⟩, hvz⟩
      have hv_cl : v ∈ ClosedD2 := Metric.ball_subset_closedBall hv_open
      have hobs : C.scaledEmbed z ∈ stage3WhitneyObstacle P S.F' :=
        hvz ▸ ((discCoreMap4D_eq_core (S.F' i) ⟨v, hv_cl⟩) ▸ Or.inr (mem_iUnion.mpr ⟨i, ⟨v, hv_cl⟩, rfl⟩))
      rcases pkg.CC.clean k z (Metric.ball_subset_closedBall hz4) hobs with ⟨h2z, _⟩ | ⟨h0z, h1z⟩
      · linarith
      · exact ⟨z, hz4, hvz.symm, by change (z - z₀) 0 = 0 ∧ (z - z₀) 1 = 0; simp [z₀, h0z, h1z]⟩
  -- Strip-box avoidance via `sA = √(1 + (3/5) ε_c) > 1 + (7/25) ε_c`!
  have hy₀_notE : ∀ (l : B.setup.col.D.κ) (side : Bool),
      pairArcIndex A B.setup.col.D.pair (l, side) = i →
      y₀.1 ∉ swarmW04HStripDiffeo B.setup.col l side ''
        {w : Euc 2 | |w 0| ≤ 1 / 4 + B.setup.δ_s l side ∧ |w 1| ≤ B.setup.δ_s l side} := by
    intro l side hidx
    let k' := B.eκ k
    set ε_c := (B.setup.itemC k').ε_c
    have hε0 := (B.setup.itemC k').hε_c_pos
    have hεle := (B.setup.itemC k').hε_c_le
    set sA : ℝ := Real.sqrt (1 + (3 / 5 : ℝ) * ε_c)
    have hsA_gt : 1 + (7 / 25 : ℝ) * ε_c < sA := by
      have hsq : (1 + (7 / 25 : ℝ) * ε_c) ^ 2 < sA ^ 2 := by
        rw [Real.sq_sqrt (by linarith)]; nlinarith
      nlinarith [Real.sqrt_nonneg (1 + (3 / 5 : ℝ) * ε_c)]
    have hsA_lt : sA < 1 + (3 / 10 : ℝ) * ε_c := by
      have hsq : sA ^ 2 < (1 + (3 / 10 : ℝ) * ε_c) ^ 2 := by
        rw [Real.sq_sqrt (by linarith)]; nlinarith
      nlinarith [Real.sqrt_nonneg (1 + (3 / 5 : ℝ) * ε_c)]
    let wA : Euc 2 := mkEuc2 (sA / 4) 0
    have hwA_box : swarmW04HStripDiffeo B.setup.col k' false wA ∈
        swarmW04HStripOpenBox B.setup.col k' false := by
      refine ⟨wA, ⟨?_, ?_⟩, rfl⟩
      · change |sA / 4| < 1 / 4 + B.setup.col.D.stripMargin k' false / 2
        rw [abs_of_pos (by linarith)]
        have hm := B.setup.h2ε_lt_margin k' false
        change 2 * ε_c < B.setup.col.D.stripMargin k' false / 2 at hm
        linarith
      · change |(0 : ℝ)| < B.setup.col.D.stripMargin k' false / 2
        rw [abs_zero]; exact half_pos (B.setup.col.D.stripMargin_pos k' false)
    let uA : ClosedD2 := ⟨swarmW04HStripDiffeo B.setup.col k' false wA,
      Metric.ball_subset_closedBall (swarmW04HStripOpenBox_subset_openD2 B.setup.col k' false hwA_box)⟩
    have huA_eq : (A.F (B.setup.col.D.pair k').secondDisc).core uA =
        (B.setup.itemC k').cornerChart.chart.scaledEmbed z₀ := by
      rw [(B.setup.itemC k').corner_scaledEmbed_eq z₀ hz₀_cl4]
      have hpar : close2CornerEmbedUnit true (ε_c • z₀) = parabSheetG (WithLp.toLp 2 ![(0 : ℝ), sA]) := by
        apply euc4_ext
        · change ε_c * z₀ 3 = 0; simp [z₀]
        · change (1 : ℝ) * Real.sqrt (1 - (ε_c * z₀ 0 + ε_c * z₀ 2)) = sA
          simp [z₀, sA]; ring_nf
        · change ε_c * z₀ 2 - ε_c * z₀ 0 = 1 - sA ^ 2
          rw [Real.sq_sqrt (by linarith)]; simp [z₀]; ring
        · change ε_c * z₀ 1 = 0; simp [z₀]
      rw [hpar]
      have hsh := swarmW04H_strip_sheet_eq B.setup.col k' false (w := wA)
        (by change |4 * (sA / 4)| ≤ 1 + B.setup.col.ρ_c k' / 4
            rw [show 4 * (sA / 4) = sA by ring, abs_of_pos (by linarith)]
            have hρ := B.setup.h2ε_lt_ρc k'
            change 2 * ε_c < B.setup.col.ρ_c k' / 4 at hρ; linarith)
        (by change |(0 : ℝ)| < B.setup.col.ρ_c k' / 4; rw [abs_zero]; exact div_pos (B.setup.col.ρ_c_pos k') (by norm_num))
      simp only [Bool.false_eq_true, ↓reduceIte, pairArcIndex] at hsh
      have hwA_simp : (WithLp.toLp 2 ![wA 1, 4 * wA 0] : Euc 2) = WithLp.toLp 2 ![(0 : ℝ), sA] := by
        ext j; fin_cases j <;> simp [wA, mkEuc2]; ring
      rw [hwA_simp] at hsh
      exact ((A.F (B.setup.col.D.pair k').secondDisc).extMap_eq
        (uA, ⟨0, mem_closedBall_self zero_le_one⟩)).symm.trans hsh.symm
    have hy₀_eq_uA : y₀ = uA := by
      by_contra hne
      have hy_A : (A.F (B.setup.col.D.pair k').secondDisc).core y₀ =
          (B.setup.itemC k').cornerChart.chart.scaledEmbed z₀ := by
        rw [← B.hpair_snd k, ← B.hcoreF, hy₀, B.hchart_eq k]
      exact B.setup.corner_no_other_dp k' hz₀_cl4 hz₀_ne0 (fun h => hne (congrArg Prod.snd h)) hy_A huA_eq
    rw [hy₀_eq_uA]
    rintro ⟨w, ⟨hw0, hw1⟩, hEq⟩
    by_cases hls : (l, side) = (k', false)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hls
      have hw_eq : w = wA := (swarmW04HStripDiffeo B.setup.col k' false).injective hEq
      have h0 := congrArg (fun p : Euc 2 => p 0) hw_eq
      change w 0 = sA / 4 at h0
      rw [h0, abs_of_pos (by linarith)] at hw0
      have hδ := B.setup.hδ_s_lt_merA k'
      have hA := swarmW09C_meridianNormalA_snd_lt
      nlinarith
    · have hδlt : B.setup.δ_s l side < B.setup.col.D.stripMargin l side / 2 := B.setup.hδ_s_lt l side
      have hmem_ls : uA.1 ∈ swarmW04HStripOpenBox B.setup.col l side :=
        ⟨w, ⟨lt_of_le_of_lt hw0 (by linarith only [hδlt]), lt_of_le_of_lt hw1 hδlt⟩, hEq⟩
      exact Set.disjoint_left.mp (swarmW04HStripOpenBox_disjoint B.setup.col hls (hidx.trans (B.hpair_snd k)))
        hmem_ls hwA_box
  exact ⟨y₀, hhit, htr, hy₀_open, hy₀_notDP, hy₀_notE, hoff0, huniq⟩

/-- Unique transverse sheet hit of `swarmW09CSymRawMerB` on `F' (firstDisc k)`, strictly outside
all double points and all strip boxes `swarmW04HStripDiffeo ... '' {δ_s}`! -/
theorem swarmW09C_symRawMerB_unique_hit
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (QNF : SwarmW09CStage3BundleWithQNF η_fill P A) (k : QNF.B.S3.S.κ) :
    let S := QNF.B.S3.S
    let D := swarmW09CSymRawMerB (QNF.B.S3.pkg.CC.chart k).scale_four
    let i := (S.whitneyPair k).firstDisc
    ∃ y_hit : ClosedD2,
      D.core ⟨0, mem_closedBall_self zero_le_one⟩ = (S.F' i).core y_hit ∧
      IsManifoldTransverseAt 4 (discCoreMap4D D) (discCoreMap4D (S.F' i)) 0 y_hit.1 ∧
      y_hit.1 ∈ OpenD2 ∧
      y_hit.1 ∉ swarmW07SheetDP S i ∧
      (∀ (l : QNF.B.setup.col.D.κ) (side : Bool),
        pairArcIndex A QNF.B.setup.col.D.pair (l, side) = i →
        y_hit.1 ∉ swarmW04HStripDiffeo QNF.B.setup.col l side ''
          {w : Euc 2 | |w 0| ≤ 1 / 4 + QNF.B.setup.δ_s l side ∧ |w 1| ≤ QNF.B.setup.δ_s l side}) ∧
      (∀ p : StandardHandle, (p.1 : Euc 2) ≠ 0 → D.framing p ∉ stage3WhitneyObstacle P S.F') ∧
      (∀ (j : ι) (x y : ClosedD2), D.core x = (S.F' j).core y →
        j = i ∧ x = ⟨0, mem_closedBall_self zero_le_one⟩ ∧ y = y_hit) := by
  intro S D i
  let B := QNF.B
  let pkg := B.S3.pkg
  let C := (pkg.CC.chart k).chart
  have hR := (pkg.CC.chart k).scale_four
  let x₀ : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
  let z₀ : Euc4 := WithLp.toLp 2 ![-(3 / 5 : ℝ), 0, 0, 0]
  have hz₀_core : D.core x₀ = C.scaledEmbed z₀ := by
    change (swarmW09CSymChart35 C).scaledEmbed (symFlatMeridianB swarmW09CSymEtaM (x₀, ⟨0, mem_closedBall_self zero_le_one⟩)) =
      C.scaledEmbed z₀
    rw [swarmW09CSymChart35_scaledEmbed_eq]; congr 1
    ext j; fin_cases j <;> simp [symFlatMeridianB, swarmW09CSymScale35, x₀, z₀]
  have hz₀_ball4 : z₀ ∈ Metric.ball (0 : Euc4) 4 := by
    rw [mem_ball_zero_iff]
    have hsq : ‖z₀‖ ^ 2 = (3 / 5 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [z₀]
    nlinarith [norm_nonneg z₀]
  have hz₀_cl4 : z₀ ∈ Metric.closedBall (0 : Euc4) 4 := Metric.ball_subset_closedBall hz₀_ball4
  have hz₀_ne0 : z₀ ≠ 0 := fun h => by
    have := congrArg (fun v : Euc4 => v 0) h; simp [z₀] at this
  have hoff0 : ∀ p : StandardHandle, (p.1 : Euc 2) ≠ 0 → D.framing p ∉ stage3WhitneyObstacle P S.F' := by
    intro p hp hobs
    have hcl4 : swarmW09CSymScale35 • symFlatMeridianB swarmW09CSymEtaM p ∈ Metric.closedBall (0 : Euc4) 4 :=
      swarmW09C_sym35_mem_closedBall4 (Metric.ball_subset_closedBall (swarmW09C_symFlatMerB_mem_ball2 p))
    have hobs' : C.scaledEmbed (swarmW09CSymScale35 • symFlatMeridianB swarmW09CSymEtaM p) ∈
        stage3WhitneyObstacle P S.F' := by
      simpa [D, swarmW09CSymRawMerB, swarmW09CSymChart35_scaledEmbed_eq] using hobs
    rcases pkg.CC.clean k _ hcl4 hobs' with ⟨h2, h3⟩ | ⟨h0, _⟩
    · change (3 / 5 : ℝ) * ((1 / 8 : ℝ) * (p.1 : Euc 2) 0) = 0 at h2
      change (3 / 5 : ℝ) * ((1 / 8 : ℝ) * (p.1 : Euc 2) 1) = 0 at h3
      exact hp (by ext j; fin_cases j <;> simp <;> linarith)
    · change (3 / 5 : ℝ) * (-1 + (1 / 16 : ℝ) * (p.2 : Euc 2) 0) = 0 at h0
      have hw0 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 0).trans (mem_closedBall_zero_iff.mp p.2.2))
      linarith
  obtain ⟨y₀, hy₀⟩ := pkg.CC.planeA k z₀ hz₀_cl4 ⟨rfl, rfl⟩
  have hhit : D.core x₀ = (S.F' i).core y₀ := hz₀_core.trans hy₀.symm
  have huniq : ∀ (j : ι) (x y : ClosedD2), D.core x = (S.F' j).core y → j = i ∧ x = x₀ ∧ y = y₀ := by
    intro j x y hEq
    have hx0 : x = x₀ := Subtype.ext (by
      by_contra hne
      exact hoff0 (x, ⟨0, mem_closedBall_self zero_le_one⟩) hne (hEq ▸ Or.inr (mem_iUnion.mpr ⟨j, y, rfl⟩)))
    subst hx0
    have hjy : (j, y) = (i, y₀) := by
      by_contra hne
      exact pkg.CC.no_other_dp k z₀ hz₀_cl4 hz₀_ne0 j i y y₀ hne (hEq.symm.trans hz₀_core) hy₀
    exact ⟨congrArg Prod.fst hjy, rfl, congrArg Prod.snd hjy⟩
  have hy₀_open : y₀.1 ∈ OpenD2 := by
    by_contra hnot
    exact Set.disjoint_left.mp (pkg.CC.avoids_K_bdy k)
      (hy₀ ▸ C.scaledEmbed_subset_imgBall hR.le ⟨z₀, hz₀_cl4, rfl⟩)
      (Or.inr (mem_iUnion.mpr ⟨i, swarmW03_core_mem_boundary_of_not_open (S.F' i) y₀ hnot⟩))
  have hy₀_notDP : y₀.1 ∉ swarmW07SheetDP S i := by
    rintro ⟨_, j, v, hne, hEq⟩
    obtain ⟨hj, _, hv⟩ := huniq j x₀ v (hhit.trans (by convert hEq))
    exact hne (Prod.ext hj (hv.trans (Subtype.ext rfl)))
  have htr : IsManifoldTransverseAt 4 (discCoreMap4D D) (discCoreMap4D (S.F' i)) 0 y₀.1 := by
    refine swarmW07_isManifoldTransverseAt_of_subspaces hR hz₀_ball4
      (swarmW03_contMDiff_discCoreMap4D D).contMDiffAt
      (swarmW03_contMDiff_discCoreMap4D (S.F' i)).contMDiffAt
      (by rw [show (0 : Euc 2) = x₀.1 from rfl, discCoreMap4D_eq_core, hz₀_core])
      (by rw [discCoreMap4D_eq_core, hy₀])
      (swarmW09C_discCore_inj_fderiv D (swarmW09C_symRawMerB_bij hR) x₀)
      (swarmW09C_discCore_inj_fderiv (S.F' i) (S.F'_bij i) y₀)
      swarmW09CPlaneBSubmodule swarmW09CPlaneASubmodule
      swarmW09C_finrank_planeB swarmW09C_finrank_planeA
      (by rw [sup_comm]; exact swarmW09C_sup_planeA_planeB) ?_ ?_
    · filter_upwards [Metric.isOpen_ball.mem_nhds (show (0 : Euc 2) ∈ Metric.ball (0 : Euc 2) (1 / 2) by simp)] with u hu
      have hu1 : u ∈ ClosedD2 := mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp hu).le.trans (by norm_num))
      refine ⟨swarmW09CSymScale35 • symFlatMeridianB swarmW09CSymEtaM (⟨u, hu1⟩, ⟨0, mem_closedBall_self zero_le_one⟩),
        Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) (Metric.ball_subset_ball (by norm_num : (7 / 8 : ℝ) ≤ 2)
          (swarmW09C_sym35_symFlatMerB_mem_ball_7_8 _)),
        (discCoreMap4D_eq_core D ⟨u, hu1⟩).trans (swarmW09CSymChart35_scaledEmbed_eq C _), ?_⟩
      change (swarmW09CSymScale35 • symFlatMeridianB swarmW09CSymEtaM _ - z₀) 0 = 0 ∧
        (swarmW09CSymScale35 • symFlatMeridianB swarmW09CSymEtaM _ - z₀) 1 = 0
      simp [symFlatMeridianB, swarmW09CSymScale35, z₀]
    · have hopen_img : IsOpen (C.scaledEmbed '' {z : Euc4 | z ∈ Metric.ball (0 : Euc4) 4 ∧ z 0 < 0}) := by
        have h4lt : (4 : ℝ) < C.radius / C.scale := (lt_div_iff₀ C.scale_pos).mpr hR
        exact C.scaledEmbed_isOpen_of_subset_ball
          (Metric.isOpen_ball.inter (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous continuous_const))
          (Set.inter_subset_left.trans (Metric.ball_subset_ball h4lt.le))
      have hy₀_mem : discCoreMap4D (S.F' i) y₀.1 ∈
          C.scaledEmbed '' {z : Euc4 | z ∈ Metric.ball (0 : Euc4) 4 ∧ z 0 < 0} := by
        rw [discCoreMap4D_eq_core, hy₀]; exact ⟨z₀, ⟨hz₀_ball4, by simp [z₀]⟩, rfl⟩
      have hnhds := (swarmW03_contMDiff_discCoreMap4D (S.F' i)).continuous.continuousAt.preimage_mem_nhds
        (hopen_img.mem_nhds hy₀_mem)
      filter_upwards [Filter.inter_mem (Metric.isOpen_ball.mem_nhds hy₀_open) hnhds] with v ⟨hv_open, z, ⟨hz4, hz0⟩, hvz⟩
      have hv_cl : v ∈ ClosedD2 := Metric.ball_subset_closedBall hv_open
      have hobs : C.scaledEmbed z ∈ stage3WhitneyObstacle P S.F' :=
        hvz ▸ ((discCoreMap4D_eq_core (S.F' i) ⟨v, hv_cl⟩) ▸ Or.inr (mem_iUnion.mpr ⟨i, ⟨v, hv_cl⟩, rfl⟩))
      rcases pkg.CC.clean k z (Metric.ball_subset_closedBall hz4) hobs with ⟨h2z, h3z⟩ | ⟨h0z, _⟩
      · exact ⟨z, hz4, hvz.symm, by change (z - z₀) 2 = 0 ∧ (z - z₀) 3 = 0; simp [z₀, h2z, h3z]⟩
      · linarith
  have hy₀_notE : ∀ (l : B.setup.col.D.κ) (side : Bool),
      pairArcIndex A B.setup.col.D.pair (l, side) = i →
      y₀.1 ∉ swarmW04HStripDiffeo B.setup.col l side ''
        {w : Euc 2 | |w 0| ≤ 1 / 4 + B.setup.δ_s l side ∧ |w 1| ≤ B.setup.δ_s l side} := by
    intro l side hidx
    let k' := B.eκ k
    set ε_c := (B.setup.itemC k').ε_c
    have hε0 := (B.setup.itemC k').hε_c_pos
    have hεle := (B.setup.itemC k').hε_c_le
    set sB : ℝ := Real.sqrt (1 + (3 / 5 : ℝ) * ε_c)
    have hsB_gt : 1 + (7 / 25 : ℝ) * ε_c < sB := by
      have hsq : (1 + (7 / 25 : ℝ) * ε_c) ^ 2 < sB ^ 2 := by
        rw [Real.sq_sqrt (by linarith)]; nlinarith
      nlinarith [Real.sqrt_nonneg (1 + (3 / 5 : ℝ) * ε_c)]
    have hsB_lt : sB < 1 + (3 / 10 : ℝ) * ε_c := by
      have hsq : sB ^ 2 < (1 + (3 / 10 : ℝ) * ε_c) ^ 2 := by
        rw [Real.sq_sqrt (by linarith)]; nlinarith
      nlinarith [Real.sqrt_nonneg (1 + (3 / 5 : ℝ) * ε_c)]
    let wB : Euc 2 := mkEuc2 (sB / 4) 0
    have hwB_box : swarmW04HStripDiffeo B.setup.col k' true wB ∈
        swarmW04HStripOpenBox B.setup.col k' true := by
      refine ⟨wB, ⟨?_, ?_⟩, rfl⟩
      · change |sB / 4| < 1 / 4 + B.setup.col.D.stripMargin k' true / 2
        rw [abs_of_pos (by linarith)]
        have hm := B.setup.h2ε_lt_margin k' true
        change 2 * ε_c < B.setup.col.D.stripMargin k' true / 2 at hm
        linarith
      · change |(0 : ℝ)| < B.setup.col.D.stripMargin k' true / 2
        rw [abs_zero]; exact half_pos (B.setup.col.D.stripMargin_pos k' true)
    let uB : ClosedD2 := ⟨swarmW04HStripDiffeo B.setup.col k' true wB,
      Metric.ball_subset_closedBall (swarmW04HStripOpenBox_subset_openD2 B.setup.col k' true hwB_box)⟩
    have huB_eq : (A.F (B.setup.col.D.pair k').firstDisc).core uB =
        (B.setup.itemC k').cornerChart.chart.scaledEmbed z₀ := by
      rw [(B.setup.itemC k').corner_scaledEmbed_eq z₀ hz₀_cl4]
      have hpar : close2CornerEmbedUnit true (ε_c • z₀) = parabSheetF (WithLp.toLp 2 ![sB, (0 : ℝ)]) := by
        apply euc4_ext
        · change ε_c * z₀ 3 = 0; simp [z₀]
        · change (1 : ℝ) * Real.sqrt (1 - (ε_c * z₀ 0 + ε_c * z₀ 2)) = sB
          simp [z₀, sB]; ring_nf
        · change ε_c * z₀ 2 - ε_c * z₀ 0 = sB ^ 2 - 1
          rw [Real.sq_sqrt (by linarith)]; simp [z₀]; ring
        · change ε_c * z₀ 1 = 0; simp [z₀]
      rw [hpar]
      have hsh := swarmW04H_strip_sheet_eq B.setup.col k' true (w := wB)
        (by change |4 * (sB / 4)| ≤ 1 + B.setup.col.ρ_c k' / 4
            rw [show 4 * (sB / 4) = sB by ring, abs_of_pos (by linarith)]
            have hρ := B.setup.h2ε_lt_ρc k'
            change 2 * ε_c < B.setup.col.ρ_c k' / 4 at hρ; linarith)
        (by change |(0 : ℝ)| < B.setup.col.ρ_c k' / 4; rw [abs_zero]; exact div_pos (B.setup.col.ρ_c_pos k') (by norm_num))
      simp only [↓reduceIte, pairArcIndex] at hsh
      have hwB_simp : (WithLp.toLp 2 ![4 * wB 0, if B.setup.col.orient k' = true then -wB 1 else wB 1] : Euc 2) =
          WithLp.toLp 2 ![sB, (0 : ℝ)] := by
        ext j; fin_cases j <;> simp [wB, mkEuc2]; ring
      rw [hwB_simp] at hsh
      exact ((A.F (B.setup.col.D.pair k').firstDisc).extMap_eq
        (uB, ⟨0, mem_closedBall_self zero_le_one⟩)).symm.trans hsh.symm
    have hy₀_eq_uB : y₀ = uB := by
      by_contra hne
      have hy_A : (A.F (B.setup.col.D.pair k').firstDisc).core y₀ =
          (B.setup.itemC k').cornerChart.chart.scaledEmbed z₀ := by
        rw [← B.hpair_fst k, ← B.hcoreF, hy₀, B.hchart_eq k]
      exact B.setup.corner_no_other_dp k' hz₀_cl4 hz₀_ne0 (fun h => hne (congrArg Prod.snd h)) hy_A huB_eq
    rw [hy₀_eq_uB]
    rintro ⟨w, ⟨hw0, hw1⟩, hEq⟩
    by_cases hls : (l, side) = (k', true)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hls
      have hw_eq : w = wB := (swarmW04HStripDiffeo B.setup.col k' true).injective hEq
      have h0 := congrArg (fun p : Euc 2 => p 0) hw_eq
      change w 0 = sB / 4 at h0
      rw [h0, abs_of_pos (by linarith)] at hw0
      have hδ := B.setup.hδ_s_lt_merB k'
      have hB := swarmW09C_meridianNormalB_snd_lt
      nlinarith
    · have hδlt : B.setup.δ_s l side < B.setup.col.D.stripMargin l side / 2 := B.setup.hδ_s_lt l side
      have hmem_ls : uB.1 ∈ swarmW04HStripOpenBox B.setup.col l side :=
        ⟨w, ⟨lt_of_le_of_lt hw0 (by linarith only [hδlt]), lt_of_le_of_lt hw1 hδlt⟩, hEq⟩
      exact Set.disjoint_left.mp (swarmW04HStripOpenBox_disjoint B.setup.col hls (hidx.trans (B.hpair_fst k)))
        hmem_ls hwB_box
  exact ⟨y₀, hhit, htr, hy₀_open, hy₀_notDP, hy₀_notE, hoff0, huniq⟩

/-- Both `swarmW09CSymRawMerA` and `swarmW09CSymRawMerB` are disjoint from ALL Whitney cores `W_l.core`. -/
lemma swarmW09C_symRawMer_disj_whitney
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (QNF : SwarmW09CStage3BundleWithQNF η_fill P A) (k l : QNF.B.S3.S.κ) :
    Disjoint (Set.range (swarmW09CSymRawMerA (QNF.B.S3.pkg.CC.chart k).scale_four).framing)
      (Set.range (QNF.B.S3.S.whitney l).core) ∧
    Disjoint (Set.range (swarmW09CSymRawMerB (QNF.B.S3.pkg.CC.chart k).scale_four).framing)
      (Set.range (QNF.B.S3.S.whitney l).core) := by
  constructor
  · rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ ⟨x, hx⟩
    have hcl4 : swarmW09CSymScale35 • symFlatMeridianA swarmW09CSymEtaM p ∈ Metric.closedBall (0 : Euc4) 4 :=
      swarmW09C_sym35_mem_closedBall4 (Metric.ball_subset_closedBall (swarmW09C_symFlatMerA_mem_ball2 p))
    have hx' : (QNF.B.S3.S.whitney l).core x =
        (QNF.B.S3.pkg.CC.chart k).chart.scaledEmbed (swarmW09CSymScale35 • symFlatMeridianA swarmW09CSymEtaM p) :=
      hx.trans (swarmW09CSymChart35_scaledEmbed_eq _ _)
    by_cases hkl : k = l
    · subst hkl
      have hQ := QNF.hQNF_own_sub k x _ hcl4 hx'
      have h2 := hQ.2.2.1
      change 0 ≤ (3 / 5 : ℝ) * (-1 + (1 / 16 : ℝ) * (p.2 : Euc 2) 0) at h2
      have hw0 := (abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 0).trans (mem_closedBall_zero_iff.mp p.2.2))).2
      linarith
    · exact Set.disjoint_left.mp (QNF.hQNF_foreign k l hkl) ⟨_, hcl4, rfl⟩ ⟨x, hx'⟩
  · rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ ⟨x, hx⟩
    have hcl4 : swarmW09CSymScale35 • symFlatMeridianB swarmW09CSymEtaM p ∈ Metric.closedBall (0 : Euc4) 4 :=
      swarmW09C_sym35_mem_closedBall4 (Metric.ball_subset_closedBall (swarmW09C_symFlatMerB_mem_ball2 p))
    have hx' : (QNF.B.S3.S.whitney l).core x =
        (QNF.B.S3.pkg.CC.chart k).chart.scaledEmbed (swarmW09CSymScale35 • symFlatMeridianB swarmW09CSymEtaM p) :=
      hx.trans (swarmW09CSymChart35_scaledEmbed_eq _ _)
    by_cases hkl : k = l
    · subst hkl
      have hQ := QNF.hQNF_own_sub k x _ hcl4 hx'
      have h0 := hQ.1
      change 0 ≤ (3 / 5 : ℝ) * (-1 + (1 / 16 : ℝ) * (p.2 : Euc 2) 0) at h0
      have hw0 := (abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 0).trans (mem_closedBall_zero_iff.mp p.2.2))).2
      linarith
    · exact Set.disjoint_left.mp (QNF.hQNF_foreign k l hkl) ⟨_, hcl4, rfl⟩ ⟨x, hx'⟩

omit [SecondCountableTopology M] in
/-- `swarmW09CSymRawMerA` and `swarmW09CSymRawMerB` are disjoint from each other at every corner `k`. -/
lemma swarmW09C_symRawMerA_disj_symRawMerB {C : SmoothChart4D M K} (hR : 4 * C.scale < C.radius) :
    Disjoint (Set.range (swarmW09CSymRawMerA hR).framing)
      (Set.range (swarmW09CSymRawMerB hR).framing) := by
  rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
  have h1 := (swarmW09CSymChart35 C).scaledEmbed_injOn (swarmW09CSymChart35_scale_four hR).le
    (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) (swarmW09C_symFlatMerB_mem_ball2 q)))
    (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) (swarmW09C_symFlatMerA_mem_ball2 p)))
    hq
  have h2 := congrArg (fun v : Euc4 => v 2) h1
  change (1 / 8 : ℝ) * (q.1 : Euc 2) 0 = -1 + (1 / 16 : ℝ) * (p.2 : Euc 2) 0 at h2
  have hq0 := (abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.1 0).trans (mem_closedBall_zero_iff.mp q.1.2))).1
  have hp0 := (abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 0).trans (mem_closedBall_zero_iff.mp p.2.2))).2
  linarith

/-! ## Section 4: Unique Transverse Whitney Hit `x_sym k` at `symHitPole` -/

/-- The local sphere parameterization `v ↦ symCore ε (sphereReflectTo symHitPole (sphereS2HemispherePlus v))`
has tangent space spanning `{z 0 = 0 ∧ z 2 = 0}` at `v = 0`! -/
private lemma swarmW09C_symHitPole_fderiv_coords (ε : ℝ) :
    let γ : Euc 2 → Euc4 := fun v => symCore ε (sphereReflectTo symHitPole (sphereS2HemispherePlus v))
    ContDiffAt ℝ ∞ γ 0 ∧
    γ 0 = DiffTop.cliffordParam 1 (0, 0) ∧
    (∀ v : Euc 2, fderiv ℝ γ 0 v = WithLp.toLp 2 ![(0 : ℝ), 2 * v 0, 0, 2 * v 1]) := by
  intro γ
  have hrefl_eq : ∀ x : Euc 3, sphereReflectTo symHitPole x = WithLp.toLp 2 ![x 2, x 1, x 0] := fun x => by
    unfold sphereReflectTo
    have hne : symHitPole.1 ≠ northPoleS2.1 := fun he => by
      have := congrArg (fun v : Euc 3 => v 0) he; simp [symHitPole, northPoleS2] at this
    simp only [hne, ↓reduceIte]
    have hinner : ∀ a b : Euc 3, inner ℝ a b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := fun a b => by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]; simp; ring
    have hw_sq : ‖symHitPole.1 - northPoleS2.1‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [PiLp.sub_apply, symHitPole, northPoleS2]; norm_num
    rw [hw_sq]
    ext i; fin_cases i <;> simp [hinner, symHitPole, northPoleS2]
  have hh_val : ∀ v : Euc 2, sphereReflectTo symHitPole (sphereS2HemispherePlus v) =
      WithLp.toLp 2 ![(1 - v 0 ^ 2 - v 1 ^ 2) / (1 + v 0 ^ 2 + v 1 ^ 2),
        2 * v 1 / (1 + v 0 ^ 2 + v 1 ^ 2),
        2 * v 0 / (1 + v 0 ^ 2 + v 1 ^ 2)] := fun v => by
    rw [hrefl_eq]
    have hden : stereoDenom v = 1 + v 0 ^ 2 + v 1 ^ 2 := rfl
    ext i; fin_cases i <;> simp [sphereS2HemispherePlus, hden]
  let gRat : Euc 2 → Euc4 := fun v =>
    WithLp.toLp 2 ![(1 - v 0 ^ 2 - v 1 ^ 2) / (1 + v 0 ^ 2 + v 1 ^ 2),
      2 * v 0 / (1 + v 0 ^ 2 + v 1 ^ 2),
      (1 - v 0 ^ 2 - v 1 ^ 2) / (1 + v 0 ^ 2 + v 1 ^ 2),
      2 * v 1 / (1 + v 0 ^ 2 + v 1 ^ 2)]
  have hγ_ev : γ =ᶠ[𝓝 (0 : Euc 2)] gRat := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4))] with v hv
    have hvn : ‖v‖ < 1 / 4 := mem_ball_zero_iff.mp hv
    have hv0 : |v 0| < 1 / 4 := lt_of_le_of_lt (by simpa using PiLp.norm_apply_le v 0) hvn
    have hv1 : |v 1| < 1 / 4 := lt_of_le_of_lt (by simpa using PiLp.norm_apply_le v 1) hvn
    have hden_ge : 1 ≤ 1 + v 0 ^ 2 + v 1 ^ 2 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have hb0 : |2 * v 0 / (1 + v 0 ^ 2 + v 1 ^ 2)| ≤ 3 / 4 := by
      rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < 1 + v 0 ^ 2 + v 1 ^ 2),
        div_le_iff₀ (by linarith), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hb1 : |2 * v 1 / (1 + v 0 ^ 2 + v 1 ^ 2)| ≤ 3 / 4 := by
      rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < 1 + v 0 ^ 2 + v 1 ^ 2),
        div_le_iff₀ (by linarith), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    change symCore ε (sphereReflectTo symHitPole (sphereS2HemispherePlus v)) = gRat v
    rw [hh_val v]
    ext i; fin_cases i
    · simp [symCore, gRat, symB1_eq_zero hb0]
    · simp [symCore, gRat, symB2_eq_zero (by linarith : |2 * v 0 / (1 + v 0 ^ 2 + v 1 ^ 2)| ≤ 13 / 16)]
    · simp [symCore, gRat, symB1_eq_zero hb1]
    · simp [symCore, gRat, symB2_eq_zero (by linarith : |2 * v 1 / (1 + v 0 ^ 2 + v 1 ^ 2)| ≤ 13 / 16)]
  have hp0 : ContDiff ℝ ∞ (fun v : Euc 2 => v 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hp1 : ContDiff ℝ ∞ (fun v : Euc 2 => v 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have hgRat_cd : ContDiff ℝ ∞ gRat := by
    have hden_cd : ContDiff ℝ ∞ (fun v : Euc 2 => 1 + v 0 ^ 2 + v 1 ^ 2) :=
      (contDiff_const.add (hp0.pow 2)).add (hp1.pow 2)
    have hden_ne : ∀ v : Euc 2, 1 + v 0 ^ 2 + v 1 ^ 2 ≠ 0 := fun v => by
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have hcA : ContDiff ℝ ∞ (fun v : Euc 2 => (1 - v 0 ^ 2 - v 1 ^ 2) / (1 + v 0 ^ 2 + v 1 ^ 2)) :=
      ((contDiff_const.sub (hp0.pow 2)).sub (hp1.pow 2)).div hden_cd hden_ne
    have hcB : ContDiff ℝ ∞ (fun v : Euc 2 => 2 * v 0 / (1 + v 0 ^ 2 + v 1 ^ 2)) :=
      (contDiff_const.mul hp0).div hden_cd hden_ne
    have hcC : ContDiff ℝ ∞ (fun v : Euc 2 => 2 * v 1 / (1 + v 0 ^ 2 + v 1 ^ 2)) :=
      (contDiff_const.mul hp1).div hden_cd hden_ne
    have hfun : gRat = fun v : Euc 2 => (EuclideanSpace.equiv (Fin 4) ℝ).symm
        ![(1 - v 0 ^ 2 - v 1 ^ 2) / (1 + v 0 ^ 2 + v 1 ^ 2),
          2 * v 0 / (1 + v 0 ^ 2 + v 1 ^ 2),
          (1 - v 0 ^ 2 - v 1 ^ 2) / (1 + v 0 ^ 2 + v 1 ^ 2),
          2 * v 1 / (1 + v 0 ^ 2 + v 1 ^ 2)] := by ext v i; fin_cases i <;> rfl
    rw [hfun]
    exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => by
      fin_cases i
      · exact hcA
      · exact hcB
      · exact hcA
      · exact hcC)
  have hγ_cd : ContDiffAt ℝ ∞ γ 0 := hgRat_cd.contDiffAt.congr_of_eventuallyEq hγ_ev
  have hγ0 : γ 0 = DiffTop.cliffordParam 1 (0, 0) := by
    rw [hγ_ev.self_of_nhds]; ext i; fin_cases i <;> simp [gRat, DiffTop.cliffordParam]
  let Lcoords : Fin 4 → (Euc 2 →L[ℝ] ℝ) :=
    ![0, (2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2),
      0, (2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)]
  let L₀ : Euc 2 →L[ℝ] Euc4 :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi Lcoords)
  have hL₀_apply : ∀ v : Euc 2, L₀ v = WithLp.toLp 2 ![(0 : ℝ), 2 * v 0, 0, 2 * v 1] := fun v => by
    ext i; fin_cases i <;> simp [L₀, Lcoords]
  have hfd_gRat : HasFDerivAt gRat L₀ 0 := by
    have h0 : HasFDerivAt (fun v : Euc 2 => v 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
    have h1 : HasFDerivAt (fun v : Euc 2 => v 1) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
    have hsq0 : HasFDerivAt (fun v : Euc 2 => v 0 ^ 2) (0 : Euc 2 →L[ℝ] ℝ) 0 := by
      simpa using h0.pow 2
    have hsq1 : HasFDerivAt (fun v : Euc 2 => v 1 ^ 2) (0 : Euc 2 →L[ℝ] ℝ) 0 := by
      simpa using h1.pow 2
    have hden : HasFDerivAt (fun v : Euc 2 => 1 + v 0 ^ 2 + v 1 ^ 2) (0 : Euc 2 →L[ℝ] ℝ) 0 := by
      have h := ((hasFDerivAt_const (1 : ℝ) (0 : Euc 2)).add hsq0).add hsq1
      rw [add_zero, add_zero] at h; exact h
    have hnumA : HasFDerivAt (fun v : Euc 2 => 1 - v 0 ^ 2 - v 1 ^ 2) (0 : Euc 2 →L[ℝ] ℝ) 0 := by
      have h := ((hasFDerivAt_const (1 : ℝ) (0 : Euc 2)).sub hsq0).sub hsq1
      rw [sub_zero, sub_zero] at h; exact h
    have hinv : HasFDerivAt (fun v : Euc 2 => (1 + v 0 ^ 2 + v 1 ^ 2)⁻¹) (0 : Euc 2 →L[ℝ] ℝ) 0 := by
      have h := (hasDerivAt_inv (by simp : (1 : ℝ) + (0 : Euc 2) 0 ^ 2 + (0 : Euc 2) 1 ^ 2 ≠ 0)).comp_hasFDerivAt 0 hden
      rw [smul_zero] at h; exact h
    have hA : HasFDerivAt (fun v : Euc 2 => (1 - v 0 ^ 2 - v 1 ^ 2) / (1 + v 0 ^ 2 + v 1 ^ 2))
        (0 : Euc 2 →L[ℝ] ℝ) 0 := by
      have h := HasFDerivAt.mul hnumA hinv
      rw [smul_zero, smul_zero, add_zero] at h
      exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => div_eq_mul_inv _ _)
    have hB : HasFDerivAt (fun v : Euc 2 => 2 * v 0 / (1 + v 0 ^ 2 + v 1 ^ 2))
        ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) 0 := by
      have h := HasFDerivAt.mul (h0.const_mul (2 : ℝ)) hinv
      have hder : (2 * (0 : Euc 2) 0) • (0 : Euc 2 →L[ℝ] ℝ) +
          ((1 : ℝ) + (0 : Euc 2) 0 ^ 2 + (0 : Euc 2) 1 ^ 2)⁻¹ •
            ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) =
          (2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) := by
        simp
      rw [hder] at h
      exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => div_eq_mul_inv _ _)
    have hC : HasFDerivAt (fun v : Euc 2 => 2 * v 1 / (1 + v 0 ^ 2 + v 1 ^ 2))
        ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) 0 := by
      have h := HasFDerivAt.mul (h1.const_mul (2 : ℝ)) hinv
      have hder : (2 * (0 : Euc 2) 1) • (0 : Euc 2 →L[ℝ] ℝ) +
          ((1 : ℝ) + (0 : Euc 2) 0 ^ 2 + (0 : Euc 2) 1 ^ 2)⁻¹ •
            ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) =
          (2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) := by
        simp
      rw [hder] at h
      exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => div_eq_mul_inv _ _)
    have hpi : HasFDerivAt (fun v : Euc 2 =>
        ![(1 - v 0 ^ 2 - v 1 ^ 2) / (1 + v 0 ^ 2 + v 1 ^ 2),
          2 * v 0 / (1 + v 0 ^ 2 + v 1 ^ 2),
          (1 - v 0 ^ 2 - v 1 ^ 2) / (1 + v 0 ^ 2 + v 1 ^ 2),
          2 * v 1 / (1 + v 0 ^ 2 + v 1 ^ 2)])
        (ContinuousLinearMap.pi Lcoords) 0 :=
      hasFDerivAt_pi.mpr fun i => by
        fin_cases i
        · exact hA
        · exact hB
        · exact hA
        · exact hC
    exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp 0 hpi
  refine ⟨hγ_cd, hγ0, fun v => ?_⟩
  rw [hγ_ev.fderiv_eq, hfd_gRat.fderiv, hL₀_apply]

/-- **Unique Transverse Whitney Hit at `symHitPole` (`swarmW09C_sym35_hitPole_unique_whitney`)**:
For every `k`, `(QNF.B.S3.S.whitney k).core` hits `(swarmW09CSymChart35 C).scaledEmbed (1, 0, 1, 0)`
at a UNIQUE point `x_sym k` with `0 < ‖x_sym k‖ < 7 / 16`, distinct from `B.S3.pkg.q k`, and
transversely against `v ↦ (swarmW09CSymChart35 C).scaledEmbed (symCore ε (sphereReflectTo symHitPole (sphereS2HemispherePlus v)))`! -/
theorem swarmW09C_sym35_hitPole_unique_whitney
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (QNF : SwarmW09CStage3BundleWithQNF η_fill P A) (k : QNF.B.S3.S.κ) :
    let C_sym := swarmW09CSymChart35 (QNF.B.S3.pkg.CC.chart k).chart
    ∃ x_sym : ClosedD2,
      0 < ‖(x_sym : Euc 2)‖ ∧ ‖(x_sym : Euc 2)‖ < 7 / 16 ∧
      (QNF.B.S3.S.whitney k).core x_sym = C_sym.scaledEmbed (DiffTop.cliffordParam 1 (0, 0)) ∧
      (∀ y : ClosedD2, (QNF.B.S3.S.whitney k).core y = C_sym.scaledEmbed (DiffTop.cliffordParam 1 (0, 0)) →
        y = x_sym) ∧
      (∀ l : QNF.B.S3.S.κ, C_sym.scaledEmbed (DiffTop.cliffordParam 1 (0, 0)) ≠ QNF.B.S3.pkg.q l) ∧
      (∀ ε : ℝ, IsManifoldTransverseAt 4 (discCoreMap4D (QNF.B.S3.S.whitney k))
        (fun v : Euc 2 => C_sym.scaledEmbed (symCore ε (sphereReflectTo symHitPole (sphereS2HemispherePlus v))))
        x_sym.1 0) := by
  intro C_sym
  let B := QNF.B
  let C := (B.S3.pkg.CC.chart k).chart
  have hR := (B.S3.pkg.CC.chart k).scale_four
  let z_hit : Euc4 := swarmW09CSymScale35 • DiffTop.cliffordParam 1 (0, 0)
  have hz_mem : z_hit ∈ DiffTop.ModelWhitneyQuarter ∩ Metric.closedBall (0 : Euc4) 4 := by
    refine ⟨?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [z_hit, swarmW09CSymScale35, DiffTop.cliffordParam] <;> norm_num
    · refine swarmW09C_sym35_mem_closedBall4 ?_
      rw [mem_closedBall_zero_iff]
      have hsq : ‖DiffTop.cliffordParam 1 (0, 0)‖ ^ 2 = 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        simp [DiffTop.cliffordParam, Real.cos_zero, Real.sin_zero]; norm_num
      nlinarith [norm_nonneg (DiffTop.cliffordParam 1 (0, 0))]
  have hnot_th : close2CornerEmbedUnit true ((B.setup.itemC (B.eκ k)).ε_c • z_hit) ∉
      Metric.thickening (B.setup.itemR (B.eκ k)).r_e parabLensBdry4D :=
    swarmW09C_sym35_hitPole_not_mem_thickening
      (B.setup.itemC (B.eκ k)).hε_c_pos (B.setup.itemC (B.eκ k)).hε_c_le
      (swarmW09C_itemR_re_lt_div30 B.setup (B.eκ k))
  obtain ⟨x_sym, hx0, hx7, hxeq, hxuniq⟩ := QNF.hQNF_own_surj k z_hit hz_mem hnot_th
  have hxeq' : (B.S3.S.whitney k).core x_sym = C_sym.scaledEmbed (DiffTop.cliffordParam 1 (0, 0)) := by
    rw [swarmW09CSymChart35_scaledEmbed_eq]; exact hxeq
  have hmem2 : DiffTop.cliffordParam 1 (0, 0) ∈ Metric.ball (0 : Euc4) 2 := by
    rw [mem_ball_zero_iff]
    have hsq : ‖DiffTop.cliffordParam 1 (0, 0)‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp [DiffTop.cliffordParam, Real.cos_zero, Real.sin_zero]; norm_num
    nlinarith [norm_nonneg (DiffTop.cliffordParam 1 (0, 0))]
  refine ⟨x_sym, hx0, hx7, hxeq', fun y hy => hxuniq y (by rw [← swarmW09CSymChart35_scaledEmbed_eq]; exact hy),
    fun l hq => ?_, fun ε => ?_⟩
  · have hqB : B.S3.pkg.q l ∈ (B.S3.pkg.lift l).model.toThickened.thickening := by
      have h1 : B.S3.pkg.q l ∈ (B.S3.pkg.lift l).model.toThickened.coreSurface ∩
          Set.range (B.S3.S.whitney l).core := by rw [B.S3.pkg.body_hit l]; rfl
      exact (B.S3.pkg.lift l).model.toThickened.coreSurface_subset h1.1
    exact Set.disjoint_left.mp (swarmW09C_sym35_ball2_disj_body_puncture B k l)
      ⟨DiffTop.cliffordParam 1 (0, 0), hmem2, rfl⟩ (Or.inl (hq ▸ hqB))
  · let γ : Euc 2 → Euc4 := fun v => symCore ε (sphereReflectTo symHitPole (sphereS2HemispherePlus v))
    obtain ⟨hcd, hγ0, hfd⟩ := swarmW09C_symHitPole_fderiv_coords ε
    refine swarmW09C_transverse_of_openQNF (B.S3.S.whitney k) (B.S3.S.whitney_bij_fderiv k)
      C_sym (swarmW09CSymChart35_scale_four hR) (U_mod := Metric.ball (0 : Euc4) 2)
      Metric.isOpen_ball (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4))
      (z₀ := DiffTop.cliffordParam 1 (0, 0))
      (by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [DiffTop.cliffordParam]) hmem2
      (x := x_sym) (mem_ball_zero_iff.mpr (by linarith)) hxeq'
      (fun y z hz hy => by
        have hQ := QNF.hQNF_own_sub k y (swarmW09CSymScale35 • z)
          (swarmW09C_sym35_mem_closedBall4 (Metric.ball_subset_closedBall hz))
          (hy.trans (swarmW09CSymChart35_scaledEmbed_eq C z))
        refine ⟨?_, ?_, ?_, ?_⟩
        · have := hQ.1; change 0 ≤ (3 / 5 : ℝ) * z 0 at this; linarith
        · have := hQ.2.1; change (3 / 5 : ℝ) * z 1 = 0 at this; linarith
        · have := hQ.2.2.1; change 0 ≤ (3 / 5 : ℝ) * z 2 at this; linarith
        · have := hQ.2.2.2; change (3 / 5 : ℝ) * z 3 = 0 at this; linarith)
      (γ := γ) (u₀ := 0) hcd hγ0 ?_
    ext w; constructor
    · rintro ⟨v, rfl⟩
      have hv := hfd v
      change (fderiv ℝ γ 0 v) 0 = 0 ∧ (fderiv ℝ γ 0 v) 2 = 0
      rw [hv]; simp
    · intro hw
      refine ⟨WithLp.toLp 2 ![w 1 / 2, w 3 / 2], ?_⟩
      change fderiv ℝ γ 0 (WithLp.toLp 2 ![w 1 / 2, w 3 / 2]) = w
      rw [hfd]
      ext i; fin_cases i
      · exact hw.1.symm
      · simp; ring
      · exact hw.2.symm
      · simp; ring

end Sym35Geometry

#print axioms swarmW09C_sym35_ball2_disj_body_puncture
#print axioms swarmW09C_symModel_mem_symCoreUnivBox
#print axioms swarmW09C_sym35_symModel_disj_rawMeridians
#print axioms swarmW09C_sym35_symModel_not_mem_thickening
#print axioms swarmW09C_symRawMerA_unique_hit
#print axioms swarmW09C_symRawMerB_unique_hit
#print axioms swarmW09C_sym35_hitPole_unique_whitney

end Poincare4DModern.Core
