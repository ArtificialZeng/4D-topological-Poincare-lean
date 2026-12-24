import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney09C_Part4_SequentialCapsAndClause6
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney13_04HToFinalSeal_Part1D_ManifoldRibbonPushoff4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Swarm Whitney 09C (Part 6A1) — `7/16`-Scaled Symmetric-Contraction Chart Geometry & QNF-Exposed Stage 3 Bundle

Establishes the exact geometric and bundle foundations for the BKKPR Prop. 16.1 symmetric
contraction + ribbon push-off closure of `P1AWhitneyCompletionHyp_v5_canon`:

1. **Section 1 — `7/16`-Scaled Corner Chart `swarmW09CSymChart` & Universal `parabLensBdry4D` Separation**:
   - Defines `swarmW09CSymChart C` (same `e, center, radius, imgBall`, `scale = (7/16) * C.scale`),
     satisfying `4 * (swarmW09CSymChart C).scale < C.radius` whenever `4 * C.scale < C.radius`.
   - Proves `Metric.ball (0 : Euc4) (7/8)` is 100% disjoint from `DiffTop.cliffordTubularNhd 1`
     (hence all of `body k` and `puncture k`) AND from BOTH `Set.range swarmModelMeridianA.framing`
     AND `Set.range swarmModelMeridianB.framing`!
   - Proves the universal `parabLensBdry4D` distance lower bound `dist > ε_c / 8` for
     `close2CornerEmbedUnit true (ε_c • ((7/16) • z))` across:
     (a) `z 0 + z 2 ≤ -3/5` (covering all of `symFlatMeridianB (1/8)`, `symFlatMeridianA (1/8)`,
         `K_ribB`, and `K_ribA`),
     (b) every `z = symCore ε q.1` (`q : SphereS2`, `0 < ε ≤ 1/16`),
     (c) `symModel ε η` for small `η`, and `symHitPole` (`(1, 0, 1, 0)`).
2. **Section 2 — QNF-Exposed Stage 3 Bundle (`SwarmW09CStage3BundleWithQNF`)**:
   - Wraps `B : SwarmW12PreparedStage3Bundle η_fill P A` together with full `closedBall 0 4`
     quarter-plane normal form (`hQNF_own_sub`, `hQNF_own_surj`, `hQNF_foreign`), band formula
     `hWd_band`, collar disjointness `hCol_disj_of_not_thick`, and exact transverse hit
     `hSymHit` of `W_k` with `swarmW09CSymChart (CC.chart k).chart` at `symHitPole` (`(7/16, 0, 7/16, 0)`).

All results depend strictly on standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Section 1: `7/16`-Scaled Symmetric Chart & Universal Separation Bounds -/

section SymScale716Geometry

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Rescale a `SmoothChart4D M K` by `7 / 16`, preserving `e`, `center`, `radius`, `imgBall`,
and `imgOpenBall` verbatim while sending `z ↦ C.scaledEmbed ((7 / 16) • z)`. -/
def swarmW09CSymChart {K : Set M} (C : SmoothChart4D M K) : SmoothChart4D M K where
  e := C.e
  e_mem_atlas := C.e_mem_atlas
  center := C.center
  radius := C.radius
  radius_pos := C.radius_pos
  scale := (7 / 16 : ℝ) * C.scale
  scale_pos := by positivity [C.scale_pos]
  closedBall_subset_target := C.closedBall_subset_target
  disjoint_K := C.disjoint_K

lemma swarmW09CSymChart_scaledEmbed {K : Set M} (C : SmoothChart4D M K) (z : Euc4) :
    (swarmW09CSymChart C).scaledEmbed z = C.scaledEmbed ((7 / 16 : ℝ) • z) := by
  change C.e.symm (C.center + ((7 / 16 : ℝ) * C.scale) • z) =
    C.e.symm (C.center + C.scale • ((7 / 16 : ℝ) • z))
  rw [smul_smul, mul_comm (7 / 16 : ℝ) C.scale]

lemma swarmW09CSymChart_scale_four {K : Set M} (C : SmoothChart4D M K)
    (h4 : 4 * C.scale < C.radius) :
    4 * (swarmW09CSymChart C).scale < (swarmW09CSymChart C).radius := by
  change 4 * ((7 / 16 : ℝ) * C.scale) < C.radius
  linarith [C.scale_pos]

lemma swarmW09CSymChart_ball2_subset {K : Set M} (C : SmoothChart4D M K) :
    (swarmW09CSymChart C).scaledEmbed '' Metric.ball (0 : Euc4) 2 ⊆
      C.scaledEmbed '' Metric.ball (0 : Euc4) (7 / 8) := by
  rintro _ ⟨z, hz, rfl⟩
  rw [swarmW09CSymChart_scaledEmbed]
  refine ⟨(7 / 16 : ℝ) • z, ?_, rfl⟩
  rw [mem_ball_zero_iff] at hz ⊢
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 16)]
  linarith

lemma swarmW09C_ball_7_8_disj_cliffordTubNhd :
    Disjoint (Metric.ball (0 : Euc4) (7 / 8)) (DiffTop.cliffordTubularNhd 1) := by
  rw [Set.disjoint_left]
  intro w hw htub
  rw [mem_ball_zero_iff] at hw
  have hsq : ‖w‖ ^ 2 < (7 / 8 : ℝ) ^ 2 := by nlinarith [norm_nonneg w]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four] at hsq
  simp only [Real.norm_eq_abs, sq_abs] at hsq
  set r₁ : ℝ := Real.sqrt (w 0 ^ 2 + w 1 ^ 2)
  set r₂ : ℝ := Real.sqrt (w 2 ^ 2 + w 3 ^ 2)
  have hr₁_sq : r₁ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := Real.sq_sqrt (by positivity)
  have hr₂_sq : r₂ ^ 2 = w 2 ^ 2 + w 3 ^ 2 := Real.sq_sqrt (by positivity)
  have ht : (r₁ - 1) ^ 2 + (r₂ - 1) ^ 2 < (1 / 2 : ℝ) ^ 2 := htub
  have hsum_sq : (2 - (r₁ + r₂)) ^ 2 < 1 / 2 := by nlinarith [sq_nonneg (r₁ - r₂)]
  have hsum_gt : (5 / 4 : ℝ) < r₁ + r₂ := by nlinarith
  have hr_sum_sq : (25 / 32 : ℝ) < r₁ ^ 2 + r₂ ^ 2 := by nlinarith [sq_nonneg (r₁ - r₂)]
  linarith

lemma swarmW09C_ball_7_8_disj_meridianA :
    Disjoint (Metric.ball (0 : Euc4) (7 / 8)) (Set.range swarmModelMeridianA.framing) := by
  rw [Set.disjoint_left]
  rintro _ hw ⟨p, rfl⟩
  rw [mem_ball_zero_iff] at hw
  have hgt : 1 < ‖(euc4ToEuc2Prod (swarmModelMeridianA.framing p)).2‖ :=
    swarmModelMeridianA_snd_norm_gt_one p
  have hle : ‖(euc4ToEuc2Prod (swarmModelMeridianA.framing p)).2‖ ^ 2 ≤
      ‖swarmModelMeridianA.framing p‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [euc4ToEuc2Prod, mkEuc2, Real.norm_eq_abs, sq_abs,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg (swarmModelMeridianA.framing p 0), sq_nonneg (swarmModelMeridianA.framing p 1)]
  nlinarith [norm_nonneg (swarmModelMeridianA.framing p),
    norm_nonneg (euc4ToEuc2Prod (swarmModelMeridianA.framing p)).2]

lemma swarmW09C_ball_7_8_disj_meridianB :
    Disjoint (Metric.ball (0 : Euc4) (7 / 8)) (Set.range swarmModelMeridianB.framing) := by
  rw [Set.disjoint_left]
  rintro _ hw ⟨p, rfl⟩
  rw [mem_ball_zero_iff] at hw
  have hrot : ‖rotAngle2D (swarmShiftAngle ((p.2 : Euc 2) 0 / 8)) torusBaseE0‖ = 1 := by
    rw [norm_rotAngle2D]; simp [torusBaseE0, EuclideanSpace.norm_eq]
  have hrad : (31 / 32 : ℝ) ≤ 1 - (Real.cos ((p.2 : Euc 2) 1 / 8) + Real.sin ((p.2 : Euc 2) 1 / 8)) / 64 := by
    have h1 := (abs_le.mp (Real.abs_cos_le_one ((p.2 : Euc 2) 1 / 8))).2
    have h2 := (abs_le.mp (Real.abs_sin_le_one ((p.2 : Euc 2) 1 / 8))).2
    linarith
  have hfst : (31 / 32 : ℝ) ≤ ‖(euc4ToEuc2Prod (swarmModelMeridianB.framing p)).1‖ := by
    change (31 / 32 : ℝ) ≤ ‖(euc4ToEuc2Prod (swarmMeridianBExt (handleToEuc4 p))).1‖
    unfold swarmMeridianBExt
    simp only [handleToEuc4, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
      AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [norm_smul, hrot, mul_one, Real.norm_of_nonneg (by linarith)]
    exact hrad
  have hle : ‖(euc4ToEuc2Prod (swarmModelMeridianB.framing p)).1‖ ^ 2 ≤
      ‖swarmModelMeridianB.framing p‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [euc4ToEuc2Prod, mkEuc2, Real.norm_eq_abs, sq_abs,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg (swarmModelMeridianB.framing p 2), sq_nonneg (swarmModelMeridianB.framing p 3)]
  nlinarith [norm_nonneg (swarmModelMeridianB.framing p),
    norm_nonneg (euc4ToEuc2Prod (swarmModelMeridianB.framing p)).1]

private lemma swarmW09C_coord_dist_le {y q : Euc4} (i : Fin 4) : |y i - q i| ≤ dist y q := by
  rw [dist_eq_norm]
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - q) i

/-- Universal `y₁ > 1 + ε_c / 8` separation for `z 0 + z 2 ≤ -3 / 5` at scale `7 / 16`. -/
lemma swarmW09C_not_mem_thickening_of_sum_le {ε_c r_e : ℝ}
    (hε0 : 0 < ε_c) (hε64 : ε_c ≤ 1 / 16) (hr : r_e < ε_c / 8)
    {z : Euc4} (hsum : z 0 + z 2 ≤ -(3 / 5 : ℝ)) :
    close2CornerEmbedUnit true (ε_c • ((7 / 16 : ℝ) • z)) ∉
      Metric.thickening r_e parabLensBdry4D := by
  intro hmem
  obtain ⟨q, hqB, hdist⟩ := Metric.mem_thickening_iff.mp hmem
  set y := close2CornerEmbedUnit true (ε_c • ((7 / 16 : ℝ) • z))
  have hy1_sq : (1 + ε_c / 8) ^ 2 < 1 - (ε_c * ((7 / 16 : ℝ) * z 0) + ε_c * ((7 / 16 : ℝ) * z 2)) := by
    have h1 : (21 / 80 : ℝ) * ε_c ≤ -(ε_c * ((7 / 16 : ℝ) * z 0) + ε_c * ((7 / 16 : ℝ) * z 2)) := by
      nlinarith
    nlinarith
  have hy1_gt : 1 + ε_c / 8 < y 1 := by
    change 1 + ε_c / 8 < (1 : ℝ) * Real.sqrt (1 - (ε_c * ((7 / 16 : ℝ) * z 0) + ε_c * ((7 / 16 : ℝ) * z 2)))
    rw [one_mul, Real.lt_sqrt (by linarith)]
    exact hy1_sq
  have hq1_le : q 1 ≤ 1 := (abs_le.mp hqB.2.2.1).2
  have hdy : ε_c / 8 < dist y q := by
    have h1 : |y 1 - q 1| ≤ dist y q := swarmW09C_coord_dist_le 1
    rw [abs_of_pos (by linarith)] at h1
    linarith
  linarith

/-- Universal algebraic separation for `close2CornerEmbedUnit true (ε_c • ((7/16) • z))` from
`parabLensBdry4D`: whenever `max |z 0| |z 2|` and `z 0, z 2` satisfy the exact boundary test,
distance strictly exceeds `ε_c / 8`. -/
lemma swarmW09C_not_mem_thickening_of_quad_bounds {ε_c r_e : ℝ}
    (hε0 : 0 < ε_c) (hε64 : ε_c ≤ 1 / 16) (hr : r_e < ε_c / 8)
    {z : Euc4} (hz2 : z ∈ Metric.ball (0 : Euc4) 2)
    (hcond :
      (z 0 + z 2 ≤ -(3 / 5 : ℝ)) ∨
      (5 / 16 ≤ |z 1|) ∨
      (5 / 16 ≤ |z 3|) ∨
      (3 / 4 ≤ z 0 ∧ 3 / 4 ≤ z 2) ∨
      (z 0 = -1 ∧ 3 / 8 ≤ z 2) ∨
      (z 2 = -1 ∧ 3 / 8 ≤ z 0)) :
    close2CornerEmbedUnit true (ε_c • ((7 / 16 : ℝ) • z)) ∉
      Metric.thickening r_e parabLensBdry4D := by
  rcases hcond with hsum | hz1 | hz3 | ⟨hz0, hz2'⟩ | ⟨hz0, hz2'⟩ | ⟨hz2', hz0⟩
  · exact swarmW09C_not_mem_thickening_of_sum_le hε0 hε64 hr hsum
  · intro hmem
    obtain ⟨q, hqB, hdist⟩ := Metric.mem_thickening_iff.mp hmem
    have h3 : |close2CornerEmbedUnit true (ε_c • ((7 / 16 : ℝ) • z)) 3 - q 3| ≤ dist _ q :=
      swarmW09C_coord_dist_le 3
    change |ε_c * ((7 / 16 : ℝ) * z 1) - q 3| ≤ _ at h3
    rw [hqB.2.1, sub_zero, abs_mul, abs_mul, abs_of_pos hε0, abs_of_pos (by norm_num : (0 : ℝ) < 7 / 16)] at h3
    nlinarith
  · intro hmem
    obtain ⟨q, hqB, hdist⟩ := Metric.mem_thickening_iff.mp hmem
    have h0 : |close2CornerEmbedUnit true (ε_c • ((7 / 16 : ℝ) • z)) 0 - q 0| ≤ dist _ q :=
      swarmW09C_coord_dist_le 0
    change |ε_c * ((7 / 16 : ℝ) * z 3) - q 0| ≤ _ at h0
    rw [hqB.1, sub_zero, abs_mul, abs_mul, abs_of_pos hε0, abs_of_pos (by norm_num : (0 : ℝ) < 7 / 16)] at h0
    nlinarith
  · intro hmem
    obtain ⟨q, hqB, hdist⟩ := Metric.mem_thickening_iff.mp hmem
    set y := close2CornerEmbedUnit true (ε_c • ((7 / 16 : ℝ) • z))
    have hrad_nn : 0 ≤ 1 - (ε_c * ((7 / 16 : ℝ) * z 0) + ε_c * ((7 / 16 : ℝ) * z 2)) := by
      have hz0_le : |z 0| < 2 := lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z 0)
        (mem_ball_zero_iff.mp hz2)
      have hz2_le : |z 2| < 2 := lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z 2)
        (mem_ball_zero_iff.mp hz2)
      nlinarith [(abs_lt.mp hz0_le).2, (abs_lt.mp hz2_le).2]
    have hy1_sq : y 1 ^ 2 = 1 - (ε_c * ((7 / 16 : ℝ) * z 0) + ε_c * ((7 / 16 : ℝ) * z 2)) := by
      change ((1 : ℝ) * Real.sqrt (1 - (ε_c * ((7 / 16 : ℝ) * z 0) + ε_c * ((7 / 16 : ℝ) * z 2)))) ^ 2 = _
      rw [one_mul, Real.sq_sqrt hrad_nn]
    have hy1_nn : 0 ≤ y 1 := by
      change 0 ≤ (1 : ℝ) * Real.sqrt _; rw [one_mul]; exact Real.sqrt_nonneg _
    have hy1_le : y 1 ≤ 3 / 2 := by nlinarith
    have hq1_le : |q 1| ≤ 1 := hqB.2.2.1
    have hd1 : |y 1 - q 1| ≤ dist y q := swarmW09C_coord_dist_le 1
    have hd2 : |y 2 - q 2| ≤ dist y q := swarmW09C_coord_dist_le 2
    have hsqdiff : |q 1 ^ 2 - y 1 ^ 2| ≤ (5 / 2 : ℝ) * dist y q := by
      have hfac : q 1 ^ 2 - y 1 ^ 2 = (q 1 + y 1) * (q 1 - y 1) := by ring
      rw [hfac, abs_mul, abs_sub_comm]
      have hsum_bd : |q 1 + y 1| ≤ 5 / 2 := by
        calc |q 1 + y 1| ≤ |q 1| + |y 1| := abs_add_le _ _
          _ ≤ 1 + 3 / 2 := by rw [abs_of_nonneg hy1_nn]; linarith
          _ = 5 / 2 := by norm_num
      nlinarith [abs_nonneg (y 1 - q 1)]
    have hy2 : y 2 = ε_c * ((7 / 16 : ℝ) * z 2) - ε_c * ((7 / 16 : ℝ) * z 0) := rfl
    rcases hqB.2.2.2 with hq2 | hq2
    · have hid : 2 * (ε_c * ((7 / 16 : ℝ) * z 2)) = (q 1 ^ 2 - y 1 ^ 2) - (q 2 - y 2) := by
        rw [hq2, hy1_sq, hy2]; ring
      have htri : 2 * (ε_c * ((7 / 16 : ℝ) * z 2)) ≤ |q 1 ^ 2 - y 1 ^ 2| + |y 2 - q 2| := by
        rw [hid, abs_sub_comm (y 2) (q 2)]
        exact (le_abs_self _).trans (abs_sub _ _)
      nlinarith
    · have hid : 2 * (ε_c * ((7 / 16 : ℝ) * z 0)) = (q 1 ^ 2 - y 1 ^ 2) + (q 2 - y 2) := by
        rw [hq2, hy1_sq, hy2]; ring
      have htri : 2 * (ε_c * ((7 / 16 : ℝ) * z 0)) ≤ |q 1 ^ 2 - y 1 ^ 2| + |y 2 - q 2| := by
        rw [hid, abs_sub_comm (y 2) (q 2)]
        exact (le_abs_self _).trans (abs_add_le _ _)
      nlinarith
  · intro hmem
    obtain ⟨q, hqB, hdist⟩ := Metric.mem_thickening_iff.mp hmem
    set y := close2CornerEmbedUnit true (ε_c • ((7 / 16 : ℝ) • z))
    have hrad_nn : 0 ≤ 1 - (ε_c * ((7 / 16 : ℝ) * z 0) + ε_c * ((7 / 16 : ℝ) * z 2)) := by
      have hz2_le : |z 2| < 2 := lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z 2)
        (mem_ball_zero_iff.mp hz2)
      nlinarith [(abs_lt.mp hz2_le).2]
    have hy1_sq : y 1 ^ 2 = 1 - (ε_c * ((7 / 16 : ℝ) * z 0) + ε_c * ((7 / 16 : ℝ) * z 2)) := by
      change ((1 : ℝ) * Real.sqrt (1 - (ε_c * ((7 / 16 : ℝ) * z 0) + ε_c * ((7 / 16 : ℝ) * z 2)))) ^ 2 = _
      rw [one_mul, Real.sq_sqrt hrad_nn]
    have hy1_nn : 0 ≤ y 1 := by
      change 0 ≤ (1 : ℝ) * Real.sqrt _; rw [one_mul]; exact Real.sqrt_nonneg _
    have hy1_le : y 1 ≤ 3 / 2 := by nlinarith
    have hq1_le : |q 1| ≤ 1 := hqB.2.2.1
    have hd1 : |y 1 - q 1| ≤ dist y q := swarmW09C_coord_dist_le 1
    have hd2 : |y 2 - q 2| ≤ dist y q := swarmW09C_coord_dist_le 2
    have hsqdiff : |q 1 ^ 2 - y 1 ^ 2| ≤ (5 / 2 : ℝ) * dist y q := by
      have hfac : q 1 ^ 2 - y 1 ^ 2 = (q 1 + y 1) * (q 1 - y 1) := by ring
      rw [hfac, abs_mul, abs_sub_comm]
      have hsum_bd : |q 1 + y 1| ≤ 5 / 2 := by
        calc |q 1 + y 1| ≤ |q 1| + |y 1| := abs_add_le _ _
          _ ≤ 1 + 3 / 2 := by rw [abs_of_nonneg hy1_nn]; linarith
          _ = 5 / 2 := by norm_num
      nlinarith [abs_nonneg (y 1 - q 1)]
    have hy2 : y 2 = ε_c * ((7 / 16 : ℝ) * z 2) - ε_c * ((7 / 16 : ℝ) * z 0) := rfl
    rcases hqB.2.2.2 with hq2 | hq2
    · have hq2_nonpos : q 2 ≤ 0 := by rw [hq2]; have := sq_le_sq_of_abs_le hq1_le; nlinarith
      have hpos : (7 / 16 : ℝ) * (11 / 8) * ε_c ≤ y 2 - q 2 := by rw [hy2, hz0]; nlinarith
      rw [abs_of_pos (by nlinarith)] at hd2; linarith
    · have hid : -2 * (ε_c * ((7 / 16 : ℝ) * z 0)) = -(q 1 ^ 2 - y 1 ^ 2) - (q 2 - y 2) := by
        rw [hq2, hy1_sq, hy2]; ring
      have htri : -2 * (ε_c * ((7 / 16 : ℝ) * z 0)) ≤ |q 1 ^ 2 - y 1 ^ 2| + |y 2 - q 2| := by
        rw [hid, abs_sub_comm (y 2) (q 2)]
        calc -(q 1 ^ 2 - y 1 ^ 2) - (q 2 - y 2) ≤ |-(q 1 ^ 2 - y 1 ^ 2) - (q 2 - y 2)| := le_abs_self _
          _ ≤ |-(q 1 ^ 2 - y 1 ^ 2)| + |q 2 - y 2| := abs_sub _ _
          _ = |q 1 ^ 2 - y 1 ^ 2| + |q 2 - y 2| := by rw [abs_neg]
      rw [hz0] at htri; nlinarith
  · intro hmem
    obtain ⟨q, hqB, hdist⟩ := Metric.mem_thickening_iff.mp hmem
    set y := close2CornerEmbedUnit true (ε_c • ((7 / 16 : ℝ) • z))
    have hrad_nn : 0 ≤ 1 - (ε_c * ((7 / 16 : ℝ) * z 0) + ε_c * ((7 / 16 : ℝ) * z 2)) := by
      have hz0_le : |z 0| < 2 := lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z 0)
        (mem_ball_zero_iff.mp hz2)
      nlinarith [(abs_lt.mp hz0_le).2]
    have hy1_sq : y 1 ^ 2 = 1 - (ε_c * ((7 / 16 : ℝ) * z 0) + ε_c * ((7 / 16 : ℝ) * z 2)) := by
      change ((1 : ℝ) * Real.sqrt (1 - (ε_c * ((7 / 16 : ℝ) * z 0) + ε_c * ((7 / 16 : ℝ) * z 2)))) ^ 2 = _
      rw [one_mul, Real.sq_sqrt hrad_nn]
    have hy1_nn : 0 ≤ y 1 := by
      change 0 ≤ (1 : ℝ) * Real.sqrt _; rw [one_mul]; exact Real.sqrt_nonneg _
    have hy1_le : y 1 ≤ 3 / 2 := by nlinarith
    have hq1_le : |q 1| ≤ 1 := hqB.2.2.1
    have hd1 : |y 1 - q 1| ≤ dist y q := swarmW09C_coord_dist_le 1
    have hd2 : |y 2 - q 2| ≤ dist y q := swarmW09C_coord_dist_le 2
    have hsqdiff : |q 1 ^ 2 - y 1 ^ 2| ≤ (5 / 2 : ℝ) * dist y q := by
      have hfac : q 1 ^ 2 - y 1 ^ 2 = (q 1 + y 1) * (q 1 - y 1) := by ring
      rw [hfac, abs_mul, abs_sub_comm]
      have hsum_bd : |q 1 + y 1| ≤ 5 / 2 := by
        calc |q 1 + y 1| ≤ |q 1| + |y 1| := abs_add_le _ _
          _ ≤ 1 + 3 / 2 := by rw [abs_of_nonneg hy1_nn]; linarith
          _ = 5 / 2 := by norm_num
      nlinarith [abs_nonneg (y 1 - q 1)]
    have hy2 : y 2 = ε_c * ((7 / 16 : ℝ) * z 2) - ε_c * ((7 / 16 : ℝ) * z 0) := rfl
    rcases hqB.2.2.2 with hq2 | hq2
    · have hid : -2 * (ε_c * ((7 / 16 : ℝ) * z 2)) = -(q 1 ^ 2 - y 1 ^ 2) + (q 2 - y 2) := by
        rw [hq2, hy1_sq, hy2]; ring
      have htri : -2 * (ε_c * ((7 / 16 : ℝ) * z 2)) ≤ |q 1 ^ 2 - y 1 ^ 2| + |y 2 - q 2| := by
        rw [hid, abs_sub_comm (y 2) (q 2)]
        calc -(q 1 ^ 2 - y 1 ^ 2) + (q 2 - y 2) ≤ |-(q 1 ^ 2 - y 1 ^ 2) + (q 2 - y 2)| := le_abs_self _
          _ ≤ |-(q 1 ^ 2 - y 1 ^ 2)| + |q 2 - y 2| := abs_add_le _ _
          _ = |q 1 ^ 2 - y 1 ^ 2| + |q 2 - y 2| := by rw [abs_neg]
      rw [hz2'] at htri; nlinarith
    · have hq2_nonneg : 0 ≤ q 2 := by rw [hq2]; have := sq_le_sq_of_abs_le hq1_le; nlinarith
      have hpos : (7 / 16 : ℝ) * (11 / 8) * ε_c ≤ q 2 - y 2 := by rw [hy2, hz2']; nlinarith
      rw [abs_sub_comm, abs_of_pos (by nlinarith)] at hd2; linarith

/-- Every point of `symCore ε '' SphereS2` (`0 < ε ≤ 1 / 16`) avoids
`Metric.thickening r_e parabLensBdry4D` under `close2CornerEmbedUnit true (ε_c • ((7/16) • ·))`! -/
lemma swarmW09C_symCore_not_mem_thickening {ε ε_c r_e : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 16) (hεc0 : 0 < ε_c) (hεc64 : ε_c ≤ 1 / 16)
    (hr : r_e < ε_c / 8) (q : SphereS2) :
    close2CornerEmbedUnit true (ε_c • ((7 / 16 : ℝ) • symCore ε q.1)) ∉
      Metric.thickening r_e parabLensBdry4D := by
  have hsq := sphereS2_coord_sq_sum q
  have hmem2 := symCore_mem_ball2 hε0 (hε1.trans (by norm_num)) q
  refine swarmW09C_not_mem_thickening_of_quad_bounds hεc0 hεc64 hr hmem2 ?_
  by_cases hq2 : 13 / 16 ≤ |q.1 2|
  · have hq1_lt : |q.1 1| < 23 / 32 := sphereS2_y_small_of_z_ge (by linarith)
    have hb1_2 : symB1 (q.1 2) = 1 := symB1_eq_one hq2
    have hb1_1 : symB1 (q.1 1) = 0 := symB1_eq_zero (by linarith)
    have hz0 : symCore ε q.1 0 = -1 := by simp [symCore, hb1_2]
    have hz2 : symCore ε q.1 2 = q.1 0 := by simp [symCore, hb1_1]
    by_cases hq0 : q.1 0 ≤ 3 / 8
    · left; rw [hz0, hz2]; linarith
    · right; right; right; right; left; exact ⟨hz0, by rw [hz2]; linarith⟩
  · by_cases hq1 : 13 / 16 ≤ |q.1 1|
    · have hq2_lt : |q.1 2| < 23 / 32 := sphereS2_z_small_of_y_ge (by linarith)
      have hb1_1 : symB1 (q.1 1) = 1 := symB1_eq_one hq1
      have hb1_2 : symB1 (q.1 2) = 0 := symB1_eq_zero (by linarith)
      have hz2 : symCore ε q.1 2 = -1 := by simp [symCore, hb1_1]
      have hz0 : symCore ε q.1 0 = q.1 0 := by simp [symCore, hb1_2]
      by_cases hq0 : q.1 0 ≤ 3 / 8
      · left; rw [hz0, hz2]; linarith
      · right; right; right; right; right; exact ⟨hz2, by rw [hz0]; linarith⟩
    · push Not at hq2 hq1
      have hb2_2 : symB2 (q.1 2) = 0 := symB2_eq_zero hq2.le
      have hb2_1 : symB2 (q.1 1) = 0 := symB2_eq_zero hq1.le
      have hz1 : symCore ε q.1 1 = q.1 2 := by simp [symCore, hb2_2]
      have hz3 : symCore ε q.1 3 = q.1 1 := by simp [symCore, hb2_1]
      by_cases ha : 5 / 16 ≤ |q.1 2|
      · right; left; rwa [hz1]
      · by_cases hb : 5 / 16 ≤ |q.1 1|
        · right; right; left; rwa [hz3]
        · push Not at ha hb
          have hb1_2 : symB1 (q.1 2) = 0 := symB1_eq_zero (by linarith)
          have hb1_1 : symB1 (q.1 1) = 0 := symB1_eq_zero (by linarith)
          have hz0 : symCore ε q.1 0 = q.1 0 := by simp [symCore, hb1_2]
          have hz2 : symCore ε q.1 2 = q.1 0 := by simp [symCore, hb1_1]
          have hq0_sq : (3 / 4 : ℝ) ^ 2 ≤ q.1 0 ^ 2 := by
            have h1 := sq_le_sq_of_abs_le ha.le
            have h2 := sq_le_sq_of_abs_le hb.le
            nlinarith
          rcases le_or_gt 0 (q.1 0) with hpos | hneg
          · right; right; right; left
            have hge : 3 / 4 ≤ q.1 0 := by nlinarith
            exact ⟨hz0 ▸ hge, hz2 ▸ hge⟩
          · left
            have hle : q.1 0 ≤ -(3 / 4 : ℝ) := by nlinarith
            rw [hz0, hz2]; linarith

/-- Every point of `symFlatMeridianB (1/8)` and `symFlatMeridianA (1/8)` satisfies `z 0 + z 2 ≤ -3/5`. -/
lemma swarmW09C_symFlatMeridianB_sum_le (p : StandardHandle) :
    symFlatMeridianB (1 / 8) p 0 + symFlatMeridianB (1 / 8) p 2 ≤ -(3 / 5 : ℝ) := by
  have hv0 : |p.2.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 0).trans (mem_closedBall_zero_iff.mp p.2.2)
  have hu0 : |p.1.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.1 0).trans (mem_closedBall_zero_iff.mp p.1.2)
  change -1 + (1 / 8 : ℝ) * p.2.1 0 + (1 / 8 : ℝ) * p.1.1 0 ≤ -(3 / 5 : ℝ)
  linarith [(abs_le.mp hv0).2, (abs_le.mp hu0).2]

lemma swarmW09C_symFlatMeridianA_sum_le (p : StandardHandle) :
    symFlatMeridianA (1 / 8) p 0 + symFlatMeridianA (1 / 8) p 2 ≤ -(3 / 5 : ℝ) := by
  have hv0 : |p.2.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 0).trans (mem_closedBall_zero_iff.mp p.2.2)
  have hu0 : |p.1.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.1 0).trans (mem_closedBall_zero_iff.mp p.1.2)
  change (1 / 8 : ℝ) * p.1.1 0 + (-1 + (1 / 8 : ℝ) * p.2.1 0) ≤ -(3 / 5 : ℝ)
  linarith [(abs_le.mp hv0).2, (abs_le.mp hu0).2]

lemma swarmW09C_symFlatMeridianB_mem_ball2 (p : StandardHandle) :
    symFlatMeridianB (1 / 8) p ∈ Metric.ball (0 : Euc4) 2 := by
  rw [mem_ball_zero_iff]
  have hv0 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 0).trans (mem_closedBall_zero_iff.mp p.2.2))
  have hv1 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 1).trans (mem_closedBall_zero_iff.mp p.2.2))
  have hu0 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.1 0).trans (mem_closedBall_zero_iff.mp p.1.2))
  have hu1 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.1 1).trans (mem_closedBall_zero_iff.mp p.1.2))
  have hsq : ‖symFlatMeridianB (1 / 8) p‖ ^ 2 < 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    change |-1 + (1 / 8 : ℝ) * p.2.1 0| ^ 2 + |(1 / 8 : ℝ) * p.2.1 1| ^ 2 +
      |(1 / 8 : ℝ) * p.1.1 0| ^ 2 + |(1 / 8 : ℝ) * p.1.1 1| ^ 2 < 2 ^ 2
    simp only [sq_abs]; nlinarith
  nlinarith [norm_nonneg (symFlatMeridianB (1 / 8) p)]

lemma swarmW09C_symFlatMeridianA_mem_ball2 (p : StandardHandle) :
    symFlatMeridianA (1 / 8) p ∈ Metric.ball (0 : Euc4) 2 := by
  rw [mem_ball_zero_iff]
  have hv0 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 0).trans (mem_closedBall_zero_iff.mp p.2.2))
  have hv1 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 1).trans (mem_closedBall_zero_iff.mp p.2.2))
  have hu0 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.1 0).trans (mem_closedBall_zero_iff.mp p.1.2))
  have hu1 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.1 1).trans (mem_closedBall_zero_iff.mp p.1.2))
  have hsq : ‖symFlatMeridianA (1 / 8) p‖ ^ 2 < 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    change |(1 / 8 : ℝ) * p.1.1 0| ^ 2 + |(1 / 8 : ℝ) * p.1.1 1| ^ 2 +
      |-1 + (1 / 8 : ℝ) * p.2.1 0| ^ 2 + |(1 / 8 : ℝ) * p.2.1 1| ^ 2 < 2 ^ 2
    simp only [sq_abs]; nlinarith
  nlinarith [norm_nonneg (symFlatMeridianA (1 / 8) p)]

/-- Every point of the B-ribbon push-off compact box `K_rib` (`z 2 ∈ [-17/16, -5/64]`,
`|z 0 - symZ0Curve (z 2)| ≤ 3 * δ₀` with `δ₀ ≤ 1 / 64`) satisfies `z 0 + z 2 ≤ -3 / 5`! -/
lemma swarmW09C_ribBoxB_sum_le {z : Euc4} {δ₀ : ℝ} (hδ₀ : δ₀ ≤ 1 / 64)
    (hz2_lo : -(17 / 16 : ℝ) ≤ z 2) (hz2_hi : z 2 ≤ -(5 / 64 : ℝ))
    (hz0 : |z 0 - symZ0Curve (z 2)| ≤ 3 * δ₀) :
    z 0 + z 2 ≤ -(3 / 5 : ℝ) := by
  have hcurv : symZ0Curve (z 2) + z 2 ≤ -1 := by
    by_cases h5 : -(1 / 2 : ℝ) ≤ z 2
    · rw [symZ0Curve_eq_neg_one (abs_le.mpr ⟨by linarith, by linarith⟩)]; linarith
    · push Not at h5
      unfold symZ0Curve
      have hb := symB1Sq_bounds (1 - z 2 ^ 2)
      nlinarith
  linarith [(abs_le.mp hz0).2]

lemma swarmW09C_ribBoxA_sum_le {z : Euc4} {δ₀ : ℝ} (hδ₀ : δ₀ ≤ 1 / 64)
    (hz0_lo : -(17 / 16 : ℝ) ≤ z 0) (hz0_hi : z 0 ≤ -(5 / 64 : ℝ))
    (hz2 : |z 2 - symZ0Curve (z 0)| ≤ 3 * δ₀) :
    z 0 + z 2 ≤ -(3 / 5 : ℝ) := by
  have hcurv : symZ0Curve (z 0) + z 0 ≤ -1 := by
    by_cases h5 : -(1 / 2 : ℝ) ≤ z 0
    · rw [symZ0Curve_eq_neg_one (abs_le.mpr ⟨by linarith, by linarith⟩)]; linarith
    · push Not at h5
      unfold symZ0Curve
      have hb := symB1Sq_bounds (1 - z 0 ^ 2)
      nlinarith
  linarith [(abs_le.mp hz2).2]

/-- Compactness margin: for any `0 < ε ≤ 1 / 16`, `0 < ε_c ≤ 1 / 16`, `r_e < ε_c / 8`, there is
`η_col > 0` such that `symModel ε η (q, w)` avoids `Metric.thickening r_e parabLensBdry4D` under
`close2CornerEmbedUnit true (ε_c • ((7/16) • ·))` for ALL `0 < η ≤ η_col` and `(q, w) : SphereS2 × ClosedD2`! -/
lemma swarmW09C_exists_symModel_not_mem_thickening {ε ε_c r_e : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 16) (hεc0 : 0 < ε_c) (hεc64 : ε_c ≤ 1 / 16)
    (hr : r_e < ε_c / 8) :
    ∃ η_col > 0, ∀ {η : ℝ}, 0 < η → η ≤ η_col → ∀ (q : SphereS2) (w : ClosedD2),
      close2CornerEmbedUnit true (ε_c • ((7 / 16 : ℝ) • symModel ε η (q.1, w.1))) ∉
        Metric.thickening r_e parabLensBdry4D := by
  by_cases hr0 : r_e ≤ 0
  · refine ⟨1, zero_lt_one, fun {_} _ _ _ _ hmem => ?_⟩
    rw [Metric.thickening_of_nonpos hr0] at hmem
    exact hmem
  have hr0 : 0 < r_e := lt_of_not_ge hr0
  let r_mid : ℝ := (r_e + ε_c / 8) / 2
  have hr_lt : r_e < r_mid := by dsimp [r_mid]; linarith
  have hrmid_pos : 0 < r_mid := by dsimp [r_mid]; linarith
  have hrmid_lt : r_mid < ε_c / 8 := by dsimp [r_mid]; linarith
  let φ : Euc4 → Euc4 := fun z => close2CornerEmbedUnit true (ε_c • ((7 / 16 : ℝ) • z))
  have hφ_cont : ContinuousOn φ (Metric.ball (0 : Euc4) 2) :=
    (contDiffOn_close2CornerEmbedUnit true).continuousOn.comp
      ((continuous_const_smul ε_c).comp (continuous_const_smul (7 / 16 : ℝ))).continuousOn
      fun z hz => by
        refine ball_half_subset_close2CornerUnitDom ?_
        rw [mem_ball_zero_iff] at hz ⊢
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hεc0.le, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 16)]
        nlinarith
  let U : Set Euc4 := Metric.ball (0 : Euc4) 2 ∩ φ ⁻¹' (Metric.cthickening r_mid parabLensBdry4D)ᶜ
  have hU_open : IsOpen U :=
    hφ_cont.isOpen_inter_preimage Metric.isOpen_ball Metric.isClosed_cthickening.isOpen_compl
  have hcore_sub : symCore ε '' SphereS2 ⊆ U := by
    rintro _ ⟨q, hq, rfl⟩
    refine ⟨symCore_mem_ball2 hε0 (hε1.trans (by norm_num)) ⟨q, hq⟩, fun hcth => ?_⟩
    have hrmid' : (r_mid + ε_c / 8) / 2 < ε_c / 8 := by linarith
    have hth := Metric.cthickening_subset_thickening'
      (by linarith : 0 < (r_mid + ε_c / 8) / 2)
      (by linarith : r_mid < (r_mid + ε_c / 8) / 2)
      parabLensBdry4D hcth
    exact swarmW09C_symCore_not_mem_thickening hε0 hε1 hεc0 hεc64 hrmid' ⟨q, hq⟩ hth
  have hK_cpt : IsCompact (symCore ε '' SphereS2) :=
    (isCompact_sphere (0 : Euc 3) 1).image (contDiff_symCore ε).continuous
  obtain ⟨δ, hδ0, hδ_sub⟩ := hK_cpt.exists_thickening_subset_open hU_open hcore_sub
  -- Bound `‖symN1 q‖` and `‖symN2 q‖` uniformly on compact `SphereS2`:
  have hB1 : ∃ B₁ > 0, ∀ q : SphereS2, ‖symN1 q.1‖ ≤ B₁ := by
    have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
    obtain ⟨q₀, _, hmax⟩ := isCompact_univ.exists_isMaxOn ⟨symHitPole, mem_univ _⟩
      (contDiff_symN1.continuous.comp continuous_subtype_val).norm.continuousOn
    exact ⟨max ‖symN1 q₀.1‖ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
      fun q => (hmax (mem_univ q)).trans (le_max_left _ _)⟩
  have hB2 : ∃ B₂ > 0, ∀ q : SphereS2, ‖symN2 q.1‖ ≤ B₂ := by
    have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
    obtain ⟨q₀, _, hmax⟩ := isCompact_univ.exists_isMaxOn ⟨symHitPole, mem_univ _⟩
      (contDiff_symN2.continuous.comp continuous_subtype_val).norm.continuousOn
    exact ⟨max ‖symN2 q₀.1‖ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
      fun q => (hmax (mem_univ q)).trans (le_max_left _ _)⟩
  obtain ⟨B₁, hB₁, hN1⟩ := hB1
  obtain ⟨B₂, hB₂, hN2⟩ := hB2
  refine ⟨δ / (2 * (B₁ + B₂)), by positivity, fun {η} hη0 hη_le q w hmem => ?_⟩
  have hdiff : dist (symModel ε η (q.1, w.1)) (symCore ε q.1) < δ := by
    rw [dist_eq_norm]
    have heq : symModel ε η (q.1, w.1) - symCore ε q.1 =
        (η * w.1 0) • symN2 q.1 + (η * w.1 1) • symN1 q.1 := by
      unfold symModel; abel
    rw [heq]
    have hw0 : |w.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w.1 0).trans (mem_closedBall_zero_iff.mp w.2)
    have hw1 : |w.1 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w.1 1).trans (mem_closedBall_zero_iff.mp w.2)
    calc ‖(η * w.1 0) • symN2 q.1 + (η * w.1 1) • symN1 q.1‖
        ≤ ‖(η * w.1 0) • symN2 q.1‖ + ‖(η * w.1 1) • symN1 q.1‖ := norm_add_le _ _
      _ = (η * |w.1 0|) * ‖symN2 q.1‖ + (η * |w.1 1|) * ‖symN1 q.1‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hη0]
      _ ≤ η * B₂ + η * B₁ := by
          have ha : η * |w.1 0| * ‖symN2 q.1‖ ≤ η * 1 * B₂ :=
            mul_le_mul (mul_le_mul_of_nonneg_left hw0 hη0.le) (hN2 q) (norm_nonneg _) (by positivity)
          have hb : η * |w.1 1| * ‖symN1 q.1‖ ≤ η * 1 * B₁ :=
            mul_le_mul (mul_le_mul_of_nonneg_left hw1 hη0.le) (hN1 q) (norm_nonneg _) (by positivity)
          linarith
      _ = η * (B₁ + B₂) := by ring
      _ ≤ (δ / (2 * (B₁ + B₂))) * (B₁ + B₂) := mul_le_mul_of_nonneg_right hη_le (by linarith)
      _ = δ / 2 := by field_simp [(show B₁ + B₂ ≠ 0 by linarith)]
      _ < δ := by linarith
  have hmemU : symModel ε η (q.1, w.1) ∈ U :=
    hδ_sub (Metric.mem_thickening_iff.mpr ⟨symCore ε q.1, ⟨q.1, q.2, rfl⟩, hdiff⟩)
  exact hmemU.2 (Metric.thickening_subset_cthickening r_mid parabLensBdry4D
    (Metric.thickening_mono hr_lt.le parabLensBdry4D hmem))

end SymScale716Geometry

/-! ## Section 2: QNF-Exposed Stage 3 Bundle (`SwarmW09CStage3BundleWithQNF`) -/

section Stage3BundleWithQNF

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

private def swarmW09CCastExcision {κ : Type} {B : κ → Set M}
    {η : ControlRadius} {Z₁ Z₂ : Set M} (hZ : Z₁ = Z₂)
    (e : P1ARelativeCollarExcision B r η Z₁) :
    P1ARelativeCollarExcision B r η Z₂ := hZ ▸ e

private def swarmW09CCastTransverseChart {δ : ControlRadius}
    {A₁ A₂ B₁ B₂ : Set M} {p₁ p₂ : M} (hA : A₁ = A₂) (hB : B₁ = B₂) (hp : p₁ = p₂)
    (c : SmoothTransverseChart r δ K A₁ B₁ p₁) :
    SmoothTransverseChart r δ K A₂ B₂ p₂ where
  chart := c.chart
  center_eq := c.center_eq.trans hp
  scale_four := c.scale_four
  imgBall_small := c.imgBall_small
  planeA_subset := hA ▸ c.planeA_subset
  planeB_subset := hB ▸ c.planeB_subset

omit [SecondCountableTopology M] in
private lemma swarmW09C_castTransverseChart_chart {δ : ControlRadius}
    {A₁ A₂ B₁ B₂ : Set M} {p₁ p₂ : M} (hA : A₁ = A₂) (hB : B₁ = B₂) (hp : p₁ = p₂)
    (c : SmoothTransverseChart r δ K A₁ B₁ p₁) :
    (swarmW09CCastTransverseChart hA hB hp c).chart = c.chart := rfl

private lemma swarmW09C_close2CollarEmbed_eq_lensLift {r_e : ℝ} (hr : 0 < r_e) (hr4 : r_e ≤ 1 / 4)
    {x : Euc4} {p : Euc 2} (hEq : close2CollarEmbed r_e x = swarmW04LensLift p) :
    (euc4ToEuc2Prod x).2 = 0 ∧ p = close2Psi2 r_e (close2RadU (euc4ToEuc2Prod x).1) := by
  have h0 : close2CollarEmbed r_e x 0 = 0 := by
    simpa [swarmW04LensLift] using congrArg (fun z : Euc4 => z 0) hEq
  have h3 : close2CollarEmbed r_e x 3 = 0 := by
    simpa [swarmW04LensLift] using congrArg (fun z : Euc4 => z 3) hEq
  have hv : (euc4ToEuc2Prod x).2 = 0 :=
    (swarmW04H2_close2CollarEmbed_coords_zero_iff hr hr4 x).mp ⟨h0, h3⟩
  have hv0 : close2RadV close2EtaH (0 : Euc 2) = 0 := by simp [close2RadV]
  have hfix : close2ToStraightW x =
      mkEuc4 0 (close2RadU (euc4ToEuc2Prod x).1 0) (close2RadU (euc4ToEuc2Prod x).1 1) 0 := by
    unfold close2ToStraightW
    rw [hv, hv0]
    simpa using close2Straighten_eq_self_of_x0_zero (η := close2EtaH) close2EtaH_pos
      (by linarith [close2EtaH_le_const])
      (y := mkEuc4 0 (close2RadU (euc4ToEuc2Prod x).1 0) (close2RadU (euc4ToEuc2Prod x).1 1) 0) rfl
  have hw2 : (WithLp.toLp 2 ![close2ToStraightW x 1, close2ToStraightW x 2] : Euc 2) =
      close2RadU (euc4ToEuc2Prod x).1 := by
    ext i; fin_cases i <;> simp [hfix]
  refine ⟨hv, ?_⟩
  ext i; fin_cases i
  · have h1 := congrArg (fun z : Euc4 => z 1) hEq
    change close2Psi2 r_e (WithLp.toLp 2 ![close2ToStraightW x 1, close2ToStraightW x 2]) 0 = p 0 at h1
    rw [hw2] at h1; exact h1.symm
  · have h2 := congrArg (fun z : Euc4 => z 2) hEq
    change close2Psi2 r_e (WithLp.toLp 2 ![close2ToStraightW x 1, close2ToStraightW x 2]) 1 = p 1 at h2
    rw [hw2] at h2; exact h2.symm

private def swarmW09CScaleCLE {c : ℝ} (hc : c ≠ 0) : Euc4 ≃L[ℝ] Euc4 where
  toFun v := c • v
  map_add' _ _ := smul_add c _ _
  map_smul' _ _ := smul_comm _ _ _
  invFun v := c⁻¹ • v
  left_inv v := inv_smul_smul₀ hc v
  right_inv v := smul_inv_smul₀ hc v
  continuous_toFun := continuous_const_smul c
  continuous_invFun := continuous_const_smul c⁻¹

private def swarmW09CSubspace02 : Submodule ℝ Euc4 where
  carrier := {z : Euc4 | z 1 = 0 ∧ z 3 = 0}
  add_mem' := fun ⟨h1, h3⟩ ⟨g1, g3⟩ => ⟨by simp [h1, g1], by simp [h3, g3]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' := fun _ _ ⟨h1, h3⟩ => ⟨by simp [h1], by simp [h3]⟩

private def swarmW09CSubspace13 : Submodule ℝ Euc4 where
  carrier := {z : Euc4 | z 0 = 0 ∧ z 2 = 0}
  add_mem' := fun ⟨h0, h2⟩ ⟨g0, g2⟩ => ⟨by simp [h0, g0], by simp [h2, g2]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' := fun _ _ ⟨h0, h2⟩ => ⟨by simp [h0], by simp [h2]⟩

private lemma swarmW09C_finrank_subspace02 : Module.finrank ℝ swarmW09CSubspace02 = 2 := by
  let e : Euc 2 ≃ₗ[ℝ] swarmW09CSubspace02 := {
    toFun := fun u => ⟨WithLp.toLp 2 ![u 0, 0, u 1, 0], ⟨rfl, rfl⟩⟩
    map_add' := fun u v => Subtype.ext (by ext i; fin_cases i <;> simp)
    map_smul' := fun c u => Subtype.ext (by ext i; fin_cases i <;> simp)
    invFun := fun z => WithLp.toLp 2 ![z.1 0, z.1 2]
    left_inv := fun u => by ext i; fin_cases i <;> rfl
    right_inv := fun z => Subtype.ext (by ext i; fin_cases i <;> simp [z.2.1, z.2.2])
  }
  rw [← e.finrank_eq, finrank_euclideanSpace_fin]

private lemma swarmW09C_sup_02_13 : swarmW09CSubspace02 ⊔ swarmW09CSubspace13 = ⊤ := by
  refine eq_top_iff.mpr fun w _ => Submodule.mem_sup.mpr ?_
  refine ⟨WithLp.toLp 2 ![w 0, 0, w 2, 0], ⟨rfl, rfl⟩,
    WithLp.toLp 2 ![0, w 1, 0, w 3], ⟨rfl, rfl⟩, ?_⟩
  ext i; fin_cases i <;> simp

private lemma swarmW09C_fderiv_single {f : Euc 2 → Euc4} {x : Euc 2}
    (hf : DifferentiableAt ℝ f x) (i : Fin 2) {v : Euc4}
    (hd : HasDerivAt (fun t : ℝ => f (x + t • EuclideanSpace.single i 1)) v 0) :
    fderiv ℝ f x (EuclideanSpace.single i 1) = v := by
  have hg : HasDerivAt (fun t : ℝ => x + t • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add x
  have hc := (show HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • EuclideanSpace.single i 1) by
    simpa using hf.hasFDerivAt).comp_hasDerivAt 0 hg
  exact hc.unique hd

omit [SecondCountableTopology M] in
private lemma swarmW09C_discCoreMap_inj_fderiv {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b)
    (hbij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (x : ClosedD2) :
    Function.Injective (fderiv ℝ (chartAt Euc4 (discCoreMap4D D x.1) ∘ discCoreMap4D D) x.1) := by
  let p0 : StandardHandle := (x, ⟨0, mem_closedBall_self zero_le_one⟩)
  let incl : Euc 2 →L[ℝ] Euc4 := {
    toFun := fun u => euc2ProdToEuc4 (u, 0)
    map_add' := fun u v => by ext i; fin_cases i <;> simp [euc2ProdToEuc4]
    map_smul' := fun c u => by ext i; fin_cases i <;> simp [euc2ProdToEuc4]
    cont := continuous_euc2ProdToEuc4.comp (continuous_id.prodMk continuous_const)
  }
  have hincl_inj : Function.Injective incl := fun u v h => by
    simpa [incl] using congrArg (fun z : Euc4 => (euc4ToEuc2Prod z).1) h
  have hch_sm : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
      (chartAt Euc4 (D.extMap (handleToEuc4 p0))) (D.extMap (handleToEuc4 p0)) :=
    (contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := D.extMap (handleToEuc4 p0))).contMDiffAt
      ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
  have hdiff_ext : DifferentiableAt ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p0)) ∘ D.extMap)
      (handleToEuc4 p0) :=
    (contMDiffAt_iff_contDiffAt.mp (hch_sm.comp _ (D.contMDiff_extMap _))).differentiableAt (by simp)
  change Function.Injective
    (fderiv ℝ ((chartAt Euc4 (D.extMap (handleToEuc4 p0)) ∘ D.extMap) ∘ incl) x.1)
  rw [(hdiff_ext.hasFDerivAt.comp x.1 incl.hasFDerivAt).fderiv]
  exact (hbij p0).1.comp hincl_inj

omit [SecondCountableTopology M] in
/-- Generic transversality from open quarter-plane normal form inside `C` against ANY smooth
2-surface `γ : Euc 2 → Euc4` whose differential at `u₀` spans `swarmW09CSubspace13`! -/
theorem swarmW09C_transverse_of_openQNF
    {b : FramedDiskBoundary M K} (W : CInfFramedDisc b)
    (hW_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (W.extMap (handleToEuc4 p)) ∘ W.extMap) (handleToEuc4 p)))
    {K' : Set M} (C : SmoothChart4D M K') (hR : 4 * C.scale < C.radius)
    {U_mod : Set Euc4} (hU_open : IsOpen U_mod) (hU_ball4 : U_mod ⊆ Metric.ball (0 : Euc4) 4)
    {z₀ : Euc4} (hz₀_Q : z₀ ∈ DiffTop.ModelWhitneyQuarter) (hz₀_U : z₀ ∈ U_mod)
    {x : ClosedD2} (hx_open : (x : Euc 2) ∈ OpenD2) (hx : W.core x = C.scaledEmbed z₀)
    (hQNF_sub : ∀ y : ClosedD2, ∀ z ∈ U_mod, W.core y = C.scaledEmbed z → z ∈ DiffTop.ModelWhitneyQuarter)
    {γ : Euc 2 → Euc4} {u₀ : Euc 2} (hγ_cd : ContDiffAt ℝ ∞ γ u₀) (hγ0 : γ u₀ = z₀)
    (hγ_rng : LinearMap.range (fderiv ℝ γ u₀).toLinearMap = swarmW09CSubspace13) :
    IsManifoldTransverseAt 4 (discCoreMap4D W) (C.scaledEmbed ∘ γ) x.1 u₀ := by
  let invC : M → Euc4 := fun m => C.scale⁻¹ • (C.e m - C.center)
  have hB4_sub : Metric.ball (0 : Euc4) 4 ⊆ Metric.ball (0 : Euc4) (C.radius / C.scale) :=
    Metric.ball_subset_ball ((lt_div_iff₀ C.scale_pos).mpr hR).le
  have hinv_left : ∀ z ∈ Metric.ball (0 : Euc4) 4, invC (C.scaledEmbed z) = z := fun z hz => by
    have haff : C.scaledAffine z ∈ C.e.target :=
      C.closedBall_subset_target (Metric.ball_subset_closedBall
        (C.scaledAffine_mem_ball_of_mem_ball (hB4_sub hz)))
    dsimp only [invC, SmoothChart4D.scaledEmbed]
    rw [C.e.right_inv haff]
    dsimp only [SmoothChart4D.scaledAffine]
    rw [add_sub_cancel_left, inv_smul_smul₀ C.scale_pos.ne']
  have hz₀_ball4 : z₀ ∈ Metric.ball (0 : Euc4) 4 := hU_ball4 hz₀_U
  have hsrc : C.scaledEmbed z₀ ∈ C.e.source :=
    C.e.map_target (C.closedBall_subset_target (Metric.ball_subset_closedBall
      (C.scaledAffine_mem_ball_of_mem_ball (hB4_sub hz₀_ball4))))
  have hCγ_sm : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (C.scaledEmbed ∘ γ) u₀ :=
    ((OpenChart4D_A4.ofSmoothChart4D C hR).smooth_on.contMDiffAt
      (Metric.isOpen_ball.mem_nhds (hγ0 ▸ hz₀_ball4))).comp u₀ hγ_cd.contMDiffAt
  have hW_sm : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D W) x.1 :=
    (swarmW03_contMDiff_discCoreMap4D W).contMDiffAt
  have hW_eq : discCoreMap4D W x.1 = C.scaledEmbed z₀ := (discCoreMap4D_eq_core _ x).trans hx
  rw [isManifoldTransverseAt_iff_chart hW_sm hCγ_sm C.e_mem_atlas (hW_eq ▸ hsrc) (by simpa [hγ0] using hsrc)]
  let L_sc : Euc4 ≃L[ℝ] Euc4 := swarmW09CScaleCLE (inv_ne_zero C.scale_pos.ne')
  have hA_hfd (w : Euc4) : HasFDerivAt (fun t : Euc4 => C.scale⁻¹ • (t - C.center))
      (L_sc : Euc4 →L[ℝ] Euc4) w := by
    have h2 : (C.scale⁻¹ • ContinuousLinearMap.id ℝ Euc4) = (L_sc : Euc4 →L[ℝ] Euc4) :=
      ContinuousLinearMap.ext fun _ => by simp [L_sc, swarmW09CScaleCLE]
    rw [← h2]; exact ((hasFDerivAt_id w).sub_const C.center).const_smul C.scale⁻¹
  have he_sm : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ C.e (C.scaledEmbed z₀) :=
    (contMDiffOn_of_mem_maximalAtlas C.e_mem_atlas).contMDiffAt (C.e.open_source.mem_nhds hsrc)
  have heW_diff : DifferentiableAt ℝ (C.e ∘ discCoreMap4D W) x.1 :=
    (contMDiffAt_iff_contDiffAt.mp ((hW_eq ▸ he_sm).comp x.1 hW_sm)).differentiableAt (by simp)
  have heγ_diff : DifferentiableAt ℝ (C.e ∘ (C.scaledEmbed ∘ γ)) u₀ :=
    (contMDiffAt_iff_contDiffAt.mp ((show ContMDiffAt _ _ ∞ C.e ((C.scaledEmbed ∘ γ) u₀) by
      simpa [hγ0] using he_sm).comp u₀ hCγ_sm)).differentiableAt (by simp)
  have hev_γ : invC ∘ (C.scaledEmbed ∘ γ) =ᶠ[𝓝 u₀] γ := by
    filter_upwards [hγ_cd.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (hγ0 ▸ hz₀_ball4))] with u hu
    exact hinv_left (γ u) hu
  have hγ_rng' : LinearMap.range (fderiv ℝ (invC ∘ (C.scaledEmbed ∘ γ)) u₀).toLinearMap =
      swarmW09CSubspace13 := by
    rw [hev_γ.fderiv_eq]; exact hγ_rng
  have hW_inv_inj : Function.Injective (fderiv ℝ (invC ∘ discCoreMap4D W) x.1) := by
    have hinj_c := swarmW09C_discCoreMap_inj_fderiv W hW_bij x
    let c := chartAt Euc4 (discCoreMap4D W x.1)
    have hc_max := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (discCoreMap4D W x.1)
    have hc_src : discCoreMap4D W x.1 ∈ c.source := mem_chart_source Euc4 _
    have he_src : discCoreMap4D W x.1 ∈ C.e.source := hW_eq ▸ hsrc
    have ht_cd : ContDiffAt ℝ ∞ (c ∘ C.e.symm) (C.e (discCoreMap4D W x.1)) := by
      have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ C.e.symm (C.e (discCoreMap4D W x.1)) :=
        (contMDiffOn_symm_of_mem_maximalAtlas C.e_mem_atlas).contMDiffAt
          (C.e.open_target.mem_nhds (C.e.map_source he_src))
      have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ c (C.e.symm (C.e (discCoreMap4D W x.1))) := by
        rw [C.e.left_inv he_src]
        exact (contMDiffOn_of_mem_maximalAtlas hc_max).contMDiffAt (c.open_source.mem_nhds hc_src)
      exact contMDiffAt_iff_contDiffAt.mp (h2.comp _ h1)
    have hev : c ∘ discCoreMap4D W =ᶠ[𝓝 x.1] (c ∘ C.e.symm) ∘ (C.e ∘ discCoreMap4D W) := by
      filter_upwards [hW_sm.continuousAt.preimage_mem_nhds (C.e.open_source.mem_nhds he_src)] with u hu
      change c (discCoreMap4D W u) = c (C.e.symm (C.e (discCoreMap4D W u)))
      rw [C.e.left_inv hu]
    have hfd_c : fderiv ℝ (c ∘ discCoreMap4D W) x.1 =
        (fderiv ℝ (c ∘ C.e.symm) (C.e (discCoreMap4D W x.1))).comp (fderiv ℝ (C.e ∘ discCoreMap4D W) x.1) := by
      rw [hev.fderiv_eq]
      exact ((ht_cd.differentiableAt (by simp)).hasFDerivAt.comp x.1 heW_diff.hasFDerivAt).fderiv
    have hce_inj : Function.Injective (fderiv ℝ (C.e ∘ discCoreMap4D W) x.1) := by
      intro u₁ u₂ hu; apply hinj_c; rw [hfd_c]
      exact congrArg (fderiv ℝ (c ∘ C.e.symm) (C.e (discCoreMap4D W x.1))) hu
    have hfd_inv : fderiv ℝ (invC ∘ discCoreMap4D W) x.1 =
        (L_sc : Euc4 →L[ℝ] Euc4).comp (fderiv ℝ (C.e ∘ discCoreMap4D W) x.1) :=
      ((hA_hfd (C.e (discCoreMap4D W x.1))).comp x.1 heW_diff.hasFDerivAt).fderiv
    rw [hfd_inv]; exact L_sc.injective.comp hce_inj
  have hW_rng : LinearMap.range (fderiv ℝ (invC ∘ discCoreMap4D W) x.1).toLinearMap =
      swarmW09CSubspace02 := by
    have hinv_diff : DifferentiableAt ℝ (invC ∘ discCoreMap4D W) x.1 :=
      ((hA_hfd (C.e (discCoreMap4D W x.1))).comp x.1 heW_diff.hasFDerivAt).differentiableAt
    have hopen_U : IsOpen (C.scaledEmbed '' U_mod) :=
      C.scaledEmbed_isOpen_of_subset_ball hU_open (hU_ball4.trans hB4_sub)
    have hW_sub : ∀ᶠ u in 𝓝 x.1, ∃ z ∈ Metric.ball (0 : Euc4) 4,
        discCoreMap4D W u = C.scaledEmbed z ∧ z - z₀ ∈ swarmW09CSubspace02 := by
      have hnhds := hW_sm.continuousAt.preimage_mem_nhds (hopen_U.mem_nhds (hW_eq ▸ ⟨z₀, hz₀_U, rfl⟩))
      filter_upwards [Filter.inter_mem (Metric.isOpen_ball.mem_nhds hx_open) hnhds] with u ⟨hu_open, z, hzU, huz⟩
      have hzQ := hQNF_sub ⟨u, Metric.ball_subset_closedBall hu_open⟩ z hzU
        ((discCoreMap4D_eq_core W ⟨u, Metric.ball_subset_closedBall hu_open⟩).symm.trans huz.symm)
      refine ⟨z, hU_ball4 hzU, huz.symm, ?_⟩
      change (z - z₀) 1 = 0 ∧ (z - z₀) 3 = 0
      simp [hzQ.2.1, hzQ.2.2.2, hz₀_Q.2.1, hz₀_Q.2.2.2]
    have hle : LinearMap.range (fderiv ℝ (invC ∘ discCoreMap4D W) x.1).toLinearMap ≤ swarmW09CSubspace02 := by
      rintro _ ⟨v, rfl⟩
      have hV_cl : IsClosed (swarmW09CSubspace02 : Set Euc4) :=
        Submodule.closed_of_finiteDimensional swarmW09CSubspace02
      have hline : HasDerivAt (fun t : ℝ => invC (discCoreMap4D W (x.1 + t • v)))
          (fderiv ℝ (invC ∘ discCoreMap4D W) x.1 v) 0 := by
        have hg : HasDerivAt (fun t : ℝ => x.1 + t • v) v 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x.1
        exact (show HasFDerivAt _ _ (x.1 + (0 : ℝ) • v) by simpa using hinv_diff.hasFDerivAt).comp_hasDerivAt 0 hg
      have hslope := hline.tendsto_slope_zero
      rw [show invC (discCoreMap4D W (x.1 + (0 : ℝ) • v)) = z₀ by simp [hW_eq, hinv_left z₀ hz₀_ball4]] at hslope
      simp only [zero_add] at hslope
      refine hV_cl.mem_of_tendsto hslope ?_
      have hcont_l : ContinuousAt (fun t : ℝ => x.1 + t • v) 0 :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
      have hmem_l : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
          ∃ z ∈ Metric.ball (0 : Euc4) 4, discCoreMap4D W (x.1 + t • v) = C.scaledEmbed z ∧
            z - z₀ ∈ swarmW09CSubspace02 :=
        hcont_l.eventually (by dsimp only; rw [zero_smul, add_zero]; exact hW_sub)
      filter_upwards [nhdsWithin_le_nhds hmem_l] with t ⟨z, hz4, hWz, hzV⟩
      rw [hWz, hinv_left z hz4]; exact swarmW09CSubspace02.smul_mem t⁻¹ hzV
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    rw [LinearMap.finrank_range_of_inj hW_inv_inj, finrank_euclideanSpace_fin, swarmW09C_finrank_subspace02]
  have hfd_W : fderiv ℝ (invC ∘ discCoreMap4D W) x.1 =
      (L_sc : Euc4 →L[ℝ] Euc4).comp (fderiv ℝ (C.e ∘ discCoreMap4D W) x.1) :=
    ((hA_hfd (C.e (discCoreMap4D W x.1))).comp x.1 heW_diff.hasFDerivAt).fderiv
  have hfd_γ : fderiv ℝ (invC ∘ (C.scaledEmbed ∘ γ)) u₀ =
      (L_sc : Euc4 →L[ℝ] Euc4).comp (fderiv ℝ (C.e ∘ (C.scaledEmbed ∘ γ)) u₀) :=
    ((hA_hfd (C.e ((C.scaledEmbed ∘ γ) u₀))).comp u₀ heγ_diff.hasFDerivAt).fderiv
  intro _
  have hmap_top : Submodule.map (L_sc : Euc4 →ₗ[ℝ] Euc4)
      (LinearMap.range (fderiv ℝ (C.e ∘ discCoreMap4D W) x.1).toLinearMap ⊔
        LinearMap.range (fderiv ℝ (C.e ∘ (C.scaledEmbed ∘ γ)) u₀).toLinearMap) = ⊤ := by
    rw [Submodule.map_sup, ← LinearMap.range_comp, ← LinearMap.range_comp]
    change LinearMap.range ((L_sc : Euc4 →L[ℝ] Euc4).comp (fderiv ℝ (C.e ∘ discCoreMap4D W) x.1)).toLinearMap ⊔
      LinearMap.range ((L_sc : Euc4 →L[ℝ] Euc4).comp (fderiv ℝ (C.e ∘ (C.scaledEmbed ∘ γ)) u₀)).toLinearMap = ⊤
    rw [← hfd_W, ← hfd_γ, hW_rng, hγ_rng', swarmW09C_sup_02_13]
  refine eq_top_iff.mpr fun w _ => ?_
  have hw : (L_sc : Euc4 →ₗ[ℝ] Euc4) w ∈ Submodule.map (L_sc : Euc4 →ₗ[ℝ] Euc4)
      (LinearMap.range (fderiv ℝ (C.e ∘ discCoreMap4D W) x.1).toLinearMap ⊔
        LinearMap.range (fderiv ℝ (C.e ∘ (C.scaledEmbed ∘ γ)) u₀).toLinearMap) := by
    rw [hmap_top]; trivial
  obtain ⟨u, hu, huw⟩ := hw
  exact (L_sc.injective huw) ▸ hu

/-- Stage 3 bundle wrapping `SwarmW12PreparedStage3Bundle` with exposed `closedBall 0 4`
quarter-plane normal form, foreign-corner disjointness, band collar formula, and universal
`parabLensBdry4D`-avoidance collar disjointness! -/
structure SwarmW09CStage3BundleWithQNF
    (η_fill : ControlRadius)
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))) where
  B : SwarmW12PreparedStage3Bundle η_fill P A
  hQNF_own_sub : ∀ (k : B.S3.S.κ) (x : ClosedD2) (z : Euc4), z ∈ Metric.closedBall (0 : Euc4) 4 →
    (B.S3.S.whitney k).core x = (B.S3.pkg.CC.chart k).chart.scaledEmbed z →
    z ∈ DiffTop.ModelWhitneyQuarter
  hQNF_own_surj : ∀ (k : B.S3.S.κ) (z : Euc4),
    z ∈ DiffTop.ModelWhitneyQuarter ∩ Metric.closedBall (0 : Euc4) 4 →
    close2CornerEmbedUnit true ((B.setup.itemC (B.eκ k)).ε_c • z) ∉
      Metric.thickening ((B.setup.itemR (B.eκ k)).r_e) parabLensBdry4D →
    ∃ x : ClosedD2, 0 < ‖(x : Euc 2)‖ ∧ ‖(x : Euc 2)‖ < 7 / 16 ∧
      (B.S3.S.whitney k).core x = (B.S3.pkg.CC.chart k).chart.scaledEmbed z ∧
      (∀ y : ClosedD2, (B.S3.S.whitney k).core y = (B.S3.pkg.CC.chart k).chart.scaledEmbed z → y = x)
  hQNF_foreign : ∀ (k l : B.S3.S.κ), k ≠ l →
    Disjoint ((B.S3.pkg.CC.chart k).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4)
      (Set.range (B.S3.S.whitney l).core)
  hWd_band : ∀ (k : B.S3.S.κ) (p : StandardHandle), (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
    (B.S3.S.whitney k).framing p =
      (B.setup.itemR (B.eκ k)).collarExt (euc2ProdToEuc4 ((1 / 2 : ℝ) • p.1.1, p.2.1))
  hCol_disj_of_not_thick : ∀ (k : B.S3.S.κ) (S_mod : Set Euc4),
    S_mod ⊆ Metric.closedBall (0 : Euc4) 4 →
    (∀ z ∈ S_mod, close2CornerEmbedUnit true ((B.setup.itemC (B.eκ k)).ε_c • z) ∉
      Metric.thickening ((B.setup.itemR (B.eκ k)).r_e) parabLensBdry4D) →
    Disjoint ((B.setup.itemR (B.eκ k)).collarExt '' close2CollarDomain)
      ((B.S3.pkg.CC.chart k).chart.scaledEmbed '' S_mod)
  hCol_all_disj_of_not_thick : ∀ (k l : B.S3.S.κ) (S_mod : Set Euc4),
    S_mod ⊆ Metric.closedBall (0 : Euc4) 4 →
    (∀ z ∈ S_mod, close2CornerEmbedUnit true ((B.setup.itemC (B.eκ k)).ε_c • z) ∉
      Metric.thickening ((B.setup.itemR (B.eκ k)).r_e) parabLensBdry4D) →
    Disjoint ((B.S3.pkg.CC.chart k).chart.scaledEmbed '' S_mod)
      (Set.range (B.S3.S.outerCollar l).collarMap)
  hBand_all_disj_of_not_thick : ∀ (k l : B.S3.S.κ) (S_mod : Set Euc4),
    S_mod ⊆ Metric.closedBall (0 : Euc4) 4 →
    (∀ z ∈ S_mod, close2CornerEmbedUnit true ((B.setup.itemC (B.eκ k)).ε_c • z) ∉
      Metric.thickening ((B.setup.itemR (B.eκ k)).r_e) parabLensBdry4D) →
    Disjoint ((B.S3.pkg.CC.chart k).chart.scaledEmbed '' S_mod)
      ((B.S3.S.whitney l).framing '' {p : StandardHandle | (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖})

set_option maxHeartbeats 1600000 in
/-- Unconditional producer of `SwarmW09CStage3BundleWithQNF η_fill P A` directly atop
`swarmW12_exists_collarCornerSetup A` and `04H_ThinF`. -/
theorem swarmW09C_exists_stage3BundleWithQNF
    (η_fill : ControlRadius)
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))) :
    Nonempty (SwarmW09CStage3BundleWithQNF η_fill P A) := by
  classical
  obtain ⟨setup⟩ := swarmW12_exists_collarCornerSetup A
  let C := setup.C
  let F := C.F
  let col := setup.col
  have hr_e_le_rW : ∀ k : F.D.κ, (setup.itemR k).r_e ≤ C.r_W k := fun k =>
    (setup.hr_e_le_rtop k).trans (C.hrtop_le k)
  have hCol_eq_Ψ : ∀ k : F.D.κ, ∀ z ∈ close2CollarDomain,
      (setup.itemR k).collarExt z = C.Ψ k (close2CollarEmbed (setup.itemR k).r_e z) := fun k z hz => by
    rw [(setup.itemR k).collarExt_eq_W z hz]
    exact (C.eq_orig_near_bdry k (close2CollarEmbed (setup.itemR k).r_e z)
      (Metric.thickening_mono (setup.hr_e_le_rtop k) parabLensBdry4D
        (close2CollarEmbed_mem_thickening (setup.itemR k).hr_e_pos (setup.itemR k).hr_e_le hz))).symm
  have hObs_closed : IsClosed (stage3WhitneyObstacle P A.F) :=
    P.isClosed_K_union_bdy.union (swarmW04E_isClosed_coreUnion A)
  have hband_dom_of : ∀ p : StandardHandle, (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      euc2ProdToEuc4 ((1 / 2 : ℝ) • p.1.1, p.2.1) ∈ close2CollarDomain := fun p hp => by
    refine ⟨?_, ?_, ?_⟩ <;> rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith [norm_le_one_of_closedD2 p.1]
    · linarith [norm_le_one_of_closedD2 p.2]
  have hWd_ex : ∀ k : col.D.κ, ∃ Wd : CInfFramedDisc (col.b_W k),
      (∀ x : ClosedD2, Wd.core x =
        C.Ψ k (swarmW04LensLift (swarmW04GCoreParam (setup.itemR k).r_e x.1))) ∧
      (∀ p : StandardHandle, (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
        Wd.framing p = (setup.itemR k).collarExt (euc2ProdToEuc4 ((1 / 2 : ℝ) • p.1.1, p.2.1))) ∧
      Set.range Wd.framing ⊆ C.Ψ k '' Metric.thickening (C.r_W k) parabLens4D ∧
      SwarmW04EDiscBij Wd := by
    intro k
    let r_e := (setup.itemR k).r_e
    have hr0 := (setup.itemR k).hr_e_pos
    have hr4 := (setup.itemR k).hr_e_le
    let ext_pre : Euc4 → M := C.Ψ k ∘ swarmW04GHandleMap r_e
    have hmem_W : ∀ z : Euc4, swarmW04GHandleMap r_e z ∈ Metric.thickening (C.r_W k) parabLens4D :=
      fun z => Metric.thickening_mono (hr_e_le_rW k) parabLens4D
        (swarmW04G_handleMap_mem_thickening hr0 hr4 z)
    have hext_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ext_pre := fun z =>
      ((C.contMDiffOn_Ψ k).contMDiffAt (Metric.isOpen_thickening.mem_nhds (hmem_W z))).comp z
        (swarmW04G_contDiff_handleMap hr0 hr4).contMDiff.contMDiffAt
    have hext_bij : ∀ z ∈ swarmW04GHandleOmega,
        Function.Bijective (fderiv ℝ (chartAt Euc4 (ext_pre z) ∘ ext_pre) z) := fun z hz => by
      obtain ⟨hd, hb⟩ := swarmW04G_handleMap_bij hr0 hr4 hz
      exact swarmW04D_bij_comp
        ((C.contMDiffOn_Ψ k).contMDiffAt (Metric.isOpen_thickening.mem_nhds (hmem_W z)))
        (C.bij_fderiv_Ψ k _ (hmem_W z)) hd hb
    have hband_eq : ∀ p : StandardHandle, (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
        ext_pre (handleToEuc4 p) =
          (setup.itemR k).collarExt (euc2ProdToEuc4 ((1 / 2 : ℝ) • p.1.1, p.2.1)) := fun p hp => by
      change C.Ψ k (swarmW04GHandleMap r_e (handleToEuc4 p)) = _
      rw [swarmW04G_handleMap_eq_lin (swarmW04G_handleToEuc4_mem_omega p)]
      unfold swarmW04GHandleMapLin; rw [euc4ToEuc2Prod_handleToEuc4]
      exact (hCol_eq_Ψ k _ (hband_dom_of p hp)).symm
    let b_K : FramedDiskBoundary M K := {
      map := (col.b_W k).map
      isEmbedding := (col.b_W k).isEmbedding
      disjoint_obstacle := (col.b_W k).disjoint_obstacle.mono_right
        (Set.subset_union_left.trans Set.subset_union_left)
    }
    have hrange_pre : Set.range (fun p : StandardHandle => ext_pre (handleToEuc4 p)) ⊆
        C.Ψ k '' Metric.thickening (C.r_W k) parabLens4D := by
      rintro _ ⟨p, rfl⟩; exact ⟨swarmW04GHandleMap r_e (handleToEuc4 p), hmem_W _, rfl⟩
    let D_pre : CInfFramedDisc b_K := {
      framing := ⟨fun p => ext_pre (handleToEuc4 p),
        hext_sm.continuous.comp isEmbedding_handleToEuc4.continuous⟩
      agrees_boundary := fun p => by
        change ext_pre (handleToEuc4 p.1) = (setup.itemR k).b_W.map p
        rw [hband_eq p.1 (by rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num)]
        have hseam := (setup.itemR k).outerCollar.seam_eq p
        rwa [← (setup.itemR k).collarExt_eq] at hseam
      disjoint_K := (C.disj_K k).mono_left hrange_pre
      locally_injective := fun p => by
        obtain ⟨V, hVo, hpV, -, hVinj, -⟩ := exists_open_injOn_of_contMDiffOn_bijective_fderiv
          swarmW04G_isOpen_handleOmega hext_sm.contMDiffOn hext_bij
          swarmW04G_isOpen_handleOmega subset_rfl (swarmW04G_handleToEuc4_mem_omega p)
        exact ⟨handleToEuc4 ⁻¹' V,
          isEmbedding_handleToEuc4.continuous.continuousAt.preimage_mem_nhds (hVo.mem_nhds hpV),
          fun q₁ h₁ q₂ h₂ h => isEmbedding_handleToEuc4.injective (hVinj h₁ h₂ h)⟩
      extMap := ext_pre
      contMDiff_extMap := hext_sm
      extMap_eq := fun _ => rfl
    }
    have hDpre_core : ∀ x : ClosedD2,
        D_pre.core x = C.Ψ k (swarmW04LensLift (swarmW04GCoreParam r_e x.1)) := fun x => by
      change C.Ψ k (swarmW04GHandleMap r_e (euc2ProdToEuc4 ((x : Euc 2), 0))) = _
      rw [swarmW04G_handleMap_core (norm_le_one_of_closedD2 x)]
    obtain ⟨D_th, hDth_core, hDth_band, hDth_rng, hDth_bij, hDth_disj⟩ :=
      swarmW04H2_thin_disc_interior D_pre (fun p => hext_bij _ (swarmW04G_handleToEuc4_mem_omega p))
        (R := 7 / 16) (by norm_num) (by norm_num) hObs_closed
        (fun x _ => by
          rw [hDpre_core x]
          exact C.clean_int k _ (swarmW04G_coreParam_mem_intLens hr0 hr4 (norm_le_one_of_closedD2 x)))
        (fun p hp => by
          change ext_pre (handleToEuc4 p) ∉ stage3WhitneyObstacle P A.F
          rw [hband_eq p hp, (setup.itemR k).collarExt_obstacle_iff _ (hband_dom_of p hp)]
          refine close2CollarEmbed_inner_disj_sheets hr0 hr4 ?_
          rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
            abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          linarith [norm_le_one_of_closedD2 p.1])
    let Wd : CInfFramedDisc (col.b_W k) := {
      framing := D_th.framing
      agrees_boundary := D_th.agrees_boundary
      disjoint_K := hDth_disj
      locally_injective := D_th.locally_injective
      extMap := D_th.extMap
      contMDiff_extMap := D_th.contMDiff_extMap
      extMap_eq := D_th.extMap_eq
    }
    exact ⟨Wd,
      fun x => by change D_th.core x = _; rw [hDth_core]; exact hDpre_core x,
      fun p hp => by change D_th.framing p = _; rw [hDth_band p hp]; exact hband_eq p hp,
      hDth_rng.trans hrange_pre, hDth_bij⟩
  choose Wd hWd_core hWd_band hWd_rng hWd_bij using hWd_ex
  have hCore_eq_collar : ∀ k : F.D.κ, ∀ (x : ClosedD2) (z : Euc4), z ∈ close2CollarDomain →
      (Wd k).core x = (setup.itemR k).collarExt z →
      (euc4ToEuc2Prod z).2 = 0 ∧ (1 / 2 : ℝ) • (x : Euc 2) = (euc4ToEuc2Prod z).1 := by
    intro k x z hz hEq
    rw [hWd_core k x, (setup.itemR k).collarExt_def z] at hEq
    have hce_tw : close2CollarEmbed (setup.itemR k).r_e z ∈
        Metric.thickening (setup.ρ_tw_safe k) parabLensBdry4D :=
      Metric.thickening_mono (setup.hr_e_le_tw k) parabLensBdry4D
        (close2CollarEmbed_mem_thickening (setup.itemR k).hr_e_pos (setup.itemR k).hr_e_le hz)
    have hxp_l : swarmW04GCoreParam (setup.itemR k).r_e x.1 ∈ parabLens2D :=
      parabLensInt2D_subset_parabLens2D
        (swarmW04G_coreParam_mem_intLens (setup.itemR k).hr_e_pos (setup.itemR k).hr_e_le
          (norm_le_one_of_closedD2 x))
    obtain ⟨hxp_th, htw_eq⟩ :=
      setup.hOwn_pullback k _ hxp_l _ (setup.htw_safe_own k hce_tw) hEq
    have hlift_eq : swarmW04LensLift (swarmW04GCoreParam (setup.itemR k).r_e x.1) =
        close2CollarEmbed (setup.itemR k).r_e z :=
      setup.htw_inj_big k
        ((swarmW04H2_lensLift_mem_thickening_bdry_iff _).mpr hxp_th)
        (Metric.thickening_mono (setup.hρ_tw_le_inj k) parabLensBdry4D hce_tw) htw_eq
    obtain ⟨hv0, hp_eq⟩ := swarmW09C_close2CollarEmbed_eq_lensLift
      (setup.itemR k).hr_e_pos (setup.itemR k).hr_e_le hlift_eq.symm
    exact ⟨hv0, injective_close2RadU (injective_close2Psi2
      (setup.itemR k).hr_e_pos (setup.itemR k).hr_e_le hp_eq)⟩
  have hsmall : ∀ k, HasControlDiameter r (stage4PieceRadius_A3 η_fill) (Set.range (Wd k).framing) :=
    fun k => (C.small k).mono (hWd_rng k)
  have hlf : LocallyFinite (fun k => Set.range (Wd k).framing) := C.lf.subset hWd_rng
  have hdo : ∀ k (x y : ClosedD2), x ≠ y → (Wd k).core x = (Wd k).core y →
      (x : Euc 2) ∈ OpenD2 ∧ (y : Euc 2) ∈ OpenD2 := by
    have hside : ∀ k (x y : ClosedD2), (Wd k).core x = (Wd k).core y →
        (x : Euc 2) ∉ OpenD2 → x = y := by
      intro k x y hEq hx_not
      have hx_ge : (7 / 16 : ℝ) ≤ ‖(x : Euc 2)‖ := by
        have hx1 : 1 ≤ ‖(x : Euc 2)‖ := by
          by_contra hlt; push Not at hlt; exact hx_not (mem_ball_zero_iff.mpr hlt)
        linarith
      have hdom := hband_dom_of (x, ⟨0, mem_closedBall_self zero_le_one⟩) hx_ge
      have hx_col : (Wd k).core x = (setup.itemR k).collarExt (euc2ProdToEuc4 ((1 / 2 : ℝ) • x.1, 0)) :=
        hWd_band k (x, ⟨0, mem_closedBall_self zero_le_one⟩) hx_ge
      have hsm := (hCore_eq_collar k y _ hdom (hEq.symm.trans hx_col)).2
      rw [euc4ToEuc2Prod_euc2ProdToEuc4] at hsm
      exact (Subtype.ext (smul_right_injective (Euc 2) (by norm_num : (1 / 2 : ℝ) ≠ 0) hsm)).symm
    intro k x y hne hEq
    exact ⟨by by_contra h; exact hne (hside k x y hEq h),
      by by_contra h; exact hne (hside k y x hEq.symm h).symm⟩
  have hdf : ∀ k, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (Wd k).core p.1 = (Wd k).core p.2}.Finite := by
    intro k
    let f : ClosedD2 × ClosedD2 → Euc 2 × Euc 2 := fun p =>
      (swarmW04GCoreParam (setup.itemR k).r_e p.1.1, swarmW04GCoreParam (setup.itemR k).r_e p.2.1)
    have hfinj : Function.Injective f := fun p q h => Prod.ext
      (Subtype.ext (swarmW04G_injective_coreParam (setup.itemR k).hr_e_pos (setup.itemR k).hr_e_le
        (congrArg Prod.fst h)))
      (Subtype.ext (swarmW04G_injective_coreParam (setup.itemR k).hr_e_pos (setup.itemR k).hr_e_le
        (congrArg Prod.snd h)))
    refine (C.cross_finite_dp k k).preimage hfinj.injOn |>.subset ?_
    rintro ⟨x, y⟩ ⟨hne, hEq⟩
    refine ⟨swarmW04G_coreParam_mem_intLens (setup.itemR k).hr_e_pos (setup.itemR k).hr_e_le
        (norm_le_one_of_closedD2 x),
      swarmW04G_coreParam_mem_intLens (setup.itemR k).hr_e_pos (setup.itemR k).hr_e_le
        (norm_le_one_of_closedD2 y),
      fun h => hne (Subtype.ext (swarmW04G_injective_coreParam (setup.itemR k).hr_e_pos
        (setup.itemR k).hr_e_le (Prod.mk.inj h).2)), ?_⟩
    rwa [hWd_core k x, hWd_core k y] at hEq
  obtain ⟨R⟩ := swarmW04H_thinF_exists_reframedFamily col
  let S : Stage3CleanDualOutput P (stage4PieceRadius_A3 η_fill) :=
    swarmW04H_thinF_buildStage3 col R Wd hsmall hlf hWd_bij hdo hdf
  obtain ⟨⟨pushTubes⟩, charts⟩ :=
    swarmW04H_thinF_buildStage3_charts_and_pushTubes col R Wd hsmall hlf hWd_bij hdo hdf
  have hObs_eq : stage3WhitneyObstacle P A.F = stage3WhitneyObstacle P S.F' := by
    unfold stage3WhitneyObstacle; congr 1; ext y; simp only [mem_iUnion]
    change (∃ i, y ∈ Set.range (A.F i).core) ↔ ∃ i, y ∈ Set.range (R.A_final.F i).core
    simp [R.core_eq]
  have hS_core_eq : ∀ (k : S.κ) (x : ClosedD2), (S.whitney k).core x = (Wd k).core x := fun _ _ => rfl
  have hS_fram_eq : ∀ (k : S.κ) (p : StandardHandle), (S.whitney k).framing p = (Wd k).framing p := fun _ _ => rfl
  have hS_col_eq : ∀ (k : S.κ), (S.outerCollar k).collarMap = (setup.itemR k).outerCollar.collarMap := fun _ => rfl
  have hOwn_corner_pullback : ∀ (k : S.κ) (x : ClosedD2) (z : Euc4),
      z ∈ Metric.closedBall (0 : Euc4) 4 →
      (S.whitney k).core x = (setup.itemC k).cornerChart.chart.scaledEmbed z →
      swarmW04LensLift (swarmW04GCoreParam (setup.itemR k).r_e x.1) =
        close2CornerEmbedUnit true ((setup.itemC k).ε_c • z) ∧
        z ∈ DiffTop.ModelWhitneyQuarter := by
    intro k x z hz4 hx
    have hbd := close2CornerEmbedUnit_scaled_bounds true (setup.itemC k).hε_c_pos
      (setup.itemC k).hε_c_le (Metric.closedBall_subset_closedBall (by norm_num) hz4)
    rw [hS_core_eq, hWd_core k x, (setup.itemC k).corner_scaledEmbed_eq z hz4] at hx
    have hxp_l : swarmW04GCoreParam (setup.itemR k).r_e x.1 ∈ parabLens2D :=
      parabLensInt2D_subset_parabLens2D
        (swarmW04G_coreParam_mem_intLens (setup.itemR k).hr_e_pos (setup.itemR k).hr_e_le
          (norm_le_one_of_closedD2 x))
    obtain ⟨hxp_th, htw_eq⟩ := setup.hOwn_pullback k _ hxp_l _
      (Metric.thickening_mono (setup.h16ε_le_own k) parabLensBdry4D hbd.2.1) hx
    have hfix : topTwistDiffeo (F.W k).m (close2CornerEmbedUnit true ((setup.itemC k).ε_c • z)) =
        close2CornerEmbedUnit true ((setup.itemC k).ε_c • z) :=
      topTwistDiffeo_eq_self_of_abs_ge (F.W k).m (by linarith only [hbd.2.2])
    have hlift_eq : swarmW04LensLift (swarmW04GCoreParam (setup.itemR k).r_e x.1) =
        close2CornerEmbedUnit true ((setup.itemC k).ε_c • z) :=
      setup.htw_inj_big k ((swarmW04H2_lensLift_mem_thickening_bdry_iff _).mpr hxp_th)
        (Metric.thickening_mono (setup.h16ε_le_ρinj k) parabLensBdry4D hbd.2.1)
        (htw_eq.trans hfix.symm)
    have hw_lens : close2CornerEmbedUnit true ((setup.itemC k).ε_c • z) ∈ parabLens4D := by
      rw [← hlift_eq]; exact ⟨rfl, rfl, hxp_l.1, hxp_l.2.1, hxp_l.2.2⟩
    obtain ⟨h0q, h1q, h2q, h3q⟩ :=
      (close2CornerEmbedUnit_mem_parabLens4D_iff true hbd.1).mp hw_lens
    have hε0 := (setup.itemC k).hε_c_pos
    exact ⟨hlift_eq, nonneg_of_mul_nonneg_right h0q hε0,
      (mul_eq_zero.mp h1q).resolve_left hε0.ne',
      nonneg_of_mul_nonneg_right h2q hε0,
      (mul_eq_zero.mp h3q).resolve_left hε0.ne'⟩
  have hFor_corner_disj : ∀ k l : S.κ, k ≠ l →
      Disjoint ((setup.itemC k).cornerChart.chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4)
        (Set.range (S.whitney l).core) := by
    intro k l hkl
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz4, rfl⟩ ⟨x, hx⟩
    have hbd := close2CornerEmbedUnit_scaled_bounds true (setup.itemC k).hε_c_pos
      (setup.itemC k).hε_c_le (Metric.closedBall_subset_closedBall (by norm_num) hz4)
    rw [hS_core_eq, hWd_core l x, (setup.itemC k).corner_scaledEmbed_eq z hz4] at hx
    exact Set.disjoint_left.mp (setup.hFor_disj k l (Ne.symm hkl))
      ⟨_, Metric.thickening_mono (setup.h16ε_le_for k) parabLensBdry4D hbd.2.1, rfl⟩
      ⟨_, parabLensInt2D_subset_parabLens2D
        (swarmW04G_coreParam_mem_intLens (setup.itemR l).hr_e_pos (setup.itemR l).hr_e_le
          (norm_le_one_of_closedD2 x)), hx⟩
  -- Key universal collar-vs-corner disjointness via `topTwistDiffeo (-m)`:
  have hCol_disj_not_th : ∀ (k : S.κ) (S_mod : Set Euc4), S_mod ⊆ Metric.closedBall (0 : Euc4) 4 →
      (∀ z ∈ S_mod, close2CornerEmbedUnit true ((setup.itemC k).ε_c • z) ∉
        Metric.thickening (setup.itemR k).r_e parabLensBdry4D) →
      Disjoint ((setup.itemR k).collarExt '' close2CollarDomain)
        ((setup.itemC k).cornerChart.chart.scaledEmbed '' S_mod) := by
    intro k S_mod hS4 hnot
    rw [Set.disjoint_left]
    rintro _ ⟨z_col, hz_col, rfl⟩ ⟨z, hzS, hEq⟩
    rw [(setup.itemR k).collarExt_def, (setup.itemC k).corner_scaledEmbed_eq z (hS4 hzS)] at hEq
    have hce_tw : close2CollarEmbed (setup.itemR k).r_e z_col ∈
        Metric.thickening (setup.ρ_tw_safe k) parabLensBdry4D :=
      Metric.thickening_mono (setup.hr_e_le_tw k) parabLensBdry4D
        (close2CollarEmbed_mem_thickening (setup.itemR k).hr_e_pos (setup.itemR k).hr_e_le hz_col)
    have hbd := close2CornerEmbedUnit_scaled_bounds true (setup.itemC k).hε_c_pos
      (setup.itemC k).hε_c_le (Metric.closedBall_subset_closedBall (by norm_num) (hS4 hzS))
    have hinj := F.Φ_inj k
      (Metric.thickening_mono (F.ρ_cl_le k) parabLensBdry4D (setup.htw_safe_cl k hce_tw))
      (Metric.thickening_mono ((setup.h16ε_le_ρcl k).trans (F.ρ_cl_le k)) parabLensBdry4D hbd.2.1)
      hEq.symm
    have hinv := congrArg (topTwistDiffeo (-(F.W k).m)) hinj
    rw [setup.htw_safe_inv k _ hce_tw,
      topTwistDiffeo_eq_self_of_abs_ge (-(F.W k).m) (by linarith only [hbd.2.2])] at hinv
    exact hnot z hzS (hinv ▸ close2CollarEmbed_mem_thickening (setup.itemR k).hr_e_pos
      (setup.itemR k).hr_e_le hz_col)
  -- Key surjectivity onto any `ModelWhitneyQuarter` point avoiding `thickening r_e parabLensBdry4D`:
  have hQNF_surj_aux : ∀ (k : S.κ) (z : Euc4),
      z ∈ DiffTop.ModelWhitneyQuarter ∩ Metric.closedBall (0 : Euc4) 4 →
      close2CornerEmbedUnit true ((setup.itemC k).ε_c • z) ∉
        Metric.thickening (setup.itemR k).r_e parabLensBdry4D →
      ∃ x : ClosedD2, 0 < ‖(x : Euc 2)‖ ∧ ‖(x : Euc 2)‖ < 7 / 16 ∧
        (S.whitney k).core x = (setup.itemC k).cornerChart.chart.scaledEmbed z ∧
        (∀ y : ClosedD2, (S.whitney k).core y = (setup.itemC k).cornerChart.chart.scaledEmbed z → y = x) := by
    intro k z ⟨hzQ, hz4⟩ hw_not_th
    have hbd := close2CornerEmbedUnit_scaled_bounds true (setup.itemC k).hε_c_pos
      (setup.itemC k).hε_c_le (Metric.closedBall_subset_closedBall (by norm_num) hz4)
    have hε0 := (setup.itemC k).hε_c_pos
    have hεz_Q : (setup.itemC k).ε_c • z ∈ DiffTop.ModelWhitneyQuarter :=
      ⟨mul_nonneg hε0.le hzQ.1,
       by change (setup.itemC k).ε_c * z 1 = 0; rw [hzQ.2.1, mul_zero],
       mul_nonneg hε0.le hzQ.2.2.1,
       by change (setup.itemC k).ε_c * z 3 = 0; rw [hzQ.2.2.2, mul_zero]⟩
    set w := close2CornerEmbedUnit true ((setup.itemC k).ε_c • z)
    have hw_lens : w ∈ parabLens4D := (close2CornerEmbedUnit_mem_parabLens4D_iff true hbd.1).mpr hεz_Q
    let p : Euc 2 := WithLp.toLp 2 ![w 1, w 2]
    have hw_lift : swarmW04LensLift p = w := by
      ext i; fin_cases i <;> simp [p, swarmW04LensLift, hw_lens.1, hw_lens.2.1]
    have hp_not_th : p ∉ Metric.thickening (setup.itemR k).r_e parabLensBdry2D := fun h =>
      hw_not_th (hw_lift ▸ (swarmW04H2_lensLift_mem_thickening_bdry_iff p).mpr h)
    have hp_int : p ∈ parabLensInt2D := by
      by_contra hni
      have hpB : p ∈ parabLensBdry2D := by
        refine ⟨hw_lens.2.2.1, ?_⟩
        by_contra hnot; push Not at hnot
        have h1 : p 0 ^ 2 - 1 < p 1 := lt_of_le_of_ne hw_lens.2.2.2.1 (Ne.symm hnot.1)
        have h2 : p 1 < 1 - p 0 ^ 2 := lt_of_le_of_ne hw_lens.2.2.2.2 hnot.2
        have h0 : |p 0| < 1 := by
          have : p 0 ^ 2 < 1 := by linarith
          rw [← sq_abs] at this; nlinarith [abs_nonneg (p 0)]
        exact hni ⟨h0, h1, h2⟩
      exact hp_not_th (Metric.self_subset_thickening (setup.itemR k).hr_e_pos parabLensBdry2D hpB)
    obtain ⟨u, hu_open, hu_eq⟩ := swarmW04H2_coreParam_surj_away_from_bdry
      (setup.itemR k).hr_e_pos (setup.itemR k).hr_e_le hp_int hp_not_th
    let x : ClosedD2 := ⟨u, Metric.ball_subset_closedBall hu_open⟩
    have hx_eq : (S.whitney k).core x = (setup.itemC k).cornerChart.chart.scaledEmbed z := by
      rw [hS_core_eq, hWd_core k, hu_eq, hw_lift,
        C.eq_orig_near_bdry k w (Metric.thickening_mono (setup.h16ε_le_rtop k) parabLensBdry4D hbd.2.1)]
      exact ((setup.itemC k).corner_whitneyQuarter_eq z hz4 hzQ).symm
    have hpb_x := (hOwn_corner_pullback k x z hz4 hx_eq).1
    have hx_pos : 0 < ‖(x : Euc 2)‖ := by
      refine norm_pos_iff.mpr fun h0 => ?_
      have hc0 : swarmW04GCoreParam (setup.itemR k).r_e 0 = 0 :=
        swarmW04H2_coreParam_zero (setup.itemR k).hr_e_pos (setup.itemR k).hr_e_le
      rw [h0, hc0] at hpb_x
      have h1 := congrArg (fun v : Euc4 => |v 1|) hpb_x
      change |(0 : ℝ)| = |w 1| at h1
      rw [abs_zero] at h1; linarith [hbd.2.2]
    have hx_lt : ‖(x : Euc 2)‖ < 7 / 16 := by
      by_contra hge; push Not at hge
      have hband := hWd_band k (x, ⟨0, mem_closedBall_self zero_le_one⟩) hge
      change (S.whitney k).core x = _ at hband
      rw [hx_eq] at hband
      exact Set.disjoint_left.mp (hCol_disj_not_th k {z} (Set.singleton_subset_iff.mpr hz4)
        (fun z' hz' => by rw [Set.mem_singleton_iff.mp hz']; exact hw_not_th))
        ⟨_, hband_dom_of (x, ⟨0, mem_closedBall_self zero_le_one⟩) hge, rfl⟩
        ⟨z, Set.mem_singleton z, hband⟩
    refine ⟨x, hx_pos, hx_lt, hx_eq, fun y hy => ?_⟩
    have hpb_y := (hOwn_corner_pullback k y z hz4 hy).1
    have hcp_eq : swarmW04GCoreParam (setup.itemR k).r_e y.1 =
        swarmW04GCoreParam (setup.itemR k).r_e x.1 := by
      have h := hpb_y.trans hpb_x.symm
      ext i; fin_cases i
      · exact congrArg (fun v : Euc4 => v 1) h
      · exact congrArg (fun v : Euc4 => v 2) h
    exact Subtype.ext (swarmW04G_injective_coreParam (setup.itemR k).hr_e_pos (setup.itemR k).hr_e_le hcp_eq)
  -- Construct `CC`, `pkg`, `S3`, and `B`:
  let CC : SwarmW07CleanCornerChart S (stage4PieceRadius_A3 η_fill) (fun _ => true) := {
    chart := fun k => swarmW09CCastTransverseChart
      (congrArg (fun f : C(ClosedD2, M) => Set.range f) (R.core_eq (F.D.pair k).firstDisc).symm)
      (congrArg (fun f : C(ClosedD2, M) => Set.range f) (R.core_eq (F.D.pair k).secondDisc).symm)
      (congrFun (congrArg DFunLike.coe (R.core_eq (F.D.pair k).firstDisc).symm) _)
      (setup.itemC k).cornerChart
    clean := fun k z hz hobs => by
      dsimp only [swarmW09CCastTransverseChart] at hobs; rw [← hObs_eq] at hobs
      exact ((setup.itemC k).corner_obstacle_iff z hz).mp hobs
    planeA := fun k z hz ⟨hz2, hz3⟩ => by
      dsimp only [swarmW09CCastTransverseChart]
      change (setup.itemC k).cornerChart.chart.scaledEmbed z ∈
        Set.range (R.A_final.F (F.D.pair k).firstDisc).core
      rw [R.core_eq, (setup.itemC k).corner_scaledEmbed_eq z hz]
      let ε_c := (setup.itemC k).ε_c
      have hε0 := (setup.itemC k).hε_c_pos
      have hε64 := (setup.itemC k).hε_c_le
      have hεc := setup.h16ε_le_c k
      have hz' : ‖z‖ ≤ 4 := mem_closedBall_zero_iff.mp hz
      have hc0 : |z 0| ≤ 4 := (show |z 0| ≤ ‖z‖ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z 0).trans hz'
      have hc1 : |z 1| ≤ 4 := (show |z 1| ≤ ‖z‖ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z 1).trans hz'
      set s := Real.sqrt (1 - ε_c * z 0)
      set t := ε_c * z 1
      have hrad : 0 ≤ 1 - ε_c * z 0 := by have := (abs_le.mp hc0).2; nlinarith only [this, hε0, hε64]
      have hpt : close2CornerEmbedUnit true (ε_c • z) = parabSheetF (WithLp.toLp 2 ![s, t]) := by
        ext i; fin_cases i
        · change ε_c * z 3 = 0; rw [hz3, mul_zero]
        · change (1 : ℝ) * Real.sqrt (1 - (ε_c * z 0 + ε_c * z 2)) = s
          rw [hz2, mul_zero, add_zero, one_mul]
        · change ε_c * z 2 - ε_c * z 0 = s ^ 2 - 1
          rw [hz2, mul_zero, zero_sub, Real.sq_sqrt hrad]; ring
        · rfl
      rw [hpt]; refine F.model_F_core k s t ?_ ?_
      · rw [abs_of_nonneg (Real.sqrt_nonneg _)]
        refine (Real.sqrt_lt' (by linarith [F.c_pos k])).mpr ?_
        have := (abs_le.mp hc0).1; nlinarith only [this, hε0, hεc, F.c_pos k]
      · dsimp only [t]; rw [abs_mul, abs_of_pos hε0]; nlinarith only [hc1, hε0, hεc, F.c_pos k]
    planeB := fun k z hz ⟨hz0, hz1⟩ => by
      dsimp only [swarmW09CCastTransverseChart]
      change (setup.itemC k).cornerChart.chart.scaledEmbed z ∈
        Set.range (R.A_final.F (F.D.pair k).secondDisc).core
      rw [R.core_eq, (setup.itemC k).corner_scaledEmbed_eq z hz]
      let ε_c := (setup.itemC k).ε_c
      have hε0 := (setup.itemC k).hε_c_pos
      have hε64 := (setup.itemC k).hε_c_le
      have hεc := setup.h16ε_le_c k
      have hz' : ‖z‖ ≤ 4 := mem_closedBall_zero_iff.mp hz
      have hc2 : |z 2| ≤ 4 := (show |z 2| ≤ ‖z‖ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z 2).trans hz'
      have hc3 : |z 3| ≤ 4 := (show |z 3| ≤ ‖z‖ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z 3).trans hz'
      set s := Real.sqrt (1 - ε_c * z 2)
      set t := ε_c * z 3
      have hrad : 0 ≤ 1 - ε_c * z 2 := by have := (abs_le.mp hc2).2; nlinarith only [this, hε0, hε64]
      have hpt : close2CornerEmbedUnit true (ε_c • z) = parabSheetG (WithLp.toLp 2 ![t, s]) := by
        ext i; fin_cases i
        · rfl
        · change (1 : ℝ) * Real.sqrt (1 - (ε_c * z 0 + ε_c * z 2)) = s
          rw [hz0, mul_zero, zero_add, one_mul]
        · change ε_c * z 2 - ε_c * z 0 = 1 - s ^ 2
          rw [hz0, mul_zero, sub_zero, Real.sq_sqrt hrad]; ring
        · change ε_c * z 1 = 0; rw [hz1, mul_zero]
      rw [hpt]; refine F.model_G_core k s t ?_ ?_
      · rw [abs_of_nonneg (Real.sqrt_nonneg _)]
        refine (Real.sqrt_lt' (by linarith [F.c_pos k])).mpr ?_
        have := (abs_le.mp hc2).1; nlinarith only [this, hε0, hεc, F.c_pos k]
      · dsimp only [t]; rw [abs_mul, abs_of_pos hε0]; nlinarith only [hc3, hε0, hεc, F.c_pos k]
    avoids_K_bdy := fun k => by
      dsimp only [swarmW09CCastTransverseChart]
      exact (F.N_avoid k).mono ((setup.itemC k).corner_imgBall_sub_N.trans interior_subset)
        Set.subset_union_left
    no_other_dp := fun k z hz hzne i j x y hne hx => by
      dsimp only [swarmW09CCastTransverseChart] at hx ⊢
      change (R.A_final.F i).core x = _ at hx
      change (R.A_final.F j).core y ≠ _
      rw [R.core_eq] at hx ⊢; exact setup.corner_no_other_dp k hz hzne hne hx
    avoids_G := fun k i => by
      dsimp only [swarmW09CCastTransverseChart]
      change Disjoint _ (Set.range (R.A_final.G i).core); rw [R.G_eq]
      exact (F.N_avoid k).mono ((setup.itemC k).corner_imgBall_sub_N.trans interior_subset)
        ((Set.subset_iUnion (fun j => Set.range (A.G j).core) i).trans Set.subset_union_right)
    pairwise_disjoint := fun k l hkl => by
      dsimp only [Function.onFun, swarmW09CCastTransverseChart]
      exact (F.N_pw hkl).mono
        ((setup.itemC k).corner_imgBall_sub_N.trans interior_subset)
        ((setup.itemC l).corner_imgBall_sub_N.trans interior_subset)
    locally_finite := F.N_lf.subset fun k => by
      dsimp only [swarmW09CCastTransverseChart]
      exact (setup.itemC k).corner_imgBall_sub_N.trans interior_subset
  }
  have hCC_chart : ∀ k, (CC.chart k).chart = (setup.itemC k).cornerChart.chart := fun _ => rfl
  have hQNF_tub : ∀ k : S.κ,
      Set.range (S.whitney k).core ∩ (CC.chart k).chart.scaledEmbed '' DiffTop.cliffordTubularNhd 1 =
        (CC.chart k).chart.scaledEmbed ''
          (DiffTop.ModelWhitneyQuarter ∩ DiffTop.cliffordTubularNhd 1) := by
    intro k; rw [hCC_chart k]; ext y; constructor
    · rintro ⟨⟨x, hx⟩, ⟨z, hztub, rfl⟩⟩
      exact ⟨z, ⟨(hOwn_corner_pullback k x z
        (Metric.ball_subset_closedBall (close2_cliffordTubularNhd_one_subset_ball4 hztub)) hx).2,
        hztub⟩, rfl⟩
    · rintro ⟨z, ⟨hzQ, hztub⟩, rfl⟩
      have hz4 : z ∈ Metric.closedBall (0 : Euc4) 4 :=
        Metric.ball_subset_closedBall (close2_cliffordTubularNhd_one_subset_ball4 hztub)
      have hw_not_th : close2CornerEmbedUnit true ((setup.itemC k).ε_c • z) ∉
          Metric.thickening (setup.itemR k).r_e parabLensBdry4D :=
        Set.disjoint_left.mp
          (close2CornerEmbedUnit_tubNhd_disjoint_thickening true (setup.itemC k).hε_c_pos
            (by linarith [(setup.itemC k).hε_c_le]) (setup.hr_e_lt_corner k))
          ⟨(setup.itemC k).ε_c • z, ⟨z, hztub, rfl⟩, rfl⟩
      obtain ⟨x, _, _, hx_eq, _⟩ := hQNF_surj_aux k z ⟨hzQ, hz4⟩ hw_not_th
      exact ⟨⟨x, hx_eq⟩, ⟨z, hztub, rfl⟩⟩
  have hcol_range_sub : ∀ (l : S.κ),
      Set.range (S.outerCollar l).collarMap ⊆ (setup.itemR l).collarExt '' close2CollarDomain := by
    rintro l _ ⟨p, rfl⟩
    rw [hS_col_eq l, ← (setup.itemR l).collarExt_eq p]
    exact ⟨handleToEuc4 p.1, outerCollarAnnulus_mem_close2CollarDomain p, rfl⟩
  have hcol_sub_N : ∀ (l : S.κ), Set.range (S.outerCollar l).collarMap ⊆ F.N l := fun l =>
    (hcol_range_sub l).trans ((setup.itemR l).collarExt_sub_N.trans interior_subset)
  have hmod_disj_col : ∀ (k l : S.κ) (S_mod : Set Euc4), S_mod ⊆ Metric.closedBall (0 : Euc4) 4 →
      Disjoint ((setup.itemR k).collarExt '' close2CollarDomain)
        ((setup.itemC k).cornerChart.chart.scaledEmbed '' S_mod) →
      Disjoint ((CC.chart k).chart.scaledEmbed '' S_mod) (Set.range (S.outerCollar l).collarMap) := by
    intro k l S_mod hS4 hself
    rw [hCC_chart k]
    by_cases hkl : k = l
    · subst hkl; exact hself.symm.mono_right (hcol_range_sub k)
    · exact (F.N_pw hkl).mono
        (((Set.image_mono hS4).trans ((setup.itemC k).cornerChart.chart.scaledEmbed_subset_imgBall
          (setup.itemC k).cornerChart.scale_four.le)).trans
          ((setup.itemC k).corner_imgBall_sub_N.trans interior_subset))
        (hcol_sub_N l)
  have hTub_disj_col : ∀ k l : S.κ,
      Disjoint ((CC.chart k).chart.scaledEmbed '' DiffTop.cliffordTubularNhd 1)
        (Set.range (S.outerCollar l).collarMap) := fun k l =>
    hmod_disj_col k l _ (close2_cliffordTubularNhd_one_subset_ball4.trans Metric.ball_subset_closedBall)
      (setup.hcollar_disj_tubNhd k)
  let L : ∀ k : S.κ, SwarmLiftedCliffordModel (CC.chart k).chart (swarmW05_K_subset_obstacle S) :=
    fun k => CC.cliffordModel k
  let q : S.κ → M := fun k => (CC.chart k).chart.scaledEmbed (DiffTop.cliffordParam 1 (0, 0))
  have hbody_hit : ∀ k : S.κ,
      (L k).model.toThickened.coreSurface ∩ Set.range (S.whitney k).core = {q k} := by
    intro k
    have hcore_tub : (L k).model.toThickened.coreSurface ⊆
        (CC.chart k).chart.scaledEmbed '' DiffTop.cliffordTubularNhd 1 :=
      (L k).model.toThickened.coreSurface_subset.trans (L k).body_in_tubNhd
    have htub_cl4 : DiffTop.cliffordTubularNhd 1 ⊆ Metric.closedBall (0 : Euc4) 4 :=
      close2_cliffordTubularNhd_one_subset_ball4.trans Metric.ball_subset_closedBall
    rw [← (L k).body_core_inter_whitney]; ext y; constructor
    · rintro ⟨hyC, hyW⟩
      have hmem : y ∈ Set.range (S.whitney k).core ∩
          (CC.chart k).chart.scaledEmbed '' DiffTop.cliffordTubularNhd 1 := ⟨hyW, hcore_tub hyC⟩
      rw [hQNF_tub k] at hmem
      obtain ⟨z, ⟨hzQ, hztub⟩, rfl⟩ := hmem
      exact ⟨hyC, ⟨z, ⟨hzQ, htub_cl4 hztub⟩, rfl⟩⟩
    · rintro ⟨hyC, ⟨z, ⟨hzQ, hz4⟩, rfl⟩⟩
      obtain ⟨z', hz'tub, hz'eq⟩ := hcore_tub hyC
      have hzz' : z = z' := (CC.chart k).chart.scaledEmbed_injOn (CC.chart k).scale_four.le
        hz4 (htub_cl4 hz'tub) hz'eq.symm
      have hmem : (CC.chart k).chart.scaledEmbed z ∈
          (CC.chart k).chart.scaledEmbed '' (DiffTop.ModelWhitneyQuarter ∩ DiffTop.cliffordTubularNhd 1) :=
        ⟨z, ⟨hzQ, hzz' ▸ hz'tub⟩, rfl⟩
      rw [← hQNF_tub k] at hmem; exact ⟨hyC, hmem.1⟩
  have hq_mem (k : S.κ) : q k ∈ (L k).model.toThickened.coreSurface ∩ Set.range (S.whitney k).core := by
    rw [hbody_hit k]; exact Set.mem_singleton _
  have hball2_cl4 : Metric.ball (0 : Euc4) 2 ⊆ Metric.closedBall (0 : Euc4) 4 :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by norm_num))
  have hQNF_for2 : ∀ k l : S.κ, k ≠ l →
      Disjoint ((CC.chart k).chart.scaledEmbed '' Metric.ball (0 : Euc4) 2)
        (Set.range (S.whitney l).core) := fun k l hkl => by
    rw [hCC_chart k]; exact (hFor_corner_disj k l hkl).mono_left (Set.image_mono hball2_cl4)
  have hbody_sub_img (k : S.κ) : (L k).model.toThickened.thickening ⊆ (CC.chart k).chart.imgBall :=
    (L k).body_in_ball2.trans ((Set.image_mono hball2_cl4).trans
      ((CC.chart k).chart.scaledEmbed_subset_imgBall (CC.chart k).scale_four.le))
  have hpunc_sub_img (k : S.κ) : Set.range (L k).punctureCap.disc.framing ⊆ (CC.chart k).chart.imgBall :=
    (L k).puncture_in_ball2.trans ((Set.image_mono hball2_cl4).trans
      ((CC.chart k).chart.scaledEmbed_subset_imgBall (CC.chart k).scale_four.le))
  have hq_room : ∀ k : S.κ, ∃ x : ClosedD2, (S.whitney k).core x = q k ∧
      0 < ‖(x : Euc 2)‖ ∧ ‖(x : Euc 2)‖ < 7 / 16 ∧
      ∀ l y, (S.whitney l).core y = q k → (l, y) = (k, x) := fun k => by
    let z₀ : Euc4 := DiffTop.cliffordParam 1 (0, 0)
    have hz₀_Q : z₀ ∈ DiffTop.ModelWhitneyQuarter := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [z₀, DiffTop.cliffordParam]
    have hz₀_tub : z₀ ∈ DiffTop.cliffordTubularNhd 1 := by
      simp [z₀, DiffTop.cliffordTubularNhd, DiffTop.cliffordParam]
    have hz₀4 : z₀ ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (close2_cliffordTubularNhd_one_subset_ball4 hz₀_tub)
    have hw_not_th : close2CornerEmbedUnit true ((setup.itemC k).ε_c • z₀) ∉
        Metric.thickening (setup.itemR k).r_e parabLensBdry4D :=
      Set.disjoint_left.mp
        (close2CornerEmbedUnit_tubNhd_disjoint_thickening true (setup.itemC k).hε_c_pos
          (by linarith [(setup.itemC k).hε_c_le]) (setup.hr_e_lt_corner k))
        ⟨(setup.itemC k).ε_c • z₀, ⟨z₀, hz₀_tub, rfl⟩, rfl⟩
    obtain ⟨x, hx0, hx7, hx_eq, hx_uniq⟩ := hQNF_surj_aux k z₀ ⟨hz₀_Q, hz₀4⟩ hw_not_th
    refine ⟨x, by simpa [q, hCC_chart k, z₀] using hx_eq, hx0, hx7, fun l y hy => ?_⟩
    by_cases hlk : l = k
    · subst hlk
      exact Prod.ext rfl (hx_uniq y (by simpa [q, hCC_chart l, z₀] using hy))
    · exfalso
      exact Set.disjoint_left.mp (hFor_corner_disj k l (Ne.symm hlk))
        ⟨z₀, hz₀4, by simpa [q, hCC_chart k, z₀] using hy.symm⟩ ⟨y, rfl⟩
  let pkg : SwarmW07CliffordPackage S (fun _ => true) := {
    CC := CC
    clifford := fun k => swarmW07CliffordData (CC.chart k).chart (CC.chart k).scale_four
    clifford_torus := fun _ => rfl
    clifford_tubNhd := fun _ => rfl
    clifford_capA := fun _ => rfl
    clifford_capB := fun _ => rfl
    lift := L
    lift_eq_canonical := fun _ => rfl
    q := q
    q_eq := fun _ => rfl
    q_core := fun k => (hq_mem k).2
    q_clean := fun k l hkl => Set.disjoint_left.mp
      ((hQNF_for2 k l hkl).mono_left (L k).body_in_ball2)
      ((L k).model.toThickened.coreSurface_subset (hq_mem k).1)
    body_hit := hbody_hit
    body_off_diag := fun k l hkl =>
      (hQNF_for2 k l hkl).mono_left ((L k).model.toThickened.coreSurface_subset.trans (L k).body_in_ball2)
    body_foreign_whitney_clear := fun k l hkl => (hQNF_for2 k l hkl).mono_left (L k).body_in_ball2
    body_own_whitney_model := fun k => by
      rintro y ⟨hyW, hyBP⟩
      have hytub : y ∈ (CC.chart k).chart.scaledEmbed '' DiffTop.cliffordTubularNhd 1 :=
        hyBP.elim (fun h => (L k).body_in_tubNhd h) (fun h => (L k).puncture_in_tubNhd h)
      have hmem : y ∈ Set.range (S.whitney k).core ∩
          (CC.chart k).chart.scaledEmbed '' DiffTop.cliffordTubularNhd 1 := ⟨hyW, hytub⟩
      rw [hQNF_tub k] at hmem
      obtain ⟨z, ⟨hzQ, hztub⟩, rfl⟩ := hmem
      exact ⟨z, ⟨hzQ, Metric.ball_subset_closedBall (close2_cliffordTubularNhd_one_subset_ball4 hztub)⟩, rfl⟩
    body_transverse := fun k => by
      obtain ⟨x, hx, _, hx7, _⟩ := hq_room k
      let γ : Euc 2 → Euc4 := fun u => DiffTop.cliffordParam 1 (u 0, u 1)
      have hγ_cd : ContDiff ℝ ∞ γ := by
        have hEq : γ = fun u : Euc 2 =>
            WithLp.toLp 2 ![Real.cos (u 0), Real.sin (u 0), Real.cos (u 1), Real.sin (u 1)] := by
          funext u; ext i; fin_cases i <;> simp [γ, DiffTop.cliffordParam]
        rw [hEq]
        refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
        fin_cases i
        · exact Real.contDiff_cos.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
        · exact Real.contDiff_sin.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
        · exact Real.contDiff_cos.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
        · exact Real.contDiff_sin.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
      have hγ_e0 : fderiv ℝ γ 0 (EuclideanSpace.single 0 1) = WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0] := by
        apply swarmW09C_fderiv_single (hγ_cd.differentiable (by simp) 0) 0
        refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_pi.mpr fun i => ?_)
        fin_cases i
        · simpa [γ, DiffTop.cliffordParam, EuclideanSpace.single] using Real.hasDerivAt_cos 0
        · simpa [γ, DiffTop.cliffordParam, EuclideanSpace.single] using Real.hasDerivAt_sin 0
        · simpa [γ, DiffTop.cliffordParam, EuclideanSpace.single] using hasDerivAt_const (0 : ℝ) (1 : ℝ)
        · simpa [γ, DiffTop.cliffordParam, EuclideanSpace.single] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
      have hγ_e1 : fderiv ℝ γ 0 (EuclideanSpace.single 1 1) = WithLp.toLp 2 ![(0 : ℝ), 0, 0, 1] := by
        apply swarmW09C_fderiv_single (hγ_cd.differentiable (by simp) 0) 1
        refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_pi.mpr fun i => ?_)
        fin_cases i
        · simpa [γ, DiffTop.cliffordParam, EuclideanSpace.single] using hasDerivAt_const (0 : ℝ) (1 : ℝ)
        · simpa [γ, DiffTop.cliffordParam, EuclideanSpace.single] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
        · simpa [γ, DiffTop.cliffordParam, EuclideanSpace.single] using Real.hasDerivAt_cos 0
        · simpa [γ, DiffTop.cliffordParam, EuclideanSpace.single] using Real.hasDerivAt_sin 0
      have hγ_rng : LinearMap.range (fderiv ℝ γ 0).toLinearMap = swarmW09CSubspace13 := by
        apply le_antisymm
        · rintro _ ⟨v, rfl⟩
          have hv : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
            ext i; fin_cases i <;> simp [EuclideanSpace.single]
          rw [hv, map_add, map_smul, map_smul]
          change (v 0 • fderiv ℝ γ 0 (EuclideanSpace.single 0 1) +
            v 1 • fderiv ℝ γ 0 (EuclideanSpace.single 1 1)) ∈ swarmW09CSubspace13
          rw [hγ_e0, hγ_e1]; exact ⟨by simp, by simp⟩
        · intro w hw
          refine ⟨WithLp.toLp 2 ![w 1, w 3], ?_⟩
          have hv : (WithLp.toLp 2 ![w 1, w 3] : Euc 2) =
              w 1 • EuclideanSpace.single 0 1 + w 3 • EuclideanSpace.single 1 1 := by
            ext i; fin_cases i <;> simp [EuclideanSpace.single]
          change fderiv ℝ γ 0 (WithLp.toLp 2 ![w 1, w 3]) = w
          rw [hv, map_add, map_smul, map_smul, hγ_e0, hγ_e1]
          ext i; fin_cases i <;> simp [hw.1, hw.2]
      refine ⟨x, hx, rfl, swarmW09C_transverse_of_openQNF (S.whitney k) (S.whitney_bij_fderiv k)
        (CC.chart k).chart (CC.chart k).scale_four (DiffTop.isOpen_cliffordTubularNhd 1)
        close2_cliffordTubularNhd_one_subset_ball4
        (by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [DiffTop.cliffordParam])
        (by simp [DiffTop.cliffordTubularNhd, DiffTop.cliffordParam])
        (mem_ball_zero_iff.mpr (by linarith)) hx
        (fun y z hz hEq => (hOwn_corner_pullback k y z
          (Metric.ball_subset_closedBall (close2_cliffordTubularNhd_one_subset_ball4 hz))
          (by simpa [hCC_chart k] using hEq)).2)
        hγ_cd.contDiffAt rfl hγ_rng⟩
    body_pw := fun k l hkl => (CC.pairwise_disjoint hkl).mono (hbody_sub_img k) (hbody_sub_img l)
    puncture_avoids_whitney := fun k => by
      rw [Set.disjoint_iUnion_right]; intro l
      by_cases hlk : l = k
      · subst hlk; rw [Set.disjoint_left]; intro y hyP hyW
        have hmem : y ∈ Set.range (S.whitney l).core ∩
            (CC.chart l).chart.scaledEmbed '' DiffTop.cliffordTubularNhd 1 :=
          ⟨hyW, (L l).puncture_in_tubNhd hyP⟩
        rw [hQNF_tub l] at hmem
        obtain ⟨z, ⟨hzQ, hztub⟩, rfl⟩ := hmem
        exact Set.disjoint_left.mp (L l).puncture_disjoint_whitney hyP
          ⟨z, ⟨hzQ, Metric.ball_subset_closedBall (close2_cliffordTubularNhd_one_subset_ball4 hztub)⟩, rfl⟩
      · exact (hQNF_for2 k l (Ne.symm hlk)).mono_left (L k).puncture_in_ball2
    puncture_foreign_clear := fun k l hkl =>
      (CC.pairwise_disjoint hkl).mono (hpunc_sub_img k)
        (Set.union_subset (hbody_sub_img l) (hpunc_sub_img l))
    body_collar_clear := fun k l => (hTub_disj_col k l).mono_left (L k).body_in_tubNhd
    puncture_collar_clear := fun k l => (hTub_disj_col k l).mono_left (L k).puncture_in_tubNhd
    meridianA_unique_hit := fun k => swarmW07_meridianA_unique_sheet_hit CC k
    meridianB_unique_hit := fun k => swarmW07_meridianB_unique_sheet_hit CC k
  }
  let S3 : SwarmW09Stage3Package η_fill P := {
    S := S
    pushTubes := pushTubes
    charts := charts
    excision := swarmW09CCastExcision hObs_eq setup.excision
    collarDomain := fun _ => close2CollarDomain
    collarExt := fun k => (setup.itemR k).collarExt
    collarDomain_open := fun _ => isOpen_close2CollarDomain
    collarDomain_contains := fun _ p => outerCollarAnnulus_mem_close2CollarDomain p
    collarExt_smooth := fun k => (setup.itemR k).collarExt_smooth
    collarExt_regular := fun k z hz => (setup.itemR k).collarExt_regular z hz
    collarExt_eq := fun k p => (setup.itemR k).collarExt_eq p
    inner_match := fun k p hp => by
      rw [hS_fram_eq, hWd_band k (preparedInnerHandle p hp) (by
        change (7 / 16 : ℝ) ≤ ‖(2 : ℝ) • (p.1.1 : Euc 2)‖
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hp' : (1 / 4 : ℝ) ≤ ‖(p.1.1 : Euc 2)‖ := p.2; linarith)]
      rw [hS_col_eq, ← (setup.itemR k).collarExt_eq p]
      congr 1; apply euc4_ext <;> simp [preparedInnerHandle, handleToEuc4, euc2ProdToEuc4, smul_smul]
    central_core_clear := fun k x hx hmem => by
      obtain ⟨p, hp, hEq⟩ := hmem
      rw [hS_col_eq, ← (setup.itemR k).collarExt_eq p] at hEq
      have hsm := (hCore_eq_collar k x _ (outerCollarAnnulus_mem_close2CollarDomain p) hEq.symm).2
      rw [euc4ToEuc2Prod_handleToEuc4] at hsm
      have hn := congrArg norm hsm
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hn
      have hp' : (1 / 2 : ℝ) ≤ ‖(p.1.1 : Euc 2)‖ := hp; linarith
    foreign_core_clear := fun k l hkl => by
      rw [Set.disjoint_left]; rintro _ ⟨x, rfl⟩ ⟨p, hp⟩
      rw [hS_col_eq l, ← (setup.itemR l).collarExt_eq p, (setup.itemR l).collarExt_def,
          hS_core_eq, hWd_core k x] at hp
      exact Set.disjoint_left.mp (setup.hFor_disj l k hkl)
        ⟨_, setup.htw_safe_for l (Metric.thickening_mono (setup.hr_e_le_tw l) parabLensBdry4D
          (close2CollarEmbed_mem_thickening (setup.itemR l).hr_e_pos (setup.itemR l).hr_e_le
            (outerCollarAnnulus_mem_close2CollarDomain p))), rfl⟩
        ⟨_, parabLensInt2D_subset_parabLens2D
          (swarmW04G_coreParam_mem_intLens (setup.itemR k).hr_e_pos (setup.itemR k).hr_e_le
            (norm_le_one_of_closedD2 x)), hp.symm⟩
    bandStart := fun _ => 7 / 16
    bandStart_pos := fun _ => by norm_num
    bandStart_lt_half := fun _ => by norm_num
    band_regular_injective := fun k p q hp hq hne0 hEq => by
      rw [hS_fram_eq, hS_fram_eq] at hEq
      rcases hp with hp0 | hpb <;> rcases hq with hq0 | hqb
      · exfalso; exact hne0.elim (fun h => h hp0) (fun h => h hq0)
      · rw [hWd_band k q hqb] at hEq
        have hp_core : (Wd k).framing p = (Wd k).core p.1 :=
          congrArg (Wd k).framing (Prod.ext rfl (Subtype.ext hp0))
        rw [hp_core] at hEq
        obtain ⟨hv0, hsm⟩ := hCore_eq_collar k p.1 _ (hband_dom_of q hqb) hEq
        rw [euc4ToEuc2Prod_euc2ProdToEuc4] at hv0 hsm
        exact Prod.ext (Subtype.ext (smul_right_injective (Euc 2) (by norm_num : (1 / 2 : ℝ) ≠ 0) hsm))
          (Subtype.ext (hp0.trans hv0.symm))
      · rw [hWd_band k p hpb] at hEq
        have hq_core : (Wd k).framing q = (Wd k).core q.1 :=
          congrArg (Wd k).framing (Prod.ext rfl (Subtype.ext hq0))
        rw [hq_core] at hEq
        obtain ⟨hv0, hsm⟩ := hCore_eq_collar k q.1 _ (hband_dom_of p hpb) hEq.symm
        rw [euc4ToEuc2Prod_euc2ProdToEuc4] at hv0 hsm
        exact Prod.ext (Subtype.ext (smul_right_injective (Euc 2) (by norm_num : (1 / 2 : ℝ) ≠ 0) hsm).symm)
          (Subtype.ext (hv0.trans hq0.symm))
      · rw [hWd_band k p hpb, hWd_band k q hqb] at hEq
        have hinj := (setup.itemR k).collarExt_injOn (hband_dom_of p hpb) (hband_dom_of q hqb) hEq
        have h1 := congrArg (fun z : Euc4 => (euc4ToEuc2Prod z).1) hinj
        have h2 := congrArg (fun z : Euc4 => (euc4ToEuc2Prod z).2) hinj
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h1 h2
        exact Prod.ext (Subtype.ext (smul_right_injective (Euc 2) (by norm_num : (1 / 2 : ℝ) ≠ 0) h1))
          (Subtype.ext h2)
    band_own_clear := fun k p hpb hp1 ⟨q, hq, hEq⟩ => by
      rw [hS_fram_eq, hWd_band k p hpb, hS_col_eq, ← (setup.itemR k).collarExt_eq q] at hEq
      have hinj := (setup.itemR k).collarExt_injOn (outerCollarAnnulus_mem_close2CollarDomain q)
        (hband_dom_of p hpb) hEq
      have h1 := congrArg (fun z : Euc4 => norm (euc4ToEuc2Prod z).1) hinj
      rw [euc4ToEuc2Prod_handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4,
          norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1
      have hq' : (1 / 2 : ℝ) ≤ ‖(q.1.1 : Euc 2)‖ := hq; linarith
    band_foreign_clear := fun k l hkl p hpb hmem => by
      rw [hS_fram_eq, hWd_band k p hpb] at hmem
      exact Set.disjoint_left.mp (F.N_pw hkl)
        (interior_subset ((setup.itemR k).collarExt_sub_N ⟨_, hband_dom_of p hpb, rfl⟩))
        (hcol_sub_N l hmem)
    whitney_transverse := fun k l x y hne => by
      by_cases hEq_core : (S.whitney k).core x = (S.whitney l).core y
      · have hEq_Ψ : C.Ψ k (swarmW04LensLift (swarmW04GCoreParam (setup.itemR k).r_e x.1)) =
            C.Ψ l (swarmW04LensLift (swarmW04GCoreParam (setup.itemR l).r_e y.1)) := by
          rwa [hS_core_eq, hS_core_eq, hWd_core k x, hWd_core l y] at hEq_core
        have hne_p : (k, swarmW04GCoreParam (setup.itemR k).r_e x.1) ≠
            (l, swarmW04GCoreParam (setup.itemR l).r_e y.1) := fun h => hne (by
          obtain ⟨rfl, hp⟩ := Prod.mk.inj h
          exact Prod.ext rfl (Subtype.ext (swarmW04G_injective_coreParam
            (setup.itemR k).hr_e_pos (setup.itemR k).hr_e_le hp)))
        have hx_int := swarmW04G_coreParam_mem_intLens (setup.itemR k).hr_e_pos
          (setup.itemR k).hr_e_le (norm_le_one_of_closedD2 x)
        have hy_int := swarmW04G_coreParam_mem_intLens (setup.itemR l).hr_e_pos
          (setup.itemR l).hr_e_le (norm_le_one_of_closedD2 y)
        have hsign1 := swarmW04H2_tr_transport P.orient (C.hrW_pos k)
          (setup.itemR k).hr_e_pos (setup.itemR k).hr_e_le (C.contMDiffOn_Ψ k)
          (norm_le_one_of_closedD2 x) hEq_Ψ (C.cross_transverse k l _ hx_int _ hy_int hne_p)
        have htr1 : IsManifoldTransverseAt 4
            (fun p => C.Ψ l (swarmW04LensLift p))
            (fun v => C.Ψ k (swarmW04LensLift (swarmW04GCoreParam (setup.itemR k).r_e v)))
            (swarmW04GCoreParam (setup.itemR l).r_e y.1) x.1 := by
          refine (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
            (α := fun p => C.Ψ l (swarmW04LensLift p))
            (β := fun v => C.Ψ k (swarmW04LensLift (swarmW04GCoreParam (setup.itemR k).r_e v)))
            hEq_Ψ.symm).mp ?_
          rw [manifoldTransverseSign4D_swap P.orient
            (α := fun v => C.Ψ k (swarmW04LensLift (swarmW04GCoreParam (setup.itemR k).r_e v)))
            (β := fun p => C.Ψ l (swarmW04LensLift p)) hEq_Ψ]
          exact hsign1
        have hsign2 := swarmW04H2_tr_transport P.orient (C.hrW_pos l)
          (setup.itemR l).hr_e_pos (setup.itemR l).hr_e_le (C.contMDiffOn_Ψ l)
          (norm_le_one_of_closedD2 y) hEq_Ψ.symm htr1
        have hsign3 : manifoldTransverseSign4D P.orient
            (fun v => C.Ψ k (swarmW04LensLift (swarmW04GCoreParam (setup.itemR k).r_e v)))
            (fun v => C.Ψ l (swarmW04LensLift (swarmW04GCoreParam (setup.itemR l).r_e v)))
            x.1 y.1 ≠ 0 := by
          rw [← manifoldTransverseSign4D_swap P.orient
            (α := fun v => C.Ψ k (swarmW04LensLift (swarmW04GCoreParam (setup.itemR k).r_e v)))
            (β := fun v => C.Ψ l (swarmW04LensLift (swarmW04GCoreParam (setup.itemR l).r_e v))) hEq_Ψ]
          exact hsign2
        have hopen_of : ∀ (a b : S.κ) (u v : ClosedD2), a ≠ b →
            (Wd a).core u = (Wd b).core v → (u : Euc 2) ∈ OpenD2 := by
          intro a b u v hab huv; by_contra hnot
          have huge : (7 / 16 : ℝ) ≤ ‖(u : Euc 2)‖ := by
            have : 1 ≤ ‖(u : Euc 2)‖ := by
              by_contra hlt; push Not at hlt; exact hnot (mem_ball_zero_iff.mpr hlt)
            linarith
          have hucol : (Wd a).core u =
              (setup.itemR a).collarExt (euc2ProdToEuc4 ((1 / 2 : ℝ) • u.1, 0)) :=
            hWd_band a (u, ⟨0, mem_closedBall_self zero_le_one⟩) huge
          rw [hucol, (setup.itemR a).collarExt_def, hWd_core b v] at huv
          exact Set.disjoint_left.mp (setup.hFor_disj a b (Ne.symm hab))
            ⟨_, setup.htw_safe_for a (Metric.thickening_mono (setup.hr_e_le_tw a) parabLensBdry4D
              (close2CollarEmbed_mem_thickening (setup.itemR a).hr_e_pos (setup.itemR a).hr_e_le
                (hband_dom_of (u, ⟨0, mem_closedBall_self zero_le_one⟩) huge))), rfl⟩
            ⟨_, parabLensInt2D_subset_parabLens2D (swarmW04G_coreParam_mem_intLens
              (setup.itemR b).hr_e_pos (setup.itemR b).hr_e_le (norm_le_one_of_closedD2 v)),
              huv.symm⟩
        have hxy_open : (x : Euc 2) ∈ OpenD2 ∧ (y : Euc 2) ∈ OpenD2 := by
          by_cases hkl : k = l
          · subst hkl; exact hdo k x y (fun h => hne (Prod.ext rfl h)) hEq_core
          · exact ⟨hopen_of k l x y hkl hEq_core, hopen_of l k y x (Ne.symm hkl) hEq_core.symm⟩
        have hgk : discCoreMap4D (S.whitney k) =ᶠ[𝓝 x.1]
            (fun v => C.Ψ k (swarmW04LensLift (swarmW04GCoreParam (setup.itemR k).r_e v))) := by
          filter_upwards [Metric.isOpen_ball.mem_nhds hxy_open.1] with v hv
          rw [discCoreMap4D_eq_core (S.whitney k) ⟨v, Metric.ball_subset_closedBall hv⟩,
              hS_core_eq, hWd_core k]
        have hgl : discCoreMap4D (S.whitney l) =ᶠ[𝓝 y.1]
            (fun v => C.Ψ l (swarmW04LensLift (swarmW04GCoreParam (setup.itemR l).r_e v))) := by
          filter_upwards [Metric.isOpen_ball.mem_nhds hxy_open.2] with v hv
          rw [discCoreMap4D_eq_core (S.whitney l) ⟨v, Metric.ball_subset_closedBall hv⟩,
              hS_core_eq, hWd_core l]
        have htr3 := (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
          (α := fun v => C.Ψ k (swarmW04LensLift (swarmW04GCoreParam (setup.itemR k).r_e v)))
          (β := fun v => C.Ψ l (swarmW04LensLift (swarmW04GCoreParam (setup.itemR l).r_e v)))
          hEq_Ψ).mp hsign3
        intro hhit
        have hf1 : chartAt Euc4 (discCoreMap4D (S.whitney k) x.1) ∘ discCoreMap4D (S.whitney k) =ᶠ[𝓝 x.1]
            chartAt Euc4 (C.Ψ k (swarmW04LensLift (swarmW04GCoreParam (setup.itemR k).r_e x.1))) ∘
              (fun v => C.Ψ k (swarmW04LensLift (swarmW04GCoreParam (setup.itemR k).r_e v))) := by
          rw [hgk.eq_of_nhds]; exact hgk.fun_comp _
        have hf2 : chartAt Euc4 (discCoreMap4D (S.whitney k) x.1) ∘ discCoreMap4D (S.whitney l) =ᶠ[𝓝 y.1]
            chartAt Euc4 (C.Ψ k (swarmW04LensLift (swarmW04GCoreParam (setup.itemR k).r_e x.1))) ∘
              (fun v => C.Ψ l (swarmW04LensLift (swarmW04GCoreParam (setup.itemR l).r_e v))) := by
          rw [hgk.eq_of_nhds]; exact hgl.fun_comp _
        simpa [IsManifoldTransverseAt, hf1.fderiv_eq, hf2.fderiv_eq] using htr3 hEq_Ψ
      · intro hhit; exfalso
        rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core] at hhit; exact hEq_core hhit
    whitney_no_triple := fun k l m x y z hkl hkm hlm hxy => by
      have hinj_pair : ∀ {a b : S.κ} {u v : ClosedD2}, (a, u) ≠ (b, v) →
          (a, swarmW04GCoreParam (setup.itemR a).r_e u.1) ≠
            (b, swarmW04GCoreParam (setup.itemR b).r_e v.1) := fun hne h => hne (by
        obtain ⟨hab, hp⟩ := Prod.mk.inj h; rcases hab with rfl
        exact Prod.ext rfl (Subtype.ext (swarmW04G_injective_coreParam
          (setup.itemR _).hr_e_pos (setup.itemR _).hr_e_le hp)))
      rw [hS_core_eq, hS_core_eq, hWd_core k x, hWd_core l y] at hxy
      rw [hS_core_eq, hS_core_eq, hWd_core k x, hWd_core m z]
      exact C.cross_no_triple k l m
        _ (swarmW04G_coreParam_mem_intLens (setup.itemR k).hr_e_pos (setup.itemR k).hr_e_le (norm_le_one_of_closedD2 x))
        _ (swarmW04G_coreParam_mem_intLens (setup.itemR l).hr_e_pos (setup.itemR l).hr_e_le (norm_le_one_of_closedD2 y))
        _ (swarmW04G_coreParam_mem_intLens (setup.itemR m).hr_e_pos (setup.itemR m).hr_e_le (norm_le_one_of_closedD2 z))
        (hinj_pair hkl) (hinj_pair hkm) (hinj_pair hlm) hxy
    cornerSide := fun _ => true
    pkg := pkg
    private_hit_room := hq_room
  }
  have hZcore_disj : Disjoint setup.Gfill.Z_core S3.pkg.bodyObstacle_v4 := by
    rw [Set.disjoint_left]; intro y hyZ hyObs
    rcases hyObs with (hStage | hCol) | hBody
    · rw [← hObs_eq] at hStage
      exact Set.disjoint_left.mp setup.Gfill.Z_core_avoid_O_big hyZ
        (by rw [setup.Gfill.O_big_def]; exact Or.inl hStage)
    · obtain ⟨k, hk⟩ := mem_iUnion.mp hCol
      exact Set.disjoint_left.mp setup.Gfill.Z_core_avoid_O_big hyZ (setup.hcol_sub_big k hk)
    · obtain ⟨k, hk⟩ := mem_iUnion.mp hBody
      have hk4 : y ∈ (setup.itemC k).cornerChart.chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4 := by
        rw [← hCC_chart k]
        exact Set.image_mono hball2_cl4
          (hk.elim (fun h => (L k).body_in_ball2 h) (fun h => (L k).puncture_in_ball2 h))
      exact Set.disjoint_left.mp (setup.hcorner_avoid_Zcore k) hk4 hyZ
  have hZfine_disj : Disjoint setup.Z_fine S3.pkg.bodyObstacle_v4 := by
    rw [Set.disjoint_left]; intro y hyZ hyObs
    rcases hyObs with (hStage | hCol) | hBody
    · rw [← hObs_eq] at hStage
      exact Set.disjoint_left.mp setup.Z_fine_avoid_O_big hyZ
        (by rw [setup.Gfill.O_big_def]; exact Or.inl hStage)
    · obtain ⟨k, hk⟩ := mem_iUnion.mp hCol
      exact Set.disjoint_left.mp setup.Z_fine_avoid_O_big hyZ (setup.hcol_sub_big k hk)
    · obtain ⟨k, hk⟩ := mem_iUnion.mp hBody
      have hk4 : y ∈ (setup.itemC k).cornerChart.chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4 := by
        rw [← hCC_chart k]
        exact Set.image_mono hball2_cl4
          (hk.elim (fun h => (L k).body_in_ball2 h) (fun h => (L k).puncture_in_ball2 h))
      exact Set.disjoint_left.mp (setup.hcorner_avoid_Zfine k) hk4 hyZ
  have hmerA_rng : ∀ k : S3.S.κ,
      Set.range (S3.pkg.lift k).meridianA.framing =
        (CC.chart k).chart.scaledEmbed '' Set.range swarmModelMeridianA.framing := fun k => by
    ext y; constructor
    · rintro ⟨p, rfl⟩; exact ⟨_, ⟨p, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨p, rfl⟩, rfl⟩; exact ⟨p, rfl⟩
  have hmerB_rng : ∀ k : S3.S.κ,
      Set.range (S3.pkg.lift k).meridianB.framing =
        (CC.chart k).chart.scaledEmbed '' Set.range swarmModelMeridianB.framing := fun k => by
    ext y; constructor
    · rintro ⟨p, rfl⟩; exact ⟨_, ⟨p, rfl⟩, (pkg.rawMeridianB_framing_eq_model k p).symm⟩
    · rintro ⟨_, ⟨p, rfl⟩, rfl⟩; exact ⟨p, pkg.rawMeridianB_framing_eq_model k p⟩
  let B : SwarmW12PreparedStage3Bundle η_fill P A := {
    setup := setup
    S3 := S3
    eκ := Equiv.refl _
    hcoreF := R.core_eq
    hcoreMapF := R.coreMap_eq
    hG_eq := R.G_eq
    hpair_fst := fun _ => rfl
    hpair_snd := fun _ => rfl
    houterCollar_eq := fun _ => rfl
    hchart_eq := hCC_chart
    hZcore_disj_bodyObs := hZcore_disj
    hZfine_disj_bodyObs := hZfine_disj
    hmerA_raw_disj_collar := fun k l => by
      rw [hmerA_rng k]
      exact hmod_disj_col k l _ (swarmModelMeridianA_framing_subset_ball2.trans hball2_cl4)
        (setup.hcollar_disj_merA k)
    hmerB_raw_disj_collar := fun k l => by
      rw [hmerB_rng k]
      exact hmod_disj_col k l _ (swarmModelMeridianB_framing_subset_ball2.trans hball2_cl4)
        (setup.hcollar_disj_merB k)
    hmerA_raw_disj_whitney := fun k l => by
      rw [hmerA_rng k, hCC_chart k]
      by_cases hkl : k = l
      · subst hkl; rw [Set.disjoint_left]; rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩ ⟨x, hx⟩
        have hQ := (hOwn_corner_pullback k x _
          (hball2_cl4 (swarmModelMeridianA_framing_subset_ball2 ⟨p, rfl⟩)) hx).2
        linarith [(swarmModelMeridianA_framing_pos p).2, hQ.2.2.2]
      · exact (hFor_corner_disj k l hkl).mono_left
          (Set.image_mono (swarmModelMeridianA_framing_subset_ball2.trans hball2_cl4))
    hmerB_raw_disj_whitney := fun k l => by
      rw [hmerB_rng k, hCC_chart k]
      by_cases hkl : k = l
      · subst hkl; rw [Set.disjoint_left]; rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩ ⟨x, hx⟩
        have hQ := (hOwn_corner_pullback k x _
          (hball2_cl4 (swarmModelMeridianB_framing_subset_ball2 ⟨p, rfl⟩)) hx).2
        linarith [(swarmModelMeridianB_framing_pos p).2, hQ.2.1]
      · exact (hFor_corner_disj k l hkl).mono_left
          (Set.image_mono (swarmModelMeridianB_framing_subset_ball2.trans hball2_cl4))
    hF_small := R.A_final.F_small
    hF_lf := R.A_final.FG_lf.subset fun _ => Set.subset_union_left
    hF_bij := R.A_final.F_bij
    hG_bij := R.A_final.G_bij
  }
  exact ⟨{
    B := B
    hQNF_own_sub := fun k x z hz4 hx =>
      (hOwn_corner_pullback k x z hz4 (by simpa [B, S3, pkg, hCC_chart k] using hx)).2
    hQNF_own_surj := fun k z hz hnot => by
      obtain ⟨x, hx0, hx7, hxeq, hxuniq⟩ := hQNF_surj_aux k z hz hnot
      exact ⟨x, hx0, hx7, by simpa [B, S3, pkg, hCC_chart k] using hxeq, fun y hy =>
        hxuniq y (by simpa [B, S3, pkg, hCC_chart k] using hy)⟩
    hQNF_foreign := fun k l hkl => by
      simpa [B, S3, pkg, hCC_chart k] using hFor_corner_disj k l hkl
    hWd_band := fun k p hp => hWd_band k p hp
    hCol_disj_of_not_thick := fun k S_mod hS4 hnot =>
      hCol_disj_not_th k S_mod hS4 hnot
    hCol_all_disj_of_not_thick := fun k l S_mod hS4 hnot =>
      hmod_disj_col k l S_mod hS4 (hCol_disj_not_th k S_mod hS4 hnot)
    hBand_all_disj_of_not_thick := fun k l S_mod hS4 hnot => by
      rw [Set.disjoint_left]
      rintro _ hyS ⟨p, hp, rfl⟩
      rw [hS_fram_eq l p] at hyS
      have hband_mem : (Wd l).framing p ∈ (setup.itemR l).collarExt '' close2CollarDomain := by
        rw [hWd_band l p hp]; exact ⟨_, hband_dom_of p hp, rfl⟩
      by_cases hkl : k = l
      · subst hkl
        exact Set.disjoint_left.mp (hCol_disj_not_th k S_mod hS4 hnot) hband_mem hyS
      · have hyNk : (Wd l).framing p ∈ F.N k :=
          ((setup.itemC k).corner_imgBall_sub_N.trans interior_subset)
            ((setup.itemC k).cornerChart.chart.scaledEmbed_subset_imgBall
              (setup.itemC k).cornerChart.scale_four.le (Set.image_mono hS4 hyS))
        have hyNl : (Wd l).framing p ∈ F.N l :=
          ((setup.itemR l).collarExt_sub_N.trans interior_subset) hband_mem
        exact Set.disjoint_left.mp (F.N_pw hkl) hyNk hyNl
  }⟩

end Stage3BundleWithQNF

#print axioms swarmW09CSymChart_ball2_subset
#print axioms swarmW09C_ball_7_8_disj_cliffordTubNhd
#print axioms swarmW09C_ball_7_8_disj_meridianA
#print axioms swarmW09C_ball_7_8_disj_meridianB
#print axioms swarmW09C_symCore_not_mem_thickening
#print axioms swarmW09C_exists_symModel_not_mem_thickening
#print axioms swarmW09C_transverse_of_openQNF
#print axioms swarmW09C_exists_stage3BundleWithQNF

end Poincare4DModern.Core
