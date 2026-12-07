import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney14_FastAccept_00B2_FineStage3Bundle4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney13_04HToFinalSeal_Part1D_ManifoldRibbonPushoff4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney12_ThinFToSeal_Pushoffs4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney12_ThinFToSeal_SphereReparam4D

/-!
# SwarmWhitney14 FastAccept 01A: Symmetric Shield Geometry, Flat Symmetric Meridians,
# `CF`-to-`SphereSegLoop` Bridge, & Universal Generic Sphere Push-Offs

Provides the clean geometric and Sard-transversality building blocks for `01B`–`03`:
1. **Section 1 — Shield Containment & `14×` Separation**:
   - `symModel ε η` (`ε ≤ 1/4, η ≤ 1/64`), `symFlatMeridian{A,B} η_M` (`η_M ≤ 1/4`),
     `K_rib_{A,B}`, and `ribHom_{A,B}` all lie inside `swarmW14SymShieldSet`.
   - Every point of `(B.S3.pkg.CC.chart k).chart.scaledEmbed '' Metric.closedBall 0 2`
     (containing `body k`, `puncture k`, `meridianA k`, `meridianB k`) is strictly disjoint from
     `(B.slipChart k).chart.scaledEmbed '' swarmW14SymShieldSet` via `B.hcor_in_slip_small` (`1/14`).
   - Every subset of `swarmW14SymShieldSet` avoiding `PlaneA ∪ PlaneB` avoids `B.S3.pkg.bodyObstacle_v4`.
   - Every subset of `Metric.closedBall 0 4 ∩ {z | z 0 < 0 ∨ z 2 < 0}` avoids `⋃ l, range W_l.core`.
2. **Section 2 — Flat Symmetric Meridians on `B.slipChart k` (`η_M = 1/16`)**:
   - Builds `swarmW14SymMerBDisc` and `swarmW14SymMerADisc` with `bij_fderiv`, injectivity,
     unique transverse sheet hits on `S.F' (firstDisc/secondDisc k)` strictly outside
     `swarmW07SheetDP` and all strip boxes `swarmW04HStripDiffeo`, and full clearances from
     `W_l`, `outerCollar l`, `C_cor l '' closedBall 0 2`, and foreign `C_slip l`.
   - Also proves corner raw meridian hits `y_corA, y_corB` avoid all strip boxes via
     `B.B0.hδ_s_lt_merA_cor` / `B.B0.hδ_s_lt_merB_cor`.
3. **Section 3 — Exact Pointwise Equality `swarmW11PuncSpherePath = swarmW10StereoAtInv` Segment**:
   - Proves `B.B0.B11.CF`'s boundary loops equal `swarmW10SphereSegLoop` pointwise, plugging
     `B.B0.B11.CF` directly into `swarmW12_upgrade_core_filling_via_reparam` with zero radius loss.
4. **Section 4 — Universal Generic Sphere Push-Offs & Small Combinatorial Utilities**:
   - `swarmW14_exists_generic_sphere_pushoff` via `measure_zero_bad_normal_shift_local` and
     `measure_zero_bad_normal_shift_points_local`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-! ## Section 1: Symmetric Shield Containment & `14×` Model Disjointness -/

section SymShieldGeometry

lemma swarmW14_symModel_mem_shield {ε η : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 64) (q : SphereS2) (w : ClosedD2) :
    symModel ε η (q.1, w.1) ∈ swarmW14SymShieldSet := by
  have hw := mem_closedBall_zero_iff.mp w.2
  have hw0 : |w.1 0| ≤ 1 := (PiLp.norm_apply_le w.1 (0 : Fin 2)).trans hw
  have hw1 : |w.1 1| ≤ 1 := (PiLp.norm_apply_le w.1 (1 : Fin 2)).trans hw
  have hsq := sphereS2_coord_sq_sum q
  have hq0_abs : |q.1 0| ≤ 1 := abs_le_of_sq_le zero_le_one (by nlinarith [sq_nonneg (q.1 1), sq_nonneg (q.1 2)])
  have hq1_abs : |q.1 1| ≤ 1 := abs_le_of_sq_le zero_le_one (by nlinarith [sq_nonneg (q.1 0), sq_nonneg (q.1 2)])
  have hq2_abs : |q.1 2| ≤ 1 := abs_le_of_sq_le zero_le_one (by nlinarith [sq_nonneg (q.1 0), sq_nonneg (q.1 1)])
  have hbn1 := symBn_bounds (q.1 1)
  have hbn2 := symBn_bounds (q.1 2)
  have hN1_le : ∀ j : Fin 4, |symN1 q.1 j| ≤ 2 := fun j => by
    have hsum_abs : |1 - symBn (q.1 2) - symBn (q.1 1)| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    fin_cases j
    · change |(1 - symBn (q.1 2) - symBn (q.1 1)) * q.1 0| ≤ 2
      rw [abs_mul]; nlinarith [abs_nonneg (1 - symBn (q.1 2) - symBn (q.1 1)), abs_nonneg (q.1 0)]
    · change |(1 - symBn (q.1 2) - symBn (q.1 1)) * q.1 2 + symBn (q.1 2) * symSign (q.1 2)| ≤ 2
      calc _ ≤ |(1 - symBn (q.1 2) - symBn (q.1 1)) * q.1 2| + |symBn (q.1 2) * symSign (q.1 2)| := abs_add_le _ _
        _ = |1 - symBn (q.1 2) - symBn (q.1 1)| * |q.1 2| + symBn (q.1 2) := by
            rw [abs_mul, abs_mul, abs_of_nonneg hbn2.1, abs_symSign, mul_one]
        _ ≤ 1 * 1 + 1 := by nlinarith [abs_nonneg (1 - symBn (q.1 2) - symBn (q.1 1)), abs_nonneg (q.1 2)]
        _ = 2 := by ring
    · change |(1 - symBn (q.1 2) - symBn (q.1 1)) * q.1 0| ≤ 2
      rw [abs_mul]; nlinarith [abs_nonneg (1 - symBn (q.1 2) - symBn (q.1 1)), abs_nonneg (q.1 0)]
    · change |(1 - symBn (q.1 2) - symBn (q.1 1)) * q.1 1 + symBn (q.1 1) * symSign (q.1 1)| ≤ 2
      calc _ ≤ |(1 - symBn (q.1 2) - symBn (q.1 1)) * q.1 1| + |symBn (q.1 1) * symSign (q.1 1)| := abs_add_le _ _
        _ = |1 - symBn (q.1 2) - symBn (q.1 1)| * |q.1 1| + symBn (q.1 1) := by
            rw [abs_mul, abs_mul, abs_of_nonneg hbn1.1, abs_symSign, mul_one]
        _ ≤ 1 * 1 + 1 := by nlinarith [abs_nonneg (1 - symBn (q.1 2) - symBn (q.1 1)), abs_nonneg (q.1 1)]
        _ = 2 := by ring
  have hN2_le : ∀ j : Fin 4, |symN2 q.1 j| ≤ 1 := fun j => by
    fin_cases j
    · change |1 - symBn (q.1 1)| ≤ 1; rw [abs_le]; constructor <;> linarith
    · change |(0 : ℝ)| ≤ 1; norm_num
    · change |-(1 - symBn (q.1 2))| ≤ 1; rw [abs_neg, abs_le]; constructor <;> linarith
    · change |(0 : ℝ)| ≤ 1; norm_num
  have hdiff : ∀ j : Fin 4, |symModel ε η (q.1, w.1) j - symCore ε q.1 j| ≤ 3 / 64 := fun j => by
    have heq : symModel ε η (q.1, w.1) j - symCore ε q.1 j =
        (η * w.1 0) * symN2 q.1 j + (η * w.1 1) * symN1 q.1 j := by
      simp [symModel]; ring
    rw [heq]
    calc _ ≤ |(η * w.1 0) * symN2 q.1 j| + |(η * w.1 1) * symN1 q.1 j| := abs_add_le _ _
      _ = η * |w.1 0| * |symN2 q.1 j| + η * |w.1 1| * |symN1 q.1 j| := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hη0]
      _ ≤ (1 / 64) * 1 * 1 + (1 / 64) * 1 * 2 := by
          have h1 : η * |w.1 0| ≤ 1 / 64 := by nlinarith [abs_nonneg (w.1 0)]
          have h2 : η * |w.1 1| ≤ 1 / 64 := by nlinarith [abs_nonneg (w.1 1)]
          nlinarith [abs_nonneg (symN2 q.1 j), abs_nonneg (symN1 q.1 j), hN2_le j, hN1_le j]
      _ = 3 / 64 := by ring
  have hball2 : symModel ε η (q.1, w.1) ∈ Metric.closedBall (0 : Euc4) 2 :=
    Metric.ball_subset_closedBall (symModel_norm_lt_two_of_le hε0 hε1 hη0 hη1 q (by linarith : ‖w.1‖ ≤ 2))
  refine ⟨hball2, ?_⟩
  by_cases h2 : 13 / 16 ≤ |q.1 2|
  · left
    have hc0 : symCore ε q.1 0 = -1 := by
      change (1 - symB1 (q.1 2)) * q.1 0 - symB1 (q.1 2) = -1
      rw [symB1_eq_one h2]; ring
    have := (abs_le.mp (hdiff 0)).2; linarith
  · push Not at h2
    by_cases h1 : 13 / 16 ≤ |q.1 1|
    · right; left
      have hc2 : symCore ε q.1 2 = -1 := by
        change (1 - symB1 (q.1 1)) * q.1 0 - symB1 (q.1 1) = -1
        rw [symB1_eq_one h1]; ring
      have := (abs_le.mp (hdiff 2)).2; linarith
    · push Not at h1
      right; right
      have hb2_z : symB2 (q.1 2) = 0 := symB2_eq_zero h2.le
      have hb2_y : symB2 (q.1 1) = 0 := symB2_eq_zero h1.le
      have hc1 : symCore ε q.1 1 = q.1 2 := by
        change (1 - symB2 (q.1 2)) * q.1 2 + ε * (symB2 (q.1 2) * symSign (q.1 2)) = q.1 2
        rw [hb2_z]; ring
      have hc3 : symCore ε q.1 3 = q.1 1 := by
        change (1 - symB2 (q.1 1)) * q.1 1 + ε * (symB2 (q.1 1) * symSign (q.1 1)) = q.1 1
        rw [hb2_y]; ring
      have hr1_core : 87 / 256 ≤ symCore ε q.1 0 ^ 2 + symCore ε q.1 1 ^ 2 := by
        rw [hc1]
        by_cases h2s : |q.1 2| ≤ 3 / 4
        · have hc0 : symCore ε q.1 0 = q.1 0 := by
            change (1 - symB1 (q.1 2)) * q.1 0 - symB1 (q.1 2) = q.1 0
            rw [symB1_eq_zero h2s]; ring
          rw [hc0]
          have h1sq : q.1 1 ^ 2 < (13 / 16 : ℝ) ^ 2 := by
            rw [← sq_abs (q.1 1)]; nlinarith [abs_nonneg (q.1 1)]
          linarith
        · push Not at h2s
          have h2sq : (3 / 4 : ℝ) ^ 2 < q.1 2 ^ 2 := by
            rw [← sq_abs (q.1 2)]; nlinarith only [h2s]
          nlinarith only [h2sq, sq_nonneg (symCore ε q.1 0)]
      have hr2_core : 87 / 256 ≤ symCore ε q.1 2 ^ 2 + symCore ε q.1 3 ^ 2 := by
        rw [hc3]
        by_cases h1s : |q.1 1| ≤ 3 / 4
        · have hc2 : symCore ε q.1 2 = q.1 0 := by
            change (1 - symB1 (q.1 1)) * q.1 0 - symB1 (q.1 1) = q.1 0
            rw [symB1_eq_zero h1s]; ring
          rw [hc2]
          have h2sq : q.1 2 ^ 2 < (13 / 16 : ℝ) ^ 2 := by
            rw [← sq_abs (q.1 2)]; nlinarith only [h2, abs_nonneg (q.1 2)]
          linarith only [hsq, h2sq]
        · push Not at h1s
          have h1sq : (3 / 4 : ℝ) ^ 2 < q.1 1 ^ 2 := by
            rw [← sq_abs (q.1 1)]; nlinarith only [h1s]
          nlinarith only [h1sq, sq_nonneg (symCore ε q.1 2)]
      have htri : ∀ a b a' b' : ℝ, 87 / 256 ≤ a ^ 2 + b ^ 2 →
          |a' - a| ≤ 3 / 64 → |b' - b| ≤ 3 / 64 → (1 / 16 : ℝ) ≤ a' ^ 2 + b' ^ 2 := fun a b a' b' hge ha hb => by
        have hda : (a' - a) ^ 2 ≤ (3 / 64 : ℝ) ^ 2 := sq_le_sq_of_abs_le ha
        have hdb : (b' - b) ^ 2 ≤ (3 / 64 : ℝ) ^ 2 := sq_le_sq_of_abs_le hb
        have hid1 : 2 * a' ^ 2 + 2 * (a' - a) ^ 2 - a ^ 2 = (2 * a' - a) ^ 2 := by ring
        have hid2 : 2 * b' ^ 2 + 2 * (b' - b) ^ 2 - b ^ 2 = (2 * b' - b) ^ 2 := by ring
        have h1 : a ^ 2 ≤ 2 * a' ^ 2 + 2 * (a' - a) ^ 2 := by linarith only [hid1, sq_nonneg (2 * a' - a)]
        have h2 : b ^ 2 ≤ 2 * b' ^ 2 + 2 * (b' - b) ^ 2 := by linarith only [hid2, sq_nonneg (2 * b' - b)]
        linarith only [hge, hda, hdb, h1, h2]
      exact ⟨htri _ _ _ _ hr1_core (hdiff 0) (hdiff 1), htri _ _ _ _ hr2_core (hdiff 2) (hdiff 3)⟩

lemma swarmW14_symFlatMeridianB_mem_shield {η_M : ℝ} (hη0 : 0 < η_M) (hη1 : η_M ≤ 1 / 4)
    (p : StandardHandle) : symFlatMeridianB η_M p ∈ swarmW14SymShieldSet := by
  have hu := mem_closedBall_zero_iff.mp p.1.2
  have hv := mem_closedBall_zero_iff.mp p.2.2
  have hv0 : |p.2.1 0| ≤ 1 := (PiLp.norm_apply_le p.2.1 (0 : Fin 2)).trans hv
  have hv1 : |p.2.1 1| ≤ 1 := (PiLp.norm_apply_le p.2.1 (1 : Fin 2)).trans hv
  have hu0 : |p.1.1 0| ≤ 1 := (PiLp.norm_apply_le p.1.1 (0 : Fin 2)).trans hu
  have hu1 : |p.1.1 1| ≤ 1 := (PiLp.norm_apply_le p.1.1 (1 : Fin 2)).trans hu
  have hz0 : symFlatMeridianB η_M p 0 ≤ -3 / 4 := by
    change -1 + η_M * p.2.1 0 ≤ -3 / 4; nlinarith [(abs_le.mp hv0).2]
  have hball2 : symFlatMeridianB η_M p ∈ Metric.closedBall (0 : Euc4) 2 := by
    rw [mem_closedBall_zero_iff]
    have hnsq : ‖symFlatMeridianB η_M p‖ ^ 2 ≤ 4 := by
      unfold symFlatMeridianB; rw [norm_sq_toLp4]
      have s0 : (-1 + η_M * p.2.1 0) ^ 2 ≤ (5 / 4 : ℝ) ^ 2 :=
        sq_le_sq_of_abs_le (abs_le.mpr ⟨by nlinarith [(abs_le.mp hv0).1], by nlinarith [(abs_le.mp hv0).2]⟩)
      have s1 : (η_M * p.2.1 1) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 :=
        sq_le_sq_of_abs_le (by rw [abs_mul, abs_of_pos hη0]; nlinarith [abs_nonneg (p.2.1 1)])
      have s2 : ((1 / 8 : ℝ) * p.1.1 0) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 :=
        sq_le_sq_of_abs_le (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; nlinarith [abs_nonneg (p.1.1 0)])
      have s3 : ((1 / 8 : ℝ) * p.1.1 1) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 :=
        sq_le_sq_of_abs_le (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; nlinarith [abs_nonneg (p.1.1 1)])
      linarith
    nlinarith [norm_nonneg (symFlatMeridianB η_M p)]
  exact ⟨hball2, Or.inl (by linarith)⟩

lemma swarmW14_symFlatMeridianA_mem_shield {η_M : ℝ} (hη0 : 0 < η_M) (hη1 : η_M ≤ 1 / 4)
    (p : StandardHandle) : symFlatMeridianA η_M p ∈ swarmW14SymShieldSet := by
  have hu := mem_closedBall_zero_iff.mp p.1.2
  have hv := mem_closedBall_zero_iff.mp p.2.2
  have hv0 : |p.2.1 0| ≤ 1 := (PiLp.norm_apply_le p.2.1 (0 : Fin 2)).trans hv
  have hv1 : |p.2.1 1| ≤ 1 := (PiLp.norm_apply_le p.2.1 (1 : Fin 2)).trans hv
  have hu0 : |p.1.1 0| ≤ 1 := (PiLp.norm_apply_le p.1.1 (0 : Fin 2)).trans hu
  have hu1 : |p.1.1 1| ≤ 1 := (PiLp.norm_apply_le p.1.1 (1 : Fin 2)).trans hu
  have hz2 : symFlatMeridianA η_M p 2 ≤ -3 / 4 := by
    change -1 + η_M * p.2.1 0 ≤ -3 / 4; nlinarith [(abs_le.mp hv0).2]
  have hball2 : symFlatMeridianA η_M p ∈ Metric.closedBall (0 : Euc4) 2 := by
    rw [mem_closedBall_zero_iff]
    have hnsq : ‖symFlatMeridianA η_M p‖ ^ 2 ≤ 4 := by
      unfold symFlatMeridianA; rw [norm_sq_toLp4]
      have s0 : ((1 / 8 : ℝ) * p.1.1 0) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 :=
        sq_le_sq_of_abs_le (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; nlinarith [abs_nonneg (p.1.1 0)])
      have s1 : ((1 / 8 : ℝ) * p.1.1 1) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 :=
        sq_le_sq_of_abs_le (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; nlinarith [abs_nonneg (p.1.1 1)])
      have s2 : (-1 + η_M * p.2.1 0) ^ 2 ≤ (5 / 4 : ℝ) ^ 2 :=
        sq_le_sq_of_abs_le (abs_le.mpr ⟨by nlinarith [(abs_le.mp hv0).1], by nlinarith [(abs_le.mp hv0).2]⟩)
      have s3 : (η_M * p.2.1 1) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 :=
        sq_le_sq_of_abs_le (by rw [abs_mul, abs_of_pos hη0]; nlinarith [abs_nonneg (p.2.1 1)])
      linarith
    nlinarith [norm_nonneg (symFlatMeridianA η_M p)]
  exact ⟨hball2, Or.inr (Or.inl (by linarith))⟩

lemma swarmW14_corBall2_disj_symShield
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (B : SwarmW14FineStage3Bundle η_fill P A) (k l : B.S3.S.κ) :
    Disjoint ((B.S3.pkg.CC.chart k).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 2)
      ((B.slipChart l).chart.scaledEmbed '' swarmW14SymShieldSet) := by
  by_cases hkl : k = l
  · subst hkl
    rw [Set.disjoint_left]
    rintro _ ⟨z_c, hzc2, rfl⟩ ⟨z_s, hzs, hEq⟩
    rw [B.hcor_in_slip_small k z_c] at hEq
    have hzc_s4 : (1 / 14 : ℝ) • z_c ∈ Metric.closedBall (0 : Euc4) 4 := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith [mem_closedBall_zero_iff.mp hzc2, norm_nonneg z_c]
    have hzs4 : z_s ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.closedBall_subset_closedBall (by norm_num) hzs.1
    have hEqz : (1 / 14 : ℝ) • z_c = z_s :=
      (B.slipChart k).chart.scaledEmbed_injOn (B.slipChart k).scale_four.le hzc_s4 hzs4 hEq.symm
    have hns : ‖z_s‖ ≤ 1 / 7 := by
      rw [← hEqz, norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith [mem_closedBall_zero_iff.mp hzc2, norm_nonneg z_c]
    have h0 : |z_s 0| ≤ 1 / 7 := (PiLp.norm_apply_le z_s (0 : Fin 4)).trans hns
    have h2 : |z_s 2| ≤ 1 / 7 := (PiLp.norm_apply_le z_s (2 : Fin 4)).trans hns
    have hnsq : z_s 0 ^ 2 + z_s 1 ^ 2 + z_s 2 ^ 2 + z_s 3 ^ 2 ≤ (1 / 7 : ℝ) ^ 2 := by
      have h1 : ‖z_s‖ ^ 2 ≤ (1 / 7 : ℝ) ^ 2 := by nlinarith [norm_nonneg z_s]
      rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Real.norm_eq_abs, Real.norm_eq_abs,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, sq_abs, sq_abs] at h1
    rcases hzs.2 with hz0 | hz2 | ⟨hr1, _⟩
    · linarith [(abs_le.mp h0).1]
    · linarith [(abs_le.mp h2).1]
    · linarith [sq_nonneg (z_s 2), sq_nonneg (z_s 3)]
  · refine (B.hslip_pw hkl).mono ?_ ?_
    · rintro _ ⟨z, hz2, rfl⟩
      rw [B.hcor_in_slip_small k z]
      exact (B.slipChart k).chart.scaledEmbed_subset_imgBall (B.slipChart k).scale_four.le
        ⟨(1 / 14 : ℝ) • z, by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]
          linarith [mem_closedBall_zero_iff.mp hz2, norm_nonneg z], rfl⟩
    · exact (Set.image_mono (fun z hz => Metric.closedBall_subset_closedBall (by norm_num) hz.1)).trans
        ((B.slipChart l).chart.scaledEmbed_subset_imgBall (B.slipChart l).scale_four.le)

lemma swarmW14_symShield_disj_bodyObs
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (B : SwarmW14FineStage3Bundle η_fill P A) (k : B.S3.S.κ) {S : Set Euc4}
    (hS_sh : S ⊆ swarmW14SymShieldSet)
    (hS_pl : Disjoint S (PlaneA ∪ PlaneB)) :
    Disjoint ((B.slipChart k).chart.scaledEmbed '' S) B.S3.pkg.bodyObstacle_v4 := by
  rw [Set.disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ hobs
  rcases hobs with (hSt | hCol) | hBP
  · exact Set.disjoint_left.mp hS_pl hz
      (B.hslip_clean k z (Metric.closedBall_subset_closedBall (by norm_num) (hS_sh hz).1) hSt)
  · obtain ⟨l, hl⟩ := mem_iUnion.mp hCol
    exact Set.disjoint_left.mp (B.hslip_symShield_disj_col k l) ⟨z, hS_sh hz, rfl⟩
      (Set.image_subset_range _ _ hl)
  · obtain ⟨l, hl⟩ := mem_iUnion.mp hBP
    have h2 : (B.slipChart k).chart.scaledEmbed z ∈
        (B.S3.pkg.CC.chart l).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 2 :=
      Set.image_mono Metric.ball_subset_closedBall
        (hl.elim (fun h => (B.S3.pkg.lift l).body_in_ball2 h)
          (fun h => (B.S3.pkg.lift l).puncture_in_ball2 h))
    exact Set.disjoint_left.mp (swarmW14_corBall2_disj_symShield B l k) h2 ⟨z, hS_sh hz, rfl⟩

lemma swarmW14_symNeg_disj_whitney
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (B : SwarmW14FineStage3Bundle η_fill P A) (k : B.S3.S.κ) {S : Set Euc4}
    (hS4 : S ⊆ Metric.closedBall (0 : Euc4) 4)
    (hSneg : ∀ z ∈ S, z 0 < 0 ∨ z 2 < 0) :
    Disjoint ((B.slipChart k).chart.scaledEmbed '' S)
      (⋃ l : B.S3.S.κ, Set.range (B.S3.S.whitney l).core) := by
  rw [Set.disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ hW
  obtain ⟨l, hl⟩ := mem_iUnion.mp hW
  by_cases hlk : l = k
  · subst hlk
    have hmem : (B.slipChart l).chart.scaledEmbed z ∈
        Set.range (B.S3.S.whitney l).core ∩ (B.slipChart l).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4 :=
      ⟨hl, z, hS4 hz, rfl⟩
    obtain ⟨z', ⟨hzQ, hz'4⟩, hEq⟩ := B.hslip_own_W_ball4 l hmem
    have hz_eq : z' = z := (B.slipChart l).chart.scaledEmbed_injOn (B.slipChart l).scale_four.le hz'4 (hS4 hz) hEq
    subst hz_eq
    rcases hSneg z' hz with h0 | h2
    · linarith [hzQ.1]
    · linarith [hzQ.2.2.1]
  · exact Set.disjoint_left.mp (B.hslip_for_W_disj k l (Ne.symm hlk))
      ((B.slipChart k).chart.scaledEmbed_subset_imgBall (B.slipChart k).scale_four.le ⟨z, hS4 hz, rfl⟩) hl

end SymShieldGeometry

/-! ## Section 2: Flat Symmetric Meridians on `B.slipChart k` (`η_M = 1/16`) -/

section FlatSymMeridians

/-- Smooth global Euclidean extension of `symFlatMeridianB (1/16)` on `Euc4`. -/
def swarmW14SymFlatMeridianBExt (z : Euc4) : Euc4 :=
  WithLp.toLp 2 ![-1 + (1 / 16 : ℝ) * z 2, (1 / 16 : ℝ) * z 3, (1 / 8 : ℝ) * z 0, (1 / 8 : ℝ) * z 1]

/-- Smooth global Euclidean extension of `symFlatMeridianA (1/16)` on `Euc4`. -/
def swarmW14SymFlatMeridianAExt (z : Euc4) : Euc4 :=
  WithLp.toLp 2 ![(1 / 8 : ℝ) * z 0, (1 / 8 : ℝ) * z 1, -1 + (1 / 16 : ℝ) * z 2, (1 / 16 : ℝ) * z 3]

private lemma contDiff_symFlatMeridianBExt : ContDiff ℝ ∞ swarmW14SymFlatMeridianBExt := by
  have heq : swarmW14SymFlatMeridianBExt = fun z : Euc4 =>
      WithLp.toLp 2 (fun i : Fin 4 =>
        ![fun z : Euc4 => -1 + (1 / 16 : ℝ) * z 2, fun z : Euc4 => (1 / 16 : ℝ) * z 3,
          fun z : Euc4 => (1 / 8 : ℝ) * z 0, fun z : Euc4 => (1 / 8 : ℝ) * z 1] i z) := by
    funext z; ext i; fin_cases i <;> rfl
  rw [heq]
  exact contDiff_toLp4 fun i => by
    fin_cases i
    · exact contDiff_const.add (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff)
    · exact contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff
    · exact contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff
    · exact contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff

private lemma contDiff_symFlatMeridianAExt : ContDiff ℝ ∞ swarmW14SymFlatMeridianAExt := by
  have heq : swarmW14SymFlatMeridianAExt = fun z : Euc4 =>
      WithLp.toLp 2 (fun i : Fin 4 =>
        ![fun z : Euc4 => (1 / 8 : ℝ) * z 0, fun z : Euc4 => (1 / 8 : ℝ) * z 1,
          fun z : Euc4 => -1 + (1 / 16 : ℝ) * z 2, fun z : Euc4 => (1 / 16 : ℝ) * z 3] i z) := by
    funext z; ext i; fin_cases i <;> rfl
  rw [heq]
  exact contDiff_toLp4 fun i => by
    fin_cases i
    · exact contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff
    · exact contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff
    · exact contDiff_const.add (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff)
    · exact contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff

private lemma symFlatMeridianBExt_handle (p : StandardHandle) :
    swarmW14SymFlatMeridianBExt (handleToEuc4 p) = symFlatMeridianB (1 / 16) p := by
  ext i; fin_cases i <;> rfl

private lemma symFlatMeridianAExt_handle (p : StandardHandle) :
    swarmW14SymFlatMeridianAExt (handleToEuc4 p) = symFlatMeridianA (1 / 16) p := by
  ext i; fin_cases i <;> rfl

private lemma symFlatMeridianBExt_mem_ball2 (p : StandardHandle) :
    swarmW14SymFlatMeridianBExt (handleToEuc4 p) ∈ Metric.ball (0 : Euc4) 2 := by
  rw [symFlatMeridianBExt_handle, mem_ball_zero_iff]
  have hu0 : |p.1.1 0| ≤ 1 := (PiLp.norm_apply_le p.1.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp p.1.2)
  have hu1 : |p.1.1 1| ≤ 1 := (PiLp.norm_apply_le p.1.1 (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp p.1.2)
  have hv0 : |p.2.1 0| ≤ 1 := (PiLp.norm_apply_le p.2.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp p.2.2)
  have hv1 : |p.2.1 1| ≤ 1 := (PiLp.norm_apply_le p.2.1 (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp p.2.2)
  have hsq : ‖symFlatMeridianB (1 / 16) p‖ ^ 2 < 4 := by
    unfold symFlatMeridianB; rw [norm_sq_toLp4]
    have s0 : (-1 + (1 / 16 : ℝ) * p.2.1 0) ^ 2 ≤ (17 / 16 : ℝ) ^ 2 :=
      sq_le_sq_of_abs_le (abs_le.mpr ⟨by linarith [(abs_le.mp hv0).1], by linarith [(abs_le.mp hv0).2]⟩)
    have s1 : ((1 / 16 : ℝ) * p.2.1 1) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 :=
      sq_le_sq_of_abs_le (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)]; linarith)
    have s2 : ((1 / 8 : ℝ) * p.1.1 0) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 :=
      sq_le_sq_of_abs_le (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; linarith)
    have s3 : ((1 / 8 : ℝ) * p.1.1 1) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 :=
      sq_le_sq_of_abs_le (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; linarith)
    linarith
  nlinarith [norm_nonneg (symFlatMeridianB (1 / 16) p)]

private lemma symFlatMeridianAExt_mem_ball2 (p : StandardHandle) :
    swarmW14SymFlatMeridianAExt (handleToEuc4 p) ∈ Metric.ball (0 : Euc4) 2 := by
  rw [symFlatMeridianAExt_handle, mem_ball_zero_iff]
  have hu0 : |p.1.1 0| ≤ 1 := (PiLp.norm_apply_le p.1.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp p.1.2)
  have hu1 : |p.1.1 1| ≤ 1 := (PiLp.norm_apply_le p.1.1 (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp p.1.2)
  have hv0 : |p.2.1 0| ≤ 1 := (PiLp.norm_apply_le p.2.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp p.2.2)
  have hv1 : |p.2.1 1| ≤ 1 := (PiLp.norm_apply_le p.2.1 (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp p.2.2)
  have hsq : ‖symFlatMeridianA (1 / 16) p‖ ^ 2 < 4 := by
    unfold symFlatMeridianA; rw [norm_sq_toLp4]
    have s0 : ((1 / 8 : ℝ) * p.1.1 0) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 :=
      sq_le_sq_of_abs_le (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; linarith)
    have s1 : ((1 / 8 : ℝ) * p.1.1 1) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 :=
      sq_le_sq_of_abs_le (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; linarith)
    have s2 : (-1 + (1 / 16 : ℝ) * p.2.1 0) ^ 2 ≤ (17 / 16 : ℝ) ^ 2 :=
      sq_le_sq_of_abs_le (abs_le.mpr ⟨by linarith [(abs_le.mp hv0).1], by linarith [(abs_le.mp hv0).2]⟩)
    have s3 : ((1 / 16 : ℝ) * p.2.1 1) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 :=
      sq_le_sq_of_abs_le (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)]; linarith)
    linarith
  nlinarith [norm_nonneg (symFlatMeridianA (1 / 16) p)]

private lemma symFlatMeridianBExt_fderiv_bij (z : Euc4) :
    Function.Bijective (fderiv ℝ swarmW14SymFlatMeridianBExt z) := by
  let L : Euc4 →L[ℝ] Euc4 :=
    ((EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv : (Fin 4 → ℝ) →L[ℝ] Euc4).comp
      (ContinuousLinearMap.pi fun i : Fin 4 =>
        match i with
        | ⟨0, _⟩ => (1 / 16 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)
        | ⟨1, _⟩ => (1 / 16 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)
        | ⟨2, _⟩ => (1 / 8 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)
        | ⟨3, _⟩ => (1 / 8 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4))
  have hEq : swarmW14SymFlatMeridianBExt = fun w => WithLp.toLp 2 ![-1, 0, 0, 0] + L w := by
    funext w; ext i; fin_cases i <;> simp [swarmW14SymFlatMeridianBExt, L]
  have hfd : fderiv ℝ swarmW14SymFlatMeridianBExt z = L := by
    rw [hEq]; exact ((hasFDerivAt_const _ z).add (L.hasFDerivAt)).fderiv.trans (by simp)
  rw [hfd]
  have hinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).mpr fun v hv => ?_
    ext i; fin_cases i
    · have h := congrArg (fun u : Euc4 => u 2) hv; simp [L] at h; exact h
    · have h := congrArg (fun u : Euc4 => u 3) hv; simp [L] at h; exact h
    · have h := congrArg (fun u : Euc4 => u 0) hv; simp [L] at h; exact h
    · have h := congrArg (fun u : Euc4 => u 1) hv; simp [L] at h; exact h
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

private lemma symFlatMeridianAExt_fderiv_bij (z : Euc4) :
    Function.Bijective (fderiv ℝ swarmW14SymFlatMeridianAExt z) := by
  let L : Euc4 →L[ℝ] Euc4 :=
    ((EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv : (Fin 4 → ℝ) →L[ℝ] Euc4).comp
      (ContinuousLinearMap.pi fun i : Fin 4 =>
        match i with
        | ⟨0, _⟩ => (1 / 8 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)
        | ⟨1, _⟩ => (1 / 8 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)
        | ⟨2, _⟩ => (1 / 16 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)
        | ⟨3, _⟩ => (1 / 16 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4))
  have hEq : swarmW14SymFlatMeridianAExt = fun w => WithLp.toLp 2 ![0, 0, -1, 0] + L w := by
    funext w; ext i; fin_cases i <;> simp [swarmW14SymFlatMeridianAExt, L]
  have hfd : fderiv ℝ swarmW14SymFlatMeridianAExt z = L := by
    rw [hEq]; exact ((hasFDerivAt_const _ z).add (L.hasFDerivAt)).fderiv.trans (by simp)
  rw [hfd]
  have hinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).mpr fun v hv => ?_
    ext i; fin_cases i
    · have h := congrArg (fun u : Euc4 => u 0) hv; simp [L] at h; exact h
    · have h := congrArg (fun u : Euc4 => u 1) hv; simp [L] at h; exact h
    · have h := congrArg (fun u : Euc4 => u 2) hv; simp [L] at h; exact h
    · have h := congrArg (fun u : Euc4 => u 3) hv; simp [L] at h; exact h
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

private lemma continuous_handleToEuc4' : Continuous handleToEuc4 :=
  contDiff_euc2ProdToEuc4.continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))

/-- Boundary of the flat symmetric meridian B on `C : SmoothChart4D M K`. -/
def swarmW14SymMerBBoundary (C : SmoothChart4D M K) (hR : 4 * C.scale < C.radius) :
    FramedDiskBoundary M K where
  map p := C.scaledEmbed (a4BallClamp (swarmW14SymFlatMeridianBExt (handleToEuc4 p.1)))
  isEmbedding := by
    have : CompactSpace attachingRegion :=
      isCompact_iff_compactSpace.mp
        ((isClosed_sphere (x := (0 : Euc 2)) (ε := 1)).preimage
          (continuous_subtype_val.comp continuous_fst)).isCompact
    let f : attachingRegion → M := fun p =>
      C.scaledEmbed (a4BallClamp (swarmW14SymFlatMeridianBExt (handleToEuc4 p.1)))
    have hcont : Continuous f :=
      (((OpenChart4D_A4.ofSmoothChart4D C hR).smooth_on.comp_contMDiff
        (contDiff_a4BallClamp.comp contDiff_symFlatMeridianBExt).contMDiff fun z =>
          Metric.ball_subset_ball (by norm_num : (3 : ℝ) ≤ 4) (a4BallClamp_mem_ball3 _)).continuous).comp
        (continuous_handleToEuc4'.comp continuous_subtype_val)
    have hinj : Function.Injective f := fun p q hEq => by
      have hp2 := Metric.ball_subset_closedBall (symFlatMeridianBExt_mem_ball2 p.1)
      have hq2 := Metric.ball_subset_closedBall (symFlatMeridianBExt_mem_ball2 q.1)
      dsimp only [f] at hEq
      rw [a4BallClamp_eq_self hp2, a4BallClamp_eq_self hq2] at hEq
      have h1 := C.scaledEmbed_injOn hR.le (Metric.closedBall_subset_closedBall (by norm_num) hp2)
        (Metric.closedBall_subset_closedBall (by norm_num) hq2) hEq
      apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext <;> ext i <;> fin_cases i
      · have := congrArg (fun w : Euc4 => w 2) h1; simp [swarmW14SymFlatMeridianBExt, handleToEuc4, euc2ProdToEuc4] at this; exact this
      · have := congrArg (fun w : Euc4 => w 3) h1; simp [swarmW14SymFlatMeridianBExt, handleToEuc4, euc2ProdToEuc4] at this; exact this
      · have := congrArg (fun w : Euc4 => w 0) h1; simp [swarmW14SymFlatMeridianBExt, handleToEuc4, euc2ProdToEuc4] at this; exact this
      · have := congrArg (fun w : Euc4 => w 1) h1; simp [swarmW14SymFlatMeridianBExt, handleToEuc4, euc2ProdToEuc4] at this; exact this
    exact ⟨⟨TopologicalSpace.ext_iff.mpr fun U =>
      ⟨fun hU => ⟨(f '' Uᶜ)ᶜ, (hcont.isClosedMap _ hU.isClosed_compl).isOpen_compl,
         by rw [Set.preimage_compl, hinj.preimage_image, compl_compl]⟩,
       fun ⟨V, hV, hVU⟩ => hVU ▸ hV.preimage hcont⟩⟩, hinj⟩
  disjoint_obstacle := by
    refine C.imgBall_disjoint_K.mono_left ?_
    rintro _ ⟨p, rfl⟩
    exact C.scaledEmbed_subset_imgBall hR.le
      ⟨_, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (3 : ℝ) ≤ 4) (a4BallClamp_mem_ball3 _)), rfl⟩

/-- Boundary of the flat symmetric meridian A on `C : SmoothChart4D M K`. -/
def swarmW14SymMerABoundary (C : SmoothChart4D M K) (hR : 4 * C.scale < C.radius) :
    FramedDiskBoundary M K where
  map p := C.scaledEmbed (a4BallClamp (swarmW14SymFlatMeridianAExt (handleToEuc4 p.1)))
  isEmbedding := by
    have : CompactSpace attachingRegion :=
      isCompact_iff_compactSpace.mp
        ((isClosed_sphere (x := (0 : Euc 2)) (ε := 1)).preimage
          (continuous_subtype_val.comp continuous_fst)).isCompact
    let f : attachingRegion → M := fun p =>
      C.scaledEmbed (a4BallClamp (swarmW14SymFlatMeridianAExt (handleToEuc4 p.1)))
    have hcont : Continuous f :=
      (((OpenChart4D_A4.ofSmoothChart4D C hR).smooth_on.comp_contMDiff
        (contDiff_a4BallClamp.comp contDiff_symFlatMeridianAExt).contMDiff fun z =>
          Metric.ball_subset_ball (by norm_num : (3 : ℝ) ≤ 4) (a4BallClamp_mem_ball3 _)).continuous).comp
        (continuous_handleToEuc4'.comp continuous_subtype_val)
    have hinj : Function.Injective f := fun p q hEq => by
      have hp2 := Metric.ball_subset_closedBall (symFlatMeridianAExt_mem_ball2 p.1)
      have hq2 := Metric.ball_subset_closedBall (symFlatMeridianAExt_mem_ball2 q.1)
      dsimp only [f] at hEq
      rw [a4BallClamp_eq_self hp2, a4BallClamp_eq_self hq2] at hEq
      have h1 := C.scaledEmbed_injOn hR.le (Metric.closedBall_subset_closedBall (by norm_num) hp2)
        (Metric.closedBall_subset_closedBall (by norm_num) hq2) hEq
      apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext <;> ext i <;> fin_cases i
      · have := congrArg (fun w : Euc4 => w 0) h1; simp [swarmW14SymFlatMeridianAExt, handleToEuc4, euc2ProdToEuc4] at this; exact this
      · have := congrArg (fun w : Euc4 => w 1) h1; simp [swarmW14SymFlatMeridianAExt, handleToEuc4, euc2ProdToEuc4] at this; exact this
      · have := congrArg (fun w : Euc4 => w 2) h1; simp [swarmW14SymFlatMeridianAExt, handleToEuc4, euc2ProdToEuc4] at this; exact this
      · have := congrArg (fun w : Euc4 => w 3) h1; simp [swarmW14SymFlatMeridianAExt, handleToEuc4, euc2ProdToEuc4] at this; exact this
    exact ⟨⟨TopologicalSpace.ext_iff.mpr fun U =>
      ⟨fun hU => ⟨(f '' Uᶜ)ᶜ, (hcont.isClosedMap _ hU.isClosed_compl).isOpen_compl,
         by rw [Set.preimage_compl, hinj.preimage_image, compl_compl]⟩,
       fun ⟨V, hV, hVU⟩ => hVU ▸ hV.preimage hcont⟩⟩, hinj⟩
  disjoint_obstacle := by
    refine C.imgBall_disjoint_K.mono_left ?_
    rintro _ ⟨p, rfl⟩
    exact C.scaledEmbed_subset_imgBall hR.le
      ⟨_, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (3 : ℝ) ≤ 4) (a4BallClamp_mem_ball3 _)), rfl⟩

/-- Flat symmetric meridian B disc (`η_M = 1/16`) on `C : SmoothChart4D M K`. -/
def swarmW14SymMerBDisc (C : SmoothChart4D M K) (hR : 4 * C.scale < C.radius) :
    CInfFramedDisc (swarmW14SymMerBBoundary C hR) where
  framing := ⟨fun p => C.scaledEmbed (a4BallClamp (swarmW14SymFlatMeridianBExt (handleToEuc4 p))),
    (((OpenChart4D_A4.ofSmoothChart4D C hR).smooth_on.comp_contMDiff
      (contDiff_a4BallClamp.comp contDiff_symFlatMeridianBExt).contMDiff fun z =>
        Metric.ball_subset_ball (by norm_num : (3 : ℝ) ≤ 4) (a4BallClamp_mem_ball3 _)).continuous).comp
      continuous_handleToEuc4'⟩
  locally_injective p := ⟨Set.univ, Filter.univ_mem, fun a _ b _ hEq => by
    have ha2 := Metric.ball_subset_closedBall (symFlatMeridianBExt_mem_ball2 a)
    have hb2 := Metric.ball_subset_closedBall (symFlatMeridianBExt_mem_ball2 b)
    change C.scaledEmbed (a4BallClamp (swarmW14SymFlatMeridianBExt (handleToEuc4 a))) =
      C.scaledEmbed (a4BallClamp (swarmW14SymFlatMeridianBExt (handleToEuc4 b))) at hEq
    rw [a4BallClamp_eq_self ha2, a4BallClamp_eq_self hb2] at hEq
    have h1 := C.scaledEmbed_injOn hR.le (Metric.closedBall_subset_closedBall (by norm_num) ha2)
      (Metric.closedBall_subset_closedBall (by norm_num) hb2) hEq
    apply Prod.ext <;> apply Subtype.ext <;> ext i <;> fin_cases i
    · have := congrArg (fun w : Euc4 => w 2) h1; simp [swarmW14SymFlatMeridianBExt, handleToEuc4, euc2ProdToEuc4] at this; exact this
    · have := congrArg (fun w : Euc4 => w 3) h1; simp [swarmW14SymFlatMeridianBExt, handleToEuc4, euc2ProdToEuc4] at this; exact this
    · have := congrArg (fun w : Euc4 => w 0) h1; simp [swarmW14SymFlatMeridianBExt, handleToEuc4, euc2ProdToEuc4] at this; exact this
    · have := congrArg (fun w : Euc4 => w 1) h1; simp [swarmW14SymFlatMeridianBExt, handleToEuc4, euc2ProdToEuc4] at this; exact this⟩
  agrees_boundary _ := rfl
  disjoint_K := by
    refine C.imgBall_disjoint_K.mono_left ?_
    rintro _ ⟨p, rfl⟩
    exact C.scaledEmbed_subset_imgBall hR.le
      ⟨_, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (3 : ℝ) ≤ 4) (a4BallClamp_mem_ball3 _)), rfl⟩
  extMap z := C.scaledEmbed (a4BallClamp (swarmW14SymFlatMeridianBExt z))
  contMDiff_extMap :=
    (OpenChart4D_A4.ofSmoothChart4D C hR).smooth_on.comp_contMDiff
      (contDiff_a4BallClamp.comp contDiff_symFlatMeridianBExt).contMDiff fun z =>
        Metric.ball_subset_ball (by norm_num : (3 : ℝ) ≤ 4) (a4BallClamp_mem_ball3 _)
  extMap_eq _ := rfl

/-- Flat symmetric meridian A disc (`η_M = 1/16`) on `C : SmoothChart4D M K`. -/
def swarmW14SymMerADisc (C : SmoothChart4D M K) (hR : 4 * C.scale < C.radius) :
    CInfFramedDisc (swarmW14SymMerABoundary C hR) where
  framing := ⟨fun p => C.scaledEmbed (a4BallClamp (swarmW14SymFlatMeridianAExt (handleToEuc4 p))),
    (((OpenChart4D_A4.ofSmoothChart4D C hR).smooth_on.comp_contMDiff
      (contDiff_a4BallClamp.comp contDiff_symFlatMeridianAExt).contMDiff fun z =>
        Metric.ball_subset_ball (by norm_num : (3 : ℝ) ≤ 4) (a4BallClamp_mem_ball3 _)).continuous).comp
      continuous_handleToEuc4'⟩
  locally_injective p := ⟨Set.univ, Filter.univ_mem, fun a _ b _ hEq => by
    have ha2 := Metric.ball_subset_closedBall (symFlatMeridianAExt_mem_ball2 a)
    have hb2 := Metric.ball_subset_closedBall (symFlatMeridianAExt_mem_ball2 b)
    change C.scaledEmbed (a4BallClamp (swarmW14SymFlatMeridianAExt (handleToEuc4 a))) =
      C.scaledEmbed (a4BallClamp (swarmW14SymFlatMeridianAExt (handleToEuc4 b))) at hEq
    rw [a4BallClamp_eq_self ha2, a4BallClamp_eq_self hb2] at hEq
    have h1 := C.scaledEmbed_injOn hR.le (Metric.closedBall_subset_closedBall (by norm_num) ha2)
      (Metric.closedBall_subset_closedBall (by norm_num) hb2) hEq
    apply Prod.ext <;> apply Subtype.ext <;> ext i <;> fin_cases i
    · have := congrArg (fun w : Euc4 => w 0) h1; simp [swarmW14SymFlatMeridianAExt, handleToEuc4, euc2ProdToEuc4] at this; exact this
    · have := congrArg (fun w : Euc4 => w 1) h1; simp [swarmW14SymFlatMeridianAExt, handleToEuc4, euc2ProdToEuc4] at this; exact this
    · have := congrArg (fun w : Euc4 => w 2) h1; simp [swarmW14SymFlatMeridianAExt, handleToEuc4, euc2ProdToEuc4] at this; exact this
    · have := congrArg (fun w : Euc4 => w 3) h1; simp [swarmW14SymFlatMeridianAExt, handleToEuc4, euc2ProdToEuc4] at this; exact this⟩
  agrees_boundary _ := rfl
  disjoint_K := by
    refine C.imgBall_disjoint_K.mono_left ?_
    rintro _ ⟨p, rfl⟩
    exact C.scaledEmbed_subset_imgBall hR.le
      ⟨_, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (3 : ℝ) ≤ 4) (a4BallClamp_mem_ball3 _)), rfl⟩
  extMap z := C.scaledEmbed (a4BallClamp (swarmW14SymFlatMeridianAExt z))
  contMDiff_extMap :=
    (OpenChart4D_A4.ofSmoothChart4D C hR).smooth_on.comp_contMDiff
      (contDiff_a4BallClamp.comp contDiff_symFlatMeridianAExt).contMDiff fun z =>
        Metric.ball_subset_ball (by norm_num : (3 : ℝ) ≤ 4) (a4BallClamp_mem_ball3 _)
  extMap_eq _ := rfl

omit [SecondCountableTopology M] in
lemma swarmW14SymMerBDisc_framing_eq (C : SmoothChart4D M K) (hR : 4 * C.scale < C.radius)
    (p : StandardHandle) :
    (swarmW14SymMerBDisc C hR).framing p = C.scaledEmbed (symFlatMeridianB (1 / 16) p) := by
  change C.scaledEmbed (a4BallClamp (swarmW14SymFlatMeridianBExt (handleToEuc4 p))) = _
  rw [a4BallClamp_eq_self (Metric.ball_subset_closedBall (symFlatMeridianBExt_mem_ball2 p)),
    symFlatMeridianBExt_handle]

omit [SecondCountableTopology M] in
lemma swarmW14SymMerADisc_framing_eq (C : SmoothChart4D M K) (hR : 4 * C.scale < C.radius)
    (p : StandardHandle) :
    (swarmW14SymMerADisc C hR).framing p = C.scaledEmbed (symFlatMeridianA (1 / 16) p) := by
  change C.scaledEmbed (a4BallClamp (swarmW14SymFlatMeridianAExt (handleToEuc4 p))) = _
  rw [a4BallClamp_eq_self (Metric.ball_subset_closedBall (symFlatMeridianAExt_mem_ball2 p)),
    symFlatMeridianAExt_handle]

omit [SecondCountableTopology M] in
lemma swarmW14SymMerBDisc_inj (C : SmoothChart4D M K) (hR : 4 * C.scale < C.radius) :
    Function.Injective (swarmW14SymMerBDisc C hR).framing := fun p q hEq => by
  rw [swarmW14SymMerBDisc_framing_eq, swarmW14SymMerBDisc_framing_eq] at hEq
  have hp2 := Metric.ball_subset_closedBall (symFlatMeridianBExt_handle p ▸ symFlatMeridianBExt_mem_ball2 p)
  have hq2 := Metric.ball_subset_closedBall (symFlatMeridianBExt_handle q ▸ symFlatMeridianBExt_mem_ball2 q)
  have h1 := C.scaledEmbed_injOn hR.le (Metric.closedBall_subset_closedBall (by norm_num) hp2)
    (Metric.closedBall_subset_closedBall (by norm_num) hq2) hEq
  apply Prod.ext <;> apply Subtype.ext <;> ext i <;> fin_cases i
  · have := congrArg (fun w : Euc4 => w 2) h1; simp [symFlatMeridianB] at this; exact this
  · have := congrArg (fun w : Euc4 => w 3) h1; simp [symFlatMeridianB] at this; exact this
  · have := congrArg (fun w : Euc4 => w 0) h1; simp [symFlatMeridianB] at this; exact this
  · have := congrArg (fun w : Euc4 => w 1) h1; simp [symFlatMeridianB] at this; exact this

omit [SecondCountableTopology M] in
lemma swarmW14SymMerADisc_inj (C : SmoothChart4D M K) (hR : 4 * C.scale < C.radius) :
    Function.Injective (swarmW14SymMerADisc C hR).framing := fun p q hEq => by
  rw [swarmW14SymMerADisc_framing_eq, swarmW14SymMerADisc_framing_eq] at hEq
  have hp2 := Metric.ball_subset_closedBall (symFlatMeridianAExt_handle p ▸ symFlatMeridianAExt_mem_ball2 p)
  have hq2 := Metric.ball_subset_closedBall (symFlatMeridianAExt_handle q ▸ symFlatMeridianAExt_mem_ball2 q)
  have h1 := C.scaledEmbed_injOn hR.le (Metric.closedBall_subset_closedBall (by norm_num) hp2)
    (Metric.closedBall_subset_closedBall (by norm_num) hq2) hEq
  apply Prod.ext <;> apply Subtype.ext <;> ext i <;> fin_cases i
  · have := congrArg (fun w : Euc4 => w 0) h1; simp [symFlatMeridianA] at this; exact this
  · have := congrArg (fun w : Euc4 => w 1) h1; simp [symFlatMeridianA] at this; exact this
  · have := congrArg (fun w : Euc4 => w 2) h1; simp [symFlatMeridianA] at this; exact this
  · have := congrArg (fun w : Euc4 => w 3) h1; simp [symFlatMeridianA] at this; exact this

omit [SecondCountableTopology M] in
lemma swarmW14SymMerBDisc_bij (C : SmoothChart4D M K) (hR : 4 * C.scale < C.radius)
    (p : StandardHandle) :
    Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((swarmW14SymMerBDisc C hR).extMap (handleToEuc4 p)) ∘
        (swarmW14SymMerBDisc C hR).extMap) (handleToEuc4 p)) := by
  let z₀ := handleToEuc4 p
  let w₀ := swarmW14SymFlatMeridianBExt z₀
  have hw₀ : w₀ ∈ Metric.ball (0 : Euc4) 2 := symFlatMeridianBExt_mem_ball2 p
  have hev : (swarmW14SymMerBDisc C hR).extMap =ᶠ[𝓝 z₀] C.scaledEmbed ∘ swarmW14SymFlatMeridianBExt := by
    have hopen : IsOpen (swarmW14SymFlatMeridianBExt ⁻¹' Metric.ball (0 : Euc4) 2) :=
      Metric.isOpen_ball.preimage contDiff_symFlatMeridianBExt.continuous
    filter_upwards [hopen.mem_nhds hw₀] with z hz
    change C.scaledEmbed (a4BallClamp (swarmW14SymFlatMeridianBExt z)) = C.scaledEmbed (swarmW14SymFlatMeridianBExt z)
    rw [a4BallClamp_eq_self (Metric.ball_subset_closedBall hz)]
  have hval : (swarmW14SymMerBDisc C hR).extMap z₀ = C.scaledEmbed w₀ := by
    change C.scaledEmbed (a4BallClamp w₀) = _; rw [a4BallClamp_eq_self (Metric.ball_subset_closedBall hw₀)]
  rw [hval, (hev.fun_comp (chartAt Euc4 (C.scaledEmbed w₀))).fderiv_eq]
  have hsc_cd : ContDiffAt ℝ ∞ (chartAt Euc4 (C.scaledEmbed w₀) ∘ C.scaledEmbed) w₀ :=
    contMDiffAt_iff_contDiffAt.mp
      ((contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 _)).comp _
        ((OpenChart4D_A4.ofSmoothChart4D C hR).smooth_on.contMDiffAt
          (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hw₀))))
  have hsc_bij : Function.Bijective (fderiv ℝ (chartAt Euc4 (C.scaledEmbed w₀) ∘ C.scaledEmbed) w₀) :=
    (OpenChart4D_A4.ofSmoothChart4D C hR).regular w₀ (Metric.ball_subset_ball (by norm_num) hw₀)
  change Function.Bijective (fderiv ℝ ((chartAt Euc4 (C.scaledEmbed w₀) ∘ C.scaledEmbed) ∘ swarmW14SymFlatMeridianBExt) z₀)
  rw [fderiv_comp z₀ (hsc_cd.differentiableAt (by simp)) (contDiff_symFlatMeridianBExt.differentiable (by simp) z₀)]
  exact hsc_bij.comp (symFlatMeridianBExt_fderiv_bij z₀)

omit [SecondCountableTopology M] in
lemma swarmW14SymMerADisc_bij (C : SmoothChart4D M K) (hR : 4 * C.scale < C.radius)
    (p : StandardHandle) :
    Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((swarmW14SymMerADisc C hR).extMap (handleToEuc4 p)) ∘
        (swarmW14SymMerADisc C hR).extMap) (handleToEuc4 p)) := by
  let z₀ := handleToEuc4 p
  let w₀ := swarmW14SymFlatMeridianAExt z₀
  have hw₀ : w₀ ∈ Metric.ball (0 : Euc4) 2 := symFlatMeridianAExt_mem_ball2 p
  have hev : (swarmW14SymMerADisc C hR).extMap =ᶠ[𝓝 z₀] C.scaledEmbed ∘ swarmW14SymFlatMeridianAExt := by
    have hopen : IsOpen (swarmW14SymFlatMeridianAExt ⁻¹' Metric.ball (0 : Euc4) 2) :=
      Metric.isOpen_ball.preimage contDiff_symFlatMeridianAExt.continuous
    filter_upwards [hopen.mem_nhds hw₀] with z hz
    change C.scaledEmbed (a4BallClamp (swarmW14SymFlatMeridianAExt z)) = C.scaledEmbed (swarmW14SymFlatMeridianAExt z)
    rw [a4BallClamp_eq_self (Metric.ball_subset_closedBall hz)]
  have hval : (swarmW14SymMerADisc C hR).extMap z₀ = C.scaledEmbed w₀ := by
    change C.scaledEmbed (a4BallClamp w₀) = _; rw [a4BallClamp_eq_self (Metric.ball_subset_closedBall hw₀)]
  rw [hval, (hev.fun_comp (chartAt Euc4 (C.scaledEmbed w₀))).fderiv_eq]
  have hsc_cd : ContDiffAt ℝ ∞ (chartAt Euc4 (C.scaledEmbed w₀) ∘ C.scaledEmbed) w₀ :=
    contMDiffAt_iff_contDiffAt.mp
      ((contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 _)).comp _
        ((OpenChart4D_A4.ofSmoothChart4D C hR).smooth_on.contMDiffAt
          (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hw₀))))
  have hsc_bij : Function.Bijective (fderiv ℝ (chartAt Euc4 (C.scaledEmbed w₀) ∘ C.scaledEmbed) w₀) :=
    (OpenChart4D_A4.ofSmoothChart4D C hR).regular w₀ (Metric.ball_subset_ball (by norm_num) hw₀)
  change Function.Bijective (fderiv ℝ ((chartAt Euc4 (C.scaledEmbed w₀) ∘ C.scaledEmbed) ∘ swarmW14SymFlatMeridianAExt) z₀)
  rw [fderiv_comp z₀ (hsc_cd.differentiableAt (by simp)) (contDiff_symFlatMeridianAExt.differentiable (by simp) z₀)]
  exact hsc_bij.comp (symFlatMeridianAExt_fderiv_bij z₀)

private def swarmW14PlaneASub : Submodule ℝ Euc4 where
  carrier := PlaneA
  add_mem' ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' c _ ha := ⟨by simp [ha.1], by simp [ha.2]⟩

private def swarmW14PlaneBSub : Submodule ℝ Euc4 where
  carrier := PlaneB
  add_mem' ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' c _ ha := ⟨by simp [ha.1], by simp [ha.2]⟩

private lemma swarmW14_finrank_planeA : Module.finrank ℝ swarmW14PlaneASub = 2 := by
  let e : Euc 2 ≃ₗ[ℝ] swarmW14PlaneASub := {
    toFun := fun u => ⟨WithLp.toLp 2 ![u 0, u 1, 0, 0], ⟨rfl, rfl⟩⟩
    invFun := fun z => WithLp.toLp 2 ![z.1 0, z.1 1]
    map_add' := fun _ _ => Subtype.ext (by ext i; fin_cases i <;> simp)
    map_smul' := fun _ _ => Subtype.ext (by ext i; fin_cases i <;> simp)
    left_inv := fun _ => by ext i; fin_cases i <;> simp
    right_inv := fun z => Subtype.ext (by ext i; fin_cases i <;> simp [z.2.1, z.2.2]) }
  rw [← e.finrank_eq, finrank_euclideanSpace_fin]

private lemma swarmW14_finrank_planeB : Module.finrank ℝ swarmW14PlaneBSub = 2 := by
  let e : Euc 2 ≃ₗ[ℝ] swarmW14PlaneBSub := {
    toFun := fun u => ⟨WithLp.toLp 2 ![0, 0, u 0, u 1], ⟨rfl, rfl⟩⟩
    invFun := fun z => WithLp.toLp 2 ![z.1 2, z.1 3]
    map_add' := fun _ _ => Subtype.ext (by ext i; fin_cases i <;> simp)
    map_smul' := fun _ _ => Subtype.ext (by ext i; fin_cases i <;> simp)
    left_inv := fun _ => by ext i; fin_cases i <;> simp
    right_inv := fun z => Subtype.ext (by ext i; fin_cases i <;> simp [z.2.1, z.2.2]) }
  rw [← e.finrank_eq, finrank_euclideanSpace_fin]

private lemma swarmW14_sup_planeA_planeB : swarmW14PlaneASub ⊔ swarmW14PlaneBSub = ⊤ := by
  refine eq_top_iff.mpr fun z _ => ?_
  have hz : z = WithLp.toLp 2 ![z 0, z 1, 0, 0] + WithLp.toLp 2 ![0, 0, z 2, z 3] := by
    ext i; fin_cases i <;> simp
  rw [hz]; exact Submodule.add_mem_sup (show _ ∈ swarmW14PlaneASub from ⟨rfl, rfl⟩)
    (show _ ∈ swarmW14PlaneBSub from ⟨rfl, rfl⟩)

omit [SecondCountableTopology M] in
private lemma swarmW14_discCoreMap_inj_fderiv {b : FramedDiskBoundary M K} (D : CInfFramedDisc b)
    (hbij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (x : ClosedD2) :
    Function.Injective (fderiv ℝ (chartAt Euc4 (discCoreMap4D D x.1) ∘ discCoreMap4D D) x.1) := by
  let p : StandardHandle := (x, ⟨0, mem_closedBall_self zero_le_one⟩)
  let L : Euc 2 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2))
  have hcomp : (chartAt Euc4 (discCoreMap4D D x.1) ∘ discCoreMap4D D) =
      (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) ∘ (fun u : Euc 2 => L u) := by
    funext u; rfl
  have hcd : DifferentiableAt ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p) :=
    (contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)
      (mem_chart_source Euc4 _)).comp _ D.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
  rw [hcomp, fderiv_comp x.1 (show DifferentiableAt ℝ _ (L x.1) from hcd) L.differentiableAt, L.fderiv]
  refine (hbij p).1.comp fun u v huv => ?_
  have := congrArg (fun z : Euc4 => (euc4ToEuc2Prod z).1) huv
  simpa [L, euc2ProdToEuc4CLM, euc4ToEuc2Prod_euc2ProdToEuc4] using this

lemma swarmW14SymMerB_unique_hit
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (B : SwarmW14FineStage3Bundle η_fill P A) (k : B.S3.S.κ) :
    let D := swarmW14SymMerBDisc (B.slipChart k).chart (B.slipChart k).scale_four
    let i := (B.S3.S.whitneyPair k).firstDisc
    ∃ y_hit : ClosedD2,
      D.core ⟨0, mem_closedBall_self zero_le_one⟩ = (B.S3.S.F' i).core y_hit ∧
      IsManifoldTransverseAt 4 (discCoreMap4D D) (discCoreMap4D (B.S3.S.F' i)) 0 y_hit.1 ∧
      y_hit.1 ∈ OpenD2 ∧
      y_hit.1 ∉ swarmW07SheetDP B.S3.S i ∧
      (∀ p : StandardHandle, (p.1 : Euc 2) ≠ 0 → D.framing p ∉ stage3WhitneyObstacle P B.S3.S.F') ∧
      (∀ (j : ι) (x y : ClosedD2), D.core x = (B.S3.S.F' j).core y →
        j = i ∧ x = ⟨0, mem_closedBall_self zero_le_one⟩ ∧ y = y_hit) := by
  intro D i
  let C := (B.slipChart k).chart
  have hR := (B.slipChart k).scale_four
  let x₀ : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
  let z₀ : Euc4 := WithLp.toLp 2 ![-1, 0, 0, 0]
  have hz₀_b4 : z₀ ∈ Metric.ball (0 : Euc4) 4 := by
    rw [mem_ball_zero_iff]; have h : ‖z₀‖ ^ 2 = 1 := by simp [z₀, norm_sq_toLp4]
    nlinarith [norm_nonneg z₀]
  have hz₀4 : z₀ ∈ Metric.closedBall (0 : Euc4) 4 := Metric.ball_subset_closedBall hz₀_b4
  have hz₀A : z₀ ∈ PlaneA := ⟨rfl, rfl⟩
  have hD0 : D.core x₀ = C.scaledEmbed z₀ := by
    change D.framing _ = _
    rw [swarmW14SymMerBDisc_framing_eq]
    congr 1; ext j; fin_cases j <;> simp [symFlatMeridianB, z₀, x₀]
  obtain ⟨y_hit, hy_hit⟩ := B.hslip_planeA k z₀ hz₀4 hz₀A
  have hoff : ∀ p : StandardHandle, (p.1 : Euc 2) ≠ 0 → D.framing p ∉ stage3WhitneyObstacle P B.S3.S.F' := by
    intro p hp hobs
    rw [swarmW14SymMerBDisc_framing_eq] at hobs
    have h4 : symFlatMeridianB (1 / 16) p ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.closedBall_subset_closedBall (by norm_num)
        (Metric.ball_subset_closedBall (symFlatMeridianBExt_handle p ▸ symFlatMeridianBExt_mem_ball2 p))
    rcases B.hslip_clean k _ h4 hobs with hA | hB
    · apply hp; ext j; fin_cases j
      · have h2 := hA.1; simp [symFlatMeridianB] at h2; exact h2
      · have h3 := hA.2; simp [symFlatMeridianB] at h3; exact h3
    · have h0 := hB.1; simp [symFlatMeridianB] at h0
      have hv0 : |p.2.1 0| ≤ 1 := (PiLp.norm_apply_le p.2.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp p.2.2)
      linarith [(abs_le.mp hv0).2]
  have huniq : ∀ (j : ι) (x y : ClosedD2), D.core x = (B.S3.S.F' j).core y →
      j = i ∧ x = x₀ ∧ y = y_hit := by
    intro j x y hEq
    have hx0 : x = x₀ := Subtype.ext (by
      by_contra hne
      exact hoff (x, ⟨0, mem_closedBall_self zero_le_one⟩) hne
        (by change D.core x ∈ stage3WhitneyObstacle P B.S3.S.F'; rw [hEq]; exact Or.inr (mem_iUnion.mpr ⟨j, y, rfl⟩)))
    subst hx0
    rw [hD0] at hEq
    have hz₀_ne : z₀ ≠ 0 := fun h => by have := congrArg (fun w : Euc4 => w 0) h; norm_num [z₀] at this
    by_contra hnot
    have hne : (j, y) ≠ (i, y_hit) := fun h => hnot ⟨(Prod.mk.inj h).1, rfl, (Prod.mk.inj h).2⟩
    exact B.hslip_no_other_dp k z₀ hz₀4 hz₀_ne j i y y_hit hne hEq.symm hy_hit
  have hy_open : y_hit.1 ∈ OpenD2 := by
    by_contra hnot
    exact Set.disjoint_left.mp (B.hslip_avoids_K_bdy k)
      (hy_hit.symm ▸ C.scaledEmbed_subset_imgBall hR.le ⟨z₀, hz₀4, rfl⟩)
      (Or.inr (mem_iUnion.mpr ⟨i, swarmW03_core_mem_boundary_of_not_open (B.S3.S.F' i) y_hit hnot⟩))
  have hy_notDP : y_hit.1 ∉ swarmW07SheetDP B.S3.S i := by
    rintro ⟨_, j, v, hne, hEq⟩
    have hEq' : D.core x₀ = (B.S3.S.F' j).core v := hD0.trans (hy_hit.symm.trans hEq)
    obtain ⟨hj, _, hv⟩ := huniq j x₀ v hEq'
    exact hne (Prod.ext hj hv)
  have htr : IsManifoldTransverseAt 4 (discCoreMap4D D) (discCoreMap4D (B.S3.S.F' i)) 0 y_hit.1 := by
    refine swarmW07_isManifoldTransverseAt_of_subspaces hR hz₀_b4
      (swarmW03_contMDiff_discCoreMap4D D).contMDiffAt
      (swarmW03_contMDiff_discCoreMap4D (B.S3.S.F' i)).contMDiffAt
      (by change discCoreMap4D D x₀.1 = _; rw [discCoreMap4D_eq_core]; exact hD0)
      (by rw [discCoreMap4D_eq_core, hy_hit])
      (swarmW14_discCoreMap_inj_fderiv D (swarmW14SymMerBDisc_bij C hR) x₀)
      (swarmW14_discCoreMap_inj_fderiv (B.S3.S.F' i) (B.S3.S.F'_bij i) y_hit)
      swarmW14PlaneBSub swarmW14PlaneASub
      swarmW14_finrank_planeB swarmW14_finrank_planeA
      (by rw [sup_comm]; exact swarmW14_sup_planeA_planeB) ?_ ?_
    · filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))] with u hu
      have hu1 : u ∈ ClosedD2 := mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp hu).le.trans (by norm_num))
      refine ⟨symFlatMeridianB (1 / 16) (⟨u, hu1⟩, ⟨0, mem_closedBall_self zero_le_one⟩),
        Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (symFlatMeridianBExt_handle _ ▸ symFlatMeridianBExt_mem_ball2 _),
        (discCoreMap4D_eq_core D ⟨u, hu1⟩).trans (swarmW14SymMerBDisc_framing_eq C hR _), ?_⟩
      change (_ - z₀) 0 = 0 ∧ (_ - z₀) 1 = 0
      simp [symFlatMeridianB, z₀]
    · have hopen_img : IsOpen (C.scaledEmbed '' {z : Euc4 | z ∈ Metric.ball (0 : Euc4) 4 ∧ z 0 < 0}) := by
        have h4lt : (4 : ℝ) < C.radius / C.scale := (lt_div_iff₀ C.scale_pos).mpr hR
        exact C.scaledEmbed_isOpen_of_subset_ball
          (Metric.isOpen_ball.inter (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous continuous_const))
          (Set.inter_subset_left.trans (Metric.ball_subset_ball h4lt.le))
      have hy_mem : discCoreMap4D (B.S3.S.F' i) y_hit.1 ∈
          C.scaledEmbed '' {z : Euc4 | z ∈ Metric.ball (0 : Euc4) 4 ∧ z 0 < 0} := by
        rw [discCoreMap4D_eq_core, hy_hit]; exact ⟨z₀, ⟨hz₀_b4, by norm_num [z₀]⟩, rfl⟩
      have hnhds := ((swarmW03_contMDiff_discCoreMap4D (B.S3.S.F' i)).continuous.continuousAt.preimage_mem_nhds
        (hopen_img.mem_nhds hy_mem))
      filter_upwards [Filter.inter_mem (Metric.isOpen_ball.mem_nhds hy_open) hnhds] with v ⟨hv_open, z, ⟨hz4, hz0⟩, hvz⟩
      have hv_cl : v ∈ ClosedD2 := Metric.ball_subset_closedBall hv_open
      have hobs : C.scaledEmbed z ∈ stage3WhitneyObstacle P B.S3.S.F' := by
        rw [hvz, discCoreMap4D_eq_core (B.S3.S.F' i) ⟨v, hv_cl⟩]
        exact Or.inr (Set.mem_iUnion.mpr ⟨i, ⟨v, hv_cl⟩, rfl⟩)
      have hzPA : z ∈ PlaneA :=
        (B.hslip_clean k z (Metric.ball_subset_closedBall hz4) hobs).resolve_right fun hB => by linarith [hB.1, hz0]
      refine ⟨z, hz4, hvz.symm, ?_⟩
      change (z - z₀) 2 = 0 ∧ (z - z₀) 3 = 0
      simp [hzPA.1, hzPA.2, z₀]
  exact ⟨y_hit, hD0.trans hy_hit.symm, htr, hy_open, hy_notDP, hoff, huniq⟩

lemma swarmW14SymMerA_unique_hit
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (B : SwarmW14FineStage3Bundle η_fill P A) (k : B.S3.S.κ) :
    let D := swarmW14SymMerADisc (B.slipChart k).chart (B.slipChart k).scale_four
    let i := (B.S3.S.whitneyPair k).secondDisc
    ∃ y_hit : ClosedD2,
      D.core ⟨0, mem_closedBall_self zero_le_one⟩ = (B.S3.S.F' i).core y_hit ∧
      IsManifoldTransverseAt 4 (discCoreMap4D D) (discCoreMap4D (B.S3.S.F' i)) 0 y_hit.1 ∧
      y_hit.1 ∈ OpenD2 ∧
      y_hit.1 ∉ swarmW07SheetDP B.S3.S i ∧
      (∀ p : StandardHandle, (p.1 : Euc 2) ≠ 0 → D.framing p ∉ stage3WhitneyObstacle P B.S3.S.F') ∧
      (∀ (j : ι) (x y : ClosedD2), D.core x = (B.S3.S.F' j).core y →
        j = i ∧ x = ⟨0, mem_closedBall_self zero_le_one⟩ ∧ y = y_hit) := by
  intro D i
  let C := (B.slipChart k).chart
  have hR := (B.slipChart k).scale_four
  let x₀ : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
  let z₀ : Euc4 := WithLp.toLp 2 ![0, 0, -1, 0]
  have hz₀_b4 : z₀ ∈ Metric.ball (0 : Euc4) 4 := by
    rw [mem_ball_zero_iff]; have h : ‖z₀‖ ^ 2 = 1 := by simp [z₀, norm_sq_toLp4]
    nlinarith [norm_nonneg z₀]
  have hz₀4 : z₀ ∈ Metric.closedBall (0 : Euc4) 4 := Metric.ball_subset_closedBall hz₀_b4
  have hz₀B : z₀ ∈ PlaneB := ⟨rfl, rfl⟩
  have hD0 : D.core x₀ = C.scaledEmbed z₀ := by
    change D.framing _ = _
    rw [swarmW14SymMerADisc_framing_eq]
    congr 1; ext j; fin_cases j <;> simp [symFlatMeridianA, z₀, x₀]
  obtain ⟨y_hit, hy_hit⟩ := B.hslip_planeB k z₀ hz₀4 hz₀B
  have hoff : ∀ p : StandardHandle, (p.1 : Euc 2) ≠ 0 → D.framing p ∉ stage3WhitneyObstacle P B.S3.S.F' := by
    intro p hp hobs
    rw [swarmW14SymMerADisc_framing_eq] at hobs
    have h4 : symFlatMeridianA (1 / 16) p ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.closedBall_subset_closedBall (by norm_num)
        (Metric.ball_subset_closedBall (symFlatMeridianAExt_handle p ▸ symFlatMeridianAExt_mem_ball2 p))
    rcases B.hslip_clean k _ h4 hobs with hA | hB
    · have h2 := hA.1; simp [symFlatMeridianA] at h2
      have hv0 : |p.2.1 0| ≤ 1 := (PiLp.norm_apply_le p.2.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp p.2.2)
      linarith [(abs_le.mp hv0).2]
    · apply hp; ext j; fin_cases j
      · have h0 := hB.1; simp [symFlatMeridianA] at h0; exact h0
      · have h1 := hB.2; simp [symFlatMeridianA] at h1; exact h1
  have huniq : ∀ (j : ι) (x y : ClosedD2), D.core x = (B.S3.S.F' j).core y →
      j = i ∧ x = x₀ ∧ y = y_hit := by
    intro j x y hEq
    have hx0 : x = x₀ := Subtype.ext (by
      by_contra hne
      exact hoff (x, ⟨0, mem_closedBall_self zero_le_one⟩) hne
        (by change D.core x ∈ stage3WhitneyObstacle P B.S3.S.F'; rw [hEq]; exact Or.inr (mem_iUnion.mpr ⟨j, y, rfl⟩)))
    subst hx0
    rw [hD0] at hEq
    have hz₀_ne : z₀ ≠ 0 := fun h => by have := congrArg (fun w : Euc4 => w 2) h; norm_num [z₀] at this
    by_contra hnot
    have hne : (j, y) ≠ (i, y_hit) := fun h => hnot ⟨(Prod.mk.inj h).1, rfl, (Prod.mk.inj h).2⟩
    exact B.hslip_no_other_dp k z₀ hz₀4 hz₀_ne j i y y_hit hne hEq.symm hy_hit
  have hy_open : y_hit.1 ∈ OpenD2 := by
    by_contra hnot
    exact Set.disjoint_left.mp (B.hslip_avoids_K_bdy k)
      (hy_hit.symm ▸ C.scaledEmbed_subset_imgBall hR.le ⟨z₀, hz₀4, rfl⟩)
      (Or.inr (mem_iUnion.mpr ⟨i, swarmW03_core_mem_boundary_of_not_open (B.S3.S.F' i) y_hit hnot⟩))
  have hy_notDP : y_hit.1 ∉ swarmW07SheetDP B.S3.S i := by
    rintro ⟨_, j, v, hne, hEq⟩
    have hEq' : D.core x₀ = (B.S3.S.F' j).core v := hD0.trans (hy_hit.symm.trans hEq)
    obtain ⟨hj, _, hv⟩ := huniq j x₀ v hEq'
    exact hne (Prod.ext hj hv)
  have htr : IsManifoldTransverseAt 4 (discCoreMap4D D) (discCoreMap4D (B.S3.S.F' i)) 0 y_hit.1 := by
    refine swarmW07_isManifoldTransverseAt_of_subspaces hR hz₀_b4
      (swarmW03_contMDiff_discCoreMap4D D).contMDiffAt
      (swarmW03_contMDiff_discCoreMap4D (B.S3.S.F' i)).contMDiffAt
      (by change discCoreMap4D D x₀.1 = _; rw [discCoreMap4D_eq_core]; exact hD0)
      (by rw [discCoreMap4D_eq_core, hy_hit])
      (swarmW14_discCoreMap_inj_fderiv D (swarmW14SymMerADisc_bij C hR) x₀)
      (swarmW14_discCoreMap_inj_fderiv (B.S3.S.F' i) (B.S3.S.F'_bij i) y_hit)
      swarmW14PlaneASub swarmW14PlaneBSub
      swarmW14_finrank_planeA swarmW14_finrank_planeB swarmW14_sup_planeA_planeB ?_ ?_
    · filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))] with u hu
      have hu1 : u ∈ ClosedD2 := mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp hu).le.trans (by norm_num))
      refine ⟨symFlatMeridianA (1 / 16) (⟨u, hu1⟩, ⟨0, mem_closedBall_self zero_le_one⟩),
        Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (symFlatMeridianAExt_handle _ ▸ symFlatMeridianAExt_mem_ball2 _),
        (discCoreMap4D_eq_core D ⟨u, hu1⟩).trans (swarmW14SymMerADisc_framing_eq C hR _), ?_⟩
      change (_ - z₀) 2 = 0 ∧ (_ - z₀) 3 = 0
      simp [symFlatMeridianA, z₀]
    · have hopen_img : IsOpen (C.scaledEmbed '' {z : Euc4 | z ∈ Metric.ball (0 : Euc4) 4 ∧ z 2 < 0}) := by
        have h4lt : (4 : ℝ) < C.radius / C.scale := (lt_div_iff₀ C.scale_pos).mpr hR
        exact C.scaledEmbed_isOpen_of_subset_ball
          (Metric.isOpen_ball.inter (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous continuous_const))
          (Set.inter_subset_left.trans (Metric.ball_subset_ball h4lt.le))
      have hy_mem : discCoreMap4D (B.S3.S.F' i) y_hit.1 ∈
          C.scaledEmbed '' {z : Euc4 | z ∈ Metric.ball (0 : Euc4) 4 ∧ z 2 < 0} := by
        rw [discCoreMap4D_eq_core, hy_hit]; exact ⟨z₀, ⟨hz₀_b4, by norm_num [z₀]⟩, rfl⟩
      have hnhds := ((swarmW03_contMDiff_discCoreMap4D (B.S3.S.F' i)).continuous.continuousAt.preimage_mem_nhds
        (hopen_img.mem_nhds hy_mem))
      filter_upwards [Filter.inter_mem (Metric.isOpen_ball.mem_nhds hy_open) hnhds] with v ⟨hv_open, z, ⟨hz4, hz2⟩, hvz⟩
      have hv_cl : v ∈ ClosedD2 := Metric.ball_subset_closedBall hv_open
      have hobs : C.scaledEmbed z ∈ stage3WhitneyObstacle P B.S3.S.F' := by
        rw [hvz, discCoreMap4D_eq_core (B.S3.S.F' i) ⟨v, hv_cl⟩]
        exact Or.inr (Set.mem_iUnion.mpr ⟨i, ⟨v, hv_cl⟩, rfl⟩)
      have hzPB : z ∈ PlaneB :=
        (B.hslip_clean k z (Metric.ball_subset_closedBall hz4) hobs).resolve_left fun hA => by linarith [hA.1, hz2]
      refine ⟨z, hz4, hvz.symm, ?_⟩
      change (z - z₀) 0 = 0 ∧ (z - z₀) 1 = 0
      simp [hzPB.1, hzPB.2, z₀]
  exact ⟨y_hit, hD0.trans hy_hit.symm, htr, hy_open, hy_notDP, hoff, huniq⟩

private lemma swarmW14_cast_D_bwd_fwd {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {D₁ D₂ : Stage3DiscWhitneyArcs_A4 A} (hD : D₁ = D₂) (k : D₁.κ) :
    (hD ▸ (hD ▸ k : D₂.κ) : D₁.κ) = k := by
  cases hD; rfl

private lemma swarmW14_cast_D_pairArc {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {D₁ D₂ : Stage3DiscWhitneyArcs_A4 A} (hD : D₁ = D₂) (k : D₁.κ) (side : Bool) :
    pairArcIndex A D₂.pair (hD ▸ k, side) = pairArcIndex A D₁.pair (k, side) := by
  cases hD; rfl

private lemma swarmW14_cast_D_stripDiffeo {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {D₁ D₂ : Stage3DiscWhitneyArcs_A4 A} (hD : D₁ = D₂) (k : D₁.κ) (side : Bool) (w : Euc 2) :
    D₁.stripMap k side (mkEuc2 (w 0) (D₁.stripY k side + w 1)) =
      D₂.stripMap (hD ▸ k) side (mkEuc2 (w 0) (D₂.stripY (hD ▸ k) side + w 1)) := by
  cases hD; rfl

private lemma swarmW14_cast_D_stripMargin {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {D₁ D₂ : Stage3DiscWhitneyArcs_A4 A} (hD : D₁ = D₂) (k : D₁.κ) (side : Bool) :
    D₂.stripMargin (hD ▸ k) side = D₁.stripMargin k side := by
  cases hD; rfl

/-- Both corner raw meridian hits (`corMerA/B`) and symmetric flat meridian hits (`symMerA/B`)
avoid EVERY strip box `swarmW04HStripDiffeo B.B0.col k' side '' {|w₀| ≤ 1/4 + δ_s, |w₁| ≤ δ_s}`! -/
lemma swarmW14_stripBox_disj_chart_hit
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (B : SwarmW14FineStage3Bundle η_fill P A) (kF : B.B0.B11.F.D.κ) (isB : Bool)
    (s_fac : ℝ) (hs_pos : 0 < s_fac) (hs_le : s_fac ≤ 4 * B.B0.s_c kF)
    (z₀ : Euc4) (hz₀4 : z₀ ∈ Metric.closedBall (0 : Euc4) 4)
    (hside_cond :
      (isB = false → z₀ ∈ PlaneB ∧ (B.B0.δ_s (B.B0.hcol_D ▸ kF) false < s_fac * B.B0.B11.ε_c kF * |z₀ 3| ∨
        (z₀ 2 < 0 ∧ B.B0.δ_s (B.B0.hcol_D ▸ kF) false < (Real.sqrt (1 - s_fac * B.B0.B11.ε_c kF * z₀ 2) - 1) / 4))) ∧
      (isB = true → z₀ ∈ PlaneA ∧ (B.B0.δ_s (B.B0.hcol_D ▸ kF) true < s_fac * B.B0.B11.ε_c kF * |z₀ 1| ∨
        (z₀ 0 < 0 ∧ B.B0.δ_s (B.B0.hcol_D ▸ kF) true < (Real.sqrt (1 - s_fac * B.B0.B11.ε_c kF * z₀ 0) - 1) / 4))))
    {x : ClosedD2}
    (hx_eq : (A.F (pairArcIndex A B.B0.B11.F.D.pair (kF, isB))).core x =
      (B.B0.B11.cornerChart kF).chart.scaledEmbed (s_fac • z₀))
    (k' : B.B0.col.D.κ) (side : Bool)
    (hidx : pairArcIndex A B.B0.col.D.pair (k', side) = pairArcIndex A B.B0.B11.F.D.pair (kF, isB)) :
    x.1 ∉ swarmW04HStripDiffeo B.B0.col k' side ''
      {w : Euc 2 | |w 0| ≤ 1 / 4 + B.B0.δ_s k' side ∧ |w 1| ≤ B.B0.δ_s k' side} := by
  let B0 := B.B0
  let F := B0.B11.F
  have hs_le4 : s_fac ≤ 1 / 4 := by linarith [B0.hs_c_le kF]
  rintro ⟨w, ⟨hw0, hw1⟩, hw_eq⟩
  have hsz4 : s_fac • z₀ ∈ Metric.closedBall (0 : Euc4) 4 := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hs_pos.le]
    nlinarith [mem_closedBall_zero_iff.mp hz₀4, norm_nonneg z₀]
  have himg_cor : (A.F (pairArcIndex A F.D.pair (kF, isB))).core x ∈ (B0.B11.cornerChart kF).chart.imgBall := by
    rw [hx_eq]
    exact (B0.B11.cornerChart kF).chart.scaledEmbed_subset_imgBall (B0.B11.cornerChart kF).scale_four.le ⟨_, hsz4, rfl⟩
  let k'_F : F.D.κ := B0.hcol_D ▸ k'
  have hk'_eq : k' = B0.hcol_D ▸ k'_F := (swarmW14_cast_D_bwd_fwd B0.hcol_D k').symm
  have hidx_F : pairArcIndex A F.D.pair (k'_F, side) = pairArcIndex A F.D.pair (kF, isB) :=
    (swarmW14_cast_D_pairArc B0.hcol_D k' side).trans hidx
  obtain ⟨b_c, hb_idx, hb0, hb1⟩ := B0.B11.corner_strip_sub kF _ x himg_cor
  have hx_strip_k' : x.1 = F.D.stripMap k'_F side (mkEuc2 (w 0) (F.D.stripY k'_F side + w 1)) :=
    hw_eq.symm.trans ((swarmW04HStripDiffeo_apply B0.col k' side w).trans
      (swarmW14_cast_D_stripDiffeo B0.hcol_D k' side w))
  have hw_in_k' : |((F.D.stripMap k'_F side).symm x.1) 0| ≤ 1 / 4 + F.D.stripMargin k'_F side / 2 ∧
      |((F.D.stripMap k'_F side).symm x.1) 1 - F.D.stripY k'_F side| ≤ F.D.stripMargin k'_F side / 2 := by
    have hsym : (F.D.stripMap k'_F side).symm x.1 = mkEuc2 (w 0) (F.D.stripY k'_F side + w 1) := by
      rw [hx_strip_k', Homeomorph.symm_apply_apply]
    have hδ_lt : B0.δ_s k' side < F.D.stripMargin k'_F side / 2 := by
      rw [swarmW14_cast_D_stripMargin B0.hcol_D k' side]; exact B0.hδ_s_lt k' side
    rw [hsym]
    simp only [mkEuc2, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, add_sub_cancel_left]
    exact ⟨by linarith, by linarith⟩
  have hpair_eq : (k'_F, side) = (kF, b_c) := by
    by_contra hne
    have hsame_idx : pairArcIndex A F.D.pair (k'_F, side) = pairArcIndex A F.D.pair (kF, b_c) :=
      hidx_F.trans hb_idx.symm
    have hmap_eq : F.D.stripMap k'_F side = F.D.stripMap kF b_c :=
      F.D.stripMap_same k'_F kF side b_c hsame_idx
    have hsep1 := F.D.stripSep k'_F kF side b_c hne hsame_idx
    have hsep2 := F.D.stripSep kF k'_F b_c side (Ne.symm hne) hsame_idx.symm
    rw [abs_sub_comm] at hsep2
    have hu1 : |((F.D.stripMap kF b_c).symm x.1) 1 - F.D.stripY k'_F side| ≤ F.D.stripMargin k'_F side / 2 := by
      rw [← hmap_eq]; exact hw_in_k'.2
    have htri : |F.D.stripY k'_F side - F.D.stripY kF b_c| ≤
        |((F.D.stripMap kF b_c).symm x.1) 1 - F.D.stripY k'_F side| +
        |((F.D.stripMap kF b_c).symm x.1) 1 - F.D.stripY kF b_c| := by
      have : F.D.stripY k'_F side - F.D.stripY kF b_c =
          -(((F.D.stripMap kF b_c).symm x.1) 1 - F.D.stripY k'_F side) +
          (((F.D.stripMap kF b_c).symm x.1) 1 - F.D.stripY kF b_c) := by ring
      rw [this]; exact (abs_add_le _ _).trans (by rw [abs_neg])
    linarith [F.D.stripMargin_pos k'_F side, F.D.stripMargin_pos kF b_c]
  have hk_eq : k'_F = kF := (Prod.mk.inj hpair_eq).1
  have hside_eq : side = b_c := (Prod.mk.inj hpair_eq).2
  have hk'_kF : k' = B0.hcol_D ▸ kF := by rw [hk'_eq, hk_eq]
  rw [hk_eq, hside_eq] at hx_strip_k'
  rw [hside_eq] at hw0 hw1
  have hε_eff_pos : 0 < s_fac * B0.B11.ε_c kF := mul_pos hs_pos (B0.B11.hε_c_pos kF)
  have hε_eff_le : s_fac * B0.B11.ε_c kF ≤ 1 / 64 := by nlinarith [B0.B11.hε_c_pos kF, B0.B11.hε_c_le kF]
  have hbd := close2CornerEmbedUnit_scaled_bounds true hε_eff_pos hε_eff_le
    (Metric.closedBall_subset_closedBall (by norm_num) hz₀4)
  have h16ρ : 16 * (s_fac * B0.B11.ε_c kF) ≤ F.ρ_c kF := by
    have h1 := B0.hε_c_ρc kF; rw [B0.hε_c_eq kF] at h1
    nlinarith [B0.B11.hε_c_pos kF]
  have hcor_eq : (A.F (pairArcIndex A F.D.pair (kF, isB))).core x =
      F.Φ_col kF (close2CornerEmbedUnit true ((s_fac * B0.B11.ε_c kF) • z₀)) := by
    rw [hx_eq, B0.B11.corner_scaledEmbed_eq kF (s_fac • z₀) hsz4, smul_smul, mul_comm (B0.B11.ε_c kF) s_fac]
  have hnorm_le_2 : (if b_c then swarmMeridianNormalB 1 else swarmMeridianNormalA 1) ≤ 2 := by
    cases b_c <;> simp only [↓reduceIte, Bool.false_eq_true]
    · have h1 := (PiLp.norm_apply_le (swarmMeridianNormalA - WithLp.toLp 2 ![(1 : ℝ), 0]) (1 : Fin 2)).trans
        swarmMeridianNormalA_near.le
      simp only [PiLp.sub_apply, Matrix.cons_val_one, Matrix.cons_val_zero, sub_zero, Real.norm_eq_abs] at h1
      linarith [(abs_le.mp h1).2]
    · have h1 := (PiLp.norm_apply_le (swarmMeridianNormalB - WithLp.toLp 2 ![(1 : ℝ), 0]) (1 : Fin 2)).trans
        swarmMeridianNormalB_near.le
      simp only [PiLp.sub_apply, Matrix.cons_val_one, Matrix.cons_val_zero, sub_zero, Real.norm_eq_abs] at h1
      linarith [(abs_le.mp h1).2]
  have hδ_lt_ρ16 : B0.δ_s k' b_c < F.ρ_c kF / 16 := by
    have h1 : B0.δ_s k' b_c < B0.ε_c kF * (if b_c then swarmMeridianNormalB 1 else swarmMeridianNormalA 1) := by
      rw [hk'_kF]; cases b_c
      · exact B0.hδ_s_lt_merA kF
      · exact B0.hδ_s_lt_merB kF
    have h2 := B0.hε_c_ρc kF
    have h3 : 0 < B0.ε_c kF := by rw [B0.hε_c_eq]; exact mul_pos (B0.hs_c_pos kF) (B0.B11.hε_c_pos kF)
    nlinarith
  have hw0_s : |4 * w 0| ≤ 1 + F.ρ_c kF / 4 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith
  have hw1_t : |w 1| < F.ρ_c kF / 4 := by linarith
  have hstrip_Φ : (A.F (pairArcIndex A F.D.pair (kF, b_c))).core x =
      if b_c then F.Φ_col kF (parabSheetF (WithLp.toLp 2 ![4 * w 0, if F.orient kF then -w 1 else w 1]))
      else F.Φ_col kF (parabSheetG (WithLp.toLp 2 ![w 1, 4 * w 0])) := by
    cases b_c
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [F.Φ_G kF (w 1) (4 * w 0) hw0_s hw1_t]
      have hz4 : (WithLp.toLp 2 ![w 1, 4 * w 0, 0, 0] : Euc4) = euc2ProdToEuc4 (WithLp.toLp 2 ![w 1, 4 * w 0], 0) := by
        ext j; fin_cases j <;> rfl
      unfold Stage3DiscWhitneyArcs_A4.secondStripMap stage3StripBaseLift
      rw [hz4]; simp only [Function.comp_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
      have hb : F.D.secondStripBase kF (WithLp.toLp 2 ![w 1, 4 * w 0]) = x.1 := by
        rw [hx_strip_k']; dsimp only [Stage3DiscWhitneyArcs_A4.secondStripBase, Function.comp_apply]
        congr 1; ext j; fin_cases j <;> simp [stage3ArcAffine, mkEuc2]
      rw [hb]; exact ((A.F _).extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
    · simp only [↓reduceIte]
      have ht_abs : |if F.orient kF then -w 1 else w 1| < F.ρ_c kF / 4 := by
        cases F.orient kF <;> simp [hw1_t]
      rw [F.Φ_F kF (4 * w 0) _ hw0_s ht_abs]
      have hz4 : (WithLp.toLp 2 ![4 * w 0, if F.orient kF then -w 1 else w 1, 0, 0] : Euc4) =
          euc2ProdToEuc4 (WithLp.toLp 2 ![4 * w 0, if F.orient kF then -w 1 else w 1], 0) := by
        ext j; fin_cases j <;> rfl
      unfold Stage3DiscWhitneyArcs_A4.orientedFirstStripMap Stage3DiscWhitneyArcs_A4.firstStripMap stage3StripBaseLift
      rw [hz4]; simp only [Function.comp_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
      have hb : F.D.firstStripBase kF (flipEuc2 (F.orient kF) (WithLp.toLp 2 ![4 * w 0, if F.orient kF then -w 1 else w 1])) = x.1 := by
        rw [hx_strip_k']; dsimp only [Stage3DiscWhitneyArcs_A4.firstStripBase, Function.comp_apply]
        congr 1; ext j; fin_cases j <;>
          cases F.orient kF <;> simp [stage3ArcAffine, flipEuc2, mkEuc2]
      rw [hb]; exact ((A.F _).extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
  have hpar_th : ∀ p : Euc4, p = (if b_c then parabSheetF (WithLp.toLp 2 ![4 * w 0, if F.orient kF then -w 1 else w 1])
      else parabSheetG (WithLp.toLp 2 ![w 1, 4 * w 0])) → p ∈ Metric.thickening (F.ρ_c kF) parabLensBdry4D := by
    intro p hp; subst hp
    set s_cl := max (-1 : ℝ) (min 1 (4 * w 0))
    have hscl_abs : |s_cl| ≤ 1 := by
      dsimp only [s_cl]; rw [abs_le]; constructor <;> simp
    have hds : |4 * w 0 - s_cl| ≤ F.ρ_c kF / 4 := by
      dsimp only [s_cl]; rw [abs_le] at hw0_s ⊢
      rcases le_total (4 * w 0) (-1) with h1 | h1
      · have : max (-1 : ℝ) (min 1 (4 * w 0)) = -1 := max_eq_left (min_le_of_right_le (by linarith))
        rw [this]; constructor <;> linarith
      · rcases le_total (4 * w 0) 1 with h2 | h2
        · have : max (-1 : ℝ) (min 1 (4 * w 0)) = 4 * w 0 := by rw [min_eq_right h2, max_eq_right h1]
          rw [this]; constructor <;> linarith [F.ρ_c_pos kF]
        · have : max (-1 : ℝ) (min 1 (4 * w 0)) = 1 := by rw [min_eq_left h2]; norm_num
          rw [this]; constructor <;> linarith
    have hsum_s : |4 * w 0 + s_cl| ≤ 5 / 2 := by
      have hρ := F.ρ_c_lt kF
      calc |4 * w 0 + s_cl| ≤ |4 * w 0| + |s_cl| := abs_add_le _ _
        _ ≤ (1 + F.ρ_c kF / 4) + 1 := by linarith
        _ ≤ 5 / 2 := by linarith
    cases b_c
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have ht_abs : |w 1| ≤ F.ρ_c kF / 4 := hw1_t.le
      have hq : parabSheetG (WithLp.toLp 2 ![0, s_cl]) ∈ parabLensBdry4D :=
        ⟨by simp [parabSheetG], by simp [parabSheetG], by simpa [parabSheetG] using hscl_abs,
         Or.inr (by simp [parabSheetG])⟩
      rw [Metric.mem_thickening_iff]
      refine ⟨_, hq, ?_⟩
      have hd2 : |(1 - (4 * w 0) ^ 2) - (1 - s_cl ^ 2)| ≤ (5 / 8 : ℝ) * F.ρ_c kF := by
        have : (1 - (4 * w 0) ^ 2) - (1 - s_cl ^ 2) = -(4 * w 0 - s_cl) * (4 * w 0 + s_cl) := by ring
        rw [this, abs_mul, abs_neg]; nlinarith only [hds, hsum_s, abs_nonneg (4 * w 0 - s_cl), abs_nonneg (4 * w 0 + s_cl)]
      rw [dist_eq_norm]
      have hnsq : ‖parabSheetG (WithLp.toLp 2 ![w 1, 4 * w 0]) - parabSheetG (WithLp.toLp 2 ![0, s_cl])‖ ^ 2 < F.ρ_c kF ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        simp only [PiLp.sub_apply, parabSheetG, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Real.norm_eq_abs, sq_abs, sub_zero, sub_self, zero_pow (by norm_num : 2 ≠ 0), add_zero]
        have a0 := sq_le_sq_of_abs_le ht_abs
        have a1 := sq_le_sq_of_abs_le hds
        have a2 := sq_le_sq_of_abs_le hd2
        nlinarith only [a0, a1, a2, F.ρ_c_pos kF]
      nlinarith only [hnsq, norm_nonneg (parabSheetG (WithLp.toLp 2 ![w 1, 4 * w 0]) - parabSheetG (WithLp.toLp 2 ![0, s_cl])), F.ρ_c_pos kF]
    · simp only [↓reduceIte]
      have ht_abs : |if F.orient kF then -w 1 else w 1| ≤ F.ρ_c kF / 4 := by
        cases F.orient kF <;> simp [hw1_t.le]
      have hq : parabSheetF (WithLp.toLp 2 ![s_cl, 0]) ∈ parabLensBdry4D :=
        ⟨by simp [parabSheetF], by simp [parabSheetF], by simpa [parabSheetF] using hscl_abs,
         Or.inl (by simp [parabSheetF])⟩
      rw [Metric.mem_thickening_iff]
      refine ⟨_, hq, ?_⟩
      have hd2 : |((4 * w 0) ^ 2 - 1) - (s_cl ^ 2 - 1)| ≤ (5 / 8 : ℝ) * F.ρ_c kF := by
        have : ((4 * w 0) ^ 2 - 1) - (s_cl ^ 2 - 1) = (4 * w 0 - s_cl) * (4 * w 0 + s_cl) := by ring
        rw [this, abs_mul]; nlinarith only [hds, hsum_s, abs_nonneg (4 * w 0 - s_cl), abs_nonneg (4 * w 0 + s_cl)]
      rw [dist_eq_norm]
      have hnsq : ‖parabSheetF (WithLp.toLp 2 ![4 * w 0, if F.orient kF then -w 1 else w 1]) -
          parabSheetF (WithLp.toLp 2 ![s_cl, 0])‖ ^ 2 < F.ρ_c kF ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        simp only [PiLp.sub_apply, parabSheetF, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Real.norm_eq_abs, sq_abs, sub_zero, sub_self, zero_pow (by norm_num : 2 ≠ 0), zero_add]
        have a0 := sq_le_sq_of_abs_le hds
        have a1 := sq_le_sq_of_abs_le hd2
        have a2 := sq_le_sq_of_abs_le ht_abs
        nlinarith only [a0, a1, a2, F.ρ_c_pos kF]
      nlinarith only [hnsq, norm_nonneg (parabSheetF (WithLp.toLp 2 ![4 * w 0, if F.orient kF then -w 1 else w 1]) -
        parabSheetF (WithLp.toLp 2 ![s_cl, 0])), F.ρ_c_pos kF]
  have hΦ_eq : F.Φ_col kF (close2CornerEmbedUnit true ((s_fac * B0.B11.ε_c kF) • z₀)) =
      F.Φ_col kF (if b_c then parabSheetF (WithLp.toLp 2 ![4 * w 0, if F.orient kF then -w 1 else w 1])
        else parabSheetG (WithLp.toLp 2 ![w 1, 4 * w 0])) := by
    have hF_rw : (A.F (pairArcIndex A F.D.pair (kF, b_c))).core x =
        (A.F (pairArcIndex A F.D.pair (kF, isB))).core x := by rw [hb_idx]
    calc _ = (A.F (pairArcIndex A F.D.pair (kF, isB))).core x := hcor_eq.symm
      _ = (A.F (pairArcIndex A F.D.pair (kF, b_c))).core x := hF_rw.symm
      _ = _ := by cases b_c <;> simpa using hstrip_Φ
  have hpt_eq := F.Φ_inj kF (Metric.thickening_mono h16ρ _ hbd.2.1) (hpar_th _ rfl) hΦ_eq
  cases isB
  · obtain ⟨hB, hcond⟩ := hside_cond.1 rfl
    have hc0 : close2CornerEmbedUnit true ((s_fac * B0.B11.ε_c kF) • z₀) 0 = (s_fac * B0.B11.ε_c kF) * z₀ 3 := by
      simp [close2CornerEmbedUnit]
    have hc1 : close2CornerEmbedUnit true ((s_fac * B0.B11.ε_c kF) • z₀) 1 =
        Real.sqrt (1 - (s_fac * B0.B11.ε_c kF) * z₀ 2) := by
      simp [close2CornerEmbedUnit, hB.1]
    have hc2 : close2CornerEmbedUnit true ((s_fac * B0.B11.ε_c kF) • z₀) 2 = (s_fac * B0.B11.ε_c kF) * z₀ 2 := by
      simp [close2CornerEmbedUnit, hB.1]
    have hc3 : close2CornerEmbedUnit true ((s_fac * B0.B11.ε_c kF) • z₀) 3 = 0 := by
      simp [close2CornerEmbedUnit, hB.2]
    cases b_c
    · simp only [Bool.false_eq_true, ↓reduceIte] at hpt_eq
      have h0 := congrArg (fun v : Euc4 => v 0) hpt_eq; rw [hc0] at h0; change _ = w 1 at h0
      have h1 := congrArg (fun v : Euc4 => v 1) hpt_eq; rw [hc1] at h1; change _ = 4 * w 0 at h1
      rw [hk'_kF] at hw0 hw1
      rcases hcond with hgt | ⟨hz2neg, hgt⟩
      · have : |(s_fac * B0.B11.ε_c kF) * z₀ 3| = s_fac * B0.B11.ε_c kF * |z₀ 3| := by
          rw [abs_mul, abs_of_pos hε_eff_pos]
        rw [← h0, this] at hw1; linarith
      · have hsqrt_pos : 0 ≤ 4 * w 0 := h1 ▸ Real.sqrt_nonneg _
        have h4w : 4 * w 0 ≤ 1 + 4 * B0.δ_s (B0.hcol_D ▸ kF) false := by linarith [(abs_le.mp hw0).2]
        linarith
    · simp only [↓reduceIte] at hpt_eq
      have h0 := congrArg (fun v : Euc4 => v 0) hpt_eq; rw [hc0] at h0; change _ = 0 at h0
      have h1 := congrArg (fun v : Euc4 => v 1) hpt_eq; rw [hc1] at h1; change _ = 4 * w 0 at h1
      have h2 := congrArg (fun v : Euc4 => v 2) hpt_eq; rw [hc2] at h2; change _ = (4 * w 0) ^ 2 - 1 at h2
      have hrad : 0 ≤ 1 - (s_fac * B0.B11.ε_c kF) * z₀ 2 := by
        have hdom := hbd.1; change (s_fac * B0.B11.ε_c kF) * z₀ 0 + (s_fac * B0.B11.ε_c kF) * z₀ 2 < 1 at hdom
        rw [hB.1, mul_zero, zero_add] at hdom; linarith
      have hsq : (4 * w 0) ^ 2 = 1 - (s_fac * B0.B11.ε_c kF) * z₀ 2 := by rw [← h1, Real.sq_sqrt hrad]
      have hz2_0 : z₀ 2 = 0 := (mul_eq_zero.mp (by linarith : (s_fac * B0.B11.ε_c kF) * z₀ 2 = 0)).resolve_left hε_eff_pos.ne'
      have hz3_0 : z₀ 3 = 0 := (mul_eq_zero.mp h0).resolve_left hε_eff_pos.ne'
      rcases hcond with hgt | ⟨hz2neg, _⟩
      · rw [hz3_0, abs_zero, mul_zero] at hgt; linarith [B0.hδ_s_pos (B0.hcol_D ▸ kF) false]
      · linarith
  · obtain ⟨hA, hcond⟩ := hside_cond.2 rfl
    have hc0 : close2CornerEmbedUnit true ((s_fac * B0.B11.ε_c kF) • z₀) 0 = 0 := by
      simp [close2CornerEmbedUnit, hA.2]
    have hc1 : close2CornerEmbedUnit true ((s_fac * B0.B11.ε_c kF) • z₀) 1 =
        Real.sqrt (1 - (s_fac * B0.B11.ε_c kF) * z₀ 0) := by
      simp [close2CornerEmbedUnit, hA.1]
    have hc2 : close2CornerEmbedUnit true ((s_fac * B0.B11.ε_c kF) • z₀) 2 = -((s_fac * B0.B11.ε_c kF) * z₀ 0) := by
      simp [close2CornerEmbedUnit, hA.1]
    have hc3 : close2CornerEmbedUnit true ((s_fac * B0.B11.ε_c kF) • z₀) 3 = (s_fac * B0.B11.ε_c kF) * z₀ 1 := by
      simp [close2CornerEmbedUnit]
    cases b_c
    · simp only [Bool.false_eq_true, ↓reduceIte] at hpt_eq
      have h1 := congrArg (fun v : Euc4 => v 1) hpt_eq; rw [hc1] at h1; change _ = 4 * w 0 at h1
      have h2 := congrArg (fun v : Euc4 => v 2) hpt_eq; rw [hc2] at h2; change _ = 1 - (4 * w 0) ^ 2 at h2
      have h3 := congrArg (fun v : Euc4 => v 3) hpt_eq; rw [hc3] at h3; change _ = 0 at h3
      have hrad : 0 ≤ 1 - (s_fac * B0.B11.ε_c kF) * z₀ 0 := by
        have hdom := hbd.1; change (s_fac * B0.B11.ε_c kF) * z₀ 0 + (s_fac * B0.B11.ε_c kF) * z₀ 2 < 1 at hdom
        rw [hA.1, mul_zero, add_zero] at hdom; linarith
      have hsq : (4 * w 0) ^ 2 = 1 - (s_fac * B0.B11.ε_c kF) * z₀ 0 := by rw [← h1, Real.sq_sqrt hrad]
      have hz0_0 : z₀ 0 = 0 := (mul_eq_zero.mp (by linarith : (s_fac * B0.B11.ε_c kF) * z₀ 0 = 0)).resolve_left hε_eff_pos.ne'
      have hz1_0 : z₀ 1 = 0 := (mul_eq_zero.mp h3).resolve_left hε_eff_pos.ne'
      rcases hcond with hgt | ⟨hz0neg, _⟩
      · rw [hz1_0, abs_zero, mul_zero] at hgt; linarith [B0.hδ_s_pos (B0.hcol_D ▸ kF) true]
      · linarith
    · simp only [↓reduceIte] at hpt_eq
      have h1 := congrArg (fun v : Euc4 => v 1) hpt_eq; rw [hc1] at h1; change _ = 4 * w 0 at h1
      have h3 := congrArg (fun v : Euc4 => v 3) hpt_eq; rw [hc3] at h3
      change _ = (if F.orient kF then -w 1 else w 1) at h3
      rw [hk'_kF] at hw0 hw1
      rcases hcond with hgt | ⟨hz0neg, hgt⟩
      · have habs : |if F.orient kF then -w 1 else w 1| = |w 1| := by cases F.orient kF <;> simp
        have hval : |(s_fac * B0.B11.ε_c kF) * z₀ 1| = s_fac * B0.B11.ε_c kF * |z₀ 1| := by
          rw [abs_mul, abs_of_pos hε_eff_pos]
        rw [← habs, ← h3, hval] at hw1; linarith
      · have h4w : 4 * w 0 ≤ 1 + 4 * B0.δ_s (B0.hcol_D ▸ kF) true := by linarith [(abs_le.mp hw0).2]
        linarith

end FlatSymMeridians

/-! ## Section 3: Exact Pointwise Equality `swarmW11PuncSpherePath = swarmW10StereoAtInv` Segment -/

section CFToSphereSegLoop

private lemma swarmW14_sphereReflectTo_add (u₀ : SphereS2) (v w : Euc 3) :
    sphereReflectTo u₀ (v + w) = sphereReflectTo u₀ v + sphereReflectTo u₀ w := by
  unfold sphereReflectTo; split_ifs
  · rfl
  · dsimp only; rw [inner_add_left, mul_add, add_div, add_smul]; abel

/-- Exact pointwise equality between `swarmW11PuncSpherePath` (used by `B.B0.B11.CF`) and the
`swarmW10StereoAtInv` straight segment (used by `swarmW10SphereSegLoop` and
`swarmW12_upgrade_core_filling_via_reparam`)! -/
lemma swarmW14_puncSpherePath_eq_stereoSeg (u₀ a b : SphereS2) (ha : a ≠ u₀) (hb : b ≠ u₀)
    (t : Set.Icc (0 : ℝ) 1) :
    swarmW11PuncSpherePath u₀ a b t =
      swarmW10StereoAtInv u₀ ((1 - t.1) • swarmW10StereoAt u₀ a + t.1 • swarmW10StereoAt u₀ b) := by
  let Q : Euc 3 → Euc 3 := fun v => sphereReflectTo u₀ (sphereReflectTo (swarmW09B_sphereAntipode u₀) v)
  have hQ_add : ∀ v₁ v₂, Q (v₁ + v₂) = Q v₁ + Q v₂ := fun v₁ v₂ => by
    dsimp only [Q]; rw [swarmW14_sphereReflectTo_add, swarmW14_sphereReflectTo_add]
  have hQ_smul : ∀ (c : ℝ) v, Q (c • v) = c • Q v := fun c v => by
    dsimp only [Q]; rw [sphereReflectTo_smul, sphereReflectTo_smul]
  have hQ_inner : ∀ v₁ v₂, inner ℝ (Q v₁) (Q v₂) = inner ℝ v₁ v₂ := fun v₁ v₂ => by
    dsimp only [Q]; rw [sphereReflectTo_inner, sphereReflectTo_inner]
  have hQ_np : Q northPoleS2.1 = -northPoleS2.1 := by
    dsimp only [Q]
    rw [sphereReflectTo_northPole]
    change sphereReflectTo u₀ (-u₀.1) = -northPoleS2.1
    rw [swarmW09B_sphereReflectTo_neg, (swarmW10_sphereReflectTo_apply_eq_northPole_iff u₀ u₀).mpr rfl]
  let lift2 : Euc 2 → Euc 3 := fun w => WithLp.toLp 2 ![w 0, w 1, 0]
  let R : Euc 2 → Euc 2 := fun w => WithLp.toLp 2 ![(Q (lift2 w)) 0, (Q (lift2 w)) 1]
  have hR_add : ∀ w₁ w₂, R (w₁ + w₂) = R w₁ + R w₂ := fun w₁ w₂ => by
    have hl : lift2 (w₁ + w₂) = lift2 w₁ + lift2 w₂ := by ext i; fin_cases i <;> simp [lift2]
    dsimp only [R]; rw [hl, hQ_add]; ext i; fin_cases i <;> simp
  have hR_smul : ∀ (c : ℝ) w, R (c • w) = c • R w := fun c w => by
    have hl : lift2 (c • w) = c • lift2 w := by ext i; fin_cases i <;> simp [lift2]
    dsimp only [R]; rw [hl, hQ_smul]; ext i; fin_cases i <;> simp
  have hQ_lift2_2 : ∀ w : Euc 2, Q (lift2 w) 2 = 0 := fun w => by
    have h1 : inner ℝ (Q (lift2 w)) (Q northPoleS2.1) = inner ℝ (lift2 w) northPoleS2.1 := hQ_inner _ _
    rw [hQ_np, inner_neg_right] at h1
    have h2 : inner ℝ (lift2 w) northPoleS2.1 = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
      simp [lift2, northPoleS2]
    have h3 : inner ℝ (Q (lift2 w)) northPoleS2.1 = Q (lift2 w) 2 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
      simp [northPoleS2]
    linarith
  have hR_norm_sq : ∀ w : Euc 2, (R w) 0 ^ 2 + (R w) 1 ^ 2 = w 0 ^ 2 + w 1 ^ 2 := fun w => by
    have h1 := hQ_inner (lift2 w) (lift2 w)
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, dotProduct, Fin.sum_univ_three, Fin.sum_univ_three] at h1
    simp only [star_trivial, hQ_lift2_2 w, lift2, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, mul_zero, add_zero] at h1
    change Q (lift2 w) 0 ^ 2 + Q (lift2 w) 1 ^ 2 = w 0 ^ 2 + w 1 ^ 2
    dsimp only [lift2]
    nlinarith only [h1]
  have hchart_eq : ∀ w : Euc 2, swarmW09B_sphereChart u₀ w = swarmW10StereoAtInv u₀ (R w) := fun w => by
    apply Subtype.ext
    change sphereReflectTo (swarmW09B_sphereAntipode u₀) (sphereS2HemispherePlus w) =
      sphereReflectTo u₀ (sphereS2HemisphereMinus (R w))
    have hQ_hp : Q (sphereS2HemispherePlus w) = sphereS2HemisphereMinus (R w) := by
      have hdecomp : sphereS2HemispherePlus w =
          (2 / stereoDenom w) • lift2 w + ((1 - w 0 ^ 2 - w 1 ^ 2) / stereoDenom w) • northPoleS2.1 := by
        ext i; fin_cases i <;> simp [sphereS2HemispherePlus, lift2, northPoleS2] <;> ring
      have hden : stereoDenom (R w) = stereoDenom w := by unfold stereoDenom; linarith [hR_norm_sq w]
      rw [hdecomp, hQ_add, hQ_smul, hQ_smul, hQ_np]
      ext i; fin_cases i
      · simp [sphereS2HemisphereMinus, hden, R, northPoleS2]; ring
      · simp [sphereS2HemisphereMinus, hden, R, northPoleS2]; ring
      · simp [sphereS2HemisphereMinus, hden, hQ_lift2_2 w, northPoleS2, hR_norm_sq w]; ring
    calc sphereReflectTo (swarmW09B_sphereAntipode u₀) (sphereS2HemispherePlus w)
        = sphereReflectTo u₀ (Q (sphereS2HemispherePlus w)) := (swarmW10_sphereReflectTo_invol u₀ _).symm
      _ = sphereReflectTo u₀ (sphereS2HemisphereMinus (R w)) := by rw [hQ_hp]
  have hR_inv : ∀ y : SphereS2, y ≠ u₀ → R (swarmW09B_sphereChartInv u₀ y) = swarmW10StereoAt u₀ y := fun y hy => by
    have h1 := congrArg (swarmW10StereoAt u₀) (hchart_eq (swarmW09B_sphereChartInv u₀ y))
    rw [swarmW09B_sphereChart_inv_right u₀ hy, swarmW10_stereoAt_left_inv] at h1
    exact h1.symm
  change swarmW09B_sphereChart u₀
    ((1 - t.1) • swarmW09B_sphereChartInv u₀ a + t.1 • swarmW09B_sphereChartInv u₀ b) = _
  rw [hchart_eq, hR_add, hR_smul, hR_smul, hR_inv a ha, hR_inv b hb]

lemma swarmW14_CF_fill_ne_bdy_eq_sphereSegLoop
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (CF : SwarmW11CanonicalGFillings A) (i j : ι) (hij : i ≠ j)
    (p : {p : SphereS2 × SphereS2 | (A.G i).core p.1 = (A.G j).core p.2}) (z : BoundaryS1) :
    CF.fill_ne i j hij p (boundaryS1ToD2 z) =
      swarmW10SphereSegLoop (A.G i) (A.G j) (CF.u₀ i) (CF.u₀ j)
        p.1.1 (CF.inv_ne i j hij p).1.1 p.1.2 (CF.inv_ne i j hij p).1.2
        p.2 (CF.inv_ne i j hij p).2
        (CF.ne_u₀_of_G_inter i j p.1.1 p.1.2 (by simp [hij]) p.2).1
        (CF.ne_u₀_of_G_inter i j (CF.inv_ne i j hij p).1.1 (CF.inv_ne i j hij p).1.2 (by simp [hij]) (CF.inv_ne i j hij p).2).1
        (CF.ne_u₀_of_G_inter i j p.1.1 p.1.2 (by simp [hij]) p.2).2
        (CF.ne_u₀_of_G_inter i j (CF.inv_ne i j hij p).1.1 (CF.inv_ne i j hij p).1.2 (by simp [hij]) (CF.inv_ne i j hij p).2).2 z := by
  rw [CF.fill_ne_bdry i j hij p z]
  unfold swarmW11TwoPathLoop swarmW10SphereSegLoop
  dsimp only [ContinuousMap.coe_mk, ContinuousMap.comp_apply]
  split_ifs
  · congr 1
    exact swarmW14_puncSpherePath_eq_stereoSeg (CF.u₀ i) p.1.1 (CF.inv_ne i j hij p).1.1
      (CF.ne_u₀_of_G_inter i j p.1.1 p.1.2 (by simp [hij]) p.2).1
      (CF.ne_u₀_of_G_inter i j (CF.inv_ne i j hij p).1.1 (CF.inv_ne i j hij p).1.2 (by simp [hij]) (CF.inv_ne i j hij p).2).1
      (swarmW11LoopParam z)
  · congr 1
    exact swarmW14_puncSpherePath_eq_stereoSeg (CF.u₀ j) p.1.2 (CF.inv_ne i j hij p).1.2
      (CF.ne_u₀_of_G_inter i j p.1.1 p.1.2 (by simp [hij]) p.2).2
      (CF.ne_u₀_of_G_inter i j (CF.inv_ne i j hij p).1.1 (CF.inv_ne i j hij p).1.2 (by simp [hij]) (CF.inv_ne i j hij p).2).2
      (swarmW11LoopParam z)

lemma swarmW14_CF_fill_self_bdy_eq_sphereSegLoop
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (CF : SwarmW11CanonicalGFillings A) (i : ι)
    (p : {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (A.G i).core p.1 = (A.G i).core p.2}) (z : BoundaryS1) :
    CF.fill_self i p (boundaryS1ToD2 z) =
      swarmW10SphereSegLoop (A.G i) (A.G i) (CF.u₀ i) (CF.u₀ i)
        p.1.1 (CF.inv_self i p).1.1 p.1.2 (CF.inv_self i p).1.2
        p.2.2 (CF.inv_self i p).2.2
        (CF.ne_u₀_of_G_inter i i p.1.1 p.1.2 (by simp [p.2.1]) p.2.2).1
        (CF.ne_u₀_of_G_inter i i (CF.inv_self i p).1.1 (CF.inv_self i p).1.2 (by simp [(CF.inv_self i p).2.1]) (CF.inv_self i p).2.2).1
        (CF.ne_u₀_of_G_inter i i p.1.1 p.1.2 (by simp [p.2.1]) p.2.2).2
        (CF.ne_u₀_of_G_inter i i (CF.inv_self i p).1.1 (CF.inv_self i p).1.2 (by simp [(CF.inv_self i p).2.1]) (CF.inv_self i p).2.2).2 z := by
  rw [CF.fill_self_bdry i p z]
  unfold swarmW11TwoPathLoop swarmW10SphereSegLoop
  dsimp only [ContinuousMap.coe_mk, ContinuousMap.comp_apply]
  split_ifs
  · congr 1
    exact swarmW14_puncSpherePath_eq_stereoSeg (CF.u₀ i) p.1.1 (CF.inv_self i p).1.1
      (CF.ne_u₀_of_G_inter i i p.1.1 p.1.2 (by simp [p.2.1]) p.2.2).1
      (CF.ne_u₀_of_G_inter i i (CF.inv_self i p).1.1 (CF.inv_self i p).1.2 (by simp [(CF.inv_self i p).2.1]) (CF.inv_self i p).2.2).1
      (swarmW11LoopParam z)
  · congr 1
    exact swarmW14_puncSpherePath_eq_stereoSeg (CF.u₀ i) p.1.2 (CF.inv_self i p).1.2
      (CF.ne_u₀_of_G_inter i i p.1.1 p.1.2 (by simp [p.2.1]) p.2.2).2
      (CF.ne_u₀_of_G_inter i i (CF.inv_self i p).1.1 (CF.inv_self i p).1.2 (by simp [(CF.inv_self i p).2.1]) (CF.inv_self i p).2.2).2
      (swarmW11LoopParam z)

end CFToSphereSegLoop

/-! ## Section 4: Universal Generic Sphere Push-Offs & Small Combinatorial Utilities -/

section GenericSpherePushoff

omit [SecondCountableTopology M] in
/-- Universal Sard generic normal-shift push-off for ANY regular `CInfFramedSphere`:
chooses `c : ClosedD2` (`c ≠ 0`, `‖c‖ < η`, `c ∉ S_forb`) such that `G.parallelPushoff c` is
simultaneously transverse to finitely many smooth 2D surfaces `surf j` on open `V j` AND disjoint
from any finite point set `Z ⊆ M`! -/
theorem swarmW14_exists_generic_sphere_pushoff
    (G : CInfFramedSphere M K)
    (hG_bij : ∀ (x : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (G.framing (x, v)) ∘ sphereLocalFramedMap4D G x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))))
    {m : ℕ} {V : Fin m → Set (Euc 2)} {surf : Fin m → Euc 2 → M}
    (hV_open : ∀ j, IsOpen (V j))
    (hsurf_sm : ∀ j, ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (surf j) (V j))
    {Z : Set M} (hZ_fin : Z.Finite)
    {S_forb : Set (Euc 2)} (hSf_fin : S_forb.Finite)
    {η : ℝ} (hη : 0 < η) :
    ∃ c : ClosedD2, c.1 ≠ 0 ∧ ‖c.1‖ < η ∧ c.1 ∉ S_forb ∧
      (∀ (j : Fin m) (y : SphereS2) (x : Euc 2), x ∈ V j →
        IsManifoldTransverseAt 4
          (fun u => G.extMap (sphereLocalParam4D y u, c.1)) (surf j)
          (sphereLocalCoord4D y) x) ∧
      (∀ y : SphereS2, G.parallelPushoff c y ∉ Z) := by
  classical
  have ⟨hbijP, hbijM⟩ := sphere_hemi_framed_bijective_fderiv G hG_bij
  let FP : Euc4 → M := fun z => G.extMap (sphereS2HemispherePlus (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  let FM : Euc4 → M := fun z => G.extMap (sphereS2HemisphereMinusOriented (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  have hFP : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ FP :=
    G.contMDiff_extMap.comp
      ((contDiff_sphereS2HemispherePlus.comp contDiff_euc4ToEuc2Prod.fst).prodMk
        contDiff_euc4ToEuc2Prod.snd).contMDiff
  have hFM : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ FM :=
    G.contMDiff_extMap.comp
      ((contDiff_sphereS2HemisphereMinusOriented.comp contDiff_euc4ToEuc2Prod.fst).prodMk
        contDiff_euc4ToEuc2Prod.snd).contMDiff
  have hvol_ball : ∀ (F : Euc4 → M), ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F →
      (∀ u ∈ Metric.closedBall (0 : Euc 2) 2, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (F (euc2ProdToEuc4 (u, 0))) ∘ F) (euc2ProdToEuc4 (u, 0)))) →
      ∃ η₁ : ℝ, 0 < η₁ ∧ η₁ ≤ min η 1 ∧
        MeasureTheory.volume {c : Euc 2 | c ∈ Metric.ball (0 : Euc 2) η₁ ∧
          ((∃ j : Fin m, ∃ u ∈ Metric.closedBall (0 : Euc 2) 2, ∃ x ∈ V j,
            F (euc2ProdToEuc4 (u, c)) = surf j x ∧
            ¬ IsManifoldTransverseAt 4 (fun w => F (euc2ProdToEuc4 (w, c))) (surf j) u x) ∨
           (∃ u ∈ Metric.closedBall (0 : Euc 2) 2, F (euc2ProdToEuc4 (u, c)) ∈ Z))} = 0 := by
    intro F hF hFbij
    have hpt : ∀ u : Metric.closedBall (0 : Euc 2) 2, ∃ r η₀ : ℝ, 0 < r ∧ 0 < η₀ ∧
        MeasureTheory.volume {c : Euc 2 | c ∈ Metric.ball (0 : Euc 2) η₀ ∧
          ((∃ j : Fin m, ∃ u' ∈ Metric.ball u.1 r, ∃ x ∈ V j,
            F (euc2ProdToEuc4 (u', c)) = surf j x ∧
            ¬ IsManifoldTransverseAt 4 (fun w => F (euc2ProdToEuc4 (w, c))) (surf j) u' x) ∨
           (∃ u' ∈ Metric.ball u.1 r, F (euc2ProdToEuc4 (u', c)) ∈ Z))} = 0 := by
      intro u
      choose rj ηj hrj hηj hvolj using fun j : Fin m =>
        measure_zero_bad_normal_shift_local hF u.1 (hFbij u.1 u.2) (hV_open j) (hsurf_sm j)
      obtain ⟨rZ, ηZ, hrZ, hηZ, hvolZ⟩ :=
        measure_zero_bad_normal_shift_points_local hF u.1 (hFbij u.1 u.2) hZ_fin
      let rMin := Finset.univ.fold min rZ rj
      let ηMin := Finset.univ.fold min ηZ ηj
      have hrMin_pos : 0 < rMin := by
        have h : ∀ s : Finset (Fin m), 0 < s.fold min rZ rj := fun s => by
          induction s using Finset.induction with
          | empty => simpa using hrZ
          | insert a s _ ih => rw [Finset.fold_insert_idem]; exact lt_min (hrj a) ih
        exact h Finset.univ
      have hηMin_pos : 0 < ηMin := by
        have h : ∀ s : Finset (Fin m), 0 < s.fold min ηZ ηj := fun s => by
          induction s using Finset.induction with
          | empty => simpa using hηZ
          | insert a s _ ih => rw [Finset.fold_insert_idem]; exact lt_min (hηj a) ih
        exact h Finset.univ
      have hr_le_Z : rMin ≤ rZ := by
        have h : ∀ s : Finset (Fin m), s.fold min rZ rj ≤ rZ := fun s => by
          induction s using Finset.induction with
          | empty => simp
          | insert a s _ ih => rw [Finset.fold_insert_idem]; exact (min_le_right _ _).trans ih
        exact h Finset.univ
      have hη_le_Z : ηMin ≤ ηZ := by
        have h : ∀ s : Finset (Fin m), s.fold min ηZ ηj ≤ ηZ := fun s => by
          induction s using Finset.induction with
          | empty => simp
          | insert a s _ ih => rw [Finset.fold_insert_idem]; exact (min_le_right _ _).trans ih
        exact h Finset.univ
      have hr_le : ∀ j : Fin m, rMin ≤ rj j := fun j => by
        have h : ∀ s : Finset (Fin m), j ∈ s → s.fold min rZ rj ≤ rj j := fun s => by
          induction s using Finset.induction with
          | empty => intro h; exact False.elim (Finset.notMem_empty _ h)
          | insert a s _ ih =>
            intro hm; rw [Finset.fold_insert_idem]
            rcases Finset.mem_insert.mp hm with rfl | hs
            · exact min_le_left _ _
            · exact (min_le_right _ _).trans (ih hs)
        exact h Finset.univ (Finset.mem_univ j)
      have hη_le : ∀ j : Fin m, ηMin ≤ ηj j := fun j => by
        have h : ∀ s : Finset (Fin m), j ∈ s → s.fold min ηZ ηj ≤ ηj j := fun s => by
          induction s using Finset.induction with
          | empty => intro h; exact False.elim (Finset.notMem_empty _ h)
          | insert a s _ ih =>
            intro hm; rw [Finset.fold_insert_idem]
            rcases Finset.mem_insert.mp hm with rfl | hs
            · exact min_le_left _ _
            · exact (min_le_right _ _).trans (ih hs)
        exact h Finset.univ (Finset.mem_univ j)
      refine ⟨rMin, ηMin, hrMin_pos, hηMin_pos, ?_⟩
      refine MeasureTheory.measure_mono_null ?_
        (MeasureTheory.measure_union_null (MeasureTheory.measure_iUnion_null hvolj) hvolZ)
      rintro c ⟨hc, ⟨j, u', hu', x, hx, hEq, hnot⟩ | ⟨u', hu', hZ⟩⟩
      · exact Or.inl (mem_iUnion.mpr ⟨j, Metric.ball_subset_ball (hη_le j) hc,
          u', Metric.ball_subset_ball (hr_le j) hu', x, hx, hEq, hnot⟩)
      · exact Or.inr ⟨Metric.ball_subset_ball hη_le_Z hc, u', Metric.ball_subset_ball hr_le_Z hu', hZ⟩
    choose r_u η_u hr_u hη_u hvol_u using hpt
    obtain ⟨s, hs⟩ := (isCompact_closedBall (0 : Euc 2) 2).elim_finite_subcover
      (fun u : Metric.closedBall (0 : Euc 2) 2 => Metric.ball u.1 (r_u u))
      (fun _ => Metric.isOpen_ball)
      (fun u hu => Set.mem_iUnion.mpr ⟨⟨u, hu⟩, Metric.mem_ball_self (hr_u ⟨u, hu⟩)⟩)
    let η₁ : ℝ := s.fold min (min η 1) η_u
    have hη₁_pos : 0 < η₁ := by
      have h : ∀ t : Finset (Metric.closedBall (0 : Euc 2) 2), 0 < t.fold min (min η 1) η_u := fun t => by
        induction t using Finset.induction with
        | empty => simpa using lt_min hη zero_lt_one
        | insert a t _ ih => rw [Finset.fold_insert_idem]; exact lt_min (hη_u a) ih
      exact h s
    have hη₁_le : η₁ ≤ min η 1 := by
      have h : ∀ t : Finset (Metric.closedBall (0 : Euc 2) 2), t.fold min (min η 1) η_u ≤ min η 1 := fun t => by
        induction t using Finset.induction with
        | empty => simp
        | insert a t _ ih => rw [Finset.fold_insert_idem]; exact (min_le_right _ _).trans ih
      exact h s
    have hη₁_le_u : ∀ a ∈ s, η₁ ≤ η_u a := fun a ha => by
      have h : ∀ t : Finset (Metric.closedBall (0 : Euc 2) 2), a ∈ t → t.fold min (min η 1) η_u ≤ η_u a := fun t => by
        induction t using Finset.induction with
        | empty => intro h; exact False.elim (Finset.notMem_empty _ h)
        | insert b t _ ih =>
          intro hm; rw [Finset.fold_insert_idem]
          rcases Finset.mem_insert.mp hm with rfl | ht
          · exact min_le_left _ _
          · exact (min_le_right _ _).trans (ih ht)
      exact h s ha
    refine ⟨η₁, hη₁_pos, hη₁_le, ?_⟩
    refine MeasureTheory.measure_mono_null ?_ ((MeasureTheory.measure_biUnion_null_iff s.countable_toSet).mpr
      fun a _ => hvol_u a)
    rintro c ⟨hc, ⟨j, u, hu, x, hx, hEq, hnot⟩ | ⟨u, hu, hZ⟩⟩
    · obtain ⟨a, ha_s, hu_a⟩ := Set.mem_iUnion₂.mp (hs hu)
      exact Set.mem_iUnion₂.mpr ⟨a, ha_s, Metric.ball_subset_ball (hη₁_le_u a ha_s) hc,
        Or.inl ⟨j, u, hu_a, x, hx, hEq, hnot⟩⟩
    · obtain ⟨a, ha_s, hu_a⟩ := Set.mem_iUnion₂.mp (hs hu)
      exact Set.mem_iUnion₂.mpr ⟨a, ha_s, Metric.ball_subset_ball (hη₁_le_u a ha_s) hc,
        Or.inr ⟨u, hu_a, hZ⟩⟩
  obtain ⟨ηP, hηP_pos, hηP_le, hvolP⟩ := hvol_ball FP hFP fun u _ => by
    simpa [FP, euc4ToEuc2Prod_euc2ProdToEuc4] using hbijP u
  obtain ⟨ηM, hηM_pos, hηM_le, hvolM⟩ := hvol_ball FM hFM fun u _ => by
    simpa [FM, euc4ToEuc2Prod_euc2ProdToEuc4] using hbijM u
  let η₀ : ℝ := min ηP ηM
  have hη₀_pos : 0 < η₀ := lt_min hηP_pos hηM_pos
  have hforb_vol : MeasureTheory.volume (({(0 : Euc 2)} : Set (Euc 2)) ∪ S_forb) = 0 :=
    ((Set.finite_singleton _).union hSf_fin).measure_zero MeasureTheory.volume
  let Bad : Set (Euc 2) :=
    {c | c ∈ Metric.ball (0 : Euc 2) ηP ∧
      ((∃ j : Fin m, ∃ u ∈ Metric.closedBall (0 : Euc 2) 2, ∃ x ∈ V j,
        FP (euc2ProdToEuc4 (u, c)) = surf j x ∧
        ¬ IsManifoldTransverseAt 4 (fun w => FP (euc2ProdToEuc4 (w, c))) (surf j) u x) ∨
       (∃ u ∈ Metric.closedBall (0 : Euc 2) 2, FP (euc2ProdToEuc4 (u, c)) ∈ Z))} ∪
    {c | c ∈ Metric.ball (0 : Euc 2) ηM ∧
      ((∃ j : Fin m, ∃ u ∈ Metric.closedBall (0 : Euc 2) 2, ∃ x ∈ V j,
        FM (euc2ProdToEuc4 (u, c)) = surf j x ∧
        ¬ IsManifoldTransverseAt 4 (fun w => FM (euc2ProdToEuc4 (w, c))) (surf j) u x) ∨
       (∃ u ∈ Metric.closedBall (0 : Euc 2) 2, FM (euc2ProdToEuc4 (u, c)) ∈ Z))} ∪
    ({(0 : Euc 2)} ∪ S_forb)
  have hBad_vol : MeasureTheory.volume Bad = 0 :=
    MeasureTheory.measure_union_null (MeasureTheory.measure_union_null hvolP hvolM) hforb_vol
  have hball_ne : MeasureTheory.volume (Metric.ball (0 : Euc 2) η₀) ≠ 0 :=
    Metric.isOpen_ball.measure_ne_zero MeasureTheory.volume (Metric.nonempty_ball.mpr hη₀_pos)
  obtain ⟨c, hc_ball, hc_notBad⟩ := Set.not_subset.mp fun hsub => hball_ne (MeasureTheory.measure_mono_null hsub hBad_vol)
  have hc_lt_η0 : ‖c‖ < η₀ := by simpa [Metric.mem_ball, dist_zero_right] using hc_ball
  have hc_lt_η : ‖c‖ < η := lt_of_lt_of_le hc_lt_η0 (((min_le_left _ _).trans hηP_le).trans (min_le_left _ _))
  have hc_le1 : ‖c‖ ≤ 1 := (lt_of_lt_of_le hc_lt_η0 (((min_le_left _ _).trans hηP_le).trans (min_le_right _ _))).le
  let cD : ClosedD2 := ⟨c, mem_closedBall_zero_iff.mpr hc_le1⟩
  refine ⟨cD, fun h0 => hc_notBad (Or.inr (Or.inl h0)), hc_lt_η, fun hf => hc_notBad (Or.inr (Or.inr hf)), ?_, ?_⟩
  · intro j y x hx
    by_cases hEq : G.extMap (sphereLocalParam4D y (sphereLocalCoord4D y), c) = surf j x
    · by_cases hz : 0 ≤ y.1 2
      · by_contra hnot
        apply hc_notBad; left; left
        have hlc : sphereLocalCoord4D y = sphereUPlus y := by unfold sphereLocalCoord4D sphereUPlus; simp [hz]
        have hlp : sphereLocalParam4D y = sphereS2HemispherePlus := by funext u; unfold sphereLocalParam4D; simp [hz]
        refine ⟨Metric.ball_subset_ball (min_le_left _ _) hc_ball, Or.inl ⟨j, sphereUPlus y,
          mem_closedBall_zero_iff.mpr (norm_sphereUPlus_le_two (by linarith)), x, hx, ?_, ?_⟩⟩
        · simpa [FP, euc4ToEuc2Prod_euc2ProdToEuc4, hlc, hlp] using hEq
        · simpa [FP, euc4ToEuc2Prod_euc2ProdToEuc4, hlc, hlp] using hnot
      · by_contra hnot
        apply hc_notBad; left; right
        have hlt : y.1 2 < 0 := not_le.mp hz
        have hlc : sphereLocalCoord4D y = sphereUMinus y := by unfold sphereLocalCoord4D sphereUMinus; simp [hz]
        have hlp : sphereLocalParam4D y = sphereS2HemisphereMinusOriented := by funext u; unfold sphereLocalParam4D; simp [hz]
        have huminus_le : ‖sphereUMinus y‖ ≤ 2 := by
          have hsq := sphereS2_coord_sq_sum y
          have hnsq : ‖sphereUMinus y‖ ^ 2 ≤ 4 := by
            unfold sphereUMinus; rw [norm_sq_toLp2, neg_sq]
            have h1m : 1 ≤ 1 - y.1 2 := by linarith
            have hnum : y.1 0 ^ 2 + y.1 1 ^ 2 = (1 - y.1 2) * (1 + y.1 2) := by linarith
            have hle : (y.1 0 / (1 - y.1 2)) ^ 2 + (y.1 1 / (1 - y.1 2)) ^ 2 = (1 + y.1 2) / (1 - y.1 2) := by
              field_simp [(by linarith : 1 - y.1 2 ≠ 0)]; linarith
            rw [hle, div_le_iff₀ (by linarith : 0 < 1 - y.1 2)]; linarith
          nlinarith [norm_nonneg (sphereUMinus y)]
        refine ⟨Metric.ball_subset_ball (min_le_right _ _) hc_ball, Or.inl ⟨j, sphereUMinus y,
          mem_closedBall_zero_iff.mpr huminus_le, x, hx, ?_, ?_⟩⟩
        · simpa [FM, euc4ToEuc2Prod_euc2ProdToEuc4, hlc, hlp] using hEq
        · simpa [FM, euc4ToEuc2Prod_euc2ProdToEuc4, hlc, hlp] using hnot
    · exact fun h => absurd h hEq
  · intro y hyZ
    have hyZ' : G.extMap (y.1, c) ∈ Z := by rwa [G.extMap_eq y cD]
    by_cases hz : 0 ≤ y.1 2
    · apply hc_notBad; left; left
      refine ⟨Metric.ball_subset_ball (min_le_left _ _) hc_ball, Or.inr ⟨sphereUPlus y,
        mem_closedBall_zero_iff.mpr (norm_sphereUPlus_le_two (by linarith)), ?_⟩⟩
      simpa [FP, euc4ToEuc2Prod_euc2ProdToEuc4, sphereS2HemispherePlus_uPlus (y := y) (by linarith)] using hyZ'
    · apply hc_notBad; left; right
      have hlt : y.1 2 < 0 := not_le.mp hz
      have huminus_le : ‖sphereUMinus y‖ ≤ 2 := by
        have hsq := sphereS2_coord_sq_sum y
        have hnsq : ‖sphereUMinus y‖ ^ 2 ≤ 4 := by
          unfold sphereUMinus; rw [norm_sq_toLp2, neg_sq]
          have hle : (y.1 0 / (1 - y.1 2)) ^ 2 + (y.1 1 / (1 - y.1 2)) ^ 2 = (1 + y.1 2) / (1 - y.1 2) := by
            field_simp [(by linarith : 1 - y.1 2 ≠ 0)]; linarith
          rw [hle, div_le_iff₀ (by linarith : 0 < 1 - y.1 2)]; linarith
        nlinarith [norm_nonneg (sphereUMinus y)]
      refine ⟨Metric.ball_subset_ball (min_le_right _ _) hc_ball, Or.inr ⟨sphereUMinus y,
        mem_closedBall_zero_iff.mpr huminus_le, ?_⟩⟩
      simpa [FM, euc4ToEuc2Prod_euc2ProdToEuc4, sphereS2HemisphereMinusOriented_uMinus (y := y) (by linarith)] using hyZ'

lemma swarmW14_finset_fold_min_pos {α : Type*} [Fintype α] (ε₀ : ℝ) (f : α → ℝ)
    (hε₀ : 0 < ε₀) (hf : ∀ i, 0 < f i) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₀ ∧ ∀ i, ε ≤ f i := by
  classical
  have hgen : ∀ s : Finset α,
      0 < s.fold min ε₀ f ∧ s.fold min ε₀ f ≤ ε₀ ∧ ∀ i ∈ s, s.fold min ε₀ f ≤ f i := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · simp [hε₀]
    · intro a s ha ⟨hpos, hle0, hles⟩
      rw [Finset.fold_insert ha]
      refine ⟨lt_min (hf a) hpos, (min_le_right _ _).trans hle0, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (hles i his)
  obtain ⟨h1, h2, h3⟩ := hgen Finset.univ
  exact ⟨Finset.univ.fold min ε₀ f, h1, h2, fun i => h3 i (Finset.mem_univ i)⟩

lemma swarmW14_locallyFinite_reindex {X α β : Type*} [TopologicalSpace X]
    {U : β → Set X} (hU : LocallyFinite U) {f : α → β} (hfib : ∀ b, {a : α | f a = b}.Finite) :
    LocallyFinite (fun a : α => U (f a)) := fun x => by
  obtain ⟨V, hV, hfin⟩ := hU x
  refine ⟨V, hV, (hfin.biUnion fun b _ => hfib b).subset ?_⟩
  intro a ha; exact Set.mem_iUnion₂.mpr ⟨f a, ha, rfl⟩

lemma swarmW14_append_point_discs {N : ℕ} (E : Fin N → EmbeddedDisc2D)
    (hE_sub : ∀ r, (E r).disc ⊆ OpenD2)
    (hE_pw : Pairwise fun r₁ r₂ => Disjoint (E r₁).disc (E r₂).disc)
    {p₁ p₂ : Euc 2} (hp₁_E : ∀ r, p₁ ∉ (E r).disc) (hp₂_E : ∀ r, p₂ ∉ (E r).disc)
    {Q : Set (Euc 2)} (hQ_fin : Q.Finite) (hQ_open : Q ⊆ OpenD2)
    (hQ_E : ∀ q ∈ Q, ∀ r, q ∉ (E r).disc) (hp₁_Q : p₁ ∉ Q) (hp₂_Q : p₂ ∉ Q) :
    ∃ (M_q : ℕ) (D_obs : Fin (N + M_q) → EmbeddedDisc2D),
      (∀ r, (D_obs r).disc ⊆ OpenD2) ∧
      (Pairwise fun r₁ r₂ => Disjoint (D_obs r₁).disc (D_obs r₂).disc) ∧
      (∀ r, p₁ ∉ (D_obs r).disc ∧ p₂ ∉ (D_obs r).disc) ∧
      (∀ r : Fin N, (E r).disc ⊆ (D_obs (Fin.castAdd M_q r)).disc) ∧
      (∀ q ∈ Q, ∃ r : Fin (N + M_q), q ∈ (D_obs r).disc) := by
  classical
  let _ : Fintype Q := hQ_fin.fintype
  let M_q := Fintype.card Q
  let eqQ : Fin M_q ≃ Q := (Fintype.equivFin Q).symm
  have hE_cl : IsClosed (⋃ r : Fin N, (E r).disc) :=
    isClosed_iUnion_of_finite fun r =>
      ((isCompact_closedBall (0 : Euc 2) 1).image_of_continuousOn
        ((E r).cd_φ.continuousOn.mono (Metric.closedBall_subset_ball (by norm_num)))).isClosed
  let U_safe : Set (Euc 2) := OpenD2 ∩ (⋃ r : Fin N, (E r).disc)ᶜ ∩ ({p₁, p₂} : Set (Euc 2))ᶜ
  have hUs_open : IsOpen U_safe :=
    (Metric.isOpen_ball.inter hE_cl.isOpen_compl).inter
      ((isClosed_singleton.union isClosed_singleton).isOpen_compl)
  have hrad_each : ∀ j : Fin M_q, ∃ r > 0, Metric.closedBall (eqQ j).1 r ⊆ U_safe := fun j => by
    have hj_mem : (eqQ j).1 ∈ U_safe := ⟨⟨hQ_open (eqQ j).2, fun h => by
      obtain ⟨r, hr⟩ := mem_iUnion.mp h; exact hQ_E _ (eqQ j).2 r hr⟩,
      fun h => by rcases h with h | h <;> [exact hp₁_Q (h ▸ (eqQ j).2); exact hp₂_Q (h ▸ (eqQ j).2)]⟩
    obtain ⟨r0, hr0, hr0_sub⟩ := Metric.isOpen_iff.mp hUs_open (eqQ j).1 hj_mem
    exact ⟨r0 / 2, by positivity, (Metric.closedBall_subset_ball (by linarith)).trans hr0_sub⟩
  choose rad hrad_pos hrad_sub using hrad_each
  let sepFn : Fin M_q × Fin M_q → ℝ := fun p =>
    if p.1 = p.2 then 1 else dist (eqQ p.1).1 (eqQ p.2).1 / 3
  have hsep_pos : ∀ p, 0 < sepFn p := fun p => by
    dsimp only [sepFn]; split_ifs with h
    · exact zero_lt_one
    · exact div_pos (dist_pos.mpr fun heq => h (eqQ.injective (Subtype.ext heq))) (by norm_num)
  obtain ⟨r_sep, hr_sep_pos, _, hr_sep_le⟩ := swarmW14_finset_fold_min_pos 1 sepFn zero_lt_one hsep_pos
  obtain ⟨r_u, hr_u_pos, hr_u_le_sep, hr_u_le_rad⟩ :=
    swarmW14_finset_fold_min_pos r_sep rad hr_sep_pos hrad_pos
  let ballDisc : Fin M_q → EmbeddedDisc2D := fun j =>
    EmbeddedDisc2D.ofGlobalDiffeoEllipse (Homeomorph.refl (Euc 2)) contDiff_id contDiff_id
      (eqQ j).1 hr_u_pos hr_u_pos
  have hball_eq : ∀ j : Fin M_q, (ballDisc j).disc = Metric.closedBall (eqQ j).1 r_u := fun j => by
    ext x; constructor
    · rintro ⟨u, hu, rfl⟩
      rw [Metric.mem_closedBall, dist_eq_norm]
      change ‖(eqQ j).1 + WithLp.toLp 2 ![r_u * u 0, r_u * u 1] - (eqQ j).1‖ ≤ r_u
      rw [add_sub_cancel_left]
      have hvec : (WithLp.toLp 2 ![r_u * u 0, r_u * u 1] : Euc 2) = r_u • u := by ext i; fin_cases i <;> simp
      rw [hvec, norm_smul, Real.norm_of_nonneg hr_u_pos.le]; nlinarith [mem_closedBall_zero_iff.mp hu]
    · intro hx
      refine ⟨r_u⁻¹ • (x - (eqQ j).1), mem_closedBall_zero_iff.mpr ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_u_pos.le), inv_mul_eq_div, div_le_one hr_u_pos]
        simpa [Metric.mem_closedBall, dist_eq_norm] using hx
      · change (eqQ j).1 + WithLp.toLp 2 ![r_u * (r_u⁻¹ * (x - (eqQ j).1) 0),
          r_u * (r_u⁻¹ * (x - (eqQ j).1) 1)] = x
        ext i; fin_cases i <;> simp [← mul_assoc, mul_inv_cancel₀ hr_u_pos.ne']
  let D_obs : Fin (N + M_q) → EmbeddedDisc2D := Fin.addCases E ballDisc
  have hball_safe : ∀ j : Fin M_q, (ballDisc j).disc ⊆ U_safe := fun j => by
    rw [hball_eq j]; exact (Metric.closedBall_subset_closedBall (hr_u_le_rad j)).trans (hrad_sub j)
  refine ⟨M_q, D_obs, ?_, ?_, ?_, ?_, ?_⟩
  · intro r; refine Fin.addCases (fun i => ?_) (fun j => ?_) r
    · simp only [D_obs, Fin.addCases_left]; exact hE_sub i
    · simp only [D_obs, Fin.addCases_right]; exact fun x hx => (hball_safe j hx).1.1
  · intro r₁ r₂ hne
    refine Fin.addCases (fun i₁ => Fin.addCases (fun i₂ => ?_) (fun j₂ => ?_) r₂)
      (fun j₁ => Fin.addCases (fun i₂ => ?_) (fun j₂ => ?_) r₂) r₁ hne
    · intro h; simp only [D_obs, Fin.addCases_left]; exact hE_pw (fun he => h (by subst he; rfl))
    · intro _; simp only [D_obs, Fin.addCases_left, Fin.addCases_right]
      exact Set.disjoint_left.mpr fun x h1 h2 => (hball_safe j₂ h2).1.2 (mem_iUnion.mpr ⟨i₁, h1⟩)
    · intro _; simp only [D_obs, Fin.addCases_left, Fin.addCases_right]
      exact Set.disjoint_left.mpr fun x h1 h2 => (hball_safe j₁ h1).1.2 (mem_iUnion.mpr ⟨i₂, h2⟩)
    · intro h; simp only [D_obs, Fin.addCases_right]; rw [hball_eq j₁, hball_eq j₂]
      have hne' : j₁ ≠ j₂ := fun he => h (by subst he; rfl)
      rw [Set.disjoint_left]; intro x hx1 hx2
      have hd := dist_triangle (eqQ j₁).1 x (eqQ j₂).1; rw [dist_comm (eqQ j₁).1 x] at hd
      have h1 : dist x (eqQ j₁).1 ≤ r_u := Metric.mem_closedBall.mp hx1
      have h2 : dist x (eqQ j₂).1 ≤ r_u := Metric.mem_closedBall.mp hx2
      have h3 : r_u ≤ dist (eqQ j₁).1 (eqQ j₂).1 / 3 := by
        simpa [sepFn, hne'] using hr_u_le_sep.trans (hr_sep_le (j₁, j₂))
      have hpos : 0 < dist (eqQ j₁).1 (eqQ j₂).1 :=
        dist_pos.mpr fun heq => hne' (eqQ.injective (Subtype.ext heq))
      linarith
  · intro r; refine Fin.addCases (fun i => ?_) (fun j => ?_) r
    · simp only [D_obs, Fin.addCases_left]; exact ⟨hp₁_E i, hp₂_E i⟩
    · simp only [D_obs, Fin.addCases_right]
      exact ⟨fun h => (hball_safe j h).2 (Or.inl rfl), fun h => (hball_safe j h).2 (Or.inr rfl)⟩
  · intro r; simp only [D_obs, Fin.addCases_left]; exact subset_rfl
  · intro q hq; refine ⟨Fin.natAdd N (eqQ.symm ⟨q, hq⟩), ?_⟩
    simp only [D_obs, Fin.addCases_right, hball_eq, Equiv.apply_symm_apply]
    exact Metric.mem_closedBall_self hr_u_pos.le

lemma swarmW14_countable_of_pairwise_disjoint_charts
    {κ : Type} (C : κ → SmoothChart4D M K)
    (hpw : Pairwise fun k l => Disjoint (C k).imgBall (C l).imgBall) :
    Countable κ := by
  have hne : ∀ k, ((C k).imgOpenBall).Nonempty := fun k =>
    ⟨(C k).e.symm (C k).center, (C k).center, Metric.mem_ball_self (C k).radius_pos, rfl⟩
  have hsub : ∀ k, (C k).imgOpenBall ⊆ (C k).imgBall := fun k => Set.image_mono Metric.ball_subset_closedBall
  have hopen : ∀ k, IsOpen ((C k).imgOpenBall) := fun k => by
    have heq : (C k).imgOpenBall = (C k).e.source ∩ (C k).e ⁻¹' Metric.ball (C k).center (C k).radius := by
      ext m; constructor
      · rintro ⟨z, hz, rfl⟩
        have hzt : z ∈ (C k).e.target := (C k).closedBall_subset_target (Metric.ball_subset_closedBall hz)
        exact ⟨(C k).e.map_target hzt, by change (C k).e ((C k).e.symm z) ∈ Metric.ball (C k).center (C k).radius; rwa [(C k).e.right_inv hzt]⟩
      · rintro ⟨hms, hmb⟩; exact ⟨(C k).e m, hmb, (C k).e.left_inv hms⟩
    rw [heq]; exact (C k).e.continuousOn.isOpen_inter_preimage (C k).e.open_source Metric.isOpen_ball
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense M
  have hpick : ∀ k : κ, ∃ d : D, d.1 ∈ (C k).imgOpenBall := fun k => by
    obtain ⟨m, hmO, hmD⟩ := hD_dense.inter_open_nonempty _ (hopen k) (hne k)
    exact ⟨⟨m, hmD⟩, hmO⟩
  choose f hf using hpick
  have hf_inj : Function.Injective f := fun k l hkl => by
    by_contra hne'
    exact Set.disjoint_left.mp (hpw hne') (hsub k (hf k)) (hsub l (hkl ▸ hf l))
  have : Countable D := hD_cnt.to_subtype
  exact Function.Injective.countable hf_inj

end GenericSpherePushoff

end Poincare4DModern.Core
