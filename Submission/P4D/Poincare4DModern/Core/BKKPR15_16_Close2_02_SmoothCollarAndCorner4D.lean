import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16_Close2_01D_ExcisionHomeo4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16_Close2_01C_CornerChart4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_BoostDiscCollar4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16_A4_CliffordModel4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4PiecePrepared4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Close-2 Part 02: Smooth Twisted Outer Collars, Clean Corner Charts, Lifted Clifford Models & Excision

Connects the Euclidean models from `Close2_01B` (`close2CollarEmbed`), `Close2_01C` (`close2CornerEmbedUnit`),
and `Close2_01D` (`close2_relativeCollarExcision`) to the actual piece-scale Casson disc–disc Whitney family
(`exists_stage3_disc_whitney_family_with_excision_Boost`) and A4's lifted Clifford torus model
(`a4LiftCliffordModel`), discharging unconditionally for EVERY piece-scale Casson family `A`:

1. Clean `C^∞` corner charts `cornerChart k : SmoothTransverseChart ...` at every Whitney corner
   with exact obstacle pullback `PlaneA ∪ PlaneB`, exact `ModelWhitneyQuarter` match with `(W k).Ψ_W`,
   unconditional `ManifoldCliffordTorusData` + `LiftedCliffordModel_A4` (genus-1 punctured Clifford torus,
   puncture disc, and shifted parallel meridians `meridianA`, `meridianB`);
2. Smooth regular `C^∞` outer collars `collarExt k = Φ_col k ∘ topTwistDiffeo (W k).m ∘ close2CollarEmbed (r_e k)`
   producing `b_W k`, `b_W_K k`, `outerCollar k : OuterWhitneyCollar4D (b_W k) (b_W_K k)` with
   `collarExt_smooth`, `collarExt_regular`, `collarExt_eq`, `b_W_pw`, `whitneyPair_in_collar`,
   `outerCollar_small`, `outerCollar_lf`, `outerCollar_pw`, `outerCollar_avoid_bdy`;
3. Unconditional `P1ARelativeCollarExcision` on the ACTUAL smooth outer collars
   `(outerCollar k).collarMap '' outerCollarClosedHalf` via `close2_relativeCollarExcision`;
4. Unconditional disjointness of every lifted Clifford torus body `thickening` and `puncture.framing`
   from `⋃ l, Set.range (outerCollar l).collarMap`;
5. Exact `twistedWhitneyCollarDomain` sheet pullback into `thickModelSheetA'` and `thickModelSheetB`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Stage3MixedWhitneyArcs (stripLine endParam stripClock)
open Poincare4DModern.DiffTop
open scoped Topology Manifold ContDiff unitInterval

/-! ## Section 1: Euclidean Thickening, `boostParabOpen`, `topTwistDiffeo` & `cliffordTubularNhd` Separation -/

section EuclideanGlue

/-- Any `Metric.thickening (r₀ / 16) parabLensBdry4D` lies strictly inside `boostParabOpen r₀ (1 / 4)`
whenever `0 < r₀ ≤ 1 / 4`. -/
lemma close2_thickening_subset_boostParabOpen {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀4 : r₀ ≤ 1 / 4) :
    Metric.thickening (r₀ / 16) parabLensBdry4D ⊆ boostParabOpen r₀ (1 / 4) := by
  intro x hx
  rw [Metric.mem_thickening_iff] at hx
  obtain ⟨q, hq, hdist⟩ := hx
  have hcoord : ∀ i : Fin 4, |x i - q i| < r₀ / 16 := fun i => by
    have hle : |x i - q i| ≤ dist x q := by
      rw [dist_eq_norm]
      simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - q) i
    exact lt_of_le_of_lt hle hdist
  have h0 : |x 0| < r₀ / 16 := by simpa [hq.1] using hcoord 0
  have h3 : |x 3| < r₀ / 16 := by simpa [hq.2.1] using hcoord 3
  have hq1_le : |q 1| ≤ 1 := hq.2.2.1
  have hq1_sq : q 1 ^ 2 ≤ 1 := by rw [← sq_abs (q 1)]; nlinarith only [hq1_le, abs_nonneg (q 1)]
  have hq_rad : boostParabRadius q = 1 := by
    unfold boostParabRadius
    rcases hq.2.2.2 with hF | hG
    · rw [hF, abs_of_nonpos (by linarith only [hq1_sq])]; ring
    · rw [hG, abs_of_nonneg (by linarith only [hq1_sq])]; ring
  have hx1_le : |x 1| < 1 + r₀ / 16 := by
    have htri := abs_sub_abs_le_abs_sub (x 1) (q 1)
    linarith only [htri, hcoord 1, hq1_le]
  have hsum_le : |x 1 + q 1| ≤ 3 := by
    have htri := abs_add_le (x 1) (q 1)
    linarith only [htri, hx1_le, hq1_le, hr₀4]
  have hdiff1 : |x 1 ^ 2 - q 1 ^ 2| ≤ 3 * (r₀ / 16) := by
    rw [show x 1 ^ 2 - q 1 ^ 2 = (x 1 + q 1) * (x 1 - q 1) by ring, abs_mul]
    exact mul_le_mul hsum_le (hcoord 1).le (abs_nonneg _) (by norm_num)
  have hdiff2 : abs (|x 2| - |q 2|) ≤ r₀ / 16 :=
    (abs_abs_sub_abs_le_abs_sub (x 2) (q 2)).trans (hcoord 2).le
  have hR_diff : |boostParabRadius x - 1| ≤ r₀ / 4 := by
    rw [← hq_rad]
    unfold boostParabRadius
    rw [show x 1 ^ 2 + |x 2| - (q 1 ^ 2 + |q 2|) = (x 1 ^ 2 - q 1 ^ 2) + (|x 2| - |q 2|) by ring]
    have htri := abs_add_le (x 1 ^ 2 - q 1 ^ 2) (|x 2| - |q 2|)
    linarith only [htri, hdiff1, hdiff2]
  have hR_lo : 1 / 2 < boostParabRadius x := by
    have := (abs_le.mp hR_diff).1
    linarith only [this, hr₀4]
  have hR_pos : 0 < boostParabRadius x := by linarith only [hR_lo]
  have hInv : |1 - (boostParabRadius x)⁻¹| < (1 + 1 / 4) * (r₀ / 2) := by
    have hEq : 1 - (boostParabRadius x)⁻¹ = (boostParabRadius x - 1) / boostParabRadius x := by
      field_simp [hR_pos.ne']
    rw [hEq, abs_div, abs_of_pos hR_pos, div_lt_iff₀ hR_pos]
    have h1 : |boostParabRadius x - 1| ≤ r₀ / 4 := hR_diff
    nlinarith only [h1, hR_lo, hr₀]
  refine ⟨hR_pos, by linarith only [h0, hr₀], hInv, by linarith only [h3, hr₀]⟩

/-- Scaled corner chart ball `Metric.closedBall 0 5` maps into `Metric.thickening (16 * ε_c) parabLensBdry4D`,
stays in `{1 / 2 ≤ |y 1|}` (so `topTwistDiffeo m` is identically the identity there!), and lands in
`close2CornerUnitDom` when `0 < ε_c ≤ 1 / 64`. -/
lemma close2CornerEmbedUnit_scaled_bounds (side : Bool) {ε_c : ℝ} (hε0 : 0 < ε_c) (hε : ε_c ≤ 1 / 64)
    {z : Euc4} (hz : z ∈ Metric.closedBall (0 : Euc4) 5) :
    ε_c • z ∈ close2CornerUnitDom ∧
    close2CornerEmbedUnit side (ε_c • z) ∈ Metric.thickening (16 * ε_c) parabLensBdry4D ∧
    (1 / 2 : ℝ) ≤ |close2CornerEmbedUnit side (ε_c • z) 1| := by
  rw [mem_closedBall_zero_iff] at hz
  have hc : ∀ i : Fin 4, |z i| ≤ 5 := fun i =>
    (show |z i| ≤ ‖z‖ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z i).trans hz
  have h02 : |z 0 + z 2| ≤ 10 := (abs_add_le (z 0) (z 2)).trans (by linarith only [hc 0, hc 2])
  have hrad_lo : 1 / 2 ≤ 1 - ε_c * (z 0 + z 2) := by
    have h1 := (abs_le.mp h02).2
    nlinarith only [h1, hε0, hε]
  have hmem_dom : ε_c • z ∈ close2CornerUnitDom := by
    change ε_c * z 0 + ε_c * z 2 < 1
    linarith only [hrad_lo]
  have hrt_ge : 1 / 2 ≤ Real.sqrt (1 - (ε_c * z 0 + ε_c * z 2)) := by
    have : (1 / 2 : ℝ) ^ 2 ≤ 1 - (ε_c * z 0 + ε_c * z 2) := by linarith only [hrad_lo]
    exact (Real.le_sqrt (by norm_num) (by linarith only [hrad_lo])).mpr this
  have hy1_abs : 1 / 2 ≤ |close2CornerEmbedUnit side (ε_c • z) 1| := by
    change 1 / 2 ≤ |(if side then (1 : ℝ) else -1) * Real.sqrt (1 - (ε_c * z 0 + ε_c * z 2))|
    cases side <;> simpa [abs_of_nonneg (Real.sqrt_nonneg _)] using hrt_ge
  let q0 : Euc4 := mkEuc4 0 (if side then 1 else -1) 0 0
  have hq0_mem : q0 ∈ parabLensBdry4D := by
    refine ⟨rfl, rfl, ?_, Or.inl ?_⟩
    · cases side <;> norm_num [q0]
    · cases side <;> norm_num [q0]
  have hdist : dist (close2CornerEmbedUnit side (ε_c • z)) q0 < 16 * ε_c := by
    rw [dist_eq_norm]
    have hnsq : ‖close2CornerEmbedUnit side (ε_c • z) - q0‖ ^ 2 < (16 * ε_c) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      have hd0 : (close2CornerEmbedUnit side (ε_c • z) 0 - q0 0) ^ 2 ≤ (5 * ε_c) ^ 2 := by
        change (ε_c * z 3 - 0) ^ 2 ≤ _
        rw [sub_zero, ← sq_abs (ε_c * z 3), abs_mul, abs_of_pos hε0]
        have hle : ε_c * |z 3| ≤ 5 * ε_c := by nlinarith only [hc 3, hε0]
        exact pow_le_pow_left₀ (by positivity) hle 2
      have hd3 : (close2CornerEmbedUnit side (ε_c • z) 3 - q0 3) ^ 2 ≤ (5 * ε_c) ^ 2 := by
        change (ε_c * z 1 - 0) ^ 2 ≤ _
        rw [sub_zero, ← sq_abs (ε_c * z 1), abs_mul, abs_of_pos hε0]
        have hle : ε_c * |z 1| ≤ 5 * ε_c := by nlinarith only [hc 1, hε0]
        exact pow_le_pow_left₀ (by positivity) hle 2
      have hd2 : (close2CornerEmbedUnit side (ε_c • z) 2 - q0 2) ^ 2 ≤ (10 * ε_c) ^ 2 := by
        change (ε_c * z 2 - ε_c * z 0 - 0) ^ 2 ≤ _
        rw [sub_zero, show ε_c * z 2 - ε_c * z 0 = ε_c * (z 2 - z 0) by ring, ← sq_abs, abs_mul,
          abs_of_pos hε0]
        have h20 : |z 2 - z 0| ≤ 10 := (abs_sub (z 2) (z 0)).trans (by linarith only [hc 2, hc 0])
        have hle : ε_c * |z 2 - z 0| ≤ 10 * ε_c := by nlinarith only [h20, hε0]
        exact pow_le_pow_left₀ (by positivity) hle 2
      have hd1 : (close2CornerEmbedUnit side (ε_c • z) 1 - q0 1) ^ 2 ≤ (10 * ε_c) ^ 2 := by
        set r := Real.sqrt (1 - (ε_c * z 0 + ε_c * z 2))
        have hr_sq : r ^ 2 = 1 - (ε_c * z 0 + ε_c * z 2) := Real.sq_sqrt (by linarith only [hrad_lo])
        have hr_ge : 0 ≤ r := Real.sqrt_nonneg _
        have hEq : (close2CornerEmbedUnit side (ε_c • z) 1 - q0 1) ^ 2 = (r - 1) ^ 2 := by
          change ((if side then (1 : ℝ) else -1) * r - (if side then 1 else -1)) ^ 2 = _
          cases side <;> simp; ring
        rw [hEq]
        have hfac : (r - 1) * (r + 1) = -(ε_c * (z 0 + z 2)) := by nlinarith only [hr_sq]
        have hr1_pos : 0 < r + 1 := by linarith only [hr_ge]
        have h1 : |r - 1| * (r + 1) = ε_c * |z 0 + z 2| := by
          have := congrArg abs hfac
          rw [abs_mul, abs_of_pos hr1_pos, abs_neg, abs_mul, abs_of_pos hε0] at this
          exact this
        have hle : |r - 1| ≤ 10 * ε_c := by
          have h2 : |r - 1| * 1 ≤ |r - 1| * (r + 1) :=
            mul_le_mul_of_nonneg_left (by linarith only [hr_ge]) (abs_nonneg _)
          nlinarith only [h1, h2, h02, hε0]
        rw [← sq_abs (r - 1)]
        nlinarith only [hle, abs_nonneg (r - 1), hε0]
      nlinarith only [hd0, hd1, hd2, hd3, sq_pos_of_pos hε0]
    nlinarith only [hnsq, norm_nonneg (close2CornerEmbedUnit side (ε_c • z) - q0), hε0]
  exact ⟨hmem_dom, Metric.mem_thickening_iff.mpr ⟨q0, hq0_mem, hdist⟩, hy1_abs⟩

/-- **Full Tubular Neighborhood Clearance for `cliffordTubularNhd 1`**:
Every point `z ∈ DiffTop.cliffordTubularNhd 1` maps under `close2CornerEmbedUnit side (ε_c • z)`
to distance `≥ ε_c / 8` from `parabLensBdry4D` (for all `0 < ε_c ≤ 1 / 16`), regardless of signs! -/
theorem close2CornerEmbedUnit_dist_parabLensBdry4D_of_tubNhd (side : Bool)
    {ε_c : ℝ} (hε0 : 0 < ε_c) (hε : ε_c ≤ 1 / 16)
    {z : Euc4} (hz : z ∈ DiffTop.cliffordTubularNhd 1)
    {q : Euc4} (hq : q ∈ parabLensBdry4D) :
    ε_c / 8 ≤ dist (close2CornerEmbedUnit side (ε_c • z)) q := by
  have htub : (Real.sqrt (z 0 ^ 2 + z 1 ^ 2) - 1) ^ 2 +
      (Real.sqrt (z 2 ^ 2 + z 3 ^ 2) - 1) ^ 2 < (1 / 2 : ℝ) ^ 2 := hz
  have hr1_lo : 1 / 2 < Real.sqrt (z 0 ^ 2 + z 1 ^ 2) := by
    have : (Real.sqrt (z 0 ^ 2 + z 1 ^ 2) - 1) ^ 2 < (1 / 2 : ℝ) ^ 2 := by nlinarith only [htub, sq_nonneg (Real.sqrt (z 2 ^ 2 + z 3 ^ 2) - 1)]
    nlinarith only [this]
  have hr1_hi : Real.sqrt (z 0 ^ 2 + z 1 ^ 2) < 3 / 2 := by
    have : (Real.sqrt (z 0 ^ 2 + z 1 ^ 2) - 1) ^ 2 < (1 / 2 : ℝ) ^ 2 := by nlinarith only [htub, sq_nonneg (Real.sqrt (z 2 ^ 2 + z 3 ^ 2) - 1)]
    nlinarith only [this]
  have hr2_lo : 1 / 2 < Real.sqrt (z 2 ^ 2 + z 3 ^ 2) := by
    have : (Real.sqrt (z 2 ^ 2 + z 3 ^ 2) - 1) ^ 2 < (1 / 2 : ℝ) ^ 2 := by nlinarith only [htub, sq_nonneg (Real.sqrt (z 0 ^ 2 + z 1 ^ 2) - 1)]
    nlinarith only [this]
  have hr2_hi : Real.sqrt (z 2 ^ 2 + z 3 ^ 2) < 3 / 2 := by
    have : (Real.sqrt (z 2 ^ 2 + z 3 ^ 2) - 1) ^ 2 < (1 / 2 : ℝ) ^ 2 := by nlinarith only [htub, sq_nonneg (Real.sqrt (z 0 ^ 2 + z 1 ^ 2) - 1)]
    nlinarith only [this]
  have hsq1_lo : (1 / 2 : ℝ) ^ 2 < z 0 ^ 2 + z 1 ^ 2 := by
    have := Real.sq_sqrt (show 0 ≤ z 0 ^ 2 + z 1 ^ 2 by positivity)
    nlinarith only [hr1_lo, this]
  have hsq1_hi : z 0 ^ 2 + z 1 ^ 2 < (3 / 2 : ℝ) ^ 2 := by
    have := Real.sq_sqrt (show 0 ≤ z 0 ^ 2 + z 1 ^ 2 by positivity)
    nlinarith only [hr1_hi, this, Real.sqrt_nonneg (z 0 ^ 2 + z 1 ^ 2)]
  have hsq2_lo : (1 / 2 : ℝ) ^ 2 < z 2 ^ 2 + z 3 ^ 2 := by
    have := Real.sq_sqrt (show 0 ≤ z 2 ^ 2 + z 3 ^ 2 by positivity)
    nlinarith only [hr2_lo, this]
  have hsq2_hi : z 2 ^ 2 + z 3 ^ 2 < (3 / 2 : ℝ) ^ 2 := by
    have := Real.sq_sqrt (show 0 ≤ z 2 ^ 2 + z 3 ^ 2 by positivity)
    nlinarith only [hr2_hi, this, Real.sqrt_nonneg (z 2 ^ 2 + z 3 ^ 2)]
  have hz0_hi : |z 0| < 3 / 2 := by
    nlinarith only [hsq1_hi, sq_nonneg (z 1), sq_abs (z 0), abs_nonneg (z 0)]
  have hz2_hi : |z 2| < 3 / 2 := by
    nlinarith only [hsq2_hi, sq_nonneg (z 3), sq_abs (z 2), abs_nonneg (z 2)]
  have hrad_nn : 0 ≤ 1 - (ε_c * z 0 + ε_c * z 2) := by
    have h1 := (abs_lt.mp hz0_hi).2; have h2 := (abs_lt.mp hz2_hi).2
    nlinarith only [h1, h2, hε0, hε]
  set y := close2CornerEmbedUnit side (ε_c • z)
  have hy0 : y 0 = ε_c * z 3 := rfl
  have hy2 : y 2 = ε_c * (z 2 - z 0) := by change ε_c * z 2 - ε_c * z 0 = _; ring
  have hy3 : y 3 = ε_c * z 1 := rfl
  have hy1_sq : y 1 ^ 2 = 1 - ε_c * (z 0 + z 2) := by
    change ((if side then (1 : ℝ) else -1) * Real.sqrt (1 - (ε_c * z 0 + ε_c * z 2))) ^ 2 = _
    cases side <;> simp [Real.sq_sqrt hrad_nn] <;> ring
  have hcoord : ∀ i : Fin 4, |y i - q i| ≤ dist y q := fun i => by
    rw [dist_eq_norm]
    simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (y - q) i
  by_cases h1 : 1 / 4 ≤ |z 1|
  · have hq3 : q 3 = 0 := hq.2.1
    have := hcoord 3
    rw [hy3, hq3, sub_zero, abs_mul, abs_of_pos hε0] at this
    nlinarith only [this, h1, hε0]
  · by_cases h3 : 1 / 4 ≤ |z 3|
    · have hq0 : q 0 = 0 := hq.1
      have := hcoord 0
      rw [hy0, hq0, sub_zero, abs_mul, abs_of_pos hε0] at this
      nlinarith only [this, h3, hε0]
    · push Not at h1 h3
      have hz0_ge : 1 / 4 ≤ |z 0| := by
        have h1s : z 1 ^ 2 < (1 / 4 : ℝ) ^ 2 := by rw [← sq_abs (z 1)]; nlinarith only [h1, abs_nonneg (z 1)]
        have : (1 / 4 : ℝ) ^ 2 ≤ z 0 ^ 2 := by nlinarith only [hsq1_lo, h1s]
        rw [← sq_abs (z 0)] at this; nlinarith only [this, abs_nonneg (z 0)]
      have hz2_ge : 1 / 4 ≤ |z 2| := by
        have h3s : z 3 ^ 2 < (1 / 4 : ℝ) ^ 2 := by rw [← sq_abs (z 3)]; nlinarith only [h3, abs_nonneg (z 3)]
        have : (1 / 4 : ℝ) ^ 2 ≤ z 2 ^ 2 := by nlinarith only [hsq2_lo, h3s]
        rw [← sq_abs (z 2)] at this; nlinarith only [this, abs_nonneg (z 2)]
      have hy1_le : |y 1| ≤ 2 := by
        have hlo1 := (abs_lt.mp hz0_hi).1; have hlo2 := (abs_lt.mp hz2_hi).1
        have : y 1 ^ 2 ≤ 4 := by rw [hy1_sq]; nlinarith only [hlo1, hlo2, hε0, hε]
        rw [← sq_abs (y 1)] at this; nlinarith only [this, abs_nonneg (y 1)]
      have hsum_le : |y 1 + q 1| ≤ 3 :=
        (abs_add_le (y 1) (q 1)).trans (by linarith only [hy1_le, hq.2.2.1])
      have hsq_diff : |y 1 ^ 2 - q 1 ^ 2| ≤ 3 * dist y q := by
        rw [show y 1 ^ 2 - q 1 ^ 2 = (y 1 + q 1) * (y 1 - q 1) by ring, abs_mul]
        exact mul_le_mul hsum_le (hcoord 1) (abs_nonneg _) (by norm_num)
      rcases hq.2.2.2 with hqF | hqG
      · have hEq : 2 * ε_c * z 2 = (y 2 - q 2) - (y 1 ^ 2 - q 1 ^ 2) := by
          rw [hy2, hy1_sq, hqF]; ring
        have hab : 2 * ε_c * |z 2| ≤ |y 2 - q 2| + |y 1 ^ 2 - q 1 ^ 2| := by
          have := congrArg abs hEq
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hε0] at this
          exact this.le.trans (abs_sub _ _)
        have hc2 := hcoord 2
        nlinarith only [hab, hsq_diff, hc2, hz2_ge, hε0]
      · have hEq : 2 * ε_c * z 0 = -(y 2 - q 2) - (y 1 ^ 2 - q 1 ^ 2) := by
          rw [hy2, hy1_sq, hqG]; ring
        have hab : 2 * ε_c * |z 0| ≤ |y 2 - q 2| + |y 1 ^ 2 - q 1 ^ 2| := by
          have := congrArg abs hEq
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hε0] at this
          exact this.le.trans ((abs_sub _ _).trans (by rw [abs_neg]))
        have hc2 := hcoord 2
        nlinarith only [hab, hsq_diff, hc2, hz0_ge, hε0]

theorem close2CornerEmbedUnit_tubNhd_disjoint_thickening (side : Bool)
    {ε_c r_e : ℝ} (hε0 : 0 < ε_c) (hε : ε_c ≤ 1 / 16) (hr : r_e < ε_c / 8) :
    Disjoint (close2CornerEmbedUnit side '' ((fun z : Euc4 => ε_c • z) '' DiffTop.cliffordTubularNhd 1))
      (Metric.thickening r_e parabLensBdry4D) := by
  rw [Set.disjoint_left]
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩ hmem
  rw [Metric.mem_thickening_iff] at hmem
  obtain ⟨q, hq, hlt⟩ := hmem
  linarith [close2CornerEmbedUnit_dist_parabLensBdry4D_of_tubNhd side hε0 hε hz hq, hlt]

/-- On a thickening where `topTwistDiffeo (-m)` is left inverse to `topTwistDiffeo m`,
`topTwistDiffeo m` preserves `parabSheetF`, `parabSheetG`, and their union identically. -/
lemma close2_topTwistDiffeo_mem_parabSheetF_iff (m : ℤ) {z : Euc4}
    (hinv : topTwistDiffeo (-m) (topTwistDiffeo m z) = z) :
    topTwistDiffeo m z ∈ Set.range parabSheetF ↔ z ∈ Set.range parabSheetF := by
  constructor
  · rintro ⟨p, hp⟩
    have h := congrArg (topTwistDiffeo (-m)) hp
    rw [hinv, show p = WithLp.toLp 2 ![p 0, p 1] from by ext i; fin_cases i <;> rfl,
      topTwistDiffeo_fixes_parabSheetF] at h
    exact ⟨WithLp.toLp 2 ![p 0, p 1], h⟩
  · rintro ⟨p, rfl⟩
    rw [show p = WithLp.toLp 2 ![p 0, p 1] from by ext i; fin_cases i <;> rfl,
      topTwistDiffeo_fixes_parabSheetF]
    exact ⟨WithLp.toLp 2 ![p 0, p 1], rfl⟩

lemma close2_topTwistDiffeo_mem_parabSheetG_iff (m : ℤ) {z : Euc4}
    (hinv : topTwistDiffeo (-m) (topTwistDiffeo m z) = z) :
    topTwistDiffeo m z ∈ Set.range parabSheetG ↔ z ∈ Set.range parabSheetG := by
  constructor
  · rintro ⟨p, hp⟩
    have h := congrArg (topTwistDiffeo (-m)) hp
    rw [hinv, show p = WithLp.toLp 2 ![p 0, p 1] from by ext i; fin_cases i <;> rfl,
      topTwistDiffeo_fixes_parabSheetG] at h
    exact ⟨WithLp.toLp 2 ![p 0, p 1], h⟩
  · rintro ⟨p, rfl⟩
    rw [show p = WithLp.toLp 2 ![p 0, p 1] from by ext i; fin_cases i <;> rfl,
      topTwistDiffeo_fixes_parabSheetG]
    exact ⟨WithLp.toLp 2 ![p 0, p 1], rfl⟩

lemma close2_topTwistDiffeo_mem_sheets_iff (m : ℤ) {z : Euc4}
    (hinv : topTwistDiffeo (-m) (topTwistDiffeo m z) = z) :
    topTwistDiffeo m z ∈ Set.range parabSheetF ∪ Set.range parabSheetG ↔
      z ∈ Set.range parabSheetF ∪ Set.range parabSheetG :=
  or_congr (close2_topTwistDiffeo_mem_parabSheetF_iff m hinv)
    (close2_topTwistDiffeo_mem_parabSheetG_iff m hinv)

/-- `DiffTop.cliffordTubularNhd 1` lies strictly inside `Metric.ball (0 : Euc4) 4`. -/
lemma close2_cliffordTubularNhd_one_subset_ball4 :
    DiffTop.cliffordTubularNhd 1 ⊆ Metric.ball (0 : Euc4) 4 := by
  intro z hz
  have htub : (Real.sqrt (z 0 ^ 2 + z 1 ^ 2) - 1) ^ 2 +
      (Real.sqrt (z 2 ^ 2 + z 3 ^ 2) - 1) ^ 2 < (1 / 2 : ℝ) ^ 2 := hz
  have hr1 : Real.sqrt (z 0 ^ 2 + z 1 ^ 2) < 3 / 2 := by
    have : (Real.sqrt (z 0 ^ 2 + z 1 ^ 2) - 1) ^ 2 < (1 / 2 : ℝ) ^ 2 := by
      nlinarith only [htub, sq_nonneg (Real.sqrt (z 2 ^ 2 + z 3 ^ 2) - 1)]
    nlinarith only [this]
  have hr2 : Real.sqrt (z 2 ^ 2 + z 3 ^ 2) < 3 / 2 := by
    have : (Real.sqrt (z 2 ^ 2 + z 3 ^ 2) - 1) ^ 2 < (1 / 2 : ℝ) ^ 2 := by
      nlinarith only [htub, sq_nonneg (Real.sqrt (z 0 ^ 2 + z 1 ^ 2) - 1)]
    nlinarith only [this]
  have h1 : z 0 ^ 2 + z 1 ^ 2 < (3 / 2 : ℝ) ^ 2 := by
    have := Real.sq_sqrt (show 0 ≤ z 0 ^ 2 + z 1 ^ 2 by positivity)
    nlinarith only [hr1, this, Real.sqrt_nonneg (z 0 ^ 2 + z 1 ^ 2)]
  have h2 : z 2 ^ 2 + z 3 ^ 2 < (3 / 2 : ℝ) ^ 2 := by
    have := Real.sq_sqrt (show 0 ≤ z 2 ^ 2 + z 3 ^ 2 by positivity)
    nlinarith only [hr2, this, Real.sqrt_nonneg (z 2 ^ 2 + z 3 ^ 2)]
  rw [mem_ball_zero_iff]
  have hsq : ‖z‖ ^ 2 < 4 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith only [h1, h2]
  nlinarith only [hsq, norm_nonneg z]

end EuclideanGlue

/-! ## Section 2: Unconditional Clean Corner Chart, Lifted Clifford Model & Smooth Outer Collar -/

section ManifoldCollarAndCorner

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}

/-- Complete clean corner chart + lifted genus-1 Clifford model + smooth twisted outer collar
bundle for a single disc–disc Whitney pair `k : D.κ` from any clean collar chart `Φ_col` and
framed Whitney disc `W`. -/
structure Close2CollarCornerItem
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (D : Stage3DiscWhitneyArcs_A4 A) (k : D.κ)
    (N_k : Set M) (ρ_c : ℝ) (Φ_col : Euc4 → M)
    (W : FramedWhitneyDiscOnCollar4D r
      (p1aPreparedDiscWhitneyRadius (stage4PieceRadius_A3 η_fill))
      (K ∪ ⋃ i, Set.range (P.boundary i).map) ρ_c Φ_col) where
  ε_c : ℝ
  hε_c_pos : 0 < ε_c
  hε_c_le : ε_c ≤ 1 / 64
  hε_c_ρ : ε_c ≤ ρ_c / 128
  hε_c_strip : ε_c ≤ D.stripRadius k / 128
  cornerChart : SmoothTransverseChart r (stage4PieceRadius_A3 η_fill) K
    (Set.range (A.F (D.pair k).firstDisc).core)
    (Set.range (A.F (D.pair k).secondDisc).core)
    ((A.F (D.pair k).firstDisc).core ((D.pair k).firstPoint true))
  corner_scaledEmbed_eq : ∀ z ∈ Metric.closedBall (0 : Euc4) 4,
    cornerChart.chart.scaledEmbed z = Φ_col (close2CornerEmbedUnit true (ε_c • z))
  corner_imgBall_sub_N : cornerChart.chart.imgBall ⊆ interior N_k
  corner_obstacle_iff : ∀ z ∈ Metric.closedBall (0 : Euc4) 4,
    cornerChart.chart.scaledEmbed z ∈ stage3WhitneyObstacle P A.F ↔
      z ∈ DiffTop.PlaneA ∪ DiffTop.PlaneB
  corner_whitneyQuarter_eq : ∀ z ∈ Metric.closedBall (0 : Euc4) 4,
    z ∈ DiffTop.ModelWhitneyQuarter →
    cornerChart.chart.scaledEmbed z = W.Ψ_W (close2CornerEmbedUnit true (ε_c • z))
  clifford : ManifoldCliffordTorusData cornerChart.chart
  clifford_torus : clifford.torus = cornerChart.chart.scaledEmbed '' DiffTop.CliffordTorus 1
  clifford_capA : clifford.capA = cornerChart.chart.scaledEmbed '' DiffTop.meridionalDiscA 1
  clifford_capB : clifford.capB = cornerChart.chart.scaledEmbed '' DiffTop.meridionalDiscB 1
  lifted : LiftedCliffordModel_A4 cornerChart.chart
    (Set.subset_union_left.trans Set.subset_union_left : K ⊆ stage3WhitneyObstacle P A.F)
  r_e : ℝ
  hr_e_pos : 0 < r_e
  hr_e_le : r_e ≤ 1 / 4
  hr_e_lt_corner : r_e < ε_c / 8
  hr_e_top : r_e ≤ W.r_top
  collarExt : Euc4 → M
  collarExt_def : ∀ z, collarExt z = Φ_col (topTwistDiffeo W.m (close2CollarEmbed r_e z))
  collarExt_smooth : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ collarExt close2CollarDomain
  collarExt_regular : ∀ z ∈ close2CollarDomain,
    Function.Bijective (fderiv ℝ (chartAt Euc4 (collarExt z) ∘ collarExt) z)
  collarExt_injOn : Set.InjOn collarExt close2CollarDomain
  collarExt_sub_N : collarExt '' close2CollarDomain ⊆ interior N_k
  collarExt_eq_W : ∀ z ∈ close2CollarDomain, collarExt z = W.Ψ_W (close2CollarEmbed r_e z)
  collarExt_obstacle_iff : ∀ z ∈ close2CollarDomain,
    collarExt z ∈ stage3WhitneyObstacle P A.F ↔
      close2CollarEmbed r_e z ∈ Set.range parabSheetF ∪ Set.range parabSheetG
  b_W : FramedDiskBoundary M (stage3WhitneyObstacle P A.F)
  b_W_K : FramedDiskBoundary M K
  outerCollar : OuterWhitneyCollar4D b_W b_W_K
  collarExt_eq : ∀ p : outerCollarAnnulus, collarExt (handleToEuc4 p.1) = outerCollar.collarMap p
  pair_in_collar : ∀ s : Bool,
    (A.F (D.pair k).firstDisc).core ((D.pair k).firstPoint s) ∈
      outerCollar.collarMap '' outerCollarClosedHalf
  body_disjoint_collar : Disjoint lifted.model.toThickened.thickening (Set.range outerCollar.collarMap)
  puncture_disjoint_collar : Disjoint (Set.range lifted.puncture.framing) (Set.range outerCollar.collarMap)

/-- Helper: `fderiv` of a composition `c ∘ (f ∘ g)` on `Euc4` is bijective when both factors have
bijective `fderiv`. -/
private lemma bijective_fderiv_comp_euc4 {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {Φ : Euc4 → M} {g : Euc4 → Euc4} {U V : Set Euc4}
    (hU : IsOpen U) (hV : IsOpen V)
    (hΦ : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ V)
    (hg : ContDiffOn ℝ ∞ g U) (hmap : Set.MapsTo g U V)
    (hΦ_bij : ∀ y ∈ V, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ y) ∘ Φ) y))
    (hg_bij : ∀ z ∈ U, Function.Bijective (fderiv ℝ g z))
    {z : Euc4} (hz : z ∈ U) :
    Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ (g z)) ∘ (Φ ∘ g)) z) := by
  have hgz : g z ∈ V := hmap hz
  have hdiff_g : DifferentiableAt ℝ g z := (hg.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hdiff_cΦ : DifferentiableAt ℝ (chartAt Euc4 (Φ (g z)) ∘ Φ) (g z) := by
    have hsrc : Φ (g z) ∈ (chartAt Euc4 (Φ (g z))).source := mem_chart_source Euc4 _
    have hΩ_open : IsOpen (V ∩ Φ ⁻¹' (chartAt Euc4 (Φ (g z))).source) :=
      hΦ.continuousOn.isOpen_inter_preimage hV (chartAt Euc4 (Φ (g z))).open_source
    have hcd : ContDiffOn ℝ ∞ (chartAt Euc4 (Φ (g z)) ∘ Φ)
        (V ∩ Φ ⁻¹' (chartAt Euc4 (Φ (g z))).source) :=
      contMDiffOn_iff_contDiffOn.mp
        ((contMDiffOn_chart (x := Φ (g z))).comp (hΦ.mono Set.inter_subset_left)
          (fun y hy => hy.2))
    exact (hcd.contDiffAt (hΩ_open.mem_nhds ⟨hgz, hsrc⟩)).differentiableAt (by simp)
  have hcomp := hdiff_cΦ.hasFDerivAt.comp z hdiff_g.hasFDerivAt
  have hEq : fderiv ℝ (chartAt Euc4 (Φ (g z)) ∘ (Φ ∘ g)) z =
      (fderiv ℝ (chartAt Euc4 (Φ (g z)) ∘ Φ) (g z)).comp (fderiv ℝ g z) := hcomp.fderiv
  rw [hEq]
  exact (hΦ_bij (g z) hgz).comp (hg_bij z hz)

/-- Explicit `ManifoldCliffordTorusData` with definitional `torus`, `capA`, `capB` for any
`SmoothChart4D` with `4 * C.scale < C.radius`. -/
private theorem close2_exists_manifoldCliffordTorusData
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (C : SmoothChart4D M K) (hR : 4 * C.scale < C.radius) :
    ∃ cl : ManifoldCliffordTorusData C,
      cl.torus = C.scaledEmbed '' DiffTop.CliffordTorus 1 ∧
      cl.capA = C.scaledEmbed '' DiffTop.meridionalDiscA 1 ∧
      cl.capB = C.scaledEmbed '' DiffTop.meridionalDiscB 1 := by
  have hRle : 4 * C.scale ≤ C.radius := hR.le
  have h4lt : (4 : ℝ) < C.radius / C.scale := (lt_div_iff₀ C.scale_pos).mpr hR
  have hSubHomeo : ∀ S : Set Euc4, S ⊆ Metric.closedBall (0 : Euc4) 4 →
      Nonempty (S ≃ₜ (C.scaledEmbed '' S : Set M)) := fun S hS => by
    let f : S → (C.scaledEmbed '' S : Set M) := fun z => ⟨C.scaledEmbed z.1, ⟨z.1, z.2, rfl⟩⟩
    have hf_emb : Topology.IsEmbedding f := by
      rw [← Topology.IsEmbedding.subtypeVal.of_comp_iff]
      have hcomp : (Subtype.val ∘ f : S → M) =
          ((Metric.closedBall (0 : Euc4) 4).domRestrict C.scaledEmbed) ∘
            (fun z : S => ⟨z.1, hS z.2⟩) := rfl
      rw [hcomp]
      refine (C.scaledEmbed_isEmbedding hRle).comp ?_
      rw [← Topology.IsEmbedding.subtypeVal.of_comp_iff]
      exact Topology.IsEmbedding.subtypeVal
    exact ⟨hf_emb.toHomeomorphOfSurjective fun ⟨_, z, hz, hy⟩ => ⟨⟨z, hz⟩, Subtype.ext hy⟩⟩
  have hT_sub : DiffTop.CliffordTorus 1 ⊆ Metric.closedBall (0 : Euc4) 4 := fun z hz => by
    rw [mem_closedBall_zero_iff]
    have hsq : ‖z‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [Real.norm_eq_abs, sq_abs]
      linarith only [hz.1, hz.2]
    nlinarith only [hsq, norm_nonneg z]
  have hN_ball : DiffTop.cliffordTubularNhd 1 ⊆ Metric.ball (0 : Euc4) 4 := close2_cliffordTubularNhd_one_subset_ball4
  have hN_sub : DiffTop.cliffordTubularNhd 1 ⊆ Metric.closedBall (0 : Euc4) 4 :=
    hN_ball.trans Metric.ball_subset_closedBall
  have hA_sub : DiffTop.meridionalDiscA 1 ⊆ Metric.closedBall (0 : Euc4) 4 := fun z hz => by
    rw [mem_closedBall_zero_iff]
    have hsq : ‖z‖ ^ 2 ≤ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [Real.norm_eq_abs, sq_abs]
      nlinarith only [hz.1, hz.2.1, hz.2.2]
    nlinarith only [hsq, norm_nonneg z]
  have hB_sub : DiffTop.meridionalDiscB 1 ⊆ Metric.closedBall (0 : Euc4) 4 := fun z hz => by
    rw [mem_closedBall_zero_iff]
    have hsq : ‖z‖ ^ 2 ≤ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [Real.norm_eq_abs, sq_abs]
      nlinarith only [hz.1, hz.2.1, hz.2.2]
    nlinarith only [hsq, norm_nonneg z]
  obtain ⟨eT_M⟩ := hSubHomeo (DiffTop.CliffordTorus 1) hT_sub
  obtain ⟨eN_M⟩ := hSubHomeo (DiffTop.cliffordTubularNhd 1) hN_sub
  obtain ⟨eA_M⟩ := hSubHomeo (DiffTop.meridionalDiscA 1) hA_sub
  obtain ⟨eB_M⟩ := hSubHomeo (DiffTop.meridionalDiscB 1) hB_sub
  have hT_cpt : IsCompact (DiffTop.CliffordTorus 1) := by
    have : CompactSpace (DiffTop.CliffordTorus 1) :=
      (DiffTop.cliffordTorus_homeomorph_torus zero_lt_one).symm.compactSpace
    exact isCompact_iff_compactSpace.mpr this
  have hA_cpt : IsCompact (DiffTop.meridionalDiscA 1) := by
    have : CompactSpace (DiffTop.meridionalDiscA 1) :=
      (DiffTop.meridionalDiscA_homeomorph_D2 zero_lt_one).symm.compactSpace
    exact isCompact_iff_compactSpace.mpr this
  have hB_cpt : IsCompact (DiffTop.meridionalDiscB 1) := by
    have : CompactSpace (DiffTop.meridionalDiscB 1) :=
      (DiffTop.meridionalDiscB_homeomorph_D2 zero_lt_one).symm.compactSpace
    exact isCompact_iff_compactSpace.mpr this
  have h0_mem : (0 : Euc4) ∈ Metric.closedBall (0 : Euc4) 4 := Metric.mem_closedBall_self (by norm_num)
  have hptA_mem : (WithLp.toLp 2 ![(1 : ℝ), 0, 0, 0] : Euc4) ∈ Metric.closedBall (0 : Euc4) 4 := by
    rw [mem_closedBall_zero_iff]
    have hsq : ‖(WithLp.toLp 2 ![(1 : ℝ), 0, 0, 0] : Euc4)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp
    nlinarith only [hsq, norm_nonneg (WithLp.toLp 2 ![(1 : ℝ), 0, 0, 0] : Euc4)]
  have hptB_mem : (WithLp.toLp 2 ![(0 : ℝ), 0, 1, 0] : Euc4) ∈ Metric.closedBall (0 : Euc4) 4 := by
    rw [mem_closedBall_zero_iff]
    have hsq : ‖(WithLp.toLp 2 ![(0 : ℝ), 0, 1, 0] : Euc4)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp
    nlinarith only [hsq, norm_nonneg (WithLp.toLp 2 ![(0 : ℝ), 0, 1, 0] : Euc4)]
  have hcore_mem : (WithLp.toLp 2 ![(1 : ℝ), 0, 1, 0] : Euc4) ∈ Metric.closedBall (0 : Euc4) 4 := by
    rw [mem_closedBall_zero_iff]
    have hsq : ‖(WithLp.toLp 2 ![(1 : ℝ), 0, 1, 0] : Euc4)‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp; norm_num
    nlinarith only [hsq, norm_nonneg (WithLp.toLp 2 ![(1 : ℝ), 0, 1, 0] : Euc4)]
  refine ⟨{
    torus := C.scaledEmbed '' DiffTop.CliffordTorus 1
    tubNhd := C.scaledEmbed '' DiffTop.cliffordTubularNhd 1
    capA := C.scaledEmbed '' DiffTop.meridionalDiscA 1
    capB := C.scaledEmbed '' DiffTop.meridionalDiscB 1
    sheetA := C.scaledEmbed '' (DiffTop.PlaneA ∩ Metric.closedBall (0 : Euc4) 4)
    sheetB := C.scaledEmbed '' (DiffTop.PlaneB ∩ Metric.closedBall (0 : Euc4) 4)
    whitneySheet := C.scaledEmbed '' (DiffTop.ModelWhitneyQuarter ∩ Metric.closedBall (0 : Euc4) 4)
    ptA := C.scaledEmbed (WithLp.toLp 2 ![1, 0, 0, 0])
    ptB := C.scaledEmbed (WithLp.toLp 2 ![0, 0, 1, 0])
    corePt := C.scaledEmbed (WithLp.toLp 2 ![1, 0, 1, 0])
    torus_subset := Set.image_mono hT_sub
    tubNhd_subset := Set.image_mono hN_sub
    capA_subset := Set.image_mono hA_sub
    capB_subset := Set.image_mono hB_sub
    isCompact_torus := C.scaledEmbed_isCompact hRle hT_sub hT_cpt
    isOpen_tubNhd := C.scaledEmbed_isOpen_of_subset_ball
      (DiffTop.isOpen_cliffordTubularNhd 1) (hN_ball.trans (Metric.ball_subset_ball h4lt.le))
    torus_subset_tubNhd := Set.image_mono (DiffTop.cliffordTorus_subset_tubularNhd zero_lt_one)
    isCompact_capA := C.scaledEmbed_isCompact hRle hA_sub hA_cpt
    isCompact_capB := C.scaledEmbed_isCompact hRle hB_sub hB_cpt
    torus_disjoint_sheets := by
      rw [← Set.image_union]
      exact C.scaledEmbed_disjoint hRle hT_sub (union_subset inter_subset_right inter_subset_right)
        ((DiffTop.cliffordTorus_disjoint_planes zero_lt_one).mono_right
          (union_subset_union inter_subset_left inter_subset_left))
    tubNhd_disjoint_sheets := by
      rw [← Set.image_union]
      exact C.scaledEmbed_disjoint hRle hN_sub (union_subset inter_subset_right inter_subset_right)
        ((DiffTop.cliffordTubularNhd_disjoint_planes zero_lt_one).mono_right
          (union_subset_union inter_subset_left inter_subset_left))
    capA_disjoint_sheetA := C.scaledEmbed_disjoint hRle hA_sub inter_subset_right
      ((DiffTop.meridionalDiscA_disjoint_planeA zero_lt_one).mono_right inter_subset_left)
    capA_inter_sheetB := by
      rw [C.scaledEmbed_image_inter hRle hA_sub inter_subset_right, ← inter_assoc,
        DiffTop.meridionalDiscA_inter_planeB 1, inter_eq_left.mpr (singleton_subset_iff.mpr hptB_mem),
        Set.image_singleton]
    capB_disjoint_sheetB := C.scaledEmbed_disjoint hRle hB_sub inter_subset_right
      ((DiffTop.meridionalDiscB_disjoint_planeB zero_lt_one).mono_right inter_subset_left)
    capB_inter_sheetA := by
      rw [C.scaledEmbed_image_inter hRle hB_sub inter_subset_right, ← inter_assoc,
        DiffTop.meridionalDiscB_inter_planeA 1, inter_eq_left.mpr (singleton_subset_iff.mpr hptA_mem),
        Set.image_singleton]
    capA_inter_capB := by
      rw [C.scaledEmbed_image_inter hRle hA_sub hB_sub, DiffTop.meridionalDiscA_inter_B_eq_pt 1,
        Set.image_singleton]
    sheetA_inter_sheetB := by
      rw [C.scaledEmbed_image_inter hRle inter_subset_right inter_subset_right]
      have hset : (DiffTop.PlaneA ∩ Metric.closedBall (0 : Euc4) 4) ∩
          (DiffTop.PlaneB ∩ Metric.closedBall (0 : Euc4) 4) = {0} := by
        ext z; simp only [mem_inter_iff, mem_singleton_iff]
        constructor
        · rintro ⟨⟨hA, _⟩, ⟨hB, _⟩⟩
          have hz : z ∈ DiffTop.PlaneA ∩ DiffTop.PlaneB := ⟨hA, hB⟩
          rwa [DiffTop.planeA_inter_planeB, mem_singleton_iff] at hz
        · rintro rfl
          have h0 : (0 : Euc4) ∈ DiffTop.PlaneA ∩ DiffTop.PlaneB := by rw [DiffTop.planeA_inter_planeB]; rfl
          exact ⟨⟨h0.1, h0_mem⟩, ⟨h0.2, h0_mem⟩⟩
      rw [hset, Set.image_singleton]
    torus_inter_whitney := by
      rw [C.scaledEmbed_image_inter hRle hT_sub inter_subset_right, ← inter_assoc,
        DiffTop.cliffordTorus_inter_whitney_eq_singleton zero_lt_one,
        inter_eq_left.mpr (singleton_subset_iff.mpr hcore_mem), Set.image_singleton]
    whitney_transverse_det := (DiffTop.cliffordTorus_whitney_transverse zero_lt_one).2.2
    disjoint_K := C.disjoint_K.mono_left (by
      refine union_subset (union_subset (union_subset ?_ ?_) ?_) ?_ <;>
        exact (Set.image_mono (by assumption)).trans (C.scaledEmbed_subset_imgBall hRle))
    torus_homeo := ⟨eT_M.symm.trans (DiffTop.cliffordTorus_homeomorph_torus zero_lt_one)⟩
    tubNhd_homeo := ⟨(eT_M.symm.prodCongr (Homeomorph.refl _)).trans
      ((DiffTop.cliffordTorus_tubular_homeomorph zero_lt_one).trans eN_M)⟩
    capA_homeo := ⟨eA_M.symm.trans (DiffTop.meridionalDiscA_homeomorph_D2 zero_lt_one)⟩
    capB_homeo := ⟨eB_M.symm.trans (DiffTop.meridionalDiscB_homeomorph_D2 zero_lt_one)⟩
  }, rfl, rfl, rfl⟩

/-- **Unconditional Per-Pair Smooth Outer Collar, Clean Corner Chart & Lifted Clifford Constructor**:
Produces `Close2CollarCornerItem` for every Whitney pair `k` from any clean collar chart `Φ_col` and
framed Whitney disc `W`! -/
theorem exists_close2CollarCornerItem
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (D : Stage3DiscWhitneyArcs_A4 A) (k : D.κ) (b : Bool)
    {N_k : Set M} {ρ_c r₀ : ℝ} {Φ_col : Euc4 → M}
    (W : FramedWhitneyDiscOnCollar4D r
      (p1aPreparedDiscWhitneyRadius (stage4PieceRadius_A3 η_fill))
      (K ∪ ⋃ i, Set.range (P.boundary i).map) ρ_c Φ_col)
    (hNsmall : HasControlDiameter r
      (stage3WhitneyLoopRadius (p1aPreparedDiscWhitneyRadius (stage4PieceRadius_A3 η_fill))) N_k)
    (hNavoid : Disjoint N_k ((K ∪ ⋃ i, Set.range (P.boundary i).map) ∪ ⋃ i, Set.range (A.G i).core))
    (hρ0 : 0 < ρ_c) (_hρ1 : ρ_c < 1 / 4)
    (hsm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hinj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hbij : ∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z))
    (hsubN : Φ_col '' Metric.thickening ρ_c parabLensBdry4D ⊆ interior N_k)
    (hF : ∀ s t : ℝ, |s| ≤ 1 + ρ_c / 4 → |t| < ρ_c / 4 →
      Φ_col (parabSheetF (WithLp.toLp 2 ![s, t])) =
        D.orientedFirstStripMap k b (WithLp.toLp 2 ![s, t, (0 : ℝ), 0]))
    (hG : ∀ t s : ℝ, |s| ≤ 1 + ρ_c / 4 → |t| < ρ_c / 4 →
      Φ_col (parabSheetG (WithLp.toLp 2 ![t, s])) =
        D.secondStripMap k (WithLp.toLp 2 ![t, s, (0 : ℝ), 0]))
    (hr₀0 : 0 < r₀) (hr₀4 : r₀ ≤ 1 / 4)
    (hOpen_sub : boostParabOpen r₀ (1 / 4) ⊆ Metric.thickening ρ_c parabLensBdry4D)
    (hMatch : ∀ x ∈ boostParabOpen r₀ (1 / 4),
      Φ_col x ∈ stage3WhitneyObstacle P A.F ↔ x ∈ Set.range parabSheetF ∪ Set.range parabSheetG) :
    Nonempty (Close2CollarCornerItem D k N_k ρ_c Φ_col W) := by
  classical
  -- Step 1: Choose corner scale `ε_c` small enough that `16 * ε_c < min (r₀ / 16) W.r_top` and
  -- `ε_c ≤ min (1 / 64) (min (ρ_c / 16) (D.stripRadius k / 16))`!
  let ε_c : ℝ := min (1 / 64) (min (r₀ / 512) (min (W.r_top / 32) (min (ρ_c / 128) (D.stripRadius k / 128))))
  have hε0 : 0 < ε_c := lt_min (by norm_num) (lt_min (by positivity)
    (lt_min (by linarith [W.hrtop_pos]) (lt_min (by positivity) (by linarith [D.stripRadius_pos k]))))
  have hε64 : ε_c ≤ 1 / 64 := min_le_left _ _
  have hε_r0 : 16 * ε_c < r₀ / 16 := by
    have h1 : ε_c ≤ r₀ / 512 := (min_le_right _ _).trans (min_le_left _ _)
    linarith only [h1, hr₀0]
  have hε_rtop : 16 * ε_c < W.r_top := by
    have h1 : ε_c ≤ W.r_top / 32 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith only [h1, W.hrtop_pos]
  have hε_ρ : 16 * ε_c < ρ_c / 4 := by
    have h1 : ε_c ≤ ρ_c / 128 := (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
    linarith only [h1, hρ0]
  have hε_sr : 16 * ε_c < D.stripRadius k / 4 := by
    have h1 : ε_c ≤ D.stripRadius k / 128 := (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
    linarith only [h1, D.stripRadius_pos k]
  -- Build the corner chart `Φ_cor := Φ_col ∘ close2CornerEmbedUnit true` on `U_cor := ball 0 (5 * ε_c)`!
  let U_cor : Set Euc4 := Metric.ball (0 : Euc4) (5 * ε_c)
  have hU_cor_maps_dom : Set.MapsTo (close2CornerEmbedUnit true) U_cor (Metric.thickening ρ_c parabLensBdry4D) := by
    intro w hw
    have hw_z : ε_c⁻¹ • w ∈ Metric.closedBall (0 : Euc4) 5 := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε0]
      rw [mem_ball_zero_iff] at hw
      exact ((inv_mul_le_iff₀ hε0).mpr (by linarith only [hw])).trans le_rfl
    have hEq : ε_c • (ε_c⁻¹ • w) = w := by rw [smul_smul, mul_inv_cancel₀ hε0.ne', one_smul]
    have hth := (close2CornerEmbedUnit_scaled_bounds true hε0 hε64 hw_z).2.1
    rw [hEq] at hth
    exact hOpen_sub (close2_thickening_subset_boostParabOpen hr₀0 hr₀4
      (Metric.thickening_mono hε_r0.le _ hth))
  have hU_cor_sub_unit : U_cor ⊆ close2CornerUnitDom := fun w hw => by
    have hw_z : ε_c⁻¹ • w ∈ Metric.closedBall (0 : Euc4) 5 := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε0]
      rw [mem_ball_zero_iff] at hw
      exact (inv_mul_le_iff₀ hε0).mpr (by linarith only [hw])
    have hEq : ε_c • (ε_c⁻¹ • w) = w := by rw [smul_smul, mul_inv_cancel₀ hε0.ne', one_smul]
    have hdom := (close2CornerEmbedUnit_scaled_bounds true hε0 hε64 hw_z).1
    rwa [hEq] at hdom
  have hΦ_cor_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ_col ∘ close2CornerEmbedUnit true) U_cor :=
    hsm.comp ((contDiffOn_close2CornerEmbedUnit true).mono hU_cor_sub_unit).contMDiffOn hU_cor_maps_dom
  have hΦ_cor_inj : Set.InjOn (Φ_col ∘ close2CornerEmbedUnit true) U_cor :=
    fun w₁ hw₁ w₂ hw₂ hEq =>
      injOn_close2CornerEmbedUnit true (hU_cor_sub_unit hw₁) (hU_cor_sub_unit hw₂)
        (hinj (hU_cor_maps_dom hw₁) (hU_cor_maps_dom hw₂) hEq)
  have hΦ_cor_bij : ∀ w ∈ U_cor, Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((Φ_col ∘ close2CornerEmbedUnit true) w) ∘ (Φ_col ∘ close2CornerEmbedUnit true)) w) :=
    fun w hw => bijective_fderiv_comp_euc4 Metric.isOpen_ball Metric.isOpen_thickening
      hsm ((contDiffOn_close2CornerEmbedUnit true).mono hU_cor_sub_unit) hU_cor_maps_dom
      hbij (fun z hz => bijective_fderiv_close2CornerEmbedUnit true (hU_cor_sub_unit hz)) hw
  obtain ⟨e_cor, he_max, he_src, he_tgt, he_symm, _⟩ :=
    openPartialHomeomorph_of_injOn_bijective_fderiv Metric.isOpen_ball hΦ_cor_sm hΦ_cor_inj hΦ_cor_bij
  have hCB_sub_U : Metric.closedBall (0 : Euc4) (9 / 2 * ε_c) ⊆ U_cor :=
    Metric.closedBall_subset_ball (by linarith only [hε0])
  have hImg_sub_N : e_cor.symm '' Metric.closedBall (0 : Euc4) (9 / 2 * ε_c) ⊆ interior N_k := by
    rintro _ ⟨w, hw, rfl⟩
    rw [he_symm w (hCB_sub_U hw)]
    exact hsubN ⟨close2CornerEmbedUnit true w, hU_cor_maps_dom (hCB_sub_U hw), rfl⟩
  let C_chart : SmoothChart4D M K := {
    e := e_cor
    e_mem_atlas := he_max
    center := 0
    radius := 9 / 2 * ε_c
    radius_pos := by linarith only [hε0]
    scale := ε_c
    scale_pos := hε0
    closedBall_subset_target := by rw [he_tgt]; exact hCB_sub_U
    disjoint_K := (hNavoid.mono_right (Set.subset_union_left.trans Set.subset_union_left)).mono_left
      (hImg_sub_N.trans interior_subset)
  }
  have hScaled_eq : ∀ z ∈ Metric.closedBall (0 : Euc4) 4,
      C_chart.scaledEmbed z = Φ_col (close2CornerEmbedUnit true (ε_c • z)) := fun z hz => by
    change e_cor.symm (0 + ε_c • z) = _
    have hz_mem : ε_c • z ∈ Metric.ball (0 : Euc4) (5 * ε_c) := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hε0]
      have hz4 : ‖z‖ ≤ 4 := mem_closedBall_zero_iff.mp hz
      nlinarith only [hz4, hε0]
    rw [zero_add, he_symm (ε_c • z) hz_mem]
    rfl
  -- Check double point value `(0, ±1, 0, 0)` maps to `(A.F firstDisc).core (firstPoint s)`!
  have hPt_eq : ∀ s : Bool,
      Φ_col (mkEuc4 0 (if s then 1 else -1) 0 0) =
        (A.F (D.pair k).firstDisc).core ((D.pair k).firstPoint s) := fun s => by
    let sval : ℝ := if s then 1 else -1
    have hpt : mkEuc4 0 sval 0 0 = parabSheetF (WithLp.toLp 2 ![sval, 0]) := by
      ext i; fin_cases i <;> cases s <;> simp [sval, parabSheetF]
    rw [hpt, hF sval 0 (by cases s <;> norm_num [sval] <;> linarith only [hρ0])
      (by rw [abs_zero]; positivity)]
    have hbase_eq : D.firstStripBase k (flipEuc2 b (WithLp.toLp 2 ![sval, (0 : ℝ)])) =
        ((D.sideParam k true (endParam s) : ClosedD2) : Euc 2) := by
      change D.stripMap k true (stage3ArcAffine (D.stripY k true) false
        (flipEuc2 b (WithLp.toLp 2 ![sval, (0 : ℝ)]))) =
        D.stripMap k true (stripLine (D.stripY k true) (endParam s))
      congr 1
      cases b <;> cases s <;> ext j <;> fin_cases j <;>
        simp [sval, stripLine, endParam, stage3ArcAffine, flipEuc2] <;> norm_num
    have hz : (WithLp.toLp 2 ![sval, (0 : ℝ), 0, 0] : Euc4) =
        euc2ProdToEuc4 (WithLp.toLp 2 ![sval, (0 : ℝ)], 0) := by
      ext j; fin_cases j <;> rfl
    have hori : D.orientedFirstStripMap k b (WithLp.toLp 2 ![sval, (0 : ℝ), 0, 0]) =
        (A.F (D.pair k).firstDisc).core (D.sideParam k true (endParam s)) := by
      unfold Stage3DiscWhitneyArcs_A4.orientedFirstStripMap Stage3DiscWhitneyArcs_A4.firstStripMap
        stage3StripBaseLift
      rw [hz]
      simp only [Function.comp_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
      have harg : euc2ProdToEuc4 (D.firstStripBase k (flipEuc2 b (WithLp.toLp 2 ![sval, (0 : ℝ)])), 0) =
          handleToEuc4 (D.sideParam k true (endParam s), ⟨0, mem_closedBall_self zero_le_one⟩) := by
        rw [hbase_eq]; rfl
      rw [harg]
      exact (A.F (D.pair k).firstDisc).extMap_eq _
    rw [hori, D.sideParam_end k true s]
    rfl
  -- Check exact obstacle on `closedBall 0 4` AND `PlaneA` / `PlaneB` subsets!
  have hObs_iff : ∀ z ∈ Metric.closedBall (0 : Euc4) 4,
      C_chart.scaledEmbed z ∈ stage3WhitneyObstacle P A.F ↔ z ∈ DiffTop.PlaneA ∪ DiffTop.PlaneB := by
    intro z hz
    rw [hScaled_eq z hz]
    have hz5 : z ∈ Metric.closedBall (0 : Euc4) 5 := Metric.closedBall_subset_closedBall (by norm_num) hz
    have hbd := close2CornerEmbedUnit_scaled_bounds true hε0 hε64 hz5
    have hbo : close2CornerEmbedUnit true (ε_c • z) ∈ boostParabOpen r₀ (1 / 4) :=
      close2_thickening_subset_boostParabOpen hr₀0 hr₀4 (Metric.thickening_mono hε_r0.le _ hbd.2.1)
    rw [hMatch _ hbo, mem_union, close2CornerEmbedUnit_mem_parabSheetF_iff true hbd.1,
      close2CornerEmbedUnit_mem_parabSheetG_iff true hbd.1, mem_union]
    have hA : ε_c • z ∈ DiffTop.PlaneA ↔ z ∈ DiffTop.PlaneA := by
      change (ε_c * z 2 = 0 ∧ ε_c * z 3 = 0) ↔ (z 2 = 0 ∧ z 3 = 0)
      simp [mul_eq_zero, hε0.ne']
    have hB : ε_c • z ∈ DiffTop.PlaneB ↔ z ∈ DiffTop.PlaneB := by
      change (ε_c * z 0 = 0 ∧ ε_c * z 1 = 0) ↔ (z 0 = 0 ∧ z 1 = 0)
      simp [mul_eq_zero, hε0.ne']
    rw [hA, hB]
  -- Check `PlaneA ∩ closedBall 0 1 ⊆ range (A.F firstDisc).core` and `PlaneB ∩ closedBall 0 1 ⊆ range (A.F secondDisc).core`!
  have hPlaneA : C_chart.scaledEmbed '' (DiffTop.PlaneA ∩ Metric.closedBall (0 : Euc4) 1) ⊆
      Set.range (A.F (D.pair k).firstDisc).core := by
    rintro _ ⟨z, ⟨⟨hz2, hz3⟩, hz1⟩, rfl⟩
    have hz4 : z ∈ Metric.closedBall (0 : Euc4) 4 := Metric.closedBall_subset_closedBall (by norm_num) hz1
    rw [hScaled_eq z hz4]
    have hz1' : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz1
    have hc0 : |z 0| ≤ 1 :=
      (show |z 0| ≤ ‖z‖ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z (0 : Fin 4)).trans hz1'
    have hc1 : |z 1| ≤ 1 :=
      (show |z 1| ≤ ‖z‖ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z (1 : Fin 4)).trans hz1'
    set s := Real.sqrt (1 - ε_c * z 0)
    set t := ε_c * z 1
    have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
    have hrad : 0 ≤ 1 - ε_c * z 0 := by
      have := (abs_le.mp hc0).2; nlinarith only [this, hε0, hε64]
    have hpt : close2CornerEmbedUnit true (ε_c • z) = parabSheetF (WithLp.toLp 2 ![s, t]) := by
      ext i; fin_cases i
      · change ε_c * z 3 = 0; rw [hz3, mul_zero]
      · change (1 : ℝ) * Real.sqrt (1 - (ε_c * z 0 + ε_c * z 2)) = s
        rw [hz2, mul_zero, add_zero, one_mul]
      · change ε_c * z 2 - ε_c * z 0 = s ^ 2 - 1
        rw [hz2, mul_zero, zero_sub, Real.sq_sqrt hrad]; ring
      · rfl
    rw [hpt]
    have hs_le : |s| ≤ 1 + ρ_c / 4 := by
      rw [abs_of_nonneg hs_nn]
      have : 1 - ε_c * z 0 ≤ (1 + ρ_c / 4) ^ 2 := by
        have := (abs_le.mp hc0).1; nlinarith only [this, hε0, hε_ρ, hρ0]
      exact (Real.sqrt_le_iff).mpr ⟨by linarith only [hρ0], this⟩
    have ht_lt : |t| < ρ_c / 4 := by
      dsimp only [t]; rw [abs_mul, abs_of_pos hε0]; nlinarith only [hc1, hε0, hε_ρ]
    rw [hF s t hs_le ht_lt]
    have hsr : D.stripRadius k ≤ D.stripMargin k true := (min_le_right _ _).trans (min_le_left _ _)
    have hs_diff : |s - 1| < D.stripRadius k / 4 := by
      have hfac : (s - 1) * (s + 1) = -(ε_c * z 0) := by nlinarith [Real.sq_sqrt hrad]
      have hs_pos : 0 < s + 1 := by linarith only [hs_nn]
      have h1 : |s - 1| * (s + 1) = ε_c * |z 0| := by
        have := congrArg abs hfac
        rw [abs_mul, abs_of_pos hs_pos, abs_neg, abs_mul, abs_of_pos hε0] at this
        exact this
      have h2 : |s - 1| * 1 ≤ |s - 1| * (s + 1) :=
        mul_le_mul_of_nonneg_left (by linarith only [hs_nn]) (abs_nonneg _)
      nlinarith only [h1, h2, hc0, hε0, hε_sr]
    have hbase_mem : D.firstStripBase k (flipEuc2 b (WithLp.toLp 2 ![s, t])) ∈ ClosedD2 := by
      have hs_m : |s| ≤ 1 + 4 * D.stripMargin k true := by
        have := (abs_lt.mp hs_diff).2
        have hlo := (abs_lt.mp hs_diff).1
        rw [abs_le]; constructor <;> linarith only [this, hlo, hsr, D.stripRadius_pos k]
      have ht_m : |t| ≤ D.stripMargin k true := by
        dsimp only [t]; rw [abs_mul, abs_of_pos hε0]; nlinarith only [hc1, hε0, hε_sr, hsr]
      refine ball_subset_closedBall (D.stripRect k true _ ?_ ?_).1
      · have h0 : (stage3ArcAffine (D.stripY k true) false (flipEuc2 b (WithLp.toLp 2 ![s, t]))) 0 =
            s / 4 := by
          cases b <;> simp [stage3ArcAffine, flipEuc2]
        rw [h0, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        linarith only [hs_m]
      · have h1 : (stage3ArcAffine (D.stripY k true) false (flipEuc2 b (WithLp.toLp 2 ![s, t]))) 1 -
            D.stripY k true = if b then -t else t := by
          cases b <;> simp [stage3ArcAffine, flipEuc2]
        rw [h1]
        cases b <;> simpa using ht_m
    refine ⟨⟨D.firstStripBase k (flipEuc2 b (WithLp.toLp 2 ![s, t])), hbase_mem⟩, ?_⟩
    have hz : (WithLp.toLp 2 ![s, t, (0 : ℝ), 0] : Euc4) =
        euc2ProdToEuc4 (WithLp.toLp 2 ![s, t], 0) := by
      ext j; fin_cases j <;> rfl
    unfold Stage3DiscWhitneyArcs_A4.orientedFirstStripMap Stage3DiscWhitneyArcs_A4.firstStripMap
      stage3StripBaseLift
    rw [hz]
    simp only [Function.comp_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
    exact ((A.F (D.pair k).firstDisc).extMap_eq
      (⟨D.firstStripBase k (flipEuc2 b (WithLp.toLp 2 ![s, t])), hbase_mem⟩,
        ⟨0, mem_closedBall_self zero_le_one⟩)).symm
  have hPlaneB : C_chart.scaledEmbed '' (DiffTop.PlaneB ∩ Metric.closedBall (0 : Euc4) 1) ⊆
      Set.range (A.F (D.pair k).secondDisc).core := by
    rintro _ ⟨z, ⟨⟨hz0, hz1⟩, hz1b⟩, rfl⟩
    have hz4 : z ∈ Metric.closedBall (0 : Euc4) 4 := Metric.closedBall_subset_closedBall (by norm_num) hz1b
    rw [hScaled_eq z hz4]
    have hz1' : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz1b
    have hc2 : |z 2| ≤ 1 :=
      (show |z 2| ≤ ‖z‖ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z (2 : Fin 4)).trans hz1'
    have hc3 : |z 3| ≤ 1 :=
      (show |z 3| ≤ ‖z‖ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z (3 : Fin 4)).trans hz1'
    set s := Real.sqrt (1 - ε_c * z 2)
    set t := ε_c * z 3
    have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
    have hrad : 0 ≤ 1 - ε_c * z 2 := by
      have := (abs_le.mp hc2).2; nlinarith only [this, hε0, hε64]
    have hpt : close2CornerEmbedUnit true (ε_c • z) = parabSheetG (WithLp.toLp 2 ![t, s]) := by
      ext i; fin_cases i
      · rfl
      · change (1 : ℝ) * Real.sqrt (1 - (ε_c * z 0 + ε_c * z 2)) = s
        rw [hz0, mul_zero, zero_add, one_mul]
      · change ε_c * z 2 - ε_c * z 0 = 1 - s ^ 2
        rw [hz0, mul_zero, sub_zero, Real.sq_sqrt hrad]; ring
      · change ε_c * z 1 = 0; rw [hz1, mul_zero]
    rw [hpt]
    have hs_le : |s| ≤ 1 + ρ_c / 4 := by
      rw [abs_of_nonneg hs_nn]
      have : 1 - ε_c * z 2 ≤ (1 + ρ_c / 4) ^ 2 := by
        have := (abs_le.mp hc2).1; nlinarith only [this, hε0, hε_ρ, hρ0]
      exact (Real.sqrt_le_iff).mpr ⟨by linarith only [hρ0], this⟩
    have ht_lt : |t| < ρ_c / 4 := by
      dsimp only [t]; rw [abs_mul, abs_of_pos hε0]; nlinarith only [hc3, hε0, hε_ρ]
    rw [hG t s hs_le ht_lt]
    have hsr : D.stripRadius k ≤ D.stripMargin k false := (min_le_right _ _).trans (min_le_right _ _)
    have hs_diff : |s - 1| < D.stripRadius k / 4 := by
      have hfac : (s - 1) * (s + 1) = -(ε_c * z 2) := by nlinarith [Real.sq_sqrt hrad]
      have hs_pos : 0 < s + 1 := by linarith only [hs_nn]
      have h1 : |s - 1| * (s + 1) = ε_c * |z 2| := by
        have := congrArg abs hfac
        rw [abs_mul, abs_of_pos hs_pos, abs_neg, abs_mul, abs_of_pos hε0] at this
        exact this
      have h2 : |s - 1| * 1 ≤ |s - 1| * (s + 1) :=
        mul_le_mul_of_nonneg_left (by linarith only [hs_nn]) (abs_nonneg _)
      nlinarith only [h1, h2, hc2, hε0, hε_sr]
    have hbase_mem : D.secondStripBase k (WithLp.toLp 2 ![t, s]) ∈ ClosedD2 := by
      have hs_m : |s| ≤ 1 + 4 * D.stripMargin k false := by
        have := (abs_lt.mp hs_diff).2
        have hlo := (abs_lt.mp hs_diff).1
        rw [abs_le]; constructor <;> linarith only [this, hlo, hsr, D.stripRadius_pos k]
      have ht_m : |t| ≤ D.stripMargin k false := by
        dsimp only [t]; rw [abs_mul, abs_of_pos hε0]; nlinarith only [hc3, hε0, hε_sr, hsr]
      refine ball_subset_closedBall (D.stripRect k false _ ?_ ?_).1
      · change |s / 4| ≤ 1 / 4 + D.stripMargin k false
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        linarith only [hs_m]
      · change |D.stripY k false + t - D.stripY k false| ≤ D.stripMargin k false
        rw [add_sub_cancel_left]; exact ht_m
    refine ⟨⟨D.secondStripBase k (WithLp.toLp 2 ![t, s]), hbase_mem⟩, ?_⟩
    have hz : (WithLp.toLp 2 ![t, s, (0 : ℝ), 0] : Euc4) =
        euc2ProdToEuc4 (WithLp.toLp 2 ![t, s], 0) := by
      ext j; fin_cases j <;> rfl
    unfold Stage3DiscWhitneyArcs_A4.secondStripMap stage3StripBaseLift
    rw [hz]
    simp only [Function.comp_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
    exact ((A.F (D.pair k).secondDisc).extMap_eq
      (⟨D.secondStripBase k (WithLp.toLp 2 ![t, s]), hbase_mem⟩,
        ⟨0, mem_closedBall_self zero_le_one⟩)).symm
  let cornerChart : SmoothTransverseChart r (stage4PieceRadius_A3 η_fill) K
      (Set.range (A.F (D.pair k).firstDisc).core)
      (Set.range (A.F (D.pair k).secondDisc).core)
      ((A.F (D.pair k).firstDisc).core ((D.pair k).firstPoint true)) := {
    chart := C_chart
    center_eq := by
      rw [hScaled_eq 0 (mem_closedBall_self (by norm_num)), smul_zero, close2CornerEmbedUnit_zero]
      exact hPt_eq true
    scale_four := by change 4 * ε_c < 9 / 2 * ε_c; linarith only [hε0]
    imgBall_small := (hasControlDiameter_mono_radius
      (p1aPreparedDiscWhitneyLoopRadius_le_piece (stage4PieceRadius_A3 η_fill)) hNsmall).mono
      (hImg_sub_N.trans interior_subset)
    planeA_subset := hPlaneA
    planeB_subset := hPlaneB
  }
  -- Exact quarter-plane agreement with `W.Ψ_W`:
  have hQuarter_eq : ∀ z ∈ Metric.closedBall (0 : Euc4) 4,
      z ∈ DiffTop.ModelWhitneyQuarter →
      cornerChart.chart.scaledEmbed z = W.Ψ_W (close2CornerEmbedUnit true (ε_c • z)) := by
    intro z hz _
    rw [hScaled_eq z hz]
    have hbd := close2CornerEmbedUnit_scaled_bounds true hε0 hε64
      (Metric.closedBall_subset_closedBall (by norm_num) hz)
    have htop := W.eq_topTwist_near_bdry (close2CornerEmbedUnit true (ε_c • z))
      (Metric.thickening_mono hε_rtop.le _ hbd.2.1)
    rw [topTwistDiffeo_eq_self_of_abs_ge W.m (by linarith only [hbd.2.2])] at htop
    exact htop.symm
  -- Lift `ManifoldCliffordTorusData` & `LiftedCliffordModel_A4` unconditionally!
  -- Note `manifold_clifford_torus_in_chart` builds `torus = C.scaledEmbed '' CliffordTorus 1`, etc.
  -- To get exact equalities `clifford_torus`, `clifford_capA`, `clifford_capB`, check directly!
  have hObsTub : Disjoint (C_chart.scaledEmbed '' DiffTop.cliffordTubularNhd 1) (stage3WhitneyObstacle P A.F) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hmem
    have hz4 : z ∈ Metric.closedBall (0 : Euc4) 4 :=
      (close2_cliffordTubularNhd_one_subset_ball4.trans Metric.ball_subset_closedBall) hz
    exact Set.disjoint_left.mp (DiffTop.cliffordTubularNhd_disjoint_planes zero_lt_one) hz
      ((hObs_iff z hz4).mp hmem)
  let lifted := a4LiftCliffordModel C_chart cornerChart.scale_four
    (Set.subset_union_left.trans Set.subset_union_left : K ⊆ stage3WhitneyObstacle P A.F)
    (hObsTub.mono_left (Set.image_mono a4ModelStage_thickening_subset_tubNhd))
    (hObsTub.mono_left (Set.image_mono a4ModelPuncture_framing_subset_tubNhd))
  -- Step 2: Choose `r_e` strictly smaller than `min (ε_c / 8) (min ρ'_top (min W.r_top (r₀ / 16)))`!
  have hρ_lim0 : 0 < min (r₀ / 16) (min ρ_c (1 / 8)) := lt_min (by positivity) (lt_min hρ0 (by norm_num))
  have hρ_lim_lt : min (r₀ / 16) (min ρ_c (1 / 8)) < 1 / 4 :=
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
  obtain ⟨ρ'_top, hρ'_pos, hρ'_le, htw_maps, htw_inv, htw_inj⟩ :=
    topTwistDiffeo_inv_on_thickening W.m hρ_lim0 hρ_lim_lt
  let r_e : ℝ := min (ε_c / 16) (min (ρ'_top / 2) (min (W.r_top / 2) (1 / 4)))
  have hr_e0 : 0 < r_e := lt_min (by positivity) (lt_min (by positivity)
    (lt_min (by linarith [W.hrtop_pos]) (by norm_num)))
  have hr_e4 : r_e ≤ 1 / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hr_e_cor : r_e < ε_c / 8 := lt_of_le_of_lt (min_le_left _ _) (by linarith only [hε0])
  have hr_e_ρ' : r_e ≤ ρ'_top :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (by linarith only [hρ'_pos]))
  have hr_e_top : r_e ≤ W.r_top :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (by linarith [W.hrtop_pos])))
  have hρ'_lt4 : ρ'_top < 1 / 4 := lt_of_le_of_lt (hρ'_le.trans (min_le_right _ _)) (by norm_num)
  let collarExt : Euc4 → M := fun z => Φ_col (topTwistDiffeo W.m (close2CollarEmbed r_e z))
  have hce_th : Set.MapsTo (close2CollarEmbed r_e) close2CollarDomain (Metric.thickening ρ'_top parabLensBdry4D) :=
    fun z hz => Metric.thickening_mono hr_e_ρ' _ (close2CollarEmbed_mem_thickening hr_e0 hr_e4 hz)
  have htw_sub_bo : topTwistDiffeo W.m '' Metric.thickening ρ'_top parabLensBdry4D ⊆ boostParabOpen r₀ (1 / 4) :=
    htw_maps.trans ((Metric.thickening_mono (min_le_left _ _) _).trans
      (close2_thickening_subset_boostParabOpen hr₀0 hr₀4))
  have htw_sub_ρc : Set.MapsTo (topTwistDiffeo W.m) (Metric.thickening ρ'_top parabLensBdry4D)
      (Metric.thickening ρ_c parabLensBdry4D) := fun y hy => hOpen_sub (htw_sub_bo ⟨y, hy, rfl⟩)
  have hce_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ collarExt close2CollarDomain := by
    have h1 : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ_col ∘ topTwistDiffeo W.m)
        (Metric.thickening ρ'_top parabLensBdry4D) :=
      hsm.comp (topTwistDiffeo_contDiffOn W.m hρ'_lt4).contMDiffOn htw_sub_ρc
    exact h1.comp (contDiff_close2CollarEmbed hr_e0 hr_e4).contMDiff.contMDiffOn hce_th
  have hce_bij : ∀ z ∈ close2CollarDomain,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (collarExt z) ∘ collarExt) z) := by
    intro z hz
    have hΦtw_bij : ∀ y ∈ Metric.thickening ρ'_top parabLensBdry4D,
        Function.Bijective (fderiv ℝ (chartAt Euc4 ((Φ_col ∘ topTwistDiffeo W.m) y) ∘
          (Φ_col ∘ topTwistDiffeo W.m)) y) := fun y hy =>
      bijective_fderiv_comp_euc4 Metric.isOpen_thickening Metric.isOpen_thickening
        hsm (topTwistDiffeo_contDiffOn W.m hρ'_lt4) htw_sub_ρc hbij
        (fun w hw => topTwistDiffeo_bijective_fderiv W.m hρ'_lt4 hw) hy
    exact bijective_fderiv_comp_euc4 isOpen_close2CollarDomain Metric.isOpen_thickening
      (hsm.comp (topTwistDiffeo_contDiffOn W.m hρ'_lt4).contMDiffOn htw_sub_ρc)
      (contDiff_close2CollarEmbed hr_e0 hr_e4).contDiffOn hce_th hΦtw_bij
      (fun w _ => bijective_fderiv_close2CollarEmbed hr_e0 hr_e4 w) hz
  have hce_inj : Set.InjOn collarExt close2CollarDomain := by
    intro z₁ hz₁ z₂ hz₂ hEq
    exact injective_close2CollarEmbed hr_e0 hr_e4
      (htw_inj (hce_th hz₁) (hce_th hz₂)
        (hinj (htw_sub_ρc (hce_th hz₁)) (htw_sub_ρc (hce_th hz₂)) hEq))
  have hce_sub_N : collarExt '' close2CollarDomain ⊆ interior N_k := by
    rintro _ ⟨z, hz, rfl⟩
    exact hsubN ⟨topTwistDiffeo W.m (close2CollarEmbed r_e z), htw_sub_ρc (hce_th hz), rfl⟩
  have hce_eq_W : ∀ z ∈ close2CollarDomain, collarExt z = W.Ψ_W (close2CollarEmbed r_e z) := fun z hz =>
    (W.eq_topTwist_near_bdry (close2CollarEmbed r_e z)
      (Metric.thickening_mono hr_e_top _ (close2CollarEmbed_mem_thickening hr_e0 hr_e4 hz))).symm
  have hce_obs_iff : ∀ z ∈ close2CollarDomain,
      collarExt z ∈ stage3WhitneyObstacle P A.F ↔
        close2CollarEmbed r_e z ∈ Set.range parabSheetF ∪ Set.range parabSheetG := fun z hz => by
    rw [show collarExt z = Φ_col (topTwistDiffeo W.m (close2CollarEmbed r_e z)) from rfl,
      hMatch _ (htw_sub_bo ⟨_, hce_th hz, rfl⟩),
      close2_topTwistDiffeo_mem_sheets_iff W.m (htw_inv _ (hce_th hz))]
  -- Build `b_W`, `b_W_K`, `outerCollar`!
  have hAtt_sub_dom : ∀ p : attachingRegion,
      handleToEuc4 (⟨(1 / 2 : ℝ) • (p.1.1 : Euc 2), by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
          mem_sphere_zero_iff_norm.mp p.2]; norm_num⟩, p.1.2) ∈ close2CollarDomain := fun p => by
    refine ⟨?_, ?_, ?_⟩
    · rw [euc4ToEuc2Prod_handleToEuc4]
      change 3 / 16 < ‖(1 / 2 : ℝ) • (p.1.1 : Euc 2)‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), mem_sphere_zero_iff_norm.mp p.2]; norm_num
    · rw [euc4ToEuc2Prod_handleToEuc4]
      change ‖(1 / 2 : ℝ) • (p.1.1 : Euc 2)‖ < 5 / 4
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), mem_sphere_zero_iff_norm.mp p.2]; norm_num
    · rw [euc4ToEuc2Prod_handleToEuc4]; linarith [norm_le_one_of_closedD2 p.1.2]
  have hAtt_full_sub_dom : ∀ p : attachingRegion, handleToEuc4 p.1 ∈ close2CollarDomain := fun p =>
    outerCollarAnnulus_mem_close2CollarDomain ⟨p.1, by
      change (1 / 4 : ℝ) ≤ ‖(p.1.1 : Euc 2)‖; rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num⟩
  have : CompactSpace attachingRegion := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    have : CompactSpace StandardHandle := inferInstance
    have hcl : IsClosed {p : StandardHandle | p.1.1 ∈ Metric.sphere (0 : Euc 2) 1} :=
      isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)
    exact isCompact_iff_compactSpace.mp hcl.isCompact
  have : CompactSpace outerCollarAnnulus := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    have : CompactSpace StandardHandle := inferInstance
    have hcl : IsClosed {p : StandardHandle | (1 / 4 : ℝ) ≤ ‖(p.1 : Euc 2)‖} :=
      isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm
    exact isCompact_iff_compactSpace.mp hcl.isCompact
  let b_W : FramedDiskBoundary M (stage3WhitneyObstacle P A.F) := {
    map := fun p => collarExt (handleToEuc4 (⟨(1 / 2 : ℝ) • (p.1.1 : Euc 2), by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
        mem_sphere_zero_iff_norm.mp p.2]; norm_num⟩, p.1.2))
    isEmbedding := by
      have hcont : Continuous (fun p : attachingRegion =>
          collarExt (handleToEuc4 (⟨(1 / 2 : ℝ) • (p.1.1 : Euc 2), by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
              mem_sphere_zero_iff_norm.mp p.2]; norm_num⟩, p.1.2))) := by
        refine hce_sm.continuousOn.comp_continuous ?_ hAtt_sub_dom
        have h1 : Continuous (fun p : attachingRegion => (1 / 2 : ℝ) • (p.1.1 : Euc 2)) :=
          (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).const_smul (1 / 2 : ℝ)
        have h2 : Continuous (fun p : attachingRegion => (p.1.2 : Euc 2)) :=
          continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
        exact continuous_euc2ProdToEuc4.comp (h1.prodMk h2)
      refine (hcont.isClosedEmbedding fun p₁ p₂ hEq => ?_).isEmbedding
      have h1 := hce_inj (hAtt_sub_dom p₁) (hAtt_sub_dom p₂) hEq
      have h2 := isEmbedding_handleToEuc4.injective h1
      apply Subtype.ext; apply Prod.ext
      · apply Subtype.ext
        have hu : (1 / 2 : ℝ) • (p₁.1.1 : Euc 2) = (1 / 2 : ℝ) • (p₂.1.1 : Euc 2) :=
          congrArg (fun q : StandardHandle => (q.1 : Euc 2)) h2
        exact smul_right_injective (Euc 2) (by norm_num : (1 / 2 : ℝ) ≠ 0) hu
      · exact (Prod.mk.inj h2).2
    disjoint_obstacle := by
      rw [Set.disjoint_left]
      rintro _ ⟨p, rfl⟩ hmem
      rw [hce_obs_iff _ (hAtt_sub_dom p)] at hmem
      refine close2CollarEmbed_inner_disj_sheets hr_e0 hr_e4 ?_ hmem
      rw [euc4ToEuc2Prod_handleToEuc4]
      change ‖(1 / 2 : ℝ) • (p.1.1 : Euc 2)‖ ≤ 1 / 2
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), mem_sphere_zero_iff_norm.mp p.2]; norm_num
  }
  let b_W_K : FramedDiskBoundary M K := {
    map := fun p => collarExt (handleToEuc4 p.1)
    isEmbedding := by
      have hcont : Continuous (fun p : attachingRegion => collarExt (handleToEuc4 p.1)) :=
        hce_sm.continuousOn.comp_continuous
          (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val) hAtt_full_sub_dom
      refine (hcont.isClosedEmbedding fun p₁ p₂ hEq => ?_).isEmbedding
      exact Subtype.ext (isEmbedding_handleToEuc4.injective
        (hce_inj (hAtt_full_sub_dom p₁) (hAtt_full_sub_dom p₂) hEq))
    disjoint_obstacle :=
      (hNavoid.mono_right (Set.subset_union_left.trans Set.subset_union_left)).mono_left
        (by rintro _ ⟨p, rfl⟩; exact interior_subset (hce_sub_N ⟨_, hAtt_full_sub_dom p, rfl⟩))
  }
  -- Openness of `collarExt '' open_subset` via `openPartialHomeomorph_of_injOn_bijective_fderiv`!
  obtain ⟨e_col, _, he_col_src, he_col_tgt, he_col_symm, _⟩ :=
    openPartialHomeomorph_of_injOn_bijective_fderiv isOpen_close2CollarDomain hce_sm hce_inj hce_bij
  let outerCollar : OuterWhitneyCollar4D b_W b_W_K := {
    hK_sub := Set.subset_union_left.trans Set.subset_union_left
    collarMap := fun p => collarExt (handleToEuc4 p.1)
    isEmbedding := by
      have hcont : Continuous (fun p : outerCollarAnnulus => collarExt (handleToEuc4 p.1)) :=
        hce_sm.continuousOn.comp_continuous
          (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val)
          outerCollarAnnulus_mem_close2CollarDomain
      refine (hcont.isClosedEmbedding fun p₁ p₂ hEq => ?_).isEmbedding
      exact Subtype.ext (isEmbedding_handleToEuc4.injective
        (hce_inj (outerCollarAnnulus_mem_close2CollarDomain p₁)
          (outerCollarAnnulus_mem_close2CollarDomain p₂) hEq))
    isOpen_collarInt := by
      let U_int : Set Euc4 :=
        {x : Euc4 | 1 / 4 < ‖(euc4ToEuc2Prod x).1‖ ∧ ‖(euc4ToEuc2Prod x).1‖ < 1 ∧
          ‖(euc4ToEuc2Prod x).2‖ < 1}
      have hU_open : IsOpen U_int :=
        (isOpen_lt continuous_const (continuous_fst.comp continuous_euc4ToEuc2Prod).norm).inter
          ((isOpen_lt (continuous_fst.comp continuous_euc4ToEuc2Prod).norm continuous_const).inter
            (isOpen_lt (continuous_snd.comp continuous_euc4ToEuc2Prod).norm continuous_const))
      have hU_sub : U_int ⊆ close2CollarDomain := fun x ⟨h1, h2, h3⟩ =>
        ⟨by linarith only [h1], by linarith only [h2], by linarith only [h3]⟩
      have hImg_eq : (fun p : outerCollarAnnulus => collarExt (handleToEuc4 p.1)) ''
          {p : outerCollarAnnulus | (1 / 4 : ℝ) < ‖(p.1.1 : Euc 2)‖ ∧
            ‖(p.1.1 : Euc 2)‖ < 1 ∧ ‖(p.1.2 : Euc 2)‖ < 1} = e_col.symm '' U_int := by
        ext y; constructor
        · rintro ⟨p, ⟨h1, h2, h3⟩, rfl⟩
          have hp_mem : handleToEuc4 p.1 ∈ U_int := by
            change 1 / 4 < _ ∧ _ ∧ _
            rw [euc4ToEuc2Prod_handleToEuc4]
            exact ⟨h1, h2, h3⟩
          exact ⟨handleToEuc4 p.1, hp_mem, he_col_symm _ (hU_sub hp_mem)⟩
        · rintro ⟨x, hx, rfl⟩
          let p : outerCollarAnnulus :=
            ⟨(⟨(euc4ToEuc2Prod x).1, mem_closedBall_zero_iff.mpr hx.2.1.le⟩,
              ⟨(euc4ToEuc2Prod x).2, mem_closedBall_zero_iff.mpr hx.2.2.le⟩), hx.1.le⟩
          have hpx : handleToEuc4 p.1 = x := euc2ProdToEuc4_euc4ToEuc2Prod x
          refine ⟨p, ⟨hx.1, hx.2.1, hx.2.2⟩, ?_⟩
          dsimp only
          rw [hpx, he_col_symm x (hU_sub hx)]
      rw [hImg_eq]
      have hU_tgt : U_int ⊆ e_col.target := by rw [he_col_tgt]; exact hU_sub
      exact e_col.symm.isOpen_image_iff_of_subset_source (by simpa using hU_tgt) |>.mpr hU_open
    seam_eq := fun _ => rfl
    outer_eq := fun _ => rfl
    disjoint_K :=
      (hNavoid.mono_right (Set.subset_union_left.trans Set.subset_union_left)).mono_left
        (by rintro _ ⟨p, rfl⟩; exact interior_subset (hce_sub_N ⟨_, outerCollarAnnulus_mem_close2CollarDomain p, rfl⟩))
  }
  -- Prove `pair_in_collar` via `close2CollarEmbed_doublePoints`!
  have hPair_col : ∀ s : Bool,
      (A.F (D.pair k).firstDisc).core ((D.pair k).firstPoint s) ∈
        outerCollar.collarMap '' outerCollarClosedHalf := by
    intro s
    let pt : Euc4 := if s then fingerPosPt else fingerNegPt
    have hpt_dom : pt ∈ twistedWhitneyCollarDomain := by
      cases s
      · exact twistedWhitneyModel_doublePoints.2
      · exact twistedWhitneyModel_doublePoints.1
    let h := Outer.euc4ToHandleInterior (twistedWhitneyModel.symm pt)
    have h12 : (1 / 2 : ℝ) < ‖(h.1 : Euc 2)‖ := by
      have h1 : 1 < ‖(Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModel.symm pt)).1‖ := hpt_dom.2
      change 1 / 2 < ‖(1 + ‖(Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModel.symm pt)).1‖)⁻¹ •
        (Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModel.symm pt)).1‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity)), ← div_eq_inv_mul]
      exact (lt_div_iff₀ (by positivity)).2 (by linarith)
    let p : outerCollarAnnulus := ⟨h, by change (1 / 4 : ℝ) ≤ ‖(h.1 : Euc 2)‖; linarith only [h12]⟩
    refine ⟨p, h12.le, ?_⟩
    change Φ_col (topTwistDiffeo W.m (close2CollarEmbed r_e (handleToEuc4 h))) = _
    have hdp : close2CollarEmbed r_e (handleToEuc4 h) = mkEuc4 0 (if s then 1 else -1) 0 0 := by
      cases s
      · exact (close2CollarEmbed_doublePoints hr_e0 hr_e4).2
      · exact (close2CollarEmbed_doublePoints hr_e0 hr_e4).1
    rw [hdp, topTwistDiffeo_eq_self_of_abs_ge W.m (by cases s <;> norm_num)]
    exact hPt_eq s
  -- Prove `body_disjoint_collar` and `puncture_disjoint_collar` using `close2CornerEmbedUnit_tubNhd_disjoint_thickening`!
  have hTub_disj_col : Disjoint (C_chart.scaledEmbed '' DiffTop.cliffordTubularNhd 1)
      (Set.range outerCollar.collarMap) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨p, hp⟩
    have hz4 : z ∈ Metric.closedBall (0 : Euc4) 4 :=
      (close2_cliffordTubularNhd_one_subset_ball4.trans Metric.ball_subset_closedBall) hz
    rw [hScaled_eq z hz4] at hp
    have hbd := close2CornerEmbedUnit_scaled_bounds true hε0 hε64
      (Metric.closedBall_subset_closedBall (by norm_num) hz4)
    have h1_mem : close2CornerEmbedUnit true (ε_c • z) ∈ Metric.thickening ρ_c parabLensBdry4D :=
      hOpen_sub (close2_thickening_subset_boostParabOpen hr₀0 hr₀4 (Metric.thickening_mono hε_r0.le _ hbd.2.1))
    have h2_mem : topTwistDiffeo W.m (close2CollarEmbed r_e (handleToEuc4 p.1)) ∈
        Metric.thickening ρ_c parabLensBdry4D :=
      htw_sub_ρc (hce_th (outerCollarAnnulus_mem_close2CollarDomain p))
    have hEq_tw : topTwistDiffeo W.m (close2CollarEmbed r_e (handleToEuc4 p.1)) =
        close2CornerEmbedUnit true (ε_c • z) := hinj h2_mem h1_mem hp
    have h1_fix : topTwistDiffeo (-W.m) (close2CornerEmbedUnit true (ε_c • z)) =
        close2CornerEmbedUnit true (ε_c • z) :=
      topTwistDiffeo_eq_self_of_abs_ge (-W.m) (by linarith only [hbd.2.2])
    have hEq_ce : close2CollarEmbed r_e (handleToEuc4 p.1) = close2CornerEmbedUnit true (ε_c • z) := by
      have := congrArg (topTwistDiffeo (-W.m)) hEq_tw
      rw [htw_inv _ (hce_th (outerCollarAnnulus_mem_close2CollarDomain p)), h1_fix] at this
      exact this
    have hmem_th : close2CornerEmbedUnit true (ε_c • z) ∈ Metric.thickening r_e parabLensBdry4D := by
      rw [← hEq_ce]
      exact close2CollarEmbed_mem_thickening hr_e0 hr_e4 (outerCollarAnnulus_mem_close2CollarDomain p)
    exact Set.disjoint_left.mp
      (close2CornerEmbedUnit_tubNhd_disjoint_thickening true hε0 (by linarith only [hε64]) hr_e_cor)
      ⟨ε_c • z, ⟨z, hz, rfl⟩, rfl⟩ hmem_th
  -- Build explicit `clifford : ManifoldCliffordTorusData C_chart` with exact `torus`, `capA`, `capB`!
  obtain ⟨clifford, hcl_torus, hcl_capA, hcl_capB⟩ :=
    close2_exists_manifoldCliffordTorusData C_chart cornerChart.scale_four
  exact ⟨{
    ε_c := ε_c
    hε_c_pos := hε0
    hε_c_le := hε64
    hε_c_ρ := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    hε_c_strip := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    cornerChart := cornerChart
    corner_scaledEmbed_eq := hScaled_eq
    corner_imgBall_sub_N := hImg_sub_N
    corner_obstacle_iff := hObs_iff
    corner_whitneyQuarter_eq := hQuarter_eq
    clifford := clifford
    clifford_torus := hcl_torus
    clifford_capA := hcl_capA
    clifford_capB := hcl_capB
    lifted := lifted
    r_e := r_e
    hr_e_pos := hr_e0
    hr_e_le := hr_e4
    hr_e_lt_corner := hr_e_cor
    hr_e_top := hr_e_top
    collarExt := collarExt
    collarExt_def := fun _ => rfl
    collarExt_smooth := hce_sm
    collarExt_regular := hce_bij
    collarExt_injOn := hce_inj
    collarExt_sub_N := hce_sub_N
    collarExt_eq_W := hce_eq_W
    collarExt_obstacle_iff := hce_obs_iff
    b_W := b_W
    b_W_K := b_W_K
    outerCollar := outerCollar
    collarExt_eq := fun _ => rfl
    pair_in_collar := hPair_col
    body_disjoint_collar := hTub_disj_col.mono_left lifted.body_in_tubNhd
    puncture_disjoint_collar := hTub_disj_col.mono_left lifted.puncture_in_tubNhd
  }⟩

/-! ## Section 3: Global Family Assembly — Unconditional Smooth Excision & Corner/Collar Clearance -/

/-- Bundled global smooth collar, corner chart, lifted Clifford torus, and excision family
for any piece-scale Casson family `A`. -/
structure Close2CollarCornerFamily
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))) where
  D : Stage3DiscWhitneyArcs_A4 A
  N : D.κ → Set M
  b : D.κ → Bool
  ρ_c : D.κ → ℝ
  Φ_col : D.κ → Euc4 → M
  W : ∀ k : D.κ, FramedWhitneyDiscOnCollar4D r
    (p1aPreparedDiscWhitneyRadius (stage4PieceRadius_A3 η_fill))
    (K ∪ ⋃ i, Set.range (P.boundary i).map) (ρ_c k) (Φ_col k)
  item : ∀ k : D.κ, Close2CollarCornerItem D k (N k) (ρ_c k) (Φ_col k) (W k)
  N_cpt : ∀ k, IsCompact (N k)
  N_avoid : ∀ k, Disjoint (N k) ((K ∪ ⋃ i, Set.range (P.boundary i).map) ∪ ⋃ i, Set.range (A.G i).core)
  N_pw : Pairwise (Disjoint on N)
  N_lf : LocallyFinite N
  N_small : ∀ k, HasControlDiameter r
    (stage3WhitneyLoopRadius (p1aPreparedDiscWhitneyRadius (stage4PieceRadius_A3 η_fill))) (N k)
  hρ : ∀ k, 0 < ρ_c k ∧ ρ_c k < 1 / 4
  hΦ_F : ∀ (k : D.κ) (s t : ℝ), |s| ≤ 1 + ρ_c k / 4 → |t| < ρ_c k / 4 →
    Φ_col k (parabSheetF (WithLp.toLp 2 ![s, t])) =
      D.orientedFirstStripMap k (b k) (WithLp.toLp 2 ![s, t, (0 : ℝ), 0])
  hΦ_G : ∀ (k : D.κ) (t s : ℝ), |s| ≤ 1 + ρ_c k / 4 → |t| < ρ_c k / 4 →
    Φ_col k (parabSheetG (WithLp.toLp 2 ![t, s])) =
      D.secondStripMap k (WithLp.toLp 2 ![t, s, (0 : ℝ), 0])
  W_lf : LocallyFinite (fun k => (W k).Ψ_W '' Metric.thickening (W k).r_W parabLens4D)
  b_W_pw : Pairwise (fun k l => Disjoint (Set.range (item k).b_W.map) (Set.range (item l).b_W.map))
  outerCollar_small : ∀ k, HasControlDiameter r (stage4PieceRadius_A3 η_fill)
    (Set.range (item k).outerCollar.collarMap)
  outerCollar_lf : LocallyFinite (fun k => Set.range (item k).outerCollar.collarMap)
  outerCollar_pw : Pairwise (fun k l => Disjoint (Set.range (item k).outerCollar.collarMap)
    (Set.range (item l).outerCollar.collarMap))
  outerCollar_avoid_bdy : ∀ k i, Disjoint (Set.range (item k).outerCollar.collarMap)
    (Set.range (P.boundary i).map)
  body_disj_collar : ∀ k l, Disjoint (item k).lifted.model.toThickened.thickening
    (Set.range (item l).outerCollar.collarMap)
  puncture_disj_collar : ∀ k l, Disjoint (Set.range (item k).lifted.puncture.framing)
    (Set.range (item l).outerCollar.collarMap)
  body_pw : Pairwise (fun k l => Disjoint (item k).lifted.model.toThickened.thickening
    (item l).lifted.model.toThickened.thickening)
  corner_lf : LocallyFinite (fun k => (item k).cornerChart.chart.imgBall)
  excision : P1ARelativeCollarExcision
    (fun k => (item k).outerCollar.collarMap '' outerCollarClosedHalf) r η_fill
    (stage3WhitneyObstacle P A.F)

/-- **Global Smooth Twisted Collar, Clean Corner, Lifted Clifford & Exact Excision Theorem**:
Unconditionally builds a complete `Close2CollarCornerFamily A` for any piece-scale Casson family `A`. -/
theorem exists_close2CollarCornerFamily
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))) :
    Nonempty (Close2CollarCornerFamily A) := by
  classical
  obtain ⟨D, N, b, ρ_c, Φ_col, W, r₀, hNcpt, _hIN, hNavoid, hNpw, hNlf, hNsmall,
    hρ, hsm, hinj, hbij, hsubN, hF, hG, hWlf, hr₀, hOpen_sub, _hImSub, hMatch, _⟩ :=
    exists_stage3_disc_whitney_family_with_excision_Boost A
  have hex : ∀ k : D.κ, Nonempty (Close2CollarCornerItem D k (N k) (ρ_c k) (Φ_col k) (W k)) := fun k =>
    exists_close2CollarCornerItem D k (b k) (W k) (hNsmall k) (hNavoid k)
      (hρ k).1 (hρ k).2 (hsm k) (hinj k) (hbij k) (hsubN k) (hF k) (hG k)
      (hr₀ k).1 (hr₀ k).2 (hOpen_sub k) (hMatch k)
  let item : ∀ k : D.κ, Close2CollarCornerItem D k (N k) (ρ_c k) (Φ_col k) (W k) :=
    fun k => Classical.choice (hex k)
  have hCol_sub_N (k : D.κ) : Set.range (item k).outerCollar.collarMap ⊆ N k := by
    rintro _ ⟨p, rfl⟩
    rw [← (item k).collarExt_eq p]
    exact interior_subset ((item k).collarExt_sub_N ⟨_, outerCollarAnnulus_mem_close2CollarDomain p, rfl⟩)
  have hbW_sub_col (k : D.κ) : Set.range (item k).b_W.map ⊆ Set.range (item k).outerCollar.collarMap := by
    rintro _ ⟨p, rfl⟩
    exact ⟨_, (item k).outerCollar.seam_eq p⟩
  have hBody_sub_N (k : D.κ) : (item k).lifted.model.toThickened.thickening ⊆ N k :=
    ((item k).lifted.body_in_tubNhd.trans
      ((Set.image_mono (close2_cliffordTubularNhd_one_subset_ball4.trans Metric.ball_subset_closedBall)).trans
        ((item k).cornerChart.chart.scaledEmbed_subset_imgBall (item k).cornerChart.scale_four.le))).trans
      ((item k).corner_imgBall_sub_N.trans interior_subset)
  have hPunc_sub_N (k : D.κ) : Set.range (item k).lifted.puncture.framing ⊆ N k :=
    ((item k).lifted.puncture_in_tubNhd.trans
      ((Set.image_mono (close2_cliffordTubularNhd_one_subset_ball4.trans Metric.ball_subset_closedBall)).trans
        ((item k).cornerChart.chart.scaledEmbed_subset_imgBall (item k).cornerChart.scale_four.le))).trans
      ((item k).corner_imgBall_sub_N.trans interior_subset)
  -- Build `P1ARelativeCollarExcision` in 1 call to `close2_relativeCollarExcision`!
  let U : D.κ → Set M := fun k => (item k).collarExt '' boostAnnulusOpen (1 / 8)
  have hOpen_homeo : ∀ k : D.κ,
      ∃ (hU : IsOpen (U k)) (e : boostAnnulusOpen (1 / 8) ≃ₜ U k),
        ∀ x : boostAnnulusOpen (1 / 8), (e x).1 = (item k).collarExt x.1 := fun k => by
    have hsub_dom : boostAnnulusOpen (1 / 8) ⊆ close2CollarDomain :=
      boostAnnulusOpen_eighth_subset_close2CollarDomain
    obtain ⟨ec, _, hec_src, hec_tgt, hec_symm, hec_apply⟩ :=
      openPartialHomeomorph_of_injOn_bijective_fderiv isOpen_close2CollarDomain
        (item k).collarExt_smooth (item k).collarExt_injOn (item k).collarExt_regular
    have hU_eq : U k = ec.symm '' boostAnnulusOpen (1 / 8) := by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, hec_symm x (hsub_dom hx)⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, (hec_symm x (hsub_dom hx)).symm⟩
    have hU_open : IsOpen (U k) := by
      rw [hU_eq]
      exact (ec.symm.isOpen_image_iff_of_subset_source (by simpa [hec_tgt] using hsub_dom)).mpr
        (isOpen_boostAnnulusOpen (1 / 8))
    let f : boostAnnulusOpen (1 / 8) → U k := fun x => ⟨(item k).collarExt x.1, ⟨x.1, x.2, rfl⟩⟩
    let g : U k → boostAnnulusOpen (1 / 8) := fun y =>
      ⟨ec y.1, by
        rcases y.2 with ⟨x, hx, hEq⟩
        rw [← hEq, hec_apply x (hsub_dom hx)]; exact hx⟩
    have hU_sub_src : U k ⊆ ec.source := by
      rw [hec_src]; exact Set.image_mono hsub_dom
    refine ⟨hU_open, {
      toFun := f
      invFun := g
      left_inv := fun x => Subtype.ext (hec_apply x.1 (hsub_dom x.2))
      right_inv := fun y => Subtype.ext (by
        rcases y.2 with ⟨x, hx, hEq⟩
        change (item k).collarExt (ec y.1) = y.1
        rw [← hEq, hec_apply x (hsub_dom hx)])
      continuous_toFun := continuous_induced_rng.mpr
        ((item k).collarExt_smooth.continuousOn.comp_continuous continuous_subtype_val
          fun x => hsub_dom x.2)
      continuous_invFun := continuous_induced_rng.mpr
        (ec.continuousOn.comp_continuous continuous_subtype_val fun y => hU_sub_src y.2)
    }, fun _ => rfl⟩
  choose hU_open Φ_homeo hΦ_val using hOpen_homeo
  have hU_sub_N (k : D.κ) : U k ⊆ N k :=
    (Set.image_mono boostAnnulusOpen_eighth_subset_close2CollarDomain).trans
      ((item k).collarExt_sub_N.trans interior_subset)
  have hB_sub (k : D.κ) : (item k).outerCollar.collarMap '' outerCollarClosedHalf ⊆ U k := by
    rintro _ ⟨p, hp, rfl⟩
    rw [← (item k).collarExt_eq p]
    refine ⟨handleToEuc4 p.1, ?_, rfl⟩
    have hp_box : handleToEuc4 p.1 ∈ boostAnnulusBox := by
      refine ⟨?_, ?_, ?_⟩
      · rw [euc4ToEuc2Prod_handleToEuc4]; exact hp
      · rw [euc4ToEuc2Prod_handleToEuc4]; exact norm_le_one_of_closedD2 p.1.1
      · rw [euc4ToEuc2Prod_handleToEuc4]; exact norm_le_one_of_closedD2 p.1.2
    exact ⟨by linarith only [hp_box.1], by linarith only [hp_box.2.1], by linarith only [hp_box.2.2]⟩
  have hB_iff (k : D.κ) (x : boostAnnulusOpen (1 / 8)) :
      (Φ_homeo k x).1 ∈ (item k).outerCollar.collarMap '' outerCollarClosedHalf ↔
        x.1 ∈ boostAnnulusBox := by
    rw [hΦ_val k x]
    constructor
    · rintro ⟨p, hp, hEq⟩
      rw [← (item k).collarExt_eq p] at hEq
      have hx_eq : handleToEuc4 p.1 = x.1 :=
        (item k).collarExt_injOn (outerCollarAnnulus_mem_close2CollarDomain p)
          (boostAnnulusOpen_eighth_subset_close2CollarDomain x.2) hEq
      rw [← hx_eq]
      refine ⟨?_, ?_, ?_⟩
      · rw [euc4ToEuc2Prod_handleToEuc4]; exact hp
      · rw [euc4ToEuc2Prod_handleToEuc4]; exact norm_le_one_of_closedD2 p.1.1
      · rw [euc4ToEuc2Prod_handleToEuc4]; exact norm_le_one_of_closedD2 p.1.2
    · intro hbox
      let p : outerCollarAnnulus :=
        ⟨(⟨(euc4ToEuc2Prod x.1).1, mem_closedBall_zero_iff.mpr hbox.2.1⟩,
          ⟨(euc4ToEuc2Prod x.1).2, mem_closedBall_zero_iff.mpr hbox.2.2⟩),
          by change (1 / 4 : ℝ) ≤ ‖(euc4ToEuc2Prod x.1).1‖; linarith only [hbox.1]⟩
      refine ⟨p, hbox.1, ?_⟩
      rw [← (item k).collarExt_eq p, show handleToEuc4 p.1 = x.1 from euc2ProdToEuc4_euc4ToEuc2Prod x.1]
  have hA_iff (k : D.κ) (x : boostAnnulusOpen (1 / 8)) :
      (Φ_homeo k x).1 ∈ stage3WhitneyObstacle P A.F ↔
        close2CollarEmbed (item k).r_e x.1 ∈ Set.range parabSheetF ∪ Set.range parabSheetG := by
    rw [hΦ_val k x]
    exact (item k).collarExt_obstacle_iff x.1 (boostAnnulusOpen_eighth_subset_close2CollarDomain x.2)
  let exc : P1ARelativeCollarExcision
      (fun k => (item k).outerCollar.collarMap '' outerCollarClosedHalf) r η_fill
      (stage3WhitneyObstacle P A.F) :=
    close2_relativeCollarExcision U hU_open (hNlf.subset hU_sub_N)
      (fun k l hkl => (hNpw hkl).mono (hU_sub_N k) (hU_sub_N l))
      (fun k => (hasControlDiameter_mono_radius
        (p1aPreparedDiscWhitneyLoopRadius_le_excision η_fill) (hNsmall k)).mono (hU_sub_N k))
      (fun k => (item k).r_e) (fun k => (item k).hr_e_pos) (fun k => (item k).hr_e_le)
      Φ_homeo hB_iff hB_sub hA_iff
  refine ⟨{
    D := D
    N := N
    b := b
    ρ_c := ρ_c
    Φ_col := Φ_col
    W := W
    item := item
    N_cpt := hNcpt
    N_avoid := hNavoid
    N_pw := hNpw
    N_lf := hNlf
    N_small := hNsmall
    hρ := hρ
    hΦ_F := hF
    hΦ_G := hG
    W_lf := hWlf
    b_W_pw := fun k l hkl => (hNpw hkl).mono ((hbW_sub_col k).trans (hCol_sub_N k))
      ((hbW_sub_col l).trans (hCol_sub_N l))
    outerCollar_small := fun k => (hasControlDiameter_mono_radius
      (p1aPreparedDiscWhitneyLoopRadius_le_piece (stage4PieceRadius_A3 η_fill)) (hNsmall k)).mono
      (hCol_sub_N k)
    outerCollar_lf := hNlf.subset hCol_sub_N
    outerCollar_pw := fun k l hkl => (hNpw hkl).mono (hCol_sub_N k) (hCol_sub_N l)
    outerCollar_avoid_bdy := fun k i => (hNavoid k).mono (hCol_sub_N k)
      ((Set.subset_iUnion (fun j => Set.range (P.boundary j).map) i).trans
        (Set.subset_union_right.trans Set.subset_union_left))
    body_disj_collar := fun k l => by
      by_cases hkl : k = l
      · subst l; exact (item k).body_disjoint_collar
      · exact (hNpw hkl).mono (hBody_sub_N k) (hCol_sub_N l)
    puncture_disj_collar := fun k l => by
      by_cases hkl : k = l
      · subst l; exact (item k).puncture_disjoint_collar
      · exact (hNpw hkl).mono (hPunc_sub_N k) (hCol_sub_N l)
    body_pw := fun k l hkl => (hNpw hkl).mono (hBody_sub_N k) (hBody_sub_N l)
    corner_lf := hNlf.subset fun k => (item k).corner_imgBall_sub_N.trans interior_subset
    excision := exc
  }⟩

theorem exists_close2_smoothCollar_corner_and_excision_family
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))) :
    ∃ (D : Stage3DiscWhitneyArcs_A4 A) (N : D.κ → Set M)
      (_b : D.κ → Bool) (ρ_c : D.κ → ℝ) (Φ_col : D.κ → Euc4 → M)
      (W : ∀ k : D.κ, FramedWhitneyDiscOnCollar4D r
        (p1aPreparedDiscWhitneyRadius (stage4PieceRadius_A3 η_fill))
        (K ∪ ⋃ i, Set.range (P.boundary i).map) (ρ_c k) (Φ_col k))
      (item : ∀ k : D.κ, Close2CollarCornerItem D k (N k) (ρ_c k) (Φ_col k) (W k)),
      Pairwise (fun k l => Disjoint (Set.range (item k).b_W.map) (Set.range (item l).b_W.map)) ∧
      (∀ k, HasControlDiameter r (stage4PieceRadius_A3 η_fill) (Set.range (item k).outerCollar.collarMap)) ∧
      LocallyFinite (fun k => Set.range (item k).outerCollar.collarMap) ∧
      Pairwise (fun k l => Disjoint (Set.range (item k).outerCollar.collarMap)
        (Set.range (item l).outerCollar.collarMap)) ∧
      (∀ k i, Disjoint (Set.range (item k).outerCollar.collarMap) (Set.range (P.boundary i).map)) ∧
      (∀ k l, Disjoint (item k).lifted.model.toThickened.thickening
        (Set.range (item l).outerCollar.collarMap)) ∧
      (∀ k l, Disjoint (Set.range (item k).lifted.puncture.framing)
        (Set.range (item l).outerCollar.collarMap)) ∧
      Pairwise (fun k l => Disjoint (item k).lifted.model.toThickened.thickening
        (item l).lifted.model.toThickened.thickening) ∧
      LocallyFinite (fun k => (item k).cornerChart.chart.imgBall) ∧
      Nonempty (P1ARelativeCollarExcision
        (fun k => (item k).outerCollar.collarMap '' outerCollarClosedHalf) r η_fill
        (stage3WhitneyObstacle P A.F)) := by
  obtain ⟨fam⟩ := exists_close2CollarCornerFamily A
  exact ⟨fam.D, fam.N, fam.b, fam.ρ_c, fam.Φ_col, fam.W, fam.item,
    fam.b_W_pw, fam.outerCollar_small, fam.outerCollar_lf, fam.outerCollar_pw,
    fam.outerCollar_avoid_bdy, fam.body_disj_collar, fam.puncture_disj_collar,
    fam.body_pw, fam.corner_lf, ⟨fam.excision⟩⟩

end ManifoldCollarAndCorner

#print axioms close2_thickening_subset_boostParabOpen
#print axioms close2CornerEmbedUnit_dist_parabLensBdry4D_of_tubNhd
#print axioms close2CornerEmbedUnit_tubNhd_disjoint_thickening
#print axioms exists_close2CollarCornerItem
#print axioms exists_close2CollarCornerFamily
#print axioms exists_close2_smoothCollar_corner_and_excision_family

end Poincare4DModern.Core
