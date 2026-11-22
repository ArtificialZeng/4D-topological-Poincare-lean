import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.UnitInterval

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Metric Topology

namespace Poincare4D.H1.Handle.I3W

private abbrev D2 := EuclideanSpace ℝ (Fin 2)

/-- Pure planar geometry of the shifted disk `closedBall c R` where `c = (0, -a)` and
`R = √(1 + a^2 + 2 a y₀)` with `y₀ ∈ [-1/8, 0)` and tiny `a > 0`. -/
def shiftCenter (a : ℝ) : D2 :=
  WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then (0 : ℝ) else -a)

def shiftRadius (a y₀ : ℝ) : ℝ :=
  Real.sqrt (1 + a ^ 2 + 2 * a * y₀)

theorem shiftCenter_norm {a : ℝ} (ha : 0 < a) : ‖shiftCenter a‖ = a := by
  rw [EuclideanSpace.norm_eq]; simp [shiftCenter, Fin.sum_univ_two]; exact Real.sqrt_sq ha.le

theorem shiftRadius_sq {a y₀ : ℝ} (hy0 : -1 / 8 ≤ y₀) (ha0 : 0 < a) (ha4 : a ≤ 1 / 16) :
    shiftRadius a y₀ ^ 2 = 1 + a ^ 2 + 2 * a * y₀ :=
  Real.sq_sqrt (by nlinarith)

theorem shiftRadius_bounds {a y₀ : ℝ} (hy0 : -1 / 8 ≤ y₀) (_hyNeg : y₀ < 0)
    (ha0 : 0 < a) (ha1 : a ≤ -y₀ / 4) (ha4 : a ≤ 1 / 16) :
    3 / 4 < shiftRadius a y₀ ∧ shiftRadius a y₀ < 1 ∧ 1 - shiftRadius a y₀ < a := by
  have hsq := shiftRadius_sq hy0 ha0 ha4
  have hnn : 0 ≤ shiftRadius a y₀ := Real.sqrt_nonneg _
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

theorem norm_sub_shiftCenter_sq (a : ℝ) (w : D2) :
    ‖w - shiftCenter a‖ ^ 2 = ‖w‖ ^ 2 + 2 * a * w.ofLp 1 + a ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, shiftCenter]; ring

theorem unit_circle_upper_band_dist {δ₁ y₀ : ℝ} (hδ₁ : 0 < δ₁) (hy0 : -1 / 8 ≤ y₀)
    (h2y : -2 * y₀ ≤ δ₁ / 2) {w : D2} (hwS : w ∈ sphere (0 : D2) 1)
    (hwy : 2 * y₀ ≤ w.ofLp 1) (hNeg : ¬ 0 ≤ w.ofLp 1) :
    ∃ u : D2, u ∈ sphere (0 : D2) 1 ∧ 0 ≤ u.ofLp 1 ∧ dist w u < δ₁ := by
  let u : D2 := WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then (if 0 ≤ w.ofLp 0 then 1 else -1) else 0)
  have huS : u ∈ sphere (0 : D2) 1 := by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]; simp [u]
  refine ⟨u, huS, by simp [u], ?_⟩
  have hsq : w.ofLp 0 ^ 2 + w.ofLp 1 ^ 2 = 1 := by
    have h1 : ‖w‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp hwS]; norm_num
    rw [EuclideanSpace.norm_sq_eq] at h1; simpa [Fin.sum_univ_two] using h1
  have hDistSq : dist w u ^ 2 < δ₁ ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq]; simp [Fin.sum_univ_two, u, Real.dist_eq, sq_abs]
    split_ifs with hx
    · have : 1 - w.ofLp 0 ≤ 1 - w.ofLp 0 ^ 2 := by nlinarith
      nlinarith
    · have : 1 + w.ofLp 0 ≤ 1 - w.ofLp 0 ^ 2 := by nlinarith
      nlinarith
  nlinarith [dist_nonneg (x := w) (y := u)]

theorem shift_ball_upper_lt_one {a y₀ : ℝ} (hy0 : -1 / 8 ≤ y₀) (ha0 : 0 < a) (ha4 : a ≤ 1 / 16)
    {w : D2} (hwc : ‖w - shiftCenter a‖ ≤ shiftRadius a y₀) (hwy : y₀ < w.ofLp 1) :
    ‖w‖ < 1 := by
  have hsq : ‖w - shiftCenter a‖ ^ 2 ≤ shiftRadius a y₀ ^ 2 := by nlinarith [norm_nonneg (w - shiftCenter a)]
  rw [norm_sub_shiftCenter_sq, shiftRadius_sq hy0 ha0 ha4] at hsq
  nlinarith [norm_nonneg w]

theorem shift_out_ball_near_upper_arc {a y₀ η₂ : ℝ} (hy0 : -1 / 8 ≤ y₀) (hyNeg : y₀ < 0)
    (ha0 : 0 < a) (ha1 : a ≤ -y₀ / 4) (ha2 : a ≤ η₂ / 8) (ha4 : a ≤ 1 / 16)
    {w : D2} (hwD : w ∈ closedBall (0 : D2) 1) (hwc : shiftRadius a y₀ ≤ ‖w - shiftCenter a‖) :
    ∃ u : D2, u ∈ sphere (0 : D2) 1 ∧ 2 * y₀ ≤ u.ofLp 1 ∧ dist w u < η₂ := by
  have hB := shiftRadius_bounds hy0 hyNeg ha0 ha1 ha4
  have hwLe : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.mp hwD
  have hsq : shiftRadius a y₀ ^ 2 ≤ ‖w - shiftCenter a‖ ^ 2 := by nlinarith [hB.1]
  rw [norm_sub_shiftCenter_sq, shiftRadius_sq hy0 ha0 ha4] at hsq
  have hyAbs : |w.ofLp 1| ≤ 1 := by
    have h1 : w.ofLp 1 ^ 2 ≤ ‖w‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]; positivity
    have h2 : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have h1mSq : 1 - ‖w‖ ^ 2 ≤ 4 * a := by nlinarith [(abs_le.mp hyAbs).1, (abs_le.mp hyAbs).2]
  have hwPos : 1 / 2 < ‖w‖ := by nlinarith [norm_nonneg w]
  let u : D2 := ‖w‖⁻¹ • w
  have huS : u ∈ sphere (0 : D2) 1 := mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)), inv_mul_cancel₀ (by linarith)])
  have huY : 2 * y₀ ≤ u.ofLp 1 := by
    change 2 * y₀ ≤ ‖w‖⁻¹ * w.ofLp 1
    have hinvLe : ‖w‖⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have hwy : y₀ ≤ w.ofLp 1 := by nlinarith
    by_cases h0 : 0 ≤ w.ofLp 1
    · have : 0 ≤ ‖w‖⁻¹ * w.ofLp 1 := mul_nonneg (inv_nonneg.mpr (by linarith)) h0; linarith
    · nlinarith
  have hDist : dist w u < η₂ := by
    have hEq : w - u = (1 - ‖w‖⁻¹) • w := by rw [sub_smul, one_smul]
    rw [dist_eq_norm, hEq, norm_smul, Real.norm_eq_abs]
    have hle : 1 ≤ ‖w‖⁻¹ := (one_le_inv₀ (by linarith)).mpr hwLe
    rw [abs_of_nonpos (by linarith)]
    have h1 : -(1 - ‖w‖⁻¹) * ‖w‖ = 1 - ‖w‖ := by field_simp [show ‖w‖ ≠ 0 by linarith]; ring
    rw [h1]; nlinarith
  exact ⟨u, huS, huY, hDist⟩

theorem shift_sphere_mid_near_upper_arc {a y₀ η₂ : ℝ} (hy0 : -1 / 8 ≤ y₀) (hyNeg : y₀ < 0)
    (ha0 : 0 < a) (ha1 : a ≤ -y₀ / 4) (ha2 : a ≤ η₂ / 8) (ha4 : a ≤ 1 / 16)
    {w : D2} (hwc : ‖w - shiftCenter a‖ = shiftRadius a y₀)
    (hwy : w.ofLp 1 ≤ y₀) (hwy2 : 2 * y₀ < w.ofLp 1) :
    ∃ u : D2, u ∈ sphere (0 : D2) 1 ∧ 2 * y₀ ≤ u.ofLp 1 ∧ dist w u < η₂ := by
  have hsq : ‖w‖ ^ 2 = 1 + 2 * a * (y₀ - w.ofLp 1) := by
    have h1 : ‖w - shiftCenter a‖ ^ 2 = shiftRadius a y₀ ^ 2 := by rw [hwc]
    rw [norm_sub_shiftCenter_sq, shiftRadius_sq hy0 ha0 ha4] at h1; linarith
  have hwGe1 : 1 ≤ ‖w‖ := by nlinarith [norm_nonneg w]
  let u : D2 := ‖w‖⁻¹ • w
  have huS : u ∈ sphere (0 : D2) 1 := mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)), inv_mul_cancel₀ (by linarith)])
  have hinv : ‖w‖⁻¹ ≤ 1 := (inv_le_one₀ (by linarith)).mpr hwGe1
  have huY : 2 * y₀ ≤ u.ofLp 1 := by change 2 * y₀ ≤ ‖w‖⁻¹ * w.ofLp 1; nlinarith
  have hDist : dist w u < η₂ := by
    have hEq : w - u = (1 - ‖w‖⁻¹) • w := by rw [sub_smul, one_smul]
    rw [dist_eq_norm, hEq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    have h1 : (1 - ‖w‖⁻¹) * ‖w‖ = ‖w‖ - 1 := by field_simp [show ‖w‖ ≠ 0 by linarith]
    rw [h1]; nlinarith
  exact ⟨u, huS, huY, hDist⟩

theorem shift_sphere_lower_gt_one {a y₀ : ℝ} (hy0 : -1 / 8 ≤ y₀) (hyNeg : y₀ < 0)
    (ha0 : 0 < a) (ha4 : a ≤ 1 / 16)
    {w : D2} (hwc : ‖w - shiftCenter a‖ = shiftRadius a y₀) (hwy2 : w.ofLp 1 ≤ 2 * y₀) :
    1 < ‖w‖ := by
  have hsq : ‖w‖ ^ 2 = 1 + 2 * a * (y₀ - w.ofLp 1) := by
    have h1 : ‖w - shiftCenter a‖ ^ 2 = shiftRadius a y₀ ^ 2 := by rw [hwc]
    rw [norm_sub_shiftCenter_sq, shiftRadius_sq hy0 ha0 ha4] at h1; linarith
  nlinarith [norm_nonneg w]

theorem shift_homotopy_bounds {a y₀ : ℝ} (hy0 : -1 / 8 ≤ y₀) (hyNeg : y₀ < 0)
    (ha0 : 0 < a) (ha1 : a ≤ -y₀ / 4) (ha4 : a ≤ 1 / 16)
    (t : unitInterval) {q : D2} (hq : q ∈ sphere (0 : D2) 1) :
    let p : D2 := (1 - (t : ℝ)) • (shiftCenter a + shiftRadius a y₀ • q) + (t : ℝ) • q
    dist p q ≤ 2 * a ∧
    (y₀ / 2 ≤ q.ofLp 1 → ‖shiftCenter a + shiftRadius a y₀ • q‖ ≤ 1) ∧
    (q.ofLp 1 < 2 * y₀ → (t : ℝ) < 1 → 1 < ‖p‖) := by
  intro p
  have hB := shiftRadius_bounds hy0 hyNeg ha0 ha1 ha4
  have hqN : ‖q‖ = 1 := mem_sphere_zero_iff_norm.mp hq
  have hqSq : q.ofLp 0 ^ 2 + q.ofLp 1 ^ 2 = 1 := by
    have h1 : ‖q‖ ^ 2 = 1 := by rw [hqN]; norm_num
    rw [EuclideanSpace.norm_sq_eq] at h1; simpa [Fin.sum_univ_two] using h1
  have hRsq := shiftRadius_sq hy0 ha0 ha4
  refine ⟨?_, ?_, ?_⟩
  · have hEq : p - q = (1 - (t : ℝ)) • (shiftCenter a + (shiftRadius a y₀ - 1) • q) := by dsimp [p]; module
    rw [dist_eq_norm, hEq, norm_smul, Real.norm_of_nonneg (by linarith [t.property.2])]
    have hle : ‖shiftCenter a + (shiftRadius a y₀ - 1) • q‖ ≤
        ‖shiftCenter a‖ + ‖(shiftRadius a y₀ - 1) • q‖ := norm_add_le _ _
    rw [shiftCenter_norm ha0, norm_smul, Real.norm_eq_abs, abs_of_neg (by linarith [hB.2.1]), hqN] at hle
    nlinarith [t.property.1, t.property.2, hB.2.2]
  · intro hqy2
    have hsq : ‖shiftCenter a + shiftRadius a y₀ • q‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, shiftCenter]
      have h1 : shiftRadius a y₀ ^ 2 * (q.ofLp 0 ^ 2 + q.ofLp 1 ^ 2) = shiftRadius a y₀ ^ 2 := by rw [hqSq, mul_one]
      have hRpos : 3 / 4 < shiftRadius a y₀ := hB.1
      have hRq : -2 * a * shiftRadius a y₀ * q.ofLp 1 ≤ -a * y₀ := by
        by_cases h0 : 0 ≤ q.ofLp 1
        · have h1 : 0 ≤ 2 * a * shiftRadius a y₀ * q.ofLp 1 := by positivity
          have h2 : 0 ≤ -a * y₀ := by nlinarith [mul_neg_of_pos_of_neg ha0 hyNeg]
          linarith
        · have h1 : 0 ≤ 2 * a * (-q.ofLp 1) := by nlinarith
          have h2 : 2 * a * (-q.ofLp 1) * shiftRadius a y₀ ≤ 2 * a * (-q.ofLp 1) * 1 :=
            mul_le_mul_of_nonneg_left hB.2.1.le h1
          nlinarith
      nlinarith
    nlinarith [norm_nonneg (shiftCenter a + shiftRadius a y₀ • q)]
  · intro hqy htlt
    have h1mt : 0 < 1 - (t : ℝ) := by linarith
    have hsq : 1 < ‖p‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, p, shiftCenter]
      let u : ℝ := (1 - (t : ℝ)) * shiftRadius a y₀ + (t : ℝ)
      have hu : u = 1 - (1 - (t : ℝ)) * (1 - shiftRadius a y₀) := by dsimp [u]; ring
      have hCross : (1 - (t : ℝ)) * (shiftRadius a y₀ * q.ofLp 0) + (t : ℝ) * q.ofLp 0 = u * q.ofLp 0 := by
        dsimp [u]; ring
      have hCross1 : -((1 - (t : ℝ)) * a) + (1 - (t : ℝ)) * (shiftRadius a y₀ * q.ofLp 1) + (t : ℝ) * q.ofLp 1 =
          u * q.ofLp 1 - (1 - (t : ℝ)) * a := by dsimp [u]; ring
      rw [hCross, hCross1]
      have hExp : (u * q.ofLp 0) ^ 2 + (u * q.ofLp 1 - (1 - (t : ℝ)) * a) ^ 2 =
          u ^ 2 - 2 * u * (1 - (t : ℝ)) * a * q.ofLp 1 + ((1 - (t : ℝ)) * a) ^ 2 := by
        have : (u * q.ofLp 0) ^ 2 + (u * q.ofLp 1) ^ 2 = u ^ 2 := by
          calc (u * q.ofLp 0) ^ 2 + (u * q.ofLp 1) ^ 2 = u ^ 2 * (q.ofLp 0 ^ 2 + q.ofLp 1 ^ 2) := by ring
            _ = u ^ 2 := by rw [hqSq, mul_one]
        nlinarith
      rw [hExp]
      have h1mR : 1 - shiftRadius a y₀ < -(8 / 7) * a * y₀ := by nlinarith [hB.1]
      have huGe : 3 / 4 < u := by nlinarith [hB.1, t.property.1, t.property.2]
      have huLe : u ≤ 1 := by nlinarith [hB.2.1, t.property.1, t.property.2]
      have h1mu : 1 - u < (1 - (t : ℝ)) * (-(8 / 7) * a * y₀) := by
        rw [hu, sub_sub_cancel]; exact mul_lt_mul_of_pos_left h1mR h1mt
      have huSq : 1 - u ^ 2 < 2 * (1 - (t : ℝ)) * (-(8 / 7) * a * y₀) := by nlinarith
      have hA : (3 / 4 : ℝ) * (-2 * y₀) < u * (-q.ofLp 1) :=
        mul_lt_mul huGe (by linarith) (by linarith) (by linarith)
      have hTerm : 2 * (3 / 4 : ℝ) * (1 - (t : ℝ)) * a * (-2 * y₀) < -2 * u * (1 - (t : ℝ)) * a * q.ofLp 1 := by
        have hm := mul_lt_mul_of_pos_left hA (by positivity : 0 < 2 * (1 - (t : ℝ)) * a)
        linarith
      have hC : 2 * (1 - (t : ℝ)) * (-(8 / 7) * a * y₀) < 2 * (3 / 4 : ℝ) * (1 - (t : ℝ)) * a * (-2 * y₀) := by
        have hm : 0 < (1 - (t : ℝ)) * a * (-y₀) := mul_pos (mul_pos h1mt ha0) (by linarith)
        linarith
      nlinarith [sq_nonneg ((1 - (t : ℝ)) * a)]
    nlinarith [norm_nonneg p]

end Poincare4D.H1.Handle.I3W
