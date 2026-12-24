import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31S_00E1A_StereoCharts4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.5` `ChildB` Dual Sphere (`S31S`) — Module 00E1B: Exact Cap Balls & `GL⁺(2, ℝ)` Path
(`BKKPR15_16Stage4_SwarmP1AF3_S31S_00E1B_CapBallsAndGL2Path4D`)

1. `S31SCapBallData` & `s31s_exists_stereoPlus_cap_balls`: exact convex closed Euclidean balls
   `B_+, B_- ⊆ ball 0 (1/2)` mapping onto `{‖u‖ ≤ 1/2 - r₀}` on the two contraction caps under
   `s31sRotZ swarmZeroAngle ∘ s31sInvStereoPlus ∘ (4 • s31sReflY flipY ·)`.
2. `S31SGL2PosPath` & `s31s_exists_gl2_pos_path`: explicit QR path `I₂ → M` in `GL⁺(2, ℝ)` with
   closed-form smooth inverse and uniform Lipschitz/operator-norm bounds.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators RealInnerProductSpace Classical

section S31SCapBallsAndGL2

/-- Exact convex Euclidean cap-ball correspondence data for `s31sRotZ swarmZeroAngle ∘ s31sInvStereoPlus ∘ (4 • s31sReflY flipY ·)`. -/
structure S31SCapBallData (r₀ : ℝ) (flipY : Bool) where
  c_s : Bool → Euc 2
  R_s : Bool → ℝ
  δ_s : Bool → ℝ
  φ_s : Bool → Euc 2 → Euc 2
  hR_pos : ∀ s, 0 < R_s s
  hδ_pos : ∀ s, 0 < δ_s s
  hBall_half : ∀ s, Metric.closedBall (c_s s) (R_s s + δ_s s) ⊆ Metric.ball (0 : Euc 2) (1 / 2)
  hBalls_disj : Disjoint (Metric.closedBall (c_s true) (R_s true)) (Metric.closedBall (c_s false) (R_s false))
  hφ_cd : ∀ s, ContDiff ℝ ∞ (φ_s s)
  hφ_bij : ∀ s z, z ∈ Metric.closedBall (c_s s) (R_s s) → Function.Bijective (fderiv ℝ (φ_s s) z)
  hφ_inj : ∀ s, Set.InjOn (φ_s s) (Metric.closedBall (c_s s) (R_s s))
  hφ_image : ∀ s, φ_s s '' Metric.closedBall (c_s s) (R_s s) = Metric.closedBall (0 : Euc 2) (1 / 2 - r₀)
  hφ_image_open : ∀ s, φ_s s '' Metric.ball (c_s s) (R_s s) = Metric.ball (0 : Euc 2) (1 / 2 - r₀)
  hφ_le1 : ∀ s z, z ∈ Metric.ball (c_s s) (R_s s + δ_s s) → ‖φ_s s z‖ ≤ 1
  hCap_eq : ∀ s z (hz : z ∈ Metric.ball (c_s s) (R_s s + δ_s s)),
    s31sRotZ swarmZeroAngle (s31sInvStereoPlus ((4 : ℝ) • s31sReflY flipY z)) =
      (swarmContractionCapParam s ⟨φ_s s z, mem_closedBall_zero_iff.mpr (hφ_le1 s z hz)⟩).1
  hZ_gt_half : ∀ s z, z ∈ Metric.ball (c_s s) (R_s s + δ_s s) →
    (1 / 2 : ℝ) < |(s31sRotZ swarmZeroAngle (s31sInvStereoPlus ((4 : ℝ) • s31sReflY flipY z))) 2|
  hMem_iff : ∀ s (z : Euc 2) (u : ClosedD2),
    s31sRotZ swarmZeroAngle (s31sInvStereoPlus ((4 : ℝ) • s31sReflY flipY z)) =
      (swarmContractionCapParam s u).1 →
    (‖(u : Euc 2)‖ ≤ 1 / 2 - r₀ ↔ z ∈ Metric.closedBall (c_s s) (R_s s)) ∧
    (‖(u : Euc 2)‖ < 1 / 2 - r₀ ↔ z ∈ Metric.ball (c_s s) (R_s s))

set_option maxHeartbeats 600000 in
theorem s31s_exists_stereoPlus_cap_balls
    {r₀ : ℝ} (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < 1 / 4) (flipY : Bool) :
    Nonempty (S31SCapBallData r₀ flipY) := by
  let c : ℝ := Real.sqrt (1 - (3 / 4 : ℝ) * (1 / 2 - r₀) ^ 2)
  have h1c2_pos : 0 < (3 / 4 : ℝ) * (1 / 2 - r₀) ^ 2 := by nlinarith
  have h1c2_lt : (3 / 4 : ℝ) * (1 / 2 - r₀) ^ 2 < 3 / 16 := by nlinarith
  have hc2 : c ^ 2 = 1 - (3 / 4 : ℝ) * (1 / 2 - r₀) ^ 2 := Real.sq_sqrt (by linarith)
  have hc_gt : (9 / 10 : ℝ) < c := by
    have hsq : (9 / 10 : ℝ) ^ 2 < c ^ 2 := by linarith
    nlinarith [Real.sqrt_nonneg (1 - (3 / 4 : ℝ) * (1 / 2 - r₀) ^ 2)]
  have hc_pos : 0 < c := by linarith
  have hc_lt1 : c < 1 := by
    have hsq : c ^ 2 < 1 ^ 2 := by linarith
    nlinarith [Real.sqrt_nonneg (1 - (3 / 4 : ℝ) * (1 / 2 - r₀) ^ 2)]
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let sgn_b (s : Bool) : ℝ := (if s then 1 else -1) * (if flipY then -1 else 1)
  have hsgn_sq (s : Bool) : sgn_b s ^ 2 = 1 := by cases s <;> cases flipY <;> norm_num [sgn_b]
  let c_s (s : Bool) : Euc 2 := WithLp.toLp 2 ![0, sgn_b s / (4 * c)]
  let R_s (_ : Bool) : ℝ := (Real.sqrt 3 / 2 * (1 / 2 - r₀)) / (4 * c)
  have hR_pos (s : Bool) : 0 < R_s s := div_pos (by nlinarith) (by positivity)
  have hR_sq (s : Bool) : R_s s ^ 2 = (1 - c ^ 2) / (16 * c ^ 2) := by
    dsimp only [R_s]
    have hnum : (Real.sqrt 3 / 2 * (1 / 2 - r₀)) ^ 2 = 1 - c ^ 2 := by nlinarith [hc2, hsqrt3_sq]
    rw [div_pow, hnum]; ring
  have hR_lt : ∀ s, R_s s < 1 / (8 * c) := fun s => by
    have hsq : R_s s ^ 2 < (1 / (8 * c)) ^ 2 := by
      rw [hR_sq s, div_pow]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
    nlinarith [hR_pos s, div_pos zero_lt_one (by linarith : (0 : ℝ) < 8 * c)]
  let δ_s (_ : Bool) : ℝ := 1 / 64
  have hδ_pos (s : Bool) : 0 < δ_s s := by norm_num [δ_s]
  have hc_norm (s : Bool) : ‖c_s s‖ = 1 / (4 * c) := by
    have hsq : ‖c_s s‖ ^ 2 = (1 / (4 * c)) ^ 2 := by
      rw [s31s_euc2_norm_sq]; simp [c_s, div_pow, hsgn_sq]; ring
    nlinarith [norm_nonneg (c_s s), div_pos zero_lt_one (by linarith : (0 : ℝ) < 4 * c)]
  have hBall_half (s : Bool) : Metric.closedBall (c_s s) (R_s s + δ_s s) ⊆ Metric.ball (0 : Euc 2) (1 / 2) := by
    intro z hz; rw [Metric.mem_closedBall, dist_eq_norm] at hz; rw [Metric.mem_ball, dist_zero_right]
    have htri : ‖z‖ ≤ ‖z - c_s s‖ + ‖c_s s‖ := by simpa using norm_add_le (z - c_s s) (c_s s)
    have h1 : 1 / (4 * c) + 1 / (8 * c) = 3 / (8 * c) := by field_simp [hc_pos.ne']; ring
    have h2 : 3 / (8 * c) < 3 / (8 * (9 / 10)) := div_lt_div_of_pos_left (by norm_num) (by linarith) (by linarith)
    dsimp only [δ_s] at hz; linarith [hR_lt s, hc_norm s]
  have hBalls_disj : Disjoint (Metric.closedBall (c_s true) (R_s true)) (Metric.closedBall (c_s false) (R_s false)) := by
    rw [Set.disjoint_left]; intro z hz1 hz2; rw [Metric.mem_closedBall, dist_eq_norm] at hz1 hz2
    have hdist : ‖c_s true - c_s false‖ = 1 / (2 * c) := by
      have hsq : ‖c_s true - c_s false‖ ^ 2 = (1 / (2 * c)) ^ 2 := by
        rw [s31s_euc2_norm_sq]; cases flipY <;> simp [c_s, sgn_b] <;> field_simp [hc_pos.ne'] <;> ring
      nlinarith [norm_nonneg (c_s true - c_s false), div_pos zero_lt_one (by linarith : (0 : ℝ) < 2 * c)]
    have htri : ‖c_s true - c_s false‖ ≤ ‖z - c_s true‖ + ‖z - c_s false‖ := by
      have h := norm_sub_le (z - c_s false) (z - c_s true)
      have heq : (z - c_s false) - (z - c_s true) = c_s true - c_s false := by abel
      rw [heq] at h; linarith
    have hsum : 1 / (8 * c) + 1 / (8 * c) = 1 / (4 * c) := by field_simp [hc_pos.ne']; ring
    have hlt : 1 / (4 * c) < 1 / (2 * c) := by field_simp [hc_pos.ne']; linarith
    linarith [hR_lt true, hR_lt false]
  let P_map (z : Euc 2) : Euc 3 := s31sRotZ swarmZeroAngle (s31sInvStereoPlus ((4 : ℝ) • s31sReflY flipY z))
  have hP_cd : ContDiff ℝ ∞ P_map :=
    (s31sRotZ swarmZeroAngle).contDiff.comp (contDiff_s31sInvStereoPlus.comp ((s31sReflY flipY).contDiff.const_smul (4 : ℝ)))
  have hP_norm (z : Euc 2) : ‖P_map z‖ = 1 := by dsimp only [P_map]; rw [s31sRotZ_norm, s31sInvStereoPlus_norm]
  have hP_z (z : Euc 2) : P_map z 2 = (if flipY then -8 * z 1 else 8 * z 1) / (16 * ‖z‖ ^ 2 + 1) := by
    dsimp only [P_map]; rw [s31sRotZ_apply]
    change 2 * (((4 : ℝ) • s31sReflY flipY z) 1) / (‖(4 : ℝ) • s31sReflY flipY z‖ ^ 2 + 1) = _
    have hn : ‖(4 : ℝ) • s31sReflY flipY z‖ ^ 2 = 16 * ‖z‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), s31sReflY_norm]; ring
    rw [hn]; cases flipY <;> simp [s31sReflY, PiLp.smul_apply] <;> ring
  have hP_sgn_z (s : Bool) (z : Euc 2) : (if s then P_map z 2 else -P_map z 2) = 8 * sgn_b s * z 1 / (16 * ‖z‖ ^ 2 + 1) := by
    rw [hP_z]; cases s <;> cases flipY <;> simp [sgn_b] <;> ring
  have hQuad_eq (s : Bool) (z : Euc 2) :
      c * (16 * ‖z‖ ^ 2 + 1) - 8 * sgn_b s * z 1 = 16 * c * (‖z - c_s s‖ ^ 2 - R_s s ^ 2) := by
    have hzc : ‖z - c_s s‖ ^ 2 = z 0 ^ 2 + (z 1 - sgn_b s / (4 * c)) ^ 2 := by rw [s31s_euc2_norm_sq]; simp [c_s]
    rw [hzc, hR_sq s, s31s_euc2_norm_sq]; field_simp [hc_pos.ne']; ring_nf; rw [hsgn_sq s]; ring
  have hZ_ge_iff (s : Bool) (z : Euc 2) : c ≤ (if s then P_map z 2 else -P_map z 2) ↔ z ∈ Metric.closedBall (c_s s) (R_s s) := by
    have hden : 0 < 16 * ‖z‖ ^ 2 + 1 := by positivity
    rw [hP_sgn_z, le_div_iff₀ hden, Metric.mem_closedBall, dist_eq_norm]; have hq := hQuad_eq s z
    constructor <;> intro h
    · have hsq : ‖z - c_s s‖ ^ 2 ≤ R_s s ^ 2 := by nlinarith only [h, hq, hc_pos]
      nlinarith only [hsq, norm_nonneg (z - c_s s), hR_pos s]
    · have hsq : ‖z - c_s s‖ ^ 2 ≤ R_s s ^ 2 := by nlinarith only [h, norm_nonneg (z - c_s s), hR_pos s]
      nlinarith only [hsq, hq, hc_pos]
  have hZ_gt_iff (s : Bool) (z : Euc 2) : c < (if s then P_map z 2 else -P_map z 2) ↔ z ∈ Metric.ball (c_s s) (R_s s) := by
    have hden : 0 < 16 * ‖z‖ ^ 2 + 1 := by positivity
    rw [hP_sgn_z, lt_div_iff₀ hden, Metric.mem_ball, dist_eq_norm]; have hq := hQuad_eq s z
    constructor <;> intro h
    · have hsq : ‖z - c_s s‖ ^ 2 < R_s s ^ 2 := by nlinarith only [h, hq, hc_pos]
      nlinarith only [hsq, norm_nonneg (z - c_s s), hR_pos s]
    · have hsq : ‖z - c_s s‖ ^ 2 < R_s s ^ 2 := by nlinarith only [h, norm_nonneg (z - c_s s), hR_pos s]
      nlinarith only [hsq, hq, hc_pos]
  have hZ_ball_gt_half (s : Bool) (z : Euc 2) (hz : z ∈ Metric.ball (c_s s) (R_s s + δ_s s)) :
      (1 / 2 : ℝ) < (if s then P_map z 2 else -P_map z 2) := by
    have hden : 0 < 16 * ‖z‖ ^ 2 + 1 := by positivity
    rw [hP_sgn_z, lt_div_iff₀ hden]; rw [Metric.mem_ball, dist_eq_norm] at hz
    have hq := hQuad_eq s z
    have hzn : ‖z‖ < 1 / 2 := by have := hBall_half s (Metric.ball_subset_closedBall hz); rwa [Metric.mem_ball, dist_zero_right] at this
    have h16z : 16 * ‖z‖ ^ 2 + 1 < 5 := by nlinarith [norm_nonneg z]
    have hRle : R_s s < 1 / (8 * (9 / 10)) := (hR_lt s).trans (div_lt_div_of_pos_left zero_lt_one (by linarith) (by linarith))
    have hdiff : ‖z - c_s s‖ ^ 2 - R_s s ^ 2 < 2 * R_s s * (1 / 64) + (1 / 64) ^ 2 := by
      dsimp only [δ_s] at hz
      have h1 : ‖z - c_s s‖ ^ 2 < (R_s s + 1 / 64) ^ 2 := by nlinarith only [norm_nonneg (z - c_s s), hR_pos s, hz]
      nlinarith only [h1]
    have h16c : 16 * c * (‖z - c_s s‖ ^ 2 - R_s s ^ 2) < 16 * 1 * (2 * (1 / (8 * (9 / 10))) * (1 / 64) + (1 / 64) ^ 2) := by
      by_cases hnn : 0 ≤ ‖z - c_s s‖ ^ 2 - R_s s ^ 2 <;> nlinarith only [hc_lt1, hc_pos, hRle, hdiff, hnn]
    nlinarith only [h16z, hc_gt, hq, h16c]
  let φ_s (_ : Bool) (z : Euc 2) : Euc 2 := (-(2 / Real.sqrt 3)) • WithLp.toLp 2 ![P_map z 0, P_map z 1]
  have hφ_cd (s : Bool) : ContDiff ℝ ∞ (φ_s s) :=
    (s31s_contDiff_euc2 ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp hP_cd)
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp hP_cd)).const_smul (-(2 / Real.sqrt 3))
  have hφ_norm_sq (s : Bool) (z : Euc 2) : (3 / 4 : ℝ) * ‖φ_s s z‖ ^ 2 = 1 - P_map z 2 ^ 2 := by
    have hpsq : P_map z 0 ^ 2 + P_map z 1 ^ 2 + P_map z 2 ^ 2 = 1 := by rw [← s31s_euc3_norm_sq, hP_norm]; norm_num
    dsimp only [φ_s]; rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos (by norm_num) hsqrt3_pos), mul_pow, s31s_euc2_norm_sq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; rw [div_pow, hsqrt3_sq]; linarith
  have hφ_le1 (s : Bool) (z : Euc 2) (hz : z ∈ Metric.ball (c_s s) (R_s s + δ_s s)) : ‖φ_s s z‖ ≤ 1 := by
    have hgt := hZ_ball_gt_half s z hz
    have hp2 : (1 / 4 : ℝ) < P_map z 2 ^ 2 := by
      cases s <;> (simp only [Bool.false_eq_true, ↓reduceIte] at hgt; nlinarith only [hgt])
    have hsq : ‖φ_s s z‖ ^ 2 < 1 := by nlinarith [hφ_norm_sq s z, hp2]
    nlinarith [norm_nonneg (φ_s s z)]
  have hCap_eq (s : Bool) (z : Euc 2) (hz : z ∈ Metric.ball (c_s s) (R_s s + δ_s s)) :
      P_map z = (swarmContractionCapParam s ⟨φ_s s z, mem_closedBall_zero_iff.mpr (hφ_le1 s z hz)⟩).1 := by
    have hgt := hZ_ball_gt_half s z hz
    have hrt : Real.sqrt (1 - (3 / 4 : ℝ) * ‖φ_s s z‖ ^ 2) = (if s then P_map z 2 else -P_map z 2) := by
      have h1 : 1 - (3 / 4 : ℝ) * ‖φ_s s z‖ ^ 2 = (if s then P_map z 2 else -P_map z 2) ^ 2 := by
        cases s <;> (simp only [Bool.false_eq_true, ↓reduceIte]; linarith [hφ_norm_sq true z])
      rw [h1, Real.sqrt_sq (by linarith)]
    ext i; fin_cases i
    · change P_map z 0 = -(Real.sqrt 3 / 2) * ((-(2 / Real.sqrt 3)) * P_map z 0); field_simp [hsqrt3_pos.ne']
    · change P_map z 1 = -(Real.sqrt 3 / 2) * ((-(2 / Real.sqrt 3)) * P_map z 1); field_simp [hsqrt3_pos.ne']
    · change P_map z 2 = if s then Real.sqrt (1 - (3 / 4 : ℝ) * ‖φ_s s z‖ ^ 2) else -Real.sqrt (1 - (3 / 4 : ℝ) * ‖φ_s s z‖ ^ 2)
      rw [hrt]; cases s <;> simp
  have hMem_iff (s : Bool) (z : Euc 2) (u : ClosedD2) (hEq : P_map z = (swarmContractionCapParam s u).1) :
      (‖(u : Euc 2)‖ ≤ 1 / 2 - r₀ ↔ z ∈ Metric.closedBall (c_s s) (R_s s)) ∧
      (‖(u : Euc 2)‖ < 1 / 2 - r₀ ↔ z ∈ Metric.ball (c_s s) (R_s s)) := by
    have hu1 : ‖(u : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp u.2
    have hpos_in : 0 ≤ 1 - (3 / 4 : ℝ) * ‖(u : Euc 2)‖ ^ 2 := by nlinarith [norm_nonneg (u : Euc 2)]
    have hz2 : (if s then P_map z 2 else -P_map z 2) = Real.sqrt (1 - (3 / 4 : ℝ) * ‖(u : Euc 2)‖ ^ 2) := by
      have h2 := congrArg (fun p : Euc 3 => p 2) hEq
      cases s
      · simp only [Bool.false_eq_true, ↓reduceIte]
        simp [swarmContractionCapParam] at h2; linarith
      · simpa [swarmContractionCapParam] using h2
    constructor
    · rw [← hZ_ge_iff, hz2]
      have hrt : c ≤ Real.sqrt (1 - (3 / 4 : ℝ) * ‖(u : Euc 2)‖ ^ 2) ↔ c ^ 2 ≤ 1 - (3 / 4 : ℝ) * ‖(u : Euc 2)‖ ^ 2 :=
        ⟨fun h => by rw [← Real.sq_sqrt hpos_in]; nlinarith [hc_pos], fun h => by rw [← Real.sqrt_sq hc_pos.le]; exact Real.sqrt_le_sqrt h⟩
      rw [hrt, hc2]; constructor <;> intro h <;> nlinarith [norm_nonneg (u : Euc 2), hr₀_lt]
    · rw [← hZ_gt_iff, hz2]
      have hrt : c < Real.sqrt (1 - (3 / 4 : ℝ) * ‖(u : Euc 2)‖ ^ 2) ↔ c ^ 2 < 1 - (3 / 4 : ℝ) * ‖(u : Euc 2)‖ ^ 2 :=
        ⟨fun h => by rw [← Real.sq_sqrt hpos_in]; nlinarith [hc_pos], fun h => by rw [← Real.sqrt_sq hc_pos.le]; exact Real.sqrt_lt_sqrt (by positivity) h⟩
      rw [hrt, hc2]; constructor <;> intro h <;> nlinarith [norm_nonneg (u : Euc 2), hr₀_lt]
  have hP_inj : Function.Injective P_map :=
    (s31sRotZ_injective swarmZeroAngle).comp
      (s31sInvStereoPlus_injective.comp ((smul_right_injective (Euc 2) (by norm_num : (4 : ℝ) ≠ 0)).comp (s31sReflY_injective flipY)))
  have hφ_inj (s : Bool) : Set.InjOn (φ_s s) (Metric.closedBall (c_s s) (R_s s)) := fun z₁ hz₁ z₂ hz₂ hEq => by
    have h1 := hCap_eq s z₁ (Metric.closedBall_subset_ball (by linarith [hδ_pos s]) hz₁)
    have h2 := hCap_eq s z₂ (Metric.closedBall_subset_ball (by linarith [hδ_pos s]) hz₂)
    apply hP_inj; rw [h1, h2]; congr 2; exact Subtype.ext hEq
  have hφ_bij (s : Bool) (z : Euc 2) (hz : z ∈ Metric.closedBall (c_s s) (R_s s)) : Function.Bijective (fderiv ℝ (φ_s s) z) := by
    let capSmooth (u : Euc 2) : Euc 3 :=
      WithLp.toLp 2 ![-(Real.sqrt 3 / 2) * u 0, -(Real.sqrt 3 / 2) * u 1,
        if s then Real.sqrt (1 - (3 / 4 : ℝ) * ‖u‖ ^ 2) else -Real.sqrt (1 - (3 / 4 : ℝ) * ‖u‖ ^ 2)]
    have hz_open : z ∈ Metric.ball (c_s s) (R_s s + δ_s s) := Metric.closedBall_subset_ball (by linarith [hδ_pos s]) hz
    have hev : P_map =ᶠ[𝓝 z] capSmooth ∘ φ_s s := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz_open] with x hx using hCap_eq s x hx
    have hφ_lt1 : (3 / 4 : ℝ) * ‖φ_s s z‖ ^ 2 < 1 := by have := hφ_le1 s z hz_open; nlinarith [norm_nonneg (φ_s s z)]
    have hcap_diff : DifferentiableAt ℝ capSmooth (φ_s s z) := by
      have hrt_cd : ContDiffAt ℝ ∞ (fun u : Euc 2 => Real.sqrt (1 - (3 / 4 : ℝ) * ‖u‖ ^ 2)) (φ_s s z) :=
        (Real.contDiffAt_sqrt (by linarith)).comp (φ_s s z) ((contDiff_const.sub (contDiff_const.mul s31s_contDiff_norm_sq_euc2)).contDiffAt)
      have hcd : ContDiffAt ℝ ∞ capSmooth (φ_s s z) := by
        refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.contDiffAt.comp _ (contDiffAt_pi.mpr fun i => ?_)
        fin_cases i
        · exact (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).contDiffAt
        · exact (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).contDiffAt
        · cases s
          · exact hrt_cd.neg
          · exact hrt_cd
      exact hcd.differentiableAt (by simp)
    have hP_fd_inj : Function.Injective (fderiv ℝ P_map z) := by
      have hlin : Function.Injective (((4 : ℝ) • s31sReflY flipY : Euc 2 →L[ℝ] Euc 2)) :=
        (smul_right_injective (Euc 2) (by norm_num : (4 : ℝ) ≠ 0)).comp (s31sReflY_injective flipY)
      have hf3 : HasFDerivAt P_map
          ((s31sRotZ swarmZeroAngle).comp ((fderiv ℝ s31sInvStereoPlus ((4 : ℝ) • s31sReflY flipY z)).comp ((4 : ℝ) • s31sReflY flipY))) z :=
        (s31sRotZ swarmZeroAngle).hasFDerivAt.comp z
          ((contDiff_s31sInvStereoPlus.differentiable (by simp) _).hasFDerivAt.comp z ((4 : ℝ) • s31sReflY flipY).hasFDerivAt)
      rw [hf3.fderiv]
      exact (s31sRotZ_injective swarmZeroAngle).comp ((s31sInvStereoPlus_fderiv_inj _).comp hlin)
    have hcomp_eq : fderiv ℝ P_map z = (fderiv ℝ capSmooth (φ_s s z)).comp (fderiv ℝ (φ_s s) z) := by
      rw [hev.fderiv_eq, fderiv_comp z hcap_diff ((hφ_cd s).differentiable (by simp) z)]
    have hinj : Function.Injective (fderiv ℝ (φ_s s) z) := fun v₁ v₂ hv => by
      apply hP_fd_inj; rw [hcomp_eq]; simp [hv]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hPre_ex (s : Bool) (u : Euc 2) (hu : ‖u‖ ≤ 1 / 2 - r₀) :
      ∃ z : Euc 2, P_map z = (swarmContractionCapParam s ⟨u, mem_closedBall_zero_iff.mpr (by linarith)⟩).1 ∧ φ_s s z = u := by
    let p : Euc 3 := (swarmContractionCapParam s ⟨u, mem_closedBall_zero_iff.mpr (by linarith)⟩).1
    let p' : Euc 3 := s31sRotZ (-swarmZeroAngle) p
    have hp_norm : ‖p‖ = 1 := mem_sphere_zero_iff_norm.mp (swarmContractionCapParam s _).2
    have hp'_norm : ‖p'‖ = 1 := by rw [s31sRotZ_norm, hp_norm]
    have hp2_ge : c ^ 2 ≤ p 2 ^ 2 := by
      have h1 : p 2 ^ 2 = 1 - (3 / 4 : ℝ) * ‖u‖ ^ 2 := by
        cases s <;> simp [p, swarmContractionCapParam, Real.sq_sqrt (by nlinarith [norm_nonneg u] : 0 ≤ 1 - (3 / 4 : ℝ) * ‖u‖ ^ 2)]
      rw [h1, hc2]; nlinarith [norm_nonneg u, hr₀_lt]
    have hp'0_lt : p' 0 < 1 := by
      have hp'2 : p' 2 = p 2 := rfl
      have hsq : p' 0 ^ 2 + p' 1 ^ 2 + p' 2 ^ 2 = 1 := by rw [← s31s_euc3_norm_sq, hp'_norm]; norm_num
      have : p' 0 ^ 2 < 1 := by rw [hp'2] at hsq; nlinarith only [hp2_ge, hc_gt, sq_nonneg (p' 1), hsq]
      nlinarith only [this]
    let z : Euc 2 := (1 / 4 : ℝ) • s31sReflY flipY (s31sStereoPlus p')
    have hPz : P_map z = p := by
      dsimp only [P_map, z]; rw [map_smul, s31sReflY_invol, smul_smul]; norm_num
      rw [s31sInvStereoPlus_stereo hp'_norm hp'0_lt, s31sRotZ_inv_right]
    refine ⟨z, hPz, ?_⟩
    ext i; fin_cases i
    · dsimp only [φ_s]; rw [hPz]; change (-(2 / Real.sqrt 3)) * (-(Real.sqrt 3 / 2) * u 0) = u 0; field_simp [hsqrt3_pos.ne']
    · dsimp only [φ_s]; rw [hPz]; change (-(2 / Real.sqrt 3)) * (-(Real.sqrt 3 / 2) * u 1) = u 1; field_simp [hsqrt3_pos.ne']
  exact ⟨{
    c_s := c_s, R_s := R_s, δ_s := δ_s, φ_s := φ_s, hR_pos := hR_pos, hδ_pos := hδ_pos
    hBall_half := hBall_half, hBalls_disj := hBalls_disj, hφ_cd := hφ_cd, hφ_bij := hφ_bij, hφ_inj := hφ_inj
    hφ_image := fun s => by
      ext u; constructor
      · rintro ⟨z, hz, rfl⟩; rw [mem_closedBall_zero_iff]
        have hz_o : z ∈ Metric.ball (c_s s) (R_s s + δ_s s) := Metric.closedBall_subset_ball (by linarith [hδ_pos s]) hz
        exact ((hMem_iff s z ⟨φ_s s z, mem_closedBall_zero_iff.mpr (hφ_le1 s z hz_o)⟩ (hCap_eq s z hz_o)).1).mpr hz
      · intro hu; rw [mem_closedBall_zero_iff] at hu; obtain ⟨z, hPz, hφz⟩ := hPre_ex s u hu
        exact ⟨z, ((hMem_iff s z ⟨u, mem_closedBall_zero_iff.mpr (by linarith)⟩ hPz).1).mp hu, hφz⟩
    hφ_image_open := fun s => by
      ext u; constructor
      · rintro ⟨z, hz, rfl⟩; rw [Metric.mem_ball, dist_zero_right]
        have hz_o : z ∈ Metric.ball (c_s s) (R_s s + δ_s s) := Metric.ball_subset_ball (by linarith [hδ_pos s]) hz
        exact ((hMem_iff s z ⟨φ_s s z, mem_closedBall_zero_iff.mpr (hφ_le1 s z hz_o)⟩ (hCap_eq s z hz_o)).2).mpr hz
      · intro hu; rw [Metric.mem_ball, dist_zero_right] at hu; obtain ⟨z, hPz, hφz⟩ := hPre_ex s u hu.le
        exact ⟨z, ((hMem_iff s z ⟨u, mem_closedBall_zero_iff.mpr (by linarith)⟩ hPz).2).mp hu, hφz⟩
    hφ_le1 := hφ_le1, hCap_eq := hCap_eq
    hZ_gt_half := fun s z hz => by
      change (1 / 2 : ℝ) < |P_map z 2|
      have h := hZ_ball_gt_half s z hz
      cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    hMem_iff := hMem_iff }⟩

/-- Helper: construct a `2 × 2` continuous linear map `Euc 2 →L[ℝ] Euc 2` from its 4 entries. -/
def s31sMat2 (a b c d : ℝ) : Euc 2 →L[ℝ] Euc 2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 ![a * v 0 + b * v 1, c * v 0 + d * v 1]
      map_add' := fun u v => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r u => by ext i; fin_cases i <;> simp <;> ring }

lemma s31sMat2_apply (a b c d : ℝ) (v : Euc 2) :
    s31sMat2 a b c d v = WithLp.toLp 2 ![a * v 0 + b * v 1, c * v 0 + d * v 1] := rfl

lemma s31s_contDiff_mat2 {a b c d : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c) (hd : ContDiff ℝ ∞ d) :
    ContDiff ℝ ∞ (fun t : ℝ => s31sMat2 (a t) (b t) (c t) (d t)) := by
  let E00 : Euc 2 →L[ℝ] Euc 2 := s31sMat2 1 0 0 0
  let E01 : Euc 2 →L[ℝ] Euc 2 := s31sMat2 0 1 0 0
  let E10 : Euc 2 →L[ℝ] Euc 2 := s31sMat2 0 0 1 0
  let E11 : Euc 2 →L[ℝ] Euc 2 := s31sMat2 0 0 0 1
  have hEq : (fun t : ℝ => s31sMat2 (a t) (b t) (c t) (d t)) =
      fun t : ℝ => a t • E00 + b t • E01 + c t • E10 + d t • E11 := by
    ext t v i; fin_cases i <;> simp [s31sMat2_apply, E00, E01, E10, E11]
  rw [hEq]
  exact (((ha.smul contDiff_const).add (hb.smul contDiff_const)).add (hc.smul contDiff_const)).add (hd.smul contDiff_const)

/-- Explicit smooth path `I₂ → M` inside `GL⁺(2, ℝ)` with closed-form inverse and uniform bounds. -/
structure S31SGL2PosPath (M : Euc 2 →L[ℝ] Euc 2) where
  A : ℝ → (Euc 2 →L[ℝ] Euc 2)
  Ainv : ℝ → (Euc 2 →L[ℝ] Euc 2)
  hA_cd : ContDiff ℝ ∞ A
  hAinv_cd : ContDiff ℝ ∞ Ainv
  hA_zero : ∀ t ≤ 0, A t = ContinuousLinearMap.id ℝ (Euc 2)
  hA_one : ∀ t, 1 ≤ t → A t = M
  hInv_left : ∀ t v, Ainv t (A t v) = v
  hInv_right : ∀ t v, A t (Ainv t v) = v
  C_A : ℝ
  hCA_pos : 0 < C_A
  hA_bd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖A t‖ ≤ C_A
  C_inv : ℝ
  hCinv_pos : 0 < C_inv
  hAinv_bd : ∀ t, ‖Ainv t‖ ≤ C_inv
  C_der : ℝ
  hCder_pos : 0 < C_der
  hA_lip : ∀ t₁ t₂, ‖A t₂ - A t₁‖ ≤ C_der * |t₂ - t₁|

theorem s31s_exists_gl2_pos_path
    (M : Euc 2 →L[ℝ] Euc 2) (hdet : 0 < LinearMap.det M.toLinearMap) :
    Nonempty (S31SGL2PosPath M) := by
  let e0 : Euc 2 := WithLp.toLp 2 ![(1 : ℝ), 0]
  let e1 : Euc 2 := WithLp.toLp 2 ![(0 : ℝ), 1]
  let m00 : ℝ := M e0 0; let m10 : ℝ := M e0 1; let m01 : ℝ := M e1 0; let m11 : ℝ := M e1 1
  have hM_eq : M = s31sMat2 m00 m01 m10 m11 := by
    ext v i
    have hv : v = v 0 • e0 + v 1 • e1 := by ext j; fin_cases j <;> simp [e0, e1]
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul]; fin_cases i <;> (simp [s31sMat2_apply, m00, m01, m10, m11]; ring)
  have hdet_val : LinearMap.det M.toLinearMap = m00 * m11 - m01 * m10 := by
    let b2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    have hb0 : b2 0 = e0 := by ext i; fin_cases i <;> simp [b2, e0, EuclideanSpace.basisFun_apply]
    have hb1 : b2 1 = e1 := by ext i; fin_cases i <;> simp [b2, e1, EuclideanSpace.basisFun_apply]
    rw [← LinearMap.det_toMatrix b2, Matrix.det_fin_two]
    simp only [LinearMap.toMatrix_apply, b2]
    change M (b2 0) 0 * M (b2 1) 1 - M (b2 1) 0 * M (b2 0) 1 = m00 * m11 - m01 * m10; rw [hb0, hb1]
  have hdet_pos : 0 < m00 * m11 - m01 * m10 := hdet_val ▸ hdet
  have ha_sq_pos : 0 < m00 ^ 2 + m10 ^ 2 := by
    by_contra hle; push Not at hle
    have h0 : m00 = 0 := by nlinarith [sq_nonneg m00, sq_nonneg m10]
    have h1 : m10 = 0 := by nlinarith [sq_nonneg m00, sq_nonneg m10]
    rw [h0, h1] at hdet_pos; linarith
  let a : ℝ := Real.sqrt (m00 ^ 2 + m10 ^ 2)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr ha_sq_pos
  have ha_sq : a ^ 2 = m00 ^ 2 + m10 ^ 2 := Real.sq_sqrt ha_sq_pos.le
  let zc : ℂ := ⟨m00, m10⟩
  have hzc_ne : zc ≠ 0 := fun h => by
    have h1 := congrArg Complex.re h; have h2 := congrArg Complex.im h
    dsimp [zc] at h1 h2; rw [h1, h2] at ha_sq_pos; norm_num at ha_sq_pos
  have hzc_norm : ‖zc‖ = a := by rw [Complex.norm_def, Complex.normSq_apply]; dsimp [zc, a]; congr 1; ring
  let θ₀ : ℝ := Complex.arg zc
  have hcos : Real.cos θ₀ = m00 / a := by dsimp only [θ₀]; rw [Complex.cos_arg hzc_ne, hzc_norm]
  have hsin : Real.sin θ₀ = m10 / a := by dsimp only [θ₀]; rw [Complex.sin_arg, hzc_norm]
  let b : ℝ := (m00 * m01 + m10 * m11) / a; let d : ℝ := (m00 * m11 - m01 * m10) / a
  have hd_pos : 0 < d := div_pos hdet_pos ha_pos
  let s (t : ℝ) : ℝ := Real.smoothTransition t
  have hs_cd : ContDiff ℝ ∞ s := Real.smoothTransition.contDiff
  let a_t (t : ℝ) : ℝ := (1 - s t) + s t * a; let d_t (t : ℝ) : ℝ := (1 - s t) + s t * d
  have ha_t_pos (t : ℝ) : 0 < a_t t := by
    have h0 := Real.smoothTransition.nonneg t; have h1 := Real.smoothTransition.le_one t
    by_cases hs0 : s t = 0
    · dsimp only [a_t]; rw [hs0]; norm_num
    · have : 0 < s t := lt_of_le_of_ne h0 (Ne.symm hs0); dsimp only [a_t]; nlinarith
  have hd_t_pos (t : ℝ) : 0 < d_t t := by
    have h0 := Real.smoothTransition.nonneg t; have h1 := Real.smoothTransition.le_one t
    by_cases hs0 : s t = 0
    · dsimp only [d_t]; rw [hs0]; norm_num
    · have : 0 < s t := lt_of_le_of_ne h0 (Ne.symm hs0); dsimp only [d_t]; nlinarith
  let rotM (t : ℝ) := s31sMat2 (Real.cos (s t * θ₀)) (-Real.sin (s t * θ₀)) (Real.sin (s t * θ₀)) (Real.cos (s t * θ₀))
  let rotMinv (t : ℝ) := s31sMat2 (Real.cos (s t * θ₀)) (Real.sin (s t * θ₀)) (-Real.sin (s t * θ₀)) (Real.cos (s t * θ₀))
  let triM (t : ℝ) := s31sMat2 (a_t t) (s t * b) 0 (d_t t)
  let triMinv (t : ℝ) := s31sMat2 ((a_t t)⁻¹) (-(s t * b) / (a_t t * d_t t)) 0 ((d_t t)⁻¹)
  let A (t : ℝ) := (rotM t).comp (triM t); let Ainv (t : ℝ) := (triMinv t).comp (rotMinv t)
  have hat_cd : ContDiff ℝ ∞ a_t := (contDiff_const.sub hs_cd).add (hs_cd.mul contDiff_const)
  have hdt_cd : ContDiff ℝ ∞ d_t := (contDiff_const.sub hs_cd).add (hs_cd.mul contDiff_const)
  have hA_cd : ContDiff ℝ ∞ A :=
    ((ContinuousLinearMap.compL ℝ (Euc 2) (Euc 2) (Euc 2)).contDiff.comp
      (s31s_contDiff_mat2 (Real.contDiff_cos.comp (hs_cd.mul contDiff_const))
        (Real.contDiff_sin.comp (hs_cd.mul contDiff_const)).neg
        (Real.contDiff_sin.comp (hs_cd.mul contDiff_const))
        (Real.contDiff_cos.comp (hs_cd.mul contDiff_const)))).clm_apply
      (s31s_contDiff_mat2 hat_cd (hs_cd.mul contDiff_const) contDiff_const hdt_cd)
  have hAinv_cd : ContDiff ℝ ∞ Ainv :=
    ((ContinuousLinearMap.compL ℝ (Euc 2) (Euc 2) (Euc 2)).contDiff.comp
      (s31s_contDiff_mat2 (hat_cd.inv fun t => (ha_t_pos t).ne')
        ((hs_cd.mul contDiff_const).neg.div (hat_cd.mul hdt_cd) fun t => (mul_pos (ha_t_pos t) (hd_t_pos t)).ne')
        contDiff_const (hdt_cd.inv fun t => (hd_t_pos t).ne'))).clm_apply
      (s31s_contDiff_mat2 (Real.contDiff_cos.comp (hs_cd.mul contDiff_const))
        (Real.contDiff_sin.comp (hs_cd.mul contDiff_const))
        (Real.contDiff_sin.comp (hs_cd.mul contDiff_const)).neg
        (Real.contDiff_cos.comp (hs_cd.mul contDiff_const)))
  have hA_zero : ∀ t ≤ 0, A t = ContinuousLinearMap.id ℝ (Euc 2) := fun t ht => by
    have hs0 : s t = 0 := Real.smoothTransition.zero_of_nonpos ht
    ext v i; fin_cases i <;> simp [A, rotM, triM, a_t, d_t, hs0, s31sMat2_apply]
  have hA_one : ∀ t, 1 ≤ t → A t = M := fun t ht => by
    have hs1 : s t = 1 := Real.smoothTransition.one_of_one_le ht
    rw [hM_eq]; ext v i; fin_cases i <;>
      (simp [A, rotM, triM, a_t, d_t, hs1, s31sMat2_apply, hcos, hsin, b, d];
       field_simp [ha_pos.ne']; ring_nf; rw [ha_sq]; ring)
  have hInv_left (t : ℝ) (v : Euc 2) : Ainv t (A t v) = v := by
    have hcs : Real.cos (s t * θ₀) ^ 2 = 1 - Real.sin (s t * θ₀) ^ 2 := by
      linarith [Real.cos_sq_add_sin_sq (s t * θ₀)]
    have hrot : rotMinv t (rotM t (triM t v)) = triM t v := by
      ext i; fin_cases i <;> (simp [rotMinv, rotM, s31sMat2_apply]; ring_nf; rw [hcs]; ring)
    change triMinv t (rotMinv t (rotM t (triM t v))) = v; rw [hrot]
    ext i; fin_cases i
    · simp [triMinv, triM, s31sMat2_apply]; field_simp [(ha_t_pos t).ne', (hd_t_pos t).ne']; ring
    · simp [triMinv, triM, s31sMat2_apply]; field_simp [(hd_t_pos t).ne']
  have hInv_right (t : ℝ) (v : Euc 2) : A t (Ainv t v) = v := by
    have hcs : Real.cos (s t * θ₀) ^ 2 = 1 - Real.sin (s t * θ₀) ^ 2 := by
      linarith [Real.cos_sq_add_sin_sq (s t * θ₀)]
    have htri : triM t (triMinv t (rotMinv t v)) = rotMinv t v := by
      ext i; fin_cases i
      · simp [triM, triMinv, s31sMat2_apply]; field_simp [(ha_t_pos t).ne', (hd_t_pos t).ne']; ring
      · simp [triM, triMinv, s31sMat2_apply]; field_simp [(hd_t_pos t).ne']
    change rotM t (triM t (triMinv t (rotMinv t v))) = v; rw [htri]
    ext i; fin_cases i <;> (simp [rotM, rotMinv, s31sMat2_apply]; ring_nf; rw [hcs]; ring)
  have hAinv_eq_clamp (t : ℝ) : Ainv t = Ainv (max 0 (min 1 t)) := by
    have hs_eq : s t = s (max 0 (min 1 t)) := by
      dsimp only [s]
      by_cases h0 : t ≤ 0
      · rw [Real.smoothTransition.zero_of_nonpos h0, min_eq_right (h0.trans zero_le_one), max_eq_left h0, Real.smoothTransition.zero_of_nonpos le_rfl]
      · by_cases h1 : 1 ≤ t
        · rw [Real.smoothTransition.one_of_one_le h1, min_eq_left h1, max_eq_right zero_le_one, Real.smoothTransition.one_of_one_le le_rfl]
        · push Not at h0 h1; rw [min_eq_right h1.le, max_eq_right h0.le]
    ext v i; fin_cases i <;> simp [Ainv, triMinv, rotMinv, a_t, d_t, hs_eq]
  obtain ⟨CA0, hCA0⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hA_cd.continuous.continuousOn
  obtain ⟨C0, hC0⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hAinv_cd.continuous.continuousOn
  obtain ⟨D0, hD0⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn (hA_cd.continuous_deriv (by simp)).continuousOn
  let C_A : ℝ := max 1 CA0; let C_inv : ℝ := max 1 C0; let C_der : ℝ := max 1 D0
  have hdA_bd (t : ℝ) : ‖deriv A t‖ ≤ C_der := by
    by_cases h0 : t < 0
    · have hev : A =ᶠ[𝓝 t] fun _ => ContinuousLinearMap.id ℝ (Euc 2) := by
        filter_upwards [isOpen_Iio.mem_nhds h0] with x hx using hA_zero x hx.le
      rw [hev.deriv_eq, deriv_const, norm_zero]; exact (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).le
    · by_cases h1 : 1 < t
      · have hev : A =ᶠ[𝓝 t] fun _ => M := by
          filter_upwards [isOpen_Ioi.mem_nhds h1] with x hx using hA_one x hx.le
        rw [hev.deriv_eq, deriv_const, norm_zero]; exact (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).le
      · push Not at h0 h1; exact (hD0 t ⟨h0, h1⟩).trans (le_max_right _ _)
  exact ⟨{
    A := A, Ainv := Ainv, hA_cd := hA_cd, hAinv_cd := hAinv_cd
    hA_zero := hA_zero, hA_one := hA_one, hInv_left := hInv_left, hInv_right := hInv_right
    C_A := C_A, hCA_pos := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    hA_bd := fun t ht => (hCA0 t ht).trans (le_max_right _ _)
    C_inv := C_inv, hCinv_pos := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    hAinv_bd := fun t => by rw [hAinv_eq_clamp t]; exact (hC0 _ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩).trans (le_max_right _ _)
    C_der := C_der, hCder_pos := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    hA_lip := fun t₁ t₂ => by
      simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun x _ => ((hA_cd.differentiable (by simp) x).hasDerivAt).hasDerivWithinAt)
        (fun x _ => hdA_bd x) convex_univ (mem_univ t₁) (mem_univ t₂) }⟩

end S31SCapBallsAndGL2

#print axioms s31s_exists_stereoPlus_cap_balls
#print axioms s31s_exists_gl2_pos_path

end Poincare4DModern.Core
