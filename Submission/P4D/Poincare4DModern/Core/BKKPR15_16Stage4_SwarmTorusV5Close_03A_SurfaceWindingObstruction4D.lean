import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusV5Close_03A1_WindingAndAngleLift4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# AGY #63 — Frontier #3 `v5_canon` Obstruction 8 — Module 03A: Punctured-Torus Boundary Angle Lift
(`BKKPR15_16Stage4_SwarmTorusV5Close_03A_SurfaceWindingObstruction4D`)

Proves **`v5c_torusPuncturedBdry_angle_lift`**: every continuous nonvanishing `U : Euc4 → ℂ` on
`modelPuncturedTorusCore` admits a continuous real angle lift `θ : BoundaryS1 × BoundaryS1 → ℝ` on
`torusPuncturedBdry` (via 4-rectangle lifting around `[-π, π]² \ (-1/2, 1/2)²` with periodic edge
cancellation + explicit `arcsin` radial rays from `∂([-1/2, 1/2]²)` to `torusPuncturedBdry`).
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

namespace SwarmV5Close

open Set Metric Topology Function Filter BigOperators
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section PuncturedTorusLift

private lemma v5c_rotBase_mem_torusPunctured2D_of_max_ge_half {x y : ℝ}
    (hx : x ∈ Set.Icc (-Real.pi) Real.pi) (hy : y ∈ Set.Icc (-Real.pi) Real.pi)
    (hmax : (1 / 2 : ℝ) ≤ max |x| |y|) :
    ((⟨rotAngle2D x torusBaseE0, mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩ : BoundaryS1),
     (⟨rotAngle2D y torusBaseE0, mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩ : BoundaryS1)) ∈
      torusPunctured2D := by
  have hdist_eq (t : ℝ) : ‖rotAngle2D t torusBaseE0 - torusBaseE0‖ ^ 2 = 2 - 2 * Real.cos t := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, rotAngle2D, torusBaseE0, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one, mul_zero, sub_zero, add_zero, Real.norm_eq_abs, sq_abs]
    nlinarith [Real.cos_sq_add_sin_sq t]
  have hcos_le {t : ℝ} (ht : t ∈ Set.Icc (-Real.pi) Real.pi) (hab : 1 / 2 ≤ |t|) :
      Real.cos t ≤ 15 / 16 := by
    have hcos_abs : Real.cos t = Real.cos |t| := by
      rcases le_or_gt 0 t with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, Real.cos_neg]
    rw [hcos_abs]
    have hmono : Real.cos |t| ≤ Real.cos (1 / 2) :=
      Real.strictAntiOn_cos.antitoneOn ⟨by norm_num, by linarith [Real.two_le_pi]⟩
        ⟨by positivity, abs_le.mpr ht⟩ hab
    have hsin : (1 / 4 : ℝ) - (1 / 4 : ℝ) ^ 3 / 6 < Real.sin (1 / 4) := Real.sin_gt_sub_cube (by norm_num)
    have hcos2 : Real.cos (1 / 2 : ℝ) = 1 - 2 * Real.sin (1 / 4) ^ 2 := by
      have h := Real.cos_two_mul' (1 / 4 : ℝ)
      rw [show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num] at h
      linarith [Real.cos_sq_add_sin_sq (1 / 4 : ℝ)]
    nlinarith
  change (1 / 16 : ℝ) ≤ ‖rotAngle2D x torusBaseE0 - torusBaseE0‖ ^ 2 +
    ‖rotAngle2D y torusBaseE0 - torusBaseE0‖ ^ 2
  rw [hdist_eq x, hdist_eq y]
  rcases le_max_iff.mp hmax with hx' | hy'
  · linarith [hcos_le hx hx', (abs_le.mp (Real.abs_cos_le_one y)).2]
  · linarith [hcos_le hy hy', (abs_le.mp (Real.abs_cos_le_one x)).2]

private lemma v5c_rotBase_arcsin_eq (u : BoundaryS1) (hu0 : 0 ≤ (u : Euc 2) 0) :
    rotAngle2D (Real.arcsin ((u : Euc 2) 1)) torusBaseE0 = (u : Euc 2) := by
  have hsq : (u : Euc 2) 0 ^ 2 + (u : Euc 2) 1 ^ 2 = 1 := by
    have h1 := EuclideanSpace.norm_sq_eq (u : Euc 2)
    rw [mem_sphere_zero_iff_norm.mp u.2, one_pow, Fin.sum_univ_two] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1.symm
  have hcos : Real.cos (Real.arcsin ((u : Euc 2) 1)) = (u : Euc 2) 0 := by
    rw [Real.cos_arcsin, show 1 - (u : Euc 2) 1 ^ 2 = (u : Euc 2) 0 ^ 2 by linarith, Real.sqrt_sq hu0]
  have h1le : |(u : Euc 2) 1| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg ((u : Euc 2) 0)]
  ext i; fin_cases i
  · simp [rotAngle2D, torusBaseE0, hcos]
  · simp [rotAngle2D, torusBaseE0, Real.sin_arcsin (abs_le.mp h1le).1 (abs_le.mp h1le).2]

private lemma v5c_torusPuncturedBdry_arcsin_props {q : BoundaryS1 × BoundaryS1}
    (hq : q ∈ torusPuncturedBdry) :
    (3 / 4 : ℝ) ≤ (q.1 : Euc 2) 0 ∧ (3 / 4 : ℝ) ≤ (q.2 : Euc 2) 0 ∧
    |Real.arcsin ((q.1 : Euc 2) 1)| < 1 / 2 ∧ |Real.arcsin ((q.2 : Euc 2) 1)| < 1 / 2 ∧
    0 < max |Real.arcsin ((q.1 : Euc 2) 1)| |Real.arcsin ((q.2 : Euc 2) 1)| := by
  have hEq : ‖(q.1 : Euc 2) - torusBaseE0‖ ^ 2 + ‖(q.2 : Euc 2) - torusBaseE0‖ ^ 2 = 1 / 16 := hq
  have hbd (u : BoundaryS1) (hu : ‖(u : Euc 2) - torusBaseE0‖ ^ 2 ≤ 1 / 16) :
      (3 / 4 : ℝ) ≤ (u : Euc 2) 0 ∧ |Real.arcsin ((u : Euc 2) 1)| < 1 / 2 := by
    have hn : ‖(u : Euc 2) - torusBaseE0‖ ≤ 1 / 4 := by nlinarith [norm_nonneg ((u : Euc 2) - torusBaseE0)]
    have hc0 : |(u : Euc 2) 0 - 1| ≤ 1 / 4 := by
      have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le ((u : Euc 2) - torusBaseE0) 0).trans hn
      simpa [torusBaseE0] using this
    have hc1 : |(u : Euc 2) 1| ≤ 1 / 4 := by
      have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le ((u : Euc 2) - torusBaseE0) 1).trans hn
      simpa [torusBaseE0] using this
    refine ⟨by linarith [(abs_le.mp hc0).1], ?_⟩
    have harcsin_le : |Real.arcsin ((u : Euc 2) 1)| ≤ Real.arcsin (1 / 4) := by
      rw [abs_le, ← Real.arcsin_neg]
      exact ⟨Real.arcsin_le_arcsin (abs_le.mp hc1).1, Real.arcsin_le_arcsin (abs_le.mp hc1).2⟩
    have hlt : Real.arcsin (1 / 4 : ℝ) < 1 / 2 := by
      have hsin : (1 / 4 : ℝ) < Real.sin (1 / 2) := by
        have h := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 1 / 2); nlinarith
      calc Real.arcsin (1 / 4 : ℝ) < Real.arcsin (Real.sin (1 / 2)) :=
            Real.arcsin_lt_arcsin (by norm_num) hsin (Real.sin_le_one _)
        _ = 1 / 2 := Real.arcsin_sin (by linarith [Real.two_le_pi]) (by linarith [Real.two_le_pi])
    linarith
  have h1 := hbd q.1 (by nlinarith [sq_nonneg ‖(q.2 : Euc 2) - torusBaseE0‖])
  have h2 := hbd q.2 (by nlinarith [sq_nonneg ‖(q.1 : Euc 2) - torusBaseE0‖])
  refine ⟨h1.1, h2.1, h1.2, h2.2, ?_⟩
  refine lt_of_le_of_ne (le_trans (abs_nonneg _) (le_max_left _ _)) fun h0 => ?_
  have ha1 : Real.arcsin ((q.1 : Euc 2) 1) = 0 :=
    abs_eq_zero.mp (le_antisymm (h0.symm ▸ le_max_left _ _) (abs_nonneg _))
  have ha2 : Real.arcsin ((q.2 : Euc 2) 1) = 0 :=
    abs_eq_zero.mp (le_antisymm (h0.symm ▸ le_max_right _ _) (abs_nonneg _))
  have hq1 : (q.1 : Euc 2) = torusBaseE0 := by
    rw [← v5c_rotBase_arcsin_eq q.1 (by linarith [h1.1]), ha1, rotAngle2D_zero]
  have hq2 : (q.2 : Euc 2) = torusBaseE0 := by
    rw [← v5c_rotBase_arcsin_eq q.2 (by linarith [h2.1]), ha2, rotAngle2D_zero]
  rw [hq1, hq2, sub_self, norm_zero] at hEq; norm_num at hEq

private lemma v5c_exp_sub_int_two_pi (a : ℝ) (k : ℤ) :
    Complex.exp (((a - (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((a : ℂ) * Complex.I) := by
  push_cast
  rw [sub_mul, Complex.exp_sub, mul_assoc (k : ℂ) (2 * (Real.pi : ℂ)) Complex.I,
    Complex.exp_int_mul_two_pi_mul_I, div_one]

private lemma v5c_exp_add_int_two_pi (a : ℝ) (k : ℤ) :
    Complex.exp (((a + (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((a : ℂ) * Complex.I) := by
  push_cast
  rw [add_mul, Complex.exp_add, mul_assoc (k : ℂ) (2 * (Real.pi : ℂ)) Complex.I,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma v5c_exists_sqBdry_angle_lift {F : ℝ × ℝ → ℂ}
    (hF_cont : ContinuousOn F {p : ℝ × ℝ | p.1 ∈ Set.Icc (-Real.pi) Real.pi ∧
      p.2 ∈ Set.Icc (-Real.pi) Real.pi ∧ (1 / 2 : ℝ) ≤ max |p.1| |p.2|})
    (hF_ne : ∀ p, p.1 ∈ Set.Icc (-Real.pi) Real.pi → p.2 ∈ Set.Icc (-Real.pi) Real.pi →
      (1 / 2 : ℝ) ≤ max |p.1| |p.2| → F p ≠ 0)
    (hF_per_x : ∀ y, F (Real.pi, y) = F (-Real.pi, y))
    (hF_per_y : ∀ x, F (x, Real.pi) = F (x, -Real.pi)) :
    let SqBdry : Set (ℝ × ℝ) :=
      ({-(1 / 2 : ℝ)} ×ˢ Set.Icc (-(1 / 2)) (1 / 2)) ∪
      ({(1 / 2 : ℝ)} ×ˢ Set.Icc (-(1 / 2)) (1 / 2)) ∪
      (Set.Icc (-(1 / 2)) (1 / 2) ×ˢ {-(1 / 2 : ℝ)}) ∪
      (Set.Icc (-(1 / 2)) (1 / 2) ×ˢ {(1 / 2 : ℝ)})
    ∃ αSq : ℝ × ℝ → ℝ, ContinuousOn αSq SqBdry ∧
      ∀ p ∈ SqBdry, Complex.exp ((αSq p : ℂ) * Complex.I) = F p / (‖F p‖ : ℂ) := by
  intro SqBdry
  have hpi : (1 / 2 : ℝ) < Real.pi := by linarith [Real.two_le_pi]
  let RL : Set (ℝ × ℝ) := Set.Icc (-Real.pi) (-(1 / 2)) ×ˢ Set.Icc (-Real.pi) Real.pi
  let RR : Set (ℝ × ℝ) := Set.Icc (1 / 2) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi
  let RB : Set (ℝ × ℝ) := Set.Icc (-(1 / 2)) (1 / 2) ×ˢ Set.Icc (-Real.pi) (-(1 / 2))
  let RT : Set (ℝ × ℝ) := Set.Icc (-(1 / 2)) (1 / 2) ×ˢ Set.Icc (1 / 2) Real.pi
  have hRL_ok : ∀ p ∈ RL, p.1 ∈ Set.Icc (-Real.pi) Real.pi ∧ p.2 ∈ Set.Icc (-Real.pi) Real.pi ∧
      (1 / 2 : ℝ) ≤ max |p.1| |p.2| := fun p hp =>
    ⟨⟨hp.1.1, by linarith [hp.1.2]⟩, hp.2,
      le_trans (by rw [abs_of_nonpos (by linarith [hp.1.2])]; linarith [hp.1.2]) (le_max_left _ _)⟩
  have hRR_ok : ∀ p ∈ RR, p.1 ∈ Set.Icc (-Real.pi) Real.pi ∧ p.2 ∈ Set.Icc (-Real.pi) Real.pi ∧
      (1 / 2 : ℝ) ≤ max |p.1| |p.2| := fun p hp =>
    ⟨⟨by linarith [hp.1.1], hp.1.2⟩, hp.2,
      le_trans (by rw [abs_of_nonneg (by linarith [hp.1.1])]; linarith [hp.1.1]) (le_max_left _ _)⟩
  have hRB_ok : ∀ p ∈ RB, p.1 ∈ Set.Icc (-Real.pi) Real.pi ∧ p.2 ∈ Set.Icc (-Real.pi) Real.pi ∧
      (1 / 2 : ℝ) ≤ max |p.1| |p.2| := fun p hp =>
    ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, ⟨hp.2.1, by linarith [hp.2.2]⟩,
      le_trans (by rw [abs_of_nonpos (by linarith [hp.2.2])]; linarith [hp.2.2]) (le_max_right _ _)⟩
  have hRT_ok : ∀ p ∈ RT, p.1 ∈ Set.Icc (-Real.pi) Real.pi ∧ p.2 ∈ Set.Icc (-Real.pi) Real.pi ∧
      (1 / 2 : ℝ) ≤ max |p.1| |p.2| := fun p hp =>
    ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, ⟨by linarith [hp.2.1], hp.2.2⟩,
      le_trans (by rw [abs_of_nonneg (by linarith [hp.2.1])]; linarith [hp.2.1]) (le_max_right _ _)⟩
  obtain ⟨αL, hαL_cont, hαL_exp⟩ := v5c_exists_rect_angle_lift (by linarith) (by linarith)
    (hF_cont.mono hRL_ok) fun p hp => hF_ne p (hRL_ok p hp).1 (hRL_ok p hp).2.1 (hRL_ok p hp).2.2
  obtain ⟨αR0, hαR0_cont, hαR0_exp⟩ := v5c_exists_rect_angle_lift (by linarith) (by linarith)
    (hF_cont.mono hRR_ok) fun p hp => hF_ne p (hRR_ok p hp).1 (hRR_ok p hp).2.1 (hRR_ok p hp).2.2
  obtain ⟨αB0, hαB0_cont, hαB0_exp⟩ := v5c_exists_rect_angle_lift (by norm_num) (by linarith)
    (hF_cont.mono hRB_ok) fun p hp => hF_ne p (hRB_ok p hp).1 (hRB_ok p hp).2.1 (hRB_ok p hp).2.2
  obtain ⟨αT0, hαT0_cont, hαT0_exp⟩ := v5c_exists_rect_angle_lift (by norm_num) (by linarith)
    (hF_cont.mono hRT_ok) fun p hp => hF_ne p (hRT_ok p hp).1 (hRT_ok p hp).2.1 (hRT_ok p hp).2.2
  obtain ⟨ky, hky⟩ := v5c_angle_lift_diff_const (isConnected_Icc (by linarith : -Real.pi ≤ -(1 / 2)))
    (α₁ := fun x => αL (x, Real.pi)) (α₂ := fun x => αL (x, -Real.pi))
    (hαL_cont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx => ⟨hx, right_mem_Icc.mpr (by linarith)⟩)
    (hαL_cont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx => ⟨hx, left_mem_Icc.mpr (by linarith)⟩)
    fun x hx => by
      rw [hαL_exp (x, Real.pi) ⟨hx, right_mem_Icc.mpr (by linarith)⟩,
        hαL_exp (x, -Real.pi) ⟨hx, left_mem_Icc.mpr (by linarith)⟩, hF_per_y x]
  obtain ⟨kx, hkx⟩ := v5c_angle_lift_diff_const (isConnected_Icc (by linarith : -Real.pi ≤ Real.pi))
    (α₁ := fun y => αR0 (Real.pi, y)) (α₂ := fun y => αL (-Real.pi, y))
    (hαR0_cont.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => ⟨right_mem_Icc.mpr (by linarith), hy⟩)
    (hαL_cont.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => ⟨left_mem_Icc.mpr (by linarith), hy⟩)
    fun y hy => by
      rw [hαR0_exp (Real.pi, y) ⟨right_mem_Icc.mpr (by linarith), hy⟩,
        hαL_exp (-Real.pi, y) ⟨left_mem_Icc.mpr (by linarith), hy⟩, hF_per_x y]
  let αR1 : ℝ × ℝ → ℝ := fun p => αR0 p - (kx : ℝ) * (2 * Real.pi)
  have hαR1_cont : ContinuousOn αR1 RR := hαR0_cont.sub continuousOn_const
  have hαR1_exp : ∀ p ∈ RR, Complex.exp ((αR1 p : ℂ) * Complex.I) = F p / (‖F p‖ : ℂ) := fun p hp =>
    (v5c_exp_sub_int_two_pi (αR0 p) kx).trans (hαR0_exp p hp)
  have hαR1_per : ∀ y ∈ Set.Icc (-Real.pi) Real.pi, αR1 (Real.pi, y) = αL (-Real.pi, y) := fun y hy => by
    dsimp only [αR1]; linarith [hkx y hy]
  obtain ⟨kyR, hkyR⟩ := v5c_angle_lift_diff_const (isConnected_Icc (by linarith : (1 / 2 : ℝ) ≤ Real.pi))
    (α₁ := fun x => αR1 (x, Real.pi)) (α₂ := fun x => αR1 (x, -Real.pi))
    (hαR1_cont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx => ⟨hx, right_mem_Icc.mpr (by linarith)⟩)
    (hαR1_cont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx => ⟨hx, left_mem_Icc.mpr (by linarith)⟩)
    fun x hx => by
      rw [hαR1_exp (x, Real.pi) ⟨hx, right_mem_Icc.mpr (by linarith)⟩,
        hαR1_exp (x, -Real.pi) ⟨hx, left_mem_Icc.mpr (by linarith)⟩, hF_per_y x]
  have hkyR_eq : (kyR : ℝ) * (2 * Real.pi) = (ky : ℝ) * (2 * Real.pi) := by
    have h1 := hkyR Real.pi (right_mem_Icc.mpr (by linarith))
    have h2 := hky (-Real.pi) (left_mem_Icc.mpr (by linarith))
    rw [hαR1_per Real.pi (right_mem_Icc.mpr (by linarith)),
      hαR1_per (-Real.pi) (left_mem_Icc.mpr (by linarith))] at h1
    linarith
  obtain ⟨kB, hkB⟩ := v5c_angle_lift_diff_const (isConnected_Icc (by linarith : -Real.pi ≤ -(1 / 2)))
    (α₁ := fun y => αB0 (-(1 / 2), y)) (α₂ := fun y => αL (-(1 / 2), y))
    (hαB0_cont.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => ⟨left_mem_Icc.mpr (by norm_num), hy⟩)
    (hαL_cont.comp (continuousOn_const.prodMk continuousOn_id) fun y hy =>
      ⟨right_mem_Icc.mpr (by linarith), ⟨hy.1, by linarith [hy.2]⟩⟩)
    fun y hy => by
      rw [hαB0_exp (-(1 / 2), y) ⟨left_mem_Icc.mpr (by norm_num), hy⟩,
        hαL_exp (-(1 / 2), y) ⟨right_mem_Icc.mpr (by linarith), ⟨hy.1, by linarith [hy.2]⟩⟩]
  let αB : ℝ × ℝ → ℝ := fun p => αB0 p - (kB : ℝ) * (2 * Real.pi)
  have hαB_cont : ContinuousOn αB RB := hαB0_cont.sub continuousOn_const
  have hαB_exp : ∀ p ∈ RB, Complex.exp ((αB p : ℂ) * Complex.I) = F p / (‖F p‖ : ℂ) := fun p hp =>
    (v5c_exp_sub_int_two_pi (αB0 p) kB).trans (hαB0_exp p hp)
  have hαB_L : ∀ y ∈ Set.Icc (-Real.pi) (-(1 / 2)), αB (-(1 / 2), y) = αL (-(1 / 2), y) := fun y hy => by
    dsimp only [αB]; linarith [hkB y hy]
  obtain ⟨km, hkm⟩ := v5c_angle_lift_diff_const (isConnected_Icc (by linarith : -Real.pi ≤ -(1 / 2)))
    (α₁ := fun y => αB (1 / 2, y)) (α₂ := fun y => αR1 (1 / 2, y))
    (hαB_cont.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => ⟨right_mem_Icc.mpr (by norm_num), hy⟩)
    (hαR1_cont.comp (continuousOn_const.prodMk continuousOn_id) fun y hy =>
      ⟨left_mem_Icc.mpr (by linarith), ⟨hy.1, by linarith [hy.2]⟩⟩)
    fun y hy => by
      rw [hαB_exp (1 / 2, y) ⟨right_mem_Icc.mpr (by norm_num), hy⟩,
        hαR1_exp (1 / 2, y) ⟨left_mem_Icc.mpr (by linarith), ⟨hy.1, by linarith [hy.2]⟩⟩]
  let αR : ℝ × ℝ → ℝ := fun p => αR1 p + (km : ℝ) * (2 * Real.pi)
  have hαR_cont : ContinuousOn αR RR := hαR1_cont.add continuousOn_const
  have hαR_exp : ∀ p ∈ RR, Complex.exp ((αR p : ℂ) * Complex.I) = F p / (‖F p‖ : ℂ) := fun p hp =>
    (v5c_exp_add_int_two_pi (αR1 p) km).trans (hαR1_exp p hp)
  have hαB_R : ∀ y ∈ Set.Icc (-Real.pi) (-(1 / 2)), αB (1 / 2, y) = αR (1 / 2, y) := fun y hy => by
    dsimp only [αR]; linarith [hkm y hy]
  obtain ⟨kT, hkT⟩ := v5c_angle_lift_diff_const (isConnected_Icc (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2))
    (α₁ := fun x => αT0 (x, Real.pi)) (α₂ := fun x => αB (x, -Real.pi) + (ky : ℝ) * (2 * Real.pi))
    (hαT0_cont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx => ⟨hx, right_mem_Icc.mpr (by linarith)⟩)
    ((hαB_cont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx =>
      ⟨hx, left_mem_Icc.mpr (by linarith)⟩).add continuousOn_const)
    fun x hx => by
      rw [hαT0_exp (x, Real.pi) ⟨hx, right_mem_Icc.mpr (by linarith)⟩, hF_per_y x,
        v5c_exp_add_int_two_pi (αB (x, -Real.pi)) ky,
        hαB_exp (x, -Real.pi) ⟨hx, left_mem_Icc.mpr (by linarith)⟩]
  let αT : ℝ × ℝ → ℝ := fun p => αT0 p - (kT : ℝ) * (2 * Real.pi)
  have hαT_cont : ContinuousOn αT RT := hαT0_cont.sub continuousOn_const
  have hαT_exp : ∀ p ∈ RT, Complex.exp ((αT p : ℂ) * Complex.I) = F p / (‖F p‖ : ℂ) := fun p hp =>
    (v5c_exp_sub_int_two_pi (αT0 p) kT).trans (hαT0_exp p hp)
  have hαT_per : ∀ x ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
      αT (x, Real.pi) = αB (x, -Real.pi) + (ky : ℝ) * (2 * Real.pi) := fun x hx => by
    dsimp only [αT]; linarith [hkT x hx]
  have hαT_L : ∀ y ∈ Set.Icc (1 / 2 : ℝ) Real.pi, αT (-(1 / 2), y) = αL (-(1 / 2), y) := by
    obtain ⟨kTL, hkTL⟩ := v5c_angle_lift_diff_const (isConnected_Icc (by linarith : (1 / 2 : ℝ) ≤ Real.pi))
      (α₁ := fun y => αT (-(1 / 2), y)) (α₂ := fun y => αL (-(1 / 2), y))
      (hαT_cont.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => ⟨left_mem_Icc.mpr (by norm_num), hy⟩)
      (hαL_cont.comp (continuousOn_const.prodMk continuousOn_id) fun y hy =>
        ⟨right_mem_Icc.mpr (by linarith), ⟨by linarith [hy.1], hy.2⟩⟩)
      fun y hy => by
        rw [hαT_exp (-(1 / 2), y) ⟨left_mem_Icc.mpr (by norm_num), hy⟩,
          hαL_exp (-(1 / 2), y) ⟨right_mem_Icc.mpr (by linarith), ⟨by linarith [hy.1], hy.2⟩⟩]
    have h0 : (kTL : ℝ) * (2 * Real.pi) = 0 := by
      have h1 := hkTL Real.pi (right_mem_Icc.mpr (by linarith))
      have h2 := hαT_per (-(1 / 2)) (left_mem_Icc.mpr (by norm_num))
      have h3 := hαB_L (-Real.pi) (left_mem_Icc.mpr (by linarith))
      have h4 := hky (-(1 / 2)) (right_mem_Icc.mpr (by linarith))
      linarith
    intro y hy; linarith [hkTL y hy]
  have hαT_R : ∀ y ∈ Set.Icc (1 / 2 : ℝ) Real.pi, αT (1 / 2, y) = αR (1 / 2, y) := by
    obtain ⟨kTR, hkTR⟩ := v5c_angle_lift_diff_const (isConnected_Icc (by linarith : (1 / 2 : ℝ) ≤ Real.pi))
      (α₁ := fun y => αT (1 / 2, y)) (α₂ := fun y => αR (1 / 2, y))
      (hαT_cont.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => ⟨right_mem_Icc.mpr (by norm_num), hy⟩)
      (hαR_cont.comp (continuousOn_const.prodMk continuousOn_id) fun y hy =>
        ⟨left_mem_Icc.mpr (by linarith), ⟨by linarith [hy.1], hy.2⟩⟩)
      fun y hy => by
        rw [hαT_exp (1 / 2, y) ⟨right_mem_Icc.mpr (by norm_num), hy⟩,
          hαR_exp (1 / 2, y) ⟨left_mem_Icc.mpr (by linarith), ⟨by linarith [hy.1], hy.2⟩⟩]
    have h0 : (kTR : ℝ) * (2 * Real.pi) = 0 := by
      have h1 := hkTR Real.pi (right_mem_Icc.mpr (by linarith))
      have h2 := hαT_per (1 / 2) (right_mem_Icc.mpr (by norm_num))
      have h3 := hαB_R (-Real.pi) (left_mem_Icc.mpr (by linarith))
      have h4 := hkyR (1 / 2) (left_mem_Icc.mpr (by linarith))
      have hR_diff : αR (1 / 2, Real.pi) - αR (1 / 2, -Real.pi) = (ky : ℝ) * (2 * Real.pi) := by
        dsimp only [αR]; linarith
      linarith
    intro y hy; linarith [hkTR y hy]
  let αSq : ℝ × ℝ → ℝ := fun p =>
    if p.1 ≤ -(1 / 2) then αL p else if (1 / 2 : ℝ) ≤ p.1 then αR p else if p.2 ≤ -(1 / 2) then αB p else αT p
  let EL : Set (ℝ × ℝ) := {-(1 / 2 : ℝ)} ×ˢ Set.Icc (-(1 / 2)) (1 / 2)
  let ER : Set (ℝ × ℝ) := {(1 / 2 : ℝ)} ×ˢ Set.Icc (-(1 / 2)) (1 / 2)
  let EB : Set (ℝ × ℝ) := Set.Icc (-(1 / 2)) (1 / 2) ×ˢ {-(1 / 2 : ℝ)}
  let ET : Set (ℝ × ℝ) := Set.Icc (-(1 / 2)) (1 / 2) ×ˢ {(1 / 2 : ℝ)}
  have hEL_eq : ∀ p ∈ EL, αSq p = αL p := fun p hp => by
    dsimp only [αSq]; simp only [le_of_eq (Set.mem_singleton_iff.mp hp.1), ↓reduceIte]
  have hER_eq : ∀ p ∈ ER, αSq p = αR p := fun p hp => by
    have hp1 : p.1 = 1 / 2 := hp.1
    dsimp only [αSq]
    have h1 : ¬ (p.1 ≤ -(1 / 2 : ℝ)) := by linarith
    have h2 : (1 / 2 : ℝ) ≤ p.1 := by linarith
    simp only [h1, h2, ↓reduceIte]
  have hEB_eq : ∀ p ∈ EB, αSq p = αB p := fun p hp => by
    have hp2 : p.2 = -(1 / 2 : ℝ) := hp.2
    dsimp only [αSq]; split_ifs with h1 h2 h3
    · have hp_eq : p = (-(1 / 2 : ℝ), -(1 / 2 : ℝ)) := Prod.ext (le_antisymm h1 hp.1.1) hp2
      rw [hp_eq]; exact (hαB_L (-(1 / 2)) ⟨by linarith, le_rfl⟩).symm
    · have hp_eq : p = ((1 / 2 : ℝ), -(1 / 2 : ℝ)) := Prod.ext (le_antisymm hp.1.2 h2) hp2
      rw [hp_eq]; exact (hαB_R (-(1 / 2)) ⟨by linarith, le_rfl⟩).symm
    · rfl
    · exact absurd (le_of_eq hp2) h3
  have hET_eq : ∀ p ∈ ET, αSq p = αT p := fun p hp => by
    have hp2 : p.2 = 1 / 2 := hp.2
    dsimp only [αSq]; split_ifs with h1 h2 h3
    · have hp_eq : p = (-(1 / 2 : ℝ), (1 / 2 : ℝ)) := Prod.ext (le_antisymm h1 hp.1.1) hp2
      rw [hp_eq]; exact (hαT_L (1 / 2) ⟨le_rfl, by linarith⟩).symm
    · have hp_eq : p = ((1 / 2 : ℝ), (1 / 2 : ℝ)) := Prod.ext (le_antisymm hp.1.2 h2) hp2
      rw [hp_eq]; exact (hαT_R (1 / 2) ⟨le_rfl, by linarith⟩).symm
    · linarith
    · rfl
  have hcL : ContinuousOn αSq EL :=
    (hαL_cont.mono (t := EL) fun p hp => ⟨⟨by linarith [Set.mem_singleton_iff.mp hp.1], le_of_eq hp.1⟩,
      ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩).congr hEL_eq
  have hcR : ContinuousOn αSq ER :=
    (hαR_cont.mono (t := ER) fun p hp => ⟨⟨le_of_eq (Set.mem_singleton_iff.mp hp.1).symm, by linarith [Set.mem_singleton_iff.mp hp.1]⟩,
      ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩).congr hER_eq
  have hcB : ContinuousOn αSq EB :=
    (hαB_cont.mono (t := EB) fun p hp => ⟨hp.1, ⟨by linarith [Set.mem_singleton_iff.mp hp.2], le_of_eq hp.2⟩⟩).congr hEB_eq
  have hcT : ContinuousOn αSq ET :=
    (hαT_cont.mono (t := ET) fun p hp => ⟨hp.1, ⟨le_of_eq (Set.mem_singleton_iff.mp hp.2).symm, by linarith [Set.mem_singleton_iff.mp hp.2]⟩⟩).congr hET_eq
  have hclL : IsClosed EL := isClosed_singleton.prod isClosed_Icc
  have hclR : IsClosed ER := isClosed_singleton.prod isClosed_Icc
  have hclB : IsClosed EB := isClosed_Icc.prod isClosed_singleton
  have hclT : IsClosed ET := isClosed_Icc.prod isClosed_singleton
  refine ⟨αSq, ((hcL.union_of_isClosed hcR hclL hclR).union_of_isClosed hcB (hclL.union hclR) hclB).union_of_isClosed
      hcT ((hclL.union hclR).union hclB) hclT, ?_⟩
  rintro p (((hp | hp) | hp) | hp)
  · rw [hEL_eq p hp]; exact hαL_exp p ⟨⟨by linarith [Set.mem_singleton_iff.mp hp.1], le_of_eq hp.1⟩,
      ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
  · rw [hER_eq p hp]; exact hαR_exp p ⟨⟨le_of_eq (Set.mem_singleton_iff.mp hp.1).symm, by linarith [Set.mem_singleton_iff.mp hp.1]⟩,
      ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
  · rw [hEB_eq p hp]; exact hαB_exp p ⟨hp.1, ⟨by linarith [Set.mem_singleton_iff.mp hp.2], le_of_eq hp.2⟩⟩
  · rw [hET_eq p hp]; exact hαT_exp p ⟨hp.1, ⟨le_of_eq (Set.mem_singleton_iff.mp hp.2).symm, by linarith [Set.mem_singleton_iff.mp hp.2]⟩⟩

/-- **Punctured-Torus Boundary Angle Lift (`v5c_torusPuncturedBdry_angle_lift`)**:
Every continuous nonvanishing `U : Euc4 → ℂ` on `modelPuncturedTorusCore` admits a continuous real
angle lift `θ : BoundaryS1 × BoundaryS1 → ℝ` on `torusPuncturedBdry`! -/
theorem v5c_torusPuncturedBdry_angle_lift {U : Euc4 → ℂ}
    (hU_cont : ContinuousOn U modelPuncturedTorusCore)
    (hU_ne : ∀ z ∈ modelPuncturedTorusCore, U z ≠ 0) :
    ∃ θ : BoundaryS1 × BoundaryS1 → ℝ, ContinuousOn θ torusPuncturedBdry ∧
      ∀ q ∈ torusPuncturedBdry,
        Complex.exp ((θ q : ℂ) * Complex.I) =
          U (torusThickMap q.1.1 q.2.1 0) / (‖U (torusThickMap q.1.1 q.2.1 0)‖ : ℂ) := by
  let gMap : ℝ × ℝ → Euc4 := fun p =>
    torusThickMap (rotAngle2D p.1 torusBaseE0) (rotAngle2D p.2 torusBaseE0) 0
  have hg_cont : Continuous gMap := by
    have hrot : Continuous fun t : ℝ => rotAngle2D t torusBaseE0 := by
      have hEq : (fun t : ℝ => rotAngle2D t torusBaseE0) =
          fun t => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.cos t, Real.sin t] := by
        funext t; ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0]
      rw [hEq]
      exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
        (continuous_pi fun i => by fin_cases i; exact Real.continuous_cos; exact Real.continuous_sin)
    have htm : Continuous fun q : Euc 2 × Euc 2 => torusThickMap q.1 q.2 0 := by
      have hEq : (fun q : Euc 2 × Euc 2 => torusThickMap q.1 q.2 0) = fun q => euc2ProdToEuc4 q := by
        funext q; unfold torusThickMap; simp
      rw [hEq]; exact contDiff_euc2ProdToEuc4.continuous
    exact htm.comp ((hrot.comp continuous_fst).prodMk (hrot.comp continuous_snd))
  let F : ℝ × ℝ → ℂ := fun p => U (gMap p)
  have hrot_pi : rotAngle2D Real.pi torusBaseE0 = rotAngle2D (-Real.pi) torusBaseE0 := by
    ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0]
  obtain ⟨αSq, hαSq_cont, hαSq_exp⟩ := v5c_exists_sqBdry_angle_lift (F := F)
    (hU_cont.comp hg_cont.continuousOn fun p hp => ⟨_, v5c_rotBase_mem_torusPunctured2D_of_max_ge_half hp.1 hp.2.1 hp.2.2, rfl⟩)
    (fun p h1 h2 h3 => hU_ne _ ⟨_, v5c_rotBase_mem_torusPunctured2D_of_max_ge_half h1 h2 h3, rfl⟩)
    (fun y => by dsimp only [F, gMap]; rw [hrot_pi])
    (fun x => by dsimp only [F, gMap]; rw [hrot_pi])
  let xy : BoundaryS1 × BoundaryS1 → ℝ × ℝ := fun q => (Real.arcsin ((q.1 : Euc 2) 1), Real.arcsin ((q.2 : Euc 2) 1))
  let mNorm : BoundaryS1 × BoundaryS1 → ℝ := fun q => max |(xy q).1| |(xy q).2|
  let ray : (BoundaryS1 × BoundaryS1) → ℝ → ℝ × ℝ := fun q t =>
    let lam : ℝ := (1 - t) * (1 / (2 * mNorm q)) + t
    (lam * (xy q).1, lam * (xy q).2)
  have hbdry_cpt : IsCompact torusPuncturedBdry := by
    have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
    exact (isClosed_eq
      (((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm).pow 2).add
       ((((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm).pow 2))
      continuous_const).isCompact
  have hxy_cont : Continuous xy :=
    (Real.continuous_arcsin.comp ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
      (continuous_subtype_val.comp continuous_fst))).prodMk
    (Real.continuous_arcsin.comp ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
      (continuous_subtype_val.comp continuous_snd)))
  have hm_cont : Continuous mNorm := (hxy_cont.fst.abs).max (hxy_cont.snd.abs)
  have hray_cont : ContinuousOn (Function.uncurry ray) (torusPuncturedBdry ×ˢ Set.Icc (0 : ℝ) 1) := by
    have hlam : ContinuousOn (fun p : (BoundaryS1 × BoundaryS1) × ℝ =>
        (1 - p.2) * (1 / (2 * mNorm p.1)) + p.2) (torusPuncturedBdry ×ˢ Set.Icc (0 : ℝ) 1) :=
      ((continuousOn_const.sub continuousOn_snd).mul
        (continuousOn_const.div (continuousOn_const.mul (hm_cont.comp continuous_fst).continuousOn)
          fun p (hp : p ∈ torusPuncturedBdry ×ˢ Set.Icc (0 : ℝ) 1) => mul_ne_zero (by norm_num)
            (v5c_torusPuncturedBdry_arcsin_props hp.1).2.2.2.2.ne')).add continuousOn_snd
    exact (hlam.mul (hxy_cont.fst.comp continuous_fst).continuousOn).prodMk
      (hlam.mul (hxy_cont.snd.comp continuous_fst).continuousOn)
  have hray_core : ∀ q ∈ torusPuncturedBdry, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      gMap (ray q t) ∈ modelPuncturedTorusCore := by
    intro q hq t ht
    obtain ⟨hq10, hq20, hx_lt, hy_lt, hm_pos⟩ := v5c_torusPuncturedBdry_arcsin_props hq
    have hm_pos' : 0 < mNorm q := hm_pos
    have hm_lt : mNorm q < 1 / 2 := max_lt hx_lt hy_lt
    set lam : ℝ := (1 - t) * (1 / (2 * mNorm q)) + t
    have hlam_ge1 : 1 ≤ lam := by
      have h1 : (1 : ℝ) ≤ 1 / (2 * mNorm q) := by rw [le_div_iff₀ (by positivity)]; linarith
      nlinarith [ht.1, ht.2]
    have hlam_max_le : lam * mNorm q ≤ 1 / 2 := by
      have h1 : lam * mNorm q = (1 - t) * (1 / 2) + t * mNorm q := by
        dsimp only [lam]; field_simp [hm_pos'.ne']
      nlinarith [ht.1, ht.2, hm_lt]
    have habs_le (a : ℝ) (ha : |a| ≤ mNorm q) : |lam * a| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos (show 0 < lam by linarith)]
      exact (mul_le_mul_of_nonneg_left ha (by linarith)).trans hlam_max_le
    have hcos_le (a : ℝ) (ha : |a| ≤ mNorm q) : Real.cos (lam * a) ≤ Real.cos a := by
      have hc1 : Real.cos (lam * a) = Real.cos |lam * a| := by
        rcases le_or_gt 0 (lam * a) with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_neg h, Real.cos_neg]
      have hc2 : Real.cos a = Real.cos |a| := by
        rcases le_or_gt 0 a with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_neg h, Real.cos_neg]
      rw [hc1, hc2]
      refine Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, by linarith [ha, hm_lt, Real.two_le_pi]⟩
        ⟨abs_nonneg _, by linarith [habs_le a ha, Real.two_le_pi]⟩ ?_
      rw [abs_mul, abs_of_pos (show 0 < lam by linarith)]; nlinarith [abs_nonneg a]
    have hdist_eq (u : ℝ) : ‖rotAngle2D u torusBaseE0 - torusBaseE0‖ ^ 2 = 2 - 2 * Real.cos u := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, rotAngle2D, torusBaseE0, WithLp.ofLp_toLp, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_one, mul_zero, sub_zero, add_zero, Real.norm_eq_abs, sq_abs]
      nlinarith [Real.cos_sq_add_sin_sq u]
    have hq_eq : 2 - 2 * Real.cos (xy q).1 + (2 - 2 * Real.cos (xy q).2) = 1 / 16 := by
      rw [← hdist_eq (xy q).1, ← hdist_eq (xy q).2,
        v5c_rotBase_arcsin_eq q.1 (by linarith), v5c_rotBase_arcsin_eq q.2 (by linarith)]
      exact hq
    refine ⟨(⟨rotAngle2D (lam * (xy q).1) torusBaseE0,
          mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩,
        ⟨rotAngle2D (lam * (xy q).2) torusBaseE0,
          mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩), ?_, rfl⟩
    change (1 / 16 : ℝ) ≤ ‖rotAngle2D (lam * (xy q).1) torusBaseE0 - torusBaseE0‖ ^ 2 +
      ‖rotAngle2D (lam * (xy q).2) torusBaseE0 - torusBaseE0‖ ^ 2
    rw [hdist_eq, hdist_eq]
    have hx_le : |(xy q).1| ≤ mNorm q := le_max_left _ _
    have hy_le : |(xy q).2| ≤ mNorm q := le_max_right _ _
    linarith [hcos_le (xy q).1 hx_le, hcos_le (xy q).2 hy_le]
  obtain ⟨Δ_ray, hΔ_cont, _, hΔ_exp⟩ := v5c_exists_param_interval_lift hbdry_cpt (by norm_num : (0 : ℝ) ≤ 1)
    (G := fun q t => F (ray q t))
    (hU_cont.comp (hg_cont.continuousOn.comp hray_cont fun p _ => Set.mem_univ _)
      fun p hp => hray_core p.1 hp.1 p.2 hp.2)
    fun q hq t ht => hU_ne _ (hray_core q hq t ht)
  let SqBdry : Set (ℝ × ℝ) :=
    ({-(1 / 2 : ℝ)} ×ˢ Set.Icc (-(1 / 2)) (1 / 2)) ∪
    ({(1 / 2 : ℝ)} ×ˢ Set.Icc (-(1 / 2)) (1 / 2)) ∪
    (Set.Icc (-(1 / 2)) (1 / 2) ×ˢ {-(1 / 2 : ℝ)}) ∪
    (Set.Icc (-(1 / 2)) (1 / 2) ×ˢ {(1 / 2 : ℝ)})
  have hray0_mem : ∀ q ∈ torusPuncturedBdry, ray q 0 ∈ SqBdry := fun q hq => by
    have hm_pos : 0 < mNorm q := (v5c_torusPuncturedBdry_arcsin_props hq).2.2.2.2
    have h1 : (ray q 0).1 = (1 / (2 * mNorm q)) * (xy q).1 := by dsimp only [ray]; ring
    have h2 : (ray q 0).2 = (1 / (2 * mNorm q)) * (xy q).2 := by dsimp only [ray]; ring
    have ha1 : |(ray q 0).1| ≤ 1 / 2 := by
      rw [h1, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * mNorm q))]
      have hle : |(xy q).1| ≤ mNorm q := le_max_left _ _
      calc (1 / (2 * mNorm q)) * |(xy q).1| ≤ (1 / (2 * mNorm q)) * mNorm q :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = 1 / 2 := by field_simp [hm_pos.ne']
    have ha2 : |(ray q 0).2| ≤ 1 / 2 := by
      rw [h2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * mNorm q))]
      have hle : |(xy q).2| ≤ mNorm q := le_max_right _ _
      calc (1 / (2 * mNorm q)) * |(xy q).2| ≤ (1 / (2 * mNorm q)) * mNorm q :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = 1 / 2 := by field_simp [hm_pos.ne']
    rcases le_total |(xy q).1| |(xy q).2| with hle | hge
    · have hm_eq : mNorm q = |(xy q).2| := max_eq_right hle
      rcases le_total 0 (xy q).2 with hp | hn
      · right; refine ⟨abs_le.mp ha1, ?_⟩
        rw [Set.mem_singleton_iff, h2, hm_eq, abs_of_nonneg hp]
        have hpos : 0 < (xy q).2 := by rw [hm_eq, abs_of_nonneg hp] at hm_pos; exact hm_pos
        field_simp [hpos.ne']
      · left; right; refine ⟨abs_le.mp ha1, ?_⟩
        rw [Set.mem_singleton_iff, h2, hm_eq, abs_of_nonpos hn]
        have hneg : (xy q).2 < 0 := by rw [hm_eq, abs_of_nonpos hn] at hm_pos; linarith
        have hcalc : 1 / (2 * -(xy q).2) * (xy q).2 = -(1 / 2 : ℝ) := by
          have hne : (xy q).2 ≠ 0 := hneg.ne
          field_simp [hne]
        exact hcalc
    · have hm_eq : mNorm q = |(xy q).1| := max_eq_left hge
      rcases le_total 0 (xy q).1 with hp | hn
      · left; left; right; refine ⟨?_, abs_le.mp ha2⟩
        rw [Set.mem_singleton_iff, h1, hm_eq, abs_of_nonneg hp]
        have hpos : 0 < (xy q).1 := by rw [hm_eq, abs_of_nonneg hp] at hm_pos; exact hm_pos
        field_simp [hpos.ne']
      · left; left; left; refine ⟨?_, abs_le.mp ha2⟩
        rw [Set.mem_singleton_iff, h1, hm_eq, abs_of_nonpos hn]
        have hneg : (xy q).1 < 0 := by rw [hm_eq, abs_of_nonpos hn] at hm_pos; linarith
        have hcalc : 1 / (2 * -(xy q).1) * (xy q).1 = -(1 / 2 : ℝ) := by
          have hne : (xy q).1 ≠ 0 := hneg.ne
          field_simp [hne]
        exact hcalc
  let θ : BoundaryS1 × BoundaryS1 → ℝ := fun q => αSq (ray q 0) + Δ_ray q 1
  have hθ_cont : ContinuousOn θ torusPuncturedBdry :=
    (hαSq_cont.comp (hray_cont.comp (continuousOn_id.prodMk continuousOn_const)
      fun q hq => ⟨hq, left_mem_Icc.mpr zero_le_one⟩) hray0_mem).add
      (hΔ_cont.comp (continuousOn_id.prodMk continuousOn_const) fun q hq => ⟨hq, right_mem_Icc.mpr zero_le_one⟩)
  refine ⟨θ, hθ_cont, fun q hq => ?_⟩
  obtain ⟨hq10, hq20, _, _, _⟩ := v5c_torusPuncturedBdry_arcsin_props hq
  have hray1 : ray q 1 = xy q := by ext <;> simp [ray]
  have hg1 : gMap (ray q 1) = torusThickMap q.1.1 q.2.1 0 := by
    rw [hray1]; dsimp only [gMap, xy]
    rw [v5c_rotBase_arcsin_eq q.1 (by linarith), v5c_rotBase_arcsin_eq q.2 (by linarith)]
  have hne0 : F (ray q 0) ≠ 0 := hU_ne _ (hray_core q hq 0 (left_mem_Icc.mpr zero_le_one))
  have hne1 : F (ray q 1) ≠ 0 := hU_ne _ (hray_core q hq 1 (right_mem_Icc.mpr zero_le_one))
  have hn0 : (‖F (ray q 0)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hne0)
  have hn1 : (‖F (ray q 1)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hne1)
  dsimp only [θ]; push_cast
  rw [add_mul, Complex.exp_add, hαSq_exp (ray q 0) (hray0_mem q hq),
    hΔ_exp q hq 1 (right_mem_Icc.mpr zero_le_one)]
  have hsimp : F (ray q 0) / (‖F (ray q 0)‖ : ℂ) * (F (ray q 1) / (‖F (ray q 1)‖ : ℂ) /
      (F (ray q 0) / (‖F (ray q 0)‖ : ℂ))) = F (ray q 1) / (‖F (ray q 1)‖ : ℂ) := by
    field_simp [hne0, hne1, hn0, hn1]
  rw [hsimp]; dsimp only [F]; rw [hg1]

end PuncturedTorusLift

#print axioms v5c_torusPuncturedBdry_angle_lift

end SwarmV5Close

end Poincare4DModern.Core
