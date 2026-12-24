/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildALead_08_SelfHitV3BFinger4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_02_AnnulusSeam4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_50A1_Torus3DStraightTubes4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.4` Protective Route — Module 04C: Chord-to-Angle Seam Identity & Anisotropic `#235` Exit-Rim Rescaler
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24Prot_04C_ExitRimToSeamChord4D`)

Compact, self-contained geometric primitives bridging `ChildALead_08.childALead08_exitRim_regularAnnulus4D`
(the exact `#235` A- and B-partner flank exit rims) directly into the torus-angle exterior shell chart
and onto the Stage-1 chord seam (`torusChordMap`):
1. `sub24Prot_04C_chordToAngle_eq` & `sub24Prot_04C_chordToAngle_bounds`:
   Exact trigonometric identity `torusChordMap (q, v) = torusThickMap (rotAngle2D (2 arcsin (q₀/2)) e₀)
   (rotAngle2D (2 arcsin (q₁/2)) e₀) v` with `‖rot - e₀‖² = ‖q‖²` and `‖q‖ ≤ ‖chordToAngle q‖`.
2. `sub24Prot_04C_jordan_outside_puncture`:
   Every angle pair `a ∈ [-π, π]²` with `1/2 ≤ ‖a‖` satisfies
   `1/16 < ‖rotAngle2D (a 0) e₀ - e₀‖² + ‖rotAngle2D (a 1) e₀ - e₀‖²` (strictly outside the Stage-1 puncture).
3. `sub24Prot_04C_anisotropic_exitRim_scale_annulus`:
   Block-triangular regular 4D annulus `Cdx25B2RegularAnnulus Euc4` (both `isB = false` & `isB = true`)
   smoothly rescaling ANY `#235` / `ChildALead_08` exit rim `(q₁, δ₁)` at `s₂_in` onto ANY target
   width pair `(q₂, δ₂)` at `s₂_out` inside `{1 < R_v - max δ₁ δ₂ ≤ ‖v‖ ≤ R_v + max δ₁ δ₂ < 9/8}`,
   100% disjoint from `modelPuncturedTorus4D` — directly enabling equal-width framing bridge joins
   (`δ₂ = q₂ = δ_w`) onto `ChildBAnn_01_FramingBridge4D` and `Sub24Prot_04A`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical RealInnerProductSpace

/-! ## Section 1: Exact Chord-to-Angle Identity & Jordan Puncture Clearance -/

/-- Exact inverse-chord angle coordinates `(q₀, q₁) ↦ (2 arcsin (q₀ / 2), 2 arcsin (q₁ / 2))`. -/
def sub24Prot_chordToAngle (q : Euc 2) : Euc 2 :=
  WithLp.toLp 2 ![2 * Real.arcsin (q 0 / 2), 2 * Real.arcsin (q 1 / 2)]

private lemma sub24Prot_04C_rot_two_arcsin_eq_chordS1 {t : ℝ} (ht : |t| ≤ 2) :
    rotAngle2D (2 * Real.arcsin (t / 2)) torusBaseE0 = chordS1 t := by
  have ht' := abs_le.mp ht
  have hlo : (-1 : ℝ) ≤ t / 2 := by linarith
  have hhi : t / 2 ≤ 1 := by linarith
  have hsin : Real.sin (Real.arcsin (t / 2)) = t / 2 := Real.sin_arcsin hlo hhi
  have hcos : Real.cos (Real.arcsin (t / 2)) = Real.sqrt (1 - (t / 2) ^ 2) := Real.cos_arcsin (t / 2)
  ext i; fin_cases i
  · simp only [rotAngle2D, torusBaseE0, chordS1, WithLp.ofLp_toLp, Fin.zero_eta,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, sub_zero, Real.cos_two_mul', hsin]
    have hcs := Real.cos_sq_add_sin_sq (Real.arcsin (t / 2))
    rw [hsin] at hcs; linarith
  · simp only [rotAngle2D, torusBaseE0, chordS1, WithLp.ofLp_toLp, Fin.mk_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero, Real.sin_two_mul, hsin, hcos]
    have hsq : 1 - (t / 2) ^ 2 = 1 - t ^ 2 / 4 := by ring
    rw [hsq]; ring

/-- **Exact Chord-to-Angle Identity (`sub24Prot_04C_chordToAngle_eq`)**:
Identifies `torusChordMap (q, v)` pointwise with `torusThickMap` in angle coordinates
`sub24Prot_chordToAngle q`. -/
theorem sub24Prot_04C_chordToAngle_eq {q : Euc 2} (hq0 : |q 0| ≤ 2) (hq1 : |q 1| ≤ 2) (v : Euc 2) :
    torusChordMap (euc2ProdToEuc4 (q, v)) =
      torusThickMap (rotAngle2D (sub24Prot_chordToAngle q 0) torusBaseE0)
        (rotAngle2D (sub24Prot_chordToAngle q 1) torusBaseE0) v := by
  dsimp only [torusChordMap, sub24Prot_chordToAngle]
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [sub24Prot_04C_rot_two_arcsin_eq_chordS1 hq0, sub24Prot_04C_rot_two_arcsin_eq_chordS1 hq1]

/-- **Chord-to-Angle Metric & Norm Bounds (`sub24Prot_04C_chordToAngle_bounds`)**. -/
theorem sub24Prot_04C_chordToAngle_bounds {q : Euc 2} (hq : ‖q‖ < 1) :
    |sub24Prot_chordToAngle q 0| < Real.pi / 2 ∧
    |sub24Prot_chordToAngle q 1| < Real.pi / 2 ∧
    ‖rotAngle2D (sub24Prot_chordToAngle q 0) torusBaseE0 - torusBaseE0‖ ^ 2 +
      ‖rotAngle2D (sub24Prot_chordToAngle q 1) torusBaseE0 - torusBaseE0‖ ^ 2 = ‖q‖ ^ 2 ∧
    ‖q‖ ≤ ‖sub24Prot_chordToAngle q‖ := by
  have hq0 : |q 0| < 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 0).trans_lt hq
  have hq1 : |q 1| < 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 1).trans_lt hq
  have hq02 : |q 0| ≤ 2 := by linarith
  have hq12 : |q 1| ≤ 2 := by linarith
  have harcsin_lt : ∀ t : ℝ, |t| < 1 → |2 * Real.arcsin (t / 2)| < Real.pi / 2 := fun t ht => by
    have hle : |t / 2| < 1 / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    have hlt1 : |t / 2| < Real.sin (Real.pi / 4) := by
      rw [Real.sin_pi_div_four]
      have hs : (1 / 2 : ℝ) < Real.sqrt 2 / 2 := by
        have h1 : (1 : ℝ) < Real.sqrt 2 := by
          rw [Real.lt_sqrt (by norm_num)]; norm_num
        linarith
      linarith
    have h1 : -(Real.pi / 4) < Real.arcsin (t / 2) := by
      have h' : Real.sin (-(Real.pi / 4)) < t / 2 := by
        rw [Real.sin_neg]; linarith [(abs_lt.mp hlt1).1]
      have hmono := Real.strictMonoOn_arcsin
      have hmem1 : Real.sin (-(Real.pi / 4)) ∈ Set.Icc (-1 : ℝ) 1 := Real.sin_mem_Icc _
      have hmem2 : t / 2 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [(abs_lt.mp hle).1], by linarith [(abs_lt.mp hle).2]⟩
      have hres := hmono hmem1 hmem2 h'
      rwa [Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at hres
    have h2 : Real.arcsin (t / 2) < Real.pi / 4 := by
      have h' : t / 2 < Real.sin (Real.pi / 4) := (abs_lt.mp hlt1).2
      have hmono := Real.strictMonoOn_arcsin
      have hmem1 : t / 2 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [(abs_lt.mp hle).1], by linarith [(abs_lt.mp hle).2]⟩
      have hmem2 : Real.sin (Real.pi / 4) ∈ Set.Icc (-1 : ℝ) 1 := Real.sin_mem_Icc _
      have hres := hmono hmem1 hmem2 h'
      rwa [Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at hres
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hab := abs_lt.mpr ⟨h1, h2⟩; linarith
  have hle_abs : ∀ t : ℝ, |t| ≤ 2 → |t| ≤ |2 * Real.arcsin (t / 2)| := fun t ht => by
    have ht' := abs_le.mp ht
    have hsin : Real.sin (Real.arcsin (t / 2)) = t / 2 := Real.sin_arcsin (by linarith) (by linarith)
    have hbd := Real.abs_sin_le_abs (x := Real.arcsin (t / 2))
    rw [hsin, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hbd
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [sub24Prot_chordToAngle] using harcsin_lt (q 0) hq0
  · simpa [sub24Prot_chordToAngle] using harcsin_lt (q 1) hq1
  · simp only [sub24Prot_chordToAngle, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [sub24Prot_04C_rot_two_arcsin_eq_chordS1 hq02, sub24Prot_04C_rot_two_arcsin_eq_chordS1 hq12,
      norm_sq_chordS1_sub_e0 hq02, norm_sq_chordS1_sub_e0 hq12, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  · have h0 := hle_abs (q 0) hq02
    have h1 := hle_abs (q 1) hq12
    have hsq1 : ‖q‖ ^ 2 = (q 0) ^ 2 + (q 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    have hsq2 : ‖sub24Prot_chordToAngle q‖ ^ 2 =
        (2 * Real.arcsin (q 0 / 2)) ^ 2 + (2 * Real.arcsin (q 1 / 2)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [sub24Prot_chordToAngle, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs, sq_abs]
    have h0sq : (q 0) ^ 2 ≤ (2 * Real.arcsin (q 0 / 2)) ^ 2 := by
      rw [← sq_abs (q 0), ← sq_abs (2 * Real.arcsin (q 0 / 2))]
      nlinarith [abs_nonneg (q 0), abs_nonneg (2 * Real.arcsin (q 0 / 2))]
    have h1sq : (q 1) ^ 2 ≤ (2 * Real.arcsin (q 1 / 2)) ^ 2 := by
      rw [← sq_abs (q 1), ← sq_abs (2 * Real.arcsin (q 1 / 2))]
      nlinarith [abs_nonneg (q 1), abs_nonneg (2 * Real.arcsin (q 1 / 2))]
    nlinarith [hsq1, hsq2, h0sq, h1sq, norm_nonneg q, norm_nonneg (sub24Prot_chordToAngle q)]

/-- **Jordan Puncture Clearance (`sub24Prot_04C_jordan_outside_puncture`)**:
Any angle pair `a ∈ [-π, π]²` with `1/2 ≤ ‖a‖` automatically lies strictly outside the
Stage-1 puncture boundary `‖θ - e₀‖² + ‖φ - e₀‖² = 1/16` (since `4/π² · (1/2)² = 1/π² > 1/16`). -/
theorem sub24Prot_04C_jordan_outside_puncture {a : Euc 2}
    (ha0 : |a 0| ≤ Real.pi) (ha1 : |a 1| ≤ Real.pi) (hnorm : (1 / 2 : ℝ) ≤ ‖a‖) :
    (1 / 16 : ℝ) < ‖rotAngle2D (a 0) torusBaseE0 - torusBaseE0‖ ^ 2 +
      ‖rotAngle2D (a 1) torusBaseE0 - torusBaseE0‖ ^ 2 := by
  have hchord : ∀ t : ℝ, |t| ≤ Real.pi →
      (4 / Real.pi ^ 2) * t ^ 2 ≤ ‖rotAngle2D t torusBaseE0 - torusBaseE0‖ ^ 2 := fun t ht => by
    have hsq : ‖rotAngle2D t torusBaseE0 - torusBaseE0‖ ^ 2 = 4 * Real.sin (t / 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, rotAngle2D, torusBaseE0, WithLp.ofLp_toLp,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, sub_zero, add_zero,
        Real.norm_eq_abs, sq_abs]
      have h1 : Real.cos t = Real.cos (t / 2) ^ 2 - Real.sin (t / 2) ^ 2 := by
        have h := Real.cos_two_mul' (t / 2); rwa [show 2 * (t / 2) = t by ring] at h
      have h2 : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
        have h := Real.sin_two_mul (t / 2); rwa [show 2 * (t / 2) = t by ring] at h
      have hcs := Real.sin_sq_add_cos_sq (t / 2)
      rw [h1, h2]; nlinarith
    rw [hsq]
    have hj : (2 / Real.pi) * (|t| / 2) ≤ |Real.sin (t / 2)| := by
      have h1 : Real.sin (|t| / 2) = |Real.sin (t / 2)| := by
        rcases le_total 0 t with hp | hn
        · rw [abs_of_nonneg hp, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
            (by linarith) (by linarith [(abs_le.mp ht).2]))]
        · have hle0 : Real.sin (t / 2) ≤ 0 := by
            have := Real.sin_nonneg_of_nonneg_of_le_pi (x := -(t / 2)) (by linarith)
              (by linarith [(abs_le.mp ht).1])
            rw [Real.sin_neg] at this; linarith
          rw [abs_of_nonpos hn, neg_div, Real.sin_neg, abs_of_nonpos hle0]
      rw [← h1]
      exact Real.mul_le_sin (by positivity) (by linarith)
    have hj2 : ((2 / Real.pi) * (|t| / 2)) ^ 2 ≤ Real.sin (t / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (t / 2))]
      have hnn : 0 ≤ (2 / Real.pi) * (|t| / 2) := by positivity
      nlinarith [hj, abs_nonneg (Real.sin (t / 2)), hnn]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hsimp : 4 * ((2 / Real.pi) * (|t| / 2)) ^ 2 = (4 / Real.pi ^ 2) * t ^ 2 := by
      field_simp [hpi]; rw [sq_abs]
    linarith [mul_le_mul_of_nonneg_left hj2 (by norm_num : (0 : ℝ) ≤ 4), hsimp]
  have h0 := hchord (a 0) ha0
  have h1 := hchord (a 1) ha1
  have hna : ‖a‖ ^ 2 = (a 0) ^ 2 + (a 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hpi2 : Real.pi ^ 2 < 16 := by nlinarith [Real.pi_pos]
  have h16 : (1 / 16 : ℝ) < 1 / Real.pi ^ 2 :=
    one_div_lt_one_div_of_lt (sq_pos_of_pos Real.pi_pos) hpi2
  have hna4 : (1 / 4 : ℝ) ≤ ‖a‖ ^ 2 := by nlinarith [hnorm, norm_nonneg a]
  have hmul : 1 / Real.pi ^ 2 ≤ (4 / Real.pi ^ 2) * ‖a‖ ^ 2 := by
    have hpos : 0 < 4 / Real.pi ^ 2 := by positivity
    have h4 : 1 / Real.pi ^ 2 = (4 / Real.pi ^ 2) * (1 / 4) := by ring
    rw [h4]; exact mul_le_mul_of_nonneg_left hna4 hpos.le
  have hsum : (4 / Real.pi ^ 2) * ‖a‖ ^ 2 =
      (4 / Real.pi ^ 2) * (a 0) ^ 2 + (4 / Real.pi ^ 2) * (a 1) ^ 2 := by rw [hna]; ring
  linarith

/-! ## Section 2: Anisotropic `#235` Exit-Rim Rescaler `Cdx25B2RegularAnnulus Euc4` -/

private lemma sub24Prot_04C_rot_inj_small {u : Euc 2} (hu : ‖u‖ = 1) {a b : ℝ}
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hEq : rotAngle2D a u = rotAngle2D b u) : a = b := by
  have hsub : rotAngle2D (a - b) u = u := by
    have h := congrArg (rotAngle2D (-b)) hEq
    have hcomp : ∀ s t : ℝ, rotAngle2D s (rotAngle2D t u) = rotAngle2D (s + t) u := fun s t => by
      ext i; fin_cases i <;> simp [rotAngle2D, Real.cos_add, Real.sin_add] <;> ring
    rw [hcomp, hcomp, neg_add_cancel] at h
    have h0 : rotAngle2D 0 u = u := by ext i; fin_cases i <;> simp [rotAngle2D]
    rw [h0, neg_add_eq_sub] at h; exact h
  have hcos : Real.cos (a - b) = 1 := by
    have h1 := congrArg (fun v : Euc 2 => ⟪u, v⟫) hsub
    have h2 : ⟪u, rotAngle2D (a - b) u⟫ = Real.cos (a - b) * ‖u‖ ^ 2 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.norm_sq_eq]
      simp [dotProduct, Fin.sum_univ_two, rotAngle2D, Real.norm_eq_abs, sq_abs]; ring
    rw [h2, real_inner_self_eq_norm_sq, hu, one_pow, mul_one] at h1; exact h1
  have hab : |a - b| < 2 * Real.pi := by
    have ha' := abs_le.mp ha; have hb' := abs_le.mp hb
    exact abs_lt.mpr ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  rw [Real.cos_eq_one_iff] at hcos
  rcases hcos with ⟨k, hk⟩
  have hkl : |(k : ℝ)| < 1 := by
    rw [← hk, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hab
    nlinarith [Real.pi_pos]
  have hk0 : k = 0 := by have h1 := abs_lt.mp (by exact_mod_cast hkl : |k| < 1); omega
  subst hk0; linarith [show a - b = 0 by simpa using hk.symm]

/-- **Anisotropic `#235` Exit-Rim Rescaler (`sub24Prot_04C_anisotropic_exitRim_scale_annulus`)**:
Smoothly rescales any `#235` / `ChildALead_08` exit rim `(q₁, δ₁)` at `s₂_in` onto any target
width pair `(q₂, δ₂)` at `s₂_out` (`s₂_in ≠ s₂_out`, `|s₂_in|, |s₂_out| ≤ 3/4`) as a literal
`Cdx25B2RegularAnnulus Euc4` inside `torusThickOpenDom \ modelPuncturedTorus4D` for BOTH
A-partner (`isB = false`) and B-partner (`isB = true`)! -/
theorem sub24Prot_04C_anisotropic_exitRim_scale_annulus
    (isB : Bool) {R_v q₁ q₂ δ₁ δ₂ s₂_in s₂_out : ℝ} (θ_p : BoundaryS1)
    (hRv_lo : 1 < R_v) (hRv_hi : R_v < 9 / 8)
    (hq1 : 0 < q₁) (hq2 : 0 < q₂) (hq_le : max q₁ q₂ ≤ 1 / 16)
    (hδ1 : 0 < δ₁) (hδ2 : 0 < δ₂) (hδ_le : max δ₁ δ₂ ≤ (R_v - 1) / 4)
    (hs_ne : s₂_in ≠ s₂_out) (hs_in : |s₂_in| ≤ 3 / 4) (hs_out : |s₂_out| ≤ 3 / 4) :
    ∃ A : Cdx25B2RegularAnnulus Euc4,
      (∀ q : attachingRegion,
        A.F (handleToEuc4 q.1) =
          if isB then
            torusThickMap (rotAngle2D s₂_in torusAntiE0) (rotAngle2D (q₁ * q.1.2.1 0) θ_p.1)
              ((R_v + δ₁ * q.1.2.1 1) • q.1.1.1)
          else
            torusThickMap (rotAngle2D (q₁ * q.1.2.1 0) θ_p.1) (rotAngle2D s₂_in torusAntiE0)
              ((R_v + δ₁ * q.1.2.1 1) • q.1.1.1)) ∧
      (∀ q : attachingRegion,
        A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          if isB then
            torusThickMap (rotAngle2D s₂_out torusAntiE0) (rotAngle2D (q₂ * q.1.2.1 0) θ_p.1)
              ((R_v + δ₂ * q.1.2.1 1) • q.1.1.1)
          else
            torusThickMap (rotAngle2D (q₂ * q.1.2.1 0) θ_p.1) (rotAngle2D s₂_out torusAntiE0)
              ((R_v + δ₂ * q.1.2.1 1) • q.1.1.1)) ∧
      Disjoint (A.F '' cdx25B_annulus) modelPuncturedTorus4D ∧
      (∀ z ∈ cdx25B_annulus,
        A.F z ∈ torusThickOpenDom ∧
        R_v - max δ₁ δ₂ ≤ ‖torusThickInvV (A.F z)‖ ∧
        ‖torusThickInvV (A.F z)‖ ≤ R_v + max δ₁ δ₂) := by
  have hθ1 : ‖θ_p.1‖ = 1 := mem_sphere_zero_iff_norm.mp θ_p.2
  have hanti1 : ‖torusAntiE0‖ = 1 := by
    have hsq : ‖torusAntiE0‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [torusAntiE0]
    nlinarith only [hsq, norm_nonneg torusAntiE0]
  have hs_diff : 0 < |s₂_out - s₂_in| := abs_pos.mpr (sub_ne_zero.mpr hs_ne.symm)
  let δ_u : ℝ := min (1 / 16) (1 / (32 * |s₂_out - s₂_in|))
  have hδu0 : 0 < δ_u := lt_min (by norm_num) (by positivity)
  have hδu16 : δ_u ≤ 1 / 16 := min_le_left _ _
  let U : Set Euc4 :=
    {z : Euc4 | 1 - δ_u < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 3 / 2 + δ_u ∧
      ‖(euc4ToEuc2Prod z).2‖ < 2}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
      ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  have hU_sub : cdx25B_annulus ⊆ U := fun z hz =>
    ⟨by linarith [hz.1, hδu0], by linarith [hz.2.1, hδu0], by linarith [hz.2.2]⟩
  let s2Fn : ℝ → ℝ := fun r => s₂_in + 2 * (r - 1) * (s₂_out - s₂_in)
  let qFn : ℝ → ℝ := fun r => q₁ + (q₂ - q₁) * Real.smoothTransition (2 * (r - 1))
  let δFn : ℝ → ℝ := fun r => δ₁ + (δ₂ - δ₁) * Real.smoothTransition (2 * (r - 1))
  have hqFn_pos : ∀ r, 0 < qFn r := fun r => by
    have h0 := Real.smoothTransition.nonneg (2 * (r - 1))
    have h1 := Real.smoothTransition.le_one (2 * (r - 1))
    dsimp only [qFn]; rcases le_total q₁ q₂ with h | h <;> nlinarith
  have hqFn_le : ∀ r, qFn r ≤ max q₁ q₂ := fun r => by
    have h0 := Real.smoothTransition.nonneg (2 * (r - 1))
    have h1 := Real.smoothTransition.le_one (2 * (r - 1))
    dsimp only [qFn]; rcases le_total q₁ q₂ with h | h
    · rw [max_eq_right h]; nlinarith
    · rw [max_eq_left h]; nlinarith
  have hδFn_pos : ∀ r, 0 < δFn r := fun r => by
    have h0 := Real.smoothTransition.nonneg (2 * (r - 1))
    have h1 := Real.smoothTransition.le_one (2 * (r - 1))
    dsimp only [δFn]; rcases le_total δ₁ δ₂ with h | h <;> nlinarith
  have hδFn_le : ∀ r, δFn r ≤ max δ₁ δ₂ := fun r => by
    have h0 := Real.smoothTransition.nonneg (2 * (r - 1))
    have h1 := Real.smoothTransition.le_one (2 * (r - 1))
    dsimp only [δFn]; rcases le_total δ₁ δ₂ with h | h
    · rw [max_eq_right h]; nlinarith
    · rw [max_eq_left h]; nlinarith
  have hs2Fn_cd : ContDiff ℝ ∞ s2Fn :=
    contDiff_const.add ((contDiff_const.mul (contDiff_id.sub contDiff_const)).mul contDiff_const)
  have hqFn_cd : ContDiff ℝ ∞ qFn :=
    contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      (contDiff_const.mul (contDiff_id.sub contDiff_const))))
  have hδFn_cd : ContDiff ℝ ∞ δFn :=
    contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      (contDiff_const.mul (contDiff_id.sub contDiff_const))))
  let F : Euc4 → Euc4 := fun z =>
    let r := ‖(euc4ToEuc2Prod z).1‖
    let u := r⁻¹ • (euc4ToEuc2Prod z).1
    let n := (euc4ToEuc2Prod z).2
    let θ_r := rotAngle2D (qFn r * n 0) θ_p.1
    let φ_r := rotAngle2D (s2Fn r) torusAntiE0
    let v_r := (R_v + δFn r * n 1) • u
    if isB then torusThickMap φ_r θ_r v_r else torusThickMap θ_r φ_r v_r
  -- Smoothness of `F` on `U` via `rotAngle2D` expansion:
  have hF_cd : ContDiffOn ℝ ∞ F U := fun z hz => by
    have hne : euc4FstCLM z ≠ 0 := norm_ne_zero_iff.mp (by change ‖(euc4ToEuc2Prod z).1‖ ≠ 0; linarith [hz.1, hδu16])
    have hr : ContDiffAt ℝ ∞ (fun x : Euc4 => ‖euc4FstCLM x‖) z := euc4FstCLM.contDiff.contDiffAt.norm ℝ hne
    have hu : ContDiffAt ℝ ∞ (fun x : Euc4 => ‖euc4FstCLM x‖⁻¹ • euc4FstCLM x) z :=
      (hr.inv (norm_ne_zero_iff.mpr hne)).smul euc4FstCLM.contDiff.contDiffAt
    have hn0 : ContDiffAt ℝ ∞ (fun x : Euc4 => (euc4SndCLM x) 0) z :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.comp z euc4SndCLM.contDiff.contDiffAt
    have hn1 : ContDiffAt ℝ ∞ (fun x : Euc4 => (euc4SndCLM x) 1) z :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp z euc4SndCLM.contDiff.contDiffAt
    have hrot_cd : ∀ {g : Euc4 → ℝ} (c : Euc 2), ContDiffAt ℝ ∞ g z →
        ContDiffAt ℝ ∞ (fun x => rotAngle2D (g x) c) z := fun {g} c hg => by
      have heq : (fun x => rotAngle2D (g x) c) =
          (EuclideanSpace.equiv (Fin 2) ℝ).symm ∘ fun x (i : Fin 2) =>
            match i with
            | ⟨0, _⟩ => Real.cos (g x) * c 0 - Real.sin (g x) * c 1
            | ⟨1, _⟩ => Real.sin (g x) * c 0 + Real.cos (g x) * c 1 := by
        funext x; ext i; fin_cases i <;> simp [rotAngle2D]
      rw [heq]
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp z (contDiffAt_pi.mpr fun i => ?_)
      fin_cases i
      · exact ((Real.contDiff_cos.contDiffAt.comp z hg).mul contDiffAt_const).sub
          ((Real.contDiff_sin.contDiffAt.comp z hg).mul contDiffAt_const)
      · exact ((Real.contDiff_sin.contDiffAt.comp z hg).mul contDiffAt_const).add
          ((Real.contDiff_cos.contDiffAt.comp z hg).mul contDiffAt_const)
    have hθ_cd : ContDiffAt ℝ ∞ (fun x => rotAngle2D (qFn ‖euc4FstCLM x‖ * (euc4SndCLM x) 0) θ_p.1) z :=
      hrot_cd θ_p.1 ((hqFn_cd.contDiffAt.comp z hr).mul hn0)
    have hφ_cd : ContDiffAt ℝ ∞ (fun x => rotAngle2D (s2Fn ‖euc4FstCLM x‖) torusAntiE0) z :=
      hrot_cd torusAntiE0 (hs2Fn_cd.contDiffAt.comp z hr)
    have hv_cd : ContDiffAt ℝ ∞ (fun x => (R_v + δFn ‖euc4FstCLM x‖ * (euc4SndCLM x) 1) •
        (‖euc4FstCLM x‖⁻¹ • euc4FstCLM x)) z :=
      (contDiffAt_const.add ((hδFn_cd.contDiffAt.comp z hr).mul hn1)).smul hu
    have hthick : ∀ {A B V : Euc4 → Euc 2}, ContDiffAt ℝ ∞ A z → ContDiffAt ℝ ∞ B z → ContDiffAt ℝ ∞ V z →
        ContDiffAt ℝ ∞ (fun x => torusThickMap (A x) (B x) (V x)) z := fun {A B V} hA hB hV => by
      have hV0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.comp z hV
      have hV1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp z hV
      exact euc2ProdToEuc4CLM.contDiff.contDiffAt.comp z
        (((contDiffAt_const.add (contDiffAt_const.mul hV0)).smul hA).prodMk
          ((contDiffAt_const.add (contDiffAt_const.mul hV1)).smul hB))
    cases isB
    · exact (hthick hθ_cd hφ_cd hv_cd).contDiffWithinAt
    · exact (hthick hφ_cd hθ_cd hv_cd).contDiffWithinAt
  -- Bijectivity of `fderiv F z` on `U` via `torusThickInv` + block-triangular linearization:
  have hU_v_lt2 : ∀ z ∈ U,
      |((R_v + δFn ‖(euc4ToEuc2Prod z).1‖ * (euc4ToEuc2Prod z).2 1) •
        (‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1)) 0| < 2 ∧
      |((R_v + δFn ‖(euc4ToEuc2Prod z).1‖ * (euc4ToEuc2Prod z).2 1) •
        (‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1)) 1| < 2 ∧
      0 < R_v + δFn ‖(euc4ToEuc2Prod z).1‖ * (euc4ToEuc2Prod z).2 1 := fun z hz => by
    have hr0 : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1, hδu16]
    have hn1 : |(euc4ToEuc2Prod z).2 1| < 2 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod z).2 1).trans_lt hz.2.2
    have hδp := hδFn_pos ‖(euc4ToEuc2Prod z).1‖
    have hδb := (hδFn_le ‖(euc4ToEuc2Prod z).1‖).trans hδ_le
    have hpos : 0 < R_v + δFn ‖(euc4ToEuc2Prod z).1‖ * (euc4ToEuc2Prod z).2 1 := by
      have := (abs_lt.mp hn1).1; nlinarith
    have hlt2 : R_v + δFn ‖(euc4ToEuc2Prod z).1‖ * (euc4ToEuc2Prod z).2 1 < 2 := by
      have := (abs_lt.mp hn1).2; nlinarith
    have hun : ‖‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr0.le), inv_mul_cancel₀ hr0.ne']
    set v_r : Euc 2 := (R_v + δFn ‖(euc4ToEuc2Prod z).1‖ * (euc4ToEuc2Prod z).2 1) •
        (‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1)
    have hvn : ‖v_r‖ < 2 := by
      dsimp only [v_r]
      rw [norm_smul, Real.norm_of_nonneg hpos.le, hun, mul_one]; exact hlt2
    exact ⟨(Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_r (0 : Fin 2)).trans_lt hvn,
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_r (1 : Fin 2)).trans_lt hvn, hpos⟩
  have hF_bij : ∀ z ∈ U, Function.Bijective (fderiv ℝ F z) := fun z hz => by
    have hinj : Function.Injective (fderiv ℝ F z) := by
      rw [injective_iff_map_eq_zero]; intro dw hdw
      have hfdF := (hF_cd.contDiffAt (hU_open.mem_nhds hz)).differentiableAt (by simp) |>.hasFDerivAt
      have hline : HasDerivAt (fun t : ℝ => z + t • dw) dw (0 : ℝ) :=
        (((hasDerivAt_id (0 : ℝ)).smul_const dw).const_add z).congr_deriv (one_smul ℝ dw)
      have hfdF0 : HasFDerivAt F (fderiv ℝ F z) (z + (0 : ℝ) • dw) := by
        simpa only [zero_smul, add_zero] using hfdF
      have hγ : HasDerivAt (fun t : ℝ => F (z + t • dw)) 0 (0 : ℝ) := by
        have h1 := hfdF0.comp_hasDerivAt (0 : ℝ) hline
        rwa [show (fderiv ℝ F z) dw = 0 from hdw] at h1
      -- Compose with `torusThickInv` at `F z ∈ torusThickOpenDom`:
      obtain ⟨hv0, hv1, hρpos⟩ := hU_v_lt2 z hz
      have hinv_z := torusThickInv_leftInverse_open
        (θ := if isB then rotAngle2D (s2Fn ‖(euc4ToEuc2Prod z).1‖) torusAntiE0
          else rotAngle2D (qFn ‖(euc4ToEuc2Prod z).1‖ * (euc4ToEuc2Prod z).2 0) θ_p.1)
        (φ := if isB then rotAngle2D (qFn ‖(euc4ToEuc2Prod z).1‖ * (euc4ToEuc2Prod z).2 0) θ_p.1
          else rotAngle2D (s2Fn ‖(euc4ToEuc2Prod z).1‖) torusAntiE0)
        (by cases isB <;> simp [norm_rotAngle2D, hanti1, hθ1])
        (by cases isB <;> simp [norm_rotAngle2D, hanti1, hθ1]) hv0 hv1
      have hFz_dom : F z ∈ torusThickOpenDom := by
        have hdom := hinv_z.2.2.2
        cases isB <;> simpa [F] using hdom
      let torusThickInv : Euc4 → Euc 2 × Euc 2 × Euc 2 :=
        fun x => (torusThickInvTheta x, torusThickInvPhi x, torusThickInvV x)
      have hTinv_d : DifferentiableAt ℝ torusThickInv (F z) :=
        (contDiffOn_torusThickInv.contDiffAt (isOpen_torusThickOpenDom.mem_nhds hFz_dom)).differentiableAt (by simp)
      have hTinv_d0 : HasFDerivAt torusThickInv (fderiv ℝ torusThickInv (F z)) (F (z + (0 : ℝ) • dw)) := by
        simpa only [zero_smul, add_zero] using hTinv_d.hasFDerivAt
      have hγ_inv : HasDerivAt (fun t : ℝ => torusThickInv (F (z + t • dw))) 0 (0 : ℝ) :=
        (hTinv_d0.comp_hasDerivAt (0 : ℝ) hγ).congr_deriv (map_zero _)
      have hev_U : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), z + t • dw ∈ U :=
        hline.continuousAt.eventually (hU_open.mem_nhds (by simpa only [zero_smul, add_zero] using hz))
      have hγ_eq : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
          torusThickInv (F (z + t • dw)) =
            let r := ‖(euc4ToEuc2Prod (z + t • dw)).1‖
            let u := r⁻¹ • (euc4ToEuc2Prod (z + t • dw)).1
            let n := (euc4ToEuc2Prod (z + t • dw)).2
            let θ_r := rotAngle2D (qFn r * n 0) θ_p.1
            let φ_r := rotAngle2D (s2Fn r) torusAntiE0
            let v_r := (R_v + δFn r * n 1) • u
            if isB then (φ_r, θ_r, v_r) else (θ_r, φ_r, v_r) := by
        filter_upwards [hev_U] with t ht
        obtain ⟨ht0, ht1, _⟩ := hU_v_lt2 (z + t • dw) ht
        have hi := torusThickInv_leftInverse_open
          (θ := if isB then rotAngle2D (s2Fn ‖(euc4ToEuc2Prod (z + t • dw)).1‖) torusAntiE0
            else rotAngle2D (qFn ‖(euc4ToEuc2Prod (z + t • dw)).1‖ * (euc4ToEuc2Prod (z + t • dw)).2 0) θ_p.1)
          (φ := if isB then rotAngle2D (qFn ‖(euc4ToEuc2Prod (z + t • dw)).1‖ * (euc4ToEuc2Prod (z + t • dw)).2 0) θ_p.1
            else rotAngle2D (s2Fn ‖(euc4ToEuc2Prod (z + t • dw)).1‖) torusAntiE0)
          (by cases isB <;> simp [norm_rotAngle2D, hanti1, hθ1])
          (by cases isB <;> simp [norm_rotAngle2D, hanti1, hθ1]) ht0 ht1
        cases isB <;> simpa [F] using Prod.ext hi.1 (Prod.ext hi.2.1 hi.2.2.1)
      -- Extract zero derivatives of `φ_r`, `θ_r`, `v_r` at `t = 0`:
      set u0 := (euc4ToEuc2Prod z).1
      set du := (euc4ToEuc2Prod dw).1
      set n0 := (euc4ToEuc2Prod z).2
      set dn := (euc4ToEuc2Prod dw).2
      have hr0 : 0 < ‖u0‖ := by linarith [hz.1, hδu16]
      have hu0_ne : u0 ≠ 0 := norm_ne_zero_iff.mp hr0.ne'
      have hu_line : HasDerivAt (fun t : ℝ => u0 + t • du) du (0 : ℝ) :=
        (((hasDerivAt_id (0 : ℝ)).smul_const du).const_add u0).congr_deriv (one_smul _ _)
      have hnorm_d : HasDerivAt (fun t : ℝ => ‖u0 + t • du‖) (‖u0‖⁻¹ * ⟪u0, du⟫) (0 : ℝ) := by
        have hsq : HasFDerivAt (fun y : Euc 2 => ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ u0) u0 := by
          convert (hasFDerivAt_id u0).inner ℝ (hasFDerivAt_id u0) using 1
          · funext y; exact (real_inner_self_eq_norm_sq y).symm
          · ext w; simp [fderivInnerCLM_apply, real_inner_comm]; ring
        have hsqrt := (Real.hasDerivAt_sqrt (sq_pos_of_pos hr0).ne').comp_hasFDerivAt u0 hsq
        have heq : (Real.sqrt ∘ fun y : Euc 2 => ‖y‖ ^ 2) = fun y : Euc 2 => ‖y‖ :=
          funext fun y => Real.sqrt_sq (norm_nonneg y)
        rw [heq, Real.sqrt_sq hr0.le] at hsqrt
        have hfd0 : HasFDerivAt (fun y : Euc 2 => ‖y‖)
            ((1 / (2 * ‖u0‖)) • ((2 : ℝ) • innerSL ℝ u0)) (u0 + (0 : ℝ) • du) := by
          simpa only [zero_smul, add_zero] using hsqrt
        exact (hfd0.comp_hasDerivAt (0 : ℝ) hu_line).congr_deriv (by
          simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
          field_simp [hr0.ne'])
      -- Helper: if `HasDerivAt (fun t => rotAngle2D (g t) c) 0 0` with `‖c‖ = 1` and `HasDerivAt g dg 0`, then `dg = 0`:
      have hrot_zero : ∀ {g : ℝ → ℝ} {dg : ℝ} {c : Euc 2}, ‖c‖ = 1 →
          HasDerivAt g dg (0 : ℝ) → HasDerivAt (fun t => rotAngle2D (g t) c) 0 (0 : ℝ) → dg = 0 := by
        intro g dg c hc hg hrot
        have h0 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hrot).congr_deriv (map_zero _)
        have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hrot).congr_deriv (map_zero _)
        have hcos := ((Real.hasDerivAt_cos (g 0)).comp (0 : ℝ) hg).mul_const (c 0)
        have hsin := ((Real.hasDerivAt_sin (g 0)).comp (0 : ℝ) hg).mul_const (c 1)
        have hcos' := ((Real.hasDerivAt_cos (g 0)).comp (0 : ℝ) hg).mul_const (c 1)
        have hsin' := ((Real.hasDerivAt_sin (g 0)).comp (0 : ℝ) hg).mul_const (c 0)
        have heq0 : (-Real.sin (g 0) * dg * c 0 - Real.cos (g 0) * dg * c 1) = 0 :=
          (hcos.sub hsin).unique h0
        have heq1 : (Real.cos (g 0) * dg * c 0 + -Real.sin (g 0) * dg * c 1) = 0 :=
          (hsin'.add hcos').unique h1
        have hsq_c : (c 0) ^ 2 + (c 1) ^ 2 = 1 := by
          have := EuclideanSpace.norm_sq_eq c; rw [hc, Fin.sum_univ_two] at this
          simpa [Real.norm_eq_abs, sq_abs] using this.symm
        have hsq_sc := Real.sin_sq_add_cos_sq (g 0)
        have hdg2 : dg ^ 2 = 0 := by
          have hsum : (-Real.sin (g 0) * dg * c 0 - Real.cos (g 0) * dg * c 1) ^ 2 +
              (Real.cos (g 0) * dg * c 0 + -Real.sin (g 0) * dg * c 1) ^ 2 = 0 := by rw [heq0, heq1]; ring
          have hfac : (-Real.sin (g 0) * dg * c 0 - Real.cos (g 0) * dg * c 1) ^ 2 +
              (Real.cos (g 0) * dg * c 0 + -Real.sin (g 0) * dg * c 1) ^ 2 =
              dg ^ 2 * ((Real.sin (g 0) ^ 2 + Real.cos (g 0) ^ 2) * (c 0 ^ 2 + c 1 ^ 2)) := by ring
          rw [hfac, hsq_sc, hsq_c, mul_one, mul_one] at hsum; exact hsum
        exact sq_eq_zero_iff.mp hdg2
      -- Step A: `φ_r` derivative = 0 ⇒ `⟪u0, du⟫ = 0`:
      have hφ_zero : HasDerivAt (fun t => rotAngle2D (s2Fn ‖u0 + t • du‖) torusAntiE0) 0 (0 : ℝ) := by
        cases isB
        · have h := (((ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)).comp
              (ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2 × Euc 2))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ_inv).congr_deriv (map_zero _)
          exact h.congr_of_eventuallyEq (by
            filter_upwards [hγ_eq] with t ht
            change _ = (torusThickInv (F (z + t • dw))).2.1
            rw [ht]; simp only [Bool.false_eq_true, ↓reduceIte]
            congr 1; congr 1; congr 1
            change u0 + t • du = euc4FstCLM (z + t • dw); rw [map_add, map_smul]; rfl)
        · have h := ((ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2 × Euc 2)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ_inv).congr_deriv (map_zero _)
          exact h.congr_of_eventuallyEq (by
            filter_upwards [hγ_eq] with t ht
            change _ = (torusThickInv (F (z + t • dw))).1
            rw [ht]; simp only [↓reduceIte]
            congr 1; congr 1; congr 1
            change u0 + t • du = euc4FstCLM (z + t • dw); rw [map_add, map_smul]; rfl)
      have hs2_comp : HasDerivAt (fun t => s2Fn ‖u0 + t • du‖)
          (2 * (s₂_out - s₂_in) * (‖u0‖⁻¹ * ⟪u0, du⟫)) (0 : ℝ) :=
        ((((hnorm_d.sub_const 1).const_mul 2).mul_const (s₂_out - s₂_in)).const_add s₂_in).congr_deriv (by ring)
      have h_rad_zero : ‖u0‖⁻¹ * ⟪u0, du⟫ = 0 := by
        have h0 := hrot_zero hanti1 hs2_comp hφ_zero
        exact (mul_eq_zero.mp h0).resolve_left (by
          intro h; apply hs_ne; linarith)
      have hnorm_zero : HasDerivAt (fun t : ℝ => ‖u0 + t • du‖) 0 (0 : ℝ) := by
        rwa [h_rad_zero] at hnorm_d
      -- Step B: `θ_r` derivative = 0 ⇒ `dn 0 = 0`:
      have hθ_zero : HasDerivAt (fun t => rotAngle2D (qFn ‖u0 + t • du‖ * (n0 0 + t * dn 0)) θ_p.1) 0 (0 : ℝ) := by
        cases isB
        · have h := ((ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2 × Euc 2)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ_inv).congr_deriv (map_zero _)
          exact h.congr_of_eventuallyEq (by
            filter_upwards [hγ_eq] with t ht
            change _ = (torusThickInv (F (z + t • dw))).1
            rw [ht]; simp only [Bool.false_eq_true, ↓reduceIte]
            have h1 : (euc4ToEuc2Prod (z + t • dw)).1 = u0 + t • du := by
              change euc4FstCLM (z + t • dw) = _; rw [map_add, map_smul]; rfl
            have h2 : (euc4ToEuc2Prod (z + t • dw)).2 0 = n0 0 + t * dn 0 := by
              have : (euc4ToEuc2Prod (z + t • dw)).2 = n0 + t • dn := by
                change euc4SndCLM (z + t • dw) = _; rw [map_add, map_smul]; rfl
              rw [this]; simp
            rw [h1, h2])
        · have h := (((ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)).comp
              (ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2 × Euc 2))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ_inv).congr_deriv (map_zero _)
          exact h.congr_of_eventuallyEq (by
            filter_upwards [hγ_eq] with t ht
            change _ = (torusThickInv (F (z + t • dw))).2.1
            rw [ht]; simp only [↓reduceIte]
            have h1 : (euc4ToEuc2Prod (z + t • dw)).1 = u0 + t • du := by
              change euc4FstCLM (z + t • dw) = _; rw [map_add, map_smul]; rfl
            have h2 : (euc4ToEuc2Prod (z + t • dw)).2 0 = n0 0 + t * dn 0 := by
              have : (euc4ToEuc2Prod (z + t • dw)).2 = n0 + t • dn := by
                change euc4SndCLM (z + t • dw) = _; rw [map_add, map_smul]; rfl
              rw [this]; simp
            rw [h1, h2])
      have hq_comp : HasDerivAt (fun t => qFn ‖u0 + t • du‖) 0 (0 : ℝ) := by
        have h0 : HasDerivAt qFn (deriv qFn ‖u0‖) ‖u0 + (0 : ℝ) • du‖ := by
          simpa using (hqFn_cd.differentiable (by simp) ‖u0‖).hasDerivAt
        exact (h0.comp (0 : ℝ) hnorm_zero).congr_deriv (mul_zero _)
      have hn0_d : HasDerivAt (fun t : ℝ => n0 0 + t * dn 0) (dn 0) (0 : ℝ) :=
        (((hasDerivAt_id (0 : ℝ)).mul_const (dn 0)).const_add (n0 0)).congr_deriv (one_mul _)
      have hqn0_d : HasDerivAt (fun t => qFn ‖u0 + t • du‖ * (n0 0 + t * dn 0)) (qFn ‖u0‖ * dn 0) (0 : ℝ) := by
        exact (hq_comp.mul hn0_d).congr_deriv (by simp)
      have hdn0 : dn 0 = 0 := (mul_eq_zero.mp (hrot_zero hθ1 hqn0_d hθ_zero)).resolve_left (hqFn_pos _).ne'
      -- Step C: `v_r` derivative = 0 ⇒ `dn 1 = 0` and `du = 0`:
      have hv_zero : HasDerivAt (fun t => (R_v + δFn ‖u0 + t • du‖ * (n0 1 + t * dn 1)) •
          (‖u0 + t • du‖⁻¹ • (u0 + t • du))) 0 (0 : ℝ) := by
        have h := (((ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)).comp
            (ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2 × Euc 2))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ_inv).congr_deriv (map_zero _)
        exact h.congr_of_eventuallyEq (by
          filter_upwards [hγ_eq] with t ht
          change _ = (torusThickInv (F (z + t • dw))).2.2
          rw [ht]
          have h1 : (euc4ToEuc2Prod (z + t • dw)).1 = u0 + t • du := by
            change euc4FstCLM (z + t • dw) = _; rw [map_add, map_smul]; rfl
          have h2 : (euc4ToEuc2Prod (z + t • dw)).2 1 = n0 1 + t * dn 1 := by
            have : (euc4ToEuc2Prod (z + t • dw)).2 = n0 + t • dn := by
              change euc4SndCLM (z + t • dw) = _; rw [map_add, map_smul]; rfl
            rw [this]; simp
          cases isB <;> simp [h1, h2])
      have hδ_comp : HasDerivAt (fun t => δFn ‖u0 + t • du‖) 0 (0 : ℝ) := by
        have h0 : HasDerivAt δFn (deriv δFn ‖u0‖) ‖u0 + (0 : ℝ) • du‖ := by
          simpa using (hδFn_cd.differentiable (by simp) ‖u0‖).hasDerivAt
        exact (h0.comp (0 : ℝ) hnorm_zero).congr_deriv (mul_zero _)
      have hn1_d : HasDerivAt (fun t : ℝ => n0 1 + t * dn 1) (dn 1) (0 : ℝ) :=
        (((hasDerivAt_id (0 : ℝ)).mul_const (dn 1)).const_add (n0 1)).congr_deriv (one_mul _)
      have hρ_d : HasDerivAt (fun t => R_v + δFn ‖u0 + t • du‖ * (n0 1 + t * dn 1))
          (δFn ‖u0‖ * dn 1) (0 : ℝ) := by
        exact ((hδ_comp.mul hn1_d).const_add R_v).congr_deriv (by simp)
      have hu_unit_d : HasDerivAt (fun t => ‖u0 + t • du‖⁻¹ • (u0 + t • du))
          (‖u0‖⁻¹ • du) (0 : ℝ) := by
        have hinv_d : HasDerivAt (fun t => ‖u0 + t • du‖⁻¹) 0 (0 : ℝ) := by
          have h0 : HasDerivAt Inv.inv (-(‖u0‖ ^ 2)⁻¹) ‖u0 + (0 : ℝ) • du‖ := by
            simpa using hasDerivAt_inv hr0.ne'
          exact (h0.comp (0 : ℝ) hnorm_zero).congr_deriv (mul_zero _)
        exact (hinv_d.smul hu_line).congr_deriv (by simp)
      have hv_d := hρ_d.smul hu_unit_d
      have hv_eq0 : (δFn ‖u0‖ * dn 1) • (‖u0‖⁻¹ • u0) +
          (R_v + δFn ‖u0‖ * n0 1) • (‖u0‖⁻¹ • du) = 0 := by
        have h : (R_v + δFn ‖u0‖ * n0 1) • (‖u0‖⁻¹ • du) +
            (δFn ‖u0‖ * dn 1) • (‖u0‖⁻¹ • u0) = 0 := by
          simpa only [zero_smul, add_zero, zero_mul] using hv_d.unique hv_zero
        rwa [add_comm] at h
      have hinn_u : ⟪u0, du⟫ = 0 := (mul_eq_zero.mp h_rad_zero).resolve_left (inv_ne_zero hr0.ne')
      have hinn_eq : ⟪u0, (δFn ‖u0‖ * dn 1) • (‖u0‖⁻¹ • u0) +
          (R_v + δFn ‖u0‖ * n0 1) • (‖u0‖⁻¹ • du)⟫ = 0 := by rw [hv_eq0, inner_zero_right]
      rw [inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
        hinn_u, mul_zero, mul_zero, add_zero, real_inner_self_eq_norm_sq] at hinn_eq
      have hdn1 : dn 1 = 0 := by
        have h1 : δFn ‖u0‖ * dn 1 * ‖u0‖ = 0 := by
          have hsimp : δFn ‖u0‖ * dn 1 * (‖u0‖⁻¹ * ‖u0‖ ^ 2) = δFn ‖u0‖ * dn 1 * ‖u0‖ := by
            field_simp [hr0.ne']
          rwa [hsimp] at hinn_eq
        exact (mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hr0.ne')).resolve_left (hδFn_pos _).ne'
      rw [hdn1, mul_zero, zero_smul, zero_add] at hv_eq0
      have hdu : du = 0 :=
        (smul_eq_zero.mp ((smul_eq_zero.mp hv_eq0).resolve_left hρpos.ne')).resolve_left (inv_ne_zero hr0.ne')
      have hdn : dn = 0 := by ext i; fin_cases i <;> assumption
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod dw]
      have h0 : euc4ToEuc2Prod dw = (0, 0) := Prod.ext hdu hdn
      rw [h0]; ext i; fin_cases i <;> simp [euc2ProdToEuc4]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  -- Global injectivity & normal-radius bounds on `cdx25B_annulus`:
  have hAnn_inv : ∀ z ∈ cdx25B_annulus,
      F z ∈ torusThickOpenDom ∧
      torusThickInvV (F z) = (R_v + δFn ‖(euc4ToEuc2Prod z).1‖ * (euc4ToEuc2Prod z).2 1) •
        (‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1) ∧
      R_v - max δ₁ δ₂ ≤ ‖torusThickInvV (F z)‖ ∧
      ‖torusThickInvV (F z)‖ ≤ R_v + max δ₁ δ₂ ∧
      (torusThickInvTheta (F z), torusThickInvPhi (F z)) =
        if isB then
          (rotAngle2D (s2Fn ‖(euc4ToEuc2Prod z).1‖) torusAntiE0,
            rotAngle2D (qFn ‖(euc4ToEuc2Prod z).1‖ * (euc4ToEuc2Prod z).2 0) θ_p.1)
        else
          (rotAngle2D (qFn ‖(euc4ToEuc2Prod z).1‖ * (euc4ToEuc2Prod z).2 0) θ_p.1,
            rotAngle2D (s2Fn ‖(euc4ToEuc2Prod z).1‖) torusAntiE0) := fun z hz => by
    obtain ⟨hv0, hv1, hρpos⟩ := hU_v_lt2 z (hU_sub hz)
    have hinv := torusThickInv_leftInverse_open
      (θ := if isB then rotAngle2D (s2Fn ‖(euc4ToEuc2Prod z).1‖) torusAntiE0
        else rotAngle2D (qFn ‖(euc4ToEuc2Prod z).1‖ * (euc4ToEuc2Prod z).2 0) θ_p.1)
      (φ := if isB then rotAngle2D (qFn ‖(euc4ToEuc2Prod z).1‖ * (euc4ToEuc2Prod z).2 0) θ_p.1
        else rotAngle2D (s2Fn ‖(euc4ToEuc2Prod z).1‖) torusAntiE0)
      (by cases isB <;> simp [norm_rotAngle2D, hanti1, hθ1])
      (by cases isB <;> simp [norm_rotAngle2D, hanti1, hθ1]) hv0 hv1
    have hr0 : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1]
    have hun : ‖‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr0.le), inv_mul_cancel₀ hr0.ne']
    have hn1 : |(euc4ToEuc2Prod z).2 1| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod z).2 1).trans hz.2.2
    have hδp := hδFn_pos ‖(euc4ToEuc2Prod z).1‖
    have hδb := hδFn_le ‖(euc4ToEuc2Prod z).1‖
    have hvn : ‖(R_v + δFn ‖(euc4ToEuc2Prod z).1‖ * (euc4ToEuc2Prod z).2 1) •
        (‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1)‖ =
        R_v + δFn ‖(euc4ToEuc2Prod z).1‖ * (euc4ToEuc2Prod z).2 1 := by
      rw [norm_smul, Real.norm_of_nonneg hρpos.le, hun, mul_one]
    have hlo : R_v - max δ₁ δ₂ ≤ R_v + δFn ‖(euc4ToEuc2Prod z).1‖ * (euc4ToEuc2Prod z).2 1 := by
      have := (abs_le.mp hn1).1; nlinarith
    have hhi : R_v + δFn ‖(euc4ToEuc2Prod z).1‖ * (euc4ToEuc2Prod z).2 1 ≤ R_v + max δ₁ δ₂ := by
      have := (abs_le.mp hn1).2; nlinarith
    cases isB
    · dsimp only [F]
      simp only [Bool.false_eq_true, ↓reduceIte] at hinv ⊢
      refine ⟨hinv.2.2.2, hinv.2.2.1, ?_, ?_, Prod.ext hinv.1 hinv.2.1⟩
      · rw [hinv.2.2.1, hvn]; exact hlo
      · rw [hinv.2.2.1, hvn]; exact hhi
    · dsimp only [F]
      simp only [↓reduceIte] at hinv ⊢
      refine ⟨hinv.2.2.2, hinv.2.2.1, ?_, ?_, Prod.ext hinv.1 hinv.2.1⟩
      · rw [hinv.2.2.1, hvn]; exact hlo
      · rw [hinv.2.2.1, hvn]; exact hhi
  have hF_inj : Set.InjOn F cdx25B_annulus := fun z₁ hz₁ z₂ hz₂ hEq => by
    obtain ⟨_, hv1, _, _, htp1⟩ := hAnn_inv z₁ hz₁
    obtain ⟨_, hv2, _, _, htp2⟩ := hAnn_inv z₂ hz₂
    have hs2_bd : ∀ z ∈ cdx25B_annulus, |s2Fn ‖(euc4ToEuc2Prod z).1‖| ≤ 1 := fun z hz => by
      dsimp only [s2Fn]
      have h1 := abs_le.mp hs_in; have h2 := abs_le.mp hs_out
      exact abs_le.mpr ⟨by nlinarith [hz.1, hz.2.1], by nlinarith [hz.1, hz.2.1]⟩
    have hqn_bd : ∀ z ∈ cdx25B_annulus, |qFn ‖(euc4ToEuc2Prod z).1‖ * (euc4ToEuc2Prod z).2 0| ≤ 1 := fun z hz => by
      have h0 : |(euc4ToEuc2Prod z).2 0| ≤ 1 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod z).2 0).trans hz.2.2
      rw [abs_mul, abs_of_pos (hqFn_pos _)]
      nlinarith [hqFn_le ‖(euc4ToEuc2Prod z).1‖, hq_le, abs_nonneg ((euc4ToEuc2Prod z).2 0)]
    have hφ_eq : rotAngle2D (s2Fn ‖(euc4ToEuc2Prod z₁).1‖) torusAntiE0 =
        rotAngle2D (s2Fn ‖(euc4ToEuc2Prod z₂).1‖) torusAntiE0 := by
      rw [hEq] at htp1
      have h := htp1.symm.trans htp2
      cases isB
      · exact congrArg Prod.snd h
      · exact congrArg Prod.fst h
    have hs2_eq := sub24Prot_04C_rot_inj_small hanti1 (hs2_bd z₁ hz₁) (hs2_bd z₂ hz₂) hφ_eq
    have hr_eq : ‖(euc4ToEuc2Prod z₁).1‖ = ‖(euc4ToEuc2Prod z₂).1‖ := by
      dsimp only [s2Fn] at hs2_eq
      have h1 : 2 * (‖(euc4ToEuc2Prod z₁).1‖ - ‖(euc4ToEuc2Prod z₂).1‖) * (s₂_out - s₂_in) = 0 := by linarith
      have h2 := (mul_eq_zero.mp h1).resolve_right (sub_ne_zero.mpr hs_ne.symm)
      linarith
    have hθ_eq : rotAngle2D (qFn ‖(euc4ToEuc2Prod z₁).1‖ * (euc4ToEuc2Prod z₁).2 0) θ_p.1 =
        rotAngle2D (qFn ‖(euc4ToEuc2Prod z₂).1‖ * (euc4ToEuc2Prod z₂).2 0) θ_p.1 := by
      rw [hEq] at htp1
      have h := htp1.symm.trans htp2
      cases isB
      · exact congrArg Prod.fst h
      · exact congrArg Prod.snd h
    have hqn_eq := sub24Prot_04C_rot_inj_small hθ1 (hqn_bd z₁ hz₁) (hqn_bd z₂ hz₂) hθ_eq
    rw [← hr_eq] at hqn_eq
    have hn0_eq : (euc4ToEuc2Prod z₁).2 0 = (euc4ToEuc2Prod z₂).2 0 :=
      mul_left_cancel₀ (hqFn_pos _).ne' hqn_eq
    rw [hEq] at hv1
    have hveq := hv1.symm.trans hv2
    rw [← hr_eq] at hveq
    have hρ1 := (hU_v_lt2 z₁ (hU_sub hz₁)).2.2
    have hρ2 := (hU_v_lt2 z₂ (hU_sub hz₂)).2.2
    rw [← hr_eq] at hρ2
    have hr10 : 0 < ‖(euc4ToEuc2Prod z₁).1‖ := by linarith [hz₁.1]
    have hnorm_v := congrArg norm hveq
    have hu1n : ‖‖(euc4ToEuc2Prod z₁).1‖⁻¹ • (euc4ToEuc2Prod z₁).1‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr10.le), inv_mul_cancel₀ hr10.ne']
    have hu2n : ‖‖(euc4ToEuc2Prod z₁).1‖⁻¹ • (euc4ToEuc2Prod z₂).1‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr10.le), ← hr_eq, inv_mul_cancel₀ hr10.ne']
    rw [norm_smul, hu1n, mul_one, norm_smul, hu2n, mul_one,
      Real.norm_of_nonneg hρ1.le, Real.norm_of_nonneg hρ2.le] at hnorm_v
    have hn1_eq : (euc4ToEuc2Prod z₁).2 1 = (euc4ToEuc2Prod z₂).2 1 :=
      mul_left_cancel₀ (hδFn_pos _).ne' (by linarith)
    rw [hn1_eq] at hveq
    have hu_unit_eq := smul_right_injective (Euc 2) hρ2.ne' hveq
    have hu_eq : (euc4ToEuc2Prod z₁).1 = (euc4ToEuc2Prod z₂).1 :=
      smul_right_injective (Euc 2) (inv_ne_zero hr10.ne') hu_unit_eq
    have hn_eq : (euc4ToEuc2Prod z₁).2 = (euc4ToEuc2Prod z₂).2 := by ext i; fin_cases i <;> assumption
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂]
    congr 1; exact Prod.ext hu_eq hn_eq
  refine ⟨{
    U := U, F := F, hU := hU_open, hSub := hU_sub,
    hcd := contMDiffOn_iff_contDiffOn.mpr hF_cd,
    hbij := fun z hz => by simpa [chartAt, Function.comp_def] using hF_bij z hz,
    hinj := hF_inj }, ?_, ?_, ?_, ?_⟩
  · intro q
    have hu1 : ‖q.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    change F (euc2ProdToEuc4 (q.1.1.1, q.1.2.1)) = _
    dsimp only [F, s2Fn, qFn, δFn]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, hu1]
    simp [Real.smoothTransition.zero_of_nonpos]
  · intro q
    have hu1 : ‖q.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have h32 : ‖(3 / 2 : ℝ) • q.1.1.1‖ = 3 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2), hu1, mul_one]
    change F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = _
    dsimp only [F, s2Fn, qFn, δFn]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    dsimp only
    rw [h32]
    have hunit : (3 / 2 : ℝ)⁻¹ • ((3 / 2 : ℝ) • q.1.1.1) = q.1.1.1 := by
      rw [smul_smul]; norm_num
    have ht1 : 2 * ((3 / 2 : ℝ) - 1) = 1 := by ring
    rw [ht1, Real.smoothTransition.one_of_one_le le_rfl, hunit]
    have hs : s₂_in + 1 * (s₂_out - s₂_in) = s₂_out := by ring
    have hq' : q₁ + (q₂ - q₁) * 1 = q₂ := by ring
    have hδ' : δ₁ + (δ₂ - δ₁) * 1 = δ₂ := by ring
    rw [hs, hq', hδ']
  · rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨⟨⟨θ, φ⟩, vw⟩, _, hEq⟩
    obtain ⟨_, _, hlo, _, _⟩ := hAnn_inv z hz
    have hinv := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
      (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp vw.2)
    have hveq : vw.1 = torusThickInvV (F z) := by
      change torusThickMap θ.1 φ.1 vw.1 = F z at hEq
      rw [← hinv.2.2, hEq]
    have hle1 : ‖vw.1‖ ≤ 1 := mem_closedBall_zero_iff.mp vw.2
    rw [hveq] at hle1; linarith
  · intro z hz
    obtain ⟨hdom, _, hlo, hhi, _⟩ := hAnn_inv z hz
    exact ⟨hdom, hlo, hhi⟩

#print axioms sub24Prot_04C_chordToAngle_eq
#print axioms sub24Prot_04C_chordToAngle_bounds
#print axioms sub24Prot_04C_jordan_outside_puncture
#print axioms sub24Prot_04C_anisotropic_exitRim_scale_annulus

end Poincare4DModern.Core
