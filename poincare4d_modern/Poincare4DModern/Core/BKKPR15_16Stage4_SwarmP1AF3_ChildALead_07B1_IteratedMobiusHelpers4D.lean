/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildALead_07A2_MobiusStepDiffeo4D

/-!
# Frontier #3 Path Alpha — Module `ChildALead_07B`: Exact 4D Double-Hit Finger-Push Model Diffeomorphism (`isB = false/true`) & Global Manifold Lift
(`BKKPR15_16Stage4_SwarmP1AF3_ChildALead_07B1_IteratedMobiusHelpers4D`)

Modular fast-compiling assembly of the exact zero-ODE iterated-Möbius 4D double-hit finger-push
model diffeomorphism (`BKKPR` Figs. 15.6 & 16.12) on top of `ChildALead_07A1`/`07A2`:
- `ChildALead07FingerMoveModelData`,
- `childALead07_exists_fingerMoveModel4D` (`isB = false`),
- `childALead07_exists_fingerMoveModel4D_isB` (`isB = true`, via `v₀ ↦ -v₀` reflection),
- `childALead07_exists_manifold_fingerMoveDiffeo` (global `SmoothDiffeo4D M` lift through any smooth
  regular injective chart `E : U → M`, ready for both distinct-branch AND source-local
  `CdxAstraV3B_02P` / `CdxSolUltra_01` self-hit patching!).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Small-Context Standalone Helper Lemmas for Iterated Möbius Fiber Dynamics -/

section FingerMoveHelpers

def fmStepFib (r_cut s : ℝ) (w : Euc 2) : Euc 2 :=
  w + mobiusStepDisp r_cut s w

lemma fm_step_exact {r_cut r_in a ε_star : ℝ} {N : ℕ}
    (hN1 : 1 ≤ N) (hrc0 : 0 < r_cut) (hrc1 : r_cut < 1)
    (hrin1 : r_in < 1) (ha1 : a < 1)
    (hεst0 : 0 < ε_star) (hεst_q : ε_star ≤ 1 / 4)
    (hASeq_a : mobiusASeq N ε_star = a)
    (hrfwd_cut : (r_in + a) / (1 + a * r_in) < r_cut)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {k : ℕ} (hk : k ≤ N)
    {w : Euc 2} (hw : ‖w‖ ≤ r_in) :
    (fmStepFib r_cut (t * ε_star))^[k] w = mobius2D (mobiusASeq k (t * ε_star)) w := by
  induction k with
  | zero => simp [mobiusASeq, mobius2D_zero]
  | succ k ih =>
    have hkN : k ≤ N := Nat.le_of_succ_le hk
    rw [Function.iterate_succ_apply', ih hkN]
    have hts0 : 0 ≤ t * ε_star := mul_nonneg ht0 hεst0.le
    have hts_le : t * ε_star ≤ ε_star := mul_le_of_le_one_left hεst0.le ht1
    have hts1 : t * ε_star < 1 := by linarith
    have hak_le_a : mobiusASeq k (t * ε_star) ≤ a := by
      have hmono_k : ∀ m : ℕ, mobiusASeq k (t * ε_star) ≤ mobiusASeq (k + m) (t * ε_star) := fun m => by
        induction m with
        | zero => exact le_rfl
        | succ m ihm => exact ihm.trans (mobiusASeq_mono_step (k + m) hts0 hts1)
      have h1 : mobiusASeq k (t * ε_star) ≤ mobiusASeq N (t * ε_star) := by
        have := hmono_k (N - k); rwa [Nat.add_sub_of_le hkN] at this
      have hmono_s : StrictMonoOn (mobiusASeq N) (Icc 0 ε_star) :=
        strictMonoOn_of_deriv_pos (convex_Icc 0 ε_star)
          ((mobiusASeq_contDiffOn N).continuousOn.mono fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
          (fun x hx => by
            rw [interior_Icc] at hx
            exact mobiusASeq_deriv_pos hN1 hx.1.le (by linarith [hx.2]))
      have h2 : mobiusASeq N (t * ε_star) ≤ mobiusASeq N ε_star :=
        hmono_s.monotoneOn ⟨hts0, hts_le⟩ ⟨hεst0.le, le_rfl⟩ hts_le
      linarith
    obtain ⟨hak0, hak1⟩ := mobiusASeq_bounds k hts0 hts1
    have hnorm_k : ‖mobius2D (mobiusASeq k (t * ε_star)) w‖ ≤ r_cut := by
      have h1 := mobius2D_norm_le (s := mobiusASeq k (t * ε_star)) (w := w)
        (by rw [abs_of_nonneg hak0]; exact hak1) (hw.trans hrin1.le)
      rw [abs_of_nonneg hak0] at h1
      have h2 : (‖w‖ + mobiusASeq k (t * ε_star)) / (1 + mobiusASeq k (t * ε_star) * ‖w‖) ≤
          (r_in + a) / (1 + a * r_in) := by
        have ha0 : 0 ≤ a := hak0.trans hak_le_a
        have hrin0 : 0 ≤ r_in := (norm_nonneg w).trans hw
        have hd1 : 0 < 1 + mobiusASeq k (t * ε_star) * ‖w‖ := by positivity
        have hd2 : 0 < 1 + a * r_in := by positivity
        rw [div_le_div_iff₀ hd1 hd2]
        have hdiff : (r_in + a) * (1 + mobiusASeq k (t * ε_star) * ‖w‖) -
            (‖w‖ + mobiusASeq k (t * ε_star)) * (1 + a * r_in) =
            (r_in - ‖w‖) * (1 - a * mobiusASeq k (t * ε_star)) +
            (a - mobiusASeq k (t * ε_star)) * (1 - r_in * ‖w‖) := by ring
        have hnn1 : 0 ≤ (r_in - ‖w‖) * (1 - a * mobiusASeq k (t * ε_star)) :=
          mul_nonneg (sub_nonneg.mpr hw) (by nlinarith)
        have hnn2 : 0 ≤ (a - mobiusASeq k (t * ε_star)) * (1 - r_in * ‖w‖) :=
          mul_nonneg (sub_nonneg.mpr hak_le_a) (by nlinarith [norm_nonneg w])
        linarith
      exact (h1.trans h2).trans hrfwd_cut.le
    dsimp only [fmStepFib, mobiusStepDisp]
    have hlt32 : ‖mobius2D (mobiusASeq k (t * ε_star)) w‖ < 3 / 2 := hnorm_k.trans_lt (hrc1.trans (by norm_num))
    simp only [hlt32, ↓reduceIte]
    rw [mobiusRadCutoff_eq_one hrc0 hrc1 hnorm_k, one_smul, add_sub_cancel]
    rw [mobius2D_comp (by rw [abs_of_nonneg hts0]; exact hts1)
      (by rw [abs_of_nonneg hak0]; exact hak1) (hw.trans_lt hrin1)]
    rfl

lemma fm_stepN_v1_zero {r_cut s : ℝ} (hs0 : 0 ≤ s) (hs_q : s ≤ 1 / 4) (k : ℕ) (w : Euc 2) :
    ((fmStepFib r_cut s)^[k] w) 1 = 0 ↔ w 1 = 0 := by
  have h1 : ∀ u : Euc 2, (fmStepFib r_cut s u) 1 = 0 ↔ u 1 = 0 := fun u => by
    have hs1 : s < 1 := by linarith
    dsimp only [fmStepFib, mobiusStepDisp]
    split_ifs with hlt
    · change u 1 + mobiusRadCutoff r_cut u * ((u 1 * (1 - s ^ 2)) / mobius2DDen s u - u 1) = 0 ↔ u 1 = 0
      have hden : 0 < mobius2DDen s u := mobius2DDen_pos (by
        rw [abs_of_nonneg hs0]; nlinarith [norm_nonneg u])
      have hfac : u 1 + mobiusRadCutoff r_cut u * (u 1 * (1 - s ^ 2) / mobius2DDen s u - u 1) =
          u 1 * ((1 - mobiusRadCutoff r_cut u) + mobiusRadCutoff r_cut u * ((1 - s ^ 2) / mobius2DDen s u)) := by
        ring
      rw [hfac, mul_eq_zero]
      have hb := mobiusRadCutoff_bounds r_cut u
      have hpos_coeff : 0 < (1 - mobiusRadCutoff r_cut u) +
          mobiusRadCutoff r_cut u * ((1 - s ^ 2) / mobius2DDen s u) := by
        have hq : 0 < (1 - s ^ 2) / mobius2DDen s u := div_pos (by nlinarith) hden
        by_cases h0 : mobiusRadCutoff r_cut u = 0
        · rw [h0]; norm_num
        · have hbp : 0 < mobiusRadCutoff r_cut u := lt_of_le_of_ne hb.1 (Ne.symm h0)
          linarith [sub_nonneg.mpr hb.2, mul_pos hbp hq]
      exact ⟨fun h => h.resolve_right hpos_coeff.ne', fun h => Or.inl h⟩
    · simp
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact (h1 _).trans ih

lemma fm_chord_in_rin {r_col r_star_m r_mid r_in : ℝ}
    (hcol0 : 0 < r_col) (hcol_rs : r_col < r_star_m) (hrs_mid : r_star_m < r_mid) (hrmid1 : r_mid < 1)
    (hrback_in : (r_col + (r_star_m + r_mid) / (1 + r_star_m * r_mid)) /
      (1 + (r_star_m + r_mid) / (1 + r_star_m * r_mid) * r_col) < r_in)
    {w : Euc 2} (hw : ‖w‖ ≤ r_col) :
    ‖(WithLp.toLp 2 ![r_mid, mobiusChordYInv r_mid w] : Euc 2)‖ ≤ r_in := by
  let a := (r_star_m + r_mid) / (1 + r_star_m * r_mid)
  have hrmid0 : 0 < r_mid := hcol0.trans (hcol_rs.trans hrs_mid)
  have hrs0 : 0 < r_star_m := hcol0.trans hcol_rs
  have ha0 : 0 < a := div_pos (by linarith) (by positivity)
  have ha1 : a < 1 := by dsimp only [a]; rw [div_lt_one (by positivity)]; nlinarith
  obtain ⟨hs0, hsa, _⟩ := mobiusChordSInv_bounds hcol0 hcol_rs hrs_mid hrmid1 hw
  have hs1 : mobiusChordSInv r_mid w < 1 := hsa.trans ha1
  have hns_abs : |-(mobiusChordSInv r_mid w)| < 1 := by rw [abs_neg, abs_of_pos hs0]; exact hs1
  have hw1 : ‖w‖ < 1 := hw.trans_lt (hcol_rs.trans (hrs_mid.trans hrmid1))
  have hquad : (w 0 - r_mid * ((w 0) ^ 2 + (w 1) ^ 2)) * (mobiusChordSInv r_mid w) ^ 2 +
      mobiusChordB r_mid w * mobiusChordSInv r_mid w + (w 0 - r_mid) = 0 := by
    have hB := mobiusChordB_pos hrmid0 hrmid1 hw1
    have hΔ := mobiusChordDelta_pos hrmid0.le hrmid1 hw1
    have hd_ne : (mobiusChordB r_mid w + Real.sqrt (mobiusChordDelta r_mid w)) ≠ 0 := by
      linarith only [hB, Real.sqrt_pos.mpr hΔ]
    dsimp only [mobiusChordSInv]
    field_simp [hd_ne]
    have hsq : Real.sqrt (mobiusChordDelta r_mid w) ^ 2 = mobiusChordDelta r_mid w := Real.sq_sqrt hΔ.le
    have hrel : (mobiusChordB r_mid w) ^ 2 - 4 * (w 0 - r_mid * ((w 0) ^ 2 + (w 1) ^ 2)) * (w 0 - r_mid) =
        mobiusChordDelta r_mid w := by unfold mobiusChordB mobiusChordDelta; ring
    have hfac : 2 * (r_mid - w 0) * ((w 0 - r_mid * ((w 0) ^ 2 + (w 1) ^ 2)) * 2 * (r_mid - w 0) +
        mobiusChordB r_mid w * (mobiusChordB r_mid w + Real.sqrt (mobiusChordDelta r_mid w))) +
        (mobiusChordB r_mid w + Real.sqrt (mobiusChordDelta r_mid w)) ^ 2 * (w 0 - r_mid) =
        (r_mid - w 0) * ((mobiusChordB r_mid w) ^ 2 -
          4 * (w 0 - r_mid * ((w 0) ^ 2 + (w 1) ^ 2)) * (w 0 - r_mid) -
          Real.sqrt (mobiusChordDelta r_mid w) ^ 2) := by ring
    rw [hfac, hrel, hsq, sub_self, mul_zero, mul_zero]
  have hinv_eq : WithLp.toLp 2 ![r_mid, mobiusChordYInv r_mid w] = mobius2D (-(mobiusChordSInv r_mid w)) w := by
    have hden_ns : 0 < mobius2DDen (-(mobiusChordSInv r_mid w)) w := mobius2DDen_pos (by
      have : |-(mobiusChordSInv r_mid w)| * ‖w‖ ≤ |-(mobiusChordSInv r_mid w)| * 1 :=
        mul_le_mul_of_nonneg_left hw1.le (abs_nonneg _); linarith only [this, hns_abs])
    ext i; fin_cases i
    · change r_mid = ((w 0 - -(mobiusChordSInv r_mid w)) * (1 - -(mobiusChordSInv r_mid w) * w 0) -
          -(mobiusChordSInv r_mid w) * (w 1) ^ 2) /
        ((1 - -(mobiusChordSInv r_mid w) * w 0) ^ 2 + (-(mobiusChordSInv r_mid w) * w 1) ^ 2)
      have hd : (1 - -(mobiusChordSInv r_mid w) * w 0) ^ 2 + (-(mobiusChordSInv r_mid w) * w 1) ^ 2 ≠ 0 := by
        simpa [mobius2DDen] using hden_ns.ne'
      symm; rw [div_eq_iff hd]; unfold mobiusChordB at hquad; nlinarith only [hquad]
    · change mobiusChordYInv r_mid w = (w 1 * (1 - (-(mobiusChordSInv r_mid w)) ^ 2)) /
        ((1 - -(mobiusChordSInv r_mid w) * w 0) ^ 2 + (-(mobiusChordSInv r_mid w) * w 1) ^ 2)
      unfold mobiusChordYInv; ring_nf
  rw [hinv_eq]
  have hle := mobius2D_norm_le hns_abs hw1.le
  rw [abs_neg, abs_of_pos hs0] at hle
  have hle2 : (‖w‖ + mobiusChordSInv r_mid w) / (1 + mobiusChordSInv r_mid w * ‖w‖) ≤
      (r_col + a) / (1 + a * r_col) := by
    have hd1 : 0 < 1 + mobiusChordSInv r_mid w * ‖w‖ := by positivity
    have hd2 : 0 < 1 + a * r_col := by positivity
    rw [div_le_div_iff₀ hd1 hd2]
    have hdiff : (r_col + a) * (1 + mobiusChordSInv r_mid w * ‖w‖) -
        (‖w‖ + mobiusChordSInv r_mid w) * (1 + a * r_col) =
        (r_col - ‖w‖) * (1 - a * mobiusChordSInv r_mid w) +
        (a - mobiusChordSInv r_mid w) * (1 - r_col * ‖w‖) := by ring
    have hcol1 : r_col < 1 := hcol_rs.trans (hrs_mid.trans hrmid1)
    have hnn1 : 0 ≤ (r_col - ‖w‖) * (1 - a * mobiusChordSInv r_mid w) :=
      mul_nonneg (sub_nonneg.mpr hw) (by nlinarith)
    have hnn2 : 0 ≤ (a - mobiusChordSInv r_mid w) * (1 - r_col * ‖w‖) :=
      mul_nonneg (sub_nonneg.mpr hsa.le) (by nlinarith [norm_nonneg w])
    linarith
  exact (hle.trans hle2).trans hrback_in.le

lemma fm_sb_eq_chordSInv {r_col r_star_m r_mid r_in s_b : ℝ} {w w₀ : Euc 2}
    (hcol0 : 0 < r_col) (hcol_rs : r_col < r_star_m) (hrs_mid : r_star_m < r_mid) (hrmid1 : r_mid < 1)
    (hrin1 : r_in < 1) (hsb0 : 0 ≤ s_b) (hsb1 : s_b < 1)
    (hw_col : ‖w‖ ≤ r_col) (hw0_0 : w₀ 0 = r_mid)
    (hw0_eq : w₀ = mobius2D (-s_b) w)
    (hchord_in : ‖(WithLp.toLp 2 ![r_mid, mobiusChordYInv r_mid w] : Euc 2)‖ ≤ r_in) :
    s_b = mobiusChordSInv r_mid w := by
  have hrmid0 : 0 < r_mid := hcol0.trans (hcol_rs.trans hrs_mid)
  have hrs0 : 0 < r_star_m := hcol0.trans hcol_rs
  have ha1 : (r_star_m + r_mid) / (1 + r_star_m * r_mid) < 1 := by
    rw [div_lt_one (by positivity)]; nlinarith
  obtain ⟨hs0, hsa, hmob_inv⟩ := mobiusChordSInv_bounds hcol0 hcol_rs hrs_mid hrmid1 hw_col
  let s' := mobiusChordSInv r_mid w
  have hs'1 : s' < 1 := hsa.trans ha1
  have hden_d : 0 < 1 - s' * s_b := by nlinarith
  let d := (s' - s_b) / (1 - s' * s_b)
  have hd_lt1 : |d| < 1 := by
    dsimp only [d]; rw [abs_div, abs_of_pos hden_d, div_lt_one hden_d]
    have ha' : 0 < 1 - s' ^ 2 := by nlinarith
    have hb' : 0 < 1 - s_b ^ 2 := by nlinarith
    have hsq : (s' - s_b) ^ 2 < (1 - s' * s_b) ^ 2 := by nlinarith
    nlinarith [sq_abs (s' - s_b), abs_nonneg (s' - s_b)]
  have hz1 : ‖(WithLp.toLp 2 ![r_mid, mobiusChordYInv r_mid w] : Euc 2)‖ < 1 := hchord_in.trans_lt hrin1
  have hcomp_d : mobius2D d (WithLp.toLp 2 ![r_mid, mobiusChordYInv r_mid w]) = w₀ := by
    have h1 : mobius2D (-s_b) (mobius2D s' (WithLp.toLp 2 ![r_mid, mobiusChordYInv r_mid w])) = w₀ := by
      rw [hmob_inv]; exact hw0_eq.symm
    rw [mobius2D_comp (by rw [abs_neg, abs_of_nonneg hsb0]; exact hsb1)
      (by rw [abs_of_pos hs0]; exact hs'1) hz1] at h1
    have hdeq : (-s_b + s') / (1 + -s_b * s') = d := by dsimp only [d]; ring
    rwa [hdeq] at h1
  have hc0 := congrArg (fun z : Euc 2 => z 0) hcomp_d
  rw [hw0_0] at hc0
  simp only [mobius2D, Matrix.cons_val_zero, Matrix.cons_val_one] at hc0
  have hden_d0 : 0 < mobius2DDen d (WithLp.toLp 2 ![r_mid, mobiusChordYInv r_mid w]) :=
    mobius2DDen_pos (by
      have : |d| * ‖(WithLp.toLp 2 ![r_mid, mobiusChordYInv r_mid w] : Euc 2)‖ ≤ |d| * 1 :=
        mul_le_mul_of_nonneg_left hz1.le (abs_nonneg d); linarith)
  rw [div_eq_iff hden_d0.ne'] at hc0
  unfold mobius2DDen at hc0
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc0
  have hfact : d * ((1 - r_mid ^ 2) + (mobiusChordYInv r_mid w) ^ 2 +
      r_mid * d * (r_mid ^ 2 + (mobiusChordYInv r_mid w) ^ 2 - 1)) = 0 := by nlinarith [hc0]
  have hz_sq : r_mid ^ 2 + (mobiusChordYInv r_mid w) ^ 2 < 1 := by
    have hsq := childALead07_euc2_norm_sq (WithLp.toLp 2 ![r_mid, mobiusChordYInv r_mid w])
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hsq
    nlinarith [norm_nonneg (WithLp.toLp 2 ![r_mid, mobiusChordYInv r_mid w] : Euc 2)]
  have hbr_pos : 0 < (1 - r_mid ^ 2) + (mobiusChordYInv r_mid w) ^ 2 +
      r_mid * d * (r_mid ^ 2 + (mobiusChordYInv r_mid w) ^ 2 - 1) := by
    have h1 : |r_mid * d| < 1 := by rw [abs_mul, abs_of_pos hrmid0]; nlinarith [abs_nonneg d]
    have h2 : 0 < 1 - (r_mid ^ 2 + (mobiusChordYInv r_mid w) ^ 2) := by linarith
    nlinarith [(abs_lt.mp h1).1, (abs_lt.mp h1).2, sq_nonneg (mobiusChordYInv r_mid w)]
  have hd0 : d = 0 := (mul_eq_zero.mp hfact).resolve_right hbr_pos.ne'
  have hsub0 : s' - s_b = 0 := by
    dsimp only [d] at hd0; exact (div_eq_zero_iff.mp hd0).resolve_right hden_d.ne'
  linarith

lemma fm_transv_deriv {R_supp r_mid s_lo s_hi u0 t_star : ℝ} {fA : ℝ → ℝ}
    (hRsupp0 : 0 < R_supp) (hrmid1 : r_mid < 1) (hrmid0 : 0 < r_mid)
    (ht_ioo : t_star ∈ Ioo (0 : ℝ) 1)
    (hfA_cd : ContDiffOn ℝ ∞ fA (Ioo (-1) 2))
    (hb_u0 : fingerFlatBump s_lo s_hi u0 = t_star)
    (hfa_u0 : fA t_star = r_mid) :
    let G_sh : Euc 2 → Euc 2 := fun u =>
      R_supp • mobius2D (fA (fingerFlatBump s_lo s_hi (u 0))) (WithLp.toLp 2 ![r_mid, R_supp⁻¹ * u 1])
    let c₁ : ℝ := R_supp * (-(1 - r_mid ^ 2)⁻¹) * deriv fA t_star * deriv (fingerFlatBump s_lo s_hi) u0
    let c₂ : ℝ := (1 - r_mid ^ 2)⁻¹
    HasFDerivAt G_sh
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ) |>.symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi ![c₁ • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2),
          c₂ • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)]))
      (WithLp.toLp 2 ![u0, 0]) := by
  intro G_sh c₁ c₂
  let p₀ : Euc 2 := WithLp.toLp 2 ![u0, 0]
  let p0L : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1L : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  let S : Euc 2 → ℝ := fun u => fA (fingerFlatBump s_lo s_hi (u 0))
  let Y : Euc 2 → ℝ := fun u => R_supp⁻¹ * u 1
  have hS0 : S p₀ = r_mid := by dsimp only [S, p₀]; simp [hb_u0, hfa_u0]
  have hY0 : Y p₀ = 0 := by simp [Y, p₀]
  have hs_fderiv : HasFDerivAt S
      ((deriv fA t_star * deriv (fingerFlatBump s_lo s_hi) u0) • p0L) p₀ := by
    have h1 : HasDerivAt (fingerFlatBump s_lo s_hi) (deriv (fingerFlatBump s_lo s_hi) u0) u0 :=
      ((fingerFlatBump_contDiff s_lo s_hi).differentiable (by simp) u0).hasDerivAt
    have h2 : HasDerivAt fA (deriv fA t_star) (fingerFlatBump s_lo s_hi u0) := by
      rw [hb_u0]
      exact ((hfA_cd.contDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith [ht_ioo.1], by linarith [ht_ioo.2]⟩)).differentiableAt (by simp)).hasDerivAt
    have hp0 : p0L p₀ = u0 := by simp [p0L, p₀]
    have h3 : HasFDerivAt S
        ((ContinuousLinearMap.toSpanSingleton ℝ (deriv fA t_star * deriv (fingerFlatBump s_lo s_hi) u0)).comp p0L) p₀ := by
      have hc := (h2.comp u0 h1).hasFDerivAt
      rw [← hp0] at hc
      exact hc.comp p₀ p0L.hasFDerivAt
    convert h3 using 1; ext v; simp [p0L]; ring
  have hy_fderiv : HasFDerivAt Y (R_supp⁻¹ • p1L) p₀ := by
    simpa [Y, p1L] using (p1L.hasFDerivAt (x := p₀)).const_mul R_supp⁻¹
  have h1rm_ne : (1 - r_mid ^ 2) ≠ 0 := by nlinarith
  have hden_val : (1 - r_mid * r_mid) ^ 2 + (r_mid * 0) ^ 2 = (1 - r_mid ^ 2) ^ 2 := by ring
  have hden_ne : (1 - r_mid ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 h1rm_ne
  have hden_fd : HasFDerivAt (fun u => (1 - S u * r_mid) ^ 2 + (S u * Y u) ^ 2)
      ((-2 * r_mid * (1 - r_mid ^ 2) * (deriv fA t_star * deriv (fingerFlatBump s_lo s_hi) u0)) • p0L) p₀ := by
    have h1 := ((hasFDerivAt_const (1 : ℝ) p₀).sub (hs_fderiv.mul_const r_mid)).pow 2
    have h2 := (hs_fderiv.mul hy_fderiv).pow 2
    have htot := h1.add h2
    convert htot using 1; ext v; simp [hS0, hY0, p0L, p1L]; ring
  have hden_p0_ne : (1 - S p₀ * r_mid) ^ 2 + (S p₀ * Y p₀) ^ 2 ≠ 0 := by
    rw [hS0, hY0, hden_val]; exact hden_ne
  have hinv_fd : HasFDerivAt (fun u => ((1 - S u * r_mid) ^ 2 + (S u * Y u) ^ 2)⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℝ
          (-((((1 - S p₀ * r_mid) ^ 2 + (S p₀ * Y p₀) ^ 2) ^ 2)⁻¹))).comp
        ((-2 * r_mid * (1 - r_mid ^ 2) * (deriv fA t_star * deriv (fingerFlatBump s_lo s_hi) u0)) • p0L)) p₀ :=
    (hasDerivAt_inv hden_p0_ne).hasFDerivAt.comp p₀ hden_fd
  have hc0_fd : HasFDerivAt (fun u : Euc 2 => (G_sh u) 0) (c₁ • p0L) p₀ := by
    have hnum_fd : HasFDerivAt (fun u => (r_mid - S u) * (1 - S u * r_mid) - S u * (Y u) ^ 2)
        ((-(1 - r_mid ^ 2) * (deriv fA t_star * deriv (fingerFlatBump s_lo s_hi) u0)) • p0L) p₀ := by
      have hA := (hasFDerivAt_const r_mid p₀).sub hs_fderiv
      have hB := (hasFDerivAt_const (1 : ℝ) p₀).sub (hs_fderiv.mul_const r_mid)
      have hC := hs_fderiv.mul (hy_fderiv.pow 2)
      have htot := (hA.mul hB).sub hC
      convert htot using 1; ext v; simp [hS0, hY0, p0L, p1L]; ring
    have hdiv_fd := (hnum_fd.mul hinv_fd).const_mul R_supp
    convert hdiv_fd using 1
    · funext u; simp [G_sh, mobius2D, mobius2DDen, S, Y, div_eq_mul_inv]
    · ext v; simp [hS0, hY0, p0L, c₁]
      rw [show (1 - r_mid * r_mid) ^ 2 = (1 - r_mid ^ 2) ^ 2 by ring]
      field_simp [h1rm_ne]; ring
  have hc1_fd : HasFDerivAt (fun u : Euc 2 => (G_sh u) 1) (c₂ • p1L) p₀ := by
    have hnum_fd : HasFDerivAt (fun u => Y u * (1 - (S u) ^ 2))
        (((1 - r_mid ^ 2) * R_supp⁻¹) • p1L) p₀ := by
      have htot := hy_fderiv.mul ((hasFDerivAt_const (1 : ℝ) p₀).sub (hs_fderiv.pow 2))
      convert htot using 1; ext v; simp [hS0, hY0, p0L, p1L]; ring
    have hdiv_fd := (hnum_fd.mul hinv_fd).const_mul R_supp
    convert hdiv_fd using 1
    · funext u; simp [G_sh, mobius2D, mobius2DDen, S, Y, div_eq_mul_inv]
    · ext v; simp [hS0, hY0, p1L, c₂]
      rw [show (1 - r_mid * r_mid) ^ 2 = (1 - r_mid ^ 2) ^ 2 by ring]
      field_simp [h1rm_ne, hRsupp0.ne']
  have hpi_fd : HasFDerivAt (fun u : Euc 2 => fun i : Fin 2 => (G_sh u) i)
      (ContinuousLinearMap.pi ![c₁ • p0L, c₂ • p1L]) p₀ :=
    hasFDerivAt_pi.mpr fun i => by fin_cases i; exacts [by simpa using hc0_fd, by simpa using hc1_fd]
  exact (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp p₀ hpi_fd

end FingerMoveHelpers

#print axioms Poincare4DModern.Core.fm_step_exact
#print axioms Poincare4DModern.Core.fm_stepN_v1_zero
#print axioms Poincare4DModern.Core.fm_chord_in_rin
#print axioms Poincare4DModern.Core.fm_sb_eq_chordSInv
#print axioms Poincare4DModern.Core.fm_transv_deriv

end Poincare4DModern.Core
