/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S24C_07B2A_OuterShellTubePrims4D

/-!
# Frontier #3 Stage-4 `Sub2.5` (Cluster A) — Module 07B2B:
# Smooth Angle-to-Chord Splice & Torus-Exterior-to-Seam-Collar Regular Tubes
(`BKKPR15_16Stage4_SwarmP1AF3_S24C_07B2B_TorusToSeamOuterTube4D`)

Closes the torus-surface exterior meridian routing gap from `S24C_07B1` / `S24C_07B2A` straight into
the `torusChordMap` seam collar (`1/4 < ‖q‖ < 1/4 + 1/1024`, `1 < ‖v‖ < 9/8`) matching
`Sub24ProtStage1HalfwayNeck.outer_collar_eq` and `Sub24Prot_04A`:

1. **`s24c_torusToChordSplice4D`**: lower-triangular smooth `Cdx25B2RegularAnnulus Euc4` splicing
   angle-framed `torusThickMap` meridian rims (`sgnW * δ_w * w 0`) directly onto exact chord-framed
   `torusChordMap` seam-collar rims (`chordS1 (sgnSide * q₁)`, `chordS1 (sgnW * δ_w * w 0)`) along
   ANY of the 4 cardinal approaches `(isBeta, negSide : Bool)`, staying strictly in the outer shell
   `1 < ‖v‖ < 9/8`, strictly outside the puncture hole (`‖θ - e₀‖² + ‖φ - e₀‖² > 1/16`), and
   strictly off BOTH `basisA` (`φ = -e₀`) and `basisB` (`θ = -e₀`)!
2. **`s24c_torusCardinalRouteToSeam4D`**: joins `s24c_torusStraightTube4D` (`S24C_07B2A`) with
   `s24c_torusToChordSplice4D` via `cdx25B2_join_annuli`, routing any cardinal exterior meridian rim
   straight across `T² \ {puncture}` (with simultaneous radial-layer shift `r₀ → r₁`) into the
   `torusChordMap` seam collar `1/4 < ‖q‖ < 1/4 + 1/1024`, preserving all outer-shell, puncture-hole,
   `basisA`/`basisB`, and radial-band invariants!
3. **`s24c_popPuncture1_B_to_seamCollar4D` & `s24c_popPuncture1_A_to_seamCollar4D`**:
   exact pointwise connectors taking `S24C_07B1`'s exterior pair-of-pants puncture-1 rims directly
   into the `torusChordMap` seam collar `1/4 < ‖q‖ < 1/4 + 1/1024`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1600000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Section 1: Chord-Angle Function `s24cArcChord` & Lower-Triangular Angle-to-Chord Splice -/

section AngleToChordSplice

/-- Exact angle `2 * Real.arcsin (t / 2)` satisfying `rotAngle2D (s24cArcChord t) torusBaseE0 = chordS1 t`. -/
def s24cArcChord (t : ℝ) : ℝ := 2 * Real.arcsin (t / 2)

lemma s24c_rotAngle2D_arcChord {t : ℝ} (ht : |t| ≤ 2) :
    rotAngle2D (s24cArcChord t) torusBaseE0 = chordS1 t :=
  (s24c_chordS1_eq_rotAngle2D ht).symm

lemma s24c_sin_arcChord_half {t : ℝ} (ht : |t| ≤ 2) :
    2 * Real.sin (s24cArcChord t / 2) = t := by
  unfold s24cArcChord
  have h1 : 2 * Real.arcsin (t / 2) / 2 = Real.arcsin (t / 2) := by ring
  rw [h1, Real.sin_arcsin (by linarith [(abs_le.mp ht).1]) (by linarith [(abs_le.mp ht).2])]
  ring

lemma s24cArcChord_abs_le_pi_div_three {t : ℝ} (ht : |t| ≤ 1) :
    |s24cArcChord t| ≤ Real.pi / 3 := by
  unfold s24cArcChord
  have hlo : -(1 / 2 : ℝ) ≤ t / 2 := by linarith [(abs_le.mp ht).1]
  have hhi : t / 2 ≤ 1 / 2 := by linarith [(abs_le.mp ht).2]
  have hsin_hi : Real.arcsin (1 / 2 : ℝ) = Real.pi / 6 := by
    rw [← Real.sin_pi_div_six, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  have hsin_lo : Real.arcsin (-(1 / 2 : ℝ)) = -(Real.pi / 6) := by
    rw [Real.arcsin_neg, hsin_hi]
  have h1 : -(Real.pi / 6) ≤ Real.arcsin (t / 2) := by
    rw [← hsin_lo]; exact Real.arcsin_le_arcsin hlo
  have h2 : Real.arcsin (t / 2) ≤ Real.pi / 6 := by
    rw [← hsin_hi]; exact Real.arcsin_le_arcsin hhi
  rw [abs_le]; constructor <;> linarith

lemma s24cArcChord_contDiffAt {t : ℝ} (ht : |t| < 2) :
    ContDiffAt ℝ ∞ s24cArcChord t := by
  unfold s24cArcChord
  have hlo : t / 2 ≠ -1 := by linarith [(abs_lt.mp ht).1]
  have hhi : t / 2 ≠ 1 := by linarith [(abs_lt.mp ht).2]
  exact contDiffAt_const.mul
    ((Real.contDiffAt_arcsin hlo hhi).comp t (contDiffAt_id.div_const 2))

lemma s24cArcChord_hasDerivAt {t : ℝ} (ht : |t| < 2) :
    HasDerivAt s24cArcChord (1 / Real.sqrt (1 - (t / 2) ^ 2)) t := by
  unfold s24cArcChord
  have hlo : t / 2 ≠ -1 := by linarith [(abs_lt.mp ht).1]
  have hhi : t / 2 ≠ 1 := by linarith [(abs_lt.mp ht).2]
  have h1 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2 : ℝ) t := by
    simpa using (hasDerivAt_id t).div_const (2 : ℝ)
  have h2 : HasDerivAt (fun x : ℝ => Real.arcsin (x / 2)) ((Real.sqrt (1 - (t / 2) ^ 2))⁻¹ * (1 / 2)) t :=
    (Real.hasDerivAt_arcsin hlo hhi).comp t h1
  have h3 := h2.const_mul (2 : ℝ)
  have hsc : 2 * ((Real.sqrt (1 - (t / 2) ^ 2))⁻¹ * (1 / 2)) = 1 / Real.sqrt (1 - (t / 2) ^ 2) := by ring
  rwa [hsc] at h3

lemma s24cArcChord_deriv_ge_one {t : ℝ} (ht : |t| < 2) :
    1 ≤ 1 / Real.sqrt (1 - (t / 2) ^ 2) := by
  have hsq_lt : (t / 2) ^ 2 < 1 := by
    have hlt : |t / 2| < 1 := by rw [abs_div, abs_of_pos two_pos]; linarith
    nlinarith [sq_abs (t / 2), abs_nonneg (t / 2)]
  have hpos : 0 < Real.sqrt (1 - (t / 2) ^ 2) := Real.sqrt_pos.mpr (by linarith)
  have hle1 : Real.sqrt (1 - (t / 2) ^ 2) ≤ 1 := by
    calc Real.sqrt (1 - (t / 2) ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (t / 2)])
      _ = 1 := Real.sqrt_one
  rw [one_le_div hpos]
  exact hle1

lemma s24cArcChord_strictMonoOn : StrictMonoOn s24cArcChord (Set.Ioo (-2 : ℝ) 2) := by
  intro x hx y hy hxy
  unfold s24cArcChord
  have hlt : Real.arcsin (x / 2) < Real.arcsin (y / 2) :=
    Real.arcsin_lt_arcsin (by linarith [hx.1]) (by linarith) (by linarith [hy.2])
  linarith

lemma s24c_norm_chordS1_sub_e0 {t : ℝ} (ht : |t| ≤ 2) :
    ‖chordS1 t - torusBaseE0‖ = |t| := by
  have hsq : ‖chordS1 t - torusBaseE0‖ ^ 2 = t ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Fin.isValue, PiLp.sub_apply, chordS1, torusBaseE0, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    have h1 : 0 ≤ 1 - t ^ 2 / 4 := by nlinarith [sq_abs t, abs_nonneg t]
    have hmul : (t * Real.sqrt (1 - t ^ 2 / 4)) ^ 2 = t ^ 2 * (1 - t ^ 2 / 4) := by
      rw [mul_pow, Real.sq_sqrt h1]
    have hsub : (1 - t ^ 2 / 2 - 1) ^ 2 = t ^ 4 / 4 := by ring
    rw [sub_zero, hmul, hsub]; ring
  rw [← sq_abs] at hsq
  nlinarith [norm_nonneg (chordS1 t - torusBaseE0), abs_nonneg t]

lemma s24c_rotAngle2D_ne_antiE0_of_abs_lt_pi {α : ℝ} (hα : |α| < Real.pi) :
    rotAngle2D α torusBaseE0 ≠ torusAntiE0 := by
  intro hEq
  have h0 := congrArg (fun u : Euc 2 => u 0) hEq
  rw [rotAngle2D_torusBaseE0] at h0
  simp only [Fin.isValue, Matrix.cons_val_zero, torusAntiE0] at h0
  have hgt : -1 < Real.cos α := by
    have h1 : Real.cos α ≠ -1 := by
      intro hneg
      rw [Real.cos_eq_neg_one_iff] at hneg
      rcases hneg with ⟨k, hk⟩
      have hkl : |Real.pi + k * (2 * Real.pi)| < Real.pi := hk ▸ hα
      have hfac : Real.pi + k * (2 * Real.pi) = (2 * (k : ℝ) + 1) * Real.pi := by ring
      rw [hfac, abs_mul, abs_of_pos Real.pi_pos] at hkl
      have habs : |(2 * (k : ℝ) + 1)| < 1 := by nlinarith [Real.pi_pos]
      have hint : |2 * k + 1| < 1 := by exact_mod_cast habs
      omega
    have hge := Real.neg_one_le_cos α
    exact lt_of_le_of_ne hge h1.symm
  linarith

/-- Admissible parameter bundle for `s24c_torusToChordSplice4D`. -/
structure S24CTorusToChordSpliceParams (q₀ q₁ r₀ r₁ δ_w δ_r : ℝ) : Prop where
  hq1_gt : (1 / 4 : ℝ) < q₁
  hq1_lt : q₁ < q₀
  hq0_le : q₀ ≤ 3 / 4
  hδw0 : 0 < δ_w
  hδw_le : δ_w ≤ 1 / 4
  hr0 : 0 < r₀
  hr1 : 0 < r₁
  hδr0 : 0 < δ_r
  hδr_lo : 2 * δ_r + (1 / 10 : ℝ) * |r₁ - r₀| < min r₀ r₁
  hδr_hi : max r₀ r₁ + 2 * δ_r + (1 / 10 : ℝ) * |r₁ - r₀| < 1 / 8

/-- Explicit lower-triangular smooth splice map from angle-framed `torusThickMap` (`s = 0`)
to exact chord-framed `torusChordMap` (`s = 1`) along ANY of the 4 cardinal directions
`(isBeta, negSide : Bool)`. -/
def s24cTorusToChordSpliceMap (isBeta negSide : Bool) (q₀ q₁ r₀ r₁ δ_w δ_r : ℝ)
    (flipW0 flipV : Bool) (p : Euc4) : Euc4 :=
  let u := (euc4ToEuc2Prod p).1
  let w := (euc4ToEuc2Prod p).2
  let s := s24cAnnS p
  let τ := Real.smoothTransition s
  let σ : Euc 2 := ‖u‖⁻¹ • u
  let sgnSide : ℝ := if negSide then -1 else 1
  let sgnW : ℝ := if flipW0 then -1 else 1
  let a_long := s24cArcChord (sgnSide * (q₀ + s * (q₁ - q₀)))
  let tw := sgnW * δ_w * w 0
  let a_trans := (1 - τ) * tw + τ * s24cArcChord tw
  let θ := rotAngle2D (if isBeta then a_trans else a_long) torusBaseE0
  let φ := rotAngle2D (if isBeta then a_long else a_trans) torusBaseE0
  let r := 1 + (r₀ + s * (r₁ - r₀)) + δ_r * w 1
  torusThickMap θ φ (r • (if flipV then -σ else σ))

private lemma s24cSplice_rad_bounds {q₀ q₁ r₀ r₁ δ_w δ_r : ℝ}
    (hp : S24CTorusToChordSpliceParams q₀ q₁ r₀ r₁ δ_w δ_r) {p : Euc4} (hmem : p ∈ s24cAnnOpen) :
    let s := s24cAnnS p
    let w := (euc4ToEuc2Prod p).2
    |q₀ + s * (q₁ - q₀)| < 1 ∧ |δ_w * w 0| < 1 ∧
    1 < 1 + (r₀ + s * (r₁ - r₀)) + δ_r * w 1 ∧
    1 + (r₀ + s * (r₁ - r₀)) + δ_r * w 1 < 9 / 8 := by
  have hs_lo : -(1 / 10 : ℝ) < s24cAnnS p := by unfold s24cAnnS; linarith [hmem.1]
  have hs_hi : s24cAnnS p < 11 / 10 := by unfold s24cAnnS; linarith [hmem.2.1]
  have hw0 : |(euc4ToEuc2Prod p).2 0| < 3 / 2 := (s24c_euc2_abs_apply_le _ 0).trans_lt hmem.2.2
  have hw1 : |(euc4ToEuc2Prod p).2 1| < 3 / 2 := (s24c_euc2_abs_apply_le _ 1).trans_lt hmem.2.2
  have hq_lo : 0 < q₀ + s24cAnnS p * (q₁ - q₀) := by nlinarith [hp.hq1_gt, hp.hq1_lt, hp.hq0_le]
  have hq_hi : q₀ + s24cAnnS p * (q₁ - q₀) < 1 := by nlinarith [hp.hq1_gt, hp.hq1_lt, hp.hq0_le]
  have htw : |δ_w * (euc4ToEuc2Prod p).2 0| < 1 := by
    rw [abs_mul, abs_of_pos hp.hδw0]; nlinarith [hp.hδw0, hp.hδw_le, hw0]
  have hr_lo : 1 < 1 + (r₀ + s24cAnnS p * (r₁ - r₀)) + δ_r * (euc4ToEuc2Prod p).2 1 := by
    rcases le_total r₀ r₁ with hle | hle
    · have h1 := hp.hδr_lo; rw [min_eq_left hle, abs_of_nonneg (by linarith)] at h1
      nlinarith [(abs_lt.mp hw1).1, hp.hδr0]
    · have h1 := hp.hδr_lo; rw [min_eq_right hle, abs_of_nonpos (by linarith)] at h1
      nlinarith [(abs_lt.mp hw1).1, hp.hδr0]
  have hr_hi : 1 + (r₀ + s24cAnnS p * (r₁ - r₀)) + δ_r * (euc4ToEuc2Prod p).2 1 < 9 / 8 := by
    rcases le_total r₀ r₁ with hle | hle
    · have h1 := hp.hδr_hi; rw [max_eq_right hle, abs_of_nonneg (by linarith)] at h1
      nlinarith [(abs_lt.mp hw1).2, hp.hδr0]
    · have h1 := hp.hδr_hi; rw [max_eq_left hle, abs_of_nonpos (by linarith)] at h1
      nlinarith [(abs_lt.mp hw1).2, hp.hδr0]
  exact ⟨abs_lt.mpr ⟨by linarith, hq_hi⟩, htw, hr_lo, hr_hi⟩

/-- **Smooth Angle-to-Chord Splice (`s24c_torusToChordSplice4D`)**:
Constructs a literal `Cdx25B2RegularAnnulus Euc4` splicing angle-framed `torusThickMap` (`s = 0`)
into exact chord-framed `torusChordMap` (`s = 1`) along any cardinal approach `(isBeta, negSide)`,
strictly inside the outer shell `1 < ‖v‖ < 9/8`, strictly outside the puncture hole, and strictly
off BOTH `basisA` (`φ = -e₀`) and `basisB` (`θ = -e₀`)! -/
theorem s24c_torusToChordSplice4D (isBeta negSide : Bool) {q₀ q₁ r₀ r₁ δ_w δ_r : ℝ}
    (hp : S24CTorusToChordSpliceParams q₀ q₁ r₀ r₁ δ_w δ_r) (flipW0 flipV : Bool) :
    ∃ A : Cdx25B2RegularAnnulus Euc4,
      A.U = s24cAnnOpen ∧
      A.F = s24cTorusToChordSpliceMap isBeta negSide q₀ q₁ r₀ r₁ δ_w δ_r flipW0 flipV ∧
      (∀ q : attachingRegion,
        A.F (handleToEuc4 q.1) =
          let sgnSide : ℝ := if negSide then -1 else 1
          let sgnW : ℝ := if flipW0 then -1 else 1
          let a0 := s24cArcChord (sgnSide * q₀)
          let b0 := sgnW * δ_w * q.1.2.1 0
          torusThickMap
            (rotAngle2D (if isBeta then b0 else a0) torusBaseE0)
            (rotAngle2D (if isBeta then a0 else b0) torusBaseE0)
            ((1 + r₀ + δ_r * q.1.2.1 1) • (if flipV then -q.1.1.1 else q.1.1.1))) ∧
      (∀ q : attachingRegion,
        A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          let sgnSide : ℝ := if negSide then -1 else 1
          let sgnW : ℝ := if flipW0 then -1 else 1
          let qv : Euc 2 := if isBeta then WithLp.toLp 2 ![sgnW * δ_w * q.1.2.1 0, sgnSide * q₁]
            else WithLp.toLp 2 ![sgnSide * q₁, sgnW * δ_w * q.1.2.1 0]
          torusChordMap (euc2ProdToEuc4 (qv, (1 + r₁ + δ_r * q.1.2.1 1) • (if flipV then -q.1.1.1 else q.1.1.1)))) ∧
      (∀ z ∈ cdx25B_annulus,
        A.F z ∈ torusThickOpenDom ∧
        1 + min r₀ r₁ - δ_r ≤ ‖torusThickInvV (A.F z)‖ ∧
        ‖torusThickInvV (A.F z)‖ ≤ 1 + max r₀ r₁ + δ_r ∧
        1 < ‖torusThickInvV (A.F z)‖ ∧ ‖torusThickInvV (A.F z)‖ < 9 / 8 ∧
        q₁ ^ 2 ≤ ‖torusThickInvTheta (A.F z) - torusBaseE0‖ ^ 2 +
          ‖torusThickInvPhi (A.F z) - torusBaseE0‖ ^ 2 ∧
        torusThickInvTheta (A.F z) ≠ torusAntiE0 ∧
        torusThickInvPhi (A.F z) ≠ torusAntiE0) := by
  let F := s24cTorusToChordSpliceMap isBeta negSide q₀ q₁ r₀ r₁ δ_w δ_r flipW0 flipV
  let sgnSide : ℝ := if negSide then -1 else 1
  let sgnW : ℝ := if flipW0 then -1 else 1
  have hsgnSide_abs : |sgnSide| = 1 := by dsimp only [sgnSide]; cases negSide <;> simp
  have hsgnW_abs : |sgnW| = 1 := by dsimp only [sgnW]; cases flipW0 <;> simp
  have hsgnSide_ne : sgnSide ≠ 0 := by dsimp only [sgnSide]; cases negSide <;> norm_num
  have hsgnW_ne : sgnW ≠ 0 := by dsimp only [sgnW]; cases flipW0 <;> norm_num
  -- `torusThickInv` recovery on all of `s24cAnnOpen`:
  have hInvRec : ∀ p ∈ s24cAnnOpen,
      let s := s24cAnnS p
      let τ := Real.smoothTransition s
      let σ : Euc 2 := ‖(euc4ToEuc2Prod p).1‖⁻¹ • (euc4ToEuc2Prod p).1
      let a_long := s24cArcChord (sgnSide * (q₀ + s * (q₁ - q₀)))
      let tw := sgnW * δ_w * (euc4ToEuc2Prod p).2 0
      let a_trans := (1 - τ) * tw + τ * s24cArcChord tw
      let r := 1 + (r₀ + s * (r₁ - r₀)) + δ_r * (euc4ToEuc2Prod p).2 1
      F p ∈ torusThickOpenDom ∧
      |a_long| ≤ Real.pi / 3 ∧ |a_trans| ≤ Real.pi / 3 ∧
      torusThickInvTheta (F p) = rotAngle2D (if isBeta then a_trans else a_long) torusBaseE0 ∧
      torusThickInvPhi (F p) = rotAngle2D (if isBeta then a_long else a_trans) torusBaseE0 ∧
      torusThickInvV (F p) = r • (if flipV then -σ else σ) ∧
      ‖torusThickInvV (F p)‖ = r := by
    intro p hmem
    obtain ⟨hq_lt, htw_lt, hr_lo, hr_hi⟩ := s24cSplice_rad_bounds hp hmem
    have hupos : 0 < ‖(euc4ToEuc2Prod p).1‖ := by linarith [hmem.1]
    set σ : Euc 2 := ‖(euc4ToEuc2Prod p).1‖⁻¹ • (euc4ToEuc2Prod p).1
    have hσ1 : ‖σ‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hupos.le), inv_mul_cancel₀ hupos.ne']
    have hdir1 : ‖(if flipV then -σ else σ)‖ = 1 := by cases flipV <;> simp [hσ1]
    set s := s24cAnnS p
    set τ := Real.smoothTransition s
    set ql := sgnSide * (q₀ + s * (q₁ - q₀))
    set tw := sgnW * δ_w * (euc4ToEuc2Prod p).2 0
    set a_long := s24cArcChord ql
    set a_trans := (1 - τ) * tw + τ * s24cArcChord tw
    set r := 1 + (r₀ + s * (r₁ - r₀)) + δ_r * (euc4ToEuc2Prod p).2 1
    have hql_le1 : |ql| ≤ 1 := by dsimp only [ql]; rw [abs_mul, hsgnSide_abs, one_mul]; exact hq_lt.le
    have htw_le1 : |tw| ≤ 1 := by
      dsimp only [tw]; rw [mul_assoc, abs_mul, hsgnW_abs, one_mul]; exact htw_lt.le
    have ha_long : |a_long| ≤ Real.pi / 3 := s24cArcChord_abs_le_pi_div_three hql_le1
    have ha_trans : |a_trans| ≤ Real.pi / 3 := by
      have h0 : 0 ≤ τ := Real.smoothTransition.nonneg _
      have h1 : τ ≤ 1 := Real.smoothTransition.le_one _
      have htw_pi : |tw| ≤ Real.pi / 3 := htw_le1.trans (by linarith [Real.pi_gt_three])
      have harc_pi : |s24cArcChord tw| ≤ Real.pi / 3 := s24cArcChord_abs_le_pi_div_three htw_le1
      dsimp only [a_trans]
      calc |(1 - τ) * tw + τ * s24cArcChord tw|
          ≤ |(1 - τ) * tw| + |τ * s24cArcChord tw| := abs_add_le _ _
        _ = (1 - τ) * |tw| + τ * |s24cArcChord tw| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg h0]
        _ ≤ (1 - τ) * (Real.pi / 3) + τ * (Real.pi / 3) :=
            add_le_add (mul_le_mul_of_nonneg_left htw_pi (by linarith)) (mul_le_mul_of_nonneg_left harc_pi h0)
        _ = Real.pi / 3 := by ring
    have hv_norm : ‖r • (if flipV then -σ else σ)‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), hdir1, mul_one]
    have hv0 : |(r • (if flipV then -σ else σ)) 0| < 2 :=
      (s24c_euc2_abs_apply_le _ 0).trans_lt (by rw [hv_norm]; linarith)
    have hv1 : |(r • (if flipV then -σ else σ)) 1| < 2 :=
      (s24c_euc2_abs_apply_le _ 1).trans_lt (by rw [hv_norm]; linarith)
    have hθ1 : ‖rotAngle2D (if isBeta then a_trans else a_long) torusBaseE0‖ = 1 := by
      rw [norm_rotAngle2D, norm_torusBaseE0]
    have hφ1 : ‖rotAngle2D (if isBeta then a_long else a_trans) torusBaseE0‖ = 1 := by
      rw [norm_rotAngle2D, norm_torusBaseE0]
    have hrec := torusThickInv_leftInverse_open hθ1 hφ1 hv0 hv1
    exact ⟨hrec.2.2.2, ha_long, ha_trans, hrec.1, hrec.2.1, hrec.2.2.1, by rw [hrec.2.2.1, hv_norm]⟩
  -- 1. `ContDiffOn ℝ ∞ F s24cAnnOpen`:
  have hF_cd : ContDiffOn ℝ ∞ F s24cAnnOpen := by
    intro p hmem
    apply ContDiffAt.contDiffWithinAt
    obtain ⟨hq_lt, htw_lt, _, _⟩ := s24cSplice_rad_bounds hp hmem
    have hune : (euc4ToEuc2Prod p).1 ≠ 0 := s24cAnnOpen_fst_ne_zero hmem
    have hu_cd : ContDiffAt ℝ ∞ (fun q : Euc4 => (euc4ToEuc2Prod q).1) p :=
      (contDiff_fst.comp contDiff_euc4ToEuc2Prod).contDiffAt
    have hw_cd : ContDiffAt ℝ ∞ (fun q : Euc4 => (euc4ToEuc2Prod q).2) p :=
      (contDiff_snd.comp contDiff_euc4ToEuc2Prod).contDiffAt
    have hw0_cd := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.comp p hw_cd
    have hw1_cd := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp p hw_cd
    have hunorm_cd := hu_cd.norm ℝ hune
    have hs_cd : ContDiffAt ℝ ∞ s24cAnnS p := contDiffAt_const.mul (hunorm_cd.sub contDiffAt_const)
    have hτ_cd : ContDiffAt ℝ ∞ (fun q => Real.smoothTransition (s24cAnnS q)) p :=
      Real.smoothTransition.contDiff.contDiffAt.comp p hs_cd
    have hql_cd : ContDiffAt ℝ ∞ (fun q => sgnSide * (q₀ + s24cAnnS q * (q₁ - q₀))) p :=
      contDiffAt_const.mul (contDiffAt_const.add (hs_cd.mul contDiffAt_const))
    have hql_lt2 : |sgnSide * (q₀ + s24cAnnS p * (q₁ - q₀))| < 2 := by
      rw [abs_mul, hsgnSide_abs, one_mul]; linarith
    have hal_cd : ContDiffAt ℝ ∞ (fun q => s24cArcChord (sgnSide * (q₀ + s24cAnnS q * (q₁ - q₀)))) p :=
      (s24cArcChord_contDiffAt hql_lt2).comp p hql_cd
    have htw_cd : ContDiffAt ℝ ∞ (fun q => sgnW * δ_w * (euc4ToEuc2Prod q).2 0) p :=
      contDiffAt_const.mul hw0_cd
    have htw_lt2 : |sgnW * δ_w * (euc4ToEuc2Prod p).2 0| < 2 := by
      rw [mul_assoc, abs_mul, hsgnW_abs, one_mul]; linarith
    have hat_cd : ContDiffAt ℝ ∞ (fun q =>
        (1 - Real.smoothTransition (s24cAnnS q)) * (sgnW * δ_w * (euc4ToEuc2Prod q).2 0) +
          Real.smoothTransition (s24cAnnS q) * s24cArcChord (sgnW * δ_w * (euc4ToEuc2Prod q).2 0)) p :=
      ((contDiffAt_const.sub hτ_cd).mul htw_cd).add
        (hτ_cd.mul ((s24cArcChord_contDiffAt htw_lt2).comp p htw_cd))
    have hσ_cd := (hunorm_cd.inv (norm_ne_zero_iff.mpr hune)).smul hu_cd
    have hdir_cd : ContDiffAt ℝ ∞ (fun q : Euc4 =>
        if flipV then -(‖(euc4ToEuc2Prod q).1‖⁻¹ • (euc4ToEuc2Prod q).1)
        else ‖(euc4ToEuc2Prod q).1‖⁻¹ • (euc4ToEuc2Prod q).1) p := by
      cases flipV
      · simpa using hσ_cd
      · simpa using hσ_cd.neg
    have hr_cd : ContDiffAt ℝ ∞ (fun q => 1 + (r₀ + s24cAnnS q * (r₁ - r₀)) + δ_r * (euc4ToEuc2Prod q).2 1) p :=
      (contDiffAt_const.add (contDiffAt_const.add (hs_cd.mul contDiffAt_const))).add (contDiffAt_const.mul hw1_cd)
    have hθ_cd : ContDiffAt ℝ ∞ (fun q =>
        rotAngle2D (if isBeta then
          (1 - Real.smoothTransition (s24cAnnS q)) * (sgnW * δ_w * (euc4ToEuc2Prod q).2 0) +
            Real.smoothTransition (s24cAnnS q) * s24cArcChord (sgnW * δ_w * (euc4ToEuc2Prod q).2 0)
          else s24cArcChord (sgnSide * (q₀ + s24cAnnS q * (q₁ - q₀)))) torusBaseE0) p := by
      cases isBeta
      · simpa using (s24c_contDiff_rotAngle2D_var torusBaseE0).contDiffAt.comp p hal_cd
      · simpa using (s24c_contDiff_rotAngle2D_var torusBaseE0).contDiffAt.comp p hat_cd
    have hφ_cd : ContDiffAt ℝ ∞ (fun q =>
        rotAngle2D (if isBeta then s24cArcChord (sgnSide * (q₀ + s24cAnnS q * (q₁ - q₀)))
          else (1 - Real.smoothTransition (s24cAnnS q)) * (sgnW * δ_w * (euc4ToEuc2Prod q).2 0) +
            Real.smoothTransition (s24cAnnS q) * s24cArcChord (sgnW * δ_w * (euc4ToEuc2Prod q).2 0)) torusBaseE0) p := by
      cases isBeta
      · simpa using (s24c_contDiff_rotAngle2D_var torusBaseE0).contDiffAt.comp p hat_cd
      · simpa using (s24c_contDiff_rotAngle2D_var torusBaseE0).contDiffAt.comp p hal_cd
    exact s24c_torusThickMap_comp_contDiffAt hθ_cd hφ_cd (hr_cd.smul hdir_cd)
  -- 2. Global injectivity on `cdx25B_annulus`:
  have hInj : Set.InjOn F cdx25B_annulus := fun p₁ hp₁ p₂ hp₂ hEq => by
    have hm₁ := cdx25B_annulus_subset_s24cAnnOpen hp₁
    have hm₂ := cdx25B_annulus_subset_s24cAnnOpen hp₂
    obtain ⟨_, hal₁, hat₁, hθ₁, hφ₁, hv₁, hvn₁⟩ := hInvRec p₁ hm₁
    obtain ⟨_, hal₂, hat₂, hθ₂, hφ₂, hv₂, hvn₂⟩ := hInvRec p₂ hm₂
    obtain ⟨hq₁, htw₁, hr₁_lo, _⟩ := s24cSplice_rad_bounds hp hm₁
    obtain ⟨hq₂, htw₂, hr₂_lo, _⟩ := s24cSplice_rad_bounds hp hm₂
    have hθeq : torusThickInvTheta (F p₁) = torusThickInvTheta (F p₂) := congrArg torusThickInvTheta hEq
    have hφeq : torusThickInvPhi (F p₁) = torusThickInvPhi (F p₂) := congrArg torusThickInvPhi hEq
    have hveq : torusThickInvV (F p₁) = torusThickInvV (F p₂) := congrArg torusThickInvV hEq
    have hrot_inj : ∀ {a b : ℝ}, |a| ≤ Real.pi / 3 → |b| ≤ Real.pi / 3 →
        rotAngle2D a torusBaseE0 = rotAngle2D b torusBaseE0 → a = b := fun {a b} ha hb h => by
      have hsp := congrArg (s24cSinProj torusBaseE0) h
      rw [s24cSinProj_rotAngle2D norm_torusBaseE0, s24cSinProj_rotAngle2D norm_torusBaseE0] at hsp
      have ha1 := congrArg Real.arcsin hsp
      rw [Real.arcsin_sin (by linarith [(abs_le.mp ha).1, Real.pi_pos]) (by linarith [(abs_le.mp ha).2, Real.pi_pos]),
        Real.arcsin_sin (by linarith [(abs_le.mp hb).1, Real.pi_pos]) (by linarith [(abs_le.mp hb).2, Real.pi_pos])] at ha1
      exact ha1
    have hlong_eq : s24cArcChord (sgnSide * (q₀ + s24cAnnS p₁ * (q₁ - q₀))) =
        s24cArcChord (sgnSide * (q₀ + s24cAnnS p₂ * (q₁ - q₀))) := by
      cases isBeta
      · rw [hθ₁, hθ₂] at hθeq; exact hrot_inj hal₁ hal₂ (by simpa using hθeq)
      · rw [hφ₁, hφ₂] at hφeq; exact hrot_inj hal₁ hal₂ (by simpa using hφeq)
    have htrans_eq : (1 - Real.smoothTransition (s24cAnnS p₁)) * (sgnW * δ_w * (euc4ToEuc2Prod p₁).2 0) +
        Real.smoothTransition (s24cAnnS p₁) * s24cArcChord (sgnW * δ_w * (euc4ToEuc2Prod p₁).2 0) =
        (1 - Real.smoothTransition (s24cAnnS p₂)) * (sgnW * δ_w * (euc4ToEuc2Prod p₂).2 0) +
        Real.smoothTransition (s24cAnnS p₂) * s24cArcChord (sgnW * δ_w * (euc4ToEuc2Prod p₂).2 0) := by
      cases isBeta
      · rw [hφ₁, hφ₂] at hφeq; exact hrot_inj hat₁ hat₂ (by simpa using hφeq)
      · rw [hθ₁, hθ₂] at hθeq; exact hrot_inj hat₁ hat₂ (by simpa using hθeq)
    have hs_eq : s24cAnnS p₁ = s24cAnnS p₂ := by
      have h1 : |sgnSide * (q₀ + s24cAnnS p₁ * (q₁ - q₀))| ≤ 2 := by
        rw [abs_mul, hsgnSide_abs, one_mul]; linarith
      have h2 : |sgnSide * (q₀ + s24cAnnS p₂ * (q₁ - q₀))| ≤ 2 := by
        rw [abs_mul, hsgnSide_abs, one_mul]; linarith
      have hqeq : sgnSide * (q₀ + s24cAnnS p₁ * (q₁ - q₀)) = sgnSide * (q₀ + s24cAnnS p₂ * (q₁ - q₀)) := by
        have hsin := congrArg (fun x => 2 * Real.sin (x / 2)) hlong_eq
        rwa [s24c_sin_arcChord_half h1, s24c_sin_arcChord_half h2] at hsin
      have hqeq' := mul_left_cancel₀ hsgnSide_ne hqeq
      have hmul : (s24cAnnS p₁ - s24cAnnS p₂) * (q₁ - q₀) = 0 := by linarith
      rcases mul_eq_zero.mp hmul with h | h
      · linarith
      · linarith [hp.hq1_lt]
    have hw0_eq : (euc4ToEuc2Prod p₁).2 0 = (euc4ToEuc2Prod p₂).2 0 := by
      rw [hs_eq] at htrans_eq
      set t₁ := sgnW * δ_w * (euc4ToEuc2Prod p₁).2 0
      set t₂ := sgnW * δ_w * (euc4ToEuc2Prod p₂).2 0
      set τ := Real.smoothTransition (s24cAnnS p₂)
      have h0 : 0 ≤ τ := Real.smoothTransition.nonneg _
      have h1 : τ ≤ 1 := Real.smoothTransition.le_one _
      have ht₁_in : t₁ ∈ Set.Ioo (-2 : ℝ) 2 := abs_lt.mp (by dsimp only [t₁]; rw [mul_assoc, abs_mul, hsgnW_abs, one_mul]; linarith)
      have ht₂_in : t₂ ∈ Set.Ioo (-2 : ℝ) 2 := abs_lt.mp (by dsimp only [t₂]; rw [mul_assoc, abs_mul, hsgnW_abs, one_mul]; linarith)
      have ht_eq : t₁ = t₂ := by
        rcases lt_trichotomy t₁ t₂ with hlt | heq | hgt
        · exfalso
          have harc := s24cArcChord_strictMonoOn ht₁_in ht₂_in hlt
          nlinarith
        · exact heq
        · exfalso
          have harc := s24cArcChord_strictMonoOn ht₂_in ht₁_in hgt
          nlinarith
      exact mul_left_cancel₀ (mul_ne_zero hsgnW_ne hp.hδw0.ne') ht_eq
    have hw1_eq : (euc4ToEuc2Prod p₁).2 1 = (euc4ToEuc2Prod p₂).2 1 := by
      have hnorm := congrArg norm hveq
      rw [hvn₁, hvn₂, hs_eq] at hnorm
      have hmul : δ_r * ((euc4ToEuc2Prod p₁).2 1 - (euc4ToEuc2Prod p₂).2 1) = 0 := by linarith
      rcases mul_eq_zero.mp hmul with h | h
      · linarith [hp.hδr0]
      · linarith
    have hw_eq : (euc4ToEuc2Prod p₁).2 = (euc4ToEuc2Prod p₂).2 := by
      ext i; fin_cases i
      · exact hw0_eq
      · exact hw1_eq
    have hu_norm_eq : ‖(euc4ToEuc2Prod p₁).1‖ = ‖(euc4ToEuc2Prod p₂).1‖ := by
      unfold s24cAnnS at hs_eq; linarith
    have hu_eq : (euc4ToEuc2Prod p₁).1 = (euc4ToEuc2Prod p₂).1 := by
      rw [hv₁, hv₂, hs_eq, hw1_eq] at hveq
      have hrpos : 0 < 1 + (r₀ + s24cAnnS p₂ * (r₁ - r₀)) + δ_r * (euc4ToEuc2Prod p₂).2 1 := by linarith
      have hdir_eq := smul_right_injective (Euc 2) hrpos.ne' hveq
      have hσ_eq : ‖(euc4ToEuc2Prod p₁).1‖⁻¹ • (euc4ToEuc2Prod p₁).1 =
          ‖(euc4ToEuc2Prod p₂).1‖⁻¹ • (euc4ToEuc2Prod p₂).1 := by
        cases flipV
        · simpa using hdir_eq
        · exact neg_injective (by simpa using hdir_eq)
      rw [hu_norm_eq] at hσ_eq
      have hu2_pos : 0 < ‖(euc4ToEuc2Prod p₂).1‖ := by linarith [hm₂.1]
      exact smul_right_injective (Euc 2) (inv_pos.mpr hu2_pos).ne' hσ_eq
    exact euc4ToEuc2Prod.injective (Prod.ext hu_eq hw_eq)
  -- 3. Bijective `fderiv ℝ F p` on `s24cAnnOpen` via direct triangular kernel = 0:
  have hBij : ∀ p ∈ s24cAnnOpen, Function.Bijective (fderiv ℝ F p) := fun p hmem => by
    have hinj_fd : Function.Injective (fderiv ℝ F p) := by
      rw [injective_iff_map_eq_zero]
      intro d hd
      obtain ⟨hdom, hal_pi, hat_pi, hθp, hφp, hvp, hvnp⟩ := hInvRec p hmem
      obtain ⟨hq_lt, htw_lt, hr_lo, _⟩ := s24cSplice_rad_bounds hp hmem
      have hF_da : DifferentiableAt ℝ F p :=
        (hF_cd.contDiffAt (s24cAnnOpen_isOpen.mem_nhds hmem)).differentiableAt (by simp)
      have hinv_cd : ContDiffAt ℝ ∞
          (fun q : Euc4 => (torusThickInvTheta q, torusThickInvPhi q, torusThickInvV q)) (F p) :=
        contDiffOn_torusThickInv.contDiffAt (isOpen_torusThickOpenDom.mem_nhds hdom)
      have hθ_da : DifferentiableAt ℝ torusThickInvTheta (F p) :=
        (contDiff_fst.contDiffAt.comp (F p) hinv_cd).differentiableAt (by simp)
      have hφ_da : DifferentiableAt ℝ torusThickInvPhi (F p) :=
        ((contDiff_fst.comp contDiff_snd).contDiffAt.comp (F p) hinv_cd).differentiableAt (by simp)
      have hv_da : DifferentiableAt ℝ torusThickInvV (F p) :=
        ((contDiff_snd.comp contDiff_snd).contDiffAt.comp (F p) hinv_cd).differentiableAt (by simp)
      have hune : (euc4ToEuc2Prod p).1 ≠ 0 := s24cAnnOpen_fst_ne_zero hmem
      have hu_cd : ContDiffAt ℝ ∞ (fun q : Euc4 => (euc4ToEuc2Prod q).1) p :=
        (contDiff_fst.comp contDiff_euc4ToEuc2Prod).contDiffAt
      have hw_cd : ContDiffAt ℝ ∞ (fun q : Euc4 => (euc4ToEuc2Prod q).2) p :=
        (contDiff_snd.comp contDiff_euc4ToEuc2Prod).contDiffAt
      have hw0_cd := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.comp p hw_cd
      have hw1_cd := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp p hw_cd
      have hunorm_cd := hu_cd.norm ℝ hune
      have hs_cd : ContDiffAt ℝ ∞ s24cAnnS p := contDiffAt_const.mul (hunorm_cd.sub contDiffAt_const)
      have hτ_cd : ContDiffAt ℝ ∞ (fun q => Real.smoothTransition (s24cAnnS q)) p :=
        Real.smoothTransition.contDiff.contDiffAt.comp p hs_cd
      let aLongFn : Euc4 → ℝ := fun q => s24cArcChord (sgnSide * (q₀ + s24cAnnS q * (q₁ - q₀)))
      let aTransFn : Euc4 → ℝ := fun q =>
        (1 - Real.smoothTransition (s24cAnnS q)) * (sgnW * δ_w * (euc4ToEuc2Prod q).2 0) +
          Real.smoothTransition (s24cAnnS q) * s24cArcChord (sgnW * δ_w * (euc4ToEuc2Prod q).2 0)
      let rFn : Euc4 → ℝ := fun q => 1 + (r₀ + s24cAnnS q * (r₁ - r₀)) + δ_r * (euc4ToEuc2Prod q).2 1
      have hql_lt2 : |sgnSide * (q₀ + s24cAnnS p * (q₁ - q₀))| < 2 := by
        rw [abs_mul, hsgnSide_abs, one_mul]; linarith
      have htw_lt2 : |sgnW * δ_w * (euc4ToEuc2Prod p).2 0| < 2 := by
        rw [mul_assoc, abs_mul, hsgnW_abs, one_mul]; linarith
      have hal_da : DifferentiableAt ℝ aLongFn p :=
        ((s24cArcChord_contDiffAt hql_lt2).comp p
          (contDiffAt_const.mul (contDiffAt_const.add (hs_cd.mul contDiffAt_const)))).differentiableAt (by simp)
      have hat_da : DifferentiableAt ℝ aTransFn p :=
        (((contDiffAt_const.sub hτ_cd).mul (contDiffAt_const.mul hw0_cd)).add
          (hτ_cd.mul ((s24cArcChord_contDiffAt htw_lt2).comp p (contDiffAt_const.mul hw0_cd)))).differentiableAt (by simp)
      -- Helper: `fderiv (sin ∘ f) p d = 0` with `|f p| ≤ π/3` implies `fderiv f p d = 0`!
      have hsin_zero : ∀ {f : Euc4 → ℝ}, DifferentiableAt ℝ f p → |f p| ≤ Real.pi / 3 →
          fderiv ℝ (fun q => Real.sin (f q)) p d = 0 → fderiv ℝ f p d = 0 := fun {f} hf hpi h0 => by
        have hcomp := (Real.hasDerivAt_sin (f p)).comp_hasFDerivAt p hf.hasFDerivAt
        have hev := congrArg (fun L' : Euc4 →L[ℝ] ℝ => L' d) hcomp.fderiv
        rw [h0] at hev
        simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply, smul_eq_mul] at hev
        have hcos : 0 < Real.cos (f p) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.mp hpi).1, Real.pi_pos],
            by linarith [(abs_le.mp hpi).2, Real.pi_pos]⟩
        rcases mul_eq_zero.mp hev.symm with h | h
        · linarith
        · exact h
      -- Step A: `fderiv aLongFn p d = 0` and `fderiv aTransFn p d = 0`:
      have hsin_θ : fderiv ℝ (fun q => s24cSinProj torusBaseE0 (torusThickInvTheta (F q))) p d = 0 := by
        have h1 : DifferentiableAt ℝ (s24cSinProj torusBaseE0 ∘ torusThickInvTheta) (F p) :=
          ((s24c_contDiff_sinProj torusBaseE0).differentiable (by simp) _).comp (F p) hθ_da
        change fderiv ℝ ((s24cSinProj torusBaseE0 ∘ torusThickInvTheta) ∘ F) p d = 0
        rw [fderiv_comp p h1 hF_da, ContinuousLinearMap.comp_apply, hd, map_zero]
      have hsin_φ : fderiv ℝ (fun q => s24cSinProj torusBaseE0 (torusThickInvPhi (F q))) p d = 0 := by
        have h1 : DifferentiableAt ℝ (s24cSinProj torusBaseE0 ∘ torusThickInvPhi) (F p) :=
          ((s24c_contDiff_sinProj torusBaseE0).differentiable (by simp) _).comp (F p) hφ_da
        change fderiv ℝ ((s24cSinProj torusBaseE0 ∘ torusThickInvPhi) ∘ F) p d = 0
        rw [fderiv_comp p h1 hF_da, ContinuousLinearMap.comp_apply, hd, map_zero]
      have hev_θ : (fun q => s24cSinProj torusBaseE0 (torusThickInvTheta (F q))) =ᶠ[𝓝 p]
          fun q => Real.sin (if isBeta then aTransFn q else aLongFn q) := by
        filter_upwards [s24cAnnOpen_isOpen.mem_nhds hmem] with q hq
        rw [(hInvRec q hq).2.2.2.1, s24cSinProj_rotAngle2D norm_torusBaseE0]
      have hev_φ : (fun q => s24cSinProj torusBaseE0 (torusThickInvPhi (F q))) =ᶠ[𝓝 p]
          fun q => Real.sin (if isBeta then aLongFn q else aTransFn q) := by
        filter_upwards [s24cAnnOpen_isOpen.mem_nhds hmem] with q hq
        rw [(hInvRec q hq).2.2.2.2.1, s24cSinProj_rotAngle2D norm_torusBaseE0]
      rw [hev_θ.fderiv_eq] at hsin_θ
      rw [hev_φ.fderiv_eq] at hsin_φ
      have hfd_long : fderiv ℝ aLongFn p d = 0 := by
        cases isBeta
        · exact hsin_zero hal_da hal_pi (by simpa using hsin_θ)
        · exact hsin_zero hal_da hal_pi (by simpa using hsin_φ)
      have hfd_trans : fderiv ℝ aTransFn p d = 0 := by
        cases isBeta
        · exact hsin_zero hat_da hat_pi (by simpa using hsin_φ)
        · exact hsin_zero hat_da hat_pi (by simpa using hsin_θ)
      -- Step B: `fderiv s24cAnnS p d = 0` and `fderiv (‖u‖) p d = 0`:
      have hfd_s : fderiv ℝ s24cAnnS p d = 0 := by
        have hql_has : HasFDerivAt (fun q => sgnSide * (q₀ + s24cAnnS q * (q₁ - q₀)))
            ((sgnSide * (q₁ - q₀)) • fderiv ℝ s24cAnnS p) p := by
          have h1 := ((hs_cd.differentiableAt (by simp)).hasFDerivAt.mul_const (q₁ - q₀)).const_add q₀
          have h2 := h1.const_mul sgnSide
          convert h2 using 1
          ext v; simp; ring
        have hcomp := (s24cArcChord_hasDerivAt hql_lt2).comp_hasFDerivAt p hql_has
        have hev := congrArg (fun L' : Euc4 →L[ℝ] ℝ => L' d) hcomp.fderiv
        change fderiv ℝ aLongFn p d = _ at hev
        rw [hfd_long] at hev
        simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply, smul_eq_mul] at hev
        have hd_ge := s24cArcChord_deriv_ge_one hql_lt2
        have hc_ne : 1 / Real.sqrt (1 - (sgnSide * (q₀ + s24cAnnS p * (q₁ - q₀)) / 2) ^ 2) *
            (sgnSide * (q₁ - q₀)) ≠ 0 :=
          mul_ne_zero (by linarith) (mul_ne_zero hsgnSide_ne (by linarith [hp.hq1_lt]))
        have hmul : (1 / Real.sqrt (1 - (sgnSide * (q₀ + s24cAnnS p * (q₁ - q₀)) / 2) ^ 2) *
            (sgnSide * (q₁ - q₀))) * fderiv ℝ s24cAnnS p d = 0 := by linarith
        exact (mul_eq_zero.mp hmul).resolve_left hc_ne
      have hfd_unorm : fderiv ℝ (fun q : Euc4 => ‖(euc4ToEuc2Prod q).1‖) p d = 0 := by
        have hs_has : HasFDerivAt s24cAnnS ((2 : ℝ) • fderiv ℝ (fun q : Euc4 => ‖(euc4ToEuc2Prod q).1‖) p) p := by
          simpa using ((hunorm_cd.differentiableAt (by simp)).hasFDerivAt.sub (hasFDerivAt_const (1 : ℝ) p)).const_mul (2 : ℝ)
        have hev := congrArg (fun L' : Euc4 →L[ℝ] ℝ => L' d) hs_has.fderiv
        rw [hfd_s] at hev
        simp only [ContinuousLinearMap.smul_apply, smul_eq_mul] at hev
        linarith
      -- Step C: `d_w0 = 0` from `fderiv aTransFn p d = 0` and `fderiv s24cAnnS p d = 0`:
      have hfd_τ : fderiv ℝ (fun q => Real.smoothTransition (s24cAnnS q)) p d = 0 := by
        have hcomp := ((Real.smoothTransition.contDiff (n := ∞)).differentiable (by simp)
          (s24cAnnS p)).hasDerivAt.comp_hasFDerivAt p (hs_cd.differentiableAt (by simp)).hasFDerivAt
        have hev := congrArg (fun L' : Euc4 →L[ℝ] ℝ => L' d) hcomp.fderiv
        simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply,
          smul_eq_mul, hfd_s, mul_zero] at hev
        exact hev
      have hdw0 : (euc4ToEuc2Prod d).2 0 = 0 := by
        have hw0_has : HasFDerivAt (fun q : Euc4 => (euc4ToEuc2Prod q).2 0)
            ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp euc4SndCLM) p :=
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp euc4SndCLM).hasFDerivAt
        have htw_has : HasFDerivAt (fun q : Euc4 => sgnW * δ_w * (euc4ToEuc2Prod q).2 0)
            ((sgnW * δ_w) • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp euc4SndCLM)) p :=
          hw0_has.const_mul (sgnW * δ_w)
        have harc_has := (s24cArcChord_hasDerivAt htw_lt2).comp_hasFDerivAt p htw_has
        have h1_has := ((hasFDerivAt_const (1 : ℝ) p).sub (hτ_cd.differentiableAt (by simp)).hasFDerivAt).mul htw_has
        have h2_has := (hτ_cd.differentiableAt (by simp)).hasFDerivAt.mul harc_has
        have htot := (h1_has.add h2_has).fderiv
        have hev := congrArg (fun L' : Euc4 →L[ℝ] ℝ => L' d) htot
        change fderiv ℝ aTransFn p d = _ at hev
        rw [hfd_trans] at hev
        simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
          ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.zero_apply,
          smul_eq_mul, hfd_τ, neg_zero, zero_mul, sub_zero, zero_add, add_zero] at hev
        change 0 = (1 - Real.smoothTransition (s24cAnnS p)) * (sgnW * δ_w * (euc4ToEuc2Prod d).2 0) +
          Real.smoothTransition (s24cAnnS p) * (1 / Real.sqrt (1 - (sgnW * δ_w * (euc4ToEuc2Prod p).2 0 / 2) ^ 2) *
            (sgnW * δ_w * (euc4ToEuc2Prod d).2 0)) at hev
        have hfac : ((1 - Real.smoothTransition (s24cAnnS p)) +
            Real.smoothTransition (s24cAnnS p) * (1 / Real.sqrt (1 - (sgnW * δ_w * (euc4ToEuc2Prod p).2 0 / 2) ^ 2))) *
            (sgnW * δ_w) * (euc4ToEuc2Prod d).2 0 = 0 := by linarith
        have hwt_ge1 : 1 ≤ (1 - Real.smoothTransition (s24cAnnS p)) +
            Real.smoothTransition (s24cAnnS p) * (1 / Real.sqrt (1 - (sgnW * δ_w * (euc4ToEuc2Prod p).2 0 / 2) ^ 2)) := by
          have h0 := Real.smoothTransition.nonneg (s24cAnnS p)
          have hd1 := s24cArcChord_deriv_ge_one htw_lt2
          nlinarith
        have hne : ((1 - Real.smoothTransition (s24cAnnS p)) +
            Real.smoothTransition (s24cAnnS p) * (1 / Real.sqrt (1 - (sgnW * δ_w * (euc4ToEuc2Prod p).2 0 / 2) ^ 2))) *
            (sgnW * δ_w) ≠ 0 :=
          mul_ne_zero (by linarith) (mul_ne_zero hsgnW_ne hp.hδw0.ne')
        exact (mul_eq_zero.mp hfac).resolve_left hne
      -- Step D: `d_w1 = 0` from `fderiv (‖torusThickInvV ∘ F‖) p d = 0`:
      have hfd_v0 : fderiv ℝ (torusThickInvV ∘ F) p d = 0 := by
        rw [fderiv_comp p hv_da hF_da, ContinuousLinearMap.comp_apply, hd, map_zero]
      have hvne : torusThickInvV (F p) ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hvnp; linarith
      have hfd_vnorm : fderiv ℝ (fun q => ‖torusThickInvV (F q)‖) p d = 0 := by
        have hnd : DifferentiableAt ℝ (norm : Euc 2 → ℝ) (torusThickInvV (F p)) :=
          (contDiffAt_id.norm ℝ hvne).differentiableAt (by simp)
        change fderiv ℝ (norm ∘ (torusThickInvV ∘ F)) p d = 0
        rw [fderiv_comp p hnd (hv_da.comp p hF_da), ContinuousLinearMap.comp_apply, hfd_v0, map_zero]
      have hev_vnorm : (fun q => ‖torusThickInvV (F q)‖) =ᶠ[𝓝 p] rFn := by
        filter_upwards [s24cAnnOpen_isOpen.mem_nhds hmem] with q hq
        exact (hInvRec q hq).2.2.2.2.2.2
      rw [hev_vnorm.fderiv_eq] at hfd_vnorm
      have hdw1 : (euc4ToEuc2Prod d).2 1 = 0 := by
        have hw1_has : HasFDerivAt (fun q : Euc4 => (euc4ToEuc2Prod q).2 1)
            ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp euc4SndCLM) p :=
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp euc4SndCLM).hasFDerivAt
        have hr_has : HasFDerivAt rFn
            ((r₁ - r₀) • fderiv ℝ s24cAnnS p + δ_r • ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp euc4SndCLM)) p := by
          have h1 := (hasFDerivAt_const (1 : ℝ) p).add
            ((hasFDerivAt_const r₀ p).add ((hs_cd.differentiableAt (by simp)).hasFDerivAt.mul_const (r₁ - r₀)))
          have h2 := h1.add (hw1_has.const_mul δ_r)
          convert h2 using 1
          ext v; simp; ring
        have hev := congrArg (fun L' : Euc4 →L[ℝ] ℝ => L' d) hr_has.fderiv
        rw [hfd_vnorm] at hev
        simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
          ContinuousLinearMap.comp_apply, smul_eq_mul, hfd_s, mul_zero, zero_add] at hev
        change 0 = δ_r * (euc4ToEuc2Prod d).2 1 at hev
        exact (mul_eq_zero.mp hev.symm).resolve_left hp.hδr0.ne'
      -- Step E: `d_u = 0` from `fderiv (torusThickInvV ∘ F) p d = 0`:
      have hdu : (euc4ToEuc2Prod d).1 = 0 := by
        let scFn : Euc4 → ℝ := fun q => (if flipV then (-1 : ℝ) else 1) * (rFn q * ‖(euc4ToEuc2Prod q).1‖⁻¹)
        have hev_v : (torusThickInvV ∘ F) =ᶠ[𝓝 p] fun q => scFn q • (euc4ToEuc2Prod q).1 := by
          filter_upwards [s24cAnnOpen_isOpen.mem_nhds hmem] with q hq
          change torusThickInvV (F q) = _
          rw [(hInvRec q hq).2.2.2.2.2.1]
          dsimp only [scFn, rFn]
          cases flipV
          · simp [smul_smul]
          · simp [smul_neg, neg_smul, smul_smul]
        have hr_da : DifferentiableAt ℝ rFn p :=
          ((contDiffAt_const.add (contDiffAt_const.add (hs_cd.mul contDiffAt_const))).add
            (contDiffAt_const.mul hw1_cd)).differentiableAt (by simp)
        have hsc_da : DifferentiableAt ℝ scFn p :=
          (hr_da.mul ((hunorm_cd.inv (norm_ne_zero_iff.mpr hune)).differentiableAt (by simp))).const_mul _
        have hfd_sc : fderiv ℝ scFn p d = 0 := by
          have hinv_has : HasFDerivAt (fun q : Euc4 => ‖(euc4ToEuc2Prod q).1‖⁻¹)
              ((-(‖(euc4ToEuc2Prod p).1‖ ^ 2)⁻¹) • fderiv ℝ (fun q : Euc4 => ‖(euc4ToEuc2Prod q).1‖) p) p := by
            have h1 := (hasDerivAt_inv (norm_ne_zero_iff.mpr hune)).comp_hasFDerivAt p
              (hunorm_cd.differentiableAt (by simp)).hasFDerivAt
            convert h1 using 1
            ext v; simp
          have hmul_has := (hr_da.hasFDerivAt.mul hinv_has).const_mul (if flipV then (-1 : ℝ) else 1)
          have hev := congrArg (fun L' : Euc4 →L[ℝ] ℝ => L' d) hmul_has.fderiv
          rw [hfd_vnorm] at hev
          simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
            smul_eq_mul, hfd_unorm, mul_zero, zero_mul, add_zero] at hev
          exact hev
        have hsm := (hsc_da.hasFDerivAt.smul euc4FstCLM.hasFDerivAt).fderiv
        have hev := congrArg (fun L' : Euc4 →L[ℝ] Euc 2 => L' d) (hev_v.fderiv_eq.trans hsm)
        rw [hfd_v0] at hev
        simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.smul_apply, hfd_sc, zero_smul, zero_add] at hev
        have hsc_ne : scFn p ≠ 0 := by
          dsimp only [scFn, rFn]
          have hsgn : (if flipV then (-1 : ℝ) else 1) ≠ 0 := by cases flipV <;> norm_num
          exact mul_ne_zero hsgn (mul_ne_zero (by linarith) (inv_ne_zero (norm_ne_zero_iff.mpr hune)))
        exact smul_right_injective (Euc 2) hsc_ne (hev.symm.trans (smul_zero _).symm)
      have hdw : (euc4ToEuc2Prod d).2 = 0 := by ext i; fin_cases i <;> [exact hdw0; exact hdw1]
      exact euc4ToEuc2Prod.injective (Prod.ext hdu hdw)
    exact ⟨hinj_fd, LinearMap.injective_iff_surjective.mp hinj_fd⟩
  refine ⟨{
    U := s24cAnnOpen
    F := F
    hU := s24cAnnOpen_isOpen
    hSub := cdx25B_annulus_subset_s24cAnnOpen
    hcd := contMDiffOn_iff_contDiffOn.mpr hF_cd
    hbij := fun p hp => by simpa [chartAt, Function.comp_def] using hBij p hp
    hinj := hInj }, rfl, rfl, ?_, ?_, ?_⟩
  · intro q
    have hq1 : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have hs0 : s24cAnnS (handleToEuc4 q.1) = 0 := s24cAnnS_handle q
    have hτ0 : Real.smoothTransition (0 : ℝ) = 0 := Real.smoothTransition.zero_of_nonpos le_rfl
    dsimp only [F, s24cTorusToChordSpliceMap]
    rw [hs0, hτ0]
    simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hq1, inv_one, one_smul, zero_mul,
      add_zero, sub_zero, one_mul, zero_add]
  · intro q
    have hq1 : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have hs1 : s24cAnnS (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = 1 := s24cAnnS_outer q
    have hτ1 : Real.smoothTransition (1 : ℝ) = 1 := Real.smoothTransition.one_of_one_le le_rfl
    have hσ : ‖(3 / 2 : ℝ) • q.1.1.1‖⁻¹ • ((3 / 2 : ℝ) • q.1.1.1) = q.1.1.1 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), hq1, mul_one, smul_smul,
        inv_mul_cancel₀ (by norm_num), one_smul]
    have hq1_le2 : |sgnSide * q₁| ≤ 2 := by
      rw [abs_mul, hsgnSide_abs, one_mul, abs_of_pos (by linarith [hp.hq1_gt])]; linarith [hp.hq1_lt, hp.hq0_le]
    have hw0_le : |sgnW * δ_w * q.1.2.1 0| ≤ 2 := by
      rw [mul_assoc, abs_mul, hsgnW_abs, one_mul, abs_mul, abs_of_pos hp.hδw0]
      have h1 : |q.1.2.1 0| ≤ 1 := (s24c_euc2_abs_apply_le _ 0).trans (mem_closedBall_zero_iff.mp q.1.2.2)
      nlinarith [hp.hδw0, hp.hδw_le]
    dsimp only [F, s24cTorusToChordSpliceMap]
    rw [hs1, hτ1]
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4, hσ, one_mul, add_sub_cancel, sub_self, zero_mul, zero_add]
    unfold torusChordMap
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    cases isBeta
    · simp only [Bool.false_eq_true, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [s24c_rotAngle2D_arcChord hq1_le2, s24c_rotAngle2D_arcChord hw0_le]
    · simp only [↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [s24c_rotAngle2D_arcChord hq1_le2, s24c_rotAngle2D_arcChord hw0_le]
  · intro z hz
    have hmem := cdx25B_annulus_subset_s24cAnnOpen hz
    obtain ⟨hdom, hal_pi, hat_pi, hθ, hφ, _, hvn⟩ := hInvRec z hmem
    obtain ⟨hq_lt, _, hr_lo, hr_hi⟩ := s24cSplice_rad_bounds hp hmem
    have hs0 : 0 ≤ s24cAnnS z := by unfold s24cAnnS; linarith [hz.1]
    have hs1 : s24cAnnS z ≤ 1 := by unfold s24cAnnS; linarith [hz.2.1]
    have hw1 : |(euc4ToEuc2Prod z).2 1| ≤ 1 := (s24c_euc2_abs_apply_le _ 1).trans hz.2.2
    have hr_band_lo : 1 + min r₀ r₁ - δ_r ≤ 1 + (r₀ + s24cAnnS z * (r₁ - r₀)) + δ_r * (euc4ToEuc2Prod z).2 1 := by
      rcases le_total r₀ r₁ with hle | hle
      · rw [min_eq_left hle]; nlinarith [(abs_le.mp hw1).1, hp.hδr0]
      · rw [min_eq_right hle]; nlinarith [(abs_le.mp hw1).1, hp.hδr0]
    have hr_band_hi : 1 + (r₀ + s24cAnnS z * (r₁ - r₀)) + δ_r * (euc4ToEuc2Prod z).2 1 ≤ 1 + max r₀ r₁ + δ_r := by
      rcases le_total r₀ r₁ with hle | hle
      · rw [max_eq_right hle]; nlinarith [(abs_le.mp hw1).2, hp.hδr0]
      · rw [max_eq_left hle]; nlinarith [(abs_le.mp hw1).2, hp.hδr0]
    have hql_ge : q₁ ≤ |sgnSide * (q₀ + s24cAnnS z * (q₁ - q₀))| := by
      rw [abs_mul, hsgnSide_abs, one_mul, abs_of_pos (by nlinarith [hp.hq1_gt, hp.hq1_lt])]
      nlinarith [hp.hq1_lt]
    have hql_le2 : |sgnSide * (q₀ + s24cAnnS z * (q₁ - q₀))| ≤ 2 := by
      rw [abs_mul, hsgnSide_abs, one_mul]; linarith
    have hlong_dist : q₁ ≤ ‖rotAngle2D (s24cArcChord (sgnSide * (q₀ + s24cAnnS z * (q₁ - q₀)))) torusBaseE0 -
        torusBaseE0‖ := by
      rw [s24c_rotAngle2D_arcChord hql_le2, s24c_norm_chordS1_sub_e0 hql_le2]; exact hql_ge
    refine ⟨hdom, hvn ▸ hr_band_lo, hvn ▸ hr_band_hi, hvn ▸ hr_lo, hvn ▸ hr_hi, ?_, ?_, ?_⟩
    · rw [hθ, hφ]
      cases isBeta
      · simp only [Bool.false_eq_true, ↓reduceIte]
        nlinarith [hlong_dist, hp.hq1_gt, sq_nonneg ‖rotAngle2D ((1 - Real.smoothTransition (s24cAnnS z)) *
          (sgnW * δ_w * (euc4ToEuc2Prod z).2 0) + Real.smoothTransition (s24cAnnS z) *
          s24cArcChord (sgnW * δ_w * (euc4ToEuc2Prod z).2 0)) torusBaseE0 - torusBaseE0‖]
      · simp only [↓reduceIte]
        nlinarith [hlong_dist, hp.hq1_gt, sq_nonneg ‖rotAngle2D ((1 - Real.smoothTransition (s24cAnnS z)) *
          (sgnW * δ_w * (euc4ToEuc2Prod z).2 0) + Real.smoothTransition (s24cAnnS z) *
          s24cArcChord (sgnW * δ_w * (euc4ToEuc2Prod z).2 0)) torusBaseE0 - torusBaseE0‖]
    · rw [hθ]
      cases isBeta
      · exact s24c_rotAngle2D_ne_antiE0_of_abs_lt_pi (by linarith [hal_pi, Real.pi_pos])
      · exact s24c_rotAngle2D_ne_antiE0_of_abs_lt_pi (by linarith [hat_pi, Real.pi_pos])
    · rw [hφ]
      cases isBeta
      · exact s24c_rotAngle2D_ne_antiE0_of_abs_lt_pi (by linarith [hat_pi, Real.pi_pos])
      · exact s24c_rotAngle2D_ne_antiE0_of_abs_lt_pi (by linarith [hal_pi, Real.pi_pos])

end AngleToChordSplice

/-! ## Section 2: Cardinal Torus-Exterior Route into `torusChordMap` Seam Collar -/

section CardinalRouteToSeam

private lemma s24c_norm_rotAngle2D_sub_e0_ge_of_abs {α : ℝ} (hlo : 2 / 5 ≤ |α|) (hhi : |α| ≤ Real.pi) :
    (1 / 4 : ℝ) < ‖rotAngle2D α torusBaseE0 - torusBaseE0‖ := by
  have hsq : ‖rotAngle2D α torusBaseE0 - torusBaseE0‖ ^ 2 = (2 * Real.sin (|α| / 2)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, rotAngle2D_torusBaseE0]
    simp only [Fin.isValue, PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs, sub_zero]
    have hcos : Real.cos α = 1 - 2 * Real.sin (|α| / 2) ^ 2 := by
      rw [← Real.cos_abs α, show |α| = 2 * (|α| / 2) by ring, Real.cos_two_mul']
    have hsc := Real.sin_sq_add_cos_sq α
    nlinarith [hcos, hsc]
  have hsin_ge : 2 / Real.pi * (|α| / 2) ≤ Real.sin (|α| / 2) :=
    Real.mul_le_sin (by linarith [abs_nonneg α]) (by linarith)
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have h2sin : (1 / 4 : ℝ) < 2 * Real.sin (|α| / 2) := by
    have h1 : (2 : ℝ) * (2 / Real.pi * (|α| / 2)) = 2 * |α| / Real.pi := by ring
    have h2 : (1 / 4 : ℝ) < 2 * |α| / Real.pi := by
      rw [lt_div_iff₀ Real.pi_pos]; linarith
    linarith
  nlinarith [norm_nonneg (rotAngle2D α torusBaseE0 - torusBaseE0)]

/-- **Cardinal Torus-Exterior Route to Seam Collar (`s24c_torusCardinalBRouteToSeam4D`)**:
Joins `s24c_torusStraightTube4D` along `β = 0` from `(α_start, 0)` (with `s24cArcChord q₀ < α_start ≤ 3 / 2`)
down to `(s24cArcChord q₀, 0)` (shifting radial layer `r_start → r_layer`) WITH `s24c_torusToChordSplice4D`
into exact `torusChordMap (WithLp.toLp 2 ![q₁, sgnW * δ_w * w 0], (1 + r_layer + δ_r * w 1) • ±σ)`!
Every point stays in the outer shell `1 < ‖v‖ < 9/8` (disjoint from `modelPuncturedTorus4D`),
outside the puncture hole (`‖θ - e₀‖² + ‖φ - e₀‖² > 1/16`), and off BOTH `basisA` and `basisB`! -/
theorem s24c_torusCardinalBRouteToSeam4D
    {α_start q₀ q₁ r_start r_layer δ_w δ_r : ℝ}
    (hq1_gt : (1 / 4 : ℝ) < q₁) (hq1_lt : q₁ < q₀) (hq0_ge : 1 / 2 ≤ q₀) (hq0_le : q₀ ≤ 3 / 4)
    (hα_lo : s24cArcChord q₀ < α_start) (hα_hi : α_start ≤ 3 / 2)
    (hδw0 : 0 < δ_w) (hδw_le : δ_w ≤ 1 / 16)
    (hr0 : 0 < r_start) (hr1 : 0 < r_layer) (hδr0 : 0 < δ_r)
    (hδr_lo : 2 * δ_r + (1 / 10 : ℝ) * |r_layer - r_start| < min r_start r_layer)
    (hδr_hi : max r_start r_layer + 2 * δ_r + (1 / 10 : ℝ) * |r_layer - r_start| < 1 / 8)
    (flipW0 flipV : Bool) :
    ∃ A : Cdx25B2RegularAnnulus Euc4,
      (∀ q : attachingRegion,
        A.F (handleToEuc4 q.1) =
          torusThickMap
            (rotAngle2D α_start torusBaseE0)
            (rotAngle2D ((if flipW0 then (1 : ℝ) else -1) * δ_w * q.1.2.1 0) torusBaseE0)
            ((1 + r_start + δ_r * q.1.2.1 1) • (if flipV then -q.1.1.1 else q.1.1.1))) ∧
      (∀ q : attachingRegion,
        A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          torusChordMap (euc2ProdToEuc4
            (WithLp.toLp 2 ![q₁, (if flipW0 then (1 : ℝ) else -1) * δ_w * q.1.2.1 0],
             (1 + r_layer + δ_r * q.1.2.1 1) • (if flipV then -q.1.1.1 else q.1.1.1)))) ∧
      (∀ z ∈ cdx25B_annulus,
        A.F z ∈ torusThickOpenDom ∧
        1 < ‖torusThickInvV (A.F z)‖ ∧ ‖torusThickInvV (A.F z)‖ < 9 / 8 ∧
        (1 / 16 : ℝ) < ‖torusThickInvTheta (A.F z) - torusBaseE0‖ ^ 2 +
          ‖torusThickInvPhi (A.F z) - torusBaseE0‖ ^ 2 ∧
        torusThickInvTheta (A.F z) ≠ torusAntiE0 ∧
        torusThickInvPhi (A.F z) ≠ torusAntiE0) := by
  set α₁ := s24cArcChord q₀
  have hα1_lo : 2 / 5 < α₁ := by
    dsimp only [α₁, s24cArcChord]
    have hq_ge : 1 / 4 ≤ q₀ / 2 := by linarith
    have hsin_lt : Real.sin (1 / 5 : ℝ) < 1 / 4 := by
      have h1 : Real.sin (1 / 5 : ℝ) ≤ 1 / 5 := Real.sin_le (by norm_num)
      linarith
    have hlt : (1 / 5 : ℝ) < Real.arcsin (q₀ / 2) := by
      rw [← Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_gt_three])]
      exact Real.arcsin_lt_arcsin (by linarith [Real.neg_one_le_sin (1 / 5)]) (lt_of_lt_of_le hsin_lt hq_ge)
        (by linarith)
    linarith
  have hα1_hi : α₁ ≤ Real.pi / 3 := by
    have h := s24cArcChord_abs_le_pi_div_three (by rw [abs_of_pos (by linarith)]; linarith)
    exact (abs_le.mp h).2
  -- Leg 1: `s24c_torusStraightTube4D` from `(α_start, 0)` to `(α₁, 0)` shifting `r_start → r_layer`:
  have hlen : 0 < α_start - α₁ := by linarith
  have hp1 : S24CTorusStraightParams α_start 0 α₁ 0 r_start r_layer δ_w δ_r := {
    hLen := by positivity
    hδw0 := hδw0
    hAng_α := by
      have hsq : Real.sqrt ((α₁ - α_start) ^ 2 + (0 - 0) ^ 2) = α_start - α₁ := by
        rw [sub_self, zero_pow two_ne_zero, add_zero, show (α₁ - α_start) ^ 2 = (α_start - α₁) ^ 2 by ring,
          Real.sqrt_sq hlen.le]
      rw [hsq, sub_self, neg_zero, zero_div, abs_zero, mul_zero, add_zero]
      rw [abs_of_neg (by linarith), neg_sub]
      have hpi := Real.pi_gt_three
      linarith
    hAng_β := by
      have hsq : Real.sqrt ((α₁ - α_start) ^ 2 + (0 - 0) ^ 2) = α_start - α₁ := by
        rw [sub_self, zero_pow two_ne_zero, add_zero, show (α₁ - α_start) ^ 2 = (α_start - α₁) ^ 2 by ring,
          Real.sqrt_sq hlen.le]
      rw [hsq, sub_self, abs_zero, mul_zero, zero_add]
      have hdiv : |(α₁ - α_start) / (α_start - α₁)| = 1 := by
        rw [show α₁ - α_start = -(α_start - α₁) by ring, neg_div, div_self hlen.ne', abs_neg, abs_one]
      rw [hdiv, mul_one]
      linarith [Real.pi_gt_three]
    hr0 := hr0
    hr1 := hr1
    hδr0 := hδr0
    hδr_lo := hδr_lo
    hδr_hi := hδr_hi }
  obtain ⟨A₁, _, hA1F, _, hA1_v⟩ := s24c_torusStraightTube4D hp1 flipW0 flipV
  -- Leg 2: `s24c_torusToChordSplice4D` from `q₀` to `q₁` at constant layer `r_layer` with `flipW0' = !flipW0`:
  have hp2 : S24CTorusToChordSpliceParams q₀ q₁ r_layer r_layer δ_w δ_r := {
    hq1_gt := hq1_gt
    hq1_lt := hq1_lt
    hq0_le := hq0_le
    hδw0 := hδw0
    hδw_le := by linarith
    hr0 := hr1
    hr1 := hr1
    hδr0 := hδr0
    hδr_lo := by
      rw [sub_self, abs_zero, mul_zero, add_zero, min_self]
      have h1 := lt_of_lt_of_le hδr_lo (min_le_right r_start r_layer)
      linarith [abs_nonneg (r_layer - r_start)]
    hδr_hi := by
      rw [sub_self, abs_zero, mul_zero, add_zero, max_self]
      have h1 := lt_of_le_of_lt (add_le_add_right (le_max_right r_start r_layer) _)
        (show max r_start r_layer + 2 * δ_r < 1 / 8 by linarith [abs_nonneg (r_layer - r_start)])
      exact h1 }
  obtain ⟨A₂, _, hA2F, hA2_in, hA2_out, hA2_bd⟩ :=
    s24c_torusToChordSplice4D false false hp2 (!flipW0) flipV
  have hsgn_not : (if !flipW0 then (-1 : ℝ) else 1) = if flipW0 then 1 else -1 := by cases flipW0 <;> simp
  have hsqrt_len : Real.sqrt ((α₁ - α_start) ^ 2 + (0 - 0) ^ 2) = α_start - α₁ := by
    rw [sub_self, zero_pow two_ne_zero, add_zero, show (α₁ - α_start) ^ 2 = (α_start - α₁) ^ 2 by ring,
      Real.sqrt_sq hlen.le]
  have hdiv_neg : (α₁ - α_start) / (α_start - α₁) = -1 := by
    rw [show α₁ - α_start = -(α_start - α₁) by ring, neg_div, div_self hlen.ne']
  -- Exact Leg-1 image & `torusThickInv` characterization on `cdx25B_annulus`:
  have hA1_safe : ∀ z ∈ cdx25B_annulus,
      A₁.F z ∈ torusThickOpenDom ∧
      1 < ‖torusThickInvV (A₁.F z)‖ ∧ ‖torusThickInvV (A₁.F z)‖ < 9 / 8 ∧
      (1 / 16 : ℝ) < ‖torusThickInvTheta (A₁.F z) - torusBaseE0‖ ^ 2 +
        ‖torusThickInvPhi (A₁.F z) - torusBaseE0‖ ^ 2 ∧
      torusThickInvTheta (A₁.F z) ≠ torusAntiE0 ∧
      torusThickInvPhi (A₁.F z) ≠ torusAntiE0 ∧
      (z ∈ cdx25B_openAnnulus → Real.sin α₁ < s24cSinProj torusBaseE0 (torusThickInvTheta (A₁.F z))) := by
    intro z hz
    have hmem := cdx25B_annulus_subset_s24cAnnOpen hz
    obtain ⟨hdom, hθ, hφ, _, hvn, hr_lo, hr_hi⟩ :=
      s24cTorusStraightMap_torusThickInv hp1 flipW0 flipV hmem
    have hs0 : 0 ≤ s24cAnnS z := by unfold s24cAnnS; linarith [hz.1]
    have hs1 : s24cAnnS z ≤ 1 := by unfold s24cAnnS; linarith [hz.2.1]
    have hw0 : |(euc4ToEuc2Prod z).2 0| ≤ 1 := (s24c_euc2_abs_apply_le _ 0).trans hz.2.2
    have hθ_simp : torusThickInvTheta (A₁.F z) = rotAngle2D (α_start + s24cAnnS z * (α₁ - α_start)) torusBaseE0 := by
      rw [hA1F, hθ]; congr 2; simp [hsqrt_len]
    have hφ_simp : torusThickInvPhi (A₁.F z) =
        rotAngle2D (((if flipW0 then (1 : ℝ) else -1) * δ_w) * (euc4ToEuc2Prod z).2 0) torusBaseE0 := by
      rw [hA1F, hφ]; congr 2; rw [hsqrt_len, hdiv_neg]; cases flipW0 <;> simp <;> ring
    set αz := α_start + s24cAnnS z * (α₁ - α_start)
    have hαz_lo : α₁ ≤ αz := by dsimp only [αz]; nlinarith [hlen]
    have hαz_hi : αz ≤ 3 / 2 := by dsimp only [αz]; nlinarith [hlen]
    have hαz_abs_lo : 2 / 5 ≤ |αz| := by rw [abs_of_pos (by linarith)]; linarith
    have hαz_abs_hi : |αz| ≤ Real.pi := by rw [abs_of_pos (by linarith)]; linarith [Real.pi_gt_three]
    have hdist_θ := s24c_norm_rotAngle2D_sub_e0_ge_of_abs hαz_abs_lo hαz_abs_hi
    have hβ_lt : |((if flipW0 then (1 : ℝ) else -1) * δ_w) * (euc4ToEuc2Prod z).2 0| < Real.pi := by
      rw [abs_mul, abs_mul, abs_of_pos hδw0]
      have hs1' : |(if flipW0 then (1 : ℝ) else -1)| = 1 := by cases flipW0 <;> simp
      rw [hs1', one_mul]; linarith [Real.pi_gt_three, mul_le_of_le_one_right hδw0.le hw0]
    refine ⟨hA1F ▸ hdom, hA1F ▸ (hvn.symm ▸ hr_lo), hA1F ▸ (hvn.symm ▸ hr_hi), ?_, ?_, ?_, ?_⟩
    · rw [hθ_simp]; nlinarith [hdist_θ, sq_nonneg ‖torusThickInvPhi (A₁.F z) - torusBaseE0‖]
    · rw [hθ_simp]; exact s24c_rotAngle2D_ne_antiE0_of_abs_lt_pi (by rw [abs_of_pos (by linarith)]; linarith [Real.pi_gt_three])
    · rw [hφ_simp]; exact s24c_rotAngle2D_ne_antiE0_of_abs_lt_pi hβ_lt
    · intro hopen
      rw [hθ_simp, s24cSinProj_rotAngle2D norm_torusBaseE0]
      have hs_lt : s24cAnnS z < 1 := by unfold s24cAnnS; linarith [hopen.2.1]
      have hα_gt : α₁ < αz := by dsimp only [αz]; nlinarith [hlen]
      exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_gt_three])
        (by linarith [Real.pi_gt_three]) hα_gt
  -- Exact Leg-2 sin-projection upper bound `s24cSinProj torusBaseE0 (torusThickInvTheta (A₂.F z)) ≤ Real.sin α₁`:
  have hA2_sin_le : ∀ z ∈ cdx25B_annulus,
      s24cSinProj torusBaseE0 (torusThickInvTheta (A₂.F z)) ≤ Real.sin α₁ := by
    intro z hz
    have hmem := cdx25B_annulus_subset_s24cAnnOpen hz
    obtain ⟨hq_lt, _, hr_lo, hr_hi⟩ := s24cSplice_rad_bounds hp2 hmem
    have hs0 : 0 ≤ s24cAnnS z := by unfold s24cAnnS; linarith [hz.1]
    have hs1 : s24cAnnS z ≤ 1 := by unfold s24cAnnS; linarith [hz.2.1]
    have hq_le : q₀ + s24cAnnS z * (q₁ - q₀) ≤ q₀ := by nlinarith [hq1_lt]
    have hq_pos : 0 < q₀ + s24cAnnS z * (q₁ - q₀) := by nlinarith [hq1_gt, hq1_lt]
    have hupos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1]
    have hσ1 : ‖‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hupos.le), inv_mul_cancel₀ hupos.ne']
    have hdir1 : ‖(if flipV then -(‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1)
        else ‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1)‖ = 1 := by cases flipV <;> simp [hσ1]
    set r := 1 + (r_layer + s24cAnnS z * (r_layer - r_layer)) + δ_r * (euc4ToEuc2Prod z).2 1
    have hvn : ‖r • (if flipV then -(‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1)
        else ‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1)‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), hdir1, mul_one]
    have hθ_eq : torusThickInvTheta (A₂.F z) = rotAngle2D (s24cArcChord (q₀ + s24cAnnS z * (q₁ - q₀))) torusBaseE0 := by
      rw [hA2F]
      dsimp only [s24cTorusToChordSpliceMap]
      have hrec := torusThickInv_leftInverse_open
        (by rw [norm_rotAngle2D, norm_torusBaseE0]) (by rw [norm_rotAngle2D, norm_torusBaseE0])
        ((s24c_euc2_abs_apply_le _ 0).trans_lt (by rw [hvn]; linarith))
        ((s24c_euc2_abs_apply_le _ 1).trans_lt (by rw [hvn]; linarith))
      simpa using hrec.1
    rw [hθ_eq, s24cSinProj_rotAngle2D norm_torusBaseE0]
    have ha_le : s24cArcChord (q₀ + s24cAnnS z * (q₁ - q₀)) ≤ α₁ := by
      by_cases hqeq : q₀ + s24cAnnS z * (q₁ - q₀) = q₀
      · rw [hqeq]
      · exact (s24cArcChord_strictMonoOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          (lt_of_le_of_ne hq_le hqeq)).le
    have ha_lo : -(Real.pi / 2) ≤ s24cArcChord (q₀ + s24cAnnS z * (q₁ - q₀)) := by
      have h := s24cArcChord_abs_le_pi_div_three (by rw [abs_of_pos hq_pos]; linarith)
      linarith [(abs_le.mp h).1, Real.pi_pos]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two ha_lo (by linarith [hα1_hi, Real.pi_pos]) ha_le
  -- Seam matching, disjointness, and safe join room `V_join`:
  have hSeam : ∀ q : attachingRegion,
      A₁.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = A₂.F (handleToEuc4 q.1) := fun q => by
    rw [hA1F, hA2_in q]
    have hq1 : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have hs1 : s24cAnnS (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = 1 := s24cAnnS_outer q
    have hσ : ‖(3 / 2 : ℝ) • q.1.1.1‖⁻¹ • ((3 / 2 : ℝ) • q.1.1.1) = q.1.1.1 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), hq1, mul_one, smul_smul,
        inv_mul_cancel₀ (by norm_num), one_smul]
    unfold s24cTorusStraightMap
    rw [hs1, hsqrt_len, hdiv_neg]
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4, hσ, one_mul, add_sub_cancel, Bool.false_eq_true,
      ↓reduceIte, sub_self, neg_zero, zero_div, mul_zero, add_zero, zero_add, hsgn_not]
    congr 2 <;> congr 1 <;> cases flipW0 <;> simp <;> ring
  have hDisj : Disjoint (A₁.F '' cdx25B_openAnnulus) (A₂.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
    have hgt := (hA1_safe z₁ ⟨hz₁.1, hz₁.2.1.le, hz₁.2.2⟩).2.2.2.2.2.2 hz₁
    have hle := hA2_sin_le z₂ hz₂
    rw [hEq] at hle; linarith
  let V_join : Set Euc4 := {y : Euc4 | y ∈ torusThickOpenDom ∧
    1 < ‖torusThickInvV y‖ ∧ ‖torusThickInvV y‖ < 9 / 8 ∧
    (1 / 16 : ℝ) < ‖torusThickInvTheta y - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi y - torusBaseE0‖ ^ 2 ∧
    torusThickInvTheta y ≠ torusAntiE0 ∧ torusThickInvPhi y ≠ torusAntiE0}
  have hVjoin_open : IsOpen V_join := by
    have hinv_cont := contDiffOn_torusThickInv.continuousOn
    have hθ_c : ContinuousOn torusThickInvTheta torusThickOpenDom := continuous_fst.comp_continuousOn hinv_cont
    have hφ_c : ContinuousOn torusThickInvPhi torusThickOpenDom :=
      (continuous_fst.comp continuous_snd).comp_continuousOn hinv_cont
    have hv_c : ContinuousOn torusThickInvV torusThickOpenDom :=
      (continuous_snd.comp continuous_snd).comp_continuousOn hinv_cont
    have h1 := hv_c.norm.isOpen_inter_preimage isOpen_torusThickOpenDom isOpen_Ioi
    have h2 := hv_c.norm.isOpen_inter_preimage isOpen_torusThickOpenDom isOpen_Iio
    have h3 := (((hθ_c.sub continuousOn_const).norm.pow 2).add
      ((hφ_c.sub continuousOn_const).norm.pow 2)).isOpen_inter_preimage isOpen_torusThickOpenDom isOpen_Ioi
    have h4 := hθ_c.isOpen_inter_preimage isOpen_torusThickOpenDom (isOpen_ne (a := torusAntiE0))
    have h5 := hφ_c.isOpen_inter_preimage isOpen_torusThickOpenDom (isOpen_ne (a := torusAntiE0))
    have hEq : V_join = (torusThickOpenDom ∩ (fun y => ‖torusThickInvV y‖) ⁻¹' Ioi 1) ∩
        ((torusThickOpenDom ∩ (fun y => ‖torusThickInvV y‖) ⁻¹' Iio (9 / 8)) ∩
        ((torusThickOpenDom ∩ (fun y => ‖torusThickInvTheta y - torusBaseE0‖ ^ 2 +
          ‖torusThickInvPhi y - torusBaseE0‖ ^ 2) ⁻¹' Ioi (1 / 16)) ∩
        ((torusThickOpenDom ∩ torusThickInvTheta ⁻¹' {u | u ≠ torusAntiE0}) ∩
         (torusThickOpenDom ∩ torusThickInvPhi ⁻¹' {u | u ≠ torusAntiE0})))) := by
      ext y; simp [V_join, and_assoc, and_left_comm, and_comm]
    rw [hEq]
    exact h1.inter (h2.inter (h3.inter (h4.inter h5)))
  have hRoom : ∀ q : attachingRegion, A₂.F (handleToEuc4 q.1) ∈ V_join := fun q => by
    have hmem : handleToEuc4 q.1 ∈ cdx25B_annulus := by
      simpa [handleToEuc4] using cdx25B2_param_mem le_rfl (by norm_num) q
    obtain ⟨hdom, _, _, hv1, hv2, hq2, hna, hnb⟩ := hA2_bd _ hmem
    exact ⟨hdom, hv1, hv2, by nlinarith [hq1_gt, hq2], hna, hnb⟩
  obtain ⟨A, hA_in, hA_out, hA_sub, _⟩ := cdx25B2_join_annuli A₁ A₂ hVjoin_open hSeam hDisj hRoom
  refine ⟨A, fun q => ?_, fun q => ?_, fun z hz => ?_⟩
  · rw [hA_in q, hA1F]
    have hq1 : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have hs0 : s24cAnnS (handleToEuc4 q.1) = 0 := s24cAnnS_handle q
    unfold s24cTorusStraightMap
    rw [hs0, hsqrt_len, hdiv_neg]
    simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hq1, inv_one, one_smul, zero_mul,
      add_zero, zero_add, sub_self, neg_zero, zero_div, mul_zero]
    congr 2; congr 1; cases flipW0 <;> simp <;> ring
  · rw [hA_out q, hA2_out q]
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul, hsgn_not]
  · rcases hA_sub ⟨z, hz, rfl⟩ with (⟨z₁, hz₁, hEq⟩ | hVm) | ⟨z₂, hz₂, hEq⟩
    · rw [← hEq]; obtain ⟨a, b, c, d, e, f, _⟩ := hA1_safe z₁ hz₁; exact ⟨a, b, c, d, e, f⟩
    · exact hVm
    · rw [← hEq]; obtain ⟨a, _, _, b, c, d, e, f⟩ := hA2_bd z₂ hz₂
      exact ⟨a, b, c, by nlinarith [hq1_gt, d], e, f⟩

/-- **Direct Pair-of-Pants (`B`-side, Puncture 1) to `torusChordMap` Seam-Collar Connector**:
Connects `S24C_07B1`'s `B`-side exterior pair-of-pants puncture-1 rim
`s24cPopTorus4D true (rotAngle2D α_0 e₀) torusBaseE0 δ_θ δ_φ r_start δ_r (s24cPopInv σ, w)`
directly onto the exact `torusChordMap` seam-collar rim at `q₁ ∈ (1/4, 1/4 + 1/1024)` completely
in the outer shell `1 < ‖v‖ < 9/8`, outside the puncture hole, and off BOTH `basisA` and `basisB`! -/
theorem s24c_popPuncture1_B_to_seamCollar4D
    {α_0 δ_θ δ_φ q₀ q₁ r_start r_layer δ_r : ℝ}
    (hq1_gt : (1 / 4 : ℝ) < q₁) (hq1_lt : q₁ < q₀) (hq0_ge : 1 / 2 ≤ q₀) (hq0_le : q₀ ≤ 3 / 4)
    (hα_lo : s24cArcChord q₀ < α_0 - δ_θ) (hα_hi : α_0 - δ_θ ≤ 3 / 2)
    (hδφ0 : 0 < δ_φ) (hδφ_le : δ_φ ≤ 1 / 16)
    (hr0 : 0 < r_start) (hr1 : 0 < r_layer) (hδr0 : 0 < δ_r)
    (hδr_lo : 2 * δ_r + (1 / 10 : ℝ) * |r_layer - r_start| < min r_start r_layer)
    (hδr_hi : max r_start r_layer + 2 * δ_r + (1 / 10 : ℝ) * |r_layer - r_start| < 1 / 8) :
    ∃ A : Cdx25B2RegularAnnulus Euc4,
      (∀ q : attachingRegion,
        A.F (handleToEuc4 q.1) =
          s24cPopTorus4D true (rotAngle2D α_0 torusBaseE0) torusBaseE0 δ_θ δ_φ r_start δ_r
            (euc2ProdToEuc4 (s24cPopInv q.1.1.1, q.1.2.1))) ∧
      (∀ q : attachingRegion,
        A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          torusChordMap (euc2ProdToEuc4
            (WithLp.toLp 2 ![q₁, δ_φ * q.1.2.1 0],
             (1 + r_layer + δ_r * q.1.2.1 1) • (-q.1.1.1)))) ∧
      (∀ z ∈ cdx25B_annulus,
        A.F z ∈ torusThickOpenDom ∧
        1 < ‖torusThickInvV (A.F z)‖ ∧ ‖torusThickInvV (A.F z)‖ < 9 / 8 ∧
        (1 / 16 : ℝ) < ‖torusThickInvTheta (A.F z) - torusBaseE0‖ ^ 2 +
          ‖torusThickInvPhi (A.F z) - torusBaseE0‖ ^ 2 ∧
        torusThickInvTheta (A.F z) ≠ torusAntiE0 ∧
        torusThickInvPhi (A.F z) ≠ torusAntiE0) := by
  obtain ⟨A, hIn, hOut, hSafe⟩ :=
    s24c_torusCardinalBRouteToSeam4D hq1_gt hq1_lt hq0_ge hq0_le hα_lo hα_hi hδφ0 hδφ_le
      hr0 hr1 hδr0 hδr_lo hδr_hi true true
  refine ⟨A, fun q => ?_, fun q => ?_, hSafe⟩
  · rw [hIn q, s24cPopTorus4D_puncture1_B (mem_sphere_zero_iff_norm.mp q.2)]
    simp only [↓reduceIte, one_mul]
    rw [← s24c_rotAngle2D_add, show -δ_θ + α_0 = α_0 - δ_θ by ring]
  · simpa using hOut q

end CardinalRouteToSeam

#print axioms s24c_torusToChordSplice4D
#print axioms s24c_torusCardinalBRouteToSeam4D
#print axioms s24c_popPuncture1_B_to_seamCollar4D

end Poincare4DModern.Core
