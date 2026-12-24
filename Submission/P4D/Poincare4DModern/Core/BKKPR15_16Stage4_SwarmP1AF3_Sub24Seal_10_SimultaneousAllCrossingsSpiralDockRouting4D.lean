/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwAlphaBody_06_SimultaneousCleanChordTubes4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwV3BGlue_04A_GuidedTubeSlideAndRot4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Simultaneous All-Crossings Monotone Polar-Spiral Dock Routing (`Sub24Seal_10`)
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24Seal_10_SimultaneousAllCrossingsSpiralDockRouting4D`)

Compact (`≤ 22 KB`) unified A-partner & B-partner multi-crossing collar routing for `#432` / `#439`:
eliminates radial-leg vs circular-arc collisions when multiple crossings share the same partner cap
`G.C y`, by composing `SwAlphaBody_06` straight chords (truncated at `‖u‖ = G.r_col y`) with explicit
order-preserving 2D polar spirals inside `{G.r_col y ≤ ‖u‖ ≤ r_dock y} ⊂ OpenD2`:
1. `sub24Seal10_unitAngle_props`: elementary `[0, 2π)` polar angle `sub24Seal10UnitAngle` on `S¹`.
2. `sub24Seal10_chord_hits_circle_unique`: unique crossing time `s_ring ∈ (0, 1)` where a straight
   chord from `‖v₀‖ < r_ring` to `S¹` meets `‖u‖ = r_ring`.
3. `sub24Seal10_spiralMap_regular`: `C^∞`, `Bijective fderiv`, globally `InjOn` 4D polar-spiral
   chart `((r₀ + s (r₁ - r₀)) • rot (α₀ + s (θ₁ - α₀) + y₁), w)`.
4. `sub24Seal10_simultaneous_monotone_dockAngles`: assigns strictly monotone per-cap target angles
   `t_p p` (`(-3/4, -1/4)` for A-partner, `(-5/4, -3/4)` for B-partner) + pairwise-disjoint wedge
   widths `lam p ≤ 1/4` matching the cyclic order of arrival angles `α_ring p ∈ [0, 2π)`.
5. `sub24Seal10_simultaneous_spiralDock_slides`: builds globally pairwise-disjoint, locally finite,
   `s2bZopen`/`s2bZcore`/`Z_extra`/third-cap-free `SmoothDiffeo4D M`s `Φ_route p` carrying EVERY
   crossing `(G.C p.1).disc.core p.2.1` (and its exact `extMap` normal fiber `‖w‖ ≤ δ_loc p`)
   simultaneously to `(G.C (y p)).disc.core (r_dock (y p) • rot (t_p p) torusBaseE0) ∈ W_tgt p`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ### Section 1: Polar Angle, Circle Crossing, and 4D Polar-Spiral Chart -/

/-- Polar angle in `[0, 2π)` of a unit vector `u : Euc 2`. -/
def sub24Seal10UnitAngle (u : Euc 2) : ℝ :=
  if 0 ≤ u 1 then Real.arccos (u 0) else 2 * Real.pi - Real.arccos (u 0)

private lemma sub24Seal10_norm_sq_euc2 (u : Euc 2) : ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma sub24Seal10_rotBase_eq (t : ℝ) :
    rotAngle2D t torusBaseE0 = WithLp.toLp 2 ![Real.cos t, Real.sin t] := by
  ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0]

private lemma sub24Seal10_rotBase_norm (t : ℝ) : ‖rotAngle2D t torusBaseE0‖ = 1 := by
  rw [norm_rotAngle2D, norm_torusBaseE0]

private lemma sub24Seal10_rotAngle2D_add (a b : ℝ) (u : Euc 2) :
    rotAngle2D a (rotAngle2D b u) = rotAngle2D (a + b) u := by
  ext i; fin_cases i <;> simp [rotAngle2D, Real.cos_add, Real.sin_add] <;> ring

private lemma sub24Seal10_rotAngle2D_det_sin (t : ℝ) {u₀ : Euc 2} (hu : ‖u₀‖ = 1) :
    u₀ 0 * (rotAngle2D t u₀) 1 - u₀ 1 * (rotAngle2D t u₀) 0 = Real.sin t := by
  simp only [rotAngle2D, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hsq : (u₀ 0) ^ 2 + (u₀ 1) ^ 2 = 1 := by
    have h := sub24Seal10_norm_sq_euc2 u₀; rw [hu, one_pow] at h; exact h.symm
  calc u₀ 0 * (Real.sin t * u₀ 0 + Real.cos t * u₀ 1) -
        u₀ 1 * (Real.cos t * u₀ 0 - Real.sin t * u₀ 1)
      = Real.sin t * ((u₀ 0) ^ 2 + (u₀ 1) ^ 2) := by ring
    _ = Real.sin t := by rw [hsq, mul_one]

/-- Every unit vector `u : Euc 2` has polar angle in `[0, 2π)` reconstructing `u`. -/
theorem sub24Seal10_unitAngle_props {u : Euc 2} (hu : ‖u‖ = 1) :
    0 ≤ sub24Seal10UnitAngle u ∧ sub24Seal10UnitAngle u < 2 * Real.pi ∧
    rotAngle2D (sub24Seal10UnitAngle u) torusBaseE0 = u := by
  have hsq : (u 0) ^ 2 + (u 1) ^ 2 = 1 := by
    have h := sub24Seal10_norm_sq_euc2 u; rw [hu, one_pow] at h; exact h.symm
  have hu0_lo : -1 ≤ u 0 := by nlinarith [sq_nonneg (u 1)]
  have hu0_hi : u 0 ≤ 1 := by nlinarith [sq_nonneg (u 1)]
  have harc_nn : 0 ≤ Real.arccos (u 0) := Real.arccos_nonneg _
  have harc_pi : Real.arccos (u 0) ≤ Real.pi := Real.arccos_le_pi _
  have hsin_eq : Real.sin (Real.arccos (u 0)) = |u 1| := by
    rw [Real.sin_arccos]
    have h1 : 1 - (u 0) ^ 2 = (u 1) ^ 2 := by linarith
    rw [h1, Real.sqrt_sq_eq_abs]
  unfold sub24Seal10UnitAngle
  split_ifs with h1
  · refine ⟨harc_nn, by linarith [Real.pi_pos], ?_⟩
    rw [sub24Seal10_rotBase_eq]
    ext i; fin_cases i
    · simpa using Real.cos_arccos hu0_lo hu0_hi
    · simp [hsin_eq, abs_of_nonneg h1]
  · push Not at h1
    have hu0_lt1 : u 0 < 1 := by nlinarith [sq_pos_of_neg h1]
    have harc_pos : 0 < Real.arccos (u 0) := by
      have hne : Real.arccos (u 0) ≠ 0 := by
        intro h0
        have hc := congrArg Real.cos h0
        rw [Real.cos_arccos hu0_lo hu0_hi, Real.cos_zero] at hc
        linarith
      exact lt_of_le_of_ne harc_nn hne.symm
    refine ⟨by linarith [Real.pi_pos], by linarith, ?_⟩
    rw [sub24Seal10_rotBase_eq]
    ext i; fin_cases i
    · change Real.cos (2 * Real.pi - Real.arccos (u 0)) = u 0
      rw [Real.cos_two_pi_sub, Real.cos_arccos hu0_lo hu0_hi]
    · change Real.sin (2 * Real.pi - Real.arccos (u 0)) = u 1
      rw [Real.sin_two_pi_sub, hsin_eq, abs_of_neg h1, neg_neg]

private lemma sub24Seal10_rotBase_ne_of_lt {θ₁ θ₂ : ℝ} (h1 : θ₁ < θ₂) (h2 : θ₂ - θ₁ < 2 * Real.pi) :
    rotAngle2D θ₁ torusBaseE0 ≠ rotAngle2D θ₂ torusBaseE0 := by
  intro hEq
  rw [sub24Seal10_rotBase_eq, sub24Seal10_rotBase_eq] at hEq
  have hc : Real.cos θ₁ = Real.cos θ₂ := congrArg (fun v : Euc 2 => v 0) hEq
  have hs : Real.sin θ₁ = Real.sin θ₂ := congrArg (fun v : Euc 2 => v 1) hEq
  have hcos1 : Real.cos (θ₂ - θ₁) = 1 := by
    rw [Real.cos_sub, ← hc, ← hs, ← sq, ← sq]; exact Real.cos_sq_add_sin_sq θ₁
  by_cases hle : θ₂ - θ₁ ≤ Real.pi
  · have h0 := Real.strictAntiOn_cos.injOn ⟨(sub_pos.mpr h1).le, hle⟩ ⟨le_rfl, Real.pi_pos.le⟩
      (hcos1.trans Real.cos_zero.symm)
    linarith
  · push Not at hle
    have hcos2 : Real.cos (2 * Real.pi - (θ₂ - θ₁)) = 1 := by
      rw [Real.cos_two_pi_sub]; exact hcos1
    have h0 := Real.strictAntiOn_cos.injOn ⟨by linarith, by linarith⟩ ⟨le_rfl, Real.pi_pos.le⟩
      (hcos2.trans Real.cos_zero.symm)
    linarith

/-- A straight chord from `‖v₀‖ < r_ring < 1` to `S¹` meets `‖u‖ = r_ring` at a unique `s_ring ∈ (0, 1)`. -/
theorem sub24Seal10_chord_hits_circle_unique {v₀ d : Euc 2} {r_ring t_max : ℝ}
    (hv : ‖v₀‖ < r_ring) (hr : r_ring < 1) (hd : ‖d‖ = 1) (ht0 : 0 < t_max)
    (hEnd : ‖v₀ + t_max • d‖ = 1) :
    ∃ s_ring : ℝ, 0 < s_ring ∧ s_ring < 1 ∧
      ‖v₀ + (s_ring * t_max) • d‖ = r_ring ∧
      (∀ s ∈ Set.Ico (0 : ℝ) s_ring, ‖v₀ + (s * t_max) • d‖ < r_ring) := by
  have hr0 : 0 < r_ring := lt_of_le_of_lt (norm_nonneg v₀) hv
  have hnorm_sq : ∀ t : ℝ, ‖v₀ + t • d‖ ^ 2 = ‖v₀‖ ^ 2 + 2 * t * inner ℝ v₀ d + t ^ 2 := fun t => by
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, hd, mul_one, sq_abs, real_inner_smul_right]
    ring
  let b : ℝ := inner ℝ v₀ d
  let disc : ℝ := b ^ 2 + (r_ring ^ 2 - ‖v₀‖ ^ 2)
  have hdisc_gt : b ^ 2 < disc := by
    dsimp only [disc]; nlinarith [norm_nonneg v₀, hv]
  have hdisc_pos : 0 < disc := lt_of_le_of_lt (sq_nonneg b) hdisc_gt
  have hb_lt_sq : |b| < Real.sqrt disc := by
    rw [Real.lt_sqrt (abs_nonneg b), sq_abs]; exact hdisc_gt
  let t_ring : ℝ := -b + Real.sqrt disc
  have htring_pos : 0 < t_ring := by
    dsimp only [t_ring]; linarith [(abs_lt.mp hb_lt_sq).2]
  have htring_norm : ‖v₀ + t_ring • d‖ = r_ring := by
    have hsq : ‖v₀ + t_ring • d‖ ^ 2 = r_ring ^ 2 := by
      rw [hnorm_sq t_ring]; dsimp only [t_ring]
      have hs := Real.sq_sqrt hdisc_pos.le
      dsimp only [disc, b] at hs ⊢; nlinarith
    nlinarith [norm_nonneg (v₀ + t_ring • d), hr0]
  have hlt_rad : ∀ t : ℝ, 0 ≤ t → t < t_ring → ‖v₀ + t • d‖ < r_ring := fun t ht0' ht_lt => by
    have habs : |t + b| < Real.sqrt disc := abs_lt.mpr
      ⟨by linarith [(abs_lt.mp hb_lt_sq).1], by dsimp only [t_ring] at ht_lt; linarith⟩
    have hsq1 : (t + b) ^ 2 < disc := by
      rw [← sq_abs]
      have h := mul_self_lt_mul_self (abs_nonneg (t + b)) habs
      simpa [sq, Real.mul_self_sqrt hdisc_pos.le] using h
    have hsq2 : ‖v₀ + t • d‖ ^ 2 < r_ring ^ 2 := by
      rw [hnorm_sq t]; dsimp only [disc, b] at hsq1 ⊢; linarith
    nlinarith [norm_nonneg (v₀ + t • d), hr0]
  have htring_lt : t_ring < t_max := by
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with rfl | hlt
    · linarith [htring_norm, hEnd]
    · linarith [hlt_rad t_max ht0.le hlt, hEnd]
  refine ⟨t_ring / t_max, div_pos htring_pos ht0, (div_lt_one ht0).mpr htring_lt, ?_, ?_⟩
  · rw [div_mul_cancel₀ _ ht0.ne']; exact htring_norm
  · intro s hs
    exact hlt_rad (s * t_max) (mul_nonneg hs.1 ht0.le) ((lt_div_iff₀ ht0).mp hs.2)

/-- 4D polar-spiral chart sending `(s, y₁, w₀, w₁)` to `((r₀ + s (r₁ - r₀)) • rot (α₀ + s (θ₁ - α₀) + y₁), w)`. -/
def sub24Seal10SpiralMap (r₀ r₁ α₀ θ₁ : ℝ) (z : Euc4) : Euc4 :=
  euc2ProdToEuc4
    ((r₀ + z 0 * (r₁ - r₀)) • rotAngle2D (α₀ + z 0 * (θ₁ - α₀) + z 1) torusBaseE0,
      euc4SndCLM z)

/-- Global `C^∞` regularity, bijective derivative, and injectivity of `sub24Seal10SpiralMap`. -/
theorem sub24Seal10_spiralMap_regular {r₀ r₁ α₀ θ₁ δ_s : ℝ}
    (_hr0 : 0 < r₀) (hr01 : r₀ < r₁) (_hr1 : r₁ < 1)
    (_hδ0 : 0 < δ_s) (hlo : 0 < r₀ - δ_s * (r₁ - r₀)) (hhi : r₁ + δ_s * (r₁ - r₀) < 1) :
    let U_sp : Set Euc4 := {z : Euc4 | z 0 ∈ Set.Ioo (-δ_s) (1 + δ_s) ∧ |z 1| < 1 ∧ ‖euc4SndCLM z‖ < 1}
    IsOpen U_sp ∧
    ContDiff ℝ ∞ (sub24Seal10SpiralMap r₀ r₁ α₀ θ₁) ∧
    (∀ z ∈ U_sp, ‖euc4FstCLM (sub24Seal10SpiralMap r₀ r₁ α₀ θ₁ z)‖ < 1 ∧
      ‖euc4SndCLM (sub24Seal10SpiralMap r₀ r₁ α₀ θ₁ z)‖ < 1) ∧
    (∀ z ∈ U_sp, Function.Bijective (fderiv ℝ (sub24Seal10SpiralMap r₀ r₁ α₀ θ₁) z)) ∧
    Set.InjOn (sub24Seal10SpiralMap r₀ r₁ α₀ θ₁) U_sp := by
  intro U_sp
  have hU_open : IsOpen U_sp :=
    (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous).inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  have hcoord (i : Fin 4) : ContDiff ℝ ∞ (fun z : Euc4 => z i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hrot_cd : ∀ (α : Euc4 → ℝ), ContDiff ℝ ∞ α →
      ContDiff ℝ ∞ (fun z : Euc4 => rotAngle2D (α z) torusBaseE0) := fun α hα => by
    have hEq : (fun z : Euc4 => rotAngle2D (α z) torusBaseE0) = fun z =>
        (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.cos (α z), Real.sin (α z)] := by
      funext z; exact sub24Seal10_rotBase_eq (α z)
    rw [hEq]
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.contDiff.comp
      (contDiff_pi.mpr fun i => by fin_cases i; exact Real.contDiff_cos.comp hα; exact Real.contDiff_sin.comp hα)
  have hcd : ContDiff ℝ ∞ (sub24Seal10SpiralMap r₀ r₁ α₀ θ₁) := by
    unfold sub24Seal10SpiralMap
    exact euc2ProdToEuc4CLM.contDiff.comp
      (((contDiff_const.add ((hcoord 0).mul contDiff_const)).smul
        (hrot_cd _ ((contDiff_const.add ((hcoord 0).mul contDiff_const)).add (hcoord 1)))).prodMk
        euc4SndCLM.contDiff)
  have hr_bounds : ∀ z ∈ U_sp, 0 < r₀ + z 0 * (r₁ - r₀) ∧ r₀ + z 0 * (r₁ - r₀) < 1 := fun z hz =>
    ⟨by nlinarith [hz.1.1, hr01, hlo], by nlinarith [hz.1.2, hr01, hhi]⟩
  have hnorm_lt1 : ∀ z ∈ U_sp,
      ‖euc4FstCLM (sub24Seal10SpiralMap r₀ r₁ α₀ θ₁ z)‖ < 1 ∧
      ‖euc4SndCLM (sub24Seal10SpiralMap r₀ r₁ α₀ θ₁ z)‖ < 1 := fun z hz => by
    have hfst : euc4FstCLM (sub24Seal10SpiralMap r₀ r₁ α₀ θ₁ z) =
        (r₀ + z 0 * (r₁ - r₀)) • rotAngle2D (α₀ + z 0 * (θ₁ - α₀) + z 1) torusBaseE0 := by
      ext i; fin_cases i <;> rfl
    have hsnd : euc4SndCLM (sub24Seal10SpiralMap r₀ r₁ α₀ θ₁ z) = euc4SndCLM z := by
      ext i; fin_cases i <;> rfl
    rw [hfst, hsnd, norm_smul, Real.norm_of_nonneg (hr_bounds z hz).1.le, sub24Seal10_rotBase_norm, mul_one]
    exact ⟨(hr_bounds z hz).2, hz.2.2⟩
  let rOf : Euc4 → ℝ := fun w => Real.sqrt ((w 0) ^ 2 + (w 1) ^ 2)
  let sOf : Euc4 → ℝ := fun w => (rOf w - r₀) / (r₁ - r₀)
  let refOf : Euc4 → Euc 2 := fun w => rotAngle2D (α₀ + sOf w * (θ₁ - α₀)) torusBaseE0
  let detOf : Euc4 → ℝ := fun w => (refOf w 0 * w 1 - refOf w 1 * w 0) / rOf w
  let F_inv : Euc4 → Euc4 := fun w => WithLp.toLp 2 ![sOf w, Real.arcsin (detOf w), w 2, w 3]
  have hinv_props : ∀ z ∈ U_sp,
      F_inv (sub24Seal10SpiralMap r₀ r₁ α₀ θ₁ z) = z ∧
      ContDiffAt ℝ ∞ F_inv (sub24Seal10SpiralMap r₀ r₁ α₀ θ₁ z) := by
    intro z hz
    let w := sub24Seal10SpiralMap r₀ r₁ α₀ θ₁ z
    have hrz0 : 0 < r₀ + z 0 * (r₁ - r₀) := (hr_bounds z hz).1
    have hw_fst : euc4FstCLM w =
        (r₀ + z 0 * (r₁ - r₀)) • rotAngle2D (α₀ + z 0 * (θ₁ - α₀) + z 1) torusBaseE0 := by
      ext i; fin_cases i <;> rfl
    have hrw_sq : (w 0) ^ 2 + (w 1) ^ 2 = (r₀ + z 0 * (r₁ - r₀)) ^ 2 := by
      have h1 : (w 0) ^ 2 + (w 1) ^ 2 = ‖euc4FstCLM w‖ ^ 2 := (sub24Seal10_norm_sq_euc2 (euc4FstCLM w)).symm
      rw [h1, hw_fst, norm_smul, Real.norm_of_nonneg hrz0.le, sub24Seal10_rotBase_norm, mul_one]
    have hrw_eq : rOf w = r₀ + z 0 * (r₁ - r₀) := by
      dsimp only [rOf]; rw [hrw_sq, Real.sqrt_sq hrz0.le]
    have hsw_eq : sOf w = z 0 := by
      dsimp only [sOf]; rw [hrw_eq, add_sub_cancel_left, mul_div_cancel_right₀ _ (sub_pos.mpr hr01).ne']
    have hdet_eq : detOf w = Real.sin (z 1) := by
      dsimp only [detOf, refOf]; rw [hsw_eq, hrw_eq]
      have hw0 : w 0 = (r₀ + z 0 * (r₁ - r₀)) * (rotAngle2D (α₀ + z 0 * (θ₁ - α₀) + z 1) torusBaseE0) 0 := by
        change (euc4FstCLM w) 0 = _
        rw [hw_fst]; simp [PiLp.smul_apply, smul_eq_mul]
      have hw1 : w 1 = (r₀ + z 0 * (r₁ - r₀)) * (rotAngle2D (α₀ + z 0 * (θ₁ - α₀) + z 1) torusBaseE0) 1 := by
        change (euc4FstCLM w) 1 = _
        rw [hw_fst]; simp [PiLp.smul_apply, smul_eq_mul]
      rw [hw0, hw1]
      have hrot_add : rotAngle2D (α₀ + z 0 * (θ₁ - α₀) + z 1) torusBaseE0 =
          rotAngle2D (z 1) (rotAngle2D (α₀ + z 0 * (θ₁ - α₀)) torusBaseE0) := by
        rw [sub24Seal10_rotAngle2D_add, add_comm]
      rw [hrot_add]
      have hdet := sub24Seal10_rotAngle2D_det_sin (z 1) (sub24Seal10_rotBase_norm (α₀ + z 0 * (θ₁ - α₀)))
      have hfac : rotAngle2D (α₀ + z 0 * (θ₁ - α₀)) torusBaseE0 0 *
            ((r₀ + z 0 * (r₁ - r₀)) * rotAngle2D (z 1) (rotAngle2D (α₀ + z 0 * (θ₁ - α₀)) torusBaseE0) 1) -
          rotAngle2D (α₀ + z 0 * (θ₁ - α₀)) torusBaseE0 1 *
            ((r₀ + z 0 * (r₁ - r₀)) * rotAngle2D (z 1) (rotAngle2D (α₀ + z 0 * (θ₁ - α₀)) torusBaseE0) 0) =
          (r₀ + z 0 * (r₁ - r₀)) * Real.sin (z 1) := by
        linear_combination (r₀ + z 0 * (r₁ - r₀)) * hdet
      rw [hfac, mul_div_cancel_left₀ _ hrz0.ne']
    have hpi := Real.two_le_pi
    have hleft : F_inv w = z := by
      dsimp only [F_inv]
      rw [hsw_eq, hdet_eq,
        Real.arcsin_sin (by linarith [(abs_lt.mp hz.2.1).1]) (by linarith [(abs_lt.mp hz.2.1).2])]
      ext i; fin_cases i <;> rfl
    have hsum_pos : 0 < (w 0) ^ 2 + (w 1) ^ 2 := by rw [hrw_sq]; positivity
    have hrOf_cd : ContDiffAt ℝ ∞ rOf w :=
      (Real.contDiffAt_sqrt hsum_pos.ne').comp w
        ((((hcoord 0).pow 2).add ((hcoord 1).pow 2)).contDiffAt)
    have hsOf_cd : ContDiffAt ℝ ∞ sOf w := (hrOf_cd.sub contDiffAt_const).div_const _
    have harg_cd : ContDiffAt ℝ ∞ (fun u => α₀ + sOf u * (θ₁ - α₀)) w :=
      contDiffAt_const.add (hsOf_cd.mul contDiffAt_const)
    have href0_cd : ContDiffAt ℝ ∞ (fun u => refOf u 0) w := by
      have hEq : (fun u => refOf u 0) = fun u => Real.cos (α₀ + sOf u * (θ₁ - α₀)) := by
        funext u; simp [refOf, sub24Seal10_rotBase_eq]
      rw [hEq]; exact (Real.contDiff_cos.contDiffAt).comp w harg_cd
    have href1_cd : ContDiffAt ℝ ∞ (fun u => refOf u 1) w := by
      have hEq : (fun u => refOf u 1) = fun u => Real.sin (α₀ + sOf u * (θ₁ - α₀)) := by
        funext u; simp [refOf, sub24Seal10_rotBase_eq]
      rw [hEq]; exact (Real.contDiff_sin.contDiffAt).comp w harg_cd
    have hdet_cd : ContDiffAt ℝ ∞ detOf w :=
      ((href0_cd.mul (hcoord 1).contDiffAt).sub (href1_cd.mul (hcoord 0).contDiffAt)).div hrOf_cd
        (by rw [hrw_eq]; exact hrz0.ne')
    have hsin_lt : -1 < Real.sin (z 1) ∧ Real.sin (z 1) < 1 :=
      abs_lt.mp ((Real.abs_sin_le_abs (x := z 1)).trans_lt hz.2.1)
    have harc_cd : ContDiffAt ℝ ∞ (fun u => Real.arcsin (detOf u)) w :=
      (Real.contDiffAt_arcsin (by rw [hdet_eq]; exact hsin_lt.1.ne')
        (by rw [hdet_eq]; exact hsin_lt.2.ne)).comp w hdet_cd
    have hF_cd : ContDiffAt ℝ ∞ F_inv w :=
      (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp w
        (contDiffAt_pi.mpr fun i => by
          fin_cases i
          · exact hsOf_cd
          · exact harc_cd
          · exact (hcoord 2).contDiffAt
          · exact (hcoord 3).contDiffAt)
    exact ⟨hleft, hF_cd⟩
  refine ⟨hU_open, hcd, hnorm_lt1, ?_, ?_⟩
  · intro z hz
    have hev : (F_inv ∘ sub24Seal10SpiralMap r₀ r₁ α₀ θ₁) =ᶠ[𝓝 z] id :=
      Filter.Eventually.mono (hU_open.mem_nhds hz) fun w hw => (hinv_props w hw).1
    have hcomp : fderiv ℝ F_inv (sub24Seal10SpiralMap r₀ r₁ α₀ θ₁ z) ∘L
        fderiv ℝ (sub24Seal10SpiralMap r₀ r₁ α₀ θ₁) z = ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp z ((hinv_props z hz).2.differentiableAt (by simp))
        (hcd.differentiable (by simp) z), hev.fderiv_eq, fderiv_id]
    have hinj : Function.Injective (fderiv ℝ (sub24Seal10SpiralMap r₀ r₁ α₀ θ₁) z) :=
      Function.LeftInverse.injective (f := fderiv ℝ (sub24Seal10SpiralMap r₀ r₁ α₀ θ₁) z)
        (g := fderiv ℝ F_inv (sub24Seal10SpiralMap r₀ r₁ α₀ θ₁ z)) fun v => by
          have := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v) hcomp; simpa using this
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  · intro z₁ hz₁ z₂ hz₂ hEq
    rw [← (hinv_props z₁ hz₁).1, ← (hinv_props z₂ hz₂).1, hEq]

/-! ### Section 2: Simultaneous Monotone Target Angles & All-Crossings Spiral-Dock Slides -/

section SimultaneousSpiralDockRouting

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}

private lemma sub24Seal10_partnerCap_crossings_finite
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    (Sel : Extra05EPunctureSelection G)
    (y₀ : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
    {p : S2BPuncIdx Sel | (Sel.partner p.1 p.2).1 = y₀}.Finite := by
  have hSub : (fun p : S2BPuncIdx Sel => Sel.partner p.1 p.2) ''
      {p : S2BPuncIdx Sel | (Sel.partner p.1 p.2).1 = y₀} ⊆
      ({y₀} : Set _) ×ˢ {v : ClosedD2 | ∃ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
        (u : Sel.P x), Sel.partner x u = (y₀, v)} := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨hp, p.1, p.2, Prod.ext hp rfl⟩
  exact (((Set.finite_singleton y₀).prod (Sel.partner_set_fin y₀)).subset hSub).of_finite_image
    (swAlphaBody06_partner_injective Sel).injOn

/-- **Step 1 (`sub24Seal10_simultaneous_monotone_dockAngles`)**:
Combines `SwAlphaBody_06` simultaneous straight chords with unique `‖u‖ = G.r_col (y p)` arrival
angles `α_ring p ∈ [0, 2π)` and assigns strictly monotone per-cap target angles `t_p p`
(`(-3/4, -1/4)` for A-partner, `(-5/4, -3/4)` for B-partner) + pairwise-disjoint wedge widths
`lam p ≤ 1/4` with `[t_p p - lam p / 4, t_p p + lam p / 4]` strictly inside the target interval! -/
theorem sub24Seal10_simultaneous_monotone_dockAngles
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G)
    (r_src r_ch : S2BPuncIdx Sel → ℝ) (hr_src : ∀ p, 0 < r_src p) (hr_ch : ∀ p, 0 < r_ch p) :
    let y := fun p : S2BPuncIdx Sel => (Sel.partner p.1 p.2).1
    let v₀ := fun p : S2BPuncIdx Sel => (Sel.partner p.1 p.2).2
    let K_seg : Set Euc4 := {z : Euc4 | z 0 ∈ Set.Icc (0 : ℝ) 1 ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0}
    ∃ (d : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq → Euc 2)
      (t_max ε : S2BPuncIdx Sel → ℝ)
      (w_att : S2BPuncIdx Sel → BoundaryS1) (Ψ_aff : S2BPuncIdx Sel → SmoothEucDiffeo 4)
      (s_ring α_ring t_p lam : S2BPuncIdx Sel → ℝ),
      (∀ i, ‖d i‖ = 1) ∧
      (∀ p, 0 < t_max p) ∧
      (∀ p, 0 < ε p) ∧
      (∀ p, (w_att p).1 = (v₀ p).1 + (t_max p) • d (y p)) ∧
      (∀ p (s : ℝ), (Ψ_aff p).toEquiv (WithLp.toLp 2 ![s, 0, 0, 0]) =
        euc2ProdToEuc4 ((v₀ p).1 + (s * t_max p) • d (y p), 0)) ∧
      let Φ_tube : S2BPuncIdx Sel → Euc4 → M := fun p => (G.C (y p)).disc.extMap ∘ (Ψ_aff p).toEquiv
      let U_tube : S2BPuncIdx Sel → Set Euc4 := fun p => Metric.thickening (ε p) K_seg
      (∀ p, Set.InjOn (Φ_tube p) (U_tube p)) ∧
      Pairwise (Disjoint on fun p => Φ_tube p '' U_tube p) ∧
      LocallyFinite (fun p => Φ_tube p '' U_tube p) ∧
      (∀ p, Disjoint (Φ_tube p '' U_tube p) (s2bZcore sep (y p))) ∧
      (∀ p i (q : ClosedD2), (G.C i).disc.core q ∈ Φ_tube p '' U_tube p →
        (i = p.1 ∧ q.1 ∈ Metric.ball p.2.1.1 (r_src p)) ∨
        (i = y p ∧ ∃ s ∈ Set.Icc (0 : ℝ) 1, dist q.1 ((v₀ p).1 + (s * t_max p) • d (y p)) < r_ch p)) ∧
      (∀ p, 0 < s_ring p ∧ s_ring p < 1 ∧
        ‖(v₀ p).1 + (s_ring p * t_max p) • d (y p)‖ = G.r_col (y p) ∧
        (∀ s ∈ Set.Ico (0 : ℝ) (s_ring p), ‖(v₀ p).1 + (s * t_max p) • d (y p)‖ < G.r_col (y p))) ∧
      (∀ p, 0 ≤ α_ring p ∧ α_ring p < 2 * Real.pi ∧
        G.r_col (y p) • rotAngle2D (α_ring p) torusBaseE0 = (v₀ p).1 + (s_ring p * t_max p) • d (y p)) ∧
      (∀ p, 0 < lam p ∧ lam p ≤ 1 / 4) ∧
      (∀ p, if (y p).2.1.isLeft then
          -(3 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(1 / 4)
        else
          -(5 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(3 / 4)) ∧
      (∀ p q : S2BPuncIdx Sel, p ≠ q → y p = y q →
        α_ring p ≠ α_ring q ∧
        (α_ring p < α_ring q ↔ t_p p < t_p q) ∧
        lam p / 4 + lam q / 4 < |t_p p - t_p q|) := by
  classical
  intro y v₀ K_seg
  obtain ⟨d, t_max, ε, _, w_att, Ψ_aff, hd, ht0, hε0, _, hw_eq, haxis,
      _, _, hinj, hpw, hlf, _, hZc, _, hthird, _, _⟩ :=
    swAlphaBody06_actual_simultaneous_straightTubeCharts hFull G Sel r_src r_ch hr_src hr_ch
      (δ_tip := 1 / 2) (by norm_num) (by norm_num)
  let Φ_tube : S2BPuncIdx Sel → Euc4 → M := fun p => (G.C (y p)).disc.extMap ∘ (Ψ_aff p).toEquiv
  let U_tube : S2BPuncIdx Sel → Set Euc4 := fun p => Metric.thickening (ε p) K_seg
  have hs_ex : ∀ p : S2BPuncIdx Sel,
      ∃ s_r : ℝ, 0 < s_r ∧ s_r < 1 ∧
        ‖(v₀ p).1 + (s_r * t_max p) • d (y p)‖ = G.r_col (y p) ∧
        (∀ s ∈ Set.Ico (0 : ℝ) s_r, ‖(v₀ p).1 + (s * t_max p) • d (y p)‖ < G.r_col (y p)) := fun p =>
    sub24Seal10_chord_hits_circle_unique (Sel.partner_lt_rcol p.1 p.2) (G.hr_col (y p)).2
      (hd (y p)) (ht0 p) (by rw [← hw_eq p]; exact mem_sphere_zero_iff_norm.mp (w_att p).2)
  choose s_ring hs0 hs1 hsnorm hslt using hs_ex
  have hrcol_pos (i : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) : 0 < G.r_col i := by
    linarith [(G.hr_col i).1]
  let u_unit : S2BPuncIdx Sel → Euc 2 := fun p =>
    (G.r_col (y p))⁻¹ • ((v₀ p).1 + (s_ring p * t_max p) • d (y p))
  have hu_norm (p : S2BPuncIdx Sel) : ‖u_unit p‖ = 1 := by
    dsimp only [u_unit]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hrcol_pos (y p)), hsnorm p,
      inv_mul_cancel₀ (hrcol_pos (y p)).ne']
  let α_ring : S2BPuncIdx Sel → ℝ := fun p => sub24Seal10UnitAngle (u_unit p)
  have hα_props (p : S2BPuncIdx Sel) := sub24Seal10_unitAngle_props (hu_norm p)
  have hα_vec (p : S2BPuncIdx Sel) :
      G.r_col (y p) • rotAngle2D (α_ring p) torusBaseE0 = (v₀ p).1 + (s_ring p * t_max p) • d (y p) := by
    rw [(hα_props p).2.2]; dsimp only [u_unit]
    rw [smul_smul, mul_inv_cancel₀ (hrcol_pos (y p)).ne', one_smul]
  have hα_ne : ∀ p q : S2BPuncIdx Sel, p ≠ q → y p = y q → α_ring p ≠ α_ring q := by
    intro p q hpq hy_eq hEq
    have hvec : (v₀ p).1 + (s_ring p * t_max p) • d (y p) =
        (v₀ q).1 + (s_ring q * t_max q) • d (y q) := by
      rw [← hα_vec p, ← hα_vec q, hy_eq, hEq]
    have hpt_eq : Φ_tube p (WithLp.toLp 2 ![s_ring p, 0, 0, 0]) =
        Φ_tube q (WithLp.toLp 2 ![s_ring q, 0, 0, 0]) := by
      dsimp only [Φ_tube, Function.comp_def]
      rw [haxis p (s_ring p), haxis q (s_ring q), hvec, hy_eq]
    have hmem_p : WithLp.toLp 2 ![s_ring p, 0, 0, 0] ∈ U_tube p :=
      Metric.self_subset_thickening (hε0 p) K_seg ⟨⟨(hs0 p).le, (hs1 p).le⟩, rfl, rfl, rfl⟩
    have hmem_q : WithLp.toLp 2 ![s_ring q, 0, 0, 0] ∈ U_tube q :=
      Metric.self_subset_thickening (hε0 q) K_seg ⟨⟨(hs0 q).le, (hs1 q).le⟩, rfl, rfl, rfl⟩
    exact Set.disjoint_left.mp (hpw hpq) ⟨_, hmem_p, rfl⟩ ⟨_, hmem_q, hpt_eq.symm⟩
  -- Per-cap finite ranking of `α_ring`.
  let S_fin (i : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) : Finset (S2BPuncIdx Sel) :=
    (sub24Seal10_partnerCap_crossings_finite Sel i).toFinset
  let N (i : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) : ℕ := (S_fin i).card
  let rk (p : S2BPuncIdx Sel) : ℕ := ((S_fin (y p)).filter fun q => α_ring q < α_ring p).card
  have hp_mem (p : S2BPuncIdx Sel) : p ∈ S_fin (y p) :=
    (Set.Finite.mem_toFinset _).mpr rfl
  have hN_pos (p : S2BPuncIdx Sel) : 1 ≤ N (y p) :=
    Finset.one_le_card.mpr ⟨p, hp_mem p⟩
  have hrk_lt (p : S2BPuncIdx Sel) : rk p < N (y p) := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.filter_subset _ _, fun hEq => ?_⟩
    have hp_in : p ∈ (S_fin (y p)).filter (fun q => α_ring q < α_ring p) := hEq.symm ▸ hp_mem p
    exact lt_irrefl _ (Finset.mem_filter.mp hp_in).2
  have hrk_mono : ∀ p q : S2BPuncIdx Sel, y p = y q → α_ring p < α_ring q → rk p < rk q := by
    intro p q hy_eq hlt
    dsimp only [rk]; rw [hy_eq]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun z hz => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,
        (Finset.mem_filter.mp hz).2.trans hlt⟩, fun hEq => ?_⟩
    have hp_in_q : p ∈ (S_fin (y q)).filter (fun z => α_ring z < α_ring q) :=
      Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hy_eq, hlt⟩
    rw [← hEq] at hp_in_q
    exact lt_irrefl _ (Finset.mem_filter.mp hp_in_q).2
  let t_p : S2BPuncIdx Sel → ℝ := fun p =>
    (if (y p).2.1.isLeft then -(3 / 4 : ℝ) else -(5 / 4 : ℝ)) +
      ((rk p : ℝ) + 1 / 2) / (2 * (N (y p) : ℝ))
  let lam : S2BPuncIdx Sel → ℝ := fun p => 1 / (4 * (N (y p) : ℝ))
  refine ⟨d, t_max, ε, w_att, Ψ_aff, s_ring, α_ring, t_p, lam,
    hd, ht0, hε0, hw_eq, haxis, hinj, hpw, hlf, hZc, hthird,
    fun p => ⟨hs0 p, hs1 p, hsnorm p, hslt p⟩,
    fun p => ⟨(hα_props p).1, (hα_props p).2.1, hα_vec p⟩, ?_, ?_, ?_⟩
  · intro p
    have hN1 : (1 : ℝ) ≤ (N (y p) : ℝ) := by exact_mod_cast hN_pos p
    have hNpos : (0 : ℝ) < (N (y p) : ℝ) := by linarith
    dsimp only [lam]
    exact ⟨div_pos one_pos (by linarith), by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith⟩
  · intro p
    have hN1 : (1 : ℝ) ≤ (N (y p) : ℝ) := by exact_mod_cast hN_pos p
    have hNpos : (0 : ℝ) < (N (y p) : ℝ) := by linarith
    have hrk_le : (rk p : ℝ) + 1 ≤ (N (y p) : ℝ) := by exact_mod_cast hrk_lt p
    have hstep_lo : (1 / 16 : ℝ) / (N (y p) : ℝ) ≤ ((rk p : ℝ) + 1 / 2) / (2 * (N (y p) : ℝ)) := by
      rw [div_le_div_iff₀ hNpos (by linarith)]; nlinarith [Nat.cast_nonneg (α := ℝ) (rk p)]
    have hstep_hi : ((rk p : ℝ) + 1 / 2) / (2 * (N (y p) : ℝ)) + (1 / 16 : ℝ) / (N (y p) : ℝ) ≤ 1 / 2 := by
      have hsum : ((rk p : ℝ) + 1 / 2) / (2 * (N (y p) : ℝ)) + (1 / 16 : ℝ) / (N (y p) : ℝ) =
          ((rk p : ℝ) + 5 / 8) / (2 * (N (y p) : ℝ)) := by
        have hne0 : (N (y p) : ℝ) ≠ 0 := hNpos.ne'
        field_simp [hne0]; ring
      rw [hsum, div_le_iff₀ (by linarith)]; linarith
    have hlam4 : lam p / 4 = (1 / 16 : ℝ) / (N (y p) : ℝ) := by dsimp only [lam]; ring
    dsimp only [t_p]
    split_ifs <;> constructor <;> linarith
  · intro p q hpq hy_eq
    have hne := hα_ne p q hpq hy_eq
    have hNpos : (0 : ℝ) < (N (y p) : ℝ) := by exact_mod_cast hN_pos p
    have hsame_base : (if (y p).2.1.isLeft then -(3 / 4 : ℝ) else -(5 / 4 : ℝ)) =
        (if (y q).2.1.isLeft then -(3 / 4 : ℝ) else -(5 / 4 : ℝ)) := by rw [hy_eq]
    have hN_eq : (N (y p) : ℝ) = (N (y q) : ℝ) := by rw [hy_eq]
    have hpos_q : (0 : ℝ) < 2 * (N (y q) : ℝ) := by linarith
    have hiff : α_ring p < α_ring q ↔ t_p p < t_p q := by
      constructor
      · intro hlt
        have hrk : (rk p : ℝ) < (rk q : ℝ) := by exact_mod_cast hrk_mono p q hy_eq hlt
        dsimp only [t_p]; rw [hsame_base, hN_eq]
        linarith [div_lt_div_of_pos_right (by linarith : (rk p : ℝ) + 1 / 2 < (rk q : ℝ) + 1 / 2) hpos_q]
      · intro hlt
        by_contra hge; push Not at hge
        have hgt : α_ring q < α_ring p := lt_of_le_of_ne hge hne.symm
        have hrk : (rk q : ℝ) < (rk p : ℝ) := by exact_mod_cast hrk_mono q p hy_eq.symm hgt
        dsimp only [t_p] at hlt; rw [hsame_base, hN_eq] at hlt
        linarith [div_lt_div_of_pos_right (by linarith : (rk q : ℝ) + 1 / 2 < (rk p : ℝ) + 1 / 2) hpos_q]
    have hsep : lam p / 4 + lam q / 4 < |t_p p - t_p q| := by
      have hlam_sum : lam p / 4 + lam q / 4 = 1 / (8 * (N (y p) : ℝ)) := by
        dsimp only [lam]; rw [← hN_eq]; ring
      rw [hlam_sum]
      have h8pos : (0 : ℝ) < 1 / (8 * (N (y p) : ℝ)) := div_pos one_pos (by linarith)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hrk : (rk p : ℝ) + 1 ≤ (rk q : ℝ) := by exact_mod_cast hrk_mono p q hy_eq hlt
        have hdiff : t_p q - t_p p = ((rk q : ℝ) - (rk p : ℝ)) / (2 * (N (y p) : ℝ)) := by
          dsimp only [t_p]; rw [hsame_base, ← hN_eq]; ring
        have hge : 1 / (2 * (N (y p) : ℝ)) ≤ t_p q - t_p p := by
          rw [hdiff]; exact div_le_div_of_nonneg_right (by linarith) (by linarith)
        have hlt_abs : 1 / (8 * (N (y p) : ℝ)) < t_p q - t_p p := by
          have : 1 / (8 * (N (y p) : ℝ)) < 1 / (2 * (N (y p) : ℝ)) := by
            rw [div_lt_div_iff₀ (by linarith) (by linarith)]; linarith
          linarith
        rw [abs_sub_comm, abs_of_pos (by linarith)]; exact hlt_abs
      · have hrk : (rk q : ℝ) + 1 ≤ (rk p : ℝ) := by exact_mod_cast hrk_mono q p hy_eq.symm hgt
        have hdiff : t_p p - t_p q = ((rk p : ℝ) - (rk q : ℝ)) / (2 * (N (y p) : ℝ)) := by
          dsimp only [t_p]; rw [hsame_base, ← hN_eq]; ring
        have hge : 1 / (2 * (N (y p) : ℝ)) ≤ t_p p - t_p q := by
          rw [hdiff]; exact div_le_div_of_nonneg_right (by linarith) (by linarith)
        have hlt_abs : 1 / (8 * (N (y p) : ℝ)) < t_p p - t_p q := by
          have : 1 / (8 * (N (y p) : ℝ)) < 1 / (2 * (N (y p) : ℝ)) := by
            rw [div_lt_div_iff₀ (by linarith) (by linarith)]; linarith
          linarith
        rw [abs_of_pos (by linarith)]; exact hlt_abs
    exact ⟨hne, hiff, hsep⟩

private lemma sub24Seal10_spiralMap_cont (r₀ r₁ α₀ θ₁ : ℝ) :
    Continuous (sub24Seal10SpiralMap r₀ r₁ α₀ θ₁) := by
  have hcoord (i : Fin 4) : Continuous (fun z : Euc4 => z i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have hrot : Continuous (fun z : Euc4 => rotAngle2D (α₀ + z 0 * (θ₁ - α₀) + z 1) torusBaseE0) := by
    have hEq : (fun z : Euc4 => rotAngle2D (α₀ + z 0 * (θ₁ - α₀) + z 1) torusBaseE0) = fun z =>
        (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.cos (α₀ + z 0 * (θ₁ - α₀) + z 1),
          Real.sin (α₀ + z 0 * (θ₁ - α₀) + z 1)] := by
      funext z; exact sub24Seal10_rotBase_eq _
    rw [hEq]
    have hα : Continuous (fun z : Euc4 => α₀ + z 0 * (θ₁ - α₀) + z 1) :=
      (continuous_const.add ((hcoord 0).mul continuous_const)).add (hcoord 1)
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
      (continuous_pi fun i => by fin_cases i; exact Real.continuous_cos.comp hα; exact Real.continuous_sin.comp hα)
  unfold sub24Seal10SpiralMap
  exact euc2ProdToEuc4CLM.continuous.comp
    (((continuous_const.add ((hcoord 0).mul continuous_const)).smul hrot).prodMk euc4SndCLM.continuous)

private lemma sub24Seal10_isCompact_box (a b r_s r_out : ℝ) :
    IsCompact {z : Euc4 | z 0 ∈ Set.Icc a b ∧ z 1 ∈ Set.Icc (-r_s) r_s ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ r_out} := by
  let S_p : Set (Euc 2 × Euc 2) :=
    ((EuclideanSpace.equiv (Fin 2) ℝ).symm '' Set.pi Set.univ (fun i : Fin 2 =>
      match i with | ⟨0, _⟩ => Set.Icc a b | ⟨1, _⟩ => Set.Icc (-r_s) r_s)) ×ˢ
    Metric.closedBall (0 : Euc 2) r_out
  have hEq : {z : Euc4 | z 0 ∈ Set.Icc a b ∧ z 1 ∈ Set.Icc (-r_s) r_s ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ r_out} =
      euc2ProdToEuc4 '' S_p := by
    ext z; constructor
    · rintro ⟨h0, h1, hw⟩
      refine ⟨euc4ToEuc2Prod z, ⟨⟨fun i => (euc4ToEuc2Prod z).1 i, fun i _ => ?_, by ext i; rfl⟩,
        mem_closedBall_zero_iff.mpr hw⟩, euc2ProdToEuc4_euc4ToEuc2Prod z⟩
      fin_cases i; exact h0; exact h1
    · rintro ⟨⟨u, w⟩, ⟨⟨v, hv, rfl⟩, hw⟩, rfl⟩
      exact ⟨hv 0 (mem_univ _), hv 1 (mem_univ _),
        by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_closedBall_zero_iff.mp hw⟩
  rw [hEq]
  exact (((isCompact_univ_pi fun i => by fin_cases i; exact isCompact_Icc; exact isCompact_Icc).image
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous).prod (isCompact_closedBall _ _)).image
      euc2ProdToEuc4CLM.continuous

/-- **Step 2 (`sub24Seal10_simultaneous_spiralDock_slides`)**:
Given monotone target angles `t_p p` from `sub24Seal10_simultaneous_monotone_dockAngles` and ANY
per-crossing open target neighborhood `W_tgt p` of `(s2bParBdry (y p)).map (rot (t_p p) torusBaseE0, 0)`
plus ANY closed obstacle `Z_extra` disjoint from all cap cores (e.g. `TopAll` from `SwV3BSub32_04B`),
builds globally pairwise-disjoint, locally finite open supports `U_route p` and compactly-supported
`SmoothDiffeo4D M` routing slides `Φ_route p = Φ_chord p ≫ Φ_spiral p` carrying EVERY crossing
`(G.C p.1).disc.core p.2.1` AND its exact `extMap` normal fiber `‖w‖ ≤ δ_loc p` simultaneously to
`(G.C (y p)).disc.extMap (r_dock (y p) • rot (t_p p) torusBaseE0, w) ∈ W_tgt p`! -/
theorem sub24Seal10_simultaneous_spiralDock_slides
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G)
    (r_src r_ch : S2BPuncIdx Sel → ℝ) (_hr_src : ∀ p, 0 < r_src p) (hr_ch : ∀ p, 0 < r_ch p)
    {d : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq → Euc 2}
    {t_max ε : S2BPuncIdx Sel → ℝ}
    {Ψ_aff : S2BPuncIdx Sel → SmoothEucDiffeo 4}
    {s_ring α_ring t_p : S2BPuncIdx Sel → ℝ}
    (hd : ∀ i, ‖d i‖ = 1) (ht0 : ∀ p, 0 < t_max p) (hε0 : ∀ p, 0 < ε p)
    (haxis : ∀ p (s : ℝ), (Ψ_aff p).toEquiv (WithLp.toLp 2 ![s, 0, 0, 0]) =
      euc2ProdToEuc4 ((Sel.partner p.1 p.2).2.1 + (s * t_max p) • d (Sel.partner p.1 p.2).1, 0))
    (hinj : ∀ p, Set.InjOn ((G.C (Sel.partner p.1 p.2).1).disc.extMap ∘ (Ψ_aff p).toEquiv)
      (Metric.thickening (ε p) {z : Euc4 | z 0 ∈ Set.Icc (0 : ℝ) 1 ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0}))
    (hpw : Pairwise (Disjoint on fun p : S2BPuncIdx Sel =>
      ((G.C (Sel.partner p.1 p.2).1).disc.extMap ∘ (Ψ_aff p).toEquiv) ''
        Metric.thickening (ε p) {z : Euc4 | z 0 ∈ Set.Icc (0 : ℝ) 1 ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0}))
    (hlf : LocallyFinite fun p : S2BPuncIdx Sel =>
      ((G.C (Sel.partner p.1 p.2).1).disc.extMap ∘ (Ψ_aff p).toEquiv) ''
        Metric.thickening (ε p) {z : Euc4 | z 0 ∈ Set.Icc (0 : ℝ) 1 ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0})
    (hZc : ∀ p, Disjoint
      (((G.C (Sel.partner p.1 p.2).1).disc.extMap ∘ (Ψ_aff p).toEquiv) ''
        Metric.thickening (ε p) {z : Euc4 | z 0 ∈ Set.Icc (0 : ℝ) 1 ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0})
      (s2bZcore sep (Sel.partner p.1 p.2).1))
    (hthird : ∀ p i (q : ClosedD2),
      (G.C i).disc.core q ∈ ((G.C (Sel.partner p.1 p.2).1).disc.extMap ∘ (Ψ_aff p).toEquiv) ''
        Metric.thickening (ε p) {z : Euc4 | z 0 ∈ Set.Icc (0 : ℝ) 1 ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0} →
      (i = p.1 ∧ q.1 ∈ Metric.ball p.2.1.1 (r_src p)) ∨
      (i = (Sel.partner p.1 p.2).1 ∧ ∃ s ∈ Set.Icc (0 : ℝ) 1,
        dist q.1 ((Sel.partner p.1 p.2).2.1 + (s * t_max p) • d (Sel.partner p.1 p.2).1) < r_ch p))
    (hs_ring : ∀ p, 0 < s_ring p ∧ s_ring p < 1 ∧
      ‖(Sel.partner p.1 p.2).2.1 + (s_ring p * t_max p) • d (Sel.partner p.1 p.2).1‖ =
        G.r_col (Sel.partner p.1 p.2).1 ∧
      (∀ s ∈ Set.Ico (0 : ℝ) (s_ring p),
        ‖(Sel.partner p.1 p.2).2.1 + (s * t_max p) • d (Sel.partner p.1 p.2).1‖ <
          G.r_col (Sel.partner p.1 p.2).1))
    (hα_ring : ∀ p, 0 ≤ α_ring p ∧ α_ring p < 2 * Real.pi ∧
      G.r_col (Sel.partner p.1 p.2).1 • rotAngle2D (α_ring p) torusBaseE0 =
        (Sel.partner p.1 p.2).2.1 + (s_ring p * t_max p) • d (Sel.partner p.1 p.2).1)
    (hmono : ∀ p q : S2BPuncIdx Sel, p ≠ q → (Sel.partner p.1 p.2).1 = (Sel.partner q.1 q.2).1 →
      α_ring p ≠ α_ring q ∧ (α_ring p < α_ring q ↔ t_p p < t_p q) ∧ |t_p p - t_p q| < 2 * Real.pi)
    {Z_extra : Set M} (hZ_cl : IsClosed Z_extra)
    (hZ_disj : ∀ i, Disjoint (Set.range (G.C i).disc.core) Z_extra)
    (W_tgt : S2BPuncIdx Sel → Set M) (hW_open : ∀ p, IsOpen (W_tgt p))
    (hW_mem : ∀ p, (s2bParBdry (Sel.partner p.1 p.2).1).map
      ⟨(⟨rotAngle2D (t_p p) torusBaseE0, by rw [mem_closedBall_zero_iff, sub24Seal10_rotBase_norm]⟩,
        ⟨0, mem_closedBall_self zero_le_one⟩),
        by change rotAngle2D (t_p p) torusBaseE0 ∈ Metric.sphere (0 : Euc 2) 1
           rw [mem_sphere_zero_iff_norm, sub24Seal10_rotBase_norm]⟩ ∈ W_tgt p) :
    let y := fun p : S2BPuncIdx Sel => (Sel.partner p.1 p.2).1
    let v₀ := fun p : S2BPuncIdx Sel => (Sel.partner p.1 p.2).2
    ∃ (r_dock : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq → ℝ)
      (S_route : S2BPuncIdx Sel → Set M) (Φ_route : S2BPuncIdx Sel → SmoothDiffeo4D M)
      (δ_loc : S2BPuncIdx Sel → ℝ),
      (∀ i, G.r_col i < r_dock i ∧ r_dock i < 1) ∧
      (∀ p, IsCompact (S_route p)) ∧
      Pairwise (Disjoint on S_route) ∧
      LocallyFinite S_route ∧
      (∀ p, HasControlDiameter r (extra05_r1WhitRadius η_fill)
        (Set.range (G.C (y p)).disc.framing ∪ S_route p)) ∧
      (∀ p, Disjoint (S_route p) (s2bZopen Qv S1)) ∧
      (∀ p, Disjoint (S_route p) (s2bZcore sep (y p))) ∧
      (∀ p, Disjoint (S_route p) Z_extra) ∧
      (∀ p i (q : ClosedD2), (G.C i).disc.core q ∈ S_route p →
        (i = p.1 ∧ q.1 ∈ Metric.ball p.2.1.1 (r_src p)) ∨
        (i = y p ∧ ((∃ s ∈ Set.Icc (0 : ℝ) 1,
            dist q.1 ((v₀ p).1 + (s * t_max p) • d (y p)) < r_ch p) ∨
          (∃ s ∈ Set.Icc (0 : ℝ) 1,
            dist q.1 ((G.r_col (y p) + s * (r_dock (y p) - G.r_col (y p))) •
              rotAngle2D (α_ring p + s * (t_p p - α_ring p)) torusBaseE0) < r_ch p)))) ∧
      (∀ p (x : M), x ∉ S_route p → Φ_route p x = x) ∧
      (∀ p, MapsTo (Φ_route p) (S_route p) (S_route p)) ∧
      (∀ p, 0 < δ_loc p) ∧
      (∀ p (w : Euc 2), ‖w‖ ≤ δ_loc p →
        Φ_route p ((G.C (y p)).disc.extMap (euc2ProdToEuc4 ((v₀ p).1, w))) =
          (G.C (y p)).disc.extMap (euc2ProdToEuc4 (r_dock (y p) • rotAngle2D (t_p p) torusBaseE0, w)) ∧
        Φ_route p ((G.C (y p)).disc.extMap (euc2ProdToEuc4 ((v₀ p).1, w))) ∈ W_tgt p) := by
  classical
  intro y v₀
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let K_seg : Set Euc4 := {z : Euc4 | z 0 ∈ Set.Icc (0 : ℝ) 1 ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0}
  let Φ_tube : S2BPuncIdx Sel → Euc4 → M := fun p => (G.C (y p)).disc.extMap ∘ (Ψ_aff p).toEquiv
  let U_tube : S2BPuncIdx Sel → Set Euc4 := fun p => Metric.thickening (ε p) K_seg
  -- Step 1: Per-cap uniform docking radius `r_dock i ∈ (G.r_col i, 1)` landing every `p` on `i` in `W_tgt p`.
  have hr_each : ∀ p : S2BPuncIdx Sel,
      ∃ r_min : ℝ, G.r_col (y p) < r_min ∧ r_min < 1 ∧
        ∀ r' : ℝ, r_min ≤ r' → r' < 1 →
          (G.C (y p)).disc.extMap (euc2ProdToEuc4 (r' • rotAngle2D (t_p p) torusBaseE0, 0)) ∈ W_tgt p := by
    intro p
    let u_bdy : ClosedD2 := ⟨rotAngle2D (t_p p) torusBaseE0, by
      rw [mem_closedBall_zero_iff, sub24Seal10_rotBase_norm]⟩
    have hcont : Continuous (fun s : ℝ =>
        (G.C (y p)).disc.extMap (euc2ProdToEuc4 (s • rotAngle2D (t_p p) torusBaseE0, 0))) :=
      (G.C (y p)).disc.contMDiff_extMap.continuous.comp
        (euc2ProdToEuc4CLM.continuous.comp ((continuous_id.smul continuous_const).prodMk continuous_const))
    have h1_mem : (G.C (y p)).disc.extMap (euc2ProdToEuc4 ((1 : ℝ) • rotAngle2D (t_p p) torusBaseE0, 0)) ∈ W_tgt p := by
      rw [one_smul]
      let pa : attachingRegion := ⟨(u_bdy, ⟨0, mem_closedBall_self zero_le_one⟩),
        by change rotAngle2D (t_p p) torusBaseE0 ∈ Metric.sphere (0 : Euc 2) 1
           rw [mem_sphere_zero_iff_norm, sub24Seal10_rotBase_norm]⟩
      change (G.C (y p)).disc.extMap (handleToEuc4 pa.1) ∈ W_tgt p
      rw [(G.C (y p)).disc.extMap_eq, (G.C (y p)).disc.agrees_boundary pa]; exact hW_mem p
    obtain ⟨δ, hδ0, hδ⟩ := Metric.isOpen_iff.mp ((hW_open p).preimage hcont) 1 h1_mem
    refine ⟨max ((G.r_col (y p) + 1) / 2) (1 - δ / 2),
      lt_of_lt_of_le (by linarith [(G.hr_col (y p)).2]) (le_max_left _ _),
      max_lt (by linarith [(G.hr_col (y p)).2]) (by linarith), fun r' hr1 hr2 => hδ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]
    linarith [le_max_right ((G.r_col (y p) + 1) / 2) (1 - δ / 2)]
  choose r_min hrmin_gt hrmin_lt1 hrmin_ok using hr_each
  let S_fin (i : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) : Finset (S2BPuncIdx Sel) :=
    (sub24Seal10_partnerCap_crossings_finite Sel i).toFinset
  have hr_cap : ∀ i : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      ∃ r_d : ℝ, G.r_col i < r_d ∧ r_d < 1 ∧
        ∀ p : S2BPuncIdx Sel, y p = i → r_min p ≤ r_d := fun i => by
    let vals : Finset ℝ := insert ((G.r_col i + 1) / 2) ((S_fin i).image r_min)
    have hne : vals.Nonempty := Finset.insert_nonempty _ _
    let r_d : ℝ := vals.max' hne
    refine ⟨r_d, lt_of_lt_of_le (by linarith [(G.hr_col i).2])
        (Finset.le_max' vals _ (Finset.mem_insert_self _ _)), ?_, ?_⟩
    · refine (Finset.max'_lt_iff vals hne).mpr fun v hv => ?_
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · linarith [(G.hr_col i).2]
      · rcases Finset.mem_image.mp hv' with ⟨p, _, rfl⟩; exact hrmin_lt1 p
    · intro p hp
      exact Finset.le_max' vals _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem r_min
        ((Set.Finite.mem_toFinset _).mpr hp)))
  choose r_dock hrd_gt hrd_lt1 hrd_ge using hr_cap
  have hrcol_pos (i : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) : 0 < G.r_col i := by
    linarith [(G.hr_col i).1]
  have hdock_in_W (p : S2BPuncIdx Sel) :
      (G.C (y p)).disc.extMap (euc2ProdToEuc4 (r_dock (y p) • rotAngle2D (t_p p) torusBaseE0, 0)) ∈ W_tgt p :=
    hrmin_ok p (r_dock (y p)) (hrd_ge (y p) p rfl) (hrd_lt1 (y p))
  -- Step 2: Compact 1D curves `K_ch p`, `K_sp p`, and `Γ p = K_ch p ∪ K_sp p`.
  let chU (p : S2BPuncIdx Sel) (s : ℝ) : Euc 2 := (v₀ p).1 + (s * t_max p) • d (y p)
  let spU (p : S2BPuncIdx Sel) (s : ℝ) : Euc 2 :=
    (G.r_col (y p) + s * (r_dock (y p) - G.r_col (y p))) •
      rotAngle2D (α_ring p + s * (t_p p - α_ring p)) torusBaseE0
  have hch_lt1 (p : S2BPuncIdx Sel) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) (s_ring p)) :
      ‖chU p s‖ ≤ G.r_col (y p) := by
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · exact (hs_ring p).2.2.1.le
    · exact ((hs_ring p).2.2.2 s ⟨hs.1, hlt⟩).le
  have hsp_norm (p : S2BPuncIdx Sel) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      ‖spU p s‖ = G.r_col (y p) + s * (r_dock (y p) - G.r_col (y p)) := by
    dsimp only [spU]
    have hpos : 0 ≤ G.r_col (y p) + s * (r_dock (y p) - G.r_col (y p)) := by
      nlinarith [hrcol_pos (y p), hrd_gt (y p), hs.1]
    rw [norm_smul, Real.norm_of_nonneg hpos, sub24Seal10_rotBase_norm, mul_one]
  have hsp_bounds (p : S2BPuncIdx Sel) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      G.r_col (y p) ≤ ‖spU p s‖ ∧ ‖spU p s‖ ≤ r_dock (y p) := by
    rw [hsp_norm p s hs]
    exact ⟨by nlinarith [hrd_gt (y p), hs.1], by nlinarith [hrd_gt (y p), hs.2]⟩
  let chPt (p : S2BPuncIdx Sel) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) (s_ring p)) : ClosedD2 :=
    ⟨chU p s, mem_closedBall_zero_iff.mpr ((hch_lt1 p s hs).trans (G.hr_col (y p)).2.le)⟩
  let spPt (p : S2BPuncIdx Sel) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : ClosedD2 :=
    ⟨spU p s, mem_closedBall_zero_iff.mpr ((hsp_bounds p s hs).2.trans (hrd_lt1 (y p)).le)⟩
  let Ψ_ch (p : S2BPuncIdx Sel) : SmoothEucDiffeo 4 :=
    swAlphaBody05_affineStrip4D (v₀ p).1 (d (y p)) (hd (y p)) (ht0 p)
  let Φ_ch_chart (p : S2BPuncIdx Sel) : Euc4 → M := (G.C (y p)).disc.extMap ∘ (Ψ_ch p).toEquiv
  let Φ_sp_chart (p : S2BPuncIdx Sel) : Euc4 → M :=
    (G.C (y p)).disc.extMap ∘ sub24Seal10SpiralMap (G.r_col (y p)) (r_dock (y p)) (α_ring p) (t_p p)
  let K_ch_dom (p : S2BPuncIdx Sel) : Set Euc4 :=
    {z : Euc4 | z 0 ∈ Set.Icc (0 : ℝ) (s_ring p) ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0}
  have hKch_eq (p : S2BPuncIdx Sel) :
      K_ch_dom p = (fun s : ℝ => (WithLp.toLp 2 ![s, 0, 0, 0] : Euc4)) '' Set.Icc 0 (s_ring p) := by
    ext z; constructor
    · rintro ⟨h0, h1, h2, h3⟩; refine ⟨z 0, h0, ?_⟩; ext i; fin_cases i <;> simp [h1, h2, h3]
    · rintro ⟨s, hs, rfl⟩; exact ⟨hs, rfl, rfl, rfl⟩
  have hKseg_eq : K_seg = (fun s : ℝ => (WithLp.toLp 2 ![s, 0, 0, 0] : Euc4)) '' Set.Icc 0 1 := by
    ext z; constructor
    · rintro ⟨h0, h1, h2, h3⟩; refine ⟨z 0, h0, ?_⟩; ext i; fin_cases i <;> simp [h1, h2, h3]
    · rintro ⟨s, hs, rfl⟩; exact ⟨hs, rfl, rfl, rfl⟩
  have hseg_cont : Continuous (fun s : ℝ => (WithLp.toLp 2 ![s, 0, 0, 0] : Euc4)) :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp
      (continuous_pi fun i => by fin_cases i; exact continuous_id; all_goals exact continuous_const)
  have hKch_dom_cpt (p : S2BPuncIdx Sel) : IsCompact (K_ch_dom p) := by
    rw [hKch_eq p]; exact isCompact_Icc.image hseg_cont
  have hKseg_cpt : IsCompact K_seg := by rw [hKseg_eq]; exact isCompact_Icc.image hseg_cont
  have hΦch_axis (p : S2BPuncIdx Sel) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) (s_ring p)) :
      Φ_ch_chart p (WithLp.toLp 2 ![s, 0, 0, 0]) = (G.C (y p)).disc.core (chPt p s hs) := by
    change (G.C (y p)).disc.extMap ((Ψ_ch p).toEquiv (WithLp.toLp 2 ![s, 0, 0, 0])) = _
    rw [swAlphaBody05_affineStrip4D_axis (v₀ p).1 (d (y p)) (hd (y p)) (ht0 p) s]
    exact (G.C (y p)).disc.extMap_eq (chPt p s hs, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hΦch_eq_tube (p : S2BPuncIdx Sel) (s : ℝ) :
      Φ_ch_chart p (WithLp.toLp 2 ![s, 0, 0, 0]) = Φ_tube p (WithLp.toLp 2 ![s, 0, 0, 0]) := by
    change (G.C (y p)).disc.extMap ((Ψ_ch p).toEquiv _) = (G.C (y p)).disc.extMap ((Ψ_aff p).toEquiv _)
    rw [swAlphaBody05_affineStrip4D_axis (v₀ p).1 (d (y p)) (hd (y p)) (ht0 p) s, haxis p s]
  have hΦsp_axis (p : S2BPuncIdx Sel) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      Φ_sp_chart p (WithLp.toLp 2 ![s, 0, 0, 0]) = (G.C (y p)).disc.core (spPt p s hs) := by
    change (G.C (y p)).disc.extMap (sub24Seal10SpiralMap _ _ _ _ (WithLp.toLp 2 ![s, 0, 0, 0])) = _
    have hsp_e : sub24Seal10SpiralMap (G.r_col (y p)) (r_dock (y p)) (α_ring p) (t_p p)
        (WithLp.toLp 2 ![s, 0, 0, 0]) = handleToEuc4 (spPt p s hs, ⟨0, mem_closedBall_self zero_le_one⟩) := by
      unfold sub24Seal10SpiralMap handleToEuc4
      congr 1; apply Prod.ext
      · change (G.r_col (y p) + s * (r_dock (y p) - G.r_col (y p))) •
            rotAngle2D (α_ring p + s * (t_p p - α_ring p) + 0) torusBaseE0 = spU p s
        rw [add_zero]
      · ext i; fin_cases i <;> rfl
    rw [hsp_e]; exact (G.C (y p)).disc.extMap_eq (spPt p s hs, ⟨0, mem_closedBall_self zero_le_one⟩)
  let K_ch (p : S2BPuncIdx Sel) : Set M := Φ_ch_chart p '' K_ch_dom p
  let K_sp (p : S2BPuncIdx Sel) : Set M := Φ_sp_chart p '' K_seg
  let Γ (p : S2BPuncIdx Sel) : Set M := K_ch p ∪ K_sp p
  have hΦch_cont (p : S2BPuncIdx Sel) : Continuous (Φ_ch_chart p) :=
    (G.C (y p)).disc.contMDiff_extMap.continuous.comp (Ψ_ch p).contDiff_toFun.continuous
  have hΦsp_cont (p : S2BPuncIdx Sel) : Continuous (Φ_sp_chart p) :=
    (G.C (y p)).disc.contMDiff_extMap.continuous.comp (sub24Seal10_spiralMap_cont _ _ _ _)
  have hKch_sub_tube (p : S2BPuncIdx Sel) : K_ch p ⊆ Φ_tube p '' U_tube p := by
    rintro _ ⟨z, hz, rfl⟩
    rw [hKch_eq p] at hz; rcases hz with ⟨s, hs, rfl⟩
    refine ⟨WithLp.toLp 2 ![s, 0, 0, 0],
      Metric.self_subset_thickening (hε0 p) K_seg ⟨⟨hs.1, hs.2.trans (hs_ring p).2.1.le⟩, rfl, rfl, rfl⟩,
      (hΦch_eq_tube p s).symm⟩
  have hΓ_sub_core (p : S2BPuncIdx Sel) : Γ p ⊆ Set.range (G.C (y p)).disc.core := by
    rintro _ (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
    · rw [hKch_eq p] at hz; rcases hz with ⟨s, hs, rfl⟩
      exact ⟨chPt p s hs, (hΦch_axis p s hs).symm⟩
    · rw [hKseg_eq] at hz; rcases hz with ⟨s, hs, rfl⟩
      exact ⟨spPt p s hs, (hΦsp_axis p s hs).symm⟩
  have hΓ_cpt (p : S2BPuncIdx Sel) : IsCompact (Γ p) :=
    ((hKch_dom_cpt p).image (hΦch_cont p)).union (hKseg_cpt.image (hΦsp_cont p))
  have hΓ_ne (p : S2BPuncIdx Sel) : (Γ p).Nonempty :=
    ⟨Φ_ch_chart p (WithLp.toLp 2 ![0, 0, 0, 0]),
      Or.inl ⟨WithLp.toLp 2 ![0, 0, 0, 0], ⟨⟨le_rfl, (hs_ring p).1.le⟩, rfl, rfl, rfl⟩, rfl⟩⟩
  -- Pairwise disjointness of `Γ p = K_ch p ∪ K_sp p`.
  have hsp_disj_ch : ∀ p q : S2BPuncIdx Sel, p ≠ q → Disjoint (K_sp p) (K_ch q) := by
    intro p q hpq
    rw [Set.disjoint_left]
    rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
    rw [hKseg_eq] at hz₁; rcases hz₁ with ⟨s₁, hs₁, rfl⟩
    rw [hKch_eq q] at hz₂; rcases hz₂ with ⟨s₂, hs₂, rfl⟩
    rw [hΦsp_axis p s₁ hs₁, hΦch_axis q s₂ hs₂] at hEq
    by_cases hy : y p = y q
    · have hEq' : (G.C (y p)).disc.core (spPt p s₁ hs₁) = (G.C (y p)).disc.core (chPt q s₂ hs₂) := by
        have htr : ∀ {i₁ i₂ : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq} (_ : i₁ = i₂) {u₁ u₂ : ClosedD2},
            (G.C i₂).disc.core u₂ = (G.C i₁).disc.core u₁ →
            (G.C i₁).disc.core u₁ = (G.C i₁).disc.core u₂ := by
          rintro i _ rfl _ _ h; exact h.symm
        exact htr hy hEq
      have hu_eq : spPt p s₁ hs₁ = chPt q s₂ hs₂ := by
        by_contra hne
        exact not_lt_of_ge (hsp_bounds p s₁ hs₁).1 (G.hit_lt_rcol_self (y p) _ _ hne hEq').1
      have hval_eq : spU p s₁ = chU q s₂ := congrArg Subtype.val hu_eq
      have hnorm_eq : ‖spU p s₁‖ = ‖chU q s₂‖ := congrArg norm hval_eq
      have hge := (hsp_bounds p s₁ hs₁).1
      have hle := hch_lt1 q s₂ hs₂
      rw [← hy] at hle
      have hs1_zero : s₁ = 0 := by
        have := hsp_norm p s₁ hs₁; nlinarith [hrd_gt (y p), hs₁.1]
      have hs2_ring : s₂ = s_ring q := by
        by_contra hne
        have hlt : ‖chU q s₂‖ < G.r_col (y q) := (hs_ring q).2.2.2 s₂ ⟨hs₂.1, lt_of_le_of_ne hs₂.2 hne⟩
        rw [← hy] at hlt; linarith
      have hsame_u : chU p (s_ring p) = chU q (s_ring q) := by
        have h1 : spU p 0 = chU p (s_ring p) := by
          dsimp only [spU, chU]; rw [zero_mul, add_zero, zero_mul, add_zero]; exact (hα_ring p).2.2
        have h2 : spU p s₁ = chU q s₂ := congrArg Subtype.val hu_eq
        rw [hs1_zero, hs2_ring] at h2; exact h1.symm.trans h2
      have hpt_eq : Φ_tube p (WithLp.toLp 2 ![s_ring p, 0, 0, 0]) =
          Φ_tube q (WithLp.toLp 2 ![s_ring q, 0, 0, 0]) := by
        dsimp only [Φ_tube, Function.comp_def]
        rw [haxis p (s_ring p), haxis q (s_ring q), hy]; exact congrArg _ (congrArg _ (Prod.ext hsame_u rfl))
      exact Set.disjoint_left.mp (hpw hpq)
        ⟨_, Metric.self_subset_thickening (hε0 p) K_seg ⟨⟨(hs_ring p).1.le, (hs_ring p).2.1.le⟩, rfl, rfl, rfl⟩, rfl⟩
        ⟨_, Metric.self_subset_thickening (hε0 q) K_seg ⟨⟨(hs_ring q).1.le, (hs_ring q).2.1.le⟩, rfl, rfl, rfl⟩, hpt_eq.symm⟩
    · exact not_lt_of_ge (hsp_bounds p s₁ hs₁).1 (G.hit_lt_rcol_pair (y p) (y q) hy _ _ hEq.symm).1
  have hsp_pw : Pairwise (Disjoint on K_sp) := by
    intro p q hpq
    change Disjoint (K_sp p) (K_sp q)
    rw [Set.disjoint_left]
    rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
    rw [hKseg_eq] at hz₁ hz₂
    rcases hz₁ with ⟨s₁, hs₁, rfl⟩; rcases hz₂ with ⟨s₂, hs₂, rfl⟩
    rw [hΦsp_axis p s₁ hs₁, hΦsp_axis q s₂ hs₂] at hEq
    by_cases hy : y p = y q
    · have hEq' : (G.C (y p)).disc.core (spPt p s₁ hs₁) = (G.C (y p)).disc.core (spPt q s₂ hs₂) := by
        have htr : ∀ {i₁ i₂ : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq} (_ : i₁ = i₂) {u₁ u₂ : ClosedD2},
            (G.C i₂).disc.core u₂ = (G.C i₁).disc.core u₁ →
            (G.C i₁).disc.core u₁ = (G.C i₁).disc.core u₂ := by
          rintro i _ rfl _ _ h; exact h.symm
        exact htr hy hEq
      have hu_eq : spPt p s₁ hs₁ = spPt q s₂ hs₂ := by
        by_contra hne
        exact not_lt_of_ge (hsp_bounds p s₁ hs₁).1 (G.hit_lt_rcol_self (y p) _ _ hne hEq').1
      have hval_eq : spU p s₁ = spU q s₂ := congrArg Subtype.val hu_eq
      have hnorm_eq : ‖spU p s₁‖ = ‖spU q s₂‖ := congrArg norm hval_eq
      rw [hsp_norm p s₁ hs₁, hsp_norm q s₂ hs₂, ← hy] at hnorm_eq
      have hs_eq : s₁ = s₂ := by nlinarith [hrd_gt (y p)]
      have hvec : spU p s₁ = spU q s₁ := hs_eq ▸ hval_eq
      dsimp only [spU] at hvec; rw [← hy] at hvec
      have hrpos : 0 < G.r_col (y p) + s₁ * (r_dock (y p) - G.r_col (y p)) := by
        nlinarith [hrcol_pos (y p), hrd_gt (y p), hs₁.1]
      have hrot_eq : rotAngle2D (α_ring p + s₁ * (t_p p - α_ring p)) torusBaseE0 =
          rotAngle2D (α_ring q + s₁ * (t_p q - α_ring q)) torusBaseE0 :=
        smul_right_injective (Euc 2) hrpos.ne' hvec
      obtain ⟨hαne, hiff, htdiff⟩ := hmono p q hpq hy
      rcases lt_or_gt_of_ne hαne with hlt | hgt
      · have htp_lt : t_p p < t_p q := hiff.mp hlt
        have hdiff_pos : 0 < (α_ring q + s₁ * (t_p q - α_ring q)) - (α_ring p + s₁ * (t_p p - α_ring p)) := by
          have hlin : (α_ring q + s₁ * (t_p q - α_ring q)) - (α_ring p + s₁ * (t_p p - α_ring p)) =
              (1 - s₁) * (α_ring q - α_ring p) + s₁ * (t_p q - t_p p) := by ring
          rw [hlin]
          by_cases hs0 : s₁ = 0
          · subst hs0; linarith
          · nlinarith [lt_of_le_of_ne hs₁.1 (Ne.symm hs0), hs₁.2]
        have hdiff_lt : (α_ring q + s₁ * (t_p q - α_ring q)) - (α_ring p + s₁ * (t_p p - α_ring p)) < 2 * Real.pi := by
          have hlin : (α_ring q + s₁ * (t_p q - α_ring q)) - (α_ring p + s₁ * (t_p p - α_ring p)) =
              (1 - s₁) * (α_ring q - α_ring p) + s₁ * (t_p q - t_p p) := by ring
          have h1 : α_ring q - α_ring p < 2 * Real.pi := by linarith [(hα_ring p).1, (hα_ring q).2.1]
          have h2 : t_p q - t_p p < 2 * Real.pi := by linarith [(abs_lt.mp htdiff).1]
          rw [hlin]
          by_cases hs0 : s₁ = 0
          · subst hs0; linarith
          · nlinarith [lt_of_le_of_ne hs₁.1 (Ne.symm hs0), hs₁.2]
        exact sub24Seal10_rotBase_ne_of_lt (by linarith) hdiff_lt hrot_eq
      · have htp_gt : t_p q < t_p p := (hmono q p hpq.symm hy.symm).2.1.mp hgt
        have hdiff_pos : 0 < (α_ring p + s₁ * (t_p p - α_ring p)) - (α_ring q + s₁ * (t_p q - α_ring q)) := by
          have hlin : (α_ring p + s₁ * (t_p p - α_ring p)) - (α_ring q + s₁ * (t_p q - α_ring q)) =
              (1 - s₁) * (α_ring p - α_ring q) + s₁ * (t_p p - t_p q) := by ring
          rw [hlin]
          by_cases hs0 : s₁ = 0
          · subst hs0; linarith
          · nlinarith [lt_of_le_of_ne hs₁.1 (Ne.symm hs0), hs₁.2]
        have hdiff_lt : (α_ring p + s₁ * (t_p p - α_ring p)) - (α_ring q + s₁ * (t_p q - α_ring q)) < 2 * Real.pi := by
          have hlin : (α_ring p + s₁ * (t_p p - α_ring p)) - (α_ring q + s₁ * (t_p q - α_ring q)) =
              (1 - s₁) * (α_ring p - α_ring q) + s₁ * (t_p p - t_p q) := by ring
          have h1 : α_ring p - α_ring q < 2 * Real.pi := by linarith [(hα_ring q).1, (hα_ring p).2.1]
          have h2 : t_p p - t_p q < 2 * Real.pi := by linarith [(abs_lt.mp htdiff).2]
          rw [hlin]
          by_cases hs0 : s₁ = 0
          · subst hs0; linarith
          · nlinarith [lt_of_le_of_ne hs₁.1 (Ne.symm hs0), hs₁.2]
        exact sub24Seal10_rotBase_ne_of_lt (by linarith) hdiff_lt hrot_eq.symm
    · exact not_lt_of_ge (hsp_bounds p s₁ hs₁).1 (G.hit_lt_rcol_pair (y p) (y q) hy _ _ hEq.symm).1
  have hΓ_pw : Pairwise (Disjoint on Γ) := fun p q hpq =>
    (((hpw hpq).mono (hKch_sub_tube p) (hKch_sub_tube q)).union_right (hsp_disj_ch q p hpq.symm).symm).union_left
      ((hsp_disj_ch p q hpq).union_right (hsp_pw hpq))
  have hLF_pullback : ∀ (S : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq → Set M), LocallyFinite S →
      LocallyFinite (fun p : S2BPuncIdx Sel => S (y p)) := fun S hS z => by
    obtain ⟨N₀, hNz, hNfin⟩ := hS z
    refine ⟨N₀, hNz, ?_⟩
    have hSub : (fun p : S2BPuncIdx Sel => Sel.partner p.1 p.2) '' {p | (S (y p) ∩ N₀).Nonempty} ⊆
        ⋃ i ∈ {i | (S i ∩ N₀).Nonempty}, ({i} : Set _) ×ˢ
          {v : ClosedD2 | ∃ x u, Sel.partner x u = (i, v)} := by
      rintro _ ⟨p, hp, rfl⟩; exact mem_biUnion hp ⟨rfl, p.1, p.2, rfl⟩
    exact ((hNfin.biUnion fun i _ => (Set.finite_singleton i).prod (Sel.partner_set_fin i)).subset
      hSub).of_finite_image (swAlphaBody06_partner_injective Sel).injOn
  have hΓ_lf : LocallyFinite Γ :=
    (hLF_pullback (fun i => Set.range (G.C i).disc.framing) G.lf).subset fun p =>
      (hΓ_sub_core p).trans (G.C (y p)).disc.range_core_subset
  -- Step 3: Voronoi open rooms `V_sep p ⊇ Γ p`, control-diameter rooms `W_cap i`, and closed obstacles.
  obtain ⟨V_sep, hVsep_open, hVsep_sub, hVsep_pw⟩ :=
    r2b_voronoi_open_sep Γ hΓ_cpt hΓ_ne hΓ_pw hΓ_lf
  obtain ⟨V_lf, hVlf_open, hVlf_sub, hVlf_lf⟩ := exists_locallyFinite_open_expansion _ G.lf
  have hW_exists : ∀ i : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      ∃ W : Set M, IsOpen W ∧ Set.range (G.C i).disc.framing ⊆ W ∧
        HasControlDiameter r (extra05_r1WhitRadius η_fill) W := fun i =>
    s2b_exists_open_nhd_controlDiam P.continuous_r (isCompact_range (G.C i).disc.framing.continuous)
      (match i with
      | ⟨k, ⟨.inl j, hpar⟩⟩ => (sep.hCpar_small k j hpar).1.mono (G.sub _)
      | ⟨k, ⟨.inr j, hpar⟩⟩ => (sep.hCpar_small k j hpar).2.mono (G.sub _))
  choose W_cap hWcap_open hWcap_fr hWcap_diam using hW_exists
  have hZopen_cl : IsClosed (s2bZopen Qv S1) :=
    (((s2b_stage1_thickening_lf S1).isClosed_iUnion fun l =>
      (S1.T l).stage.toThickened.isCompact_thickening.isClosed).union
      (v0Stage4Obs_isClosed Qv hLift)).union
      (extra05E_crescentUnion_isClosed Qv hLift hFull)
  have hZcore_cl (i : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) : IsClosed (s2bZcore sep i) :=
    (SwarmV5Close.isClosed_v5cStage1ExtObstacle S1 i.1).union (s2b_isClosed_iUnion_MA1_exactDualCore sep)
  let far_sp (p : S2BPuncIdx Sel) (i : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) : Set ClosedD2 :=
    {q : ClosedD2 | i = y p → ∀ s ∈ Set.Icc (0 : ℝ) 1, r_ch p ≤ dist q.1 (spU p s)}
  let obs_sp (p : S2BPuncIdx Sel) : Set M := ⋃ i, (G.C i).disc.core '' far_sp p i
  have hobs_sp_cl (p : S2BPuncIdx Sel) : IsClosed (obs_sp p) := by
    have hch_cl : IsClosed {q : ClosedD2 | ∀ s ∈ Set.Icc (0 : ℝ) 1, r_ch p ≤ dist q.1 (spU p s)} := by
      have hEq : {q : ClosedD2 | ∀ s ∈ Set.Icc (0 : ℝ) 1, r_ch p ≤ dist q.1 (spU p s)} =
          ⋂ s ∈ Set.Icc (0 : ℝ) 1, {q : ClosedD2 | r_ch p ≤ dist q.1 (spU p s)} := by ext q; simp
      rw [hEq]
      exact isClosed_biInter fun s _ => isClosed_le continuous_const (continuous_subtype_val.dist continuous_const)
    exact (G.lf.subset fun i => (image_subset_range _ _).trans (G.C i).disc.range_core_subset).isClosed_iUnion
      fun i => (((if h : i = y p then by simpa [far_sp, h] using hch_cl
        else by simp [far_sp, h]) : IsClosed (far_sp p i)).isCompact.image
        (G.C i).disc.core.continuous).isClosed
  have hKsp_disj_obs (p : S2BPuncIdx Sel) : Disjoint (K_sp p) (obs_sp p) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hmem
    rw [hKseg_eq] at hz; rcases hz with ⟨s, hs, rfl⟩
    rw [hΦsp_axis p s hs] at hmem
    obtain ⟨i, q, hq, hEq⟩ := mem_iUnion.mp hmem
    by_cases hi : i = y p
    · subst hi
      have hq_eq : q = spPt p s hs := by
        by_contra hne
        exact not_lt_of_ge (hsp_bounds p s hs).1 (G.hit_lt_rcol_self (y p) q (spPt p s hs) hne hEq).2
      have hle := hq rfl s hs; rw [hq_eq, dist_self] at hle; linarith [hr_ch p]
    · exact not_lt_of_ge (hsp_bounds p s hs).1 (G.hit_lt_rcol_pair i (y p) hi q _ hEq).2
  -- Step 4: Build chord slide `Φ_ch p` and spiral slide `Φ_sp p` per `p` inside `V_room_ch p`, `V_room_sp p`.
  let V_room_ch (p : S2BPuncIdx Sel) : Set M :=
    V_sep p ∩ W_cap (y p) ∩ (Φ_tube p '' U_tube p) ∩ (s2bZopen Qv S1)ᶜ ∩ Z_extraᶜ
  let V_room_sp (p : S2BPuncIdx Sel) : Set M :=
    V_sep p ∩ V_lf (y p) ∩ W_cap (y p) ∩ (s2bZopen Qv S1)ᶜ ∩ (s2bZcore sep (y p))ᶜ ∩ Z_extraᶜ ∩ (obs_sp p)ᶜ
  have hBuild_one : ∀ p : S2BPuncIdx Sel,
      ∃ (B_ch B_sp : Set M) (Φ_ch Φ_sp : SmoothDiffeo4D M) (δ_p : ℝ),
        IsCompact B_ch ∧ IsCompact B_sp ∧
        B_ch ⊆ V_room_ch p ∧ B_sp ⊆ V_room_sp p ∧
        (∀ x : M, x ∉ B_ch → Φ_ch x = x) ∧ MapsTo Φ_ch B_ch B_ch ∧
        (∀ x : M, x ∉ B_sp → Φ_sp x = x) ∧ MapsTo Φ_sp B_sp B_sp ∧
        0 < δ_p ∧
        (∀ w : Euc 2, ‖w‖ ≤ δ_p →
          Φ_ch ((G.C (y p)).disc.extMap (euc2ProdToEuc4 ((v₀ p).1, w))) =
            (G.C (y p)).disc.extMap (euc2ProdToEuc4 (chU p (s_ring p), w)) ∧
          Φ_sp ((G.C (y p)).disc.extMap (euc2ProdToEuc4 (chU p (s_ring p), w))) =
            (G.C (y p)).disc.extMap (euc2ProdToEuc4 (r_dock (y p) • rotAngle2D (t_p p) torusBaseE0, w)) ∧
          (G.C (y p)).disc.extMap (euc2ProdToEuc4 (r_dock (y p) • rotAngle2D (t_p p) torusBaseE0, w)) ∈ W_tgt p) := by
    intro p
    obtain ⟨U_bij, hUbij_open, hUbij_sub, hUbij⟩ := (G.C (y p)).exists_open_bij_nhds
    -- 4A: Open chord tube around `K_ch_dom p` inside `V_room_ch p`.
    let U_ch_pre : Set Euc4 :=
      ((Ψ_ch p).toEquiv ⁻¹' U_bij) ∩
      (Φ_ch_chart p ⁻¹' (V_sep p ∩ W_cap (y p) ∩ (s2bZopen Qv S1)ᶜ ∩ Z_extraᶜ)) ∩
      ((Ψ_aff p).toEquiv.symm ∘ (Ψ_ch p).toEquiv) ⁻¹' U_tube p
    have hUch_open : IsOpen U_ch_pre :=
      ((hUbij_open.preimage (Ψ_ch p).contDiff_toFun.continuous).inter
        ((((((hVsep_open p).inter (hWcap_open (y p))).inter hZopen_cl.isOpen_compl).inter
          hZ_cl.isOpen_compl).preimage (hΦch_cont p)))).inter
        (Metric.isOpen_thickening.preimage ((Ψ_aff p).contDiff_invFun.continuous.comp (Ψ_ch p).contDiff_toFun.continuous))
    have hKch_sub_U : K_ch_dom p ⊆ U_ch_pre := fun z hz => by
      rw [hKch_eq p] at hz; rcases hz with ⟨s, hs, rfl⟩
      have hcore := hΦch_axis p s hs
      refine ⟨⟨?_, ⟨⟨⟨hVsep_sub p (Or.inl ⟨_, ⟨hs, rfl, rfl, rfl⟩, rfl⟩),
          hWcap_fr (y p) ((G.C (y p)).disc.range_core_subset ⟨chPt p s hs, hcore.symm⟩)⟩, ?_⟩, ?_⟩⟩, ?_⟩
      · change (Ψ_ch p).toEquiv _ ∈ U_bij
        rw [swAlphaBody05_affineStrip4D_axis (v₀ p).1 (d (y p)) (hd (y p)) (ht0 p) s]
        exact hUbij_sub ⟨(chPt p s hs, ⟨0, mem_closedBall_self zero_le_one⟩), trivial, rfl⟩
      · rw [hcore]
        exact G.open_disj (y p) (chPt p s hs)
          (mem_ball_zero_iff.mpr ((hch_lt1 p s hs).trans_lt (G.hr_col (y p)).2))
      · rw [hcore]
        exact Set.disjoint_left.mp (hZ_disj (y p)) ⟨chPt p s hs, rfl⟩
      · change (Ψ_aff p).toEquiv.symm ((Ψ_ch p).toEquiv _) ∈ U_tube p
        have hEq : (Ψ_ch p).toEquiv (WithLp.toLp 2 ![s, 0, 0, 0]) = (Ψ_aff p).toEquiv (WithLp.toLp 2 ![s, 0, 0, 0]) := by
          rw [swAlphaBody05_affineStrip4D_axis (v₀ p).1 (d (y p)) (hd (y p)) (ht0 p) s, haxis p s]
        rw [hEq, Equiv.symm_apply_apply]
        exact Metric.self_subset_thickening (hε0 p) K_seg ⟨⟨hs.1, hs.2.trans (hs_ring p).2.1.le⟩, rfl, rfl, rfl⟩
    have hΦch_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ_ch_chart p) U_ch_pre :=
      ((G.C (y p)).disc.contMDiff_extMap.contMDiffOn (s := Set.univ)).comp
        (Ψ_ch p).contDiff_toFun.contMDiff.contMDiffOn (fun _ _ => Set.mem_univ _)
    have hΦch_bij : ∀ z ∈ U_ch_pre,
        Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_ch_chart p z) ∘ Φ_ch_chart p) z) := fun z hz => by
      let c := chartAt Euc4 (Φ_ch_chart p z)
      have hD1 : DifferentiableAt ℝ (c ∘ (G.C (y p)).disc.extMap) ((Ψ_ch p).toEquiv z) :=
        (contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            (c.open_source.mem_nhds (mem_chart_source Euc4 _))).comp ((Ψ_ch p).toEquiv z)
            ((G.C (y p)).disc.contMDiff_extMap.contMDiffAt))).differentiableAt (by simp)
      have hD2 : DifferentiableAt ℝ (Ψ_ch p).toEquiv z := ((Ψ_ch p).contDiff_toFun.differentiable (by simp)) z
      change Function.Bijective (fderiv ℝ ((c ∘ (G.C (y p)).disc.extMap) ∘ (Ψ_ch p).toEquiv) z)
      rw [fderiv_comp z hD1 hD2]
      exact (hUbij ((Ψ_ch p).toEquiv z) hz.1.1).comp ((Ψ_ch p).bijective_fderiv z)
    have hΦch_injK : Set.InjOn (Φ_ch_chart p) (K_ch_dom p) := by
      intro z₁ hz₁ z₂ hz₂ hEq
      rw [hKch_eq p] at hz₁ hz₂
      rcases hz₁ with ⟨s₁, hs₁, rfl⟩; rcases hz₂ with ⟨s₂, hs₂, rfl⟩
      rw [hΦch_eq_tube p s₁, hΦch_eq_tube p s₂] at hEq
      exact hinj p
        (Metric.self_subset_thickening (hε0 p) K_seg ⟨⟨hs₁.1, hs₁.2.trans (hs_ring p).2.1.le⟩, rfl, rfl, rfl⟩)
        (Metric.self_subset_thickening (hε0 p) K_seg ⟨⟨hs₂.1, hs₂.2.trans (hs_ring p).2.1.le⟩, rfl, rfl, rfl⟩) hEq
    obtain ⟨ε_ch, hεch0, hεch_sub, hεch_inj⟩ :=
      r2b_injOn_open_nhds_of_compact hUch_open (hKch_dom_cpt p) hKch_sub_U hΦch_cd hΦch_bij hΦch_injK
    let r_ch_box : ℝ := min (ε_ch / 8) (s_ring p / 4)
    have hrch0 : 0 < r_ch_box := lt_min (by positivity) (by linarith [(hs_ring p).1])
    have hKch_box_sub : {z : Euc4 | z 0 ∈ Set.Icc (0 - r_ch_box - r_ch_box) (s_ring p + r_ch_box + r_ch_box) ∧
        z 1 ∈ Set.Icc (-r_ch_box) r_ch_box ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ r_ch_box} ⊆
        Metric.thickening ε_ch (K_ch_dom p) := by
      intro z hz
      let s_cl : ℝ := max 0 (min (s_ring p) (z 0))
      have hscl : s_cl ∈ Set.Icc 0 (s_ring p) :=
        ⟨le_max_left _ _, max_le (hs_ring p).1.le (min_le_left _ _)⟩
      have hdz0 : |z 0 - s_cl| ≤ 2 * r_ch_box := by
        by_cases h0 : z 0 ≤ 0
        · have hs0 : s_cl = 0 := le_antisymm (max_le le_rfl ((min_le_right _ _).trans h0)) (le_max_left _ _)
          rw [hs0]; exact abs_le.mpr ⟨by linarith [hz.1.1], by linarith⟩
        · by_cases h1 : z 0 ≤ s_ring p
          · have hsz : s_cl = z 0 := le_antisymm (max_le (by linarith) (min_le_right _ _))
              (le_max_of_le_right (le_min h1 le_rfl))
            rw [hsz, sub_self, abs_zero]; linarith
          · have hsr : s_cl = s_ring p := le_antisymm (max_le (hs_ring p).1.le (min_le_left _ _))
              (le_max_of_le_right (le_min le_rfl (le_of_not_ge h1)))
            rw [hsr]; exact abs_le.mpr ⟨by linarith, by linarith [hz.1.2]⟩
      refine Metric.mem_thickening_iff.mpr ⟨WithLp.toLp 2 ![s_cl, 0, 0, 0], ⟨hscl, rfl, rfl, rfl⟩, ?_⟩
      rw [dist_eq_norm]
      have hsq : ‖z - WithLp.toLp 2 ![s_cl, 0, 0, 0]‖ ^ 2 =
          (z 0 - s_cl) ^ 2 + (z 1) ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, sub24Seal10_norm_sq_euc2]
        simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          sub_zero, Real.norm_eq_abs, sq_abs]
        change (z 0 - s_cl) ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 = (z 0 - s_cl) ^ 2 + z 1 ^ 2 + (z 2 ^ 2 + z 3 ^ 2)
        ring
      have h0sq : (z 0 - s_cl) ^ 2 ≤ (2 * r_ch_box) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 0 - s_cl)]
      have h1sq : (z 1) ^ 2 ≤ r_ch_box ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 1), abs_le.mpr hz.2.1]
      have h2sq : ‖(euc4ToEuc2Prod z).2‖ ^ 2 ≤ r_ch_box ^ 2 := by nlinarith [norm_nonneg (euc4ToEuc2Prod z).2, hz.2.2]
      have hle_eps : 4 * r_ch_box ≤ ε_ch / 2 := by linarith [min_le_left (ε_ch / 8) (s_ring p / 4)]
      nlinarith [norm_nonneg (z - WithLp.toLp 2 ![s_cl, 0, 0, 0])]
    obtain ⟨Φ_ch, hΦch_out, hΦch_maps, hΦch_act⟩ :=
      swV3BGlue04_guidedTube_slide_diffeo Metric.isOpen_thickening
        (hΦch_cd.mono hεch_sub) (fun z hz => hΦch_bij z (hεch_sub hz)) hεch_inj
        (hs_ring p).1 hrch0 hrch0 hrch0 (half_pos hrch0) (half_lt_self hrch0) hKch_box_sub
    let boxOpen_ch : Set Euc4 :=
      {z : Euc4 | z 0 ∈ Set.Ioo (0 - r_ch_box - r_ch_box) (s_ring p + r_ch_box + r_ch_box) ∧
        z 1 ∈ Set.Ioo (-r_ch_box) r_ch_box ∧ ‖(euc4ToEuc2Prod z).2‖ < r_ch_box}
    let K_ch_box : Set Euc4 :=
      {z : Euc4 | z 0 ∈ Set.Icc (0 - r_ch_box - r_ch_box) (s_ring p + r_ch_box + r_ch_box) ∧
        z 1 ∈ Set.Icc (-r_ch_box) r_ch_box ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ r_ch_box}
    have hbo_ch_sub : boxOpen_ch ⊆ K_ch_box := fun _ hz =>
      ⟨Set.Ioo_subset_Icc_self hz.1, Set.Ioo_subset_Icc_self hz.2.1, hz.2.2.le⟩
    have hBch_cpt : IsCompact (Φ_ch_chart p '' K_ch_box) :=
      (sub24Seal10_isCompact_box _ _ _ _).image (hΦch_cont p)
    have hBch_sub : Φ_ch_chart p '' K_ch_box ⊆ V_room_ch p := by
      rintro _ ⟨z, hz, rfl⟩
      have hzU := hεch_sub (hKch_box_sub hz)
      refine ⟨⟨⟨⟨hzU.1.2.1.1.1, hzU.1.2.1.1.2⟩, ?_⟩, hzU.1.2.1.2⟩, hzU.1.2.2⟩
      exact ⟨(Ψ_aff p).toEquiv.symm ((Ψ_ch p).toEquiv z), hzU.2, by
        dsimp only [Φ_tube, Φ_ch_chart, Function.comp_def]; rw [Equiv.apply_symm_apply]⟩
    have hΦch_out' : ∀ x : M, x ∉ Φ_ch_chart p '' K_ch_box → Φ_ch x = x := fun x hx =>
      hΦch_out x fun hm => hx (Set.image_mono hbo_ch_sub hm)
    have hΦch_maps' : MapsTo Φ_ch (Φ_ch_chart p '' K_ch_box) (Φ_ch_chart p '' K_ch_box) := fun x hx => by
      by_cases hbo : x ∈ Φ_ch_chart p '' boxOpen_ch
      · exact Set.image_mono hbo_ch_sub (hΦch_maps hbo)
      · rw [hΦch_out x hbo]; exact hx
    -- 4B: Open spiral tube around `K_seg` inside `V_room_sp p`.
    let δ_sp : ℝ := min (G.r_col (y p) / (2 * (r_dock (y p) - G.r_col (y p))))
      ((1 - r_dock (y p)) / (2 * (r_dock (y p) - G.r_col (y p))))
    have hδsp0 : 0 < δ_sp := lt_min (div_pos (hrcol_pos (y p)) (by linarith [hrd_gt (y p)]))
      (div_pos (by linarith [hrd_lt1 (y p)]) (by linarith [hrd_gt (y p)]))
    have hsp_reg := sub24Seal10_spiralMap_regular (r₀ := G.r_col (y p)) (r₁ := r_dock (y p))
      (α₀ := α_ring p) (θ₁ := t_p p) (δ_s := δ_sp) (hrcol_pos (y p)) (hrd_gt (y p)) (hrd_lt1 (y p)) hδsp0
      (by
        have hle := min_le_left (G.r_col (y p) / (2 * (r_dock (y p) - G.r_col (y p))))
          ((1 - r_dock (y p)) / (2 * (r_dock (y p) - G.r_col (y p))))
        have hpos : 0 < r_dock (y p) - G.r_col (y p) := by linarith [hrd_gt (y p)]
        have hm := mul_le_mul_of_nonneg_right hle hpos.le
        have hsimp : G.r_col (y p) / (2 * (r_dock (y p) - G.r_col (y p))) * (r_dock (y p) - G.r_col (y p)) =
            G.r_col (y p) / 2 := by field_simp
        linarith [hrcol_pos (y p)])
      (by
        have hle := min_le_right (G.r_col (y p) / (2 * (r_dock (y p) - G.r_col (y p))))
          ((1 - r_dock (y p)) / (2 * (r_dock (y p) - G.r_col (y p))))
        have hpos : 0 < r_dock (y p) - G.r_col (y p) := by linarith [hrd_gt (y p)]
        have hm := mul_le_mul_of_nonneg_right hle hpos.le
        have hsimp : (1 - r_dock (y p)) / (2 * (r_dock (y p) - G.r_col (y p))) * (r_dock (y p) - G.r_col (y p)) =
            (1 - r_dock (y p)) / 2 := by field_simp
        linarith [hrd_lt1 (y p)])
    let U_sp_dom : Set Euc4 := {z : Euc4 | z 0 ∈ Set.Ioo (-δ_sp) (1 + δ_sp) ∧ |z 1| < 1 ∧ ‖euc4SndCLM z‖ < 1}
    let U_sp_pre : Set Euc4 :=
      U_sp_dom ∩ (sub24Seal10SpiralMap (G.r_col (y p)) (r_dock (y p)) (α_ring p) (t_p p) ⁻¹' U_bij) ∩
      (Φ_sp_chart p ⁻¹' V_room_sp p)
    have hVsp_open : IsOpen (V_room_sp p) :=
      ((((((hVsep_open p).inter (hVlf_open (y p))).inter (hWcap_open (y p))).inter
        hZopen_cl.isOpen_compl).inter (hZcore_cl (y p)).isOpen_compl).inter
        hZ_cl.isOpen_compl).inter (hobs_sp_cl p).isOpen_compl
    have hUsp_open : IsOpen U_sp_pre :=
      (hsp_reg.1.inter (hUbij_open.preimage hsp_reg.2.1.continuous)).inter (hVsp_open.preimage (hΦsp_cont p))
    have hKsp_sub_U : K_seg ⊆ U_sp_pre := fun z hz => by
      rw [hKseg_eq] at hz; rcases hz with ⟨s, hs, rfl⟩
      have hcore := hΦsp_axis p s hs
      refine ⟨⟨⟨⟨by change -δ_sp < s; linarith [hs.1], by change s < 1 + δ_sp; linarith [hs.2]⟩,
          by simp, by
            have h0 : euc4SndCLM (WithLp.toLp 2 ![s, 0, 0, 0]) = 0 := by ext i; fin_cases i <;> rfl
            rw [h0, norm_zero]; norm_num⟩, ?_⟩,
        ⟨⟨⟨⟨⟨⟨hVsep_sub p (Or.inr ⟨_, ⟨hs, rfl, rfl, rfl⟩, rfl⟩),
          hVlf_sub (y p) ((G.C (y p)).disc.range_core_subset ⟨spPt p s hs, hcore.symm⟩)⟩,
          hWcap_fr (y p) ((G.C (y p)).disc.range_core_subset ⟨spPt p s hs, hcore.symm⟩)⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩⟩
      · have hsp_e : sub24Seal10SpiralMap (G.r_col (y p)) (r_dock (y p)) (α_ring p) (t_p p)
            (WithLp.toLp 2 ![s, 0, 0, 0]) = handleToEuc4 (spPt p s hs, ⟨0, mem_closedBall_self zero_le_one⟩) := by
          unfold sub24Seal10SpiralMap handleToEuc4
          congr 1; apply Prod.ext
          · change (G.r_col (y p) + s * (r_dock (y p) - G.r_col (y p))) •
                rotAngle2D (α_ring p + s * (t_p p - α_ring p) + 0) torusBaseE0 = spU p s
            rw [add_zero]
          · ext i; fin_cases i <;> rfl
        change sub24Seal10SpiralMap _ _ _ _ _ ∈ U_bij
        rw [hsp_e]; exact hUbij_sub ⟨(spPt p s hs, ⟨0, mem_closedBall_self zero_le_one⟩), trivial, rfl⟩
      · rw [hcore]
        exact G.open_disj (y p) (spPt p s hs)
          (mem_ball_zero_iff.mpr ((hsp_bounds p s hs).2.trans_lt (hrd_lt1 (y p))))
      · rw [hcore]; exact Set.disjoint_left.mp (G.core_disj (y p)) ⟨spPt p s hs, rfl⟩
      · rw [hcore]; exact Set.disjoint_left.mp (hZ_disj (y p)) ⟨spPt p s hs, rfl⟩
      · exact Set.disjoint_left.mp (hKsp_disj_obs p) ⟨_, ⟨hs, rfl, rfl, rfl⟩, rfl⟩
    have hΦsp_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ_sp_chart p) U_sp_pre :=
      ((G.C (y p)).disc.contMDiff_extMap.contMDiffOn (s := Set.univ)).comp
        hsp_reg.2.1.contMDiff.contMDiffOn (fun _ _ => Set.mem_univ _)
    have hΦsp_bij : ∀ z ∈ U_sp_pre,
        Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_sp_chart p z) ∘ Φ_sp_chart p) z) := fun z hz => by
      let c := chartAt Euc4 (Φ_sp_chart p z)
      let spMap := sub24Seal10SpiralMap (G.r_col (y p)) (r_dock (y p)) (α_ring p) (t_p p)
      have hD1 : DifferentiableAt ℝ (c ∘ (G.C (y p)).disc.extMap) (spMap z) :=
        (contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            (c.open_source.mem_nhds (mem_chart_source Euc4 _))).comp (spMap z)
            ((G.C (y p)).disc.contMDiff_extMap.contMDiffAt))).differentiableAt (by simp)
      have hD2 : DifferentiableAt ℝ spMap z := (hsp_reg.2.1.differentiable (by simp)) z
      change Function.Bijective (fderiv ℝ ((c ∘ (G.C (y p)).disc.extMap) ∘ spMap) z)
      rw [fderiv_comp z hD1 hD2]
      exact (hUbij (spMap z) hz.1.2).comp (hsp_reg.2.2.2.1 z hz.1.1)
    have hΦsp_injK : Set.InjOn (Φ_sp_chart p) K_seg := by
      intro z₁ hz₁ z₂ hz₂ hEq
      rw [hKseg_eq] at hz₁ hz₂
      rcases hz₁ with ⟨s₁, hs₁, rfl⟩; rcases hz₂ with ⟨s₂, hs₂, rfl⟩
      rw [hΦsp_axis p s₁ hs₁, hΦsp_axis p s₂ hs₂] at hEq
      have hu_eq : spPt p s₁ hs₁ = spPt p s₂ hs₂ := by
        by_contra hne
        exact not_lt_of_ge (hsp_bounds p s₁ hs₁).1 (G.hit_lt_rcol_self (y p) _ _ hne hEq).1
      have hnorm := congrArg (fun u : ClosedD2 => ‖u.1‖) hu_eq
      rw [hsp_norm p s₁ hs₁, hsp_norm p s₂ hs₂] at hnorm
      have hs_eq : s₁ = s₂ := by nlinarith [hrd_gt (y p)]
      rw [hs_eq]
    obtain ⟨ε_sp, hεsp0, hεsp_sub, hεsp_inj⟩ :=
      r2b_injOn_open_nhds_of_compact hUsp_open hKseg_cpt hKsp_sub_U hΦsp_cd hΦsp_bij hΦsp_injK
    let r_sp_box : ℝ := min (ε_sp / 8) (1 / 4)
    have hrsp0 : 0 < r_sp_box := lt_min (by positivity) (by norm_num)
    have hKsp_box_sub : {z : Euc4 | z 0 ∈ Set.Icc (0 - r_sp_box - r_sp_box) (1 + r_sp_box + r_sp_box) ∧
        z 1 ∈ Set.Icc (-r_sp_box) r_sp_box ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ r_sp_box} ⊆
        Metric.thickening ε_sp K_seg := by
      intro z hz
      let s_cl : ℝ := max 0 (min 1 (z 0))
      have hscl : s_cl ∈ Set.Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
      have hdz0 : |z 0 - s_cl| ≤ 2 * r_sp_box := by
        by_cases h0 : z 0 ≤ 0
        · have hs0 : s_cl = 0 := le_antisymm (max_le le_rfl ((min_le_right _ _).trans h0)) (le_max_left _ _)
          rw [hs0]; exact abs_le.mpr ⟨by linarith [hz.1.1], by linarith⟩
        · by_cases h1 : z 0 ≤ 1
          · have hsz : s_cl = z 0 := le_antisymm (max_le (by linarith) (min_le_right _ _))
              (le_max_of_le_right (le_min h1 le_rfl))
            rw [hsz, sub_self, abs_zero]; linarith
          · have hsr : s_cl = 1 := le_antisymm (max_le zero_le_one (min_le_left _ _))
              (le_max_of_le_right (le_min le_rfl (le_of_not_ge h1)))
            rw [hsr]; exact abs_le.mpr ⟨by linarith, by linarith [hz.1.2]⟩
      refine Metric.mem_thickening_iff.mpr ⟨WithLp.toLp 2 ![s_cl, 0, 0, 0], ⟨hscl, rfl, rfl, rfl⟩, ?_⟩
      rw [dist_eq_norm]
      have hsq : ‖z - WithLp.toLp 2 ![s_cl, 0, 0, 0]‖ ^ 2 =
          (z 0 - s_cl) ^ 2 + (z 1) ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, sub24Seal10_norm_sq_euc2]
        simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          sub_zero, Real.norm_eq_abs, sq_abs]
        change (z 0 - s_cl) ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 = (z 0 - s_cl) ^ 2 + z 1 ^ 2 + (z 2 ^ 2 + z 3 ^ 2)
        ring
      have h0sq : (z 0 - s_cl) ^ 2 ≤ (2 * r_sp_box) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 0 - s_cl)]
      have h1sq : (z 1) ^ 2 ≤ r_sp_box ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 1), abs_le.mpr hz.2.1]
      have h2sq : ‖(euc4ToEuc2Prod z).2‖ ^ 2 ≤ r_sp_box ^ 2 := by nlinarith [norm_nonneg (euc4ToEuc2Prod z).2, hz.2.2]
      have hle_eps : 4 * r_sp_box ≤ ε_sp / 2 := by linarith [min_le_left (ε_sp / 8) (1 / 4 : ℝ)]
      nlinarith [norm_nonneg (z - WithLp.toLp 2 ![s_cl, 0, 0, 0])]
    obtain ⟨Φ_sp, hΦsp_out, hΦsp_maps, hΦsp_act⟩ :=
      swV3BGlue04_guidedTube_slide_diffeo Metric.isOpen_thickening
        (hΦsp_cd.mono hεsp_sub) (fun z hz => hΦsp_bij z (hεsp_sub hz)) hεsp_inj
        zero_lt_one hrsp0 hrsp0 hrsp0 (half_pos hrsp0) (half_lt_self hrsp0) hKsp_box_sub
    let boxOpen_sp : Set Euc4 :=
      {z : Euc4 | z 0 ∈ Set.Ioo (0 - r_sp_box - r_sp_box) (1 + r_sp_box + r_sp_box) ∧
        z 1 ∈ Set.Ioo (-r_sp_box) r_sp_box ∧ ‖(euc4ToEuc2Prod z).2‖ < r_sp_box}
    let K_sp_box : Set Euc4 :=
      {z : Euc4 | z 0 ∈ Set.Icc (0 - r_sp_box - r_sp_box) (1 + r_sp_box + r_sp_box) ∧
        z 1 ∈ Set.Icc (-r_sp_box) r_sp_box ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ r_sp_box}
    have hbo_sp_sub : boxOpen_sp ⊆ K_sp_box := fun _ hz =>
      ⟨Set.Ioo_subset_Icc_self hz.1, Set.Ioo_subset_Icc_self hz.2.1, hz.2.2.le⟩
    have hBsp_cpt : IsCompact (Φ_sp_chart p '' K_sp_box) :=
      (sub24Seal10_isCompact_box _ _ _ _).image (hΦsp_cont p)
    have hBsp_sub : Φ_sp_chart p '' K_sp_box ⊆ V_room_sp p := by
      rintro _ ⟨z, hz, rfl⟩
      exact (hεsp_sub (hKsp_box_sub hz)).2
    have hΦsp_out' : ∀ x : M, x ∉ Φ_sp_chart p '' K_sp_box → Φ_sp x = x := fun x hx =>
      hΦsp_out x fun hm => hx (Set.image_mono hbo_sp_sub hm)
    have hΦsp_maps' : MapsTo Φ_sp (Φ_sp_chart p '' K_sp_box) (Φ_sp_chart p '' K_sp_box) := fun x hx => by
      by_cases hbo : x ∈ Φ_sp_chart p '' boxOpen_sp
      · exact Set.image_mono hbo_sp_sub (hΦsp_maps hbo)
      · rw [hΦsp_out x hbo]; exact hx
    -- 4C: Choose `δ_p > 0` so normal fiber `‖w‖ ≤ δ_p` fits both slides AND lands in `W_tgt p`.
    have hw_cont : Continuous (fun w : Euc 2 =>
        (G.C (y p)).disc.extMap (euc2ProdToEuc4 (r_dock (y p) • rotAngle2D (t_p p) torusBaseE0, w))) :=
      (G.C (y p)).disc.contMDiff_extMap.continuous.comp
        (euc2ProdToEuc4CLM.continuous.comp (continuous_const.prodMk continuous_id))
    obtain ⟨δ_w, hδw0, hδw_in⟩ := Metric.isOpen_iff.mp ((hW_open p).preimage hw_cont) 0 (hdock_in_W p)
    let δ_p : ℝ := min (min (r_ch_box / 2) (r_sp_box / 2)) (δ_w / 2)
    have hδp0 : 0 < δ_p := lt_min (lt_min (half_pos hrch0) (half_pos hrsp0)) (half_pos hδw0)
    refine ⟨Φ_ch_chart p '' K_ch_box, Φ_sp_chart p '' K_sp_box, Φ_ch, Φ_sp, δ_p,
      hBch_cpt, hBsp_cpt, hBch_sub, hBsp_sub, hΦch_out', hΦch_maps', hΦsp_out', hΦsp_maps', hδp0, ?_⟩
    intro w hw
    have hw_ch : ‖w‖ ≤ r_ch_box / 2 := hw.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hw_sp : ‖w‖ ≤ r_sp_box / 2 := hw.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hw_W : w ∈ Metric.ball (0 : Euc 2) δ_w := by
      rw [mem_ball_zero_iff]; linarith [hw.trans (min_le_right _ _)]
    have hch_ev : ∀ s : ℝ, Φ_ch_chart p (WithLp.toLp 2 ![s, 0, w 0, w 1]) =
        (G.C (y p)).disc.extMap (euc2ProdToEuc4 (chU p s, w)) := fun s => by
      change (G.C (y p)).disc.extMap
        (euc2ProdToEuc4 ((v₀ p).1 + (s * t_max p) • d (y p) + (0 : ℝ) • swAlphaBody05Ortho (d (y p)),
          WithLp.toLp 2 ![w 0, w 1])) = _
      congr 1; congr 1; apply Prod.ext
      · simp [chU]
      · ext i; fin_cases i <;> rfl
    have hsp_ev0 : Φ_sp_chart p (WithLp.toLp 2 ![0, 0, w 0, w 1]) =
        (G.C (y p)).disc.extMap (euc2ProdToEuc4 (chU p (s_ring p), w)) := by
      change (G.C (y p)).disc.extMap (sub24Seal10SpiralMap _ _ _ _ (WithLp.toLp 2 ![0, 0, w 0, w 1])) = _
      congr 1; unfold sub24Seal10SpiralMap; congr 1; apply Prod.ext
      · change (G.r_col (y p) + 0 * (r_dock (y p) - G.r_col (y p))) •
            rotAngle2D (α_ring p + 0 * (t_p p - α_ring p) + 0) torusBaseE0 = chU p (s_ring p)
        rw [zero_mul, add_zero, zero_mul, add_zero, add_zero]; exact (hα_ring p).2.2
      · ext i; fin_cases i <;> rfl
    have hsp_ev1 : Φ_sp_chart p (WithLp.toLp 2 ![1, 0, w 0, w 1]) =
        (G.C (y p)).disc.extMap (euc2ProdToEuc4 (r_dock (y p) • rotAngle2D (t_p p) torusBaseE0, w)) := by
      change (G.C (y p)).disc.extMap (sub24Seal10SpiralMap _ _ _ _ (WithLp.toLp 2 ![1, 0, w 0, w 1])) = _
      congr 1; unfold sub24Seal10SpiralMap; congr 1; apply Prod.ext
      · change (G.r_col (y p) + 1 * (r_dock (y p) - G.r_col (y p))) •
            rotAngle2D (α_ring p + 1 * (t_p p - α_ring p) + 0) torusBaseE0 = _
        have h1 : G.r_col (y p) + 1 * (r_dock (y p) - G.r_col (y p)) = r_dock (y p) := by ring
        have h2 : α_ring p + 1 * (t_p p - α_ring p) + 0 = t_p p := by ring
        rw [h1, h2]
      · ext i; fin_cases i <;> rfl
    have h1 := hΦch_act 0 0 w (by rw [abs_zero]; linarith) (by rw [abs_zero]; linarith) hw_ch
    rw [add_zero, add_zero, hch_ev 0, hch_ev (s_ring p)] at h1
    have hch0 : chU p 0 = (v₀ p).1 := by dsimp only [chU]; simp
    rw [hch0] at h1
    have h2 := hΦsp_act 0 0 w (by rw [abs_zero]; linarith) (by rw [abs_zero]; linarith) hw_sp
    rw [add_zero, add_zero, hsp_ev0, hsp_ev1] at h2
    exact ⟨h1, h2, hδw_in hw_W⟩
  choose B_ch B_sp Φ_ch Φ_sp δ_loc hBch_cpt hBsp_cpt hBch_sub hBsp_sub
    hΦch_out hΦch_maps hΦsp_out hΦsp_maps hδp0 hAct using hBuild_one
  let S_route : S2BPuncIdx Sel → Set M := fun p => B_ch p ∪ B_sp p
  let Φ_route : S2BPuncIdx Sel → SmoothDiffeo4D M := fun p => (Φ_ch p).trans (Φ_sp p)
  refine ⟨r_dock, S_route, Φ_route, δ_loc,
    fun i => ⟨hrd_gt i, hrd_lt1 i⟩,
    fun p => (hBch_cpt p).union (hBsp_cpt p), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hδp0, ?_⟩
  · intro p q hpq
    exact (hVsep_pw hpq).mono
      (Set.union_subset ((hBch_sub p).trans fun _ h => h.1.1.1.1)
        ((hBsp_sub p).trans fun _ h => h.1.1.1.1.1.1))
      (Set.union_subset ((hBch_sub q).trans fun _ h => h.1.1.1.1)
        ((hBsp_sub q).trans fun _ h => h.1.1.1.1.1.1))
  · intro x
    obtain ⟨t₁, ht₁, hf₁⟩ := (hlf.subset fun p => (hBch_sub p).trans fun _ h => h.1.1.2) x
    obtain ⟨t₂, ht₂, hf₂⟩ := ((hLF_pullback V_lf hVlf_lf).subset fun p => (hBsp_sub p).trans fun _ h => h.1.1.1.1.1.2) x
    refine ⟨t₁ ∩ t₂, Filter.inter_mem ht₁ ht₂, (hf₁.union hf₂).subset fun p hp => ?_⟩
    rcases hp with ⟨z, hz | hz, hzt₁, hzt₂⟩
    · exact Or.inl ⟨z, hz, hzt₁⟩
    · exact Or.inr ⟨z, hz, hzt₂⟩
  · intro p
    refine (hWcap_diam (y p)).mono (Set.union_subset (hWcap_fr (y p))
      (Set.union_subset ((hBch_sub p).trans fun _ h => h.1.1.1.2)
        ((hBsp_sub p).trans fun _ h => h.1.1.1.1.2)))
  · intro p
    exact Set.disjoint_left.mpr fun _ hm => hm.elim (fun h => (hBch_sub p h).1.2)
      (fun h => (hBsp_sub p h).1.1.1.2)
  · intro p
    exact Set.disjoint_left.mpr fun _ hm => hm.elim
      (fun h => Set.disjoint_left.mp (hZc p) (hBch_sub p h).1.1.2)
      (fun h => (hBsp_sub p h).1.1.2)
  · intro p
    exact Set.disjoint_left.mpr fun _ hm => hm.elim (fun h => (hBch_sub p h).2)
      (fun h => (hBsp_sub p h).1.2)
  · intro p i q hm
    rcases hm with hch | hsp
    · rcases hthird p i q (hBch_sub p hch).1.1.2 with h1 | ⟨hy, h2⟩
      · exact Or.inl h1
      · exact Or.inr ⟨hy, Or.inl h2⟩
    · have hnot : (G.C i).disc.core q ∉ obs_sp p := (hBsp_sub p hsp).2
      by_contra hnone; apply hnot
      refine mem_iUnion.mpr ⟨i, q, fun hi s hs => le_of_not_gt fun hlt =>
        hnone (Or.inr ⟨hi, Or.inr ⟨s, hs, hlt⟩⟩), rfl⟩
  · intro p x hx
    change Φ_sp p (Φ_ch p x) = x
    rw [hΦch_out p x (fun h => hx (Or.inl h)), hΦsp_out p x (fun h => hx (Or.inr h))]
  · intro p x hx
    change Φ_sp p (Φ_ch p x) ∈ B_ch p ∪ B_sp p
    have hmid : Φ_ch p x ∈ B_ch p ∪ B_sp p := by
      by_cases hc : x ∈ B_ch p
      · exact Or.inl (hΦch_maps p hc)
      · rw [hΦch_out p x hc]; exact hx
    by_cases hs : Φ_ch p x ∈ B_sp p
    · exact Or.inr (hΦsp_maps p hs)
    · rw [hΦsp_out p _ hs]; exact hmid
  · intro p w hw
    rcases hAct p w hw with ⟨h1, h2, h3⟩
    change Φ_sp p (Φ_ch p _) = _ ∧ Φ_sp p (Φ_ch p _) ∈ W_tgt p
    rw [h1, h2]; exact ⟨rfl, h3⟩

end SimultaneousSpiralDockRouting

#print axioms sub24Seal10_unitAngle_props
#print axioms sub24Seal10_chord_hits_circle_unique
#print axioms sub24Seal10_spiralMap_regular
#print axioms sub24Seal10_simultaneous_monotone_dockAngles
#print axioms sub24Seal10_simultaneous_spiralDock_slides

end Poincare4DModern.Core
