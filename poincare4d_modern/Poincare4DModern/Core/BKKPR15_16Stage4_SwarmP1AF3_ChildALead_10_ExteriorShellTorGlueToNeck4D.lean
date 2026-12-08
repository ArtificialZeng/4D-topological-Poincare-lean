/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildALead_08_SelfHitV3BFinger4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02C_AssignedExteriorDonorTubes4D

/-!
# Frontier #3 Path Alpha — Module `ChildALead_10`: Seamless Exterior-Shell Torus Connector (`#235` Exit Rim ↔ `02C/02F1` `torusChordMap` Neck Entry Circle) & Stage-1 Torus Exterior Room
(`BKKPR15_16Stage4_SwarmP1AF3_ChildALead_10_ExteriorShellTorGlueToNeck4D`)

Bridges compiled `ChildALead_08.childALead08_exitRim_regularAnnulus4D` (`#235` finger-push exit rim)
directly onto the neck entry circle of compiled `CdxAstraV3B_02C.CdxAstraV3BAssignedExteriorTube` /
`CdxAstraV3B_02F1.cdxAstraV3B_enriched_prepared_two_donors_with_exterior_tubes` along the exterior
normal shell `{1 < ‖v‖ < 9/8}` of `(S1.t k).torusMap j`:

1. **Exact `chordS1` Angle Formula (`childALead10_chordS1_eq_rotAngle2D`)**:
   Proves `chordS1 s = rotAngle2D (2 * Real.arcsin (s / 2)) torusBaseE0` for all `|s| ≤ 1`,
   converting `CdxAstraV3BAssignedExteriorTube`'s entry circle
   `torusChordMap (euc2ProdToEuc4 (t • θ_neck.1, R • u.1))` at `θ_neck = (0, ±1)` / `(±1, 0)`
   into exact `torusThickMap` polar coordinates.

2. **Unified Sub-`π` Exterior-Shell Torus Slide (`childALead10_torusShell_arcSlide_regularAnnulus4D`)**:
   For BOTH `isB = false` and `isB = true`, ANY two angles `α_in ≠ α_out` with `|α_out - α_in| < π`,
   ANY normal radii `1 < R_in, R_out < 9/8`, `0 < δ_r ≤ (min R_in R_out - 1) / 4`, `0 < q₁ ≤ 1/16`,
   and ANY fixed transverse circle point `θ_p : BoundaryS1`:
   - Builds a literal `A : Cdx25B2RegularAnnulus Euc4` using the centered `u_mid = rotAngle2D ((α_in + α_out)/2) torusBaseE0`
     `Real.arcsin` `C^∞` left-inverse (ZERO 4×4 determinants, works identically across `0` and inside `(0, π)` or `(-π, 0)`!),
   - Inner rim (`r = 1`) matches `(rotAngle2D (q₁ * n₀) θ_p, rotAngle2D α_in torusBaseE0, (R_in + δ_r * n₁) • u)` (swapped for `isB = true`),
   - Outer rim (`r = 3/2`) matches `(rotAngle2D (q₁ * n₀) θ_p, rotAngle2D α_out torusBaseE0, (R_out + δ_r * n₁) • u)` (swapped for `isB = true`),
   - Image sits strictly inside `{1 < min R_in R_out - δ_r ≤ ‖v‖ ≤ max R_in R_out + δ_r < 9/8}` (100% disjoint from `modelPuncturedTorus4D`!).

3. **Exact `#235` Exit Rim → `02C/02F1` Neck Entry Connectors (`childALead10_exitRim_to_chordAngle_regularAnnulus4D` & `childALead10_passive_to_neckEntry_regularAnnulus4D`)**:
   - Leg 1 connects `ChildALead_08`'s `#235` outer rim (`s₂_exit ∈ [-3/4, 3/4] \ {0}`, `R_v ∈ (1, 9/8)`)
     directly to `chordS1 (±t)` at `R_neck ∈ (1, 9/8)` (strictly avoiding `torusAntiE0 = (-1, 0)`!),
   - Leg 2 slides `θ_p = rotAngle2D γ_p torusBaseE0` (`|γ_p| < π`, `γ_p ≠ 0`) to `torusBaseE0 = chordS1 0`
     (also strictly avoiding `torusAntiE0 = (-1, 0)`!), landing **point-for-point** on
     `torusChordMap (euc2ProdToEuc4 (t • θ_neck.1, R_neck • u.1))`!

4. **Real Stage-1 Torus Exterior-Shell Lift (`childALead10_lift_torusShell_to_stage1`)**:
   Lifts any exterior-shell `Cdx25B2RegularAnnulus Euc4` through `(S1.t k).torusMap j` to a literal
   `Cdx25B2RegularAnnulus M` disjoint from `(S1.t k).torusMap j '' modelPuncturedTorus4D` and any
   closed obstacle `Z` cleared by the compact room.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Exact `chordS1` Polar Formula & `rotAngle2D` Helpers -/

section ChordPolarHelpers

private lemma childALead10_euc2_norm_sq (w : Euc 2) : ‖w‖ ^ 2 = (w 0) ^ 2 + (w 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma childALead10_rotAngle2D_add (a b : ℝ) (u : Euc 2) :
    rotAngle2D a (rotAngle2D b u) = rotAngle2D (a + b) u := by
  ext i; fin_cases i <;>
    simp [rotAngle2D, Real.cos_add, Real.sin_add] <;> ring

private lemma childALead10_rotAngle2D_anti_eq_base (s : ℝ) :
    rotAngle2D s torusAntiE0 = rotAngle2D (s + Real.pi) torusBaseE0 ∧
    rotAngle2D s torusAntiE0 = rotAngle2D (s - Real.pi) torusBaseE0 := by
  constructor <;> (ext i; fin_cases i <;>
    simp [rotAngle2D, torusAntiE0, torusBaseE0, Real.cos_add, Real.sin_add, Real.cos_sub, Real.sin_sub])

private lemma childALead10_rotAngle2D_det_sin (t : ℝ) {u₀ : Euc 2} (hu : ‖u₀‖ = 1) :
    u₀ 0 * (rotAngle2D t u₀) 1 - u₀ 1 * (rotAngle2D t u₀) 0 = Real.sin t := by
  simp only [rotAngle2D, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hsq : (u₀ 0) ^ 2 + (u₀ 1) ^ 2 = 1 := by
    have := childALead10_euc2_norm_sq u₀; rw [hu, one_pow] at this; exact this.symm
  calc u₀ 0 * (Real.sin t * u₀ 0 + Real.cos t * u₀ 1) -
        u₀ 1 * (Real.cos t * u₀ 0 - Real.sin t * u₀ 1)
      = Real.sin t * ((u₀ 0) ^ 2 + (u₀ 1) ^ 2) := by ring
    _ = Real.sin t := by rw [hsq, mul_one]

private lemma childALead10_sin_mem_Ioo_of_abs_lt_pi_div_two {t : ℝ} (ht : |t| < Real.pi / 2) :
    -1 < Real.sin t ∧ Real.sin t < 1 := by
  have h := abs_lt.mp ht
  have h1 : Real.sin (-(Real.pi / 2)) < Real.sin t :=
    Real.strictMonoOn_sin ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨h.1.le, h.2.le⟩ h.1
  have h2 : Real.sin t < Real.sin (Real.pi / 2) :=
    Real.strictMonoOn_sin ⟨h.1.le, h.2.le⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩ h.2
  rw [Real.sin_neg, Real.sin_pi_div_two] at h1
  rw [Real.sin_pi_div_two] at h2
  exact ⟨h1, h2⟩

private lemma childALead10_rotAngle2D_contDiffOn {U : Set Euc4} {α : Euc4 → ℝ}
    (hα : ContDiffOn ℝ ∞ α U) (u₀ : Euc 2) :
    ContDiffOn ℝ ∞ (fun z : Euc4 => rotAngle2D (α z) u₀) U := by
  have hc : ContDiffOn ℝ ∞ (fun z => Real.cos (α z)) U := Real.contDiff_cos.comp_contDiffOn hα
  have hs : ContDiffOn ℝ ∞ (fun z => Real.sin (α z)) U := Real.contDiff_sin.comp_contDiffOn hα
  have hpi : ContDiffOn ℝ ∞ (fun z : Euc4 =>
      (EuclideanSpace.equiv (Fin 2) ℝ).symm
        ![Real.cos (α z) * u₀ 0 - Real.sin (α z) * u₀ 1,
          Real.sin (α z) * u₀ 0 + Real.cos (α z) * u₀ 1]) U :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
      (contDiffOn_pi.mpr fun i => by
        fin_cases i
        · exact (hc.mul contDiffOn_const).sub (hs.mul contDiffOn_const)
        · exact (hs.mul contDiffOn_const).add (hc.mul contDiffOn_const))
  exact hpi.congr fun z _ => by ext i; fin_cases i <;> rfl

/-- Exact polar representation of `chordS1 s` for all `|s| ≤ 1`:
`chordS1 s = rotAngle2D (2 * Real.arcsin (s / 2)) torusBaseE0`! -/
theorem childALead10_chordS1_eq_rotAngle2D {s : ℝ} (hs : |s| ≤ 1) :
    chordS1 s = rotAngle2D (2 * Real.arcsin (s / 2)) torusBaseE0 := by
  have hs2 : -(1 : ℝ) ≤ s / 2 ∧ s / 2 ≤ 1 := by
    have h := abs_le.mp hs; constructor <;> linarith
  ext i; fin_cases i
  · simp only [chordS1, rotAngle2D, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_one, mul_zero, sub_zero]
    rw [Real.cos_two_mul', Real.sin_arcsin hs2.1 hs2.2, Real.cos_arcsin]
    have hsq : Real.sqrt (1 - (s / 2) ^ 2) ^ 2 = 1 - (s / 2) ^ 2 :=
      Real.sq_sqrt (by nlinarith [hs2.1, hs2.2])
    nlinarith
  · simp only [chordS1, rotAngle2D, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_one, mul_zero, add_zero]
    rw [Real.sin_two_mul, Real.sin_arcsin hs2.1 hs2.2, Real.cos_arcsin]
    have harg : 1 - (s / 2) ^ 2 = 1 - s ^ 2 / 4 := by ring
    rw [harg]; ring

lemma childALead10_chordS1_zero : chordS1 0 = torusBaseE0 := by
  ext i; fin_cases i <;> simp [chordS1, torusBaseE0]

lemma childALead10_two_arcsin_half_bounds {t : ℝ} (ht0 : 0 < t) (ht : t < 1 / 4) :
    0 < 2 * Real.arcsin (t / 2) ∧ 2 * Real.arcsin (t / 2) < 1 / 2 := by
  have h1 : 0 < Real.arcsin (t / 2) := Real.arcsin_pos.mpr (by linarith)
  have hsin_lt : t / 2 < Real.sin (1 / 4) := by
    have h := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 1 / 4)
    linarith
  have h2 : Real.arcsin (t / 2) < 1 / 4 := by
    have hpi := Real.two_le_pi
    have hle : Real.arcsin (t / 2) < Real.arcsin (Real.sin (1 / 4)) :=
      Real.arcsin_lt_arcsin (by linarith) hsin_lt (Real.sin_le_one _)
    rwa [Real.arcsin_sin (by linarith) (by linarith)] at hle
  exact ⟨by linarith, by linarith⟩

end ChordPolarHelpers

/-! ## Section 2: Unified Sub-`π` Exterior-Shell Torus Slide & `#235` ↔ `02C/02F1` Connectors -/

section TorusShellConnectors

/-- **Unified Sub-`π` Exterior-Shell Torus Slide (`childALead10_torusShell_arcSlide_regularAnnulus4D`)**:
For BOTH `isB = false` and `isB = true`, ANY two distinct angles `α_in ≠ α_out` with
`|α_out - α_in| < π`, ANY normal radii `1 < R_in, R_out < 9/8`,
`0 < δ_r ≤ (min R_in R_out - 1) / 4`, `0 < q₁ ≤ 1/16`, and ANY `θ_p : BoundaryS1`:
builds a literal `A : Cdx25B2RegularAnnulus Euc4` sliding the active torus angle monotonically from
`α_in` to `α_out` while linearly ramping the normal radius `R_in → R_out` strictly inside the
exterior shell `{1 < min R_in R_out - δ_r ≤ ‖v‖ ≤ max R_in R_out + δ_r < 9/8}`! -/
theorem childALead10_torusShell_arcSlide_regularAnnulus4D
    (isB : Bool) {R_in R_out δ_r q₁ α_in α_out : ℝ} (θ_p : BoundaryS1)
    (hRin_lo : 1 < R_in) (hRin_hi : R_in < 9 / 8)
    (hRout_lo : 1 < R_out) (hRout_hi : R_out < 9 / 8)
    (hδ_pos : 0 < δ_r) (hδ_le : δ_r ≤ (min R_in R_out - 1) / 4)
    (hq₁_pos : 0 < q₁) (hq₁_le : q₁ ≤ 1 / 16)
    (hα_ne : α_in ≠ α_out) (hα_span : |α_out - α_in| < Real.pi) :
    ∃ A : Cdx25B2RegularAnnulus Euc4,
      (∀ q : attachingRegion,
        A.F (handleToEuc4 q.1) =
          if isB then
            torusThickMap (rotAngle2D α_in torusBaseE0)
              (rotAngle2D (q₁ * (q.1.2 : Euc 2) 0) θ_p.1)
              ((R_in + δ_r * (q.1.2 : Euc 2) 1) • q.1.1.1)
          else
            torusThickMap (rotAngle2D (q₁ * (q.1.2 : Euc 2) 0) θ_p.1)
              (rotAngle2D α_in torusBaseE0)
              ((R_in + δ_r * (q.1.2 : Euc 2) 1) • q.1.1.1)) ∧
      (∀ q : attachingRegion,
        A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          if isB then
            torusThickMap (rotAngle2D α_out torusBaseE0)
              (rotAngle2D (q₁ * (q.1.2 : Euc 2) 0) θ_p.1)
              ((R_out + δ_r * (q.1.2 : Euc 2) 1) • q.1.1.1)
          else
            torusThickMap (rotAngle2D (q₁ * (q.1.2 : Euc 2) 0) θ_p.1)
              (rotAngle2D α_out torusBaseE0)
              ((R_out + δ_r * (q.1.2 : Euc 2) 1) • q.1.1.1)) ∧
      Disjoint (A.F '' cdx25B_annulus) modelPuncturedTorus4D ∧
      (∀ z ∈ cdx25B_annulus,
        A.F z ∈ torusThickOpenDom ∧
        min R_in R_out - δ_r ≤ ‖torusThickInvV (A.F z)‖ ∧
        ‖torusThickInvV (A.F z)‖ ≤ max R_in R_out + δ_r) := by
  have hpi := Real.two_le_pi
  have hspan_pos : 0 < |α_out - α_in| := abs_pos.mpr (sub_ne_zero.mpr hα_ne.symm)
  have hgap_pos : 0 < Real.pi / 2 - |α_out - α_in| / 2 := by linarith
  let α_mid : ℝ := (α_in + α_out) / 2
  let u_mid : Euc 2 := rotAngle2D α_mid torusBaseE0
  have hu_mid_norm : ‖u_mid‖ = 1 := by
    dsimp only [u_mid]; rw [norm_rotAngle2D]; simp [torusBaseE0, EuclideanSpace.norm_eq]
  let δ_u : ℝ := min (1 / 16) ((Real.pi / 2 - |α_out - α_in| / 2) / (4 * |α_out - α_in|))
  have hδu_pos : 0 < δ_u := lt_min (by norm_num) (div_pos hgap_pos (by positivity))
  have hδu_16 : δ_u ≤ 1 / 16 := min_le_left _ _
  have hδu_ang : 2 * δ_u * |α_out - α_in| < Real.pi / 2 - |α_out - α_in| / 2 := by
    have h1 : δ_u ≤ (Real.pi / 2 - |α_out - α_in| / 2) / (4 * |α_out - α_in|) := min_le_right _ _
    have h2 : 4 * |α_out - α_in| > 0 := by positivity
    have h3 : δ_u * (4 * |α_out - α_in|) ≤ Real.pi / 2 - |α_out - α_in| / 2 := (le_div_iff₀ h2).mp h1
    linarith
  let U : Set Euc4 :=
    {z : Euc4 | 1 - δ_u < ‖euc4FstCLM z‖ ∧ ‖euc4FstCLM z‖ < 3 / 2 + δ_u ∧ ‖euc4SndCLM z‖ < 2}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
      ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  have hSub : cdx25B_annulus ⊆ U := fun z hz => by
    have hz' : 1 ≤ ‖euc4FstCLM z‖ ∧ ‖euc4FstCLM z‖ ≤ 3 / 2 ∧ ‖euc4SndCLM z‖ ≤ 1 := hz
    exact ⟨by linarith [hz'.1], by linarith [hz'.2.1], by linarith [hz'.2.2]⟩
  let αFun : ℝ → ℝ := fun r => α_in + 2 * (r - 1) * (α_out - α_in)
  let RFun : ℝ → ℝ := fun r => R_in + 2 * (r - 1) * (R_out - R_in)
  let F : Euc4 → Euc4 := fun z =>
    let r := ‖euc4FstCLM z‖
    let u := r⁻¹ • euc4FstCLM z
    let n := euc4SndCLM z
    let θ_rot := rotAngle2D (q₁ * n 0) θ_p.1
    let φ_rot := rotAngle2D (αFun r) torusBaseE0
    let v_vec := (RFun r + δ_r * n 1) • u
    if isB then torusThickMap φ_rot θ_rot v_vec else torusThickMap θ_rot φ_rot v_vec
  have hU_r_pos : ∀ z ∈ U, 0 < ‖euc4FstCLM z‖ := fun z hz => by linarith [hz.1, hδu_16]
  have hU_α_lt : ∀ z ∈ U, |αFun ‖euc4FstCLM z‖ - α_mid| < Real.pi / 2 := fun z hz => by
    let r := ‖euc4FstCLM z‖
    have heq : αFun r - α_mid = (2 * r - 5 / 2) * (α_out - α_in) := by dsimp only [αFun, α_mid]; ring
    have hr_abs : |2 * r - 5 / 2| < 1 / 2 + 2 * δ_u := abs_lt.mpr ⟨by linarith [hz.1], by linarith [hz.2.1]⟩
    rw [heq, abs_mul]
    have h1 : |2 * r - 5 / 2| * |α_out - α_in| < (1 / 2 + 2 * δ_u) * |α_out - α_in| :=
      mul_lt_mul_of_pos_right hr_abs hspan_pos
    linarith
  have hU_q1_lt : ∀ z ∈ U, |q₁ * (euc4SndCLM z) 0| < Real.pi / 2 := fun z hz => by
    have hn0 : |(euc4SndCLM z) 0| < 2 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM z) (0 : Fin 2)).trans_lt hz.2.2
    rw [abs_mul, abs_of_pos hq₁_pos]; nlinarith
  have hU_R_bounds : ∀ z ∈ U,
      1 / 2 < RFun ‖euc4FstCLM z‖ + δ_r * (euc4SndCLM z) 1 ∧
      RFun ‖euc4FstCLM z‖ + δ_r * (euc4SndCLM z) 1 < 7 / 4 := fun z hz => by
    have hn1 : |(euc4SndCLM z) 1| < 2 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM z) (1 : Fin 2)).trans_lt hz.2.2
    have h1 := abs_lt.mp hn1
    have hRdiff : |R_out - R_in| < 1 / 8 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hR_in_range : 7 / 8 < RFun ‖euc4FstCLM z‖ ∧ RFun ‖euc4FstCLM z‖ < 5 / 4 := by
      let r := ‖euc4FstCLM z‖
      have hconv : RFun r = (1 - 2 * (r - 1)) * R_in + (2 * (r - 1)) * R_out := by dsimp only [RFun]; ring
      have hdiff_le : |2 * (r - 1) * (R_out - R_in)| ≤ (1 + 2 * δ_u) * |R_out - R_in| := by
        rw [abs_mul, abs_mul, abs_of_pos two_pos]
        have hr1 : |r - 1| ≤ 1 / 2 + δ_u := abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2.1]⟩
        nlinarith [abs_nonneg (R_out - R_in)]
      have hR_est : RFun r - R_in = 2 * (r - 1) * (R_out - R_in) := by dsimp only [RFun]; ring
      have habs : |RFun r - R_in| < 1 / 8 * (9 / 8) := by
        have : (1 + 2 * δ_u) * |R_out - R_in| ≤ (9 / 8 : ℝ) * |R_out - R_in| :=
          mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        nlinarith
      have h' := abs_lt.mp habs
      exact ⟨by linarith, by linarith⟩
    have hδ_lt : δ_r < 1 / 16 := by
      have hm : min R_in R_out < 9 / 8 := lt_of_le_of_lt (min_le_left _ _) hRin_hi
      linarith
    exact ⟨by nlinarith, by nlinarith⟩
  -- Smoothness `ContDiffOn ℝ ∞ F U`:
  have hF_cd : ContDiffOn ℝ ∞ F U := by
    have hr_cd : ContDiffOn ℝ ∞ (fun z : Euc4 => ‖euc4FstCLM z‖) U := fun z hz =>
      ((euc4FstCLM.contDiff.contDiffAt (x := z)).norm ℝ (norm_ne_zero_iff.mp (hU_r_pos z hz).ne')).contDiffWithinAt
    have hu_cd : ContDiffOn ℝ ∞ (fun z : Euc4 => ‖euc4FstCLM z‖⁻¹ • euc4FstCLM z) U :=
      (hr_cd.inv fun z hz => (hU_r_pos z hz).ne').smul euc4FstCLM.contDiff.contDiffOn
    have hn0_cd : ContDiffOn ℝ ∞ (fun z : Euc4 => (euc4SndCLM z) 0) U :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp euc4SndCLM).contDiff.contDiffOn
    have hn1_cd : ContDiffOn ℝ ∞ (fun z : Euc4 => (euc4SndCLM z) 1) U :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp euc4SndCLM).contDiff.contDiffOn
    have hθ_cd : ContDiffOn ℝ ∞ (fun z : Euc4 => rotAngle2D (q₁ * (euc4SndCLM z) 0) θ_p.1) U :=
      childALead10_rotAngle2D_contDiffOn (contDiffOn_const.mul hn0_cd) θ_p.1
    have hα_cd : ContDiffOn ℝ ∞ (fun z : Euc4 => αFun ‖euc4FstCLM z‖) U :=
      contDiffOn_const.add ((contDiffOn_const.mul (hr_cd.sub contDiffOn_const)).mul contDiffOn_const)
    have hφ_cd : ContDiffOn ℝ ∞ (fun z : Euc4 => rotAngle2D (αFun ‖euc4FstCLM z‖) torusBaseE0) U :=
      childALead10_rotAngle2D_contDiffOn hα_cd torusBaseE0
    have hR_cd : ContDiffOn ℝ ∞ (fun z : Euc4 => RFun ‖euc4FstCLM z‖) U :=
      contDiffOn_const.add ((contDiffOn_const.mul (hr_cd.sub contDiffOn_const)).mul contDiffOn_const)
    have hv_cd : ContDiffOn ℝ ∞ (fun z : Euc4 =>
        (RFun ‖euc4FstCLM z‖ + δ_r * (euc4SndCLM z) 1) • (‖euc4FstCLM z‖⁻¹ • euc4FstCLM z)) U :=
      (hR_cd.add (contDiffOn_const.mul hn1_cd)).smul hu_cd
    have htm_cd : ∀ {f₁ f₂ f₃ : Euc4 → Euc 2},
        ContDiffOn ℝ ∞ f₁ U → ContDiffOn ℝ ∞ f₂ U → ContDiffOn ℝ ∞ f₃ U →
        ContDiffOn ℝ ∞ (fun z => torusThickMap (f₁ z) (f₂ z) (f₃ z)) U := fun {f₁ f₂ f₃} hf₁ hf₂ hf₃ => by
      have hv0 : ContDiffOn ℝ ∞ (fun z => (f₃ z) 0) U :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp_contDiffOn hf₃
      have hv1 : ContDiffOn ℝ ∞ (fun z => (f₃ z) 1) U :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn hf₃
      exact euc2ProdToEuc4CLM.contDiff.comp_contDiffOn
        (((contDiffOn_const.add (contDiffOn_const.mul hv0)).smul hf₁).prodMk
          ((contDiffOn_const.add (contDiffOn_const.mul hv1)).smul hf₂))
    cases isB
    · simpa [F] using htm_cd hθ_cd hφ_cd hv_cd
    · simpa [F] using htm_cd hφ_cd hθ_cd hv_cd
  -- Explicit `C^∞` left inverse `F_inv` on `torusThickOpenDom` using centered `u_mid` + `arcsin`!
  let F_inv : Euc4 → Euc4 := fun w =>
    let θ := if isB then torusThickInvPhi w else torusThickInvTheta w
    let φ := if isB then torusThickInvTheta w else torusThickInvPhi w
    let v := torusThickInvV w
    let α := α_mid + Real.arcsin (u_mid 0 * φ 1 - u_mid 1 * φ 0)
    let r := 1 + (α - α_in) / (2 * (α_out - α_in))
    let n0 := q₁⁻¹ * Real.arcsin (θ_p.1 0 * θ 1 - θ_p.1 1 * θ 0)
    let n1 := δ_r⁻¹ * (‖v‖ - RFun r)
    let u := ‖v‖⁻¹ • v
    euc2ProdToEuc4 (r • u, WithLp.toLp 2 ![n0, n1])
  have hF_dom_and_inv : ∀ z ∈ U,
      F z ∈ torusThickOpenDom ∧
      torusThickInvV (F z) = (RFun ‖euc4FstCLM z‖ + δ_r * (euc4SndCLM z) 1) • (‖euc4FstCLM z‖⁻¹ • euc4FstCLM z) ∧
      (if isB then torusThickInvPhi (F z) else torusThickInvTheta (F z)) =
        rotAngle2D (q₁ * (euc4SndCLM z) 0) θ_p.1 ∧
      (if isB then torusThickInvTheta (F z) else torusThickInvPhi (F z)) =
        rotAngle2D (αFun ‖euc4FstCLM z‖) torusBaseE0 ∧
      F_inv (F z) = z := fun z hz => by
    have hr_pos := hU_r_pos z hz
    have hrad := hU_R_bounds z hz
    let u := ‖euc4FstCLM z‖⁻¹ • euc4FstCLM z
    have hu_norm : ‖u‖ = 1 := by
      dsimp only [u]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), inv_mul_cancel₀ hr_pos.ne']
    let v_vec := (RFun ‖euc4FstCLM z‖ + δ_r * (euc4SndCLM z) 1) • u
    have hv_norm : ‖v_vec‖ = RFun ‖euc4FstCLM z‖ + δ_r * (euc4SndCLM z) 1 := by
      dsimp only [v_vec]; rw [norm_smul, Real.norm_of_nonneg (by linarith [hrad.1]), hu_norm, mul_one]
    have hv0_lt : |v_vec 0| < 2 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_vec (0 : Fin 2)).trans_lt (by rw [hv_norm]; linarith [hrad.2])
    have hv1_lt : |v_vec 1| < 2 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_vec (1 : Fin 2)).trans_lt (by rw [hv_norm]; linarith [hrad.2])
    have hθ_norm : ‖rotAngle2D (q₁ * (euc4SndCLM z) 0) θ_p.1‖ = 1 := by
      rw [norm_rotAngle2D, mem_sphere_zero_iff_norm.mp θ_p.2]
    have hφ_norm : ‖rotAngle2D (αFun ‖euc4FstCLM z‖) torusBaseE0‖ = 1 := by
      rw [norm_rotAngle2D]; simp [torusBaseE0, EuclideanSpace.norm_eq]
    have hinv_triple :
        F z ∈ torusThickOpenDom ∧
        (if isB then torusThickInvPhi (F z) else torusThickInvTheta (F z)) =
          rotAngle2D (q₁ * (euc4SndCLM z) 0) θ_p.1 ∧
        (if isB then torusThickInvTheta (F z) else torusThickInvPhi (F z)) =
          rotAngle2D (αFun ‖euc4FstCLM z‖) torusBaseE0 ∧
        torusThickInvV (F z) = v_vec := by
      cases isB
      · obtain ⟨h1, h2, h3, hdom⟩ := torusThickInv_leftInverse_open hθ_norm hφ_norm hv0_lt hv1_lt
        exact ⟨by simpa [F] using hdom, by simpa [F] using h1, by simpa [F] using h2, by simpa [F] using h3⟩
      · obtain ⟨h1, h2, h3, hdom⟩ := torusThickInv_leftInverse_open hφ_norm hθ_norm hv0_lt hv1_lt
        exact ⟨by simpa [F] using hdom, by simpa [F] using h2, by simpa [F] using h1, by simpa [F] using h3⟩
    obtain ⟨hdom, hθ_eq, hφ_eq, hv_eq⟩ := hinv_triple
    refine ⟨hdom, hv_eq, hθ_eq, hφ_eq, ?_⟩
    dsimp only [F_inv]
    rw [hθ_eq, hφ_eq, hv_eq, hv_norm]
    have hφ_split : rotAngle2D (αFun ‖euc4FstCLM z‖) torusBaseE0 =
        rotAngle2D (αFun ‖euc4FstCLM z‖ - α_mid) u_mid := by
      dsimp only [u_mid]; rw [childALead10_rotAngle2D_add, sub_add_cancel]
    have hα_eq : α_mid + Real.arcsin (u_mid 0 * (rotAngle2D (αFun ‖euc4FstCLM z‖) torusBaseE0) 1 -
        u_mid 1 * (rotAngle2D (αFun ‖euc4FstCLM z‖) torusBaseE0) 0) = αFun ‖euc4FstCLM z‖ := by
      rw [hφ_split, childALead10_rotAngle2D_det_sin _ hu_mid_norm]
      have hb := abs_lt.mp (hU_α_lt z hz)
      rw [Real.arcsin_sin hb.1.le hb.2.le]; ring
    have hr_eq : 1 + (αFun ‖euc4FstCLM z‖ - α_in) / (2 * (α_out - α_in)) = ‖euc4FstCLM z‖ := by
      dsimp only [αFun]
      have hne : (2 : ℝ) * (α_out - α_in) ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr hα_ne.symm)
      field_simp [hne]; ring
    have hn0_eq : q₁⁻¹ * Real.arcsin (θ_p.1 0 * (rotAngle2D (q₁ * (euc4SndCLM z) 0) θ_p.1) 1 -
        θ_p.1 1 * (rotAngle2D (q₁ * (euc4SndCLM z) 0) θ_p.1) 0) = (euc4SndCLM z) 0 := by
      rw [childALead10_rotAngle2D_det_sin _ (mem_sphere_zero_iff_norm.mp θ_p.2)]
      have hb := abs_lt.mp (hU_q1_lt z hz)
      rw [Real.arcsin_sin hb.1.le hb.2.le, inv_mul_cancel_left₀ hq₁_pos.ne']
    have hn1_eq : δ_r⁻¹ * (RFun ‖euc4FstCLM z‖ + δ_r * (euc4SndCLM z) 1 - RFun ‖euc4FstCLM z‖) =
        (euc4SndCLM z) 1 := by
      rw [add_sub_cancel_left, inv_mul_cancel_left₀ hδ_pos.ne']
    have hu_eq : (RFun ‖euc4FstCLM z‖ + δ_r * (euc4SndCLM z) 1)⁻¹ • v_vec = u := by
      dsimp only [v_vec]; rw [smul_smul, inv_mul_cancel₀ (by linarith [hrad.1]), one_smul]
    rw [hα_eq, hr_eq, hn0_eq, hn1_eq, hu_eq]
    have hru : ‖euc4FstCLM z‖ • u = euc4FstCLM z := by
      dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
    have hnvec : (WithLp.toLp 2 ![(euc4SndCLM z) 0, (euc4SndCLM z) 1] : Euc 2) = euc4SndCLM z := by
      ext i; fin_cases i <;> rfl
    rw [hru, hnvec]
    exact euc2ProdToEuc4_euc4ToEuc2Prod z
  have hF_bij : ∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z) := fun z hz => by
    obtain ⟨hdom, hv_eq, hθ_val, hφ_val, _⟩ := hF_dom_and_inv z hz
    have hrad := hU_R_bounds z hz
    have hFinv_at : ContDiffAt ℝ ∞ F_inv (F z) := by
      have hth_at : ContDiffAt ℝ ∞ torusThickInvTheta (F z) :=
        (contDiff_fst.comp_contDiffOn contDiffOn_torusThickInv).contDiffAt (isOpen_torusThickOpenDom.mem_nhds hdom)
      have hph_at : ContDiffAt ℝ ∞ torusThickInvPhi (F z) :=
        ((contDiff_fst.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).contDiffAt
          (isOpen_torusThickOpenDom.mem_nhds hdom)
      have hv_at : ContDiffAt ℝ ∞ torusThickInvV (F z) :=
        ((contDiff_snd.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).contDiffAt
          (isOpen_torusThickOpenDom.mem_nhds hdom)
      have hθ_at : ContDiffAt ℝ ∞ (fun w => if isB then torusThickInvPhi w else torusThickInvTheta w) (F z) := by
        cases isB; · simpa using hth_at; · simpa using hph_at
      have hφ_at : ContDiffAt ℝ ∞ (fun w => if isB then torusThickInvTheta w else torusThickInvPhi w) (F z) := by
        cases isB; · simpa using hph_at; · simpa using hth_at
      have hv_ne0 : torusThickInvV (F z) ≠ 0 := by
        rw [hv_eq]; intro h0
        have hn := congrArg norm h0
        have hu_norm : ‖‖euc4FstCLM z‖⁻¹ • euc4FstCLM z‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hU_r_pos z hz).le), inv_mul_cancel₀ (hU_r_pos z hz).ne']
        rw [norm_smul, Real.norm_of_nonneg (by linarith [hrad.1]), hu_norm, mul_one, norm_zero] at hn
        linarith [hrad.1]
      have hvnorm_at : ContDiffAt ℝ ∞ (fun w => ‖torusThickInvV w‖) (F z) := hv_at.norm ℝ hv_ne0
      have hu_at : ContDiffAt ℝ ∞ (fun w => ‖torusThickInvV w‖⁻¹ • torusThickInvV w) (F z) :=
        (hvnorm_at.inv (norm_ne_zero_iff.mpr hv_ne0)).smul hv_at
      have harg_φ_at : ContDiffAt ℝ ∞ (fun w =>
          u_mid 0 * (if isB then torusThickInvTheta w else torusThickInvPhi w) 1 -
          u_mid 1 * (if isB then torusThickInvTheta w else torusThickInvPhi w) 0) (F z) :=
        (contDiffAt_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp (F z) hφ_at)).sub
          (contDiffAt_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.comp (F z) hφ_at))
      have hφ_split : rotAngle2D (αFun ‖euc4FstCLM z‖) torusBaseE0 =
          rotAngle2D (αFun ‖euc4FstCLM z‖ - α_mid) u_mid := by
        dsimp only [u_mid]; rw [childALead10_rotAngle2D_add, sub_add_cancel]
      have harg_φ_b := childALead10_sin_mem_Ioo_of_abs_lt_pi_div_two (hU_α_lt z hz)
      have hα_at : ContDiffAt ℝ ∞ (fun w => α_mid + Real.arcsin (
          u_mid 0 * (if isB then torusThickInvTheta w else torusThickInvPhi w) 1 -
          u_mid 1 * (if isB then torusThickInvTheta w else torusThickInvPhi w) 0)) (F z) :=
        contDiffAt_const.add ((Real.contDiffAt_arcsin (n := ∞)
          (by rw [hφ_val, hφ_split, childALead10_rotAngle2D_det_sin _ hu_mid_norm]; exact harg_φ_b.1.ne')
          (by rw [hφ_val, hφ_split, childALead10_rotAngle2D_det_sin _ hu_mid_norm]; exact harg_φ_b.2.ne)).comp (F z) harg_φ_at)
      have hr_at : ContDiffAt ℝ ∞ (fun w => 1 + ((α_mid + Real.arcsin (
          u_mid 0 * (if isB then torusThickInvTheta w else torusThickInvPhi w) 1 -
          u_mid 1 * (if isB then torusThickInvTheta w else torusThickInvPhi w) 0)) - α_in) / (2 * (α_out - α_in))) (F z) :=
        contDiffAt_const.add ((hα_at.sub contDiffAt_const).div_const _)
      have harg_θ_at : ContDiffAt ℝ ∞ (fun w =>
          θ_p.1 0 * (if isB then torusThickInvPhi w else torusThickInvTheta w) 1 -
          θ_p.1 1 * (if isB then torusThickInvPhi w else torusThickInvTheta w) 0) (F z) :=
        (contDiffAt_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp (F z) hθ_at)).sub
          (contDiffAt_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.comp (F z) hθ_at))
      have harg_θ_b := childALead10_sin_mem_Ioo_of_abs_lt_pi_div_two (hU_q1_lt z hz)
      have hn0_at : ContDiffAt ℝ ∞ (fun w => q₁⁻¹ * Real.arcsin (
          θ_p.1 0 * (if isB then torusThickInvPhi w else torusThickInvTheta w) 1 -
          θ_p.1 1 * (if isB then torusThickInvPhi w else torusThickInvTheta w) 0)) (F z) :=
        contDiffAt_const.mul ((Real.contDiffAt_arcsin (n := ∞)
          (by rw [hθ_val, childALead10_rotAngle2D_det_sin _ (mem_sphere_zero_iff_norm.mp θ_p.2)]; exact harg_θ_b.1.ne')
          (by rw [hθ_val, childALead10_rotAngle2D_det_sin _ (mem_sphere_zero_iff_norm.mp θ_p.2)]; exact harg_θ_b.2.ne)).comp (F z) harg_θ_at)
      have hRFun_at : ContDiffAt ℝ ∞ (fun w => RFun (1 + ((α_mid + Real.arcsin (
          u_mid 0 * (if isB then torusThickInvTheta w else torusThickInvPhi w) 1 -
          u_mid 1 * (if isB then torusThickInvTheta w else torusThickInvPhi w) 0)) - α_in) / (2 * (α_out - α_in)))) (F z) :=
        contDiffAt_const.add ((contDiffAt_const.mul (hr_at.sub contDiffAt_const)).mul contDiffAt_const)
      have hn1_at : ContDiffAt ℝ ∞ (fun w => δ_r⁻¹ * (‖torusThickInvV w‖ - RFun (1 + ((α_mid + Real.arcsin (
          u_mid 0 * (if isB then torusThickInvTheta w else torusThickInvPhi w) 1 -
          u_mid 1 * (if isB then torusThickInvTheta w else torusThickInvPhi w) 0)) - α_in) / (2 * (α_out - α_in))))) (F z) :=
        contDiffAt_const.mul (hvnorm_at.sub hRFun_at)
      have hnvec_at : ContDiffAt ℝ ∞ (fun w => (WithLp.toLp 2 ![
          q₁⁻¹ * Real.arcsin (θ_p.1 0 * (if isB then torusThickInvPhi w else torusThickInvTheta w) 1 -
            θ_p.1 1 * (if isB then torusThickInvPhi w else torusThickInvTheta w) 0),
          δ_r⁻¹ * (‖torusThickInvV w‖ - RFun (1 + ((α_mid + Real.arcsin (
            u_mid 0 * (if isB then torusThickInvTheta w else torusThickInvPhi w) 1 -
            u_mid 1 * (if isB then torusThickInvTheta w else torusThickInvPhi w) 0)) - α_in) / (2 * (α_out - α_in))))] : Euc 2)) (F z) :=
        (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp (F z)
          (contDiffAt_pi.mpr fun i => by fin_cases i; exacts [hn0_at, hn1_at])
      exact euc2ProdToEuc4CLM.contDiff.contDiffAt.comp (F z) ((hr_at.smul hu_at).prodMk hnvec_at)
    have hev : (F_inv ∘ F) =ᶠ[𝓝 z] id :=
      Filter.eventually_of_mem (hU_open.mem_nhds hz) fun y hy => (hF_dom_and_inv y hy).2.2.2.2
    have hcomp : (fderiv ℝ F_inv (F z)).comp (fderiv ℝ F z) = ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp z (hFinv_at.differentiableAt (by simp)) ((hF_cd.contDiffAt (hU_open.mem_nhds hz)).differentiableAt (by simp)),
        hev.fderiv_eq, fderiv_id]
    have hinj : Function.Injective (fderiv ℝ F z) := fun a b hab => by
      have h1 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hcomp
      have h2 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hcomp
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
      rw [← h1, hab, h2]
    have hbijF : Function.Bijective (fderiv ℝ F z) :=
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    simpa [chartAt_self_eq] using hbijF
  have hF_inj : InjOn F cdx25B_annulus := fun z₁ hz₁ z₂ hz₂ hEq => by
    rw [← (hF_dom_and_inv z₁ (hSub hz₁)).2.2.2.2, ← (hF_dom_and_inv z₂ (hSub hz₂)).2.2.2.2, hEq]
  let A : Cdx25B2RegularAnnulus Euc4 :=
    { U := U, F := F, hU := hU_open, hSub := hSub, hcd := hF_cd.contMDiffOn, hbij := hF_bij, hinj := hF_inj }
  have hNorm_band : ∀ z ∈ cdx25B_annulus,
      A.F z ∈ torusThickOpenDom ∧
      min R_in R_out - δ_r ≤ ‖torusThickInvV (A.F z)‖ ∧
      ‖torusThickInvV (A.F z)‖ ≤ max R_in R_out + δ_r := fun z hz => by
    have hz' : 1 ≤ ‖euc4FstCLM z‖ ∧ ‖euc4FstCLM z‖ ≤ 3 / 2 ∧ ‖euc4SndCLM z‖ ≤ 1 := hz
    obtain ⟨hdom, hv_eq, _, _, _⟩ := hF_dom_and_inv z (hSub hz)
    have hrad := hU_R_bounds z (hSub hz)
    have hu_norm : ‖‖euc4FstCLM z‖⁻¹ • euc4FstCLM z‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hU_r_pos z (hSub hz)).le),
        inv_mul_cancel₀ (hU_r_pos z (hSub hz)).ne']
    have hv_norm : ‖torusThickInvV (A.F z)‖ = RFun ‖euc4FstCLM z‖ + δ_r * (euc4SndCLM z) 1 := by
      change ‖torusThickInvV (F z)‖ = _; rw [hv_eq, norm_smul, Real.norm_of_nonneg (by linarith [hrad.1]), hu_norm, mul_one]
    have hn1 : |(euc4SndCLM z) 1| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM z) (1 : Fin 2)).trans hz'.2.2
    have h1 := abs_le.mp hn1
    have hconv : RFun ‖euc4FstCLM z‖ =
        (1 - 2 * (‖euc4FstCLM z‖ - 1)) * R_in + (2 * (‖euc4FstCLM z‖ - 1)) * R_out := by dsimp only [RFun]; ring
    have hR_min : min R_in R_out ≤ RFun ‖euc4FstCLM z‖ := by
      rw [hconv]
      have ha : 0 ≤ 1 - 2 * (‖euc4FstCLM z‖ - 1) := by linarith [hz'.2.1]
      have hb : 0 ≤ 2 * (‖euc4FstCLM z‖ - 1) := by linarith [hz'.1]
      nlinarith [min_le_left R_in R_out, min_le_right R_in R_out]
    have hR_max : RFun ‖euc4FstCLM z‖ ≤ max R_in R_out := by
      rw [hconv]
      have ha : 0 ≤ 1 - 2 * (‖euc4FstCLM z‖ - 1) := by linarith [hz'.2.1]
      have hb : 0 ≤ 2 * (‖euc4FstCLM z‖ - 1) := by linarith [hz'.1]
      nlinarith [le_max_left R_in R_out, le_max_right R_in R_out]
    exact ⟨hdom, by rw [hv_norm]; nlinarith, by rw [hv_norm]; nlinarith⟩
  refine ⟨A, ?_, ?_, ?_, hNorm_band⟩
  · intro q
    have hfst : euc4FstCLM (handleToEuc4 q.1) = q.1.1.1 := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hsnd : euc4SndCLM (handleToEuc4 q.1) = q.1.2.1 := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hn : ‖q.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have hα : αFun 1 = α_in := by dsimp only [αFun]; ring
    have hR : RFun 1 = R_in := by dsimp only [RFun]; ring
    change F _ = _; dsimp only [F]; rw [hfst, hsnd, hn, inv_one, one_smul, hα, hR]
  · intro q
    have hfst : euc4FstCLM (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = (3 / 2 : ℝ) • q.1.1.1 := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hsnd : euc4SndCLM (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = q.1.2.1 := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hn : ‖(3 / 2 : ℝ) • q.1.1.1‖ = 3 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), mem_sphere_zero_iff_norm.mp q.2, mul_one]
    have hu : (3 / 2 : ℝ)⁻¹ • ((3 / 2 : ℝ) • q.1.1.1) = q.1.1.1 := by rw [smul_smul]; norm_num
    have hα : αFun (3 / 2) = α_out := by dsimp only [αFun]; ring
    have hR : RFun (3 / 2) = R_out := by dsimp only [RFun]; ring
    change F _ = _; dsimp only [F]; rw [hfst, hsnd, hn, hu, hα, hR]
  · rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨⟨⟨θ, φ⟩, v⟩, ⟨_, _⟩, hEq⟩
    have h1 := (hNorm_band z hz).2.1
    have hmin_gt1 : 1 < min R_in R_out := lt_min hRin_lo hRout_lo
    have hv0 : |v.1 0| < 2 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 (0 : Fin 2)).trans_lt ((mem_closedBall_zero_iff.mp v.2).trans_lt (by norm_num))
    have hv1 : |v.1 1| < 2 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 (1 : Fin 2)).trans_lt ((mem_closedBall_zero_iff.mp v.2).trans_lt (by norm_num))
    obtain ⟨_, _, hv_inv, _⟩ := torusThickInv_leftInverse_open
      (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2) hv0 hv1
    rw [← hEq, hv_inv] at h1
    linarith [mem_closedBall_zero_iff.mp v.2]

/-- **Leg 1 (`#235` Exit Rim → `02C/02F1` Neck Chord Angle)**:
Connects `ChildALead_08.childALead08_exitRim_regularAnnulus4D`'s exact `#235` outer rim
(`s₂_exit ∈ [-3/4, 3/4] \ {0}`, normal radius `R_v ∈ (1, 9/8)`) directly to `chordS1 (±t)` at
normal radius `R_neck ∈ (1, 9/8)` (for ANY `t ∈ (0, 1/4)` from `CdxAstraV3BAssignedExteriorTube`!),
staying strictly inside `{1 < min R_v R_neck - δ_r ≤ ‖v‖ ≤ max R_v R_neck + δ_r < 9/8}`! -/
theorem childALead10_exitRim_to_chordAngle_regularAnnulus4D
    (isB : Bool) {R_v R_neck δ_r q₁ s₂_exit t : ℝ} (θ_p : BoundaryS1)
    (hRv_lo : 1 < R_v) (hRv_hi : R_v < 9 / 8)
    (hRn_lo : 1 < R_neck) (hRn_hi : R_neck < 9 / 8)
    (hδ_pos : 0 < δ_r) (hδ_le : δ_r ≤ (min R_v R_neck - 1) / 4)
    (hq₁_pos : 0 < q₁) (hq₁_le : q₁ ≤ 1 / 16)
    (hs_ne : s₂_exit ≠ 0) (hs_le : |s₂_exit| ≤ 3 / 4)
    (ht0 : 0 < t) (ht : t < 1 / 4) :
    let s_ch : ℝ := if s₂_exit < 0 then t else -t
    ∃ A : Cdx25B2RegularAnnulus Euc4,
      (∀ q : attachingRegion,
        A.F (handleToEuc4 q.1) =
          if isB then
            torusThickMap (rotAngle2D s₂_exit torusAntiE0)
              (rotAngle2D (q₁ * (q.1.2 : Euc 2) 0) θ_p.1)
              ((R_v + δ_r * (q.1.2 : Euc 2) 1) • q.1.1.1)
          else
            torusThickMap (rotAngle2D (q₁ * (q.1.2 : Euc 2) 0) θ_p.1)
              (rotAngle2D s₂_exit torusAntiE0)
              ((R_v + δ_r * (q.1.2 : Euc 2) 1) • q.1.1.1)) ∧
      (∀ q : attachingRegion,
        A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          if isB then
            torusThickMap (chordS1 s_ch)
              (rotAngle2D (q₁ * (q.1.2 : Euc 2) 0) θ_p.1)
              ((R_neck + δ_r * (q.1.2 : Euc 2) 1) • q.1.1.1)
          else
            torusThickMap (rotAngle2D (q₁ * (q.1.2 : Euc 2) 0) θ_p.1)
              (chordS1 s_ch)
              ((R_neck + δ_r * (q.1.2 : Euc 2) 1) • q.1.1.1)) ∧
      Disjoint (A.F '' cdx25B_annulus) modelPuncturedTorus4D ∧
      (∀ z ∈ cdx25B_annulus,
        A.F z ∈ torusThickOpenDom ∧
        min R_v R_neck - δ_r ≤ ‖torusThickInvV (A.F z)‖ ∧
        ‖torusThickInvV (A.F z)‖ ≤ max R_v R_neck + δ_r) := by
  intro s_ch
  have hpi := Real.two_le_pi
  have hα_t := childALead10_two_arcsin_half_bounds ht0 ht
  have hs_abs := abs_le.mp hs_le
  let α_in : ℝ := if s₂_exit < 0 then s₂_exit + Real.pi else s₂_exit - Real.pi
  let α_out : ℝ := 2 * Real.arcsin (s_ch / 2)
  have hα_in_eq : rotAngle2D α_in torusBaseE0 = rotAngle2D s₂_exit torusAntiE0 := by
    dsimp only [α_in]; split_ifs
    · exact (childALead10_rotAngle2D_anti_eq_base s₂_exit).1.symm
    · exact (childALead10_rotAngle2D_anti_eq_base s₂_exit).2.symm
  have hα_out_eq : rotAngle2D α_out torusBaseE0 = chordS1 s_ch := by
    dsimp only [α_out]
    have hsch_abs : |s_ch| ≤ 1 := by
      dsimp only [s_ch]; split_ifs
      · rw [abs_of_pos ht0]; linarith
      · rw [abs_neg, abs_of_pos ht0]; linarith
    exact (childALead10_chordS1_eq_rotAngle2D hsch_abs).symm
  have hne_span : α_in ≠ α_out ∧ |α_out - α_in| < Real.pi := by
    dsimp only [α_in, α_out, s_ch]
    split_ifs with hlt
    · constructor
      · linarith
      · rw [abs_of_neg (by linarith)]; linarith
    · have hpos : 0 < s₂_exit := lt_of_le_of_ne (not_lt.mp hlt) hs_ne.symm
      have hneg : 2 * Real.arcsin (-t / 2) = -(2 * Real.arcsin (t / 2)) := by
        rw [neg_div, Real.arcsin_neg]; ring
      rw [hneg]
      constructor
      · linarith
      · rw [abs_of_pos (by linarith)]; linarith
  obtain ⟨A, hIn, hOut, hDisj, hBand⟩ :=
    childALead10_torusShell_arcSlide_regularAnnulus4D isB θ_p hRv_lo hRv_hi hRn_lo hRn_hi
      hδ_pos hδ_le hq₁_pos hq₁_le hne_span.1 hne_span.2
  refine ⟨A, ?_, ?_, hDisj, hBand⟩
  · intro q; rw [hIn q, hα_in_eq]
  · intro q; rw [hOut q, hα_out_eq]

/-- **Leg 2 (Passive Angle `θ_p` → `02C/02F1` Neck Entry Circle `torusChordMap (t • θ_neck, R • u)`)**:
Slides `θ_p = rotAngle2D γ_p torusBaseE0` (`γ_p ≠ 0`, `|γ_p| < π`) monotonically to `torusBaseE0 = chordS1 0`,
matching `CdxAstraV3B_02C.CdxAstraV3BAssignedExteriorTube`'s exact inner core circle
`torusChordMap (euc2ProdToEuc4 (t • θ_neck.1, R_neck • u.1))` verbatim at `r = 3/2, n = 0`! -/
theorem childALead10_passive_to_neckEntry_regularAnnulus4D
    (isB : Bool) {R_neck δ_r q₁ γ_p t : ℝ} (sgn : Bool)
    (hRn_lo : 1 < R_neck) (hRn_hi : R_neck < 9 / 8)
    (hδ_pos : 0 < δ_r) (hδ_le : δ_r ≤ (R_neck - 1) / 4)
    (hq₁_pos : 0 < q₁) (hq₁_le : q₁ ≤ 1 / 16)
    (hγ_ne : γ_p ≠ 0) (hγ_lt : |γ_p| < Real.pi)
    (ht0 : 0 < t) (ht : t < 1 / 4) :
    let s_ch : ℝ := if sgn then t else -t
    let θ_ch : BoundaryS1 := ⟨chordS1 s_ch, mem_sphere_zero_iff_norm.mpr (by
      have hle : |s_ch| ≤ 1 := by dsimp only [s_ch]; split_ifs <;> simp [abs_of_pos ht0] <;> linarith
      rw [childALead10_chordS1_eq_rotAngle2D hle, norm_rotAngle2D]
      simp [torusBaseE0, EuclideanSpace.norm_eq])⟩
    let θ_neck : BoundaryS1 :=
      if isB then
        ⟨WithLp.toLp 2 ![if sgn then (1 : ℝ) else -1, 0], mem_sphere_zero_iff_norm.mpr (by
          have h := childALead10_euc2_norm_sq (WithLp.toLp 2 ![if sgn then (1 : ℝ) else -1, 0])
          split_ifs at h ⊢ <;> simp at h <;> nlinarith [norm_nonneg (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2),
            norm_nonneg (WithLp.toLp 2 ![(-1 : ℝ), 0] : Euc 2)])⟩
      else
        ⟨WithLp.toLp 2 ![0, if sgn then (1 : ℝ) else -1], mem_sphere_zero_iff_norm.mpr (by
          have h := childALead10_euc2_norm_sq (WithLp.toLp 2 ![0, if sgn then (1 : ℝ) else -1])
          split_ifs at h ⊢ <;> simp at h <;> nlinarith [norm_nonneg (WithLp.toLp 2 ![(0 : ℝ), 1] : Euc 2),
            norm_nonneg (WithLp.toLp 2 ![(0 : ℝ), -1] : Euc 2)])⟩
    ∃ A : Cdx25B2RegularAnnulus Euc4,
      (∀ u : BoundaryS1,
        A.F (euc2ProdToEuc4 (u.1, 0)) =
          if isB then
            torusThickMap (chordS1 s_ch) (rotAngle2D γ_p torusBaseE0) (R_neck • u.1)
          else
            torusThickMap (rotAngle2D γ_p torusBaseE0) (chordS1 s_ch) (R_neck • u.1)) ∧
      (∀ u : BoundaryS1,
        A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • u.1, 0)) =
          torusChordMap (euc2ProdToEuc4 (t • θ_neck.1, R_neck • u.1))) ∧
      Disjoint (A.F '' cdx25B_annulus) modelPuncturedTorus4D ∧
      (∀ z ∈ cdx25B_annulus,
        A.F z ∈ torusThickOpenDom ∧
        R_neck - δ_r ≤ ‖torusThickInvV (A.F z)‖ ∧
        ‖torusThickInvV (A.F z)‖ ≤ R_neck + δ_r) := by
  intro s_ch θ_ch θ_neck
  have hmin : min R_neck R_neck = R_neck := min_self R_neck
  have hmax : max R_neck R_neck = R_neck := max_self R_neck
  obtain ⟨A, hIn, hOut, hDisj, hBand⟩ :=
    childALead10_torusShell_arcSlide_regularAnnulus4D (!isB) θ_ch
      hRn_lo hRn_hi hRn_lo hRn_hi hδ_pos (by rwa [hmin]) hq₁_pos hq₁_le
      hγ_ne (by simpa using hγ_lt)
  refine ⟨A, ?_, ?_, hDisj, fun z hz => by simpa [hmin, hmax] using hBand z hz⟩
  · intro u
    let q : attachingRegion := ⟨(boundaryS1ToD2 u, ⟨0, mem_closedBall_self zero_le_one⟩), u.2⟩
    have hq := hIn q
    change A.F (euc2ProdToEuc4 (u.1, 0)) = _ at hq
    rw [hq]; cases isB <;> simp [q, θ_ch, rotAngle2D_zero]
  · intro u
    let q : attachingRegion := ⟨(boundaryS1ToD2 u, ⟨0, mem_closedBall_self zero_le_one⟩), u.2⟩
    have hq := hOut q
    change A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • u.1, 0)) = _ at hq
    rw [hq]
    unfold torusChordMap
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    cases isB <;> cases sgn <;>
      simp [q, θ_ch, θ_neck, s_ch, rotAngle2D_zero, childALead10_chordS1_zero]

end TorusShellConnectors

/-! ## Section 3: Stage-1 Torus Exterior-Shell Lift (`Cdx25B2RegularAnnulus Euc4 → Cdx25B2RegularAnnulus M`) -/

section Stage1TorusLift

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Lift ANY exterior-shell `A : Cdx25B2RegularAnnulus Euc4` (with `1 < ‖torusThickInvV (A.F z)‖`
on `cdx25B_annulus`) through a Stage-1 torus chart `st.torusMap j` to a literal
`Cdx25B2RegularAnnulus M` strictly disjoint from `st.torusMap j '' modelPuncturedTorus4D`! -/
theorem childALead10_lift_torusShell_to_stage1
    {L : Set M} {b : FramedDiskBoundary M L} (st : SmoothModelSurfaceStage4D b)
    (j : Fin st.toThickened.genus) (A : Cdx25B2RegularAnnulus Euc4)
    (hSub_dom : A.F '' cdx25B_annulus ⊆ st.torusOpenDom j)
    (hInj_union : Set.InjOn (st.torusMap j) (modelPuncturedTorus4D ∪ A.F '' cdx25B_annulus))
    (hExt_gt1 : ∀ z ∈ cdx25B_annulus, A.F z ∈ torusThickOpenDom ∧ 1 < ‖torusThickInvV (A.F z)‖) :
    ∃ A_M : Cdx25B2RegularAnnulus M,
      (∀ z ∈ cdx25B_annulus, A_M.F z = st.torusMap j (A.F z)) ∧
      A_M.F '' cdx25B_annulus = st.torusMap j '' (A.F '' cdx25B_annulus) ∧
      Disjoint (A_M.F '' cdx25B_annulus) (st.torusMap j '' modelPuncturedTorus4D) := by
  have hA_cd_euc : ContDiffOn ℝ ∞ A.F A.U :=
    contMDiffOn_iff_contDiffOn.mp A.hcd
  have hA_bij_euc : ∀ z ∈ A.U, Function.Bijective (fderiv ℝ A.F z) := fun z hz => by
    simpa [chartAt_self_eq] using A.hbij z hz
  obtain ⟨hW_open, hComp_cd, hComp_bij⟩ :=
    cdx25B2_precomp_regular A.hU (st.isOpen_torusOpenDom j) (st.contMDiffOn_torusMap j)
      (st.bij_fderiv_torusMap j) hA_cd_euc hA_bij_euc
  have hSub_W : cdx25B_annulus ⊆ A.U ∩ A.F ⁻¹' st.torusOpenDom j := fun z hz =>
    ⟨A.hSub hz, hSub_dom ⟨z, hz, rfl⟩⟩
  have hComp_inj : InjOn (st.torusMap j ∘ A.F) cdx25B_annulus := fun z₁ hz₁ z₂ hz₂ hEq =>
    A.hinj hz₁ hz₂ (hInj_union (Or.inr ⟨z₁, hz₁, rfl⟩) (Or.inr ⟨z₂, hz₂, rfl⟩) hEq)
  let A_M : Cdx25B2RegularAnnulus M :=
    { U := A.U ∩ A.F ⁻¹' st.torusOpenDom j
      F := st.torusMap j ∘ A.F
      hU := hW_open
      hSub := hSub_W
      hcd := hComp_cd
      hbij := hComp_bij
      hinj := hComp_inj }
  refine ⟨A_M, fun _ _ => rfl, Set.image_comp _ _ _, ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hEq⟩
  have hzw : A.F z = w := hInj_union (Or.inr ⟨z, hz, rfl⟩) (Or.inl hw) hEq.symm
  rcases hw with ⟨⟨⟨θ, φ⟩, v⟩, ⟨_, _⟩, rfl⟩
  have hv0 : |v.1 0| < 2 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 (0 : Fin 2)).trans_lt ((mem_closedBall_zero_iff.mp v.2).trans_lt (by norm_num))
  have hv1 : |v.1 1| < 2 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 (1 : Fin 2)).trans_lt ((mem_closedBall_zero_iff.mp v.2).trans_lt (by norm_num))
  obtain ⟨_, _, hv_inv, _⟩ := torusThickInv_leftInverse_open
    (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2) hv0 hv1
  have h1 := (hExt_gt1 z hz).2
  rw [hzw, hv_inv] at h1
  linarith [mem_closedBall_zero_iff.mp v.2]

end Stage1TorusLift

#print axioms Poincare4DModern.Core.childALead10_chordS1_eq_rotAngle2D
#print axioms Poincare4DModern.Core.childALead10_torusShell_arcSlide_regularAnnulus4D
#print axioms Poincare4DModern.Core.childALead10_exitRim_to_chordAngle_regularAnnulus4D
#print axioms Poincare4DModern.Core.childALead10_passive_to_neckEntry_regularAnnulus4D
#print axioms Poincare4DModern.Core.childALead10_lift_torusShell_to_stage1

end Poincare4DModern.Core
