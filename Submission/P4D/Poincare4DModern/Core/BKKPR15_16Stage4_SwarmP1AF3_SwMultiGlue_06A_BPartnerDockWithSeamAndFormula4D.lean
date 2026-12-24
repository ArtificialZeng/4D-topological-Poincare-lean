/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwV3BGlue_07_SimultaneousParBShrinkAndAllCrossingsDocks4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwAlphaBody_10_EndToEndActualAPartnerMultiPBaseCap4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Path Alpha Multi-Crossing Glue Module 06A: Simultaneous B-Partner Regular Docks with Explicit Formula, Wall-Clearance & Seam (`SwMultiGlue_06A`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwMultiGlue_06A_BPartnerDockWithSeamAndFormula4D`)

Exact B-partner twin of `SwAlphaBody_10.swAlphaBody10_simultaneous_parA_regularDocks_entryNhds_and_seams`,
supplying `SwMultiGlue_05` on B-partner (`isB = true`) crossings with:
- regular injective 4D torus-docking charts `Φ_sub p` on `U_sub = {|z 0| < 3/16, |z 1| < 11/16, ‖snd z‖ < 2}`,
- explicit closed-form evaluation `hFormula` on `3/4 ≤ r_v`,
- exact `SwMultiGlue_05.hZ_dock` wall-clearance `((3/8 ≤ |z 1| ≤ 5/8) ∨ (1 < ‖snd z‖ ∧ |z 3| ≤ 1/2)) → Φ_sub p z ∉ v6StepDKbB Qv`,
- open collar-entry neighborhoods `U_entry p ⊆ Φ_sub p '' U_sub` containing
  `(S1.t k).torusMap j (torusBasisBMap (rot t_p e₀, 0))`, AND
- compactly-supported `T_y`- & `v6StepDKbB`-clear seam diffeomorphisms `Φ_seam` mapping every
  `m_arr ∈ U_entry p \ T_y` onto `Φ_sub p !₂[0, 0, 9/8, 0]`.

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

/-! ## Section 1: B-Partner Wall-Clear 4-Axis Seam Diffeomorphism in `Euc4` -/

section BSeamEuc4

private lemma swMultiGlue06A_euc4_norm_sq_split (z : Euc4) :
    ‖z‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 + ‖euc4SndCLM z‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [euc4SndCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]; ring

private lemma swMultiGlue06A_euc4Snd_norm_sq (z : Euc4) :
    ‖euc4SndCLM z‖ ^ 2 = (z 2) ^ 2 + (z 3) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [euc4SndCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]

private lemma swMultiGlue06A_rotAngle2D_add (a b : ℝ) (u : Euc 2) :
    rotAngle2D a (rotAngle2D b u) = rotAngle2D (a + b) u := by
  ext i; fin_cases i
  · simp [rotAngle2D, Real.cos_add, Real.sin_add]; ring
  · simp [rotAngle2D, Real.cos_add, Real.sin_add]; ring

private lemma swMultiGlue06A_rotAngle2D_torusBaseE0_injOn :
    Set.InjOn (fun t : ℝ => rotAngle2D t torusBaseE0) (Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) := by
  intro a ha b hb hEq
  have h1 := congrArg (fun u : Euc 2 => u 1) hEq
  simp only [rotAngle2D, torusBaseE0, Matrix.cons_val_one, Matrix.cons_val_zero,
    mul_one, mul_zero, add_zero] at h1
  exact Real.strictMonoOn_sin.injOn ha hb h1

private lemma swMultiGlue06A_oneAxis_boxShift4D
    (j : Fin 4) (c_mid r_in r_out : Fin 4 → ℝ)
    (hr0 : ∀ k, 0 < r_in k) (hrlt : ∀ k, r_in k < r_out k) (shift : ℝ) :
    ∃ Φ : SmoothEucDiffeo 4,
      (∀ z : Euc4, (∃ k : Fin 4, r_out k ≤ |z k - c_mid k|) → Φ.toEquiv z = z) ∧
      (∀ z : Euc4, (∀ k : Fin 4, |z k - c_mid k| ≤ r_in k) →
        |z j + shift - c_mid j| ≤ r_in j →
        Φ.toEquiv z = z + shift • EuclideanSpace.single j (1 : ℝ)) := by
  let c_vec : Euc4 := WithLp.toLp 2 c_mid
  let f : Fin 4 → Euc4 → ℝ := fun k w =>
    if k = j then (1 : ℝ) else swBBPushPlateau1D (r_in k) (r_out k) (w k)
  let χ₀ : Euc4 → ℝ := fun w => f 0 w * f 1 w * f 2 w * f 3 w
  have hf_cd (k : Fin 4) : ContDiff ℝ ∞ (f k) := by
    dsimp only [f]; split_ifs
    · exact contDiff_const
    · exact (swBBPushPlateau1D_contDiff (r_in k) (r_out k)).comp
        (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  have hf_bd (k : Fin 4) (w : Euc4) : 0 ≤ f k w ∧ f k w ≤ 1 := by
    dsimp only [f]; split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact swBBPushPlateau1D_bounds (r_in k) (r_out k) (w k)
  have hf_indep (k : Fin 4) (w : Euc4) (t : ℝ) :
      f k (w + t • EuclideanSpace.single j (1 : ℝ)) = f k w := by
    dsimp only [f]; split_ifs with hkj
    · rfl
    · simp [EuclideanSpace.single, hkj]
  have hχ_cd : ContDiff ℝ ∞ χ₀ :=
    (((hf_cd 0).mul (hf_cd 1)).mul (hf_cd 2)).mul (hf_cd 3)
  have hχ_indep : ∀ (w : Euc4) (t : ℝ), χ₀ (w + t • EuclideanSpace.single j (1 : ℝ)) = χ₀ w := by
    intro w t; dsimp only [χ₀]; rw [hf_indep 0, hf_indep 1, hf_indep 2, hf_indep 3]
  have hχ_bd : ∀ w : Euc4, |χ₀ w| ≤ 1 := fun w => by
    obtain ⟨h0a, h0b⟩ := hf_bd 0 w; obtain ⟨h1a, h1b⟩ := hf_bd 1 w
    obtain ⟨h2a, h2b⟩ := hf_bd 2 w; obtain ⟨h3a, h3b⟩ := hf_bd 3 w
    have h01 : 0 ≤ f 0 w * f 1 w ∧ f 0 w * f 1 w ≤ 1 := ⟨mul_nonneg h0a h1a, by nlinarith⟩
    have h012 : 0 ≤ f 0 w * f 1 w * f 2 w ∧ f 0 w * f 1 w * f 2 w ≤ 1 := ⟨mul_nonneg h01.1 h2a, by nlinarith⟩
    have hnn : 0 ≤ χ₀ w := mul_nonneg h012.1 h3a
    rw [abs_of_nonneg hnn]; dsimp only [χ₀]; nlinarith
  obtain ⟨Φ₀, hΦ₀_cd, hΦ₀_symm, _, hΦ₀_fix, hΦ₀_lin⟩ :=
    swBBPush_kStep_coordShift4D j hχ_cd hχ_indep hχ_bd (hr0 j) (hrlt j) shift
  let T : Euc4 ≃ₜ Euc4 := (Homeomorph.subRight c_vec).trans (Φ₀.trans (Homeomorph.addRight c_vec))
  let Φ : SmoothEucDiffeo 4 :=
    { toEquiv := T.toEquiv
      contDiff_toFun := (hΦ₀_cd.comp (contDiff_id.sub contDiff_const)).add contDiff_const
      contDiff_invFun := (hΦ₀_symm.comp (contDiff_id.sub contDiff_const)).add contDiff_const }
  refine ⟨Φ, fun z ⟨k, hk⟩ => ?_, fun z hz hsh => ?_⟩
  · have hfix₀ : Φ₀ (z - c_vec) = z - c_vec := by
      apply (hΦ₀_fix (z - c_vec) _).1
      by_cases hkj : k = j
      · subst hkj; exact Or.inr (by simpa [c_vec] using hk)
      · left
        have hfk0 : f k (z - c_vec) = 0 := by
          simp only [f, hkj, ↓reduceIte]
          exact swBBPushPlateau1D_zero_of_ge (hr0 k).le (hrlt k) (by simpa [c_vec] using hk)
        change f 0 (z - c_vec) * f 1 (z - c_vec) * f 2 (z - c_vec) * f 3 (z - c_vec) = 0
        fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hfk0 <;> simp [hfk0]
    change Φ₀ (z - c_vec) + c_vec = z
    rw [hfix₀, sub_add_cancel]
  · have hfk1 (k : Fin 4) : f k (z - c_vec) = 1 := by
      dsimp only [f]; split_ifs
      · rfl
      · exact swBBPushPlateau1D_one_of_le (hr0 k).le (hrlt k) (by simpa [c_vec] using hz k)
    have hχ1 : χ₀ (z - c_vec) = 1 := by dsimp only [χ₀]; rw [hfk1 0, hfk1 1, hfk1 2, hfk1 3]; norm_num
    have hlin := hΦ₀_lin (z - c_vec) (by simpa [c_vec] using hz j) (by
      rw [hχ1, mul_one]
      have : (z - c_vec) j + shift = z j + shift - c_mid j := by simp [c_vec]; ring
      rw [this]; exact hsh)
    rw [hχ1, mul_one] at hlin
    change Φ₀ (z - c_vec) + c_vec = _
    rw [hlin]; abel

/-- **B-Partner Wall-Clear 4-Axis Seam Diffeomorphism (`swMultiGlue06A_euc4_bSeamDiffeo`)**:
For ANY B-collar-entry arrival `z_arr` near `!₂[0, 57/200, 1, 0]` (`|z_arr 0| < 1/16`,
`|z_arr 1 - 57/200| < 1/16`, `1/2 < z_arr 2 < 9/8`, `|z_arr 3| < 1/16`, `1 < ‖euc4SndCLM z_arr‖`),
builds `Ψ_seam : SmoothEucDiffeo 4` supported strictly inside
`K_seam ⊆ {|z 0| < 3/16, |z 1| < 11/16, 1 < ‖snd z‖ < 2, |z 3| ≤ 1/2}` (hence 100% clear of BOTH
`modelPuncturedTorus4D` AND `v6StepDKbB Qv`!) mapping `z_arr ↦ !₂[0, 0, 9/8, 0]`. -/
theorem swMultiGlue06A_euc4_bSeamDiffeo
    (z_arr : Euc4) (hz0 : |z_arr 0| < 1 / 16) (hz1 : |z_arr 1 - 57 / 200| < 1 / 16)
    (hz2_lo : 1 / 2 < z_arr 2) (hz2_hi : z_arr 2 < 9 / 8) (hz3 : |z_arr 3| < 1 / 16)
    (hnorm : 1 < ‖euc4SndCLM z_arr‖) :
    ∃ (B_seam K_seam : Set Euc4) (Ψ_seam : SmoothEucDiffeo 4),
      IsOpen B_seam ∧ IsCompact K_seam ∧ B_seam ⊆ K_seam ∧
      K_seam ⊆ {z : Euc4 | |z 0| < 3 / 16 ∧ |z 1| < 11 / 16 ∧
        ‖euc4SndCLM z‖ < 2 ∧ 1 < ‖euc4SndCLM z‖ ∧ |z 3| ≤ 1 / 2} ∧
      (∀ z : Euc4, z ∉ B_seam → Ψ_seam.toEquiv z = z) ∧
      Ψ_seam.toEquiv z_arr = WithLp.toLp 2 ![0, 0, 9 / 8, 0] := by
  have hη : 0 < (z_arr 2) ^ 2 + (z_arr 3) ^ 2 - 1 := by
    have hsq := swMultiGlue06A_euc4Snd_norm_sq z_arr
    nlinarith [norm_nonneg (euc4SndCLM z_arr)]
  let δ_a : ℝ := min (1 / 32) (((z_arr 2) ^ 2 + (z_arr 3) ^ 2 - 1) / 8)
  have hδa0 : 0 < δ_a := lt_min (by norm_num) (div_pos hη (by norm_num))
  have hδa32 : δ_a ≤ 1 / 32 := min_le_left _ _
  have hδa_η : δ_a ≤ ((z_arr 2) ^ 2 + (z_arr 3) ^ 2 - 1) / 8 := min_le_right _ _
  let cA : Fin 4 → ℝ := ![0, 57 / 200, (z_arr 2 - δ_a / 2 + 19 / 16) / 2, z_arr 3]
  let rA_out : Fin 4 → ℝ := ![1 / 8, 1 / 8, (19 / 16 - (z_arr 2 - δ_a / 2)) / 2, δ_a / 2]
  let rA_in : Fin 4 → ℝ := ![1 / 16, 1 / 16, (19 / 16 - z_arr 2) / 2, δ_a / 4]
  have hrA0 : ∀ k, 0 < rA_in k := fun k => by fin_cases k <;> simp [rA_in] <;> linarith
  have hrAlt : ∀ k, rA_in k < rA_out k := fun k => by fin_cases k <;> simp [rA_in, rA_out] <;> linarith
  obtain ⟨Φ_A, hA_fix, hA_move⟩ := swMultiGlue06A_oneAxis_boxShift4D 2 cA rA_in rA_out hrA0 hrAlt (9 / 8 - z_arr 2)
  let cB : Fin 4 → ℝ := ![0, 1 / 8, 9 / 8, 0]
  let rB_out : Fin 4 → ℝ := ![1 / 8, 5 / 16, 1 / 16, 1 / 8]
  let rB_in : Fin 4 → ℝ := ![1 / 16, 1 / 4, 1 / 32, 1 / 16]
  have hrB0 : ∀ k, 0 < rB_in k := fun k => by fin_cases k <;> norm_num [rB_in]
  have hrBlt : ∀ k, rB_in k < rB_out k := fun k => by fin_cases k <;> norm_num [rB_in, rB_out]
  obtain ⟨Φ_B0, hB0_fix, hB0_move⟩ := swMultiGlue06A_oneAxis_boxShift4D 0 cB rB_in rB_out hrB0 hrBlt (-(z_arr 0))
  obtain ⟨Φ_B1, hB1_fix, hB1_move⟩ := swMultiGlue06A_oneAxis_boxShift4D 1 cB rB_in rB_out hrB0 hrBlt (-(z_arr 1))
  obtain ⟨Φ_B3, hB3_fix, hB3_move⟩ := swMultiGlue06A_oneAxis_boxShift4D 3 cB rB_in rB_out hrB0 hrBlt (-(z_arr 3))
  let B_A : Set Euc4 := {z | ∀ k : Fin 4, |z k - cA k| < rA_out k}
  let K_A : Set Euc4 := {z | ∀ k : Fin 4, |z k - cA k| ≤ rA_out k}
  let B_B : Set Euc4 := {z | ∀ k : Fin 4, |z k - cB k| < rB_out k}
  let K_B : Set Euc4 := {z | ∀ k : Fin 4, |z k - cB k| ≤ rB_out k}
  have hOpenBox : ∀ (c r' : Fin 4 → ℝ), IsOpen {z : Euc4 | ∀ k : Fin 4, |z k - c k| < r' k} := fun c r' => by
    have hEq : {z : Euc4 | ∀ k : Fin 4, |z k - c k| < r' k} = ⋂ k : Fin 4, {z : Euc4 | |z k - c k| < r' k} := by
      ext z; simp
    rw [hEq]
    exact isOpen_iInter_of_finite fun k =>
      isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.sub continuous_const).abs continuous_const
  have hCptBox : ∀ (c r' : Fin 4 → ℝ), IsCompact {z : Euc4 | ∀ k : Fin 4, |z k - c k| ≤ r' k} := fun c r' => by
    have hEq : {z : Euc4 | ∀ k : Fin 4, |z k - c k| ≤ r' k} =
        (EuclideanSpace.equiv (Fin 4) ℝ).symm '' Set.pi Set.univ (fun k => Set.Icc (c k - r' k) (c k + r' k)) := by
      ext z; constructor
      · intro hz; refine ⟨fun k => z k, fun k _ => ?_, by ext k; rfl⟩
        have := abs_le.mp (hz k); exact ⟨by linarith, by linarith⟩
      · rintro ⟨v, hv, rfl⟩ k; have := hv k (Set.mem_univ k)
        change |v k - c k| ≤ r' k; exact abs_le.mpr ⟨by linarith [this.1], by linarith [this.2]⟩
    rw [hEq]
    exact (isCompact_univ_pi fun _ => isCompact_Icc).image (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous
  let Ψ_seam : SmoothEucDiffeo 4 :=
    { toEquiv := Φ_A.toEquiv.trans (Φ_B0.toEquiv.trans (Φ_B1.toEquiv.trans Φ_B3.toEquiv))
      contDiff_toFun := Φ_B3.contDiff_toFun.comp (Φ_B1.contDiff_toFun.comp (Φ_B0.contDiff_toFun.comp Φ_A.contDiff_toFun))
      contDiff_invFun := Φ_A.contDiff_invFun.comp (Φ_B0.contDiff_invFun.comp (Φ_B1.contDiff_invFun.comp Φ_B3.contDiff_invFun)) }
  refine ⟨B_A ∪ B_B, K_A ∪ K_B, Ψ_seam, (hOpenBox _ _).union (hOpenBox _ _),
    (hCptBox _ _).union (hCptBox _ _),
    Set.union_subset_union (fun z hz k => (hz k).le) (fun z hz k => (hz k).le), ?_, ?_, ?_⟩
  · rintro z (hzA | hzB)
    · have h0 : |z 0| ≤ 1 / 8 := by simpa [cA, rA_out] using hzA 0
      have h1 : |z 1 - 57 / 200| ≤ 1 / 8 := by simpa [cA, rA_out] using hzA 1
      have h1' : |z 1| < 11 / 16 := abs_lt.mpr ⟨by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h1).2]⟩
      have h2 := abs_le.mp (hzA 2); dsimp [cA, rA_out] at h2
      have h3 := abs_le.mp (hzA 3); dsimp [cA, rA_out] at h3
      have h2_lo : z_arr 2 - δ_a / 2 ≤ z 2 := by linarith
      have h2_hi : z 2 ≤ 19 / 16 := by linarith
      have h3_abs : |z 3| < 1 / 8 := by
        have := abs_sub_abs_le_abs_sub (z 3) (z_arr 3); linarith [abs_le.mpr h3]
      have hsq := swMultiGlue06A_euc4Snd_norm_sq z
      have hgt1 : 1 < (z 2) ^ 2 + (z 3) ^ 2 := by
        have h2sq : (z_arr 2) ^ 2 - (9 / 8) * δ_a ≤ (z 2) ^ 2 := by nlinarith
        have h3diff : |(z 3) ^ 2 - (z_arr 3) ^ 2| ≤ δ_a / 2 := by
          have hfac : (z 3) ^ 2 - (z_arr 3) ^ 2 = (z 3 - z_arr 3) * (z 3 + z_arr 3) := by ring
          rw [hfac, abs_mul]
          have hsum : |z 3 + z_arr 3| ≤ 1 := by linarith [abs_add_le (z 3) (z_arr 3)]
          have hsub : |z 3 - z_arr 3| ≤ δ_a / 2 := abs_le.mpr h3
          nlinarith [abs_nonneg (z 3 - z_arr 3), abs_nonneg (z 3 + z_arr 3)]
        linarith [(abs_le.mp h3diff).1]
      refine ⟨by linarith, h1', ?_, ?_, by linarith⟩
      · have : (z 3) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 3)]
        nlinarith [norm_nonneg (euc4SndCLM z)]
      · nlinarith [norm_nonneg (euc4SndCLM z)]
    · have h0 : |z 0| ≤ 1 / 8 := by simpa [cB, rB_out] using hzB 0
      have h1 : |z 1 - 1 / 8| ≤ 5 / 16 := by simpa [cB, rB_out] using hzB 1
      have h1' : |z 1| < 11 / 16 := abs_lt.mpr ⟨by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h1).2]⟩
      have h2 := abs_le.mp (hzB 2); dsimp [cB, rB_out] at h2
      have h3 : |z 3| ≤ 1 / 8 := by simpa [cB, rB_out] using hzB 3
      have hsq := swMultiGlue06A_euc4Snd_norm_sq z
      refine ⟨by linarith, h1', ?_, ?_, by linarith⟩
      · have : (z 3) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 3)]
        nlinarith [norm_nonneg (euc4SndCLM z)]
      · nlinarith [norm_nonneg (euc4SndCLM z), sq_nonneg (z 3)]
  · intro z hz
    have hnotA : ∃ k : Fin 4, rA_out k ≤ |z k - cA k| := by
      by_contra hall; push Not at hall; exact hz (Or.inl hall)
    have hnotB : ∃ k : Fin 4, rB_out k ≤ |z k - cB k| := by
      by_contra hall; push Not at hall; exact hz (Or.inr hall)
    change Φ_B3.toEquiv (Φ_B1.toEquiv (Φ_B0.toEquiv (Φ_A.toEquiv z))) = z
    rw [hA_fix z hnotA, hB0_fix z hnotB, hB1_fix z hnotB, hB3_fix z hnotB]
  · have hz1_B : |z_arr 1 - 1 / 8| ≤ 1 / 4 :=
      abs_le.mpr ⟨by linarith [(abs_lt.mp hz1).1], by linarith [(abs_lt.mp hz1).2]⟩
    have hstepA : Φ_A.toEquiv z_arr = WithLp.toLp 2 ![z_arr 0, z_arr 1, 9 / 8, z_arr 3] := by
      rw [hA_move z_arr (fun k => by
        fin_cases k
        · simpa [cA, rA_in] using hz0.le
        · simpa [cA, rA_in] using hz1.le
        · dsimp [cA, rA_in]; rw [abs_le]; constructor <;> linarith
        · dsimp [cA, rA_in]; rw [sub_self, abs_zero]; positivity) (by
        dsimp [cA, rA_in]; rw [abs_le]; constructor <;> linarith)]
      ext k; fin_cases k <;> simp [EuclideanSpace.single]
    have hstep0 : Φ_B0.toEquiv (WithLp.toLp 2 ![z_arr 0, z_arr 1, 9 / 8, z_arr 3]) =
        WithLp.toLp 2 ![0, z_arr 1, 9 / 8, z_arr 3] := by
      rw [hB0_move _ (fun k => by
        fin_cases k
        · simpa [cB, rB_in] using hz0.le
        · simpa [cB, rB_in] using hz1_B
        · norm_num [cB, rB_in]
        · simpa [cB, rB_in] using hz3.le) (by norm_num [cB, rB_in])]
      ext k; fin_cases k <;> simp [EuclideanSpace.single]
    have hstep1 : Φ_B1.toEquiv (WithLp.toLp 2 ![0, z_arr 1, 9 / 8, z_arr 3]) =
        WithLp.toLp 2 ![0, 0, 9 / 8, z_arr 3] := by
      rw [hB1_move _ (fun k => by
        fin_cases k
        · norm_num [cB, rB_in]
        · simpa [cB, rB_in] using hz1_B
        · norm_num [cB, rB_in]
        · simpa [cB, rB_in] using hz3.le) (by norm_num [cB, rB_in])]
      ext k; fin_cases k <;> simp [EuclideanSpace.single]
    have hstep3 : Φ_B3.toEquiv (WithLp.toLp 2 ![0, 0, 9 / 8, z_arr 3]) =
        WithLp.toLp 2 ![0, 0, 9 / 8, 0] := by
      rw [hB3_move _ (fun k => by
        fin_cases k
        · norm_num [cB, rB_in]
        · norm_num [cB, rB_in]
        · norm_num [cB, rB_in]
        · simpa [cB, rB_in] using hz3.le) (by norm_num [cB, rB_in])]
      ext k; fin_cases k <;> simp [EuclideanSpace.single]
    change Φ_B3.toEquiv (Φ_B1.toEquiv (Φ_B0.toEquiv (Φ_A.toEquiv z_arr))) = _
    rw [hstepA, hstep0, hstep1, hstep3]

private lemma swMultiGlue06A_isOpen_image_of_bijective_fderiv
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {f : Euc4 → M} {U V : Set Euc4} (hU : IsOpen U) (hV : IsOpen V) (hVU : V ⊆ U)
    (hf_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ f U)
    (hf_bij : ∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (f z) ∘ f) z)) :
    IsOpen (f '' V) := by
  rw [isOpen_iff_mem_nhds]
  rintro m ⟨z₀, hz₀V, rfl⟩
  have hz₀U : z₀ ∈ U := hVU hz₀V
  let c := chartAt Euc4 (f z₀)
  have hcd : ContDiffAt ℝ ∞ (c ∘ f) z₀ :=
    contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (c.open_source.mem_nhds (mem_chart_source Euc4 _))).comp z₀
        (hf_cd.contMDiffAt (hU.mem_nhds hz₀U)))
  let L : Euc4 ≃L[ℝ] Euc4 :=
    (LinearEquiv.ofBijective (fderiv ℝ (c ∘ f) z₀).toLinearMap (hf_bij z₀ hz₀U)).toContinuousLinearEquiv
  have hstrict : HasStrictFDerivAt (c ∘ f) (L : Euc4 →L[ℝ] Euc4) z₀ := by
    have hL : (L : Euc4 →L[ℝ] Euc4) = fderiv ℝ (c ∘ f) z₀ := by ext v; rfl
    rw [hL]; exact hcd.hasStrictFDerivAt_fderiv (by simp)
  let ph := hstrict.toOpenPartialHomeomorph (c ∘ f)
  let W₀ : Set Euc4 := (U ∩ f ⁻¹' c.source) ∩ (V ∩ ph.source)
  have hW₀_open : IsOpen W₀ :=
    (hf_cd.continuousOn.isOpen_inter_preimage hU c.open_source).inter (hV.inter ph.open_source)
  have hz₀W : z₀ ∈ W₀ := ⟨⟨hz₀U, mem_chart_source Euc4 _⟩, ⟨hz₀V, hstrict.mem_toOpenPartialHomeomorph_source⟩⟩
  let T : Set Euc4 := ph.target ∩ ph.symm ⁻¹' W₀
  have hT_open : IsOpen T := ph.continuousOn_symm.isOpen_inter_preimage ph.open_target hW₀_open
  have hT_mem : c (f z₀) ∈ T :=
    ⟨ph.map_source hstrict.mem_toOpenPartialHomeomorph_source, by
      show ph.symm (ph z₀) ∈ W₀; rw [ph.left_inv hstrict.mem_toOpenPartialHomeomorph_source]; exact hz₀W⟩
  let N : Set M := c.source ∩ c ⁻¹' T
  have hN_open : IsOpen N := c.continuousOn.isOpen_inter_preimage c.open_source hT_open
  refine Filter.mem_of_superset (hN_open.mem_nhds ⟨mem_chart_source Euc4 _, hT_mem⟩) fun x hx => ?_
  have hwW : ph.symm (c x) ∈ W₀ := hx.2.2
  have hcf : c (f (ph.symm (c x))) = c x := ph.right_inv hx.2.1
  exact ⟨ph.symm (c x), hwW.2.1, c.injOn hwW.1.2 hx.1 hcf⟩

end BSeamEuc4

/-! ## Section 2: Single & Simultaneous Regular B-Partner Docks with Formula, Wall-Clear & Seam -/

section RegularBPartnerDocksAndSeams

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

private lemma swMultiGlue06A_contDiff_dockBModel (t_p : ℝ) :
    ContDiff ℝ ∞ (swV3BGlue06TorusDockBModel t_p) := by
  have hcoord (i : Fin 4) : ContDiff ℝ ∞ (fun z : Euc4 => z i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hrot : ∀ (α : Euc4 → ℝ) (u₀ : Euc 2), ContDiff ℝ ∞ α →
      ContDiff ℝ ∞ (fun z : Euc4 => rotAngle2D (α z) u₀) := fun α u₀ hα => by
    have hEq : (fun z : Euc4 => rotAngle2D (α z) u₀) = fun z =>
        (EuclideanSpace.equiv (Fin 2) ℝ).symm
          ![Real.cos (α z) * u₀ 0 - Real.sin (α z) * u₀ 1,
            Real.sin (α z) * u₀ 0 + Real.cos (α z) * u₀ 1] := by
      funext z; ext i; fin_cases i <;> rfl
    rw [hEq]
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.contDiff.comp
      (contDiff_pi.mpr fun i => by
        fin_cases i
        · exact ((Real.contDiff_cos.comp hα).mul contDiff_const).sub
            ((Real.contDiff_sin.comp hα).mul contDiff_const)
        · exact ((Real.contDiff_sin.comp hα).mul contDiff_const).add
            ((Real.contDiff_cos.comp hα).mul contDiff_const))
  have hth := hrot (fun z => swV3BGlue06ThetaAng (z 1)) torusAntiE0
    (contDiff_const.add (contDiff_const.mul (hcoord 1)))
  have hph := hrot (fun z => t_p + z 0) torusBaseE0 (contDiff_const.add (hcoord 0))
  have hv : ContDiff ℝ ∞ (fun z : Euc4 => (WithLp.toLp 2 ![-(z 2), z 3] : Euc 2)) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.contDiff.comp
      (contDiff_pi.mpr fun i => by fin_cases i; exact (hcoord 2).neg; exact hcoord 3)
  unfold swV3BGlue06TorusDockBModel torusThickMap
  exact euc2ProdToEuc4CLM.contDiff.comp
    (((contDiff_const.add (contDiff_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hv))).smul hth).prodMk
     ((contDiff_const.add (contDiff_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hv))).smul hph))

private lemma swMultiGlue06A_wedgeB_sub_model {t_p lam : ℝ}
    (htp_lo : -(5 / 4 : ℝ) ≤ t_p) (htp_hi : t_p ≤ -(3 / 4 : ℝ)) (hlam1 : lam ≤ 1) :
    swV3BGlue06TorusDockBModel t_p ''
        {z : Euc4 | |z 0| ≤ lam / 4 ∧ |z 1| ≤ 3 / 4 ∧ ‖euc4SndCLM z‖ ≤ 1} ⊆
      modelPuncturedTorus4D := by
  rintro _ ⟨z, hz, rfl⟩
  let θ : BoundaryS1 := ⟨rotAngle2D (swV3BGlue06ThetaAng (z 1)) torusAntiE0, by
    rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusAntiE0]⟩
  let φ : BoundaryS1 := ⟨rotAngle2D (t_p + z 0) torusBaseE0, by
    rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusBaseE0]⟩
  let v : ClosedD2 := ⟨WithLp.toLp 2 ![-(z 2), z 3], by
    rw [mem_closedBall_zero_iff]
    have hsq : ‖(WithLp.toLp 2 ![-(z 2), z 3] : Euc 2)‖ ^ 2 = ‖euc4SndCLM z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, swMultiGlue06A_euc4Snd_norm_sq]
      simp [Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![-(z 2), z 3] : Euc 2), norm_nonneg (euc4SndCLM z), hz.2.2]⟩
  refine ⟨((θ, φ), v), ⟨?_, Set.mem_univ _⟩, rfl⟩
  have ht_hi : t_p + z 0 ≤ -(1 / 2 : ℝ) := by linarith [(abs_le.mp hz.1).2]
  have ht_lo : -(3 / 2 : ℝ) ≤ t_p + z 0 := by linarith [(abs_le.mp hz.1).1]
  have hsin_le : Real.sin (t_p + z 0) ≤ -Real.sin (1 / 2) := by
    rw [← Real.sin_neg]
    exact Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
      ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩ ht_hi
  have hsin_lb : (1 / 2 : ℝ) - (1 / 2 : ℝ) ^ 3 / 6 < Real.sin (1 / 2) := Real.sin_gt_sub_cube (by norm_num)
  have hsq := EuclideanSpace.norm_sq_eq ((φ : Euc 2) - torusBaseE0)
  rw [Fin.sum_univ_two] at hsq
  have h1 : ((φ : Euc 2) - torusBaseE0) 1 = Real.sin (t_p + z 0) := by simp [φ, rotAngle2D, torusBaseE0]
  rw [h1, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at hsq
  change (1 / 16 : ℝ) ≤ ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2
  nlinarith [sq_nonneg ‖(θ : Euc 2) - torusBaseE0‖, sq_nonneg (((φ : Euc 2) - torusBaseE0) 0)]

private lemma swMultiGlue06A_isCompact_wedgeB
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) {t_p lam : ℝ}
    (htp_lo : -(5 / 4 : ℝ) ≤ t_p) (htp_hi : t_p ≤ -(3 / 4 : ℝ)) (hlam1 : lam ≤ 1) :
    IsCompact (swV3BGlue07TorusWedgeB Qv hLift S1 k j t_p lam) := by
  let K0 : Set Euc4 := {z : Euc4 | |z 0| ≤ lam / 4 ∧ |z 1| ≤ 3 / 4 ∧ ‖euc4SndCLM z‖ ≤ 1}
  have hK0_cl : IsClosed K0 :=
    (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
      ((isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const).inter
        (isClosed_le euc4SndCLM.continuous.norm continuous_const))
  have hK0_cpt : IsCompact K0 := by
    refine (isCompact_closedBall (0 : Euc4) 2).of_isClosed_subset hK0_cl fun z hz => ?_
    rw [mem_closedBall_zero_iff]
    have hsq := swMultiGlue06A_euc4_norm_sq_split z
    have h0 : (z 0) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 0), hz.1]
    have h1 : (z 1) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 1), hz.2.1]
    have h2 : ‖euc4SndCLM z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (euc4SndCLM z), hz.2.2]
    nlinarith [norm_nonneg z]
  have hImg_cpt : IsCompact (swV3BGlue06TorusDockBModel t_p '' K0) :=
    hK0_cpt.image (swMultiGlue06A_contDiff_dockBModel t_p).continuous
  exact hImg_cpt.image_of_continuousOn
    (((S1.t k).htor_cd j).continuousOn.mono
      ((swMultiGlue06A_wedgeB_sub_model htp_lo htp_hi hlam1).trans ((S1.t k).htor_dom j)))

/-- **Single B-Partner Regular Dock + Wall-Clearance + Explicit Formula + Open Entry & Seam**:
Exact B-partner twin of `SwAlphaBody_10.swAlphaBody10_parA_regularDock_entryNhds_and_seam`. -/
theorem swMultiGlue06A_parB_regularDock_entryNhds_and_seam
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g)
    (l : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ} {hα : |α| ≤ 1 / 16} {hρ : 0 < ρ} {hρ' : ρ ≤ 1 / 32}
    {hA hB} (hk : S1.kind k j = .parallelTorus l sgn α ρ hα hρ hρ' hA hB)
    {t_p lam : ℝ} (htp_lo : -(5 / 4 : ℝ) ≤ t_p) (htp_hi : t_p ≤ -(3 / 4 : ℝ))
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    {W_open : Set M} (hW_open : IsOpen W_open)
    (hW_sub : swV3BGlue07TorusWedgeB Qv hLift S1 k j t_p lam ⊆ W_open) :
    let φ_p : BoundaryS1 := ⟨rotAngle2D t_p torusBaseE0,
      mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
    let att_p : attachingRegion := ⟨(⟨φ_p.1, Metric.sphere_subset_closedBall φ_p.2⟩,
      ⟨0, mem_closedBall_self zero_le_one⟩), φ_p.2⟩
    let U_sub : Set Euc4 := {z : Euc4 | |z 0| < 3 / 16 ∧ |z 1| < 11 / 16 ∧ ‖euc4SndCLM z‖ < 2}
    ∃ (c_tot : ℝ) (Φ_sub : Euc4 → M) (U_entry : Set M),
      0 < c_tot ∧ c_tot ≤ 1 / 16 ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_sub U_sub ∧
      (∀ z ∈ U_sub, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_sub z) ∘ Φ_sub) z)) ∧
      Set.InjOn Φ_sub U_sub ∧
      Φ_sub '' U_sub ⊆ W_open ∧
      (∀ z ∈ U_sub, Φ_sub z ∈ (S1.t k).torusMap j '' modelPuncturedTorus4D ↔ ‖euc4SndCLM z‖ ≤ 1) ∧
      (∀ z ∈ U_sub, ((3 / 8 ≤ |z 1| ∧ |z 1| ≤ 5 / 8) ∨ (1 < ‖euc4SndCLM z‖ ∧ |z 3| ≤ 1 / 2)) →
        Φ_sub z ∉ v6StepDKbB Qv) ∧
      (∀ (s₁ s₂ r_v : ℝ) (u : Euc 2), 3 / 4 ≤ r_v → ‖u‖ = 1 →
        Φ_sub (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u)) =
          (S1.t k).torusMap j (torusThickMap
            (rotAngle2D (swV3BGlue06ThetaAng s₂) torusAntiE0)
            (rotAngle2D (lam * s₁) φ_p.1)
            ((1 + c_tot * (r_v - 1)) • tgReflX2D false u))) ∧
      IsOpen U_entry ∧ U_entry ⊆ Φ_sub '' U_sub ∧
      (S1.t k).torusMap j (torusBasisBMap att_p) ∈ U_entry ∧
      (∀ m_arr ∈ U_entry, m_arr ∉ (S1.t k).torusMap j '' modelPuncturedTorus4D →
        ∃ (S_seam : Set M) (Φ_seam : SmoothDiffeo4D M),
          IsCompact S_seam ∧ S_seam ⊆ Φ_sub '' U_sub ∧
          Disjoint S_seam ((S1.t k).torusMap j '' modelPuncturedTorus4D) ∧
          Disjoint S_seam (v6StepDKbB Qv) ∧
          (∀ m : M, m ∉ S_seam → Φ_seam m = m) ∧
          MapsTo Φ_seam S_seam S_seam ∧
          Φ_seam m_arr = Φ_sub (WithLp.toLp 2 ![0, 0, 9 / 8, 0])) := by
  intro φ_p att_p U_sub
  obtain ⟨c_sq, ρ_sq, hcsq0, hcsq16, hρ_lin, hρ_le1, hUbox_open, _, _,
      hΦ_cd, hΦ_bij, hΦ_inj, hMod_iff, hWall_clear⟩ :=
    swV3BGlue06_torusDockB_chart_and_wallClear Qv hLift hCorner_pw S1 hKind hExt k j l sgn hk htp_lo htp_hi
  let U_box : Set Euc4 := {z : Euc4 | |z 0| < 1 / 4 ∧ |z 1| < 3 / 4 ∧ ‖euc4SndCLM z‖ < 2}
  let Ψ_sq : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (euc4FstCLM z, ρ_sq.toEquiv (euc4SndCLM z))
  let Φ_sq : Euc4 → M := (S1.t k).torusMap j ∘ (swV3BGlue06TorusDockBModel t_p ∘ Ψ_sq)
  let K_w : Set Euc4 := {z : Euc4 | |z 0| ≤ lam * (3 / 16) ∧ |z 1| ≤ 11 / 16 ∧ ‖euc4SndCLM z‖ ≤ 1}
  have hKw_cl : IsClosed K_w :=
    (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
      ((isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const).inter
        (isClosed_le euc4SndCLM.continuous.norm continuous_const))
  have hKw_cpt : IsCompact K_w := by
    refine (isCompact_closedBall (0 : Euc4) 2).of_isClosed_subset hKw_cl fun z hz => ?_
    rw [mem_closedBall_zero_iff]
    have hsq := swMultiGlue06A_euc4_norm_sq_split z
    have h0 : (z 0) ^ 2 ≤ (3 / 16 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 0), hz.1]
    have h1 : (z 1) ^ 2 ≤ (11 / 16 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 1), hz.2.1]
    have h2 : ‖euc4SndCLM z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (euc4SndCLM z), hz.2.2]
    nlinarith [norm_nonneg z]
  let U_preW : Set Euc4 := U_box ∩ Φ_sq ⁻¹' W_open
  have hUpreW_open : IsOpen U_preW := hΦ_cd.continuousOn.isOpen_inter_preimage hUbox_open hW_open
  have hKw_sub : K_w ⊆ U_preW := fun z hz => by
    refine ⟨⟨by nlinarith [hz.1], by linarith [hz.2.1], by linarith [hz.2.2]⟩, ?_⟩
    apply hW_sub
    refine ⟨swV3BGlue06TorusDockBModel t_p (Ψ_sq z), ⟨Ψ_sq z, ⟨?_, ?_, ?_⟩, rfl⟩, rfl⟩
    · change |z 0| ≤ lam / 4; nlinarith [hz.1]
    · change |z 1| ≤ 3 / 4; linarith [hz.2.1]
    · have hs : euc4SndCLM (Ψ_sq z) = ρ_sq.toEquiv (euc4SndCLM z) := by ext i; fin_cases i <;> rfl
      rw [hs]; exact (hρ_le1 _).mpr hz.2.2
  obtain ⟨δ_w, hδw0, hδw_sub⟩ := hKw_cpt.exists_thickening_subset_open hUpreW_open hKw_sub
  let c_ex : ℝ := min (δ_w / 2) (1 / 2)
  have hcex0 : 0 < c_ex := lt_min (half_pos hδw0) (by norm_num)
  have hcex_lt1 : c_ex < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hcex_lt_δ : c_ex < δ_w := (min_le_left _ _).trans_lt (half_lt_self hδw0)
  obtain ⟨ρ_ex, _, _, hρex_lin, hρex_le1, _⟩ := swAlphaBody07_radialSqueeze2D hcex0 hcex_lt1
  have hUsub_open : IsOpen U_sub :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  let Ψ_ex : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 (WithLp.toLp 2 ![lam * z 0, z 1], ρ_ex.toEquiv (euc4SndCLM z))
  let Ψ_ex_inv : Euc4 → Euc4 := fun w =>
    euc2ProdToEuc4 (WithLp.toLp 2 ![lam⁻¹ * w 0, w 1], ρ_ex.toEquiv.symm (euc4SndCLM w))
  let Φ_sub : Euc4 → M := Φ_sq ∘ Ψ_ex
  have hcoord (i : Fin 4) : ContDiff ℝ ∞ (fun z : Euc4 => z i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hΨex_cd : ContDiff ℝ ∞ Ψ_ex :=
    euc2ProdToEuc4CLM.contDiff.comp
      (((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.contDiff.comp
          (contDiff_pi.mpr fun i => by fin_cases i; exact contDiff_const.mul (hcoord 0); exact hcoord 1)).prodMk
        (ρ_ex.contDiff_toFun.comp euc4SndCLM.contDiff))
  have hΨex_inv_cd : ContDiff ℝ ∞ Ψ_ex_inv :=
    euc2ProdToEuc4CLM.contDiff.comp
      (((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.contDiff.comp
          (contDiff_pi.mpr fun i => by fin_cases i; exact contDiff_const.mul (hcoord 0); exact hcoord 1)).prodMk
        (ρ_ex.contDiff_invFun.comp euc4SndCLM.contDiff))
  have hΨex_left (z : Euc4) : Ψ_ex_inv (Ψ_ex z) = z := by
    have hs : euc4SndCLM (Ψ_ex z) = ρ_ex.toEquiv (euc4SndCLM z) := by ext i; fin_cases i <;> rfl
    have h0 : (Ψ_ex z) 0 = lam * z 0 := rfl
    have h1 : (Ψ_ex z) 1 = z 1 := rfl
    ext k; fin_cases k
    · change lam⁻¹ * (lam * z 0) = z 0; field_simp [hlam0.ne']
    · exact h1
    · change (ρ_ex.toEquiv.symm (euc4SndCLM (Ψ_ex z))) 0 = z 2; rw [hs, ρ_ex.toEquiv.symm_apply_apply]; rfl
    · change (ρ_ex.toEquiv.symm (euc4SndCLM (Ψ_ex z))) 1 = z 3; rw [hs, ρ_ex.toEquiv.symm_apply_apply]; rfl
  have hΨex_bij (z : Euc4) : Function.Bijective (fderiv ℝ Ψ_ex z) := by
    have hcomp : fderiv ℝ Ψ_ex_inv (Ψ_ex z) ∘L fderiv ℝ Ψ_ex z = ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp z (hΨex_inv_cd.differentiable (by simp) _) (hΨex_cd.differentiable (by simp) z),
        show Ψ_ex_inv ∘ Ψ_ex = id from funext hΨex_left, fderiv_id]
    have hinj : Function.Injective (fderiv ℝ Ψ_ex z) :=
      Function.LeftInverse.injective fun v => by
        have := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v) hcomp; simpa using this
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  have hΨex_maps : MapsTo Ψ_ex U_sub U_preW := fun z hz => by
    have h0 : |lam * z 0| ≤ lam * (3 / 16) := by
      rw [abs_mul, abs_of_pos hlam0]; nlinarith [hz.1]
    have h1 : |z 1| ≤ 11 / 16 := hz.2.1.le
    by_cases hv1 : ‖euc4SndCLM z‖ ≤ 1
    · apply hKw_sub
      refine ⟨h0, h1, ?_⟩
      have hs : euc4SndCLM (Ψ_ex z) = ρ_ex.toEquiv (euc4SndCLM z) := by ext i; fin_cases i <;> rfl
      rw [hs]; exact (hρex_le1 _).mpr hv1
    · push Not at hv1
      have hpos : 0 < ‖euc4SndCLM z‖ := by linarith
      let u : Euc 2 := ‖euc4SndCLM z‖⁻¹ • euc4SndCLM z
      have hu1 : ‖u‖ = 1 := by
        dsimp only [u]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
      have hv_eq : euc4SndCLM z = ‖euc4SndCLM z‖ • u := by
        dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
      have hρv : ρ_ex.toEquiv (euc4SndCLM z) = (1 + c_ex * (‖euc4SndCLM z‖ - 1)) • u := by
        conv_lhs => rw [hv_eq]
        exact hρex_lin ‖euc4SndCLM z‖ u (by linarith) hu1
      let w : Euc4 := euc2ProdToEuc4 (WithLp.toLp 2 ![lam * z 0, z 1], u)
      have hwK : w ∈ K_w := ⟨h0, h1, by
        have hs : euc4SndCLM w = u := by ext i; fin_cases i <;> rfl
        rw [hs, hu1]⟩
      apply hδw_sub
      refine Metric.mem_thickening_iff.mpr ⟨w, hwK, ?_⟩
      rw [dist_eq_norm]
      have hsub : Ψ_ex z - w = euc2ProdToEuc4 (0, (c_ex * (‖euc4SndCLM z‖ - 1)) • u) := by
        ext k; fin_cases k
        · change lam * z 0 - lam * z 0 = 0; ring
        · change z 1 - z 1 = 0; ring
        · change (ρ_ex.toEquiv (euc4SndCLM z)) 0 - u 0 = (c_ex * (‖euc4SndCLM z‖ - 1)) * u 0
          rw [hρv]; change (1 + c_ex * (‖euc4SndCLM z‖ - 1)) * u 0 - u 0 = _; ring
        · change (ρ_ex.toEquiv (euc4SndCLM z)) 1 - u 1 = (c_ex * (‖euc4SndCLM z‖ - 1)) * u 1
          rw [hρv]; change (1 + c_ex * (‖euc4SndCLM z‖ - 1)) * u 1 - u 1 = _; ring
      have hsq : ‖Ψ_ex z - w‖ ^ 2 = (c_ex * (‖euc4SndCLM z‖ - 1)) ^ 2 := by
        rw [hsub, swMultiGlue06A_euc4_norm_sq_split]
        have h0' : (euc2ProdToEuc4 (0, (c_ex * (‖euc4SndCLM z‖ - 1)) • u)) 0 = 0 := rfl
        have h1' : (euc2ProdToEuc4 (0, (c_ex * (‖euc4SndCLM z‖ - 1)) • u)) 1 = 0 := rfl
        have hs : euc4SndCLM (euc2ProdToEuc4 (0, (c_ex * (‖euc4SndCLM z‖ - 1)) • u)) =
            (c_ex * (‖euc4SndCLM z‖ - 1)) • u := by ext i; fin_cases i <;> rfl
        rw [h0', h1', hs, norm_smul, Real.norm_of_nonneg (mul_nonneg hcex0.le (by linarith)), hu1, mul_one]; ring
      have hlt : c_ex * (‖euc4SndCLM z‖ - 1) < δ_w := by nlinarith [hz.2.2, hcex_lt_δ, hcex0]
      have hnn : 0 ≤ c_ex * (‖euc4SndCLM z‖ - 1) := mul_nonneg hcex0.le (by linarith)
      nlinarith [norm_nonneg (Ψ_ex z - w), hsq, hlt, hnn, hδw0]
  have hΦsub_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_sub U_sub :=
    hΦ_cd.comp hΨex_cd.contMDiff.contMDiffOn (fun z hz => (hΨex_maps hz).1)
  have hΦsub_bij (z : Euc4) (hz : z ∈ U_sub) :
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_sub z) ∘ Φ_sub) z) := by
    let e := chartAt Euc4 (Φ_sub z)
    have hD1 : DifferentiableAt ℝ (e ∘ Φ_sq) (Ψ_ex z) :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp (Ψ_ex z)
          (hΦ_cd.contMDiffAt (hUbox_open.mem_nhds (hΨex_maps hz).1)))).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ ((e ∘ Φ_sq) ∘ Ψ_ex) z)
    rw [fderiv_comp z hD1 (hΨex_cd.differentiable (by simp) z)]
    exact (hΦ_bij (Ψ_ex z) (hΨex_maps hz).1).comp (hΨex_bij z)
  have hΦsub_inj : Set.InjOn Φ_sub U_sub := fun z₁ hz₁ z₂ hz₂ hEq =>
    Function.LeftInverse.injective hΨex_left (hΦ_inj (hΨex_maps hz₁).1 (hΨex_maps hz₂).1 hEq)
  have hΦsub_mod (z : Euc4) (hz : z ∈ U_sub) :
      Φ_sub z ∈ (S1.t k).torusMap j '' modelPuncturedTorus4D ↔ ‖euc4SndCLM z‖ ≤ 1 := by
    change Φ_sq (Ψ_ex z) ∈ (S1.t k).torusMap j '' modelPuncturedTorus4D ↔ _
    rw [hMod_iff (Ψ_ex z) (hΨex_maps hz).1]
    have hs : euc4SndCLM (Ψ_ex z) = ρ_ex.toEquiv (euc4SndCLM z) := by ext i; fin_cases i <;> rfl
    rw [hs]; exact hρex_le1 (euc4SndCLM z)
  have hΦsub_wall (z : Euc4) (hz : z ∈ U_sub)
      (hcase : (3 / 8 ≤ |z 1| ∧ |z 1| ≤ 5 / 8) ∨ (1 < ‖euc4SndCLM z‖ ∧ |z 3| ≤ 1 / 2)) :
      Φ_sub z ∉ v6StepDKbB Qv := by
    apply hWall_clear (Ψ_ex z) (hΨex_maps hz).1
    rcases hcase with hfl | ⟨hgt1, hz3⟩
    · exact Or.inl hfl
    · right
      have hs : euc4SndCLM (Ψ_ex z) = ρ_ex.toEquiv (euc4SndCLM z) := by ext i; fin_cases i <;> rfl
      refine ⟨by rw [hs]; by_contra hle; exact (not_lt_of_ge ((hρex_le1 _).mp (not_lt.mp hle))) hgt1, ?_⟩
      have hpos : 0 < ‖euc4SndCLM z‖ := by linarith
      let u : Euc 2 := ‖euc4SndCLM z‖⁻¹ • euc4SndCLM z
      have hu1 : ‖u‖ = 1 := by
        dsimp only [u]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
      have hv_eq : euc4SndCLM z = ‖euc4SndCLM z‖ • u := by
        dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
      have hρv : ρ_ex.toEquiv (euc4SndCLM z) = (1 + c_ex * (‖euc4SndCLM z‖ - 1)) • u := by
        conv_lhs => rw [hv_eq]
        exact hρex_lin ‖euc4SndCLM z‖ u (by linarith) hu1
      have h3_eq : (Ψ_ex z) 3 = ((1 + c_ex * (‖euc4SndCLM z‖ - 1)) / ‖euc4SndCLM z‖) * z 3 := by
        change (ρ_ex.toEquiv (euc4SndCLM z)) 1 = _; rw [hρv]
        change (1 + c_ex * (‖euc4SndCLM z‖ - 1)) * (‖euc4SndCLM z‖⁻¹ * z 3) = _
        field_simp [hpos.ne']
      have hfac_nn : 0 ≤ (1 + c_ex * (‖euc4SndCLM z‖ - 1)) / ‖euc4SndCLM z‖ :=
        div_nonneg (by nlinarith) hpos.le
      have hfac_le : (1 + c_ex * (‖euc4SndCLM z‖ - 1)) / ‖euc4SndCLM z‖ ≤ 1 := by
        rw [div_le_one hpos]; nlinarith
      rw [h3_eq, abs_mul, abs_of_nonneg hfac_nn]
      exact (mul_le_of_le_one_left (abs_nonneg (z 3)) hfac_le).trans hz3
  let c_tot : ℝ := c_sq * c_ex
  have hEval (s₁ s₂ r_v : ℝ) (u : Euc 2) (hr : 3 / 4 ≤ r_v) (hu1 : ‖u‖ = 1) :
      Φ_sub (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u)) =
        (S1.t k).torusMap j (torusThickMap
          (rotAngle2D (swV3BGlue06ThetaAng s₂) torusAntiE0)
          (rotAngle2D (lam * s₁) φ_p.1)
          ((1 + c_tot * (r_v - 1)) • tgReflX2D false u)) := by
    let z0 : Euc4 := euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u)
    have h0 : z0 0 = s₁ := rfl; have h1 : z0 1 = s₂ := rfl
    have hs0 : euc4SndCLM z0 = r_v • u := by ext i; fin_cases i <;> rfl
    have hr1 : 3 / 4 ≤ 1 + c_ex * (r_v - 1) := by nlinarith [hcex0, hcex_lt1]
    have hΨ1 : Ψ_ex z0 = euc2ProdToEuc4 (WithLp.toLp 2 ![lam * s₁, s₂], (1 + c_ex * (r_v - 1)) • u) := by
      dsimp only [Ψ_ex]; rw [h0, h1, hs0, hρex_lin r_v u hr hu1]
    have hΨ2 : Ψ_sq (Ψ_ex z0) =
        euc2ProdToEuc4 (WithLp.toLp 2 ![lam * s₁, s₂], (1 + c_tot * (r_v - 1)) • u) := by
      rw [hΨ1]; dsimp only [Ψ_sq]
      have hf : euc4FstCLM (euc2ProdToEuc4 (WithLp.toLp 2 ![lam * s₁, s₂], (1 + c_ex * (r_v - 1)) • u)) =
          WithLp.toLp 2 ![lam * s₁, s₂] := by ext i; fin_cases i <;> rfl
      have hs : euc4SndCLM (euc2ProdToEuc4 (WithLp.toLp 2 ![lam * s₁, s₂], (1 + c_ex * (r_v - 1)) • u)) =
          (1 + c_ex * (r_v - 1)) • u := by ext i; fin_cases i <;> rfl
      rw [hf, hs, hρ_lin (1 + c_ex * (r_v - 1)) u hr1 hu1]
      rw [show (1 + c_sq * (1 + c_ex * (r_v - 1) - 1)) = 1 + c_tot * (r_v - 1) by dsimp only [c_tot]; ring]
    change (S1.t k).torusMap j (swV3BGlue06TorusDockBModel t_p (Ψ_sq (Ψ_ex z0))) = _
    rw [hΨ2]; congr 1; unfold swV3BGlue06TorusDockBModel
    have hph : rotAngle2D (t_p + lam * s₁) torusBaseE0 = rotAngle2D (lam * s₁) φ_p.1 := by
      dsimp only [φ_p]; rw [swMultiGlue06A_rotAngle2D_add, add_comm]
    have hv : (WithLp.toLp 2 ![-(euc2ProdToEuc4 (WithLp.toLp 2 ![lam * s₁, s₂], (1 + c_tot * (r_v - 1)) • u) 2),
        euc2ProdToEuc4 (WithLp.toLp 2 ![lam * s₁, s₂], (1 + c_tot * (r_v - 1)) • u) 3] : Euc 2) =
        (1 + c_tot * (r_v - 1)) • tgReflX2D false u := by
      ext i; fin_cases i
      · change -((1 + c_tot * (r_v - 1)) * u 0) = (1 + c_tot * (r_v - 1)) * (-u 0); ring
      · rfl
    change torusThickMap (rotAngle2D (swV3BGlue06ThetaAng s₂) torusAntiE0)
      (rotAngle2D (t_p + lam * s₁) torusBaseE0) _ = _
    rw [hph, hv]
  let V_ent : Set Euc4 :=
    {z : Euc4 | |z 0| < 1 / 16 ∧ |z 1 - 57 / 200| < 1 / 16 ∧ 1 / 2 < z 2 ∧ z 2 < 9 / 8 ∧ |z 3| < 1 / 16}
  have hVent_open : IsOpen V_ent :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
      ((isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.sub continuous_const).abs continuous_const).inter
        ((isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous).inter
          ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous continuous_const).inter
            (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.abs continuous_const))))
  have hVent_sub : V_ent ⊆ U_sub := fun z hz => by
    have h1 : |z 1| < 11 / 16 := abs_lt.mpr ⟨by linarith [(abs_lt.mp hz.2.1).1], by linarith [(abs_lt.mp hz.2.1).2]⟩
    refine ⟨hz.1.trans (by norm_num), h1, ?_⟩
    have hsq := swMultiGlue06A_euc4Snd_norm_sq z
    have h3s : (z 3) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 3), hz.2.2.2.2]
    nlinarith [norm_nonneg (euc4SndCLM z), hz.2.2.1, hz.2.2.2.1]
  let U_entry : Set M := Φ_sub '' V_ent
  have hUent_open : IsOpen U_entry :=
    swMultiGlue06A_isOpen_image_of_bijective_fderiv hUsub_open hVent_open hVent_sub hΦsub_cd hΦsub_bij
  refine ⟨c_tot, Φ_sub, U_entry, mul_pos hcsq0 hcex0, by dsimp [c_tot]; nlinarith,
    hΦsub_cd, hΦsub_bij, hΦsub_inj, by rintro _ ⟨z, hz, rfl⟩; exact (hΨex_maps hz).2,
    hΦsub_mod, hΦsub_wall, hEval, hUent_open, Set.image_mono hVent_sub, ?_, ?_⟩
  · refine ⟨WithLp.toLp 2 ![0, 57 / 200, 1, 0], ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ?_⟩
    have hrot0 : ∀ u : Euc 2, rotAngle2D 0 u = u := fun u => by ext i; fin_cases i <;> simp [rotAngle2D]
    have hth0 : swV3BGlue06ThetaAng (57 / 200) = 0 := by unfold swV3BGlue06ThetaAng; norm_num
    have hpt' : (WithLp.toLp 2 ![(0 : ℝ), 57 / 200, 1, 0] : Euc4) =
        euc2ProdToEuc4 (WithLp.toLp 2 ![0, 57 / 200], (1 : ℝ) • torusBaseE0) := by
      ext i; fin_cases i <;> simp [euc2ProdToEuc4, torusBaseE0]
    have href' : tgReflX2D false torusBaseE0 = torusAntiE0 := by
      ext i; fin_cases i <;> simp [tgReflX2D, torusAntiE0, torusBaseE0]
    rw [hpt', hEval 0 (57 / 200) 1 torusBaseE0 (by norm_num) norm_torusBaseE0,
      hth0, mul_zero, hrot0, hrot0, sub_self, mul_zero, add_zero, one_smul, href']
    unfold torusBasisBMap; simp [att_p, hrot0]
  · intro m_arr hm_ent hm_out
    rcases hm_ent with ⟨z_arr, hz_ent, rfl⟩
    have hnorm : 1 < ‖euc4SndCLM z_arr‖ := by
      by_contra hle; exact hm_out ((hΦsub_mod z_arr (hVent_sub hz_ent)).mpr (not_lt.mp hle))
    obtain ⟨B_seam, K_seam, Ψ_seam, hBs_open, hKs_cpt, hBK, hKs_sub, hΨ_fix, hΨ_hit⟩ :=
      swMultiGlue06A_euc4_bSeamDiffeo z_arr hz_ent.1 hz_ent.2.1 hz_ent.2.2.1 hz_ent.2.2.2.1 hz_ent.2.2.2.2 hnorm
    have hKs_U : K_seam ⊆ U_sub := fun z hz => ⟨(hKs_sub hz).1, (hKs_sub hz).2.1, (hKs_sub hz).2.2.1⟩
    obtain ⟨Φ_seam, hSeam_on, hSeam_out, hSeam_maps⟩ :=
      exists_smoothDiffeo4D_of_compact_supported hUsub_open hBs_open hKs_cpt hBK hKs_U
        hΦsub_cd hΦsub_bij hΦsub_inj Ψ_seam hΨ_fix
    refine ⟨Φ_sub '' K_seam, Φ_seam, hKs_cpt.image_of_continuousOn (hΦsub_cd.continuousOn.mono hKs_U),
      Set.image_mono hKs_U, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ hmod
      linarith [(hΦsub_mod z (hKs_U hz)).mp hmod, (hKs_sub hz).2.2.2.1]
    · rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ hkb
      exact hΦsub_wall z (hKs_U hz) (Or.inr ⟨(hKs_sub hz).2.2.2.1, (hKs_sub hz).2.2.2.2⟩) hkb
    · intro m hm; exact hSeam_out m fun hB => hm (Set.image_mono hBK hB)
    · intro m hm
      by_cases hB : m ∈ Φ_sub '' B_seam
      · exact Set.image_mono hBK (hSeam_maps hB)
      · rw [hSeam_out m hB]; exact hm
    · by_cases hB : z_arr ∈ B_seam
      · rw [hSeam_on z_arr (hBK hB), hΨ_hit]
      · have hEq := hΨ_fix z_arr hB
        have h2 := congrArg (fun x : Euc4 => x 2) (hEq.symm.trans hΨ_hit)
        change z_arr 2 = 9 / 8 at h2; linarith [hz_ent.2.2.2.1]

/-- **Simultaneous Multi-Crossing B-Partner Regular Docks + Wall-Clearance + Explicit Formula + Open Entry & Seam**:
Exact B-partner twin of `SwAlphaBody_10.swAlphaBody10_simultaneous_parA_regularDocks_entryNhds_and_seams`
accepting caller-supplied separated angles `(t_p, lam)` from `Sub24Seal_10`! -/
theorem swMultiGlue06A_simultaneous_parB_regularDocks_entryNhds_and_seams
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    {J_B : Type} (tor_of : J_B → Σ k : Qv.Q.S.κ, Fin (S1.C k).g)
    (hpar_of : ∀ p : J_B, S1.isParTorus (tor_of p).1 (tor_of p).2)
    (hFinTor : ∀ t, {p : J_B | tor_of p = t}.Finite)
    (t_p lam : J_B → ℝ)
    (htp_lo : ∀ p, -(5 / 4 : ℝ) ≤ t_p p) (htp_hi : ∀ p, t_p p ≤ -(3 / 4 : ℝ))
    (hlam0 : ∀ p, 0 < lam p) (hlam4 : ∀ p, lam p ≤ 1 / 4)
    (hAngSep : ∀ p q : J_B, p ≠ q → tor_of p = tor_of q → lam p / 4 + lam q / 4 < |t_p p - t_p q|)
    (W_req : J_B → Set M) (hW_open : ∀ p, IsOpen (W_req p))
    (hW_sub : ∀ p, swV3BGlue07TorusWedgeB Qv hLift S1 (tor_of p).1 (tor_of p).2 (t_p p) (lam p) ⊆ W_req p) :
    let U_sub : Set Euc4 := {z : Euc4 | |z 0| < 3 / 16 ∧ |z 1| < 11 / 16 ∧ ‖euc4SndCLM z‖ < 2}
    ∃ (c_tot : J_B → ℝ) (Φ_sub : J_B → Euc4 → M) (U_entry : J_B → Set M),
      (∀ p, 0 < c_tot p ∧ c_tot p ≤ 1 / 16) ∧
      (∀ p, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ_sub p) U_sub) ∧
      (∀ p, ∀ z ∈ U_sub, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_sub p z) ∘ Φ_sub p) z)) ∧
      (∀ p, Set.InjOn (Φ_sub p) U_sub) ∧
      (∀ p, Φ_sub p '' U_sub ⊆ W_req p) ∧
      Pairwise (Disjoint on fun p : J_B => Φ_sub p '' U_sub) ∧
      LocallyFinite (fun p : J_B => Φ_sub p '' U_sub) ∧
      (∀ p, ∀ z ∈ U_sub, Φ_sub p z ∈ (S1.t (tor_of p).1).torusMap (tor_of p).2 '' modelPuncturedTorus4D ↔
        ‖euc4SndCLM z‖ ≤ 1) ∧
      (∀ p, ∀ z ∈ U_sub, ((3 / 8 ≤ |z 1| ∧ |z 1| ≤ 5 / 8) ∨ (1 < ‖euc4SndCLM z‖ ∧ |z 3| ≤ 1 / 2)) →
        Φ_sub p z ∉ v6StepDKbB Qv) ∧
      (∀ p (s₁ s₂ r_v : ℝ) (u : Euc 2), 3 / 4 ≤ r_v → ‖u‖ = 1 →
        Φ_sub p (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u)) =
          (S1.t (tor_of p).1).torusMap (tor_of p).2 (torusThickMap
            (rotAngle2D (swV3BGlue06ThetaAng s₂) torusAntiE0)
            (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0))
            ((1 + c_tot p * (r_v - 1)) • tgReflX2D false u))) ∧
      (∀ p, IsOpen (U_entry p) ∧ U_entry p ⊆ Φ_sub p '' U_sub) ∧
      (∀ p,
        let φ_p : BoundaryS1 := ⟨rotAngle2D (t_p p) torusBaseE0,
          mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
        (S1.t (tor_of p).1).torusMap (tor_of p).2
          (torusBasisBMap ⟨(⟨φ_p.1, Metric.sphere_subset_closedBall φ_p.2⟩,
            ⟨0, mem_closedBall_self zero_le_one⟩), φ_p.2⟩) ∈ U_entry p) ∧
      (∀ p, ∀ m_arr ∈ U_entry p,
        m_arr ∉ (S1.t (tor_of p).1).torusMap (tor_of p).2 '' modelPuncturedTorus4D →
        ∃ (S_seam : Set M) (Φ_seam : SmoothDiffeo4D M),
          IsCompact S_seam ∧ S_seam ⊆ Φ_sub p '' U_sub ∧
          Disjoint S_seam ((S1.t (tor_of p).1).torusMap (tor_of p).2 '' modelPuncturedTorus4D) ∧
          Disjoint S_seam (v6StepDKbB Qv) ∧
          (∀ m : M, m ∉ S_seam → Φ_seam m = m) ∧
          MapsTo Φ_seam S_seam S_seam ∧
          Φ_seam m_arr = Φ_sub p (WithLp.toLp 2 ![0, 0, 9 / 8, 0])) := by
  classical
  intro U_sub
  let K_w (p : J_B) : Set M := swV3BGlue07TorusWedgeB Qv hLift S1 (tor_of p).1 (tor_of p).2 (t_p p) (lam p)
  have hKw_cl (p : J_B) : IsClosed (K_w p) :=
    (swMultiGlue06A_isCompact_wedgeB Qv hLift S1 (tor_of p).1 (tor_of p).2
      (htp_lo p) (htp_hi p) ((hlam4 p).trans (by norm_num))).isClosed
  have hKw_sub_tor (p : J_B) : K_w p ⊆ (S1.t (tor_of p).1).torusMap (tor_of p).2 '' modelPuncturedTorus4D :=
    Set.image_mono (swMultiGlue06A_wedgeB_sub_model (htp_lo p) (htp_hi p) ((hlam4 p).trans (by norm_num)))
  have hKw_pw : Pairwise (Disjoint on K_w) := by
    intro p q hpq
    by_cases hk : (tor_of p).1 = (tor_of q).1
    · by_cases ht : tor_of p = tor_of q
      · change Disjoint (K_w p) (K_w q); rw [Set.disjoint_left]
        rintro _ ⟨_, ⟨z₁, hz₁, rfl⟩, rfl⟩ ⟨_, ⟨z₂, hz₂, rfl⟩, hEq⟩
        have hEqM' : (S1.t (tor_of p).1).torusMap (tor_of p).2 (swV3BGlue06TorusDockBModel (t_p p) z₁) =
            (S1.t (tor_of p).1).torusMap (tor_of p).2 (swV3BGlue06TorusDockBModel (t_p q) z₂) := by
          have hfn : ∀ {t₁ t₂ : Σ k : Qv.Q.S.κ, Fin (S1.C k).g} (_ : t₁ = t₂) {u₁ u₂ : Euc4},
              (S1.t t₁.1).torusMap t₁.2 u₁ = (S1.t t₂.1).torusMap t₂.2 u₂ →
              (S1.t t₁.1).torusMap t₁.2 u₁ = (S1.t t₁.1).torusMap t₁.2 u₂ := by
            rintro t _ rfl _ _ h; exact h
          exact hfn ht hEq.symm
        have hmod := (S1.t (tor_of p).1).htor_inj (tor_of p).2
          (swMultiGlue06A_wedgeB_sub_model (htp_lo p) (htp_hi p) ((hlam4 p).trans (by norm_num)) ⟨z₁, hz₁, rfl⟩)
          (swMultiGlue06A_wedgeB_sub_model (htp_lo q) (htp_hi q) ((hlam4 q).trans (by norm_num)) ⟨z₂, hz₂, rfl⟩) hEqM'
        let v₁ : Euc 2 := WithLp.toLp 2 ![-(z₁ 2), z₁ 3]
        let v₂ : Euc 2 := WithLp.toLp 2 ![-(z₂ 2), z₂ 3]
        have hv10 : |v₁ 0| < 2 := by
          change |-(z₁ 2)| < 2; rw [abs_neg]
          exact ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM z₁) (0 : Fin 2)).trans hz₁.2.2).trans_lt (by norm_num)
        have hv11 : |v₁ 1| < 2 :=
          ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM z₁) (1 : Fin 2)).trans hz₁.2.2).trans_lt (by norm_num)
        have hv20 : |v₂ 0| < 2 := by
          change |-(z₂ 2)| < 2; rw [abs_neg]
          exact ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM z₂) (0 : Fin 2)).trans hz₂.2.2).trans_lt (by norm_num)
        have hv21 : |v₂ 1| < 2 :=
          ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM z₂) (1 : Fin 2)).trans hz₂.2.2).trans_lt (by norm_num)
        have hθ1n : ‖rotAngle2D (swV3BGlue06ThetaAng (z₁ 1)) torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
        have hφ1n : ‖rotAngle2D (t_p p + z₁ 0) torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
        have hθ2n : ‖rotAngle2D (swV3BGlue06ThetaAng (z₂ 1)) torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
        have hφ2n : ‖rotAngle2D (t_p q + z₂ 0) torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
        obtain ⟨_, hφ1, _, _⟩ := torusThickInv_leftInverse_open hθ1n hφ1n hv10 hv11
        obtain ⟨_, hφ2, _, _⟩ := torusThickInv_leftInverse_open hθ2n hφ2n hv20 hv21
        have hrot_eq : rotAngle2D (t_p p + z₁ 0) torusBaseE0 = rotAngle2D (t_p q + z₂ 0) torusBaseE0 := by
          have := congrArg torusThickInvPhi hmod
          dsimp only [swV3BGlue06TorusDockBModel] at this; rwa [hφ1, hφ2] at this
        have ha1 : t_p p + z₁ 0 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨by linarith [htp_lo p, (abs_le.mp hz₁.1).1, hlam4 p, Real.pi_gt_three],
           by linarith [htp_hi p, (abs_le.mp hz₁.1).2, hlam4 p, Real.pi_gt_three]⟩
        have ha2 : t_p q + z₂ 0 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨by linarith [htp_lo q, (abs_le.mp hz₂.1).1, hlam4 q, Real.pi_gt_three],
           by linarith [htp_hi q, (abs_le.mp hz₂.1).2, hlam4 q, Real.pi_gt_three]⟩
        have hAng := swMultiGlue06A_rotAngle2D_torusBaseE0_injOn ha1 ha2 hrot_eq
        have hsep := hAngSep p q hpq ht
        have hdiff : |t_p p - t_p q| ≤ lam p / 4 + lam q / 4 := by
          have h1 : t_p p - t_p q = z₂ 0 - z₁ 0 := by linarith
          rw [h1]; exact (abs_sub (z₂ 0) (z₁ 0)).trans (by linarith [hz₁.1, hz₂.1])
        linarith
      · have hdisj_k : ∀ {k₁ k₂ : Qv.Q.S.κ} (j₁ : Fin (S1.C k₁).g) (j₂ : Fin (S1.C k₂).g),
            k₁ = k₂ → (⟨k₁, j₁⟩ : Σ k, Fin (S1.C k).g) ≠ ⟨k₂, j₂⟩ →
            Disjoint ((S1.t k₁).torusMap j₁ '' modelPuncturedTorus4D)
              ((S1.t k₂).torusMap j₂ '' modelPuncturedTorus4D) := by
          rintro k _ j₁ j₂ rfl hne; exact (S1.t k).htor_pw fun h => hne (by rw [h])
        exact (hdisj_k (tor_of p).2 (tor_of q).2 hk ht).mono (hKw_sub_tor p) (hKw_sub_tor q)
    · exact (S1.torus_pw_cross hk).mono
        ((hKw_sub_tor p).trans (Set.subset_iUnion
          (fun j => (S1.t (tor_of p).1).torusMap j '' modelPuncturedTorus4D) (tor_of p).2))
        ((hKw_sub_tor q).trans (Set.subset_iUnion
          (fun j => (S1.t (tor_of q).1).torusMap j '' modelPuncturedTorus4D) (tor_of q).2))
  have hN_ex : ∀ k : Qv.Q.S.κ, ∃ N : Set M, IsOpen N ∧ (S1.T k).stage.toThickened.thickening ⊆ N ∧
      HasControlDiameter r (stage4CapSepRadius_A3 η) N := fun k =>
    s2b_exists_open_nhd_controlDiam P.continuous_r
      (S1.T k).stage.toThickened.isCompact_thickening (S1.stage1_small_capSep k)
  choose N hN_open hN_sub hN_diam using hN_ex
  have hN_lf : LocallyFinite N :=
    swarmW14_locallyFinite_of_hasControlDiameter_and_meet P.continuous_r P.proper_r
      (s2b_stage1_thickening_lf S1)
      (fun k => by
        obtain ⟨y, hy⟩ := SwarmV5.swarmGuide_boundary_range_nonempty (Qv.Q.S.b_W k)
        have hyT : y ∈ (S1.T k).stage.toThickened.thickening := (S1.T k).stage.toThickened.bdry_subset hy
        exact ⟨y, hN_sub k hyT, hyT⟩) hN_diam
  have hFin_k : ∀ k : Qv.Q.S.κ, {p : J_B | (tor_of p).1 = k}.Finite := fun k => by
    have hEq : {p : J_B | (tor_of p).1 = k} = ⋃ j : Fin (S1.C k).g, {p : J_B | tor_of p = ⟨k, j⟩} := by
      ext p; simp only [mem_ofPred_eq, mem_iUnion]
      exact ⟨fun h => ⟨h ▸ (tor_of p).2, Sigma.ext h (by cases h; rfl)⟩, fun ⟨j, hj⟩ => by rw [hj]⟩
    rw [hEq]; exact Set.finite_iUnion fun j => hFinTor ⟨k, j⟩
  have hN_pull_lf : LocallyFinite (fun p : J_B => N (tor_of p).1) := fun x => by
    obtain ⟨U, hUx, hFin⟩ := hN_lf x
    refine ⟨U, hUx, ?_⟩
    have hSub : {p : J_B | (N (tor_of p).1 ∩ U).Nonempty} ⊆
        ⋃ k ∈ {k : Qv.Q.S.κ | (N k ∩ U).Nonempty}, {p : J_B | (tor_of p).1 = k} := fun p hp =>
      Set.mem_biUnion hp rfl
    exact (hFin.biUnion fun k _ => hFin_k k).subset hSub
  have hKw_sub_N (p : J_B) : K_w p ⊆ N (tor_of p).1 :=
    (hKw_sub_tor p).trans
      ((Set.subset_iUnion (fun j => (S1.t (tor_of p).1).torusMap j '' modelPuncturedTorus4D) (tor_of p).2).trans
        (subset_union_right.trans (by rw [← S1.stage1_thickening_eq (tor_of p).1]; exact hN_sub (tor_of p).1)))
  obtain ⟨V_sep, hVsep_open, hVsep_sub, hVsep_pw⟩ :=
    swRSplice_pairwise_disjoint_open_nhds hKw_cl hKw_pw (hN_pull_lf.subset hKw_sub_N)
  have hOne (p : J_B) :
      ∃ (c_tot : ℝ) (Φ_sub : Euc4 → M) (U_entry : Set M),
        0 < c_tot ∧ c_tot ≤ 1 / 16 ∧
        ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_sub U_sub ∧
        (∀ z ∈ U_sub, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_sub z) ∘ Φ_sub) z)) ∧
        Set.InjOn Φ_sub U_sub ∧
        Φ_sub '' U_sub ⊆ V_sep p ∩ W_req p ∩ N (tor_of p).1 ∧
        (∀ z ∈ U_sub, Φ_sub z ∈ (S1.t (tor_of p).1).torusMap (tor_of p).2 '' modelPuncturedTorus4D ↔ ‖euc4SndCLM z‖ ≤ 1) ∧
        (∀ z ∈ U_sub, ((3 / 8 ≤ |z 1| ∧ |z 1| ≤ 5 / 8) ∨ (1 < ‖euc4SndCLM z‖ ∧ |z 3| ≤ 1 / 2)) →
          Φ_sub z ∉ v6StepDKbB Qv) ∧
        (∀ (s₁ s₂ r_v : ℝ) (u : Euc 2), 3 / 4 ≤ r_v → ‖u‖ = 1 →
          Φ_sub (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u)) =
            (S1.t (tor_of p).1).torusMap (tor_of p).2 (torusThickMap
              (rotAngle2D (swV3BGlue06ThetaAng s₂) torusAntiE0)
              (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0))
              ((1 + c_tot * (r_v - 1)) • tgReflX2D false u))) ∧
        IsOpen U_entry ∧ U_entry ⊆ Φ_sub '' U_sub ∧
        ((S1.t (tor_of p).1).torusMap (tor_of p).2
          (torusBasisBMap ⟨(⟨rotAngle2D (t_p p) torusBaseE0,
              Metric.sphere_subset_closedBall (mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0]))⟩,
            ⟨0, mem_closedBall_self zero_le_one⟩),
            mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩) ∈ U_entry) ∧
        (∀ m_arr ∈ U_entry, m_arr ∉ (S1.t (tor_of p).1).torusMap (tor_of p).2 '' modelPuncturedTorus4D →
          ∃ (S_seam : Set M) (Φ_seam : SmoothDiffeo4D M),
            IsCompact S_seam ∧ S_seam ⊆ Φ_sub '' U_sub ∧
            Disjoint S_seam ((S1.t (tor_of p).1).torusMap (tor_of p).2 '' modelPuncturedTorus4D) ∧
            Disjoint S_seam (v6StepDKbB Qv) ∧
            (∀ m : M, m ∉ S_seam → Φ_seam m = m) ∧
            MapsTo Φ_seam S_seam S_seam ∧
            Φ_seam m_arr = Φ_sub (WithLp.toLp 2 ![0, 0, 9 / 8, 0])) := by
    cases hk : S1.kind (tor_of p).1 (tor_of p).2 with
    | parallelTorus l sgn α ρ hα hρ hρ' hA hB =>
      exact swMultiGlue06A_parB_regularDock_entryNhds_and_seam Qv hLift hCorner_pw S1 hKind hExt
        (tor_of p).1 (tor_of p).2 l sgn hk (htp_lo p) (htp_hi p) (hlam0 p) ((hlam4 p).trans (by norm_num))
        (((hVsep_open p).inter (hW_open p)).inter (hN_open (tor_of p).1))
        (subset_inter (subset_inter (hVsep_sub p) (hW_sub p)) (hKw_sub_N p))
    | localFill =>
      have hpar := hpar_of p; simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk] at hpar
  choose c_tot Φ_sub U_entry hP using hOne
  exact ⟨c_tot, Φ_sub, U_entry,
    fun p => ⟨(hP p).1, (hP p).2.1⟩,
    fun p => (hP p).2.2.1,
    fun p => (hP p).2.2.2.1,
    fun p => (hP p).2.2.2.2.1,
    fun p => (hP p).2.2.2.2.2.1.trans (inter_subset_left.trans inter_subset_right),
    fun p q hpq => (hVsep_pw hpq).mono
      ((hP p).2.2.2.2.2.1.trans (inter_subset_left.trans inter_subset_left))
      ((hP q).2.2.2.2.2.1.trans (inter_subset_left.trans inter_subset_left)),
    hN_pull_lf.subset fun p => (hP p).2.2.2.2.2.1.trans inter_subset_right,
    fun p => (hP p).2.2.2.2.2.2.1,
    fun p => (hP p).2.2.2.2.2.2.2.1,
    fun p => (hP p).2.2.2.2.2.2.2.2.1,
    fun p => ⟨(hP p).2.2.2.2.2.2.2.2.2.1, (hP p).2.2.2.2.2.2.2.2.2.2.1⟩,
    fun p => (hP p).2.2.2.2.2.2.2.2.2.2.2.1,
    fun p => (hP p).2.2.2.2.2.2.2.2.2.2.2.2⟩

end RegularBPartnerDocksAndSeams

#print axioms swMultiGlue06A_euc4_bSeamDiffeo
#print axioms swMultiGlue06A_parB_regularDock_entryNhds_and_seam
#print axioms swMultiGlue06A_simultaneous_parB_regularDocks_entryNhds_and_seams

end Poincare4DModern.Core
