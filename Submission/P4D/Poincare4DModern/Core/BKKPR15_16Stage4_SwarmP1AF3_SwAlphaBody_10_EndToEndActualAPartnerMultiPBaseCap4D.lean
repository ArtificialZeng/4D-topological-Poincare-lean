/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwAlphaBody_09_ActualAPartnerDockAndExteriorGate4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Path Alpha `V3B` Regular A-Partner Docking Charts, Open Collar Entry & Seam Diffeos (`SwAlphaBody_10`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwAlphaBody_10_EndToEndActualAPartnerMultiPBaseCap4D`)

Ultra-compact (`≤ 20 KB`), zero-overlap A-partner (`isB = false`) regular-chart & collar-entry seam
bridge directly connecting compiled `Sub24Seal_10` / `SwM1Donor_06` (outer-collar routing) to
compiled `SwBBPush_07` (pre-hit 2D stretch + conformal 2-hit finger + exact `#235` quarter-bends)
and `SwMultiGlue_04` / `SwMultiGlue_05` (unified Gap #1 assembly):

1. **`swAlphaBody10_euc4_fourAxis_seamDiffeo`**:
   Explicit 4-axis Euclidean box-shift diffeomorphism inside `U_sub ∩ {z | 1 < ‖euc4SndCLM z‖}`
   sliding ANY collar-entry arrival `z_arr` (`|z_arr 0| < 1/16`, `|z_arr 1| < 1/16`,
   `1/2 < z_arr 2 < 9/8`, `|z_arr 3| < 1/16`, `1 < ‖euc4SndCLM z_arr‖`) onto `!₂[0, 0, 9/8, 0]`
   with compact support `K_seam ⊆ U_sub ∩ {z | 1 < ‖euc4SndCLM z‖}`.
2. **`swAlphaBody10_parA_regularDock_entryNhds_and_seam`**:
   For ANY actual Stage-1 A-partner handle `(k, j)` (`S1.kind k j = .parallelTorus l sgn α ρ ...`),
   lower-quadrant angle `t_p ∈ [-π/2 + 1/4, -1/4]`, wedge width `lam ∈ (0, 1]`, and open room
   `W_open ⊇ swAlphaBody08TorusWedgeA`, exports:
   - squeezed chart `Φ_sub : U_sub → M` (`U_sub = {|z 0| < 3/16, |z 1| < 11/16, ‖euc4SndCLM z‖ < 2}`)
     WITH full `ContMDiffOn ∞`, `Bijective fderiv`, `InjOn`, `hΦ_mod` (`Φ_sub z ∈ T_y ↔ ‖euc4SndCLM z‖ ≤ 1`),
     `hΦ_eval`, `Φ_sub '' U_sub ⊆ W_open`, and `Disjoint (Φ_sub '' U_sub) (v6StepDKbB Qv)` —
     plugging **verbatim** into `SwBBPush_07.swBBPush07_preHit_2DStretch_and_twoHitFinger_in_torusDock`,
     `SwBBPush_07.swBBPush07_reframe_flatMeridianDisc_to_quarterBend`, and `SwMultiGlue_04`;
   - **open** collar-entry neighborhood `U_entry ⊆ Φ_sub '' U_sub` containing
     `(S1.t k).torusMap j (torusBasisAMap (rot t_p e₀, 0))` — plugging **verbatim** into
     `Sub24Seal_10` (`W_tgt`) and `SwM1Donor_06` (`U_entry`);
   - exact `T_y`- & `v6StepDKbB`-clear compactly-supported seam `Φ_seam : SmoothDiffeo4D M` mapping
     EVERY `m_arr ∈ U_entry \ T_y` onto **`Φ_sub !₂[0, 0, 9/8, 0]`**!
3. **`swAlphaBody10_simultaneous_parA_regularDocks_entryNhds_and_seams`**:
   Simultaneously instantiates #2 across ANY finite-per-torus A-partner crossing family `J_A` with
   **caller-supplied** pairwise-disjoint angles `(t_p, lam)` (matching
   `Sub24Seal_10.sub24Seal10_simultaneous_monotone_dockAngles` verbatim!), yielding globally
   **pairwise-disjoint, locally finite, `v6StepDKbB Qv`-clear** `Φ_sub p '' U_sub ⊆ W_req p` with
   all regularity fields, `U_entry p`, and `Φ_seam p`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: 4-Axis Box-Shift Seam Diffeomorphism & Regular Open Image Helper -/

section FourAxisSeam

private lemma swAlphaBody10_euc4Snd_norm_sq (z : Euc4) :
    ‖euc4SndCLM z‖ ^ 2 = (z 2) ^ 2 + (z 3) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [euc4SndCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]

private lemma swAlphaBody10_oneAxis_boxShift4D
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

/-- **4-Axis Box-Shift Seam Diffeomorphism (`swAlphaBody10_euc4_fourAxis_seamDiffeo`)**:
For ANY collar-entry arrival `z_arr` with `|z_arr 0| < 1/16`, `|z_arr 1| < 1/16`,
`1/2 < z_arr 2 < 9/8`, `|z_arr 3| < 1/16`, and `1 < ‖euc4SndCLM z_arr‖`, constructs ONE
`SmoothEucDiffeo 4` supported strictly inside a compact box union
`K_seam ⊆ {|z 0| < 3/16, |z 1| < 11/16, ‖euc4SndCLM z‖ < 2} ∩ {z | 1 < ‖euc4SndCLM z‖}`
that maps `z_arr ↦ !₂[0, 0, 9/8, 0]`. -/
theorem swAlphaBody10_euc4_fourAxis_seamDiffeo
    (z_arr : Euc4) (hz0 : |z_arr 0| < 1 / 16) (hz1 : |z_arr 1| < 1 / 16)
    (hz2_lo : 1 / 2 < z_arr 2) (hz2_hi : z_arr 2 < 9 / 8) (hz3 : |z_arr 3| < 1 / 16)
    (hnorm : 1 < ‖euc4SndCLM z_arr‖) :
    ∃ (B_seam K_seam : Set Euc4) (Ψ_seam : SmoothEucDiffeo 4),
      IsOpen B_seam ∧ IsCompact K_seam ∧ B_seam ⊆ K_seam ∧
      K_seam ⊆ {z : Euc4 | |z 0| < 3 / 16 ∧ |z 1| < 11 / 16 ∧ ‖euc4SndCLM z‖ < 2 ∧ 1 < ‖euc4SndCLM z‖} ∧
      (∀ z : Euc4, z ∉ B_seam → Ψ_seam.toEquiv z = z) ∧
      Ψ_seam.toEquiv z_arr = WithLp.toLp 2 ![0, 0, 9 / 8, 0] := by
  have hη : 0 < (z_arr 2) ^ 2 + (z_arr 3) ^ 2 - 1 := by
    have hsq := swAlphaBody10_euc4Snd_norm_sq z_arr
    nlinarith [norm_nonneg (euc4SndCLM z_arr)]
  let δ_a : ℝ := min (1 / 32) (((z_arr 2) ^ 2 + (z_arr 3) ^ 2 - 1) / 8)
  have hδa0 : 0 < δ_a := lt_min (by norm_num) (div_pos hη (by norm_num))
  have hδa32 : δ_a ≤ 1 / 32 := min_le_left _ _
  have hδa_η : δ_a ≤ ((z_arr 2) ^ 2 + (z_arr 3) ^ 2 - 1) / 8 := min_le_right _ _
  let cA : Fin 4 → ℝ := ![0, 0, (z_arr 2 - δ_a / 2 + 19 / 16) / 2, z_arr 3]
  let rA_out : Fin 4 → ℝ := ![1 / 8, 1 / 8, (19 / 16 - (z_arr 2 - δ_a / 2)) / 2, δ_a / 2]
  let rA_in : Fin 4 → ℝ := ![1 / 16, 1 / 16, (19 / 16 - z_arr 2) / 2, δ_a / 4]
  have hrA0 : ∀ k, 0 < rA_in k := fun k => by fin_cases k <;> simp [rA_in] <;> linarith
  have hrAlt : ∀ k, rA_in k < rA_out k := fun k => by fin_cases k <;> simp [rA_in, rA_out] <;> linarith
  obtain ⟨Φ_A, hA_fix, hA_move⟩ := swAlphaBody10_oneAxis_boxShift4D 2 cA rA_in rA_out hrA0 hrAlt (9 / 8 - z_arr 2)
  let cB : Fin 4 → ℝ := ![0, 0, 9 / 8, 0]
  let rB_out : Fin 4 → ℝ := ![1 / 8, 1 / 8, 1 / 16, 1 / 8]
  let rB_in : Fin 4 → ℝ := ![1 / 16, 1 / 16, 1 / 32, 1 / 16]
  have hrB0 : ∀ k, 0 < rB_in k := fun k => by fin_cases k <;> norm_num [rB_in]
  have hrBlt : ∀ k, rB_in k < rB_out k := fun k => by fin_cases k <;> norm_num [rB_in, rB_out]
  obtain ⟨Φ_B0, hB0_fix, hB0_move⟩ := swAlphaBody10_oneAxis_boxShift4D 0 cB rB_in rB_out hrB0 hrBlt (-(z_arr 0))
  obtain ⟨Φ_B1, hB1_fix, hB1_move⟩ := swAlphaBody10_oneAxis_boxShift4D 1 cB rB_in rB_out hrB0 hrBlt (-(z_arr 1))
  obtain ⟨Φ_B3, hB3_fix, hB3_move⟩ := swAlphaBody10_oneAxis_boxShift4D 3 cB rB_in rB_out hrB0 hrBlt (-(z_arr 3))
  let B_A : Set Euc4 := {z | ∀ k : Fin 4, |z k - cA k| < rA_out k}
  let K_A : Set Euc4 := {z | ∀ k : Fin 4, |z k - cA k| ≤ rA_out k}
  let B_B : Set Euc4 := {z | ∀ k : Fin 4, |z k - cB k| < rB_out k}
  let K_B : Set Euc4 := {z | ∀ k : Fin 4, |z k - cB k| ≤ rB_out k}
  have hOpenBox : ∀ (c r' : Fin 4 → ℝ), IsOpen {z : Euc4 | ∀ k : Fin 4, |z k - c k| < r' k} := by
    intro c r'
    have hEq : {z : Euc4 | ∀ k : Fin 4, |z k - c k| < r' k} = ⋂ k : Fin 4, {z : Euc4 | |z k - c k| < r' k} := by
      ext z; simp
    rw [hEq]
    exact isOpen_iInter_of_finite fun k =>
      isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.sub continuous_const).abs continuous_const
  have hCptBox : ∀ (c r' : Fin 4 → ℝ), IsCompact {z : Euc4 | ∀ k : Fin 4, |z k - c k| ≤ r' k} := by
    intro c r'
    have hEq : {z : Euc4 | ∀ k : Fin 4, |z k - c k| ≤ r' k} =
        (EuclideanSpace.equiv (Fin 4) ℝ).symm '' Set.pi Set.univ (fun k => Set.Icc (c k - r' k) (c k + r' k)) := by
      ext z; constructor
      · intro hz
        refine ⟨fun k => z k, fun k _ => ?_, by ext k; rfl⟩
        have := abs_le.mp (hz k); exact ⟨by linarith, by linarith⟩
      · rintro ⟨v, hv, rfl⟩ k
        have := hv k (Set.mem_univ k)
        change |v k - c k| ≤ r' k
        exact abs_le.mpr ⟨by linarith [this.1], by linarith [this.2]⟩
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
      have h1 : |z 1| ≤ 1 / 8 := by simpa [cA, rA_out] using hzA 1
      have h2 := abs_le.mp (hzA 2); dsimp [cA, rA_out] at h2
      have h3 := abs_le.mp (hzA 3); dsimp [cA, rA_out] at h3
      have h2_lo : z_arr 2 - δ_a / 2 ≤ z 2 := by linarith
      have h2_hi : z 2 ≤ 19 / 16 := by linarith
      have h3_abs : |z 3| < 1 / 8 := by
        have := abs_sub_abs_le_abs_sub (z 3) (z_arr 3); linarith [abs_le.mpr h3]
      have hsq := swAlphaBody10_euc4Snd_norm_sq z
      have hgt1 : 1 < (z 2) ^ 2 + (z 3) ^ 2 := by
        have h2sq : (z_arr 2) ^ 2 - (9 / 8) * δ_a ≤ (z 2) ^ 2 := by nlinarith
        have h3diff : |(z 3) ^ 2 - (z_arr 3) ^ 2| ≤ δ_a / 2 := by
          have hfac : (z 3) ^ 2 - (z_arr 3) ^ 2 = (z 3 - z_arr 3) * (z 3 + z_arr 3) := by ring
          rw [hfac, abs_mul]
          have hsum : |z 3 + z_arr 3| ≤ 1 := by linarith [abs_add_le (z 3) (z_arr 3)]
          have hsub : |z 3 - z_arr 3| ≤ δ_a / 2 := abs_le.mpr h3
          nlinarith [abs_nonneg (z 3 - z_arr 3), abs_nonneg (z 3 + z_arr 3)]
        linarith [(abs_le.mp h3diff).1]
      refine ⟨by linarith, by linarith, ?_, ?_⟩
      · have : (z 3) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 3)]
        nlinarith [norm_nonneg (euc4SndCLM z)]
      · nlinarith [norm_nonneg (euc4SndCLM z)]
    · have h0 : |z 0| ≤ 1 / 8 := by simpa [cB, rB_out] using hzB 0
      have h1 : |z 1| ≤ 1 / 8 := by simpa [cB, rB_out] using hzB 1
      have h2 := abs_le.mp (hzB 2); dsimp [cB, rB_out] at h2
      have h3 : |z 3| ≤ 1 / 8 := by simpa [cB, rB_out] using hzB 3
      have hsq := swAlphaBody10_euc4Snd_norm_sq z
      have h3sq : (z 3) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 3)]
      exact ⟨by linarith, by linarith, by nlinarith [norm_nonneg (euc4SndCLM z)],
        by nlinarith [norm_nonneg (euc4SndCLM z)]⟩
  · intro z hz
    have hnotA : ∃ k : Fin 4, rA_out k ≤ |z k - cA k| := by
      by_contra h; push Not at h; exact hz (Or.inl h)
    have hnotB : ∃ k : Fin 4, rB_out k ≤ |z k - cB k| := by
      by_contra h; push Not at h; exact hz (Or.inr h)
    change Φ_B3.toEquiv (Φ_B1.toEquiv (Φ_B0.toEquiv (Φ_A.toEquiv z))) = z
    rw [hA_fix z hnotA, hB0_fix z hnotB, hB1_fix z hnotB, hB3_fix z hnotB]
  · have hstepA : Φ_A.toEquiv z_arr = WithLp.toLp 2 ![z_arr 0, z_arr 1, 9 / 8, z_arr 3] := by
      rw [hA_move z_arr (fun k => by
        fin_cases k
        · simpa [cA, rA_in] using hz0.le
        · simpa [cA, rA_in] using hz1.le
        · dsimp [cA, rA_in]; rw [abs_le]; constructor <;> linarith
        · simp [cA, rA_in]; linarith) (by
        dsimp [cA, rA_in]; rw [abs_le]; constructor <;> linarith)]
      ext k; fin_cases k <;> simp [EuclideanSpace.single]
    have hstep0 : Φ_B0.toEquiv (WithLp.toLp 2 ![z_arr 0, z_arr 1, 9 / 8, z_arr 3]) =
        WithLp.toLp 2 ![0, z_arr 1, 9 / 8, z_arr 3] := by
      rw [hB0_move _ (fun k => by
        fin_cases k
        · simpa [cB, rB_in] using hz0.le
        · simpa [cB, rB_in] using hz1.le
        · norm_num [cB, rB_in]
        · simpa [cB, rB_in] using hz3.le) (by norm_num [cB, rB_in])]
      ext k; fin_cases k <;> simp [EuclideanSpace.single]
    have hstep1 : Φ_B1.toEquiv (WithLp.toLp 2 ![0, z_arr 1, 9 / 8, z_arr 3]) =
        WithLp.toLp 2 ![0, 0, 9 / 8, z_arr 3] := by
      rw [hB1_move _ (fun k => by
        fin_cases k
        · norm_num [cB, rB_in]
        · simpa [cB, rB_in] using hz1.le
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

private lemma swAlphaBody10_isOpen_image_of_bijective_fderiv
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

end FourAxisSeam

/-! ## Section 2: Regular A-Partner Docking Charts, Open Collar Entry & Simultaneous Supply -/

section RegularAPartnerDocksAndSeams

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

/-- **Regular A-Partner Squeezed Docking Chart + Open Collar Entry + `T_y`-Clear Seam**:
Directly supplies `SwBBPush_07.swBBPush07_preHit_2DStretch_and_twoHitFinger_in_torusDock`,
`SwBBPush_07.swBBPush07_reframe_flatMeridianDisc_to_quarterBend`, `SwMultiGlue_04`, and
`Sub24Seal_10`/`SwM1Donor_06` with:
- full regularity (`ContMDiffOn ∞`, `Bijective fderiv`, `InjOn`) on `U_sub`,
- exact torus membership `Φ_sub z ∈ T_y ↔ ‖euc4SndCLM z‖ ≤ 1` & closed-form evaluation `hΦ_eval`,
- `Φ_sub '' U_sub ⊆ W_open` and `Disjoint (Φ_sub '' U_sub) (v6StepDKbB Qv)`,
- open collar-entry neighborhood `U_entry ⊆ Φ_sub '' U_sub` containing
  `(S1.t k).torusMap j (torusBasisAMap (rot t_p e₀, 0))`, AND
- compactly-supported `T_y`- & `v6StepDKbB`-clear seam `Φ_seam` mapping EVERY `m_arr ∈ U_entry \ T_y`
  onto `Φ_sub !₂[0, 0, 9/8, 0]`! -/
theorem swAlphaBody10_parA_regularDock_entryNhds_and_seam
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g)
    (l : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ} {hα : |α| ≤ 1 / 16} {hρ : 0 < ρ} {hρ' : ρ ≤ 1 / 32}
    {hA hB} (hk : S1.kind k j = .parallelTorus l sgn α ρ hα hρ hρ' hA hB)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z : Set M}
    (hClear : P1AStage4Stage1Clear ε Z S1)
    (hExt : V0Stage1ExtClear S1)
    {t_p lam : ℝ} (htp_lo : -(Real.pi / 2) + 1 / 4 ≤ t_p) (htp_hi : t_p ≤ -(1 / 4))
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    {W_open : Set M} (hW_open : IsOpen W_open)
    (hW_sub : swAlphaBody08TorusWedgeA Qv hLift S1 k j t_p lam ⊆ W_open) :
    let θ_p : BoundaryS1 := ⟨rotAngle2D t_p torusBaseE0, by
      rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusBaseE0]⟩
    let att_p : attachingRegion := ⟨(⟨θ_p.1, Metric.sphere_subset_closedBall θ_p.2⟩,
      ⟨0, mem_closedBall_self zero_le_one⟩), θ_p.2⟩
    let U_sub : Set Euc4 := {z : Euc4 | |z 0| < 3 / 16 ∧ |z 1| < 11 / 16 ∧ ‖euc4SndCLM z‖ < 2}
    ∃ (c_tot : ℝ) (Φ_sub : Euc4 → M) (U_entry : Set M),
      0 < c_tot ∧ c_tot ≤ 1 / 16 ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_sub U_sub ∧
      (∀ z ∈ U_sub, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_sub z) ∘ Φ_sub) z)) ∧
      Set.InjOn Φ_sub U_sub ∧
      Φ_sub '' U_sub ⊆ W_open ∧
      Disjoint (Φ_sub '' U_sub) (v6StepDKbB Qv) ∧
      (∀ z ∈ U_sub, Φ_sub z ∈ (S1.t k).torusMap j '' modelPuncturedTorus4D ↔ ‖euc4SndCLM z‖ ≤ 1) ∧
      (∀ (s₁ s₂ r_v : ℝ) (u : Euc 2), 3 / 4 ≤ r_v → ‖u‖ = 1 →
        Φ_sub (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u)) =
          (S1.t k).torusMap j (torusThickMap (rotAngle2D (lam * s₁) θ_p.1) (rotAngle2D s₂ torusAntiE0)
            ((1 + c_tot * (r_v - 1)) • u))) ∧
      IsOpen U_entry ∧ U_entry ⊆ Φ_sub '' U_sub ∧
      (S1.t k).torusMap j (torusBasisAMap att_p) ∈ U_entry ∧
      (∀ m_arr ∈ U_entry, m_arr ∉ (S1.t k).torusMap j '' modelPuncturedTorus4D →
        ∃ (S_seam : Set M) (Φ_seam : SmoothDiffeo4D M),
          IsCompact S_seam ∧ S_seam ⊆ Φ_sub '' U_sub ∧
          Disjoint S_seam ((S1.t k).torusMap j '' modelPuncturedTorus4D) ∧
          (∀ m : M, m ∉ S_seam → Φ_seam m = m) ∧
          MapsTo Φ_seam S_seam S_seam ∧
          Φ_seam m_arr = Φ_sub (WithLp.toLp 2 ![0, 0, 9 / 8, 0])) := by
  intro θ_p att_p U_sub
  obtain ⟨c_sq, ρ_sq, hcsq0, hcsq16, hρ_lin, hρ_le1, hUbox_open, _, _,
      hΦ_cd, hΦ_bij, hΦ_inj, hDisj_v6, hMod_iff⟩ :=
    swAlphaBody07_torusDockA_chart_and_v6KbB_clear Qv hLift hCorner_pw S1 k j l sgn hk
      hClear hExt htp_lo htp_hi
  let U_box : Set Euc4 := {z : Euc4 | |z 0| < 1 / 4 ∧ |z 1| < 3 / 4 ∧ ‖euc4SndCLM z‖ < 2}
  let Ψ_sq : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (euc4FstCLM z, ρ_sq.toEquiv (euc4SndCLM z))
  let Φ_sq : Euc4 → M := (S1.t k).torusMap j ∘ (swAlphaBody07TorusDockAModel t_p ∘ Ψ_sq)
  let K_w : Set Euc4 := {z : Euc4 | |z 0| ≤ lam * (3 / 16) ∧ |z 1| ≤ 11 / 16 ∧ ‖euc4SndCLM z‖ ≤ 1}
  have hKw_cl : IsClosed K_w :=
    (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
      ((isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const).inter
        (isClosed_le euc4SndCLM.continuous.norm continuous_const))
  have hKw_cpt : IsCompact K_w := by
    refine (isCompact_closedBall (0 : Euc4) 2).of_isClosed_subset hKw_cl fun z hz => ?_
    rw [mem_closedBall_zero_iff]
    have hsq : ‖z‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 + ‖euc4SndCLM z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, swAlphaBody10_euc4Snd_norm_sq]
      simp [Real.norm_eq_abs, sq_abs]; ring
    have h0 : (z 0) ^ 2 ≤ (3 / 16 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 0), hz.1]
    have h1 : (z 1) ^ 2 ≤ (11 / 16 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 1), hz.2.1]
    have h2 : ‖euc4SndCLM z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (euc4SndCLM z), hz.2.2]
    nlinarith [norm_nonneg z]
  let U_preW : Set Euc4 := U_box ∩ Φ_sq ⁻¹' W_open
  have hUpreW_open : IsOpen U_preW := hΦ_cd.continuousOn.isOpen_inter_preimage hUbox_open hW_open
  have hKw_sub : K_w ⊆ U_preW := fun z hz => by
    refine ⟨⟨by nlinarith [hz.1], by linarith [hz.2.1], by linarith [hz.2.2]⟩, ?_⟩
    apply hW_sub
    refine ⟨swAlphaBody07TorusDockAModel t_p (Ψ_sq z), ⟨Ψ_sq z, ⟨?_, ?_, ?_⟩, rfl⟩, rfl⟩
    · change |z 0| ≤ lam / 4; nlinarith [hz.1]
    · change |z 1| ≤ 3 / 4; linarith [hz.2.1]
    · have hs : euc4SndCLM (Ψ_sq z) = ρ_sq.toEquiv (euc4SndCLM z) := by ext i; fin_cases i <;> rfl
      rw [hs]; exact (hρ_le1 _).mpr hz.2.2
  obtain ⟨δ_w, hδw0, hδw_sub⟩ := hKw_cpt.exists_thickening_subset_open hUpreW_open hKw_sub
  let c_ex : ℝ := min (δ_w / 2) (1 / 2)
  have hcex0 : 0 < c_ex := lt_min (half_pos hδw0) (by norm_num)
  have hcex_lt1 : c_ex < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hcex_lt_δ : c_ex < δ_w := (min_le_left _ _).trans_lt (half_lt_self hδw0)
  obtain ⟨ρ_ex, _, _, hρex_lin, hρex_le1, hρex_lt2⟩ := swAlphaBody07_radialSqueeze2D hcex0 hcex_lt1
  have hUsub_open : IsOpen U_sub :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  let Ψ_ex : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 (WithLp.toLp 2 ![lam * z 0, z 1], ρ_ex.toEquiv (euc4SndCLM z))
  let Ψ_ex_inv : Euc4 → Euc4 := fun w =>
    euc2ProdToEuc4 (WithLp.toLp 2 ![lam⁻¹ * w 0, w 1], ρ_ex.toEquiv.symm (euc4SndCLM w))
  let Φ_sub : Euc4 → M := Φ_sq ∘ Ψ_ex
  have hcoord (i : Fin 4) : ContDiff ℝ ∞ (fun z : Euc4 => z i) := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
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
  have hΨex_left : Function.LeftInverse Ψ_ex_inv Ψ_ex := fun z => by
    have hs : euc4SndCLM (Ψ_ex z) = ρ_ex.toEquiv (euc4SndCLM z) := by ext i; fin_cases i <;> rfl
    dsimp only [Ψ_ex_inv]; rw [hs, show Ψ_ex z 0 = lam * z 0 from rfl, show Ψ_ex z 1 = z 1 from rfl,
      ρ_ex.toEquiv.symm_apply_apply, inv_mul_cancel_left₀ hlam0.ne']
    ext i; fin_cases i <;> rfl
  have hΨex_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ Ψ_ex z) := fun z => by
    have hcomp : fderiv ℝ Ψ_ex_inv (Ψ_ex z) ∘L fderiv ℝ Ψ_ex z = ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp z (hΨex_inv_cd.differentiable (by simp) _) (hΨex_cd.differentiable (by simp) z),
        show Ψ_ex_inv ∘ Ψ_ex = id from funext hΨex_left, fderiv_id]
    have hinj : Function.Injective (fderiv ℝ Ψ_ex z) :=
      Function.LeftInverse.injective fun v => by
        have := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v) hcomp; simpa using this
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  have hΨex_in : ∀ z ∈ U_sub, Ψ_ex z ∈ U_preW := fun z hz => by
    have h0 : |Ψ_ex z 0| ≤ lam * (3 / 16) := by
      change |lam * z 0| ≤ lam * (3 / 16)
      rw [abs_mul, abs_of_pos hlam0]; exact mul_le_mul_of_nonneg_left hz.1.le hlam0.le
    have h1 : |Ψ_ex z 1| ≤ 11 / 16 := hz.2.1.le
    have hs : euc4SndCLM (Ψ_ex z) = ρ_ex.toEquiv (euc4SndCLM z) := by ext i; fin_cases i <;> rfl
    have hvn : ‖euc4SndCLM (Ψ_ex z)‖ < 1 + c_ex := by rw [hs]; exact hρex_lt2 _ hz.2.2
    apply hδw_sub; rw [Metric.mem_thickening_iff]
    by_cases hle1 : ‖euc4SndCLM (Ψ_ex z)‖ ≤ 1
    · exact ⟨Ψ_ex z, ⟨h0, h1, hle1⟩, by simpa using hδw0⟩
    · have hgt1 : 1 < ‖euc4SndCLM (Ψ_ex z)‖ := not_le.mp hle1
      have hpos : 0 < ‖euc4SndCLM (Ψ_ex z)‖ := by linarith
      let w0 : Euc 2 := ‖euc4SndCLM (Ψ_ex z)‖⁻¹ • euc4SndCLM (Ψ_ex z)
      have hw0_n : ‖w0‖ = 1 := by rw [norm_smul, norm_inv, Real.norm_of_nonneg hpos.le, inv_mul_cancel₀ hpos.ne']
      let z_proj : Euc4 := euc2ProdToEuc4 (euc4FstCLM (Ψ_ex z), w0)
      have hdist : dist (Ψ_ex z) z_proj = ‖euc4SndCLM (Ψ_ex z)‖ - 1 := by
        rw [dist_eq_norm]
        have hdiff : Ψ_ex z - z_proj =
            euc2ProdToEuc4 (0, (1 - ‖euc4SndCLM (Ψ_ex z)‖⁻¹) • euc4SndCLM (Ψ_ex z)) := by
          ext i; fin_cases i <;> simp [z_proj, w0, euc2ProdToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod, sub_smul]
        rw [hdiff]
        have hn_euc : ∀ v : Euc 2, ‖euc2ProdToEuc4 (0, v)‖ = ‖v‖ := fun v => by
          have hsq : ‖euc2ProdToEuc4 (0, v)‖ ^ 2 = ‖v‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
            simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
          nlinarith [norm_nonneg (euc2ProdToEuc4 (0, v)), norm_nonneg v]
        rw [hn_euc, norm_smul, Real.norm_of_nonneg (by have : ‖euc4SndCLM (Ψ_ex z)‖⁻¹ < 1 := (inv_lt_one₀ hpos).mpr hgt1; linarith),
          sub_mul, one_mul, inv_mul_cancel₀ hpos.ne']
      exact ⟨z_proj, ⟨h0, h1, by rw [show euc4SndCLM z_proj = w0 by ext i; fin_cases i <;> rfl, hw0_n]⟩,
        by rw [hdist]; linarith⟩
  obtain ⟨_, hSub_cd, hSub_bij⟩ :=
    cdx25B2_precomp_regular hUsub_open hUbox_open hΦ_cd hΦ_bij hΨex_cd.contDiffOn (fun z _ => hΨex_bij z)
  have hSub_sub_inter : U_sub ⊆ U_sub ∩ Ψ_ex ⁻¹' U_box := fun z hz => ⟨hz, (hΨex_in z hz).1⟩
  have hΦsub_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_sub U_sub := hSub_cd.mono hSub_sub_inter
  have hΦsub_bij : ∀ z ∈ U_sub, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_sub z) ∘ Φ_sub) z) :=
    fun z hz => hSub_bij z (hSub_sub_inter hz)
  have hΦsub_inj : Set.InjOn Φ_sub U_sub := fun z₁ hz₁ z₂ hz₂ hEq =>
    hΨex_left.injective (hΦ_inj (hΨex_in z₁ hz₁).1 (hΨex_in z₂ hz₂).1 hEq)
  have hΦsub_mod : ∀ z ∈ U_sub,
      Φ_sub z ∈ (S1.t k).torusMap j '' modelPuncturedTorus4D ↔ ‖euc4SndCLM z‖ ≤ 1 := fun z hz => by
    change Φ_sq (Ψ_ex z) ∈ _ ↔ _
    rw [hMod_iff (Ψ_ex z) (hΨex_in z hz).1,
      show euc4SndCLM (Ψ_ex z) = ρ_ex.toEquiv (euc4SndCLM z) by ext i; fin_cases i <;> rfl, hρex_le1]
  have hΦsub_eval : ∀ (s₁ s₂ r_v : ℝ) (u : Euc 2), 3 / 4 ≤ r_v → ‖u‖ = 1 →
      Φ_sub (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u)) =
        (S1.t k).torusMap j (torusThickMap (rotAngle2D (lam * s₁) θ_p.1) (rotAngle2D s₂ torusAntiE0)
          ((1 + (c_sq * c_ex) * (r_v - 1)) • u)) := fun s₁ s₂ r_v u hr hu => by
    change (S1.t k).torusMap j (torusThickMap _ _ _) = _
    congr 1
    have hrot : rotAngle2D (t_p + lam * s₁) torusBaseE0 = rotAngle2D (lam * s₁) θ_p.1 := by
      ext i; fin_cases i <;> simp [θ_p, rotAngle2D, Real.cos_add, Real.sin_add] <;> ring
    have h2 : euc4SndCLM (Ψ_sq (Ψ_ex (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u)))) =
        (1 + (c_sq * c_ex) * (r_v - 1)) • u := by
      have hs0 : euc4SndCLM (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u)) = r_v • u := by
        ext i; fin_cases i <;> rfl
      have hs1 : euc4SndCLM (Ψ_ex (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u))) = ρ_ex.toEquiv (r_v • u) := by
        dsimp only [Ψ_ex]; rw [hs0]; ext i; fin_cases i <;> rfl
      have hs2 : euc4SndCLM (Ψ_sq (Ψ_ex (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u)))) =
          ρ_sq.toEquiv (ρ_ex.toEquiv (r_v • u)) := by
        dsimp only [Ψ_sq]; rw [hs1]; ext i; fin_cases i <;> rfl
      rw [hs2, hρex_lin r_v u hr hu,
        hρ_lin (1 + c_ex * (r_v - 1)) u (by nlinarith [hcex0, hcex_lt1]) hu]
      congr 1; ring
    rw [show (Ψ_sq (Ψ_ex (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u)))) 0 = lam * s₁ from rfl,
      show (Ψ_sq (Ψ_ex (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u)))) 1 = s₂ from rfl, h2, hrot]
  let V_entry : Set Euc4 :=
    {z : Euc4 | |z 0| < 1 / 16 ∧ |z 1| < 1 / 16 ∧ 1 / 2 < z 2 ∧ z 2 < 9 / 8 ∧ |z 3| < 1 / 16}
  have hVe_open : IsOpen V_entry :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const).inter
        ((isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous).inter
          ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous continuous_const).inter
            (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.abs continuous_const))))
  have hVe_sub : V_entry ⊆ U_sub := fun z hz => by
    refine ⟨hz.1.trans (by norm_num), hz.2.1.trans (by norm_num), ?_⟩
    have hsq := swAlphaBody10_euc4Snd_norm_sq z
    have h3 : (z 3) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 3), hz.2.2.2.2]
    nlinarith [norm_nonneg (euc4SndCLM z), hz.2.2.1, hz.2.2.2.1]
  refine ⟨c_sq * c_ex, Φ_sub, Φ_sub '' V_entry, mul_pos hcsq0 hcex0, by nlinarith,
    hΦsub_cd, hΦsub_bij, hΦsub_inj,
    by rintro _ ⟨z, hz, rfl⟩; exact (hΨex_in z hz).2,
    hDisj_v6.mono_left (by rintro _ ⟨z, hz, rfl⟩; exact ⟨Ψ_ex z, (hΨex_in z hz).1, rfl⟩),
    hΦsub_mod, hΦsub_eval,
    swAlphaBody10_isOpen_image_of_bijective_fderiv hUsub_open hVe_open hVe_sub hΦsub_cd hΦsub_bij,
    Set.image_mono hVe_sub, ?_, ?_⟩
  · refine ⟨WithLp.toLp 2 ![(0 : ℝ), 0, 1, 0], by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> norm_num, ?_⟩
    have h0 : (WithLp.toLp 2 ![(0 : ℝ), 0, 1, 0] : Euc4) =
        euc2ProdToEuc4 (WithLp.toLp 2 ![0, 0], (1 : ℝ) • torusBaseE0) := by
      ext i; fin_cases i <;> simp [euc2ProdToEuc4, torusBaseE0]
    rw [h0, hΦsub_eval 0 0 1 torusBaseE0 (by norm_num) norm_torusBaseE0]
    congr 1; simp [torusBasisAMap, att_p, rotAngle2D]
  · rintro m_arr ⟨z_arr, hzV, rfl⟩ hnotT
    have hnorm : 1 < ‖euc4SndCLM z_arr‖ :=
      lt_of_not_ge fun hle => hnotT ((hΦsub_mod z_arr (hVe_sub hzV)).mpr hle)
    obtain ⟨B_seam, K_seam, Ψ_seam, hBs_open, hKs_cpt, hBK, hKs_sub, hΨs_fix, hΨs_hit⟩ :=
      swAlphaBody10_euc4_fourAxis_seamDiffeo z_arr hzV.1 hzV.2.1 hzV.2.2.1 hzV.2.2.2.1 hzV.2.2.2.2 hnorm
    have hKs_U : K_seam ⊆ U_sub := fun z hz => ⟨(hKs_sub hz).1, (hKs_sub hz).2.1, (hKs_sub hz).2.2.1⟩
    obtain ⟨Φ_seam, hSeam_on_K, hSeam_fix, hSeam_maps⟩ :=
      exists_smoothDiffeo4D_of_compact_supported hUsub_open hBs_open hKs_cpt hBK hKs_U
        hΦsub_cd hΦsub_bij hΦsub_inj Ψ_seam hΨs_fix
    have hSeam_on_U : ∀ z ∈ U_sub, Φ_seam (Φ_sub z) = Φ_sub (Ψ_seam.toEquiv z) := fun z hz => by
      by_cases hzB : z ∈ B_seam
      · exact hSeam_on_K z (hBK hzB)
      · rw [hΨs_fix z hzB]
        exact hSeam_fix (Φ_sub z) fun ⟨w, hwB, hEq⟩ => hzB (hΦsub_inj hz (hKs_U (hBK hwB)) hEq.symm ▸ hwB)
    refine ⟨Φ_sub '' K_seam, Φ_seam, hKs_cpt.image_of_continuousOn (hΦsub_cd.continuousOn.mono hKs_U),
      Set.image_mono hKs_U,
      Set.disjoint_left.mpr fun _ ⟨z, hzK, hEq⟩ hmod => by
        rw [← hEq] at hmod; linarith [(hΦsub_mod z (hKs_U hzK)).mp hmod, (hKs_sub hzK).2.2.2],
      fun m hm => hSeam_fix m fun hB => hm (Set.image_mono hBK hB),
      fun m ⟨z, hzK, hEq⟩ => by
        rw [← hEq]
        by_cases hzB : z ∈ B_seam
        · exact Set.image_mono hBK (hSeam_maps ⟨z, hzB, rfl⟩)
        · rw [hSeam_fix _ fun ⟨w, hwB, hwEq⟩ => hzB (hΦsub_inj (hKs_U hzK) (hKs_U (hBK hwB)) hwEq.symm ▸ hwB)]
          exact ⟨z, hzK, rfl⟩,
      by rw [hSeam_on_U z_arr (hVe_sub hzV), hΨs_hit]⟩

/-- **Simultaneous Caller-Angled Regular A-Partner Docking Charts + Open Collar Entries + Seams**:
Accepts ANY caller-supplied pairwise-disjoint angle family `(t_p, lam)` (plugging
`Sub24Seal_10.sub24Seal10_simultaneous_monotone_dockAngles` in verbatim!) across any finite-per-torus
A-partner index family `J_A`, and produces globally **pairwise-disjoint, locally finite,
`v6StepDKbB Qv`-clear** `Φ_sub p '' U_sub ⊆ W_req p` with full `SwBBPush_07`/`SwMultiGlue_04`
regularity fields, open `U_entry p`, and exact `T_y`-clear seam diffeomorphisms `Φ_seam p`! -/
theorem swAlphaBody10_simultaneous_parA_regularDocks_entryNhds_and_seams
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z : Set M}
    (hClear : P1AStage4Stage1Clear ε Z S1)
    (hExt : V0Stage1ExtClear S1)
    {J_A : Type} (tor_of : J_A → Σ k : Qv.Q.S.κ, Fin (S1.C k).g)
    (hpar_of : ∀ p : J_A, S1.isParTorus (tor_of p).1 (tor_of p).2)
    (hFinTor : ∀ t, {p : J_A | tor_of p = t}.Finite)
    (t_p lam : J_A → ℝ)
    (htp_lo : ∀ p, -(Real.pi / 2) + 1 / 4 ≤ t_p p) (htp_hi : ∀ p, t_p p ≤ -(1 / 4))
    (hlam0 : ∀ p, 0 < lam p) (hlam_le : ∀ p, lam p ≤ 1 / 4)
    (hAng_disj : ∀ p q : J_A, p ≠ q → tor_of p = tor_of q →
      Disjoint (Set.Icc (t_p p - lam p / 4) (t_p p + lam p / 4))
        (Set.Icc (t_p q - lam q / 4) (t_p q + lam q / 4)))
    (W_req : J_A → Set M) (hW_open : ∀ p, IsOpen (W_req p))
    (hW_sub : ∀ p, swAlphaBody08TorusWedgeA Qv hLift S1 (tor_of p).1 (tor_of p).2 (t_p p) (lam p) ⊆ W_req p) :
    let U_sub : Set Euc4 := {z : Euc4 | |z 0| < 3 / 16 ∧ |z 1| < 11 / 16 ∧ ‖euc4SndCLM z‖ < 2}
    ∃ (c_tot : J_A → ℝ) (Φ_sub : J_A → Euc4 → M) (U_entry : J_A → Set M),
      (∀ p, 0 < c_tot p ∧ c_tot p ≤ 1 / 16) ∧
      (∀ p, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ_sub p) U_sub) ∧
      (∀ p, ∀ z ∈ U_sub, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_sub p z) ∘ Φ_sub p) z)) ∧
      (∀ p, Set.InjOn (Φ_sub p) U_sub) ∧
      (∀ p, Φ_sub p '' U_sub ⊆ W_req p) ∧
      Pairwise (Disjoint on fun p : J_A => Φ_sub p '' U_sub) ∧
      LocallyFinite (fun p : J_A => Φ_sub p '' U_sub) ∧
      (∀ p, Disjoint (Φ_sub p '' U_sub) (v6StepDKbB Qv)) ∧
      (∀ p, ∀ z ∈ U_sub, Φ_sub p z ∈ (S1.t (tor_of p).1).torusMap (tor_of p).2 '' modelPuncturedTorus4D ↔
        ‖euc4SndCLM z‖ ≤ 1) ∧
      (∀ p (s₁ s₂ r_v : ℝ) (u : Euc 2), 3 / 4 ≤ r_v → ‖u‖ = 1 →
        Φ_sub p (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u)) =
          (S1.t (tor_of p).1).torusMap (tor_of p).2 (torusThickMap
            (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0)) (rotAngle2D s₂ torusAntiE0)
            ((1 + c_tot p * (r_v - 1)) • u))) ∧
      (∀ p, IsOpen (U_entry p) ∧ U_entry p ⊆ Φ_sub p '' U_sub) ∧
      (∀ p,
        let θ_p : BoundaryS1 := ⟨rotAngle2D (t_p p) torusBaseE0, by
          rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusBaseE0]⟩
        (S1.t (tor_of p).1).torusMap (tor_of p).2
          (torusBasisAMap ⟨(⟨θ_p.1, Metric.sphere_subset_closedBall θ_p.2⟩,
            ⟨0, mem_closedBall_self zero_le_one⟩), θ_p.2⟩) ∈ U_entry p) ∧
      (∀ p, ∀ m_arr ∈ U_entry p,
        m_arr ∉ (S1.t (tor_of p).1).torusMap (tor_of p).2 '' modelPuncturedTorus4D →
        ∃ (S_seam : Set M) (Φ_seam : SmoothDiffeo4D M),
          IsCompact S_seam ∧ S_seam ⊆ Φ_sub p '' U_sub ∧
          Disjoint S_seam ((S1.t (tor_of p).1).torusMap (tor_of p).2 '' modelPuncturedTorus4D) ∧
          (∀ m : M, m ∉ S_seam → Φ_seam m = m) ∧
          MapsTo Φ_seam S_seam S_seam ∧
          Φ_seam m_arr = Φ_sub p (WithLp.toLp 2 ![0, 0, 9 / 8, 0])) := by
  classical
  intro U_sub
  let K_w (p : J_A) : Set M := swAlphaBody08TorusWedgeA Qv hLift S1 (tor_of p).1 (tor_of p).2 (t_p p) (lam p)
  have hMod_sub (t lam' : ℝ) : swAlphaBody07TorusDockAModel t ''
      {z : Euc4 | |z 0| ≤ lam' / 4 ∧ |z 1| ≤ 3 / 4 ∧ ‖euc4SndCLM z‖ ≤ 1} ⊆ modelPuncturedTorus4D := by
    rintro _ ⟨z, hz, rfl⟩
    let θ : BoundaryS1 := ⟨rotAngle2D (t + z 0) torusBaseE0, by rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusBaseE0]⟩
    let φ : BoundaryS1 := ⟨rotAngle2D (z 1) torusAntiE0, by rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusAntiE0]⟩
    refine ⟨((θ, φ), ⟨euc4SndCLM z, mem_closedBall_zero_iff.mpr hz.2.2⟩), ⟨?_, Set.mem_univ _⟩, rfl⟩
    have hcos : (1 / 2 : ℝ) < Real.cos (z 1) := by
      have h1 := Real.one_sub_sq_div_two_le_cos (x := z 1)
      have h2 : (z 1) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 1), hz.2.1]
      linarith
    have h0 : ((φ : Euc 2) - torusBaseE0) 0 = -Real.cos (z 1) - 1 := by simp [φ, rotAngle2D, torusAntiE0, torusBaseE0]
    have hsq := EuclideanSpace.norm_sq_eq ((φ : Euc 2) - torusBaseE0)
    rw [Fin.sum_univ_two, h0] at hsq; simp only [Real.norm_eq_abs, sq_abs] at hsq
    change (1 / 16 : ℝ) ≤ ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2
    nlinarith [sq_nonneg (((φ : Euc 2) - torusBaseE0) 1), sq_nonneg ‖(θ : Euc 2) - torusBaseE0‖]
  have hKw_sub_tor (p : J_A) : K_w p ⊆ (S1.t (tor_of p).1).torusMap (tor_of p).2 '' modelPuncturedTorus4D :=
    Set.image_mono (hMod_sub (t_p p) (lam p))
  have hKw_cl (p : J_A) : IsClosed (K_w p) := by
    let K0 : Set Euc4 := {z : Euc4 | |z 0| ≤ lam p / 4 ∧ |z 1| ≤ 3 / 4 ∧ ‖euc4SndCLM z‖ ≤ 1}
    have hK0_cl : IsClosed K0 :=
      (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
        ((isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const).inter
          (isClosed_le euc4SndCLM.continuous.norm continuous_const))
    have hK0_cpt : IsCompact K0 := by
      refine (isCompact_closedBall (0 : Euc4) 2).of_isClosed_subset hK0_cl fun z hz => ?_
      rw [mem_closedBall_zero_iff]
      have hsq : ‖z‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 + ‖euc4SndCLM z‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, swAlphaBody10_euc4Snd_norm_sq]
        simp [Real.norm_eq_abs, sq_abs]; ring
      have h0 : (z 0) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 0), hz.1, hlam_le p]
      have h1 : (z 1) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 1), hz.2.1]
      have h2 : ‖euc4SndCLM z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (euc4SndCLM z), hz.2.2]
      nlinarith [norm_nonneg z]
    have hcd : ContDiff ℝ ∞ (swAlphaBody07TorusDockAModel (t_p p)) := by
      have hc (i : Fin 4) : ContDiff ℝ ∞ (fun z : Euc4 => z i) := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
      have hrot : ∀ (α : Euc4 → ℝ) (u₀ : Euc 2), ContDiff ℝ ∞ α →
          ContDiff ℝ ∞ (fun z : Euc4 => rotAngle2D (α z) u₀) := fun α u₀ hα => by
        have hEq : (fun z : Euc4 => rotAngle2D (α z) u₀) = fun z =>
            (EuclideanSpace.equiv (Fin 2) ℝ).symm
              ![Real.cos (α z) * u₀ 0 - Real.sin (α z) * u₀ 1,
                Real.sin (α z) * u₀ 0 + Real.cos (α z) * u₀ 1] := by funext z; ext i; fin_cases i <;> rfl
        rw [hEq]
        exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.contDiff.comp
          (contDiff_pi.mpr fun i => by
            fin_cases i
            · exact ((Real.contDiff_cos.comp hα).mul contDiff_const).sub ((Real.contDiff_sin.comp hα).mul contDiff_const)
            · exact ((Real.contDiff_sin.comp hα).mul contDiff_const).add ((Real.contDiff_cos.comp hα).mul contDiff_const))
      unfold swAlphaBody07TorusDockAModel torusThickMap
      exact euc2ProdToEuc4CLM.contDiff.comp
        (((contDiff_const.add (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp
            euc4SndCLM.contDiff))).smul (hrot (fun z => t_p p + z 0) torusBaseE0 (contDiff_const.add (hc 0)))).prodMk
         ((contDiff_const.add (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp
            euc4SndCLM.contDiff))).smul (hrot (fun z => z 1) torusAntiE0 (hc 1))))
    exact ((hK0_cpt.image hcd.continuous).image_of_continuousOn
      (((S1.t (tor_of p).1).htor_cd (tor_of p).2).continuousOn.mono
        ((hMod_sub (t_p p) (lam p)).trans ((S1.t (tor_of p).1).htor_dom (tor_of p).2)))).isClosed
  have hKw_pw : Pairwise (Disjoint on K_w) := by
    intro p q hpq
    by_cases hk : (tor_of p).1 = (tor_of q).1
    · by_cases ht : tor_of p = tor_of q
      · change Disjoint (K_w p) (K_w q); rw [Set.disjoint_left]
        rintro _ ⟨_, ⟨z₁, hz₁, rfl⟩, rfl⟩ ⟨_, ⟨z₂, hz₂, rfl⟩, hEqM⟩
        have hEqM' : (S1.t (tor_of p).1).torusMap (tor_of p).2 (swAlphaBody07TorusDockAModel (t_p p) z₁) =
            (S1.t (tor_of p).1).torusMap (tor_of p).2 (swAlphaBody07TorusDockAModel (t_p q) z₂) := by
          have hfn : ∀ {t₁ t₂ : Σ k : Qv.Q.S.κ, Fin (S1.C k).g} (_ : t₁ = t₂) {u₁ u₂ : Euc4},
              (S1.t t₁.1).torusMap t₁.2 u₁ = (S1.t t₂.1).torusMap t₂.2 u₂ →
              (S1.t t₁.1).torusMap t₁.2 u₁ = (S1.t t₁.1).torusMap t₁.2 u₂ := by
            rintro t _ rfl _ _ h; exact h
          exact hfn ht hEqM.symm
        have hmod := (S1.t (tor_of p).1).htor_inj (tor_of p).2
          (hMod_sub (t_p p) (lam p) ⟨z₁, hz₁, rfl⟩) (hMod_sub (t_p q) (lam q) ⟨z₂, hz₂, rfl⟩) hEqM'
        have hv01 : |euc4SndCLM z₁ 0| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM z₁) 0).trans hz₁.2.2).trans_lt (by norm_num)
        have hv11 : |euc4SndCLM z₁ 1| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM z₁) 1).trans hz₁.2.2).trans_lt (by norm_num)
        have hv02 : |euc4SndCLM z₂ 0| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM z₂) 0).trans hz₂.2.2).trans_lt (by norm_num)
        have hv12 : |euc4SndCLM z₂ 1| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM z₂) 1).trans hz₂.2.2).trans_lt (by norm_num)
        have hθ1n : ‖rotAngle2D (t_p p + z₁ 0) torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
        have hφ1n : ‖rotAngle2D (z₁ 1) torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
        have hθ2n : ‖rotAngle2D (t_p q + z₂ 0) torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
        have hφ2n : ‖rotAngle2D (z₂ 1) torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
        obtain ⟨hθ1, _, _, _⟩ := torusThickInv_leftInverse_open hθ1n hφ1n hv01 hv11
        obtain ⟨hθ2, _, _, _⟩ := torusThickInv_leftInverse_open hθ2n hφ2n hv02 hv12
        have hrot_eq : rotAngle2D (t_p p + z₁ 0) torusBaseE0 = rotAngle2D (t_p q + z₂ 0) torusBaseE0 := by
          have := congrArg torusThickInvTheta hmod; dsimp only [swAlphaBody07TorusDockAModel] at this
          rwa [hθ1, hθ2] at this
        have hsin : Real.sin (t_p p + z₁ 0) = Real.sin (t_p q + z₂ 0) := by
          simpa [rotAngle2D, torusBaseE0] using congrArg (fun u : Euc 2 => u 1) hrot_eq
        have hAng : t_p p + z₁ 0 = t_p q + z₂ 0 := Real.strictMonoOn_sin.injOn
          ⟨by linarith [htp_lo p, (abs_le.mp hz₁.1).1, hlam_le p],
           by linarith [htp_hi p, (abs_le.mp hz₁.1).2, hlam_le p, Real.pi_gt_three]⟩
          ⟨by linarith [htp_lo q, (abs_le.mp hz₂.1).1, hlam_le q],
           by linarith [htp_hi q, (abs_le.mp hz₂.1).2, hlam_le q, Real.pi_gt_three]⟩ hsin
        have hp_mem : t_p p + z₁ 0 ∈ Set.Icc (t_p p - lam p / 4) (t_p p + lam p / 4) :=
          ⟨by linarith [(abs_le.mp hz₁.1).1], by linarith [(abs_le.mp hz₁.1).2]⟩
        have hq_mem : t_p p + z₁ 0 ∈ Set.Icc (t_p q - lam q / 4) (t_p q + lam q / 4) := by
          rw [hAng]; exact ⟨by linarith [(abs_le.mp hz₂.1).1], by linarith [(abs_le.mp hz₂.1).2]⟩
        exact Set.disjoint_left.mp (hAng_disj p q hpq ht) hp_mem hq_mem
      · have hdisj_k : ∀ {k₁ k₂ : Qv.Q.S.κ} (j₁ : Fin (S1.C k₁).g) (j₂ : Fin (S1.C k₂).g),
            k₁ = k₂ → (⟨k₁, j₁⟩ : Σ k, Fin (S1.C k).g) ≠ ⟨k₂, j₂⟩ →
            Disjoint ((S1.t k₁).torusMap j₁ '' modelPuncturedTorus4D)
              ((S1.t k₂).torusMap j₂ '' modelPuncturedTorus4D) := by
          rintro k _ j₁ j₂ rfl hne; exact (S1.t k).htor_pw fun h => hne (by rw [h])
        exact (hdisj_k (tor_of p).2 (tor_of q).2 hk ht).mono (hKw_sub_tor p) (hKw_sub_tor q)
    · exact (S1.torus_pw_cross hk).mono
        ((hKw_sub_tor p).trans (Set.subset_iUnion (fun j => (S1.t (tor_of p).1).torusMap j '' modelPuncturedTorus4D) (tor_of p).2))
        ((hKw_sub_tor q).trans (Set.subset_iUnion (fun j => (S1.t (tor_of q).1).torusMap j '' modelPuncturedTorus4D) (tor_of q).2))
  choose N hN_open hN_sub hN_diam using fun k : Qv.Q.S.κ =>
    s2b_exists_open_nhd_controlDiam P.continuous_r
      (S1.T k).stage.toThickened.isCompact_thickening (S1.stage1_small_capSep k)
  have hN_lf : LocallyFinite N :=
    swarmW14_locallyFinite_of_hasControlDiameter_and_meet P.continuous_r P.proper_r
      (s2b_stage1_thickening_lf S1)
      (fun k => by
        obtain ⟨y, hy⟩ := SwarmV5.swarmGuide_boundary_range_nonempty (Qv.Q.S.b_W k)
        exact ⟨y, hN_sub k ((S1.T k).stage.toThickened.bdry_subset hy),
          (S1.T k).stage.toThickened.bdry_subset hy⟩) hN_diam
  have hFin_k (k : Qv.Q.S.κ) : {p : J_A | (tor_of p).1 = k}.Finite := by
    have hEq : {p : J_A | (tor_of p).1 = k} = ⋃ j : Fin (S1.C k).g, {p : J_A | tor_of p = ⟨k, j⟩} := by
      ext p; simp only [mem_ofPred_eq, mem_iUnion]
      exact ⟨fun h => ⟨h ▸ (tor_of p).2, Sigma.ext h (by cases h; rfl)⟩, fun ⟨j, hj⟩ => by rw [hj]⟩
    rw [hEq]; exact Set.finite_iUnion fun j => hFinTor ⟨k, j⟩
  have hN_pull_lf : LocallyFinite (fun p : J_A => N (tor_of p).1) := fun x => by
    obtain ⟨U, hUx, hFin⟩ := hN_lf x
    exact ⟨U, hUx, (hFin.biUnion fun k _ => hFin_k k).subset fun p hp => Set.mem_biUnion hp rfl⟩
  have hKw_sub_N (p : J_A) : K_w p ⊆ N (tor_of p).1 :=
    (hKw_sub_tor p).trans ((Set.subset_iUnion (fun j => (S1.t (tor_of p).1).torusMap j '' modelPuncturedTorus4D) (tor_of p).2).trans
      (subset_union_right.trans (by rw [← S1.stage1_thickening_eq (tor_of p).1]; exact hN_sub (tor_of p).1)))
  obtain ⟨V_sep, hVsep_open, hVsep_sub, hVsep_pw⟩ :=
    swRSplice_pairwise_disjoint_open_nhds hKw_cl hKw_pw (hN_pull_lf.subset hKw_sub_N)
  have hOne (p : J_A) := by
    have hpar := hpar_of p
    rcases hk : S1.kind (tor_of p).1 (tor_of p).2 with _ | ⟨l, sgn, α, ρ, hα, hρ, hρ', hA, hB⟩
    · simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk] at hpar
    · exact swAlphaBody10_parA_regularDock_entryNhds_and_seam Qv hLift hCorner_pw S1
        (tor_of p).1 (tor_of p).2 l sgn hk hClear hExt (htp_lo p) (htp_hi p) (hlam0 p)
        ((hlam_le p).trans (by norm_num))
        (((hVsep_open p).inter (hW_open p)).inter (hN_open (tor_of p).1))
        (Set.subset_inter (Set.subset_inter (hVsep_sub p) (hW_sub p)) (hKw_sub_N p))
  choose c_tot Φ_sub U_entry hc0 hc16 hcd hbij hinj hsub hdv6 hmod heval hUe_op hUe_sub hAtt hSeam using hOne
  exact ⟨c_tot, Φ_sub, U_entry, fun p => ⟨hc0 p, hc16 p⟩, hcd, hbij, hinj,
    fun p => (hsub p).trans (inter_subset_left.trans inter_subset_right),
    fun p q hpq => (hVsep_pw hpq).mono ((hsub p).trans (inter_subset_left.trans inter_subset_left))
      ((hsub q).trans (inter_subset_left.trans inter_subset_left)),
    hN_pull_lf.subset fun p => (hsub p).trans inter_subset_right,
    hdv6, hmod, heval, fun p => ⟨hUe_op p, hUe_sub p⟩, hAtt, hSeam⟩

end RegularAPartnerDocksAndSeams

#print axioms swAlphaBody10_euc4_fourAxis_seamDiffeo
#print axioms swAlphaBody10_parA_regularDock_entryNhds_and_seam
#print axioms swAlphaBody10_simultaneous_parA_regularDocks_entryNhds_and_seams

end Poincare4DModern.Core
