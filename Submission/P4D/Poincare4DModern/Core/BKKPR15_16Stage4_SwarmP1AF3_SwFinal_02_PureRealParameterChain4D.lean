/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1LinkA_01A_MasterChartAndStretch4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Final Endgame Pure-Real Quantitative Parameter Chain (`SwFinal_02`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_02_PureRealParameterChain4D`)

Zero-geometry, pure-real (`≤18 KB`) quantitative existence theorems simultaneously discharging ALL
numeric inequalities across Groups A–F of the 45-field `Sub24_08F3` / `SwFinal_00` supply ledger:
1. `swFinal02_multiP_sourceRadiusChain`: `0 < R_src < r_c < 1`, crossing balls `‖u₀ i‖ + 2*a i < r_c`,
   and `n + n` (`2n`) flank punctures `(u_p, δ, ε_p)` with `ε_p = 1/512 ≤ 1/2`,
   `‖u_p j‖ + (1 + ε_p j) * δ j < R_src`, and pairwise collar separation;
2. `swFinal02_angularSepChain` & `swFinal02_angleRange_AB`: separated `(t_p, lam)` in ANY `[lo, hi]`
   satisfying `lam i ≤ min (1/4) (lam_cap i)` and `lam i / 4 + lam j / 4 < |t_p i - t_p j|` (`hAngSep`)
   plus `SwP1Wire_03/03B` A/B angle bounds (`[-5/8, -1/4]` & `[-5/4, -3/4]`);
3. `swFinal02_radialDockAndShellChain`: `c_tot ≤ 1/16`, `scale_out ≤ 1/8192`, `R_v ± 2*δ_eff ∈ (1, 9/8)`,
   `1 < R_lo < R_hi < min (9/8) R_hi_cap`, `ρ_eff ≤ ρ_cap_in`, and `3/2`-annulus / `67/64` shell bounds;
4. `swFinal02_donorOffsetAndPoleChain`: `r_thr < r_res < 1/4`, `ρ_user ≤ 1/32`, `cut_extra ≤ 1/200`,
   nested disjoint donor shells `α i ≤ 1/200`, `w i ≤ α i / 8`, `r_donor = 1/4`, `d_thin = 1/2`, `s_out = 3/2`,
   and pole-cap threshold `ρ_cap`;
5. `swFinal02_roomRadiusChain`: metric room radii `r_room i` clearing obstacle margins `m_obs i`,
   diameter budgets `2 * r_room i < B_diam i`, and pairwise separation `r_room i + r_room j < d_sep i j`;
6. `SwFinal02ParamBundle` & `swFinal02_exists_master_pureReal_paramChain`: single unified existence
   theorem assembling all 5 chains simultaneously for direct import by Groups A–F.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Function

private lemma swFinal02_norm_e1 (t : ℝ) :
    ‖(WithLp.toLp 2 ![0, t] : EuclideanSpace ℝ (Fin 2))‖ = |t| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, abs_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, sq_abs, Real.sqrt_sq_eq_abs]

/-! ## 1. Multi-`p` Source-Cap Crossing Balls & `2n` Flank Puncture Chain (`Group A`, Ledger `#1–#10`) -/

/-- Pure-real existence of `0 < R_src < r_c < 1`, crossing radii `a i`, and `n + n` (`2n`) flank
puncture disks `(u_p, δ, ε_p)` (`ε_p = 1/512 ≤ 1/2`) simultaneously satisfying `SwMultiGlue_05`
and `Sub24_08F3` (`hRsrc0`, `hRsrc1`, `hδ0`, `hε0`, `hε_le`, `hu_col_in`, `hu_col_disj`). -/
theorem swFinal02_multiP_sourceRadiusChain
    {n : ℕ} {r_c : ℝ} (hrc0 : 0 < r_c) (hrc1 : r_c < 1)
    (u₀ : Fin n → EuclideanSpace ℝ (Fin 2))
    (hu_in : ∀ i, ‖u₀ i‖ < r_c) (hu_inj : Function.Injective u₀)
    (a_cap : Fin n → ℝ) (hacap : ∀ i, 0 < a_cap i) :
    ∃ (R_src : ℝ) (a : Fin n → ℝ)
      (u_p : Fin (n + n) → EuclideanSpace ℝ (Fin 2)) (δ ε_p : Fin (n + n) → ℝ),
      0 < R_src ∧ R_src < r_c ∧ R_src < 1 ∧
      (∀ i, 0 < a i ∧ a i ≤ a_cap i ∧ ‖u₀ i‖ + 2 * a i < R_src ∧ ‖u₀ i‖ + 2 * a i < r_c) ∧
      Pairwise (fun i j : Fin n =>
        Disjoint (Metric.ball (u₀ i) (2 * a i)) (Metric.ball (u₀ j) (2 * a j))) ∧
      (∀ j : Fin (n + n), 0 < δ j ∧ 0 < ε_p j ∧ ε_p j ≤ 1 / 2) ∧
      (∀ j : Fin (n + n), ‖u_p j‖ + (1 + ε_p j) * δ j < R_src) ∧
      Pairwise (fun j₁ j₂ : Fin (n + n) =>
        (1 + ε_p j₁) * δ j₁ + (1 + ε_p j₂) * δ j₂ < ‖u_p j₁ - u_p j₂‖) ∧
      (∀ j : Fin (n + n), Metric.closedBall (u_p j) ((1 + ε_p j) * δ j) ⊆ Metric.ball 0 R_src) := by
  classical
  let R_src : ℝ :=
    if h : (Finset.univ : Finset (Fin n)).Nonempty then
      (Finset.univ.sup' h (fun i => ‖u₀ i‖) + r_c) / 2
    else r_c / 2
  have hRsrc_pos : 0 < R_src := by
    dsimp only [R_src]
    by_cases h : (Finset.univ : Finset (Fin n)).Nonempty
    · simp only [h, ↓reduceDIte]
      have ⟨i₀, hi₀⟩ := h
      have hnn : 0 ≤ Finset.univ.sup' h (fun i => ‖u₀ i‖) :=
        (norm_nonneg (u₀ i₀)).trans (Finset.le_sup' (fun i => ‖u₀ i‖) hi₀)
      linarith
    · simp only [h, ↓reduceDIte]; linarith
  have hRsrc_lt : R_src < r_c := by
    dsimp only [R_src]
    by_cases h : (Finset.univ : Finset (Fin n)).Nonempty
    · simp only [h, ↓reduceDIte]
      have hsup : Finset.univ.sup' h (fun i => ‖u₀ i‖) < r_c :=
        (Finset.sup'_lt_iff h).mpr fun i _ => hu_in i
      linarith
    · simp only [h, ↓reduceDIte]; linarith
  have hu_lt_Rsrc (i : Fin n) : ‖u₀ i‖ < R_src := by
    have h : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i, Finset.mem_univ i⟩
    have hle : ‖u₀ i‖ ≤ Finset.univ.sup' h (fun k => ‖u₀ k‖) :=
      Finset.le_sup' (fun k => ‖u₀ k‖) (Finset.mem_univ i)
    have hsup : Finset.univ.sup' h (fun k => ‖u₀ k‖) < r_c :=
      (Finset.sup'_lt_iff h).mpr fun k _ => hu_in k
    dsimp only [R_src]; simp only [h, ↓reduceDIte]; linarith
  let sep_i : Fin n → ℝ := fun i =>
    if h : (Finset.univ.erase i).Nonempty then
      (Finset.univ.erase i).inf' h (fun k => ‖u₀ i - u₀ k‖)
    else 1
  have hsep_pos (i : Fin n) : 0 < sep_i i := by
    dsimp only [sep_i]
    by_cases h : (Finset.univ.erase i).Nonempty
    · simp only [h, ↓reduceDIte]
      exact (Finset.lt_inf'_iff h).mpr fun k hk =>
        norm_sub_pos_iff.mpr fun heq => (Finset.ne_of_mem_erase hk) (hu_inj heq).symm
    · simp only [h, ↓reduceDIte]; norm_num
  have hsep_le {i j : Fin n} (hne : i ≠ j) : sep_i i ≤ ‖u₀ i - u₀ j‖ := by
    have hmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j⟩
    have hne' : (Finset.univ.erase i).Nonempty := ⟨j, hmem⟩
    dsimp only [sep_i]; simp only [hne', ↓reduceDIte]
    exact Finset.inf'_le (fun k => ‖u₀ i - u₀ k‖) hmem
  let a : Fin n → ℝ := fun i => min (a_cap i) (min ((R_src - ‖u₀ i‖) / 4) (sep_i i / 6))
  have ha_pos (i : Fin n) : 0 < a i :=
    lt_min (hacap i) (lt_min (div_pos (sub_pos.mpr (hu_lt_Rsrc i)) (by norm_num))
      (div_pos (hsep_pos i) (by norm_num)))
  have ha_in (i : Fin n) : ‖u₀ i‖ + 2 * a i < R_src := by
    have h1 : a i ≤ (R_src - ‖u₀ i‖) / 4 := (min_le_right _ _).trans (min_le_left _ _)
    linarith [hu_lt_Rsrc i]
  have ha_sep {i j : Fin n} (hne : i ≠ j) : 2 * a i + 2 * a j < ‖u₀ i - u₀ j‖ := by
    have h1 : a i ≤ sep_i i / 6 := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : a j ≤ sep_i j / 6 := (min_le_right _ _).trans (min_le_right _ _)
    have hd1 : sep_i i ≤ ‖u₀ i - u₀ j‖ := hsep_le hne
    have hd2 : sep_i j ≤ ‖u₀ i - u₀ j‖ := by rw [norm_sub_rev]; exact hsep_le hne.symm
    have hd0 : 0 < ‖u₀ i - u₀ j‖ := norm_sub_pos_iff.mpr fun h => hne (hu_inj h)
    linarith
  let parent : Fin (n + n) → Fin n := fun k =>
    if h : k.1 < n then ⟨k.1, h⟩ else ⟨k.1 - n, by omega⟩
  let signB : Fin (n + n) → Bool := fun k => decide (k.1 < n)
  let u_p : Fin (n + n) → EuclideanSpace ℝ (Fin 2) := fun k =>
    u₀ (parent k) + WithLp.toLp 2 ![0, if signB k then a (parent k) / 2 else -(a (parent k) / 2)]
  let δ : Fin (n + n) → ℝ := fun k => a (parent k) / 8
  let ε_p : Fin (n + n) → ℝ := fun _ => 1 / 512
  have hoff_norm (k : Fin (n + n)) : ‖u_p k - u₀ (parent k)‖ = a (parent k) / 2 := by
    dsimp only [u_p]; rw [add_sub_cancel_left, swFinal02_norm_e1]
    cases signB k
    · simp only [Bool.false_eq_true, ↓reduceIte, abs_neg]
      exact abs_of_pos (half_pos (ha_pos _))
    · simp only [↓reduceIte]
      exact abs_of_pos (half_pos (ha_pos _))
  have hcol_in (k : Fin (n + n)) : ‖u_p k‖ + (1 + ε_p k) * δ k < R_src := by
    have htri : ‖u_p k‖ ≤ ‖u_p k - u₀ (parent k)‖ + ‖u₀ (parent k)‖ := by
      simpa only [sub_add_cancel] using norm_add_le (u_p k - u₀ (parent k)) (u₀ (parent k))
    dsimp only [δ, ε_p]; linarith [hoff_norm k, ha_in (parent k), ha_pos (parent k)]
  refine ⟨R_src, a, u_p, δ, ε_p, hRsrc_pos, hRsrc_lt, hRsrc_lt.trans hrc1,
    fun i => ⟨ha_pos i, min_le_left _ _, ha_in i, (ha_in i).trans hRsrc_lt⟩, ?_,
    fun k => ⟨div_pos (ha_pos _) (by norm_num), by norm_num, by norm_num⟩, hcol_in, ?_, ?_⟩
  · intro i j hne
    rw [Set.disjoint_left]
    intro v hvi hvj
    have h1 : ‖v - u₀ i‖ < 2 * a i := by simpa [Metric.mem_ball, dist_eq_norm] using hvi
    have h2 : ‖v - u₀ j‖ < 2 * a j := by simpa [Metric.mem_ball, dist_eq_norm] using hvj
    have htri : ‖u₀ i - u₀ j‖ ≤ ‖v - u₀ i‖ + ‖v - u₀ j‖ := by
      have hEq : u₀ i - u₀ j = -(v - u₀ i) + (v - u₀ j) := by abel
      calc ‖u₀ i - u₀ j‖ ≤ ‖-(v - u₀ i)‖ + ‖v - u₀ j‖ := by rw [hEq]; exact norm_add_le _ _
        _ = ‖v - u₀ i‖ + ‖v - u₀ j‖ := by rw [norm_neg]
    linarith [ha_sep hne]
  · intro k₁ k₂ hne
    by_cases hp : parent k₁ = parent k₂
    · have hsb : signB k₁ ≠ signB k₂ := by
        intro heq; apply hne; ext
        have hpv : (parent k₁).1 = (parent k₂).1 := congrArg Fin.val hp
        dsimp only [parent, signB] at hpv heq
        split_ifs at hpv <;> simp_all
        omega
      have hdiff : ‖u_p k₁ - u_p k₂‖ = a (parent k₁) := by
        dsimp only [u_p]; rw [hp]
        have hvec : ∀ x y : ℝ,
            (u₀ (parent k₂) + WithLp.toLp 2 ![0, x]) - (u₀ (parent k₂) + WithLp.toLp 2 ![0, y]) =
              WithLp.toLp 2 ![0, x - y] := fun x y => by
          ext t; fin_cases t
          · change (u₀ (parent k₂) 0 + 0) - (u₀ (parent k₂) 0 + 0) = 0; ring
          · change (u₀ (parent k₂) 1 + x) - (u₀ (parent k₂) 1 + y) = x - y; ring
        rw [hvec, swFinal02_norm_e1]
        cases h1 : signB k₁ <;> cases h2 : signB k₂
        · exact (hsb (h1.trans h2.symm)).elim
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [show -(a (parent k₂) / 2) - a (parent k₂) / 2 = -a (parent k₂) by ring,
            abs_neg, abs_of_pos (ha_pos _)]
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [show a (parent k₂) / 2 - -(a (parent k₂) / 2) = a (parent k₂) by ring,
            abs_of_pos (ha_pos _)]
        · exact (hsb (h1.trans h2.symm)).elim
      dsimp only [δ, ε_p]; rw [hdiff, ← hp]; linarith [ha_pos (parent k₁)]
    · have hfar := ha_sep hp
      have htri : ‖u₀ (parent k₁) - u₀ (parent k₂)‖ ≤
          ‖u_p k₁ - u₀ (parent k₁)‖ + ‖u_p k₁ - u_p k₂‖ + ‖u_p k₂ - u₀ (parent k₂)‖ := by
        have hEq : u₀ (parent k₁) - u₀ (parent k₂) =
            -(u_p k₁ - u₀ (parent k₁)) + (u_p k₁ - u_p k₂) + (u_p k₂ - u₀ (parent k₂)) := by abel
        calc ‖u₀ (parent k₁) - u₀ (parent k₂)‖
            ≤ ‖-(u_p k₁ - u₀ (parent k₁)) + (u_p k₁ - u_p k₂)‖ + ‖u_p k₂ - u₀ (parent k₂)‖ := by
              rw [hEq]; exact norm_add_le _ _
          _ ≤ ‖-(u_p k₁ - u₀ (parent k₁))‖ + ‖u_p k₁ - u_p k₂‖ + ‖u_p k₂ - u₀ (parent k₂)‖ := by
              linarith [norm_add_le (-(u_p k₁ - u₀ (parent k₁))) (u_p k₁ - u_p k₂)]
          _ = _ := by rw [norm_neg]
      dsimp only [δ, ε_p]; linarith [hoff_norm k₁, hoff_norm k₂, ha_pos (parent k₁), ha_pos (parent k₂)]
  · intro k v hv
    rw [mem_ball_zero_iff]
    have hdv : ‖v - u_p k‖ ≤ (1 + ε_p k) * δ k := by simpa [Metric.mem_closedBall, dist_eq_norm] using hv
    have htri : ‖v‖ ≤ ‖v - u_p k‖ + ‖u_p k‖ := by
      simpa only [sub_add_cancel] using norm_add_le (v - u_p k) (u_p k)
    linarith [hcol_in k]

/-! ## 2. Angular Separation `hAngSep` & A/B Window Certificates (`Group A/B`) -/

/-- Pure-real existence of separated dock angles `(t_p, lam)` inside ANY `[lo, hi]` (`lo < hi`)
satisfying `lam i ≤ min (1/4) (lam_cap i)` and both `lam i + lam j < |t_p i - t_p j|` and
`SwMultiGlue_06A` / `SwAlphaBody_10`'s `hAngSep` (`lam i / 4 + lam j / 4 < |t_p i - t_p j|`). -/
theorem swFinal02_angularSepChain
    {k : ℕ} {lo hi : ℝ} (hlh : lo < hi)
    (lam_cap : Fin k → ℝ) (hlam_cap : ∀ i, 0 < lam_cap i) :
    ∃ (t_p lam : Fin k → ℝ),
      (∀ i, lo < t_p i ∧ t_p i < hi) ∧
      (∀ i, 0 < lam i ∧ lam i ≤ 1 / 4 ∧ lam i ≤ lam_cap i) ∧
      Pairwise (fun i j : Fin k => lam i + lam j < |t_p i - t_p j|) ∧
      Pairwise (fun i j : Fin k => lam i / 4 + lam j / 4 < |t_p i - t_p j|) := by
  let h_step : ℝ := (hi - lo) / ((k : ℝ) + 1)
  have hstep0 : 0 < h_step := div_pos (sub_pos.mpr hlh) (by positivity)
  let t_p : Fin k → ℝ := fun i => lo + ((i.1 : ℝ) + 1) * h_step
  let lam : Fin k → ℝ := fun i => min (1 / 4) (min (lam_cap i) (h_step / 4))
  have hlam0 (i : Fin k) : 0 < lam i :=
    lt_min (by norm_num) (lt_min (hlam_cap i) (div_pos hstep0 (by norm_num)))
  have hsep : Pairwise (fun i j : Fin k => lam i + lam j < |t_p i - t_p j|) := by
    intro i j hne
    have hdiff : t_p i - t_p j = ((i.1 : ℝ) - (j.1 : ℝ)) * h_step := by dsimp only [t_p]; ring
    have hge1 : (1 : ℝ) ≤ |(i.1 : ℝ) - (j.1 : ℝ)| := by
      have hne' : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · have hle : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have hle : (j.1 : ℝ) + 1 ≤ (i.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        rw [abs_of_pos (by linarith)]; linarith
    have habs : h_step ≤ |t_p i - t_p j| := by
      rw [hdiff, abs_mul, abs_of_pos hstep0]
      nlinarith
    have h1 : lam i ≤ h_step / 4 := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : lam j ≤ h_step / 4 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  refine ⟨t_p, lam, fun i => ?_, fun i => ⟨hlam0 i, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _)⟩,
    hsep, fun i j hne => by linarith [hsep hne, hlam0 i, hlam0 j]⟩
  have hi_le : ((i.1 : ℝ) + 1) ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.2
  have hmul_lt : ((i.1 : ℝ) + 1) * h_step < hi - lo := by
    have hlt : ((i.1 : ℝ) + 1) < (k : ℝ) + 1 := by linarith
    calc ((i.1 : ℝ) + 1) * h_step < ((k : ℝ) + 1) * h_step := mul_lt_mul_of_pos_right hlt hstep0
      _ = hi - lo := by dsimp only [h_step]; field_simp
  exact ⟨by dsimp only [t_p]; nlinarith [Nat.cast_nonneg (α := ℝ) i.1],
    by dsimp only [t_p]; linarith⟩

/-- A-partner (`[-5/8, -1/4]`) & B-partner (`[-5/4, -3/4]`) `SwP1Wire_03/03B` window certificates. -/
theorem swFinal02_angleRange_AB {t_A t_B : ℝ}
    (hA_lo : -(5 / 8 : ℝ) ≤ t_A) (hA_hi : t_A ≤ -(1 / 4 : ℝ))
    (hB_lo : -(5 / 4 : ℝ) ≤ t_B) (hB_hi : t_B ≤ -(3 / 4 : ℝ)) :
    (|t_A| < Real.pi - 1 / 4 ∧ -Real.pi + 3 / 8 ≤ t_A ∧ t_A ≤ 7 / 16) ∧
    (1 / 2 ≤ |t_B| ∧ |t_B| < Real.pi - 1 / 4) := by
  have hpi := Real.pi_gt_three
  exact ⟨⟨abs_lt.mpr ⟨by linarith, by linarith⟩, by linarith, by linarith⟩,
    ⟨by rw [abs_of_neg (by linarith)]; linarith, abs_lt.mpr ⟨by linarith, by linarith⟩⟩⟩

/-! ## 3. Radial Dock Squeeze, Shell Annulus (`3/2`-Stretch), Donor Offset & Room Radius Chains -/

/-- Pure-real existence of radial squeeze `c_tot ≤ 1/16`, `scale_out ≤ 1/8192`, exterior-shell radii
`(R_v, δ_eff, q_eff, R_lo, R_hi, ρ_eff)`, and `3/2`-annulus / `67/64` shell margin bounds. -/
theorem swFinal02_radialDockAndShellChain
    {c_cap q_cap δ_cap ρ_cap_in R_hi_cap : ℝ}
    (hc : 0 < c_cap) (hq : 0 < q_cap) (hδ : 0 < δ_cap) (hρ : 0 < ρ_cap_in) (hRhi : 1 < R_hi_cap) :
    ∃ (c_tot scale_out R_v δ_eff q_eff R_lo R_hi ρ_eff : ℝ),
      0 < c_tot ∧ c_tot ≤ 1 / 16 ∧ c_tot ≤ c_cap ∧
      0 < scale_out ∧ scale_out ≤ 1 / 8192 ∧
      1 < R_v - 2 * δ_eff ∧ R_v + 2 * δ_eff < 9 / 8 ∧ 0 < δ_eff ∧ δ_eff ≤ δ_cap ∧
      0 < q_eff ∧ q_eff ≤ q_cap ∧
      1 < R_lo ∧ R_lo < R_hi ∧ R_hi < min (9 / 8) R_hi_cap ∧
      0 < ρ_eff ∧ ρ_eff ≤ ρ_cap_in ∧
      (1 < (67 / 64 : ℝ) ∧ (67 / 64 : ℝ) + (1 / 512 : ℝ) * (scale_out / 9) < 17 / 16) ∧
      (∀ r : ℝ, 1 < r → r < 2 → 1 < 1 + c_tot * (r - 1) ∧ 1 + c_tot * (r - 1) < 9 / 8) := by
  let c_tot : ℝ := min (1 / 16) c_cap
  let scale_out : ℝ := 1 / 8192
  let R_v : ℝ := 17 / 16
  let δ_eff : ℝ := min (1 / 64) δ_cap
  let q_eff : ℝ := min (1 / 64) q_cap
  let R_hi_lim : ℝ := min (9 / 8) R_hi_cap
  have hlim : 1 < R_hi_lim := lt_min (by norm_num) hRhi
  let R_lo : ℝ := 1 + (R_hi_lim - 1) / 3
  let R_hi : ℝ := 1 + 2 * (R_hi_lim - 1) / 3
  let ρ_eff : ℝ := ρ_cap_in
  have hc0 : 0 < c_tot := lt_min (by norm_num) hc
  have hc16 : c_tot ≤ 1 / 16 := min_le_left _ _
  have hδ0 : 0 < δ_eff := lt_min (by norm_num) hδ
  have hδ64 : δ_eff ≤ 1 / 64 := min_le_left _ _
  refine ⟨c_tot, scale_out, R_v, δ_eff, q_eff, R_lo, R_hi, ρ_eff,
    hc0, hc16, min_le_right _ _, by norm_num, le_rfl,
    by dsimp only [R_v]; linarith, by dsimp only [R_v]; linarith, hδ0, min_le_right _ _,
    lt_min (by norm_num) hq, min_le_right _ _,
    by dsimp only [R_lo]; linarith, by dsimp only [R_lo, R_hi]; linarith,
    by dsimp only [R_hi, R_hi_lim]; linarith, hρ, le_rfl,
    ⟨by norm_num, by dsimp only [scale_out]; norm_num⟩,
    fun r hr1 hr2 => ⟨by nlinarith, by nlinarith⟩⟩

/-- Pure-real existence of donor-offset, width, reserve-radius `r_res`, pole-threshold `ρ_cap`,
and thin-donor constants (`r_donor = 1/4`, `d_thin = 1/2`, `s_out = 3/2`) for `N` nested disjoint
donors sharing a corner. -/
theorem swFinal02_donorOffsetAndPoleChain
    {N : ℕ} {cut_floor ρ_user_cap r_thr ρ_pole_cap : ℝ}
    (hcut : 0 < cut_floor) (hρu : 0 < ρ_user_cap)
    (hrthr0 : 0 < r_thr) (hrthr14 : r_thr < 1 / 4) (hρp : 0 < ρ_pole_cap) :
    ∃ (r_res ρ_user cut_extra ρ_cap r_donor d_thin s_out : ℝ) (α w : Fin N → ℝ),
      0 < r_res ∧ r_thr < r_res ∧ r_res < r_donor ∧
      r_donor = 1 / 4 ∧ d_thin = 1 / 2 ∧ s_out = 3 / 2 ∧
      0 < d_thin ∧ d_thin < 1 ∧ 1 < s_out ∧
      0 < ρ_user ∧ ρ_user ≤ 1 / 32 ∧ ρ_user ≤ ρ_user_cap ∧
      0 < cut_extra ∧ cut_extra ≤ 1 / 200 ∧ cut_extra ≤ cut_floor ∧
      0 < ρ_cap ∧ ρ_cap ≤ ρ_pole_cap ∧
      (∀ i, 0 < α i ∧ α i ≤ cut_extra ∧ α i ≤ 1 / 200) ∧
      (∀ i, 0 < w i ∧ w i ≤ α i / 8 ∧ w i ≤ 1 / 32) ∧
      (∀ i j : Fin N, i < j → α j + 2 * w j < α i - 2 * w i) := by
  let r_res : ℝ := (r_thr + 1 / 4) / 2
  let ρ_user : ℝ := min (1 / 32) ρ_user_cap
  let cut_extra : ℝ := min (1 / 200) cut_floor
  have hce0 : 0 < cut_extra := lt_min (by norm_num) hcut
  have hce200 : cut_extra ≤ 1 / 200 := min_le_left _ _
  let α : Fin N → ℝ := fun i => cut_extra / (2 : ℝ) ^ i.1
  let w : Fin N → ℝ := fun i => α i / 8
  have hα0 (i : Fin N) : 0 < α i := div_pos hce0 (by positivity)
  have hα_le (i : Fin N) : α i ≤ cut_extra := by
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ i.1 := one_le_pow₀ (by norm_num)
    exact div_le_self hce0.le hpow
  refine ⟨r_res, ρ_user, cut_extra, ρ_pole_cap, 1 / 4, 1 / 2, 3 / 2, α, w,
    by dsimp only [r_res]; linarith, by dsimp only [r_res]; linarith, by dsimp only [r_res]; linarith,
    rfl, rfl, rfl, by norm_num, by norm_num, by norm_num,
    lt_min (by norm_num) hρu, min_le_left _ _, min_le_right _ _,
    hce0, hce200, min_le_right _ _, hρp, le_rfl,
    fun i => ⟨hα0 i, hα_le i, (hα_le i).trans hce200⟩,
    fun i => ⟨div_pos (hα0 i) (by norm_num), le_rfl, by dsimp only [w]; linarith [(hα_le i).trans hce200]⟩,
    fun i j hij => ?_⟩
  have hpow : (2 : ℝ) ^ (i.1 + 1) ≤ (2 : ℝ) ^ j.1 :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_le_of_lt hij)
  have hαj_le : α j ≤ α i / 2 := by
    dsimp only [α]
    rw [div_div, ← pow_succ]
    exact div_le_div_of_nonneg_left hce0.le (by positivity) hpow
  dsimp only [w]; linarith [hα0 i]

/-- Pure-real existence of pairwise-disjoint metric room radii `r_room i` clearing obstacle margins
`m_obs i`, diameter budgets `2 * r_room i < B_diam i`, and symmetric pairwise gaps `d_sep i j`. -/
theorem swFinal02_roomRadiusChain
    {m : ℕ} (m_obs B_diam : Fin m → ℝ) (d_sep : Fin m → Fin m → ℝ)
    (hm : ∀ i, 0 < m_obs i) (hB : ∀ i, 0 < B_diam i)
    (hd_pos : ∀ i j, i ≠ j → 0 < d_sep i j)
    (hd_symm : ∀ i j, d_sep i j = d_sep j i) :
    ∃ r_room : Fin m → ℝ,
      (∀ i, 0 < r_room i ∧ r_room i < m_obs i ∧ 2 * r_room i < B_diam i) ∧
      Pairwise (fun i j : Fin m => r_room i + r_room j < d_sep i j) := by
  classical
  let sep_r : Fin m → ℝ := fun i =>
    if h : (Finset.univ.erase i).Nonempty then
      (Finset.univ.erase i).inf' h (fun j => d_sep i j)
    else 1
  have hsep0 (i : Fin m) : 0 < sep_r i := by
    dsimp only [sep_r]
    by_cases h : (Finset.univ.erase i).Nonempty
    · simp only [h, ↓reduceDIte]
      exact (Finset.lt_inf'_iff h).mpr fun j hj => hd_pos i j (Finset.ne_of_mem_erase hj).symm
    · simp only [h, ↓reduceDIte]; norm_num
  have hsep_le {i j : Fin m} (hne : i ≠ j) : sep_r i ≤ d_sep i j := by
    have hmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j⟩
    have hne' : (Finset.univ.erase i).Nonempty := ⟨j, hmem⟩
    dsimp only [sep_r]; simp only [hne', ↓reduceDIte]
    exact Finset.inf'_le (fun k => d_sep i k) hmem
  let r_room : Fin m → ℝ := fun i => min (m_obs i / 2) (min (B_diam i / 4) (sep_r i / 3))
  have hr0 (i : Fin m) : 0 < r_room i :=
    lt_min (half_pos (hm i)) (lt_min (div_pos (hB i) (by norm_num)) (div_pos (hsep0 i) (by norm_num)))
  refine ⟨r_room, fun i => ⟨hr0 i,
    (min_le_left _ _).trans_lt (half_lt_self (hm i)),
    by have hB4 : r_room i ≤ B_diam i / 4 := (min_le_right _ _).trans (min_le_left _ _); linarith [hB i]⟩,
    fun i j hne => ?_⟩
  have h1 : r_room i ≤ sep_r i / 3 := (min_le_right _ _).trans (min_le_right _ _)
  have h2 : r_room j ≤ sep_r j / 3 := (min_le_right _ _).trans (min_le_right _ _)
  have hd1 : sep_r i ≤ d_sep i j := hsep_le hne
  have hd2 : sep_r j ≤ d_sep i j := by rw [hd_symm i j]; exact hsep_le hne.symm
  linarith [hd_pos i j hne]

/-! ## 4. Unified Master Pure-Real Parameter Bundle (`Groups A–F`) -/

/-- Master pure-real quantitative bundle packing all 5 parameter chains simultaneously for Groups A–F. -/
structure SwFinal02ParamBundle (n kA kB N m : ℕ) where
  R_src : ℝ
  a : Fin n → ℝ
  u_p : Fin (n + n) → EuclideanSpace ℝ (Fin 2)
  δ : Fin (n + n) → ℝ
  ε_p : Fin (n + n) → ℝ
  t_A : Fin kA → ℝ
  lam_A : Fin kA → ℝ
  t_B : Fin kB → ℝ
  lam_B : Fin kB → ℝ
  c_tot : ℝ
  scale_out : ℝ
  R_v : ℝ
  δ_eff : ℝ
  q_eff : ℝ
  R_lo : ℝ
  R_hi : ℝ
  ρ_eff : ℝ
  r_res : ℝ
  ρ_user : ℝ
  cut_extra : ℝ
  ρ_cap : ℝ
  r_donor : ℝ
  d_thin : ℝ
  s_out : ℝ
  α : Fin N → ℝ
  w : Fin N → ℝ
  r_room : Fin m → ℝ

/-- **Master Pure-Real Existence Theorem (`swFinal02_exists_master_pureReal_paramChain`)**:
Simultaneously witnesses EVERY quantitative real inequality across the entire 45-field `Sub24_08F3`
supply ledger (`δ, ε_p ≤ 1/2`, `‖u‖ + (1+ε_p)δ < R_src < 1`, `c_tot ≤ 1/16`, `r_donor = 1/4`,
`d_thin = 1/2`, `s_out = 3/2`, `α ≤ 1/200`, `w ≤ α/8`, `r_thr < r_res < 1/4`, `ρ_cap`, `hAngSep`
for both A & B windows, and pairwise-disjoint room radii `r_room`). -/
theorem swFinal02_exists_master_pureReal_paramChain
    {n kA kB N m : ℕ} {r_c c_cap q_cap δ_cap ρ_cap_in R_hi_cap cut_floor ρ_user_cap r_thr ρ_pole_cap : ℝ}
    (hrc0 : 0 < r_c) (hrc1 : r_c < 1)
    (u₀ : Fin n → EuclideanSpace ℝ (Fin 2)) (hu_in : ∀ i, ‖u₀ i‖ < r_c) (hu_inj : Function.Injective u₀)
    (a_cap : Fin n → ℝ) (hacap : ∀ i, 0 < a_cap i)
    (lamA_cap : Fin kA → ℝ) (hlamA : ∀ i, 0 < lamA_cap i)
    (lamB_cap : Fin kB → ℝ) (hlamB : ∀ i, 0 < lamB_cap i)
    (hc : 0 < c_cap) (hq : 0 < q_cap) (hδ : 0 < δ_cap) (hρ : 0 < ρ_cap_in) (hRhi : 1 < R_hi_cap)
    (hcut : 0 < cut_floor) (hρu : 0 < ρ_user_cap)
    (hrthr0 : 0 < r_thr) (hrthr14 : r_thr < 1 / 4) (hρp : 0 < ρ_pole_cap)
    (m_obs B_diam : Fin m → ℝ) (d_sep : Fin m → Fin m → ℝ)
    (hm : ∀ i, 0 < m_obs i) (hB : ∀ i, 0 < B_diam i)
    (hd_pos : ∀ i j, i ≠ j → 0 < d_sep i j) (hd_symm : ∀ i j, d_sep i j = d_sep j i) :
    ∃ P : SwFinal02ParamBundle n kA kB N m,
      0 < P.R_src ∧ P.R_src < r_c ∧ P.R_src < 1 ∧
      (∀ i, 0 < P.a i ∧ P.a i ≤ a_cap i ∧ ‖u₀ i‖ + 2 * P.a i < r_c) ∧
      Pairwise (fun i j => Disjoint (Metric.ball (u₀ i) (2 * P.a i)) (Metric.ball (u₀ j) (2 * P.a j))) ∧
      (∀ j, 0 < P.δ j ∧ 0 < P.ε_p j ∧ P.ε_p j ≤ 1 / 2 ∧ ‖P.u_p j‖ + (1 + P.ε_p j) * P.δ j < P.R_src) ∧
      Pairwise (fun j₁ j₂ => (1 + P.ε_p j₁) * P.δ j₁ + (1 + P.ε_p j₂) * P.δ j₂ < ‖P.u_p j₁ - P.u_p j₂‖) ∧
      (∀ i, -(5 / 8 : ℝ) < P.t_A i ∧ P.t_A i < -(1 / 4 : ℝ) ∧ 0 < P.lam_A i ∧ P.lam_A i ≤ 1 / 4) ∧
      Pairwise (fun i j => P.lam_A i / 4 + P.lam_A j / 4 < |P.t_A i - P.t_A j|) ∧
      (∀ i, -(5 / 4 : ℝ) < P.t_B i ∧ P.t_B i < -(3 / 4 : ℝ) ∧ 0 < P.lam_B i ∧ P.lam_B i ≤ 1 / 4) ∧
      Pairwise (fun i j => P.lam_B i / 4 + P.lam_B j / 4 < |P.t_B i - P.t_B j|) ∧
      (0 < P.c_tot ∧ P.c_tot ≤ 1 / 16 ∧ 0 < P.scale_out ∧ P.scale_out ≤ 1 / 8192) ∧
      (1 < P.R_v - 2 * P.δ_eff ∧ P.R_v + 2 * P.δ_eff < 9 / 8 ∧ 0 < P.δ_eff ∧ 0 < P.q_eff) ∧
      (1 < P.R_lo ∧ P.R_lo < P.R_hi ∧ P.R_hi < min (9 / 8) R_hi_cap ∧ 0 < P.ρ_eff ∧ P.ρ_eff ≤ ρ_cap_in) ∧
      (P.r_donor = 1 / 4 ∧ P.d_thin = 1 / 2 ∧ P.s_out = 3 / 2 ∧ r_thr < P.r_res ∧ P.r_res < 1 / 4) ∧
      (0 < P.ρ_user ∧ P.ρ_user ≤ 1 / 32 ∧ 0 < P.cut_extra ∧ P.cut_extra ≤ 1 / 200 ∧ 0 < P.ρ_cap ∧ P.ρ_cap ≤ ρ_pole_cap) ∧
      (∀ i, 0 < P.α i ∧ P.α i ≤ 1 / 200 ∧ 0 < P.w i ∧ P.w i ≤ P.α i / 8) ∧
      (∀ i j, i < j → P.α j + 2 * P.w j < P.α i - 2 * P.w i) ∧
      (∀ i, 0 < P.r_room i ∧ P.r_room i < m_obs i ∧ 2 * P.r_room i < B_diam i) ∧
      Pairwise (fun i j => P.r_room i + P.r_room j < d_sep i j) := by
  obtain ⟨R_src, a, u_p, δ, ε_p, hR0, hRrc, hR1, ha, ha_pw, hδε, hcin, hcpw, _⟩ :=
    swFinal02_multiP_sourceRadiusChain hrc0 hrc1 u₀ hu_in hu_inj a_cap hacap
  obtain ⟨t_A, lam_A, htA, hlamA', _, hsepA⟩ :=
    swFinal02_angularSepChain (lo := -(5 / 8 : ℝ)) (hi := -(1 / 4 : ℝ)) (by norm_num) lamA_cap hlamA
  obtain ⟨t_B, lam_B, htB, hlamB', _, hsepB⟩ :=
    swFinal02_angularSepChain (lo := -(5 / 4 : ℝ)) (hi := -(3 / 4 : ℝ)) (by norm_num) lamB_cap hlamB
  obtain ⟨c_tot, scale_out, R_v, δ_eff, q_eff, R_lo, R_hi, ρ_eff,
      hc0, hc16, _, hsc0, hsc8, hRv1, hRv9, hδ0, _, hq0, _, hRlo1, hRlohi, hRhi_lt, hρ0, hρle, _, _⟩ :=
    swFinal02_radialDockAndShellChain hc hq hδ hρ hRhi
  obtain ⟨r_res, ρ_user, cut_extra, ρ_cap, r_donor, d_thin, s_out, α, w,
      _, hrres_gt, hrres_lt, hrd, hdt, hso, _, _, _, hρu0, hρu32, _, hce0, hce200, _, hρc0, hρcle,
      hα, hw, hαsep⟩ :=
    swFinal02_donorOffsetAndPoleChain (N := N) hcut hρu hrthr0 hrthr14 hρp
  obtain ⟨r_room, hrr, hrr_pw⟩ := swFinal02_roomRadiusChain m_obs B_diam d_sep hm hB hd_pos hd_symm
  exact ⟨⟨R_src, a, u_p, δ, ε_p, t_A, lam_A, t_B, lam_B, c_tot, scale_out, R_v, δ_eff, q_eff,
      R_lo, R_hi, ρ_eff, r_res, ρ_user, cut_extra, ρ_cap, r_donor, d_thin, s_out, α, w, r_room⟩,
    hR0, hRrc, hR1, fun i => ⟨(ha i).1, (ha i).2.1, (ha i).2.2.2⟩, ha_pw,
    fun j => ⟨(hδε j).1, (hδε j).2.1, (hδε j).2.2, hcin j⟩, hcpw,
    fun i => ⟨(htA i).1, (htA i).2, (hlamA' i).1, (hlamA' i).2.1⟩, hsepA,
    fun i => ⟨(htB i).1, (htB i).2, (hlamB' i).1, (hlamB' i).2.1⟩, hsepB,
    ⟨hc0, hc16, hsc0, hsc8⟩, ⟨hRv1, hRv9, hδ0, hq0⟩, ⟨hRlo1, hRlohi, hRhi_lt, hρ0, hρle⟩,
    ⟨hrd, hdt, hso, hrres_gt, by linarith⟩, ⟨hρu0, hρu32, hce0, hce200, hρc0, hρcle⟩,
    fun i => ⟨(hα i).1, (hα i).2.2, (hw i).1, (hw i).2.1⟩, hαsep, hrr, hrr_pw⟩

#print axioms Poincare4DModern.Core.swFinal02_multiP_sourceRadiusChain
#print axioms Poincare4DModern.Core.swFinal02_angularSepChain
#print axioms Poincare4DModern.Core.swFinal02_angleRange_AB
#print axioms Poincare4DModern.Core.swFinal02_radialDockAndShellChain
#print axioms Poincare4DModern.Core.swFinal02_donorOffsetAndPoleChain
#print axioms Poincare4DModern.Core.swFinal02_roomRadiusChain
#print axioms Poincare4DModern.Core.swFinal02_exists_master_pureReal_paramChain

end Poincare4DModern.Core
