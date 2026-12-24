/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1LinkB_02_CheckAndClose02Z2Shortcut4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Path Alpha Link A — `SwP1LinkA_03`: Unified Multi-`p` Quantitative Radius/Spacing Chain, Finite Disjoint Diffeo Composition & Zero-Wall Exterior-Gate Bridge to `Sub24_08D`
(`BKKPR15_16Stage4_SwarmP1AF3_SwP1LinkA_03_MultiPSpacingAndFlankRimsToP1Wire4D`)

Ultra-compact (`≤16 KB`) reusable Gap #1 / `#432` A+B-unified (`m = 0` zero-wall-hit `#235` exit-rim)
infrastructure aligned with `#416` (`ρ_ext = 1` on puncture collars + punctured-base obstacle
inheritance) and `#417` (canonical single-instance `SwV3BSub32_04A/04B`):
1. `swP1LinkA03_exists_multiP_punctureChain`: for ANY finite family of distinct puncture centers
   `u : Fin g → Euc 2` inside `ball 0 R_lim` (`0 < R_lim < 1`), arbitrary positive caps `δ_cap`,
   and collar factors `0 < ε j ≤ 1/2`, explicitly constructs `R_src < R_lim` and `δ : Fin g → ℝ`
   satisfying ALL `Sub24_08D` quantitative inequalities (`hu_col_in`, `hu_col_disj`, `closedBall ⊆ ball 0 R_src`);
2. `swP1LinkA03_exists_twoSubDisks_perCrossing`: for ANY `n` crossing centers `p_ctr : Fin n → Euc 2`
   inside `ball 0 R_lim` and positive caps `R_cap`, explicitly constructs pairwise-disjoint crossing
   balls `ball (p_ctr i) (R_c i) ⊆ ball 0 R_src` together with `n + n` (`2n`) pairwise-disjoint
   `#235`-flank puncture disks `(u_sub, δ_sub)` (`ε = 1/2`) directly indexed on `Fin (n + n)` for
   `Sub24_08D` (works uniformly for ALL A-partner `SwAlphaBody_09/10` + B-partner `SwV3BGlue_06` hits!);
3. `swP1LinkA03_fin_comp_disjoint_support_diffeos`: finite composition of any `k` pairwise-disjointly
   supported global `SmoothDiffeo4D M`s preserving EVERY support `S i` pointwise (`Φ_all x = Φ i x`
   on `S i`, `Φ_all x = x` outside `⋃ i, S i`);
4. `swP1LinkA03_zeroWall_puncturedCap_exteriorGate_for_sub24_08D`: polymorphic exterior-gate upgrade
   (via compiled `SwP1LinkB_02`) discharging `Sub24_08D.hOutside_clear` at `m = 0` while preserving
   `C'.disc.core = C.disc.core`, verbatim `Sub24_08D.hRim_in` on all `g` `#235` puncture rims
   (`σ = 1` on every `closedBall (u j) ((1 + ε j) * δ j)`), native outer collar `r_c ≤ ‖p.1‖`,
   punctured-base injectivity `hC_inj`, and punctured-base carrier inclusion (`#416` #1 & #2)!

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

/-! ## Section 1: Explicit Single-Branch Multi-`p` Quantitative Radius & Spacing Chains -/

section MultiPSpacing

private lemma swP1LinkA03_norm_e1 (t : ℝ) :
    ‖(WithLp.toLp 2 ![0, t] : Euc 2)‖ = |t| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, abs_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, sq_abs, Real.sqrt_sq_eq_abs]

/-- **Explicit Multi-`p` Quantitative Puncture-Collar Radius Chain (`swP1LinkA03_exists_multiP_punctureChain`)**:
For ANY finite family of distinct points `u : Fin g → Euc 2` inside `Metric.ball 0 R_lim`
(`0 < R_lim < 1`), positive upper bounds `δ_cap : Fin g → ℝ`, and collar factors `0 < ε j ≤ 1/2`,
explicitly constructs `0 < R_src < R_lim` and `0 < δ j ≤ δ_cap j` satisfying `Sub24_08D`'s
`hu_col_in`, `hu_col_disj`, and `closedBall (u j) ((1 + ε j) * δ j) ⊆ ball 0 R_src`! -/
theorem swP1LinkA03_exists_multiP_punctureChain
    {g : ℕ} {R_lim : ℝ} (hR0 : 0 < R_lim)
    (u : Fin g → Euc 2) (hu_in : ∀ j, ‖u j‖ < R_lim) (hu_inj : Function.Injective u)
    (δ_cap ε : Fin g → ℝ) (hδcap : ∀ j, 0 < δ_cap j)
    (_hε0 : ∀ j, 0 < ε j) (hε_le : ∀ j, ε j ≤ 1 / 2) :
    ∃ (R_src : ℝ) (δ : Fin g → ℝ),
      0 < R_src ∧ R_src < R_lim ∧
      (∀ j, 0 < δ j ∧ δ j ≤ δ_cap j) ∧
      (∀ j, ‖u j‖ + (1 + ε j) * δ j < R_src) ∧
      Pairwise (fun j₁ j₂ : Fin g => (1 + ε j₁) * δ j₁ + (1 + ε j₂) * δ j₂ < ‖u j₁ - u j₂‖) ∧
      (∀ j, Metric.closedBall (u j) ((1 + ε j) * δ j) ⊆ Metric.ball 0 R_src) := by
  classical
  let R_src : ℝ :=
    if hg : (Finset.univ : Finset (Fin g)).Nonempty then
      (Finset.univ.sup' hg (fun j => ‖u j‖) + R_lim) / 2
    else R_lim / 2
  have hRsrc_pos : 0 < R_src := by
    dsimp only [R_src]
    by_cases hg : (Finset.univ : Finset (Fin g)).Nonempty
    · simp only [hg, ↓reduceDIte]
      have ⟨j₀, hj₀⟩ := hg
      have hnn : 0 ≤ Finset.univ.sup' hg (fun j => ‖u j‖) :=
        (norm_nonneg (u j₀)).trans (Finset.le_sup' (fun j => ‖u j‖) hj₀)
      linarith
    · simp only [hg, ↓reduceDIte]; linarith
  have hRsrc_lt : R_src < R_lim := by
    dsimp only [R_src]
    by_cases hg : (Finset.univ : Finset (Fin g)).Nonempty
    · simp only [hg, ↓reduceDIte]
      have hsup : Finset.univ.sup' hg (fun j => ‖u j‖) < R_lim :=
        (Finset.sup'_lt_iff hg).mpr fun j _ => hu_in j
      linarith
    · simp only [hg, ↓reduceDIte]; linarith
  have hu_lt_Rsrc (j : Fin g) : ‖u j‖ < R_src := by
    have hg : (Finset.univ : Finset (Fin g)).Nonempty := ⟨j, Finset.mem_univ j⟩
    have hle : ‖u j‖ ≤ Finset.univ.sup' hg (fun k => ‖u k‖) :=
      Finset.le_sup' (fun k => ‖u k‖) (Finset.mem_univ j)
    have hsup : Finset.univ.sup' hg (fun k => ‖u k‖) < R_lim :=
      (Finset.sup'_lt_iff hg).mpr fun k _ => hu_in k
    dsimp only [R_src]; simp only [hg, ↓reduceDIte]; linarith
  let sep_j : Fin g → ℝ := fun j =>
    if hne : (Finset.univ.erase j).Nonempty then
      (Finset.univ.erase j).inf' hne (fun k => ‖u j - u k‖)
    else 1
  have hsep_pos (j : Fin g) : 0 < sep_j j := by
    dsimp only [sep_j]
    by_cases hne : (Finset.univ.erase j).Nonempty
    · simp only [hne, ↓reduceDIte]
      exact (Finset.lt_inf'_iff hne).mpr fun k hk =>
        norm_sub_pos_iff.mpr fun heq => (Finset.ne_of_mem_erase hk) (hu_inj heq).symm
    · simp only [hne, ↓reduceDIte]; norm_num
  have hsep_le {j₁ j₂ : Fin g} (hne : j₁ ≠ j₂) : sep_j j₁ ≤ ‖u j₁ - u j₂‖ := by
    have hmem : j₂ ∈ Finset.univ.erase j₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j₂⟩
    have hne' : (Finset.univ.erase j₁).Nonempty := ⟨j₂, hmem⟩
    dsimp only [sep_j]; simp only [hne', ↓reduceDIte]
    exact Finset.inf'_le (fun k => ‖u j₁ - u k‖) hmem
  let δ : Fin g → ℝ := fun j => min (δ_cap j) (min ((R_src - ‖u j‖) / 4) (sep_j j / 4))
  have hδ_pos (j : Fin g) : 0 < δ j :=
    lt_min (hδcap j) (lt_min (div_pos (sub_pos.mpr (hu_lt_Rsrc j)) (by norm_num))
      (div_pos (hsep_pos j) (by norm_num)))
  have hδ_in (j : Fin g) : ‖u j‖ + (1 + ε j) * δ j < R_src := by
    have h1 : δ j ≤ (R_src - ‖u j‖) / 4 := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : (1 + ε j) * δ j ≤ (3 / 2 : ℝ) * ((R_src - ‖u j‖) / 4) :=
      mul_le_mul (by linarith [hε_le j]) h1 (hδ_pos j).le (by norm_num)
    linarith [hu_lt_Rsrc j]
  refine ⟨R_src, δ, hRsrc_pos, hRsrc_lt, fun j => ⟨hδ_pos j, min_le_left _ _⟩, hδ_in, ?_, ?_⟩
  · intro j₁ j₂ hne
    have h1 : δ j₁ ≤ sep_j j₁ / 4 := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : δ j₂ ≤ sep_j j₂ / 4 := (min_le_right _ _).trans (min_le_right _ _)
    have hm1 : (1 + ε j₁) * δ j₁ ≤ (3 / 2 : ℝ) * (sep_j j₁ / 4) :=
      mul_le_mul (by linarith [hε_le j₁]) h1 (hδ_pos j₁).le (by norm_num)
    have hm2 : (1 + ε j₂) * δ j₂ ≤ (3 / 2 : ℝ) * (sep_j j₂ / 4) :=
      mul_le_mul (by linarith [hε_le j₂]) h2 (hδ_pos j₂).le (by norm_num)
    have hd1 : sep_j j₁ ≤ ‖u j₁ - u j₂‖ := hsep_le hne
    have hd2 : sep_j j₂ ≤ ‖u j₁ - u j₂‖ := by rw [norm_sub_rev]; exact hsep_le hne.symm
    have hd_pos : 0 < ‖u j₁ - u j₂‖ := norm_sub_pos_iff.mpr fun h => hne (hu_inj h)
    linarith
  · intro j v hv
    rw [mem_ball_zero_iff]
    have hdv : ‖v - u j‖ ≤ (1 + ε j) * δ j := by simpa [Metric.mem_closedBall, dist_eq_norm] using hv
    have htri : ‖v‖ ≤ ‖v - u j‖ + ‖u j‖ := by
      simpa only [sub_add_cancel] using norm_add_le (v - u j) (u j)
    linarith [hδ_in j]

/-- **Per-Crossing Two-Flank (`2n`) Puncture Chain (`swP1LinkA03_exists_twoSubDisks_perCrossing`)**:
Given ANY `n` distinct crossing centers `p_ctr : Fin n → Euc 2` inside `ball 0 R_lim` (combining ALL
A-partner `SwAlphaBody_09/10` and B-partner `SwV3BGlue_06` crossings on one positive branch `x`!)
and positive caps `R_cap : Fin n → ℝ`, explicitly constructs pairwise-disjoint crossing balls
`ball (p_ctr i) (R_c i) ⊆ ball 0 R_src` together with `n + n` (`2n`) pairwise-disjoint `#235`-flank
puncture disks `(u_sub, δ_sub)` (`ε = 1/2`, `closedBall (u_sub k) ((3/2) * δ_sub k) ⊆ ball (p_ctr i) (R_c i)`)
directly indexed on `Fin (n + n)` for `Sub24_08D`! -/
theorem swP1LinkA03_exists_twoSubDisks_perCrossing
    {n : ℕ} {R_lim : ℝ} (hR0 : 0 < R_lim)
    (p_ctr : Fin n → Euc 2) (hp_in : ∀ i, ‖p_ctr i‖ < R_lim) (hp_inj : Function.Injective p_ctr)
    (R_cap : Fin n → ℝ) (hRcap : ∀ i, 0 < R_cap i) :
    ∃ (R_src : ℝ) (R_c : Fin n → ℝ) (u_sub : Fin (n + n) → Euc 2) (δ_sub : Fin (n + n) → ℝ),
      0 < R_src ∧ R_src < R_lim ∧
      (∀ i, 0 < R_c i ∧ R_c i ≤ R_cap i ∧ ‖p_ctr i‖ + R_c i < R_src) ∧
      Pairwise (fun i₁ i₂ : Fin n => R_c i₁ + R_c i₂ < ‖p_ctr i₁ - p_ctr i₂‖) ∧
      (∀ k : Fin (n + n), 0 < δ_sub k) ∧
      (∀ k : Fin (n + n), ‖u_sub k‖ + (3 / 2 : ℝ) * δ_sub k < R_src) ∧
      Pairwise (fun k₁ k₂ : Fin (n + n) =>
        (3 / 2 : ℝ) * δ_sub k₁ + (3 / 2 : ℝ) * δ_sub k₂ < ‖u_sub k₁ - u_sub k₂‖) ∧
      (∀ i : Fin n,
        let k_p : Fin (n + n) := ⟨i.1, by omega⟩
        let k_m : Fin (n + n) := ⟨i.1 + n, by omega⟩
        u_sub k_p = p_ctr i + WithLp.toLp 2 ![0, (1 / 2 : ℝ) * R_c i] ∧
        u_sub k_m = p_ctr i + WithLp.toLp 2 ![0, -((1 / 2 : ℝ) * R_c i)] ∧
        δ_sub k_p = R_c i / 8 ∧ δ_sub k_m = R_c i / 8 ∧
        Metric.closedBall (u_sub k_p) ((3 / 2 : ℝ) * δ_sub k_p) ⊆ Metric.ball (p_ctr i) (R_c i) ∧
        Metric.closedBall (u_sub k_m) ((3 / 2 : ℝ) * δ_sub k_m) ⊆ Metric.ball (p_ctr i) (R_c i)) := by
  obtain ⟨R_src, R_c, hRsrc0, hRsrc_lt, hRc_bd, hRc_in, hRc_pw, _⟩ :=
    swP1LinkA03_exists_multiP_punctureChain hR0 p_ctr hp_in hp_inj R_cap (fun _ => 1 / 2)
      hRcap (fun _ => by norm_num) (fun _ => le_rfl)
  let parent : Fin (n + n) → Fin n := fun k =>
    if h : k.1 < n then ⟨k.1, h⟩ else ⟨k.1 - n, by omega⟩
  let signB : Fin (n + n) → Bool := fun k => decide (k.1 < n)
  let u_sub : Fin (n + n) → Euc 2 := fun k =>
    p_ctr (parent k) +
      WithLp.toLp 2 ![0, if signB k then (1 / 2 : ℝ) * R_c (parent k) else -((1 / 2 : ℝ) * R_c (parent k))]
  let δ_sub : Fin (n + n) → ℝ := fun k => R_c (parent k) / 8
  have hoff_norm (k : Fin (n + n)) : ‖u_sub k - p_ctr (parent k)‖ = (1 / 2 : ℝ) * R_c (parent k) := by
    dsimp only [u_sub]; rw [add_sub_cancel_left, swP1LinkA03_norm_e1]
    cases signB k
    · simp only [Bool.false_eq_true, ↓reduceIte, abs_neg]
      exact abs_of_pos (mul_pos (by norm_num) (hRc_bd _).1)
    · simp only [↓reduceIte]
      exact abs_of_pos (mul_pos (by norm_num) (hRc_bd _).1)
  have hsub_in (k : Fin (n + n)) : ‖u_sub k‖ + (3 / 2 : ℝ) * δ_sub k < R_src := by
    have htri : ‖u_sub k‖ ≤ ‖u_sub k - p_ctr (parent k)‖ + ‖p_ctr (parent k)‖ := by
      simpa only [sub_add_cancel] using norm_add_le (u_sub k - p_ctr (parent k)) (p_ctr (parent k))
    have h1 := hRc_in (parent k)
    dsimp only [δ_sub]; linarith [hoff_norm k, (hRc_bd (parent k)).1]
  have hsub_pw : Pairwise (fun k₁ k₂ : Fin (n + n) =>
      (3 / 2 : ℝ) * δ_sub k₁ + (3 / 2 : ℝ) * δ_sub k₂ < ‖u_sub k₁ - u_sub k₂‖) := by
    intro k₁ k₂ hne
    by_cases hp : parent k₁ = parent k₂
    · have hsb : signB k₁ ≠ signB k₂ := by
        intro heq; apply hne; ext
        have hpv : (parent k₁).1 = (parent k₂).1 := congrArg Fin.val hp
        dsimp only [parent, signB] at hpv heq
        split_ifs at hpv <;> simp_all
        omega
      have hdiff : ‖u_sub k₁ - u_sub k₂‖ = R_c (parent k₁) := by
        dsimp only [u_sub]; rw [hp]
        have hvec : ∀ a b : ℝ,
            (p_ctr (parent k₂) + WithLp.toLp 2 ![0, a]) - (p_ctr (parent k₂) + WithLp.toLp 2 ![0, b]) =
              WithLp.toLp 2 ![0, a - b] := fun a b => by
          ext t; fin_cases t
          · change (p_ctr (parent k₂) 0 + 0) - (p_ctr (parent k₂) 0 + 0) = 0; ring
          · change (p_ctr (parent k₂) 1 + a) - (p_ctr (parent k₂) 1 + b) = a - b; ring
        rw [hvec, swP1LinkA03_norm_e1]
        cases h1 : signB k₁ <;> cases h2 : signB k₂
        · exact (hsb (h1.trans h2.symm)).elim
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [show -((1 / 2 : ℝ) * R_c (parent k₂)) - (1 / 2 : ℝ) * R_c (parent k₂) = -R_c (parent k₂) by ring,
            abs_neg, abs_of_pos (hRc_bd _).1]
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [show (1 / 2 : ℝ) * R_c (parent k₂) - -((1 / 2 : ℝ) * R_c (parent k₂)) = R_c (parent k₂) by ring,
            abs_of_pos (hRc_bd _).1]
        · exact (hsb (h1.trans h2.symm)).elim
      dsimp only [δ_sub]; rw [hdiff, ← hp]; linarith [(hRc_bd (parent k₁)).1]
    · have hfar := hRc_pw hp
      have htri : ‖p_ctr (parent k₁) - p_ctr (parent k₂)‖ ≤
          ‖u_sub k₁ - p_ctr (parent k₁)‖ + ‖u_sub k₁ - u_sub k₂‖ + ‖u_sub k₂ - p_ctr (parent k₂)‖ := by
        have hEq : p_ctr (parent k₁) - p_ctr (parent k₂) =
            (-(u_sub k₁ - p_ctr (parent k₁))) + (u_sub k₁ - u_sub k₂) + (u_sub k₂ - p_ctr (parent k₂)) := by abel
        calc ‖p_ctr (parent k₁) - p_ctr (parent k₂)‖
            ≤ ‖(-(u_sub k₁ - p_ctr (parent k₁))) + (u_sub k₁ - u_sub k₂)‖ + ‖u_sub k₂ - p_ctr (parent k₂)‖ := by
              rw [hEq]; exact norm_add_le _ _
          _ ≤ ‖-(u_sub k₁ - p_ctr (parent k₁))‖ + ‖u_sub k₁ - u_sub k₂‖ + ‖u_sub k₂ - p_ctr (parent k₂)‖ := by
              linarith [norm_add_le (-(u_sub k₁ - p_ctr (parent k₁))) (u_sub k₁ - u_sub k₂)]
          _ = _ := by rw [norm_neg]
      dsimp only [δ_sub]
      linarith [hoff_norm k₁, hoff_norm k₂, (hRc_bd (parent k₁)).1, (hRc_bd (parent k₂)).1]
  refine ⟨R_src, R_c, u_sub, δ_sub, hRsrc0, hRsrc_lt,
    fun i => ⟨(hRc_bd i).1, (hRc_bd i).2, by linarith [hRc_in i, (hRc_bd i).1]⟩,
    fun i₁ i₂ hne => by linarith [hRc_pw hne, (hRc_bd i₁).1, (hRc_bd i₂).1],
    fun k => div_pos (hRc_bd _).1 (by norm_num), hsub_in, hsub_pw, ?_⟩
  intro i k_p k_m
  have hpp : parent k_p = i := by ext; simp [parent, k_p, i.2]
  have hpm : parent k_m = i := by ext; simp [parent, k_m, show ¬(i.1 + n < n) by omega]
  have hsp : signB k_p = true := by simp [signB, k_p, i.2]
  have hsm : signB k_m = false := by simp [signB, k_m, show ¬(i.1 + n < n) by omega]
  have hδp : δ_sub k_p = R_c i / 8 := by dsimp only [δ_sub]; rw [hpp]
  have hδm : δ_sub k_m = R_c i / 8 := by dsimp only [δ_sub]; rw [hpm]
  refine ⟨by dsimp only [u_sub]; rw [hpp, hsp]; simp only [↓reduceIte],
    by dsimp only [u_sub]; rw [hpm, hsm]; simp only [Bool.false_eq_true, ↓reduceIte], hδp, hδm, ?_, ?_⟩
  · intro v hv
    rw [Metric.mem_ball, dist_eq_norm]
    have h1 : ‖v - u_sub k_p‖ ≤ (3 / 2 : ℝ) * δ_sub k_p := by simpa [Metric.mem_closedBall, dist_eq_norm] using hv
    have h2 : ‖u_sub k_p - p_ctr i‖ = (1 / 2 : ℝ) * R_c i := by simpa only [hpp] using hoff_norm k_p
    have htri : ‖v - p_ctr i‖ ≤ ‖v - u_sub k_p‖ + ‖u_sub k_p - p_ctr i‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (v - u_sub k_p) (u_sub k_p - p_ctr i)
    linarith [(hRc_bd i).1]
  · intro v hv
    rw [Metric.mem_ball, dist_eq_norm]
    have h1 : ‖v - u_sub k_m‖ ≤ (3 / 2 : ℝ) * δ_sub k_m := by simpa [Metric.mem_closedBall, dist_eq_norm] using hv
    have h2 : ‖u_sub k_m - p_ctr i‖ = (1 / 2 : ℝ) * R_c i := by simpa only [hpm] using hoff_norm k_m
    have htri : ‖v - p_ctr i‖ ≤ ‖v - u_sub k_m‖ + ‖u_sub k_m - p_ctr i‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (v - u_sub k_m) (u_sub k_m - p_ctr i)
    linarith [(hRc_bd i).1]

end MultiPSpacing

/-! ## Section 2: Finite Disjoint-Support `SmoothDiffeo4D` Composition & Zero-Wall Exterior Gate -/

section DisjointCompAndGate

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- **Finite Pairwise-Disjoint-Support `SmoothDiffeo4D M` Composition (`swP1LinkA03_fin_comp_disjoint_support_diffeos`)**:
Composes any `k` global `SmoothDiffeo4D M`s supported inside pairwise-disjoint sets `S i` into ONE
global `SmoothDiffeo4D M` `Φ_all` that fixes every point outside `⋃ i, S i` and agrees pointwise
with `Φ i` on every `S i` (preserving every A-partner `SwAlphaBody_09/10` and B-partner `SwV3BGlue_06`
push + `#235` exit rims simultaneously on a single branch cap!). -/
theorem swP1LinkA03_fin_comp_disjoint_support_diffeos
    {k : ℕ} (Φ : Fin k → SmoothDiffeo4D M) (S : Fin k → Set M)
    (hPW : Pairwise (Disjoint on S))
    (hOut : ∀ i x, x ∉ S i → Φ i x = x)
    (hMaps : ∀ i, MapsTo (Φ i) (S i) (S i)) :
    ∃ Φ_all : SmoothDiffeo4D M,
      (∀ x, (∀ i, x ∉ S i) → Φ_all x = x) ∧
      (∀ i x, x ∈ S i → Φ_all x = Φ i x) ∧
      MapsTo Φ_all (⋃ i, S i) (⋃ i, S i) := by
  induction k with
  | zero =>
    exact ⟨SmoothDiffeo4D.refl M, fun _ _ => rfl, fun i => i.elim0, fun _ hx => hx⟩
  | succ k ih =>
    obtain ⟨Φ_prev, hP_out, hP_on, _⟩ :=
      ih (fun i => Φ i.castSucc) (fun i => S i.castSucc)
        (fun i j hij => hPW (Fin.castSucc_injective k |>.ne hij))
        (fun i => hOut i.castSucc) (fun i => hMaps i.castSucc)
    let Φ_all : SmoothDiffeo4D M := Φ_prev.trans (Φ (Fin.last k))
    have hOn : ∀ i x, x ∈ S i → Φ_all x = Φ i x := fun i x hx => by
      change Φ (Fin.last k) (Φ_prev x) = Φ i x
      refine Fin.lastCases ?_ (fun j => ?_) i hx
      · intro hxl
        have hnot : ∀ j : Fin k, x ∉ S j.castSucc := fun j hxj =>
          Set.disjoint_left.mp (hPW (Fin.castSucc_lt_last j).ne) hxj hxl
        rw [hP_out x hnot]
      · intro hxj
        rw [hP_on j x hxj]
        have hnot : Φ j.castSucc x ∉ S (Fin.last k) :=
          Set.disjoint_left.mp (hPW (Fin.castSucc_lt_last j).ne) (hMaps j.castSucc hxj)
        exact hOut (Fin.last k) _ hnot
    refine ⟨Φ_all, fun x hx => ?_, hOn, fun x hx => ?_⟩
    · change Φ (Fin.last k) (Φ_prev x) = x
      rw [hP_out x (fun j => hx j.castSucc), hOut (Fin.last k) x (hx (Fin.last k))]
    · rcases Set.mem_iUnion.mp hx with ⟨i, hxi⟩
      rw [hOn i x hxi]
      exact Set.mem_iUnion.mpr ⟨i, hMaps i hxi⟩

/-- **Zero-Wall (`m = 0`) Punctured-Cap Exterior Gate for `Sub24_08D` (`swP1LinkA03_zeroWall_puncturedCap_exteriorGate_for_sub24_08D`)**:
Polymorphic upgrade (via compiled `SwP1LinkB_02`) for any A+B unified zero-wall-hit pushed cap
`C : SmoothCap4D b` with `g` excised `#235` puncture disks `(u, δ, ε)`:
- Discharges `Sub24_08D.hOutside_clear` at `m = 0` (`∀ u' ∈ OpenD2, (∀ j, δ j ≤ ‖u' - u j‖) → ∀ v, C'.disc.extMap (u', v) ∉ Z`);
- Forces `σ = 1` on ALL `g` puncture collars `closedBall (u j) ((1 + ε j) * δ j)` AND on the native
  outer collar `r_c ≤ ‖u'‖`, preserving `Sub24_08D.hRim_in` verbatim for every `#235` exit rim (`#416` #2);
- Preserves `C'.disc.core = C.disc.core`, punctured-base injectivity `Sub24_08D.hC_inj`, and BOTH
  closed/open punctured-base carrier inclusions (`#416` #1)! -/
theorem swP1LinkA03_zeroWall_puncturedCap_exteriorGate_for_sub24_08D
    {K' : Set M} {b : FramedDiskBoundary M K'} (C : SmoothCap4D b)
    {Z : Set M} (hZ : IsClosed Z) {g : ℕ}
    (u : Fin g → Euc 2) (δ ε : Fin g → ℝ)
    (hδ0 : ∀ j, 0 < δ j) (hε0 : ∀ j, 0 < ε j)
    {r_c : ℝ} (hr_c1 : r_c < 1)
    (hcore : ∀ u' : ClosedD2, (∀ j : Fin g, δ j ≤ ‖u'.1 - u j‖) → ‖u'.1‖ ≤ r_c → C.disc.core u' ∉ Z)
    (hkeep_in : ∀ (j : Fin g) (p : StandardHandle),
      p.1.1 ∈ Metric.closedBall (u j) ((1 + ε j) * δ j) →
      (∀ l : Fin g, δ l ≤ ‖p.1.1 - u l‖) → ‖p.1.1‖ ≤ r_c → C.disc.framing p ∉ Z)
    (hcollar : ∀ p : StandardHandle, r_c ≤ ‖p.1.1‖ → ‖p.1.1‖ < 1 → C.disc.framing p ∉ Z)
    (hC_inj : Set.InjOn C.disc.extMap
      (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖})) :
    let P_keep : Set (Euc 2) := ⋃ j : Fin g, Metric.closedBall (u j) ((1 + ε j) * δ j)
    ∃ (C' : SmoothCap4D b) (σ : Euc 2 → ℝ),
      ContDiff ℝ ∞ σ ∧ (∀ u', 0 < σ u' ∧ σ u' ≤ 1) ∧
      (∀ u', u' ∈ P_keep ∨ r_c ≤ ‖u'‖ → σ u' = 1) ∧
      (∀ u' : ClosedD2, C'.disc.core u' = C.disc.core u') ∧
      (∀ p : StandardHandle, p.1.1 ∈ P_keep ∨ r_c ≤ ‖p.1.1‖ → C'.disc.framing p = C.disc.framing p) ∧
      (∀ (j : Fin g) (q : attachingRegion),
        C'.disc.extMap (euc2ProdToEuc4 (u j + δ j • q.1.1.1, q.1.2.1)) =
          C.disc.extMap (euc2ProdToEuc4 (u j + δ j • q.1.1.1, q.1.2.1))) ∧
      Set.InjOn C'.disc.extMap
        (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖}) ∧
      C'.disc.framing '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖} ⊆
        C.disc.framing '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖} ∧
      C'.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧ ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖} ⊆
        C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧ ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖} ∧
      (∀ (u' : Euc 2), ‖u'‖ < 1 → (∀ j : Fin g, δ j ≤ ‖u' - u j‖) →
        ∀ v : ClosedD2, C'.disc.extMap (euc2ProdToEuc4 (u', v.1)) ∉ Z) := by
  intro P_keep
  let E : Set (Euc 2) := {u' : Euc 2 | ∀ j : Fin g, δ j ≤ ‖u' - u j‖}
  have hE_cl : IsClosed E := by
    have hEq : E = ⋂ j : Fin g, {u' : Euc 2 | δ j ≤ ‖u' - u j‖} := by ext u'; simp [E]
    rw [hEq]
    exact isClosed_iInter fun j => isClosed_le continuous_const ((continuous_id.sub continuous_const).norm)
  have hP_cl : IsClosed P_keep := isClosed_iUnion_of_finite fun _ => Metric.isClosed_closedBall
  obtain ⟨C', σ, hσ_cd, hσ_bd, hσ_fix, hC'_ext, hC'_core, hC'_fr, _, hC'_clear⟩ :=
    swP1LinkB02_selective_exterior_same_native_collar_gen C hZ hE_cl hP_cl hr_c1
      hcore (fun p hp hE' hr => by rcases Set.mem_iUnion.mp hp with ⟨j, hj⟩; exact hkeep_in j p hj hE' hr) hcollar
  have hScale_handle (p : StandardHandle) :
      ∃ q : StandardHandle, q.1 = p.1 ∧
        swP1LinkB02Scale4 σ (handleToEuc4 p) = handleToEuc4 q := by
    let q : StandardHandle :=
      (p.1, ⟨σ p.1.1 • p.2.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hσ_bd p.1.1).1.le]
        nlinarith [(hσ_bd p.1.1).2, mem_closedBall_zero_iff.mp p.2.2, norm_nonneg p.2.1]⟩)
    refine ⟨q, rfl, ?_⟩
    simp [swP1LinkB02Scale4, handleToEuc4, q, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
  refine ⟨C', σ, hσ_cd, hσ_bd, hσ_fix, hC'_core, hC'_fr, ?_, ?_, ?_, ?_, fun u' hu1 hE' v => hC'_clear u' hE' hu1 v⟩
  · intro j q
    rw [hC'_ext]
    have hmem : u j + δ j • q.1.1.1 ∈ P_keep := by
      refine Set.mem_iUnion.mpr ⟨j, ?_⟩
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (hδ0 j).le, mem_sphere_zero_iff_norm.mp q.2, mul_one]
      nlinarith [hδ0 j, hε0 j]
    have hσ1 : σ (u j + δ j • q.1.1.1) = 1 := hσ_fix _ (Or.inl hmem)
    congr 1
    simp [swP1LinkB02Scale4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4, hσ1]
  · rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ hEq
    rw [hC'_ext, hC'_ext] at hEq
    obtain ⟨q₁, hq₁1, hS₁⟩ := hScale_handle p₁
    obtain ⟨q₂, hq₂1, hS₂⟩ := hScale_handle p₂
    rw [hS₁, hS₂] at hEq
    have hqEq : handleToEuc4 q₁ = handleToEuc4 q₂ :=
      hC_inj ⟨q₁, by simpa [hq₁1] using hp₁, rfl⟩ ⟨q₂, by simpa [hq₂1] using hp₂, rfl⟩ hEq
    rw [← hS₁, ← hS₂] at hqEq
    have hfst : p₁.1.1 = p₂.1.1 := by
      have h := congrArg euc4FstCLM hqEq
      simpa [swP1LinkB02Scale4, handleToEuc4, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using h
    have hsnd : σ p₁.1.1 • p₁.2.1 = σ p₂.1.1 • p₂.2.1 := by
      have h := congrArg euc4SndCLM hqEq
      simpa [swP1LinkB02Scale4, handleToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using h
    rw [hfst] at hsnd
    have hp2Eq : p₁.2.1 = p₂.2.1 := smul_right_injective (Euc 2) (hσ_bd p₂.1.1).1.ne' hsnd
    simp [handleToEuc4, hfst, hp2Eq]
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨q, hq1, hSq⟩ := hScale_handle p
    refine ⟨q, by simpa [hq1] using hp, ?_⟩
    rw [← C.disc.extMap_eq, ← hSq, ← hC'_ext, C'.disc.extMap_eq]
  · rintro _ ⟨p, ⟨hpO, hpD⟩, rfl⟩
    obtain ⟨q, hq1, hSq⟩ := hScale_handle p
    refine ⟨q, ⟨by simpa [hq1] using hpO, by simpa [hq1] using hpD⟩, ?_⟩
    rw [← C.disc.extMap_eq, ← hSq, ← hC'_ext, C'.disc.extMap_eq]

end DisjointCompAndGate

#print axioms Poincare4DModern.Core.swP1LinkA03_exists_multiP_punctureChain
#print axioms Poincare4DModern.Core.swP1LinkA03_exists_twoSubDisks_perCrossing
#print axioms Poincare4DModern.Core.swP1LinkA03_fin_comp_disjoint_support_diffeos
#print axioms Poincare4DModern.Core.swP1LinkA03_zeroWall_puncturedCap_exteriorGate_for_sub24_08D

end Poincare4DModern.Core
