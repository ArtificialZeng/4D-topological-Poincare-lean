/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwMultiGlue_05B_UnifiedTorusDockPushAndBends4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwMultiGlue_04_UniversalGermExpandAndZeroWallP1Base4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Path Alpha Multi-Crossing Glue Module 05: Unified A+B Single-Branch Zero-Wall Punctured Base & `2n` `#235` Quarter-Bends (`SwMultiGlue_05`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwMultiGlue_05_Gap1UnifiedABPuncturedBaseAndQuarterBends4D`)

Unites `SwMultiGlue_04` (source-local self-hit-safe full-4D-framed germ expansion) +
`SwMultiGlue_05B` (unified flank-safe unsheared 2-hit finger push + `2n` full-4D-fiber `#235`
quarter-bends) + `SwP1LinkB_02` (selective `P_keep`-preserving exterior gate) into ONE zero-wall-hit
punctured base cap `C_out` + `2n` pairwise-disjoint `#235` quarter-bends for ANY positive branch
across ALL `n` (`1 ≤ n`) mixed A+B crossings simultaneously!
All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section SingleBranchUnifiedGap1

private lemma swMultiGlue05_normalFlip_euc2Prod (σ : Bool) (u v : Euc 2) :
    cdxAstraV3B_normalFlip σ (euc2ProdToEuc4 (u, v)) =
      euc2ProdToEuc4 (u, swRSpliceReflY2D (!σ) v) := by
  have hrel := swRSpliceReflY2D_apply (!σ) v
  cases σ
  · ext i; fin_cases i
    · rfl
    · rfl
    · change v 0 = (swRSpliceReflY2D true v) 0
      have h1 := hrel.1
      simpa only [Bool.not_false] using h1.symm
    · simpa [cdxAstraV3B_normalFlip, cdxAstraV3B_coordinateFlip, euc2ProdToEuc4, mkEuc4] using hrel.2.symm
  · ext i; fin_cases i
    · rfl
    · rfl
    · change v 0 = (swRSpliceReflY2D false v) 0
      have h1 := hrel.1
      simpa only [Bool.not_true] using h1.symm
    · change -((euc2ProdToEuc4 (u, v)) 3) = (swRSpliceReflY2D false v) 1
      have h2 := hrel.2
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h2
      rw [h2]; rfl

private lemma swMultiGlue05_normalFlip_norm (σ : Bool) (z : Euc4) :
    ‖cdxAstraV3B_normalFlip σ z‖ = ‖z‖ := by
  have hsq : ‖cdxAstraV3B_normalFlip σ z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_four]
    cases σ
    · rfl
    · change ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 + ‖z 2‖ ^ 2 + ‖-(z 3)‖ ^ 2 = _
      rw [norm_neg]
  nlinarith [norm_nonneg (cdxAstraV3B_normalFlip σ z), norm_nonneg z]

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Two vectors of `ℝ⁴` with equal entries are equal. -/
private lemma swMultiGlue05_vec4_congr {a b c d a' b' c' d' : ℝ} (h0 : a = a') (h1 : b = b') (h2 : c = c') (h3 : d = d') :
    (WithLp.toLp 2 ![a, b, c, d] : Euc4) = WithLp.toLp 2 ![a', b', c', d'] := by
  rw [h0, h1, h2, h3]

/-- **Single-Branch Unified Mixed A+B Multi-Crossing Zero-Wall Punctured Base & `2n` `#235` Quarter-Bends
(`swMultiGlue05_singleBranch_mixedAB_puncturedBase_and_2n_quarterBends`)**:
Combines `SwMultiGlue_04` (self-hit-safe source-local full-4D-framed germ expansion across ALL `n` mixed A+B
crossings on one positive branch `C₀ : SmoothCap4D b`), Section 2 (unified flank-safe unsheared 2-hit finger
push + `2n` full-4D-fiber `#235` quarter-bends), AND `SwP1LinkB_02` (selective `P_keep`-preserving exterior
gate!) into ONE zero-wall-hit punctured base cap `C_out : SmoothCap4D b` + `2n` pairwise-disjoint `#235`
quarter-bends `A_bend : Fin (n + n) → Cdx25B2RegularAnnulus M` satisfying:
- Exact `Sub24_08D` / `SwRSplice_04` spacing (`hu_col_in`, `hu_col_disj`, `ε_p = 1/512`, `0 < R_src < r_c`);
- Verbatim full-4D-fiber `Sub24_08D.hRim_in` on ALL `2n` puncture rims;
- Exact `#235` exterior normal-shell rims at `s = 3/2` for both flanks of every crossing `i : Fin n`;
- ZERO `Z_wall` hits on the ENTIRE punctured open base (`hZeroWall` across FULL `ClosedD2`) AND on all `2n` bends;
- Exact native outer-collar preservation (`r_c ≤ ‖p.1‖ → C_out.disc.framing p = C₀.disc.framing p`);
- Exact punctured-base carrier containment inside `range C₀.disc.framing ∪ ⋃ i, (S_pre i ∪ Φ_sub i '' U_sub)`! -/
theorem swMultiGlue05_singleBranch_mixedAB_puncturedBase_and_2n_quarterBends
    {L : Set M} {b : FramedDiskBoundary M L} (C₀ : SmoothCap4D b)
    {n : ℕ} (hn : 1 ≤ n) (u₀ : Fin n → ClosedD2) (a : Fin n → ℝ)
    {r_c : ℝ} (_hrc0 : 0 < r_c) (hrc1 : r_c < 1)
    (ha0 : ∀ i, 0 < a i)
    (hIn_rc : ∀ i, ‖(u₀ i).1‖ + 2 * a i < r_c)
    (hSep : Pairwise fun i j : Fin n => Disjoint (Metric.ball (u₀ i).1 (2 * a i)) (Metric.ball (u₀ j).1 (2 * a j)))
    (Φ_sub : Fin n → Euc4 → M)
    (hΦ_cd : ∀ i, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ_sub i)
      {z : Euc4 | |z 0| < 3 / 16 ∧ |z 1| < 11 / 16 ∧ ‖euc4SndCLM z‖ < 2})
    (hΦ_bij : ∀ i, ∀ z ∈ {z : Euc4 | |z 0| < 3 / 16 ∧ |z 1| < 11 / 16 ∧ ‖euc4SndCLM z‖ < 2},
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_sub i z) ∘ Φ_sub i) z))
    (hΦ_inj : ∀ i, Set.InjOn (Φ_sub i) {z : Euc4 | |z 0| < 3 / 16 ∧ |z 1| < 11 / 16 ∧ ‖euc4SndCLM z‖ < 2})
    (hΦ_pw : Pairwise (Disjoint on fun i : Fin n =>
      Φ_sub i '' {z : Euc4 | |z 0| < 3 / 16 ∧ |z 1| < 11 / 16 ∧ ‖euc4SndCLM z‖ < 2}))
    (Φ_pre : Fin n → SmoothDiffeo4D M) (S_pre : Fin n → Set M)
    (hSpre_cl : ∀ i, IsClosed (S_pre i))
    (hSpre_fix : ∀ i y, y ∉ S_pre i → Φ_pre i y = y)
    (hHit : ∀ i, Φ_pre i (C₀.disc.core (u₀ i)) = Φ_sub i (WithLp.toLp 2 ![0, 0, 9 / 8, 0]))
    (hClean : ∀ i, Disjoint
      (S_pre i ∪ Φ_sub i '' {z : Euc4 | |z 0| < 3 / 16 ∧ |z 1| < 11 / 16 ∧ ‖euc4SndCLM z‖ < 2})
      (L ∪ Set.range b.map))
    (hAnn : ∀ i (u : ClosedD2), a i / 2 ≤ ‖u.1 - (u₀ i).1‖ → ‖u.1 - (u₀ i).1‖ ≤ a i →
      C₀.disc.core u ∉ (S_pre i ∪ Φ_sub i '' {z : Euc4 | |z 0| < 3 / 16 ∧ |z 1| < 11 / 16 ∧ ‖euc4SndCLM z‖ < 2}))
    -- Closed wall/obstacle `Z_wall` (`v6StepDKbB Qv`):
    {Z_wall : Set M} (hZ_cl : IsClosed Z_wall)
    (hZ_pre : ∀ i, Disjoint (S_pre i) Z_wall)
    (hZ_dock : ∀ i, ∀ z ∈ {z : Euc4 | |z 0| < 3 / 16 ∧ |z 1| < 11 / 16 ∧ ‖euc4SndCLM z‖ < 2},
      ((3 / 8 ≤ |z 1| ∧ |z 1| ≤ 5 / 8) ∨ (1 < ‖euc4SndCLM z‖ ∧ |z 3| ≤ 1 / 2)) → Φ_sub i z ∉ Z_wall)
    (hZ_core0 : ∀ u : ClosedD2, ‖u.1‖ ≤ r_c → (∀ i, a i ≤ ‖u.1 - (u₀ i).1‖) → C₀.disc.core u ∉ Z_wall)
    (hZ_col0 : ∀ p : StandardHandle, r_c ≤ ‖p.1.1‖ → ‖p.1.1‖ < 1 → C₀.disc.framing p ∉ Z_wall)
    -- Pre-hit approach neck entry: either `Φ_sub i '' U_sub` clears `Z_wall` (A-partner `SwAlphaBody_10`),
    -- or `Φ_pre i (C₀.disc.core u)` stays outside `B_tot` / enters on the horizontal front sheet (B-partner)!
    (hPre_entry : ∀ i (u : ClosedD2), ‖u.1 - (u₀ i).1‖ < a i →
      C₀.disc.core u ∉ Z_wall ∧
      (Disjoint (Φ_sub i '' {z : Euc4 | |z 0| < 3 / 16 ∧ |z 1| < 11 / 16 ∧ ‖euc4SndCLM z‖ < 2}) Z_wall ∨
       Φ_pre i (C₀.disc.core u) ∉ Φ_sub i '' {z : Euc4 | |z 0| < 1 / 8 ∧ |z 1| < 21 / 32 ∧ |z 2| < 73 / 64 ∧ |z 3| < 19 / 16} ∨
       ∃ z ∈ {z : Euc4 | |z 0| < 3 / 16 ∧ |z 1| < 11 / 16 ∧ ‖euc4SndCLM z‖ < 2},
         Φ_pre i (C₀.disc.core u) = Φ_sub i z ∧ |z 0| ≤ 1 / 16 ∧ |z 2 - 9 / 8| ≤ 1 / 8192 ∧ |z 3| < 1 / 8)) :
    let U_sub : Set Euc4 := {z : Euc4 | |z 0| < 3 / 16 ∧ |z 1| < 11 / 16 ∧ ‖euc4SndCLM z‖ < 2}
    let ε_p : Fin (n + n) → ℝ := fun _ => 1 / 512
    ∃ (C_out : SmoothCap4D b) (R_src : ℝ) (u_p : Fin (n + n) → Euc 2) (δ_p : Fin (n + n) → ℝ)
      (A_bend : Fin (n + n) → Cdx25B2RegularAnnulus M) (σ_out : Fin n → Bool) (scale_out : Fin n → ℝ),
      0 < R_src ∧ R_src < r_c ∧
      (∀ j : Fin (n + n), 0 < δ_p j ∧ ‖u_p j‖ + (1 + ε_p j) * δ_p j < R_src) ∧
      Pairwise (fun j₁ j₂ : Fin (n + n) =>
        (1 + ε_p j₁) * δ_p j₁ + (1 + ε_p j₂) * δ_p j₂ < ‖u_p j₁ - u_p j₂‖) ∧
      (∀ i : Fin n, 0 < scale_out i ∧ scale_out i ≤ 1 / 8192) ∧
      -- Verbatim full-4D-fiber `Sub24_08D.hRim_in` on ALL `2n` puncture rims!
      (∀ (j : Fin (n + n)) (q : attachingRegion),
        (A_bend j).F (handleToEuc4 q.1) = C_out.disc.extMap (euc2ProdToEuc4 (u_p j + δ_p j • q.1.1.1, q.1.2.1))) ∧
      -- Exact `#235` exterior normal-shell rims at `s = 3/2` for both flanks of every crossing `i : Fin n`!
      (∀ (i : Fin n) (q : attachingRegion),
        let k_p : Fin (n + n) := ⟨i.1, by omega⟩
        let k_m : Fin (n + n) := ⟨i.1 + n, by omega⟩
        let s_sig : ℝ := if σ_out i then 1 else -1
        (A_bend k_p).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = Φ_sub i (euc2ProdToEuc4
          (WithLp.toLp 2 ![scale_out i * q.1.2.1 0, 1 / 2 + 1 / 64],
           (67 / 64 + s_sig * ((1 / 512 : ℝ) * (scale_out i / 9)) * q.1.2.1 1) • q.1.1.1)) ∧
        (A_bend k_m).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = Φ_sub i (euc2ProdToEuc4
          (WithLp.toLp 2 ![scale_out i * q.1.2.1 0, -(1 / 2) - 1 / 64],
           (67 / 64 + s_sig * ((1 / 512 : ℝ) * (scale_out i / 9)) * q.1.2.1 1) • tgReflX2D false q.1.1.1))) ∧
      -- Pairwise-disjoint, wall-clear, `U_sub`-contained quarter-bends with `< 17/16` separation on `1 < ‖fst z‖`!
      Pairwise (Disjoint on fun j : Fin (n + n) => (A_bend j).F '' cdx25B_annulus) ∧
      (∀ j : Fin (n + n), Disjoint ((A_bend j).F '' cdx25B_annulus) Z_wall) ∧
      (∀ i : Fin n,
        let k_p : Fin (n + n) := ⟨i.1, by omega⟩
        let k_m : Fin (n + n) := ⟨i.1 + n, by omega⟩
        (∀ z ∈ cdx25B_annulus, ∃ w ∈ U_sub, (A_bend k_p).F z = Φ_sub i w ∧
          3 / 8 < w 1 ∧ w 1 < 5 / 8 ∧ 1 < ‖euc4SndCLM w‖ ∧ (1 < ‖euc4FstCLM z‖ → ‖euc4SndCLM w‖ < 17 / 16)) ∧
        (∀ z ∈ cdx25B_annulus, ∃ w ∈ U_sub, (A_bend k_m).F z = Φ_sub i w ∧
          -(5 / 8) < w 1 ∧ w 1 < -(3 / 8) ∧ 1 < ‖euc4SndCLM w‖ ∧ (1 < ‖euc4FstCLM z‖ → ‖euc4SndCLM w‖ < 17 / 16))) ∧
      -- Native outer-collar preservation & exact carrier bound:
      (∀ p : StandardHandle, r_c ≤ ‖p.1.1‖ → C_out.disc.framing p = C₀.disc.framing p) ∧
      Set.range C_out.disc.framing ⊆ Set.range C₀.disc.framing ∪ ⋃ i : Fin n, (S_pre i ∪ Φ_sub i '' U_sub) ∧
      -- ZERO `Z_wall` hits on ENTIRE punctured open base across FULL `ClosedD2` (`SwRSplice_04.hZeroWall`)!
      (∀ (u' : Euc 2), ‖u'‖ < 1 → (∀ j : Fin (n + n), δ_p j ≤ ‖u' - u_p j‖) →
        ∀ v : ClosedD2, C_out.disc.extMap (euc2ProdToEuc4 (u', v.1)) ∉ Z_wall) := by
  classical
  intro U_sub ε_p
  let ρ_s : ℝ := 1 / 4096
  let cP : Euc 2 := WithLp.toLp 2 ![(9 / 2) * ρ_s, 0]
  let cM : Euc 2 := WithLp.toLp 2 ![-(9 / 2) * ρ_s, 0]
  have hU_open : IsOpen U_sub :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  -- Step 1: Build per-crossing unified unsheared 2-hit finger pushes `Φ_tor i` via Theorem 2A.
  let B_tot : Set Euc4 := {z : Euc4 | |z 0| < 1 / 8 ∧ |z 1| < 21 / 32 ∧ |z 2| < 73 / 64 ∧ |z 3| < 19 / 16}
  let K_tot : Set Euc4 := {z : Euc4 | |z 0| ≤ 1 / 8 ∧ |z 1| ≤ 21 / 32 ∧ |z 2| ≤ 73 / 64 ∧ |z 3| ≤ 19 / 16}
  have hKtot_cpt : IsCompact K_tot := by
    have hcl : IsClosed K_tot :=
      (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
        ((isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const).inter
          ((isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous.abs continuous_const).inter
            (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.abs continuous_const)))
    refine (isCompact_closedBall (0 : Euc4) 3).of_isClosed_subset hcl fun z hz => ?_
    rw [mem_closedBall_zero_iff]
    have hsq : ‖z‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 + (z 2) ^ 2 + (z 3) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [Real.norm_eq_abs, sq_abs]
    have h0 : (z 0) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 0), hz.1]
    have h1 : (z 1) ^ 2 ≤ (21 / 32 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 1), hz.2.1]
    have h2 : (z 2) ^ 2 ≤ (73 / 64 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 2), hz.2.2.1]
    have h3 : (z 3) ^ 2 ≤ (19 / 16 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 3), hz.2.2.2]
    nlinarith [norm_nonneg z]
  have hKtot_U : K_tot ⊆ U_sub := fun z hz => by
    refine ⟨hz.1.trans_lt (by norm_num), hz.2.1.trans_lt (by norm_num), ?_⟩
    have hsq := swMultiGlue05_snd_norm_sq z
    have h2 : (z 2) ^ 2 ≤ (73 / 64 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 2), hz.2.2.1]
    have h3 : (z 3) ^ 2 ≤ (19 / 16 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 3), hz.2.2.2]
    nlinarith [norm_nonneg (euc4SndCLM z)]
  have hTor_ex (i : Fin n) :=
    swMultiGlue05_unified_torusDock_unshearedPush (Φ_sub i) (hΦ_cd i) (hΦ_bij i) (hΦ_inj i)
  choose Φ_tor hBtot_U hTor_out hTor_maps hTor_pos hTor_neg _ hTor_sheet using hTor_ex
  -- Step 2: Front-door chart `L_front z := ![z 2, z 0, 9/8 + (1/256) * z 3, z 1]` on `closedBall 0 (3/64) ⊆ U_fr`.
  let L_front : Euc4 → Euc4 := fun z => WithLp.toLp 2 ![z 2, z 0, 9 / 8 + (1 / 512 : ℝ) * z 3, z 1]
  let L_inv : Euc4 → Euc4 := fun w => WithLp.toLp 2 ![w 1, w 3, w 0, 512 * (w 2 - 9 / 8)]
  have hLf_cd : ContDiff ℝ ∞ L_front :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.contDiff.comp (contDiff_pi.mpr fun k => by
      fin_cases k
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff
      · exact contDiff_const.add (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff)
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff)
  have hLi_cd : ContDiff ℝ ∞ L_inv :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.contDiff.comp (contDiff_pi.mpr fun k => by
      fin_cases k
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff
      · exact contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff.sub contDiff_const))
  have hLf_left (z : Euc4) : L_inv (L_front z) = z := by
    ext k; fin_cases k <;> (simp [L_front, L_inv])
  have hLf_bij (z : Euc4) : Function.Bijective (fderiv ℝ L_front z) := by
    have hcomp : fderiv ℝ L_inv (L_front z) ∘L fderiv ℝ L_front z = ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp z (hLi_cd.differentiable (by simp) _) (hLf_cd.differentiable (by simp) z),
        show L_inv ∘ L_front = id from funext hLf_left, fderiv_id]
    have hinj : Function.Injective (fderiv ℝ L_front z) := fun v₁ v₂ hv => by
      have h1 := congrArg (fun T : Euc4 →L[ℝ] Euc4 => T v₁) hcomp
      have h2 := congrArg (fun T : Euc4 →L[ℝ] Euc4 => T v₂) hcomp
      simpa [ContinuousLinearMap.comp_apply] using h1.symm.trans ((congrArg _ hv).trans h2)
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let U_fr : Set Euc4 := Metric.ball (0 : Euc4) (1 / 16)
  have hLf_maps : MapsTo L_front U_fr U_sub := fun z hz => by
    have hc (k : Fin 4) : |z k| < 1 / 16 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le z k).trans_lt (mem_ball_zero_iff.mp hz)
    refine ⟨by change |z 2| < 3 / 16; linarith [hc 2], by change |z 0| < 11 / 16; linarith [hc 0], ?_⟩
    have hsq := swMultiGlue05_snd_norm_sq (L_front z)
    change ‖euc4SndCLM (L_front z)‖ ^ 2 = (9 / 8 + (1 / 512 : ℝ) * z 3) ^ 2 + (z 1) ^ 2 at hsq
    have h2 : |9 / 8 + (1 / 512 : ℝ) * z 3| ≤ 19 / 16 :=
      abs_le.mpr ⟨by linarith [(abs_lt.mp (hc 3)).1], by linarith [(abs_lt.mp (hc 3)).2]⟩
    have h2s : (9 / 8 + (1 / 512 : ℝ) * z 3) ^ 2 ≤ (19 / 16 : ℝ) ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (9 / 8 + (1 / 512 : ℝ) * z 3)]
    have h3s : (z 1) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 1), hc 1]
    nlinarith [norm_nonneg (euc4SndCLM (L_front z))]
  let F_fr (i : Fin n) : Euc4 → M := Φ_sub i ∘ L_front
  have hFfr_cd (i : Fin n) : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (F_fr i) U_fr :=
    (hΦ_cd i).comp hLf_cd.contMDiff.contMDiffOn hLf_maps
  have hFfr_bij (i : Fin n) (z : Euc4) (hz : z ∈ U_fr) :
      Function.Bijective (fderiv ℝ (chartAt Euc4 (F_fr i z) ∘ F_fr i) z) := by
    let e := chartAt Euc4 (F_fr i z)
    have hD1 : DifferentiableAt ℝ (e ∘ Φ_sub i) (L_front z) :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp (L_front z)
          ((hΦ_cd i).contMDiffAt (hU_open.mem_nhds (hLf_maps hz))))).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ ((e ∘ Φ_sub i) ∘ L_front) z)
    rw [fderiv_comp z hD1 (hLf_cd.differentiable (by simp) z)]
    exact (hΦ_bij i (L_front z) (hLf_maps hz)).comp (hLf_bij z)
  have hFfr_inj (i : Fin n) : Set.InjOn (F_fr i) U_fr := fun z₁ hz₁ z₂ hz₂ hEq =>
    Function.LeftInverse.injective hLf_left (hΦ_inj i (hLf_maps hz₁) (hLf_maps hz₂) hEq)
  have hRoom_fr : Metric.closedBall (0 : Euc4) (3 / 64) ⊆ U_fr :=
    Metric.closedBall_subset_ball (by norm_num)
  have hSpush_cl (i : Fin n) : IsClosed (Φ_sub i '' K_tot) :=
    (hKtot_cpt.image_of_continuousOn ((hΦ_cd i).continuousOn.mono hKtot_U)).isClosed
  have hSub_tot (i : Fin n) :
      S_pre i ∪ F_fr i '' Metric.closedBall (0 : Euc4) (3 / 64) ∪ Φ_sub i '' K_tot ⊆
        S_pre i ∪ Φ_sub i '' U_sub := by
    refine Set.union_subset (Set.union_subset Set.subset_union_left ?_)
      ((Set.image_mono hKtot_U).trans Set.subset_union_right)
    rintro _ ⟨z, hz, rfl⟩; exact Or.inr ⟨L_front z, hLf_maps (hRoom_fr hz), rfl⟩
  -- Step 3: Build per-crossing germ-flatten + expansion + push directly (keeping `Φ_all i` in hand for neck wall-clear!).
  have hFlat_ex (i : Fin n) :=
    swMultiGlue04_universal_chart_pointHit_to_fullFramed_germ C₀ (u₀ i) (Φ_pre i)
      Metric.isOpen_ball (hFfr_cd i) (hFfr_bij i) (hFfr_inj i) (by norm_num : (0 : ℝ) < 3 / 64) hRoom_fr
      (by rw [hHit i]; change Φ_sub i (WithLp.toLp 2 ![0, 0, 9 / 8, 0]) = Φ_sub i (L_front 0)
          congr 1; ext k; fin_cases k <;> simp [L_front])
  choose σ_out Φ_flat d_germ hd0 hFlat_out hFlat_germ using hFlat_ex
  let ε_exp (i : Fin n) : ℝ := min (d_germ i) (a i / 2)
  have hεexp0 (i : Fin n) : 0 < ε_exp i := lt_min (hd0 i) (half_pos (ha0 i))
  choose k_exp Φ_exp hk0 hk1 hsmall hExp_eq hExp_out _ using fun i =>
    cdxSolV3B_expand_regular_dock Metric.isOpen_ball (hFfr_cd i) (hFfr_bij i) (hFfr_inj i)
      (by norm_num : (0 : ℝ) < 1 / 32) (by norm_num : (1 / 32 : ℝ) < 3 / 64) (hεexp0 i) hRoom_fr
  let S_all (i : Fin n) : Set M := S_pre i ∪ F_fr i '' Metric.closedBall (0 : Euc4) (3 / 64) ∪ Φ_sub i '' K_tot
  let Φ_all (i : Fin n) : SmoothDiffeo4D M := (Φ_pre i).trans ((Φ_flat i).trans ((Φ_exp i).trans (Φ_tor i)))
  have hSall_cl (i : Fin n) : IsClosed (S_all i) :=
    ((hSpre_cl i).union ((isCompact_closedBall (0 : Euc4) (3 / 64)).image_of_continuousOn
      ((hFfr_cd i).continuousOn.mono hRoom_fr)).isClosed).union (hSpush_cl i)
  have hFall_fix (i : Fin n) (y : M) (hy : y ∉ S_all i) : Φ_all i y = y := by
    have h1 : y ∉ S_pre i := fun h => hy (Or.inl (Or.inl h))
    have h2 : y ∉ F_fr i '' Metric.ball (0 : Euc4) (3 / 64) := fun h =>
      hy (Or.inl (Or.inr (Set.image_mono Metric.ball_subset_closedBall h)))
    have h3 : y ∉ Φ_sub i '' B_tot := fun h =>
      hy (Or.inr (Set.image_mono (show B_tot ⊆ K_tot from fun _ hz => ⟨hz.1.le, hz.2.1.le, hz.2.2.1.le, hz.2.2.2.le⟩) h))
    change Φ_tor i (Φ_exp i (Φ_flat i (Φ_pre i y))) = y
    rw [hSpre_fix i y h1, hFlat_out i y h2, hExp_out i y h2, hTor_out i y h3]
  obtain ⟨D, ρ_sl, hρ_sl, hD_fr_sl, _, hD_core_out, hD_fr_out, hD_range⟩ :=
    cdxSolV3B_source_local_fullFrame_push C₀ (fun i => (u₀ i).1) a ha0
      (fun i x hx => mem_ball_zero_iff.mpr (by
        have h1 : ‖x - (u₀ i).1‖ < 2 * a i := by simpa [Metric.mem_ball, dist_eq_norm] using hx
        have htri := norm_add_le (x - (u₀ i).1) (u₀ i).1; rw [sub_add_cancel] at htri
        linarith [hIn_rc i, hrc1, ha0 i]))
      hSep S_all Φ_all hSall_cl (fun i => (hClean i).mono_left (hSub_tot i)) hFall_fix
      (fun i u hlo hhi hm => hAnn i u hlo hhi (hSub_tot i hm))
      (fun i => k_exp i * (1 / 8192)) (fun i => mul_pos (hk0 i) (by norm_num))
  let scale_out (i : Fin n) : ℝ := ρ_sl i / k_exp i
  have hParams (i : Fin n) :
      0 < k_exp i ∧ k_exp i ≤ 1 ∧ 0 < scale_out i ∧ scale_out i ≤ 1 / 8192 ∧ k_exp i * (1 / 64) < a i / 2 :=
    ⟨hk0 i, hk1 i, div_pos (hρ_sl i).1 (hk0 i),
      (div_le_iff₀ (hk0 i)).mpr (by simpa only [mul_comm] using (hρ_sl i).2.2),
      (mul_le_mul_of_nonneg_left (by norm_num : (1 / 64 : ℝ) ≤ 1 / 32) (hk0 i).le).trans_lt
        ((hsmall i).trans_le (min_le_right _ _))⟩
  have hD_core_in (i : Fin n) (u : ClosedD2) (hu : ‖u.1 - (u₀ i).1‖ < a i) :
      D.disc.core u = Φ_all i (C₀.disc.core u) := by
    have h0 := hD_fr_sl i (u, ⟨0, mem_closedBall_self zero_le_one⟩) hu
    change D.disc.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩) = _
    rw [h0]; change Φ_all i (C₀.disc.extMap (euc2ProdToEuc4 (u.1, ρ_sl i • (0 : Euc 2)))) = _
    rw [smul_zero]; exact congrArg (Φ_all i) (C₀.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩))
  have hD_fr (i : Fin n) (u : Euc 2) (v : ClosedD2) (hu : ‖u‖ ≤ 1 / 64) :
      D.disc.extMap (euc2ProdToEuc4 ((u₀ i).1 + k_exp i • u, v.1)) =
        Φ_tor i (F_fr i (euc2ProdToEuc4 (u, swRSpliceReflY2D (!σ_out i) (scale_out i • v.1)))) := by
    let z_raw : Euc4 := euc2ProdToEuc4 (u, scale_out i • v.1)
    have hz_raw_le : ‖z_raw‖ ≤ 1 / 32 := by
      have hv : ‖scale_out i • v.1‖ ≤ 1 / 8192 := by
        rw [norm_smul, Real.norm_of_nonneg (hParams i).2.2.1.le]
        exact (mul_le_of_le_one_right (hParams i).2.2.1.le (mem_closedBall_zero_iff.mp v.2)).trans (hParams i).2.2.2.1
      have hsq : ‖z_raw‖ ^ 2 = ‖u‖ ^ 2 + ‖scale_out i • v.1‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
        change ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 + ‖(scale_out i • v.1) 0‖ ^ 2 + ‖(scale_out i • v.1) 1‖ ^ 2 = _; ring
      nlinarith [norm_nonneg z_raw, norm_nonneg u, norm_nonneg (scale_out i • v.1)]
    let z_fl : Euc4 := cdxAstraV3B_normalFlip (σ_out i) z_raw
    have hzfl_norm : ‖z_fl‖ = ‖z_raw‖ := swMultiGlue05_normalFlip_norm (σ_out i) z_raw
    have hzfl_le : z_fl ∈ Metric.closedBall (0 : Euc4) (1 / 32) :=
      mem_closedBall_zero_iff.mpr (hzfl_norm.trans_le hz_raw_le)
    have hkz_lt : k_exp i • z_raw ∈ Metric.ball (0 : Euc4) (d_germ i) := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (hk0 i).le]
      exact (mul_le_mul_of_nonneg_left hz_raw_le (hk0 i).le).trans_lt ((hsmall i).trans_le (min_le_left _ _))
    have hsrc : ‖(u₀ i).1 + k_exp i • u - (u₀ i).1‖ < a i := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hk0 i).le]
      exact (mul_le_mul_of_nonneg_left hu (hk0 i).le).trans_lt ((hParams i).2.2.2.2.trans (half_lt_self (ha0 i)))
    have hmem_D2 : (u₀ i).1 + k_exp i • u ∈ ClosedD2 := by
      rw [mem_closedBall_zero_iff]
      have htri := norm_add_le (u₀ i).1 (k_exp i • u)
      have hnorm : ‖k_exp i • u‖ < a i := by
        rw [norm_smul, Real.norm_of_nonneg (hk0 i).le]
        exact (mul_le_mul_of_nonneg_left hu (hk0 i).le).trans_lt ((hParams i).2.2.2.2.trans (half_lt_self (ha0 i)))
      linarith [hIn_rc i, hrc1, ha0 i]
    let q : StandardHandle := (⟨(u₀ i).1 + k_exp i • u, hmem_D2⟩, v)
    have hcoord : euc2ProdToEuc4 ((u₀ i).1 + k_exp i • u, ρ_sl i • v.1) =
        euc2ProdToEuc4 ((u₀ i).1, 0) + k_exp i • z_raw := by
      have hmul : k_exp i * scale_out i = ρ_sl i := by dsimp only [scale_out]; field_simp [(hk0 i).ne']
      ext j; fin_cases j <;> simp [z_raw, euc2ProdToEuc4, mkEuc4, smul_eq_mul, ← mul_assoc, hmul]
    change D.disc.extMap (handleToEuc4 q) = _
    rw [D.disc.extMap_eq, hD_fr_sl i q hsrc]
    change Φ_tor i (Φ_exp i ((Φ_pre i |>.trans (Φ_flat i))
      (C₀.disc.extMap (euc2ProdToEuc4 ((u₀ i).1 + k_exp i • u, ρ_sl i • v.1))))) = _
    rw [hcoord, hFlat_germ i (k_exp i • z_raw) hkz_lt, zero_add, map_smul, hExp_eq i z_fl hzfl_le]
    dsimp only [z_fl, z_raw]
    rw [swMultiGlue05_normalFlip_euc2Prod (σ_out i) u (scale_out i • v.1)]
  -- Step 4: Build `2n` puncture centers `u_p`, radii `δ_p`, and `R_src < r_c`!
  let parent (j : Fin (n + n)) : Fin n := if h : j.1 < n then ⟨j.1, h⟩ else ⟨j.1 - n, by omega⟩
  let isPos (j : Fin (n + n)) : Bool := decide (j.1 < n)
  let u_p (j : Fin (n + n)) : Euc 2 :=
    (u₀ (parent j)).1 + k_exp (parent j) • (if isPos j then cP else cM)
  let δ_p (j : Fin (n + n)) : ℝ := k_exp (parent j) * ((17 / 16) * ρ_s)
  have hNe : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let R_max : ℝ := Finset.univ.sup' hNe fun i => ‖(u₀ i).1‖ + a i
  have hRmax_lt : R_max < r_c :=
    (Finset.sup'_lt_iff hNe).mpr fun i _ => by linarith [hIn_rc i, ha0 i]
  let R_src : ℝ := (R_max + r_c) / 2
  have hRsrc0 : 0 < R_src := by
    have hnn : 0 ≤ R_max :=
      (add_nonneg (norm_nonneg (u₀ ⟨0, by omega⟩).1) (ha0 ⟨0, by omega⟩).le).trans
        (Finset.le_sup' (fun i => ‖(u₀ i).1‖ + a i) (Finset.mem_univ _))
    dsimp only [R_src]; linarith
  have hRsrc_lt : R_src < r_c := by dsimp only [R_src]; linarith
  have hc_norm (b0 : Bool) : ‖if b0 then cP else cM‖ = (9 / 2) * ρ_s := by
    have hsq : ‖if b0 then cP else cM‖ ^ 2 = ((9 / 2) * ρ_s) ^ 2 := by
      cases b0 <;> (simp only [Bool.false_eq_true, ↓reduceIte, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        cP, cM, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]; dsimp [ρ_s]; ring)
    nlinarith [norm_nonneg (if b0 then cP else cM), show (0 : ℝ) < (9 / 2) * ρ_s by dsimp [ρ_s]; norm_num]
  have hcol_in_ball (j : Fin (n + n)) (x : Euc 2) (hx : ‖x - u_p j‖ ≤ (1 + ε_p j) * δ_p j) :
      ‖x - (u₀ (parent j)).1‖ < k_exp (parent j) * (1 / 64) := by
    have h1 : ‖u_p j - (u₀ (parent j)).1‖ = k_exp (parent j) * ((9 / 2) * ρ_s) := by
      dsimp only [u_p]; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hParams _).1.le, hc_norm]
    have htri : ‖x - (u₀ (parent j)).1‖ ≤ ‖x - u_p j‖ + ‖u_p j - (u₀ (parent j)).1‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (x - u_p j) (u_p j - (u₀ (parent j)).1)
    have hk0 := (hParams (parent j)).1
    dsimp only [ε_p, δ_p, ρ_s] at hx h1 ⊢; nlinarith
  have hu_in_Rsrc (j : Fin (n + n)) : ‖u_p j‖ + (1 + ε_p j) * δ_p j < R_src := by
    have h1 : ‖u_p j - (u₀ (parent j)).1‖ = k_exp (parent j) * ((9 / 2) * ρ_s) := by
      dsimp only [u_p]; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hParams _).1.le, hc_norm]
    have htri := norm_add_le (u_p j - (u₀ (parent j)).1) (u₀ (parent j)).1; rw [sub_add_cancel] at htri
    have hle : ‖(u₀ (parent j)).1‖ + a (parent j) ≤ R_max :=
      Finset.le_sup' (fun i => ‖(u₀ i).1‖ + a i) (Finset.mem_univ _)
    have hkrb := (hParams (parent j)).2.2.2.2
    have hk0 := (hParams (parent j)).1
    dsimp only [ε_p, δ_p, ρ_s, R_src] at h1 ⊢; nlinarith [hRmax_lt, ha0 (parent j)]
  have hu_pw : Pairwise (fun j₁ j₂ : Fin (n + n) =>
      (1 + ε_p j₁) * δ_p j₁ + (1 + ε_p j₂) * δ_p j₂ < ‖u_p j₁ - u_p j₂‖) := by
    intro j₁ j₂ hne
    by_cases hp : parent j₁ = parent j₂
    · have his : isPos j₁ ≠ isPos j₂ := by
        intro hEq; apply hne; ext
        have hpv := congrArg Fin.val hp
        by_cases h1 : j₁.1 < n <;> by_cases h2 : j₂.1 < n
        · simp only [parent, h1, h2, ↓reduceDIte] at hpv; exact hpv
        · simp only [isPos, h1, h2, decide_true, decide_false] at hEq; cases hEq
        · simp only [isPos, h1, h2, decide_true, decide_false] at hEq; cases hEq
        · simp only [parent, h1, h2, ↓reduceDIte] at hpv; omega
      have hdiff : ‖u_p j₁ - u_p j₂‖ = k_exp (parent j₁) * (9 * ρ_s) := by
        dsimp only [u_p]; rw [hp, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
          Real.norm_of_nonneg (hParams _).1.le]
        have hPM : ‖cP - cM‖ = 9 * ρ_s := by
          have hsq : ‖cP - cM‖ ^ 2 = (9 * ρ_s) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
            simp only [cP, cM, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
            dsimp [ρ_s]; ring
          nlinarith [norm_nonneg (cP - cM), show (0 : ℝ) < 9 * ρ_s by dsimp [ρ_s]; norm_num]
        cases h1 : isPos j₁ <;> cases h2 : isPos j₂
        · exact (his (h1.trans h2.symm)).elim
        · simp only [Bool.false_eq_true, ↓reduceIte]; rw [norm_sub_rev, hPM]
        · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hPM]
        · exact (his (h1.trans h2.symm)).elim
      have hk0 := (hParams (parent j₁)).1
      dsimp only [ε_p, δ_p]; rw [hdiff, ← hp]; dsimp only [ρ_s]; nlinarith
    · have hsep_balls := hSep hp
      have hdist_u : 2 * a (parent j₁) + 2 * a (parent j₂) ≤ ‖(u₀ (parent j₁)).1 - (u₀ (parent j₂)).1‖ := by
        by_contra! hlt
        let s : ℝ := (2 * a (parent j₁)) / (2 * a (parent j₁) + 2 * a (parent j₂))
        have hden : 0 < 2 * a (parent j₁) + 2 * a (parent j₂) := by linarith [ha0 (parent j₁), ha0 (parent j₂)]
        let w : Euc 2 := (1 - s) • (u₀ (parent j₁)).1 + s • (u₀ (parent j₂)).1
        have hw1 : w ∈ Metric.ball (u₀ (parent j₁)).1 (2 * a (parent j₁)) := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hsub : w - (u₀ (parent j₁)).1 = s • ((u₀ (parent j₂)).1 - (u₀ (parent j₁)).1) := by
            dsimp only [w]; module
          rw [hsub, norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith [ha0 (parent j₁)]) hden.le),
            norm_sub_rev]
          calc s * ‖(u₀ (parent j₁)).1 - (u₀ (parent j₂)).1‖
              < s * (2 * a (parent j₁) + 2 * a (parent j₂)) :=
                mul_lt_mul_of_pos_left hlt (div_pos (by linarith [ha0 (parent j₁)]) hden)
            _ = 2 * a (parent j₁) := div_mul_cancel₀ _ hden.ne'
        have hw2 : w ∈ Metric.ball (u₀ (parent j₂)).1 (2 * a (parent j₂)) := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hsub : w - (u₀ (parent j₂)).1 = (1 - s) • ((u₀ (parent j₁)).1 - (u₀ (parent j₂)).1) := by
            dsimp only [w]; module
          have h1s : 1 - s = (2 * a (parent j₂)) / (2 * a (parent j₁) + 2 * a (parent j₂)) := by
            dsimp only [s]; rw [sub_eq_iff_eq_add, ← add_div, add_comm (2 * a (parent j₂)), div_self hden.ne']
          rw [hsub, norm_smul, h1s, Real.norm_of_nonneg (div_nonneg (by linarith [ha0 (parent j₂)]) hden.le)]
          calc ((2 * a (parent j₂)) / (2 * a (parent j₁) + 2 * a (parent j₂))) *
                ‖(u₀ (parent j₁)).1 - (u₀ (parent j₂)).1‖
              < ((2 * a (parent j₂)) / (2 * a (parent j₁) + 2 * a (parent j₂))) *
                (2 * a (parent j₁) + 2 * a (parent j₂)) :=
                mul_lt_mul_of_pos_left hlt (div_pos (by linarith [ha0 (parent j₂)]) hden)
            _ = 2 * a (parent j₂) := div_mul_cancel₀ _ hden.ne'
        exact Set.disjoint_left.mp hsep_balls hw1 hw2
      have ho1 := hcol_in_ball j₁ (u_p j₁) (by
        rw [sub_self, norm_zero]; exact mul_nonneg (by dsimp [ε_p]; norm_num)
          (mul_nonneg (hParams _).1.le (by dsimp [ρ_s]; norm_num)))
      have ho2 := hcol_in_ball j₂ (u_p j₂) (by
        rw [sub_self, norm_zero]; exact mul_nonneg (by dsimp [ε_p]; norm_num)
          (mul_nonneg (hParams _).1.le (by dsimp [ρ_s]; norm_num)))
      have htri : ‖(u₀ (parent j₁)).1 - (u₀ (parent j₂)).1‖ ≤
          ‖u_p j₁ - (u₀ (parent j₁)).1‖ + ‖u_p j₁ - u_p j₂‖ + ‖u_p j₂ - (u₀ (parent j₂)).1‖ := by
        have hEq : (u₀ (parent j₁)).1 - (u₀ (parent j₂)).1 =
            (-(u_p j₁ - (u₀ (parent j₁)).1)) + (u_p j₁ - u_p j₂) + (u_p j₂ - (u₀ (parent j₂)).1) := by abel
        calc ‖(u₀ (parent j₁)).1 - (u₀ (parent j₂)).1‖
            ≤ ‖(-(u_p j₁ - (u₀ (parent j₁)).1)) + (u_p j₁ - u_p j₂)‖ + ‖u_p j₂ - (u₀ (parent j₂)).1‖ := by
              rw [hEq]; exact norm_add_le _ _
          _ ≤ ‖-(u_p j₁ - (u₀ (parent j₁)).1)‖ + ‖u_p j₁ - u_p j₂‖ + ‖u_p j₂ - (u₀ (parent j₂)).1‖ := by
              linarith [norm_add_le (-(u_p j₁ - (u₀ (parent j₁)).1)) (u_p j₁ - u_p j₂)]
          _ = _ := by rw [norm_neg]
      have hk1 := (hParams (parent j₁)).2.2.2.2; have hk2 := (hParams (parent j₂)).2.2.2.2
      have hkp1 := (hParams (parent j₁)).1; have hkp2 := (hParams (parent j₂)).1
      dsimp only [ε_p, δ_p, ρ_s] at *; linarith [ha0 (parent j₁), ha0 (parent j₂)]
  -- Step 5: Lift BOTH quarter-bends `(A_plus i, A_minus i)` for every `i : Fin n` via Theorem 2B (`dv_fac = 1/256`)!
  have hBends_ex (i : Fin n) :=
    swMultiGlue05_lifted_quarterBends_of_unshearedPush (Φ_sub i) (hΦ_cd i) (hΦ_bij i) (hΦ_inj i)
      (σ_out i) (hParams i).2.2.1 (hParams i).2.2.2.1 (dv_fac := 1 / 512) (by norm_num) (by norm_num)
  choose A_plus A_minus hAp_Am hAp_in hAm_in hAp_out hAm_out hAp_props hAm_props using hBends_ex
  let A_bend (j : Fin (n + n)) : Cdx25B2RegularAnnulus M :=
    if h : j.1 < n then A_plus ⟨j.1, h⟩ else A_minus ⟨j.1 - n, by omega⟩
  -- Step 6: Apply selective `P_keep`-preserving exterior gate (`SwP1LinkB_02`) to clear `Z_wall` everywhere!
  let E_punc : Set (Euc 2) := {u' : Euc 2 | ∀ j : Fin (n + n), δ_p j ≤ ‖u' - u_p j‖}
  let P_keep : Set (Euc 2) := ⋃ j : Fin (n + n), Metric.closedBall (u_p j) ((1 + ε_p j) * δ_p j)
  have hE_cl : IsClosed E_punc := by
    have hEq : E_punc = ⋂ j : Fin (n + n), {u' : Euc 2 | δ_p j ≤ ‖u' - u_p j‖} := by ext u'; simp [E_punc]
    rw [hEq]; exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_id.sub continuous_const).norm
  have hP_cl : IsClosed P_keep := isClosed_iUnion_of_finite fun _ => Metric.isClosed_closedBall
  -- Verify `D.disc.framing` clears `Z_wall` on `P_keep ∩ E_punc`, `D.disc.core` clears `Z_wall` on `E_punc ∩ closedBall 0 r_c`,
  -- and `D.disc.framing` clears `Z_wall` on `r_c ≤ ‖p.1‖ < 1`:
  have hD_collar_eq (p : StandardHandle) (hrc : r_c ≤ ‖p.1.1‖) :
      D.disc.framing p = C₀.disc.framing p := by
    apply hD_fr_out p; intro i
    have htri := norm_add_le (p.1.1 - (u₀ i).1) (u₀ i).1; rw [sub_add_cancel] at htri
    linarith [hIn_rc i]
  have hD_on_punc_collar (j : Fin (n + n)) (p : StandardHandle)
      (hIn : p.1.1 ∈ Metric.closedBall (u_p j) ((1 + ε_p j) * δ_p j)) :
      let i := parent j
      let s_sig : ℝ := if σ_out i then 1 else -1
      let u_sc : Euc 2 := (k_exp i)⁻¹ • (p.1.1 - (u₀ i).1)
      D.disc.framing p = Φ_sub i (WithLp.toLp 2 ![scale_out i * p.2.1 0,
        if isPos j then 1 / 2 + s_sig * ((1 / 512 : ℝ) * (scale_out i / 9)) * p.2.1 1
        else -(1 / 2) - s_sig * ((1 / 512 : ℝ) * (scale_out i / 9)) * p.2.1 1,
        if isPos j then (u_sc 0 - (9 / 2) * ρ_s) / ρ_s else -((u_sc 0 + (9 / 2) * ρ_s) / ρ_s),
        u_sc 1 / ρ_s]) := by
    intro i s_sig u_sc
    have hk0 : 0 < k_exp i := (hParams i).1
    have hp_lt : ‖p.1.1 - (u₀ i).1‖ < k_exp i * (1 / 64) :=
      hcol_in_ball j p.1.1 (by simpa [Metric.mem_closedBall, dist_eq_norm] using hIn)
    have husc_le : ‖u_sc‖ ≤ 1 / 64 := by
      dsimp only [u_sc]; rw [norm_smul, norm_inv, Real.norm_of_nonneg hk0.le]
      rw [inv_mul_le_iff₀ hk0]; exact hp_lt.le
    have hEq_p : (u₀ i).1 + k_exp i • u_sc = p.1.1 := by
      dsimp only [u_sc]; rw [smul_smul, mul_inv_cancel₀ hk0.ne', one_smul, add_sub_cancel]
    have hD_ev := hD_fr i u_sc p.2 husc_le
    rw [hEq_p] at hD_ev
    rw [← D.disc.extMap_eq p]; change D.disc.extMap (euc2ProdToEuc4 (p.1.1, p.2.1)) = _
    rw [hD_ev]
    have hrel := swRSpliceReflY2D_apply (!σ_out i) (scale_out i • p.2.1)
    have h0_eq : (swRSpliceReflY2D (!σ_out i) (scale_out i • p.2.1)) 0 = scale_out i * p.2.1 0 := by
      rw [hrel.1]; rfl
    have h1_eq : (swRSpliceReflY2D (!σ_out i) (scale_out i • p.2.1)) 1 = -(s_sig * (scale_out i * p.2.1 1)) := by
      rw [hrel.2]; dsimp only [s_sig]; cases σ_out i <;> simp [PiLp.smul_apply, smul_eq_mul]
    have hL_eq : L_front (euc2ProdToEuc4 (u_sc, swRSpliceReflY2D (!σ_out i) (scale_out i • p.2.1))) =
        WithLp.toLp 2 ![scale_out i * p.2.1 0, u_sc 0,
          9 / 8 + (1 / 512 : ℝ) * (-(s_sig * (scale_out i * p.2.1 1))), u_sc 1] := by
      ext k; fin_cases k
      · exact h0_eq
      · rfl
      · change 9 / 8 + (1 / 512 : ℝ) * (swRSpliceReflY2D (!σ_out i) (scale_out i • p.2.1)) 1 =
          9 / 8 + (1 / 512 : ℝ) * (-(s_sig * (scale_out i * p.2.1 1))); rw [h1_eq]
      · rfl
    have hs1_le : |scale_out i * p.2.1 0| ≤ 1 / 16 := by
      have hv0 : |p.2.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 0).trans (mem_closedBall_zero_iff.mp p.2.2)
      rw [abs_mul, abs_of_pos (hParams i).2.2.1]
      exact (mul_le_of_le_one_right (hParams i).2.2.1.le hv0).trans ((hParams i).2.2.2.1.trans (by norm_num))
    have hdv_le : |(1 / 512 : ℝ) * (-(s_sig * (scale_out i * p.2.1 1)))| ≤ 1 / 8192 := by
      have hv1 : |p.2.1 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 1).trans (mem_closedBall_zero_iff.mp p.2.2)
      have hss : |s_sig| = 1 := by dsimp only [s_sig]; cases σ_out i <;> norm_num
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 512), abs_neg, abs_mul, hss, one_mul,
        abs_mul, abs_of_pos (hParams i).2.2.1]
      have h1 : scale_out i * |p.2.1 1| ≤ 1 / 8192 :=
        (mul_le_of_le_one_right (hParams i).2.2.1.le hv1).trans (hParams i).2.2.2.1
      linarith
    change Φ_tor i (Φ_sub i (L_front _)) = _
    rw [hL_eq]
    cases hpos : isPos j
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hdist_M : ‖u_sc - cM‖ ≤ (1 + 1 / 512) * (17 / 16) * ρ_s := by
        have h1 : ‖p.1.1 - u_p j‖ ≤ (1 + ε_p j) * δ_p j := by simpa [Metric.mem_closedBall, dist_eq_norm] using hIn
        have hEq_sub : p.1.1 - u_p j = k_exp i • (u_sc - cM) := by
          dsimp only [u_p, u_sc]; simp only [hpos, Bool.false_eq_true, ↓reduceIte]
          rw [smul_sub, smul_smul, mul_inv_cancel₀ hk0.ne', one_smul]; abel
        rw [hEq_sub, norm_smul, Real.norm_of_nonneg hk0.le] at h1
        dsimp only [ε_p, δ_p] at h1; nlinarith
      rw [hTor_neg i u_sc _ _ hdist_M hs1_le hdv_le]
      congr 1; ext k; fin_cases k <;> (simp; try ring)
    · simp only [↓reduceIte]
      have hdist_P : ‖u_sc - cP‖ ≤ (1 + 1 / 512) * (17 / 16) * ρ_s := by
        have h1 : ‖p.1.1 - u_p j‖ ≤ (1 + ε_p j) * δ_p j := by simpa [Metric.mem_closedBall, dist_eq_norm] using hIn
        have hEq_sub : p.1.1 - u_p j = k_exp i • (u_sc - cP) := by
          dsimp only [u_p, u_sc]; simp only [hpos, ↓reduceIte]
          rw [smul_sub, smul_smul, mul_inv_cancel₀ hk0.ne', one_smul]; abel
        rw [hEq_sub, norm_smul, Real.norm_of_nonneg hk0.le] at h1
        dsimp only [ε_p, δ_p] at h1; nlinarith
      rw [hTor_pos i u_sc _ _ hdist_P hs1_le hdv_le]
      congr 1; ext k; fin_cases k <;> (simp; try ring)
  have hKeep_wall (p : StandardHandle) (hpP : p.1.1 ∈ P_keep) (_ : p.1.1 ∈ E_punc) (_ : ‖p.1.1‖ ≤ r_c) :
      D.disc.framing p ∉ Z_wall := by
    rcases Set.mem_iUnion.mp hpP with ⟨j, hj⟩
    rw [hD_on_punc_collar j p hj]
    let i := parent j
    let s_sig : ℝ := if σ_out i then 1 else -1
    let u_sc : Euc 2 := (k_exp i)⁻¹ • (p.1.1 - (u₀ i).1)
    have hss : |s_sig| = 1 := by dsimp only [s_sig]; cases σ_out i <;> norm_num
    have hv0 : |p.2.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 0).trans (mem_closedBall_zero_iff.mp p.2.2)
    have hv1 : |p.2.1 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 1).trans (mem_closedBall_zero_iff.mp p.2.2)
    have hsc0 : |scale_out i * p.2.1 0| ≤ 1 / 8192 := by
      rw [abs_mul, abs_of_pos (hParams i).2.2.1]
      exact (mul_le_of_le_one_right (hParams i).2.2.1.le hv0).trans (hParams i).2.2.2.1
    have hsc1 : |s_sig * ((1 / 512 : ℝ) * (scale_out i / 9)) * p.2.1 1| ≤ 1 / 73728 := by
      rw [abs_mul, abs_mul, hss, one_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 512),
        abs_div, abs_of_pos (hParams i).2.2.1, abs_of_pos (by norm_num)]
      have h1 : (1 / 512 : ℝ) * (scale_out i / 9) * |p.2.1 1| ≤ (1 / 512 : ℝ) * (scale_out i / 9) :=
        mul_le_of_le_one_right (mul_nonneg (by norm_num) (div_nonneg (hParams i).2.2.1.le (by norm_num))) hv1
      linarith [(hParams i).2.2.2.1]
    have hk0 : 0 < k_exp i := (hParams i).1
    have hdist_c : ‖u_sc - (if isPos j then cP else cM)‖ ≤ (1 + 1 / 512) * (17 / 16) * ρ_s := by
      have h1 : ‖p.1.1 - u_p j‖ ≤ (1 + ε_p j) * δ_p j := by simpa [Metric.mem_closedBall, dist_eq_norm] using hj
      have hEq_sub : p.1.1 - u_p j = k_exp i • (u_sc - (if isPos j then cP else cM)) := by
        dsimp only [u_p, u_sc]; rw [smul_sub, smul_smul, mul_inv_cancel₀ hk0.ne', one_smul]; abel
      rw [hEq_sub, norm_smul, Real.norm_of_nonneg hk0.le] at h1
      dsimp only [ε_p, δ_p] at h1; nlinarith
    apply hZ_dock i
    · refine ⟨by change |scale_out i * p.2.1 0| < 3 / 16; linarith, ?_, ?_⟩
      · cases isPos j <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · change |-(1 / 2) - s_sig * ((1 / 512 : ℝ) * (scale_out i / 9)) * p.2.1 1| < 11 / 16
          exact abs_lt.mpr ⟨by linarith [(abs_le.mp hsc1).2], by linarith [(abs_le.mp hsc1).1]⟩
        · change |1 / 2 + s_sig * ((1 / 512 : ℝ) * (scale_out i / 9)) * p.2.1 1| < 11 / 16
          exact abs_lt.mpr ⟨by linarith [(abs_le.mp hsc1).1], by linarith [(abs_le.mp hsc1).2]⟩
      · have hsq : ‖euc4SndCLM (WithLp.toLp 2 ![scale_out i * p.2.1 0,
            if isPos j then 1 / 2 + s_sig * ((1 / 512 : ℝ) * (scale_out i / 9)) * p.2.1 1
            else -(1 / 2) - s_sig * ((1 / 512 : ℝ) * (scale_out i / 9)) * p.2.1 1,
            if isPos j then (u_sc 0 - (9 / 2) * ρ_s) / ρ_s else -((u_sc 0 + (9 / 2) * ρ_s) / ρ_s),
            u_sc 1 / ρ_s])‖ ^ 2 = ‖u_sc - (if isPos j then cP else cM)‖ ^ 2 / ρ_s ^ 2 := by
          rw [swMultiGlue05_snd_norm_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          cases isPos j <;> simp only [Bool.false_eq_true, ↓reduceIte, PiLp.sub_apply, cP, cM,
            Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, Real.norm_eq_abs, sq_abs] <;>
            (dsimp [ρ_s]; ring)
        have hle : ‖u_sc - (if isPos j then cP else cM)‖ ^ 2 / ρ_s ^ 2 ≤ ((1 + 1 / 512) * (17 / 16)) ^ 2 := by
          rw [div_le_iff₀ (by dsimp [ρ_s]; positivity)]
          nlinarith [norm_nonneg (u_sc - (if isPos j then cP else cM)), hdist_c]
        nlinarith [norm_nonneg (euc4SndCLM (WithLp.toLp 2 ![scale_out i * p.2.1 0,
          if isPos j then 1 / 2 + s_sig * ((1 / 512 : ℝ) * (scale_out i / 9)) * p.2.1 1
          else -(1 / 2) - s_sig * ((1 / 512 : ℝ) * (scale_out i / 9)) * p.2.1 1,
          if isPos j then (u_sc 0 - (9 / 2) * ρ_s) / ρ_s else -((u_sc 0 + (9 / 2) * ρ_s) / ρ_s),
          u_sc 1 / ρ_s]))]
    · left
      cases isPos j <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · change 3 / 8 ≤ |-(1 / 2) - s_sig * ((1 / 512 : ℝ) * (scale_out i / 9)) * p.2.1 1| ∧
          |-(1 / 2) - s_sig * ((1 / 512 : ℝ) * (scale_out i / 9)) * p.2.1 1| ≤ 5 / 8
        rw [abs_of_neg (by linarith [(abs_le.mp hsc1).1])]
        exact ⟨by linarith [(abs_le.mp hsc1).1], by linarith [(abs_le.mp hsc1).2]⟩
      · change 3 / 8 ≤ |1 / 2 + s_sig * ((1 / 512 : ℝ) * (scale_out i / 9)) * p.2.1 1| ∧
          |1 / 2 + s_sig * ((1 / 512 : ℝ) * (scale_out i / 9)) * p.2.1 1| ≤ 5 / 8
        rw [abs_of_pos (by linarith [(abs_le.mp hsc1).1])]
        exact ⟨by linarith [(abs_le.mp hsc1).1], by linarith [(abs_le.mp hsc1).2]⟩
  have hCore_wall (u : ClosedD2) (_ : u.1 ∈ E_punc) (hrc : ‖u.1‖ ≤ r_c) :
      D.disc.core u ∉ Z_wall := by
    by_cases hIn : ∃ i : Fin n, ‖u.1 - (u₀ i).1‖ < a i
    · rcases hIn with ⟨i, hi⟩
      rw [hD_core_in i u hi]
      change Φ_tor i (Φ_exp i (Φ_flat i (Φ_pre i (C₀.disc.core u)))) ∉ Z_wall
      by_cases hBall : Φ_pre i (C₀.disc.core u) ∈ F_fr i '' Metric.ball (0 : Euc4) (3 / 64)
      · have hMid_ball : Φ_exp i (Φ_flat i (Φ_pre i (C₀.disc.core u))) ∈ F_fr i '' Metric.ball (0 : Euc4) (3 / 64) := by
          have h1 : Φ_flat i (Φ_pre i (C₀.disc.core u)) ∈ F_fr i '' Metric.ball (0 : Euc4) (3 / 64) := by
            by_contra hnot
            have := (Φ_flat i).toHomeomorph.injective (hFlat_out i _ hnot)
            exact hnot (this.symm ▸ hBall)
          by_contra hnot
          have := (Φ_exp i).toHomeomorph.injective (hExp_out i _ hnot)
          exact hnot (this.symm ▸ h1)
        rcases hMid_ball with ⟨z_fr, hzfr, hEq⟩
        rw [← hEq]
        have hc (k : Fin 4) : |z_fr k| < 3 / 64 :=
          (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le z_fr k).trans_lt (mem_ball_zero_iff.mp hzfr)
        obtain ⟨w, hwU, hwE, hwCase⟩ := hTor_sheet i (L_front z_fr) (hLf_maps (Metric.ball_subset_ball (by norm_num) hzfr))
          (by change |z_fr 2| ≤ 1 / 16; linarith [hc 2])
          (by change |9 / 8 + (1 / 512 : ℝ) * z_fr 3 - 9 / 8| ≤ 1 / 8192
              rw [add_sub_cancel_left, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 512)]; linarith [hc 3])
          (by change |z_fr 1| < 1 / 8; linarith [hc 1])
        change Φ_tor i (Φ_sub i (L_front z_fr)) ∉ Z_wall
        rw [hwE]; exact hZ_dock i w hwU hwCase
      · rw [hFlat_out i _ hBall, hExp_out i _ hBall]
        obtain ⟨hC0_w, hEntry⟩ := hPre_entry i u hi
        have hPre_w : Φ_pre i (C₀.disc.core u) ∉ Z_wall := by
          by_cases hS : C₀.disc.core u ∈ S_pre i
          · by_contra hZ
            have hS' : Φ_pre i (C₀.disc.core u) ∈ S_pre i := by
              by_contra hnot
              exact hnot ((Φ_pre i).toHomeomorph.injective (hSpre_fix i _ hnot).symm ▸ hS)
            exact Set.disjoint_left.mp (hZ_pre i) hS' hZ
          · rw [hSpre_fix i _ hS]; exact hC0_w
        rcases hEntry with hU_disj | hNotB | ⟨z, hzU, hzEq, hz0, hdv, hz3⟩
        · by_cases hB : Φ_pre i (C₀.disc.core u) ∈ Φ_sub i '' B_tot
          · exact Set.disjoint_left.mp hU_disj (Set.image_mono (hBtot_U i) (hTor_maps i hB))
          · rw [hTor_out i _ hB]; exact hPre_w
        · rw [hTor_out i _ hNotB]; exact hPre_w
        · rw [hzEq]
          obtain ⟨w, hwU, hwE, hwCase⟩ := hTor_sheet i z hzU hz0 hdv hz3
          rw [hwE]; exact hZ_dock i w hwU hwCase
    · push Not at hIn
      rw [hD_core_out u hIn]; exact hZ_core0 u hrc hIn
  -- Step 7: Apply `SwP1LinkB_02.swP1LinkB02_selective_exterior_same_native_collar_gen`!
  obtain ⟨C_out, _, _, _, _, _, _, hCout_fr, hCout_sub, hCout_clear⟩ :=
    swP1LinkB02_selective_exterior_same_native_collar_gen D hZ_cl hE_cl hP_cl hrc1
      hCore_wall hKeep_wall (fun p hlo hhi => by rw [hD_collar_eq p hlo]; exact hZ_col0 p hlo hhi)
  refine ⟨C_out, R_src, u_p, δ_p, A_bend, σ_out, scale_out, hRsrc0, hRsrc_lt,
    fun j => ⟨mul_pos (hParams _).1 (by dsimp [ρ_s]; norm_num), hu_in_Rsrc j⟩,
    hu_pw, fun i => ⟨(hParams i).2.2.1, (hParams i).2.2.2.1⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun u' hu1 hp v => hCout_clear u' hp hu1 v⟩
  · -- Verbatim full-4D-fiber `Sub24_08D.hRim_in` on ALL `2n` puncture rims!
    intro j q
    have hδ0 : 0 < δ_p j := mul_pos (hParams _).1 (by dsimp [ρ_s]; norm_num)
    have hmem_P : u_p j + δ_p j • q.1.1.1 ∈ P_keep := by
      refine Set.mem_iUnion.mpr ⟨j, ?_⟩
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hδ0.le, mem_sphere_zero_iff_norm.mp q.2, mul_one]
      dsimp only [ε_p]; linarith
    have hu_in_D2 : u_p j + δ_p j • q.1.1.1 ∈ ClosedD2 := by
      rw [mem_closedBall_zero_iff]
      have htri := norm_add_le (u_p j) (δ_p j • q.1.1.1)
      rw [norm_smul, Real.norm_of_nonneg hδ0.le, mem_sphere_zero_iff_norm.mp q.2, mul_one] at htri
      have h1 := hu_in_Rsrc j; dsimp only [ε_p] at h1
      linarith [hRsrc_lt, hrc1]
    let p_rim : StandardHandle := (⟨u_p j + δ_p j • q.1.1.1, hu_in_D2⟩, q.1.2)
    have hRim_eq : C_out.disc.extMap (euc2ProdToEuc4 (u_p j + δ_p j • q.1.1.1, q.1.2.1)) = D.disc.framing p_rim := by
      change C_out.disc.extMap (handleToEuc4 p_rim) = D.disc.framing p_rim
      rw [C_out.disc.extMap_eq]; exact hCout_fr p_rim (Or.inl hmem_P)
    rw [hRim_eq, hD_on_punc_collar j p_rim (by
      rw [Metric.mem_closedBall, dist_eq_norm]; change ‖u_p j + δ_p j • q.1.1.1 - u_p j‖ ≤ _
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ0.le, mem_sphere_zero_iff_norm.mp q.2, mul_one]
      dsimp only [ε_p]; linarith)]
    by_cases hlt : j.1 < n
    · have hp_eq : parent j = ⟨j.1, hlt⟩ := by simp [parent, hlt]
      have his_eq : isPos j = true := by simp [isPos, hlt]
      dsimp only [A_bend]; simp only [hlt, ↓reduceDIte, hp_eq, his_eq, ↓reduceIte]
      rw [hAp_in ⟨j.1, hlt⟩ q]
      congr 1; refine swMultiGlue05_vec4_congr rfl rfl ?_ ?_
      · have hk0 : (k_exp ⟨j.1, hlt⟩) ≠ 0 := (hParams ⟨j.1, hlt⟩).1.ne'
        change (17 / 16) * q.1.1.1 0 =
          (((k_exp ⟨j.1, hlt⟩)⁻¹ • (u_p j + δ_p j • q.1.1.1 - (u₀ ⟨j.1, hlt⟩).1)) 0 - (9 / 2) * ρ_s) / ρ_s
        simp only [u_p, δ_p, hp_eq, his_eq, ↓reduceIte, cP, PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply,
          Matrix.cons_val_zero, smul_eq_mul]
        dsimp [ρ_s]; field_simp [hk0]; ring
      · have hk0 : (k_exp ⟨j.1, hlt⟩) ≠ 0 := (hParams ⟨j.1, hlt⟩).1.ne'
        change (17 / 16) * q.1.1.1 1 =
          ((k_exp ⟨j.1, hlt⟩)⁻¹ • (u_p j + δ_p j • q.1.1.1 - (u₀ ⟨j.1, hlt⟩).1)) 1 / ρ_s
        simp only [u_p, δ_p, hp_eq, his_eq, ↓reduceIte, cP, PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply,
          Matrix.cons_val_one, smul_eq_mul]
        dsimp [ρ_s]; field_simp [hk0]; ring
    · have hp_eq : parent j = ⟨j.1 - n, by omega⟩ := by simp [parent, hlt]
      have his_eq : isPos j = false := by simp [isPos, hlt]
      dsimp only [A_bend]; simp only [hlt, ↓reduceDIte, hp_eq, his_eq, Bool.false_eq_true, ↓reduceIte]
      rw [hAm_in ⟨j.1 - n, by omega⟩ q]
      congr 1; refine swMultiGlue05_vec4_congr rfl rfl ?_ ?_
      · have hk0 : (k_exp ⟨j.1 - n, by omega⟩) ≠ 0 := (hParams ⟨j.1 - n, by omega⟩).1.ne'
        change -((17 / 16) * q.1.1.1 0) =
          -((((k_exp ⟨j.1 - n, by omega⟩)⁻¹ • (u_p j + δ_p j • q.1.1.1 - (u₀ ⟨j.1 - n, by omega⟩).1)) 0 + (9 / 2) * ρ_s) / ρ_s)
        simp only [u_p, δ_p, hp_eq, his_eq, Bool.false_eq_true, ↓reduceIte, cM, PiLp.smul_apply, PiLp.sub_apply,
          PiLp.add_apply, Matrix.cons_val_zero, smul_eq_mul]
        dsimp [ρ_s]; field_simp [hk0]; ring
      · have hk0 : (k_exp ⟨j.1 - n, by omega⟩) ≠ 0 := (hParams ⟨j.1 - n, by omega⟩).1.ne'
        change (17 / 16) * q.1.1.1 1 =
          ((k_exp ⟨j.1 - n, by omega⟩)⁻¹ • (u_p j + δ_p j • q.1.1.1 - (u₀ ⟨j.1 - n, by omega⟩).1)) 1 / ρ_s
        simp only [u_p, δ_p, hp_eq, his_eq, Bool.false_eq_true, ↓reduceIte, cM, PiLp.smul_apply, PiLp.sub_apply,
          PiLp.add_apply, Matrix.cons_val_one, smul_eq_mul]
        dsimp [ρ_s]; field_simp [hk0]; ring
  · -- Exact `#235` exterior rims at `s = 3/2`:
    intro i q
    refine ⟨?_, ?_⟩
    · change (if h : i.1 < n then A_plus ⟨i.1, h⟩ else A_minus ⟨i.1 - n, by omega⟩).F _ = _
      simp only [i.2, ↓reduceDIte]; exact hAp_out i q
    · change (if h : i.1 + n < n then A_plus ⟨i.1 + n, h⟩ else A_minus ⟨i.1 + n - n, by omega⟩).F _ = _
      have hnot : ¬(i.1 + n < n) := by omega
      simp only [hnot, ↓reduceDIte]
      have heq : (⟨i.1 + n - n, by omega⟩ : Fin n) = i := Fin.ext (Nat.add_sub_cancel i.1 n)
      rw [heq]; exact hAm_out i q
  · -- Pairwise disjointness of all `2n` quarter-bends:
    intro j₁ j₂ hne
    by_cases hp : parent j₁ = parent j₂
    · have his : isPos j₁ ≠ isPos j₂ := by
        intro hEq; apply hne; ext
        have hpv := congrArg Fin.val hp
        by_cases h1 : j₁.1 < n <;> by_cases h2 : j₂.1 < n
        · simp only [parent, h1, h2, ↓reduceDIte] at hpv; exact hpv
        · simp only [isPos, h1, h2, decide_true, decide_false] at hEq; cases hEq
        · simp only [isPos, h1, h2, decide_true, decide_false] at hEq; cases hEq
        · simp only [parent, h1, h2, ↓reduceDIte] at hpv; omega
      dsimp only [Function.onFun, A_bend]
      by_cases h1 : j₁.1 < n <;> by_cases h2 : j₂.1 < n
      · exfalso; exact his (by simp [isPos, h1, h2])
      · simp only [h1, h2, ↓reduceDIte]
        have heq : (⟨j₁.1, h1⟩ : Fin n) = ⟨j₂.1 - n, by omega⟩ := by
          simpa [parent, h1, h2] using hp
        rw [heq]; exact hAp_Am _
      · simp only [h1, h2, ↓reduceDIte]
        have heq : (⟨j₁.1 - n, by omega⟩ : Fin n) = ⟨j₂.1, h2⟩ := by
          simpa [parent, h1, h2] using hp
        rw [heq]; exact (hAp_Am _).symm
      · exfalso; exact his (by simp [isPos, h1, h2])
    · have hsub (j : Fin (n + n)) : (A_bend j).F '' cdx25B_annulus ⊆ Φ_sub (parent j) '' U_sub := by
        rintro _ ⟨z, hz, rfl⟩; dsimp only [A_bend]
        split_ifs with hlt
        · have hp_eq : parent j = ⟨j.1, hlt⟩ := by simp [parent, hlt]
          rw [hp_eq]; obtain ⟨w, hwU, hwE, _⟩ := hAp_props ⟨j.1, hlt⟩ z hz; exact ⟨w, hwU, hwE.symm⟩
        · have hp_eq : parent j = ⟨j.1 - n, by omega⟩ := by simp [parent, hlt]
          rw [hp_eq]; obtain ⟨w, hwU, hwE, _⟩ := hAm_props ⟨j.1 - n, by omega⟩ z hz; exact ⟨w, hwU, hwE.symm⟩
      exact (hΦ_pw hp).mono (hsub j₁) (hsub j₂)
  · -- Wall-clearance of all `2n` quarter-bends:
    intro j; rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ hZ
    dsimp only [A_bend] at hZ
    split_ifs at hZ with hlt
    · obtain ⟨w, hwU, hwE, hlo, hhi, _⟩ := hAp_props ⟨j.1, hlt⟩ z hz
      rw [hwE] at hZ
      exact hZ_dock ⟨j.1, hlt⟩ w hwU (Or.inl ⟨by rw [abs_of_pos (by linarith)]; linarith,
        by rw [abs_of_pos (by linarith)]; linarith⟩) hZ
    · obtain ⟨w, hwU, hwE, hlo, hhi, _⟩ := hAm_props ⟨j.1 - n, by omega⟩ z hz
      rw [hwE] at hZ
      exact hZ_dock ⟨j.1 - n, by omega⟩ w hwU (Or.inl ⟨by rw [abs_of_neg (by linarith)]; linarith,
        by rw [abs_of_neg (by linarith)]; linarith⟩) hZ
  · -- Per-crossing containment & `< 17/16` separation for both flanks:
    intro i; refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · dsimp only [A_bend]; simp only [i.2, ↓reduceDIte]; exact hAp_props i z hz
    · change ∃ w ∈ U_sub, (if h : i.1 + n < n then A_plus ⟨i.1 + n, h⟩ else A_minus ⟨i.1 + n - n, by omega⟩).F z = _ ∧ _
      have hnot : ¬(i.1 + n < n) := by omega
      simp only [hnot, ↓reduceDIte]
      have heq : (⟨i.1 + n - n, by omega⟩ : Fin n) = i := Fin.ext (Nat.add_sub_cancel i.1 n)
      rw [heq]; exact hAm_props i z hz
  · -- Native outer-collar preservation:
    intro p hrc; rw [hCout_fr p (Or.inr hrc)]; exact hD_collar_eq p hrc
  · -- Exact carrier bound:
    exact hCout_sub.trans (hD_range.trans (Set.union_subset_union_right _
      (Set.iUnion_mono fun i => hSub_tot i)))

end SingleBranchUnifiedGap1

#print axioms swMultiGlue05_singleBranch_mixedAB_puncturedBase_and_2n_quarterBends

end Poincare4DModern.Core
