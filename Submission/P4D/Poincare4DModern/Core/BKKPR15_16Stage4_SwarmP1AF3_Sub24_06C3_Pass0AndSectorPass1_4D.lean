import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_06B_CliffRadPushAndPass1_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.4` — Module 06C3: Pass-0 Narrow-Box Clearing & Radial-Sector Pass 1
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24_06C3_Pass0AndSectorPass1_4D`)

Handles opaque `.localFill` punctures from `choosePunctures` cleanly via two zero-overlap upgrades
on top of `Sub24_06B`:

1. **Full Single-Ray Radial-Sector Box Engine (`sub24CliffordSectorBox` &
   `sub24_cliffRadPush_clear_sectorBox_one`)**:
   Since `sub24CliffordRadPush s` scales `√(cliffRhoSq z)`, `‖fst z‖ - ‖snd z‖`, AND
   `(‖fst z‖ - 1) + (‖snd z‖ - 1)` by the exact same positive factor `Real.exp s`, the two-slope
   radial sector
   `a * √ρ ≤ ‖fst‖ - ‖snd‖ ≤ b * √ρ ∧ c * √ρ ≤ (‖fst‖ - 1) + (‖snd‖ - 1) ≤ d * √ρ`
   is **BOTH forward- and backward-invariant** for ANY `a, b, c, d : ℝ` (breaking `(s, d) ↔ (-s, d)`
   symmetry on `∂(carrier l)` so sectors around distinct boundary points are pairwise disjoint!).
   Moreover, whenever `y_hi / cliffR0 < a` or `b < y_lo / cliffR0`, `sub24CliffordSectorBox` is
   strictly disjoint from the compact annular exterior
   `sub24CliffordRadBoxAnn = {z ∈ sub24CliffordRadBox ... | cliffR0^2 ≤ cliffRhoSq z}`.
2. **Pass 0 (`sub24_pass0_clear_all_narrowBoxes`)**:
   Runs BEFORE Pass 1 (when `s24cLocalFillUnion S1` is not yet an obstacle!) on `f_raw`
   (`< (1 / 4) * R`), clearing every Pass-0 box `(boxSpec l).B_box` inside `< (27 / 100) * R`
   while preserving ALL of `extra05_bodyAndNeckSlabObs Qv`.
3. **Box-Preserving & Sector-Capable Pass 1 (`sub24_pass1_clear_localFill_preserve_bodyAndBoxes` &
   `sub24_pass01_rawFamily_preserve_bodyAndBoxes`)**:
   Starting from Pass 0's output `f₀` (`< (27 / 100) * R`), clears ALL closed `.localFill` balls
   `s24cLocalFillUnion S1` inside `< (3 / 10) * R` while preserving BOTH `extra05_bodyAndNeckSlabObs Qv`
   AND ALL Pass-0 boxes `⋃ l, (boxSpec l).B_box`:
   - `interior_covered` (`⊆ carrier l ∪ (boxSpec l).B_box`): automatic 0-line no-op!
   - `exterior` (disjoint from `extra05_bodyAndNeckSlabObs Qv ∪ ⋃ m, (boxSpec m).B_box`):
     Phase 1A via `v0d_clear_localFill_puncture_noUF` (`< (288 / 1000) * R`)!
   - `sector_boundary` (on `∂(carrier l) \ (boxSpec l).B_box`):
     Phase 1B via `sub24_cliffRadPush_clear_sectorBox_one` (`< (3 / 10) * R`)!

The output `f₁` feeds directly into `Sub24_06C2.sub24_pass2A_rawFamily_narrowShell`.
All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open SwarmV5Geom
open scoped Manifold ContDiff Classical

/-! ## Section 1: Exact Backward-Invariant Two-Slope Radial-Sector Boxes & Clearing Engine -/

section CliffordSectorBox

/-- Compact two-slope radial-sector box around `CliffordTorus 1`:
`cliffRhoSq z ≤ r_max ^ 2`, difference slope `a * √ρ ≤ ‖fst‖ - ‖snd‖ ≤ b * √ρ`,
sum slope `c * √ρ ≤ (‖fst‖ - 1) + (‖snd‖ - 1) ≤ d * √ρ`, and direction `cliffDirPair z ∈ D_dir`.
Both forward- and backward-invariant under `sub24CliffordRadPush` for ANY `a, b, c, d : ℝ`! -/
def sub24CliffordSectorBox (r_max a b c d : ℝ) (D_dir : Set Euc4) : Set Euc4 :=
  {z : Euc4 | cliffRhoSq z ≤ r_max ^ 2 ∧
    a * Real.sqrt (cliffRhoSq z) ≤ ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖ ∧
    ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖ ≤ b * Real.sqrt (cliffRhoSq z) ∧
    c * Real.sqrt (cliffRhoSq z) ≤ (‖euc4FstCLM z‖ - 1) + (‖euc4SndCLM z‖ - 1) ∧
    (‖euc4FstCLM z‖ - 1) + (‖euc4SndCLM z‖ - 1) ≤ d * Real.sqrt (cliffRhoSq z) ∧
    cliffDirPair z ∈ D_dir}

/-- Swept outer two-slope radial-sector box for push-out by `λ = (cliffR0 + 2 * ε_r) / cliffR0`. -/
def sub24CliffordSectorBoxOut (ε_r a b c d : ℝ) (D_dir : Set Euc4) : Set Euc4 :=
  sub24CliffordSectorBox (((cliffR0 + 2 * ε_r) / cliffR0) * (cliffR0 + ε_r)) a b c d D_dir

lemma sub24_cliffordSectorBox_subset_ball2 {r_max a b c d : ℝ} {D_dir : Set Euc4}
    (hr0 : 0 ≤ r_max) (hr4 : r_max ≤ 1 / 4) :
    sub24CliffordSectorBox r_max a b c d D_dir ⊆ Metric.ball (0 : Euc4) 2 := fun _ hz =>
  (cliffRhoSq_lt_bounds hr0 hr4 hz.1).2.2.2.2

lemma isCompact_sub24CliffordSectorBox {r_max a b c d : ℝ} {D_dir : Set Euc4}
    (hr0 : 0 ≤ r_max) (hr4 : r_max ≤ 1 / 4) (hD_cl : IsClosed D_dir) :
    IsCompact (sub24CliffordSectorBox r_max a b c d D_dir) := by
  let B0 : Set Euc4 := {z : Euc4 | cliffRhoSq z ≤ r_max ^ 2}
  have hB0_cl : IsClosed B0 := isClosed_le continuous_cliffRhoSq continuous_const
  have hB0_sub : B0 ⊆ Metric.closedBall (0 : Euc4) 2 := fun _ hz =>
    Metric.ball_subset_closedBall (cliffRhoSq_lt_bounds hr0 hr4 hz).2.2.2.2
  have hB0_cpt : IsCompact B0 := (isCompact_closedBall (0 : Euc4) 2).of_isClosed_subset hB0_cl hB0_sub
  have hB0_nz : B0 ⊆ {z : Euc4 | euc4FstCLM z ≠ 0 ∧ euc4SndCLM z ≠ 0} := fun z hz => by
    obtain ⟨h1, h2⟩ := sub24_cliffRhoSq_coord_bounds hr0 hz
    exact ⟨norm_pos_iff.mp (by linarith [(abs_le.mp h1).1]),
      norm_pos_iff.mp (by linarith [(abs_le.mp h2).1])⟩
  have hD_cl_in : IsClosed (B0 ∩ cliffDirPair ⁻¹' D_dir) :=
    (continuousOn_cliffDirPair.mono hB0_nz).preimage_isClosed_of_isClosed hB0_cl hD_cl
  have hsqrt_cont : Continuous (fun z : Euc4 => Real.sqrt (cliffRhoSq z)) :=
    Real.continuous_sqrt.comp continuous_cliffRhoSq
  have hdiff_cont : Continuous (fun z : Euc4 => ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖) :=
    euc4FstCLM.continuous.norm.sub euc4SndCLM.continuous.norm
  have hsum_cont : Continuous (fun z : Euc4 => (‖euc4FstCLM z‖ - 1) + (‖euc4SndCLM z‖ - 1)) :=
    (euc4FstCLM.continuous.norm.sub continuous_const).add
      (euc4SndCLM.continuous.norm.sub continuous_const)
  have hEq : sub24CliffordSectorBox r_max a b c d D_dir =
      (B0 ∩ cliffDirPair ⁻¹' D_dir) ∩
        (({z : Euc4 | a * Real.sqrt (cliffRhoSq z) ≤ ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖} ∩
          {z : Euc4 | ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖ ≤ b * Real.sqrt (cliffRhoSq z)}) ∩
         ({z : Euc4 | c * Real.sqrt (cliffRhoSq z) ≤ (‖euc4FstCLM z‖ - 1) + (‖euc4SndCLM z‖ - 1)} ∩
          {z : Euc4 | (‖euc4FstCLM z‖ - 1) + (‖euc4SndCLM z‖ - 1) ≤ d * Real.sqrt (cliffRhoSq z)})) := by
    ext z
    exact ⟨fun h => ⟨⟨h.1, h.2.2.2.2.2⟩, ⟨h.2.1, h.2.2.1⟩, ⟨h.2.2.2.1, h.2.2.2.2.1⟩⟩,
      fun h => ⟨h.1.1, h.2.1.1, h.2.1.2, h.2.2.1, h.2.2.2, h.1.2⟩⟩
  rw [hEq]
  have hCl : IsClosed ((B0 ∩ cliffDirPair ⁻¹' D_dir) ∩
        (({z : Euc4 | a * Real.sqrt (cliffRhoSq z) ≤ ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖} ∩
          {z : Euc4 | ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖ ≤ b * Real.sqrt (cliffRhoSq z)}) ∩
         ({z : Euc4 | c * Real.sqrt (cliffRhoSq z) ≤ (‖euc4FstCLM z‖ - 1) + (‖euc4SndCLM z‖ - 1)} ∩
          {z : Euc4 | (‖euc4FstCLM z‖ - 1) + (‖euc4SndCLM z‖ - 1) ≤ d * Real.sqrt (cliffRhoSq z)}))) :=
    hD_cl_in.inter
      (((isClosed_le (continuous_const.mul hsqrt_cont) hdiff_cont).inter
        (isClosed_le hdiff_cont (continuous_const.mul hsqrt_cont))).inter
       ((isClosed_le (continuous_const.mul hsqrt_cont) hsum_cont).inter
        (isClosed_le hsum_cont (continuous_const.mul hsqrt_cont))))
  exact hB0_cpt.of_isClosed_subset hCl (fun _ hz => hz.1.1)

lemma sub24_cliffordRadPush_sqrt_cliffRhoSq {t : ℝ} {z : Euc4}
    (hz : cliffRhoSq z ≤ (1 / 12 : ℝ) ^ 2) (ht0 : 0 ≤ t) (ht3 : Real.exp t ≤ 3) :
    Real.sqrt (cliffRhoSq (sub24CliffordRadPush t z)) = Real.exp t * Real.sqrt (cliffRhoSq z) := by
  rw [sub24_cliffordRadPush_cliffRhoSq hz ht0 ht3, show (2 : ℝ) * t = t + t by ring,
    Real.exp_add, ← sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos t).le]

lemma sub24_cliffordRadPush_sum {t : ℝ} {z : Euc4}
    (hz : cliffRhoSq z ≤ (1 / 12 : ℝ) ^ 2) (ht0 : 0 ≤ t) (ht3 : Real.exp t ≤ 3) :
    (‖euc4FstCLM (sub24CliffordRadPush t z)‖ - 1) + (‖euc4SndCLM (sub24CliffordRadPush t z)‖ - 1) =
      Real.exp t * ((‖euc4FstCLM z‖ - 1) + (‖euc4SndCLM z‖ - 1)) := by
  obtain ⟨hn1, hn2, _, _, _, _⟩ := sub24_cliffordRadPush_norms hz ht0 ht3
  rw [hn1, hn2]; ring

lemma sub24_cliffordSectorBox_push_subset {r_max a b c d t s : ℝ} {D_dir : Set Euc4}
    (hr0 : 0 ≤ r_max) (hr12 : r_max ≤ 1 / 12) (ht0 : 0 ≤ t) (hts : t ≤ s) (hs3 : Real.exp s ≤ 3) :
    sub24CliffordRadPush t '' sub24CliffordSectorBox r_max a b c d D_dir ⊆
      sub24CliffordSectorBox (Real.exp s * r_max) a b c d D_dir := by
  rintro _ ⟨z, ⟨hzr, hza, hzb, hzc, hzd, hzdir⟩, rfl⟩
  have hz12 : cliffRhoSq z ≤ (1 / 12 : ℝ) ^ 2 := hzr.trans (sq_le_sq' (by linarith) hr12)
  have het_le : Real.exp t ≤ Real.exp s := Real.exp_le_exp.mpr hts
  have ht3 : Real.exp t ≤ 3 := het_le.trans hs3
  have het_pos : 0 < Real.exp t := Real.exp_pos t
  have hrho := sub24_cliffordRadPush_cliffRhoSq hz12 ht0 ht3
  have hsq := sub24_cliffordRadPush_sqrt_cliffRhoSq hz12 ht0 ht3
  have hdiff := sub24_cliffordRadPush_diff hz12 ht0 ht3
  have hsum := sub24_cliffordRadPush_sum hz12 ht0 ht3
  have hdir := sub24_cliffordRadPush_dir hz12 ht0 ht3
  refine ⟨?_, ?_, ?_, ?_, ?_, by rwa [hdir]⟩
  · rw [hrho, show (2 : ℝ) * t = t + t by ring, Real.exp_add, mul_pow]
    have hsq_e : Real.exp t * Real.exp t ≤ Real.exp s ^ 2 := by nlinarith
    exact (mul_le_mul_of_nonneg_left hzr (by positivity)).trans
      (mul_le_mul_of_nonneg_right hsq_e (sq_nonneg r_max))
  · rw [hsq, hdiff]
    have h1 := mul_le_mul_of_nonneg_left hza het_pos.le; linarith
  · rw [hsq, hdiff]
    have h1 := mul_le_mul_of_nonneg_left hzb het_pos.le; linarith
  · rw [hsq, hsum]
    have h1 := mul_le_mul_of_nonneg_left hzc het_pos.le; linarith
  · rw [hsq, hsum]
    have h1 := mul_le_mul_of_nonneg_left hzd het_pos.le; linarith

lemma sub24_cliffordSectorBox_backward_invariant {r_max a b c d t : ℝ} {D_dir : Set Euc4} {z : Euc4}
    (hz12 : cliffRhoSq z ≤ (1 / 12 : ℝ) ^ 2) (ht0 : 0 ≤ t) (ht3 : Real.exp t ≤ 3)
    (hpush : sub24CliffordRadPush t z ∈ sub24CliffordSectorBox r_max a b c d D_dir) :
    z ∈ sub24CliffordSectorBox r_max a b c d D_dir := by
  have het_pos : 0 < Real.exp t := Real.exp_pos t
  have he2 : (1 : ℝ) ≤ Real.exp (2 * t) := Real.one_le_exp (by linarith)
  have hrho := sub24_cliffordRadPush_cliffRhoSq hz12 ht0 ht3
  have hsq := sub24_cliffordRadPush_sqrt_cliffRhoSq hz12 ht0 ht3
  have hdiff := sub24_cliffordRadPush_diff hz12 ht0 ht3
  have hsum := sub24_cliffordRadPush_sum hz12 ht0 ht3
  have hdir := sub24_cliffordRadPush_dir hz12 ht0 ht3
  rcases hpush with ⟨hr, ha, hb, hc, hd, hdir'⟩
  rw [hrho] at hr
  rw [hsq, hdiff] at ha hb
  rw [hsq, hsum] at hc hd
  rw [hdir] at hdir'
  refine ⟨by nlinarith [cliffRhoSq_nonneg z], ?_, ?_, ?_, ?_, hdir'⟩
  · exact le_of_mul_le_mul_left (show Real.exp t * (a * Real.sqrt (cliffRhoSq z)) ≤
      Real.exp t * (‖euc4FstCLM z‖ - ‖euc4SndCLM z‖) by linarith) het_pos
  · exact le_of_mul_le_mul_left (show Real.exp t * (‖euc4FstCLM z‖ - ‖euc4SndCLM z‖) ≤
      Real.exp t * (b * Real.sqrt (cliffRhoSq z)) by linarith) het_pos
  · exact le_of_mul_le_mul_left (show Real.exp t * (c * Real.sqrt (cliffRhoSq z)) ≤
      Real.exp t * ((‖euc4FstCLM z‖ - 1) + (‖euc4SndCLM z‖ - 1)) by linarith) het_pos
  · exact le_of_mul_le_mul_left (show Real.exp t * ((‖euc4FstCLM z‖ - 1) + (‖euc4SndCLM z‖ - 1)) ≤
      Real.exp t * (d * Real.sqrt (cliffRhoSq z)) by linarith) het_pos

/-- Compact annular exterior of `sub24CliffordRadBox` (`cliffR0^2 ≤ cliffRhoSq z`), covering
`sub24CliffordRadBox \ {cliffRhoSq ≤ cliffR0^2}` and strictly disjoint from any radial sector
with `y_hi / cliffR0 < a` or `b < y_lo / cliffR0`! -/
def sub24CliffordRadBoxAnn (r_max y_lo y_hi : ℝ) (D_dir : Set Euc4) : Set Euc4 :=
  {z ∈ sub24CliffordRadBox r_max y_lo y_hi D_dir | cliffR0 ^ 2 ≤ cliffRhoSq z}

lemma isCompact_sub24CliffordRadBoxAnn {r_max y_lo y_hi : ℝ} {D_dir : Set Euc4}
    (hr0 : 0 ≤ r_max) (hr4 : r_max ≤ 1 / 4) (hD_cl : IsClosed D_dir) :
    IsCompact (sub24CliffordRadBoxAnn r_max y_lo y_hi D_dir) :=
  (isCompact_sub24CliffordRadBox hr0 hr4 hD_cl).inter_right
    (isClosed_le continuous_const continuous_cliffRhoSq)

lemma sub24_radBoxAnn_disjoint_sectorBox {r_max y_lo y_hi r_max' a b c d : ℝ} {D_dir D_dir' : Set Euc4}
    (hylo : y_lo ≤ 0) (hyhi : 0 ≤ y_hi)
    (hsep : y_hi / cliffR0 < a ∨ b < y_lo / cliffR0) :
    Disjoint (sub24CliffordRadBoxAnn r_max y_lo y_hi D_dir)
      (sub24CliffordSectorBox r_max' a b c d D_dir') := by
  rw [Set.disjoint_left]
  intro z ⟨hzR, hzAnn⟩ hzS
  have hsq_ge : cliffR0 ≤ Real.sqrt (cliffRhoSq z) := by
    rw [← Real.sqrt_sq cliffR0_pos.le]
    exact Real.sqrt_le_sqrt hzAnn
  rcases hsep with hhi | hlo
  · have ha_pos : 0 < a := lt_of_le_of_lt (div_nonneg hyhi cliffR0_pos.le) hhi
    have h1 : y_hi < a * cliffR0 := (div_lt_iff₀ cliffR0_pos).mp hhi
    have h2 : a * cliffR0 ≤ a * Real.sqrt (cliffRhoSq z) := mul_le_mul_of_nonneg_left hsq_ge ha_pos.le
    linarith [hzR.2.2.1, hzS.2.1]
  · have hb_neg : b < 0 := lt_of_lt_of_le hlo (div_nonpos_of_nonpos_of_nonneg hylo cliffR0_pos.le)
    have h1 : b * cliffR0 < y_lo := (lt_div_iff₀ cliffR0_pos).mp hlo
    have h2 : b * Real.sqrt (cliffRhoSq z) ≤ b * cliffR0 := mul_le_mul_of_nonpos_left hsq_ge hb_neg.le
    linarith [hzR.2.1, hzS.2.2.1]

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

omit [SecondCountableTopology M] in
set_option maxHeartbeats 1200000 in
/-- **Manifold Continuous Radial-Sector Clearing Engine (`sub24_cliffRadPush_clear_sectorBox_one`)**:
Pushes a continuous lens `f` continuously off `C.scaledEmbed '' sub24CliffordSectorBox (cliffR0 + ε_r) a b c d D_dir`
(for ANY `a, b, c, d : ℝ`!), fixing `parabLensBdry2D`, preserving
`K_out ∪ C.scaledEmbed '' {cliffRhoSq ≤ cliffR0 ^ 2}`, and staying inside open `U_shell`! -/
theorem sub24_cliffRadPush_clear_sectorBox_one
    (C : SmoothChart4D M K) (hR4 : 4 * C.scale < C.radius)
    {ε_r a b c d : ℝ} {D_dir : Set Euc4}
    (hε0 : 0 < ε_r) (hε16 : cliffR0 + 2 * ε_r ≤ 1 / 16) (hD_cl : IsClosed D_dir)
    {K_out U_shell : Set M} (hKout_cl : IsClosed K_out) (hU_open : IsOpen U_shell)
    {f : Euc 2 → M} (hf_cont : ContinuousOn f parabLens2D)
    (hf_avoid_out : Disjoint (f '' parabLens2D) K_out)
    (hf_avoid_car : Disjoint (f '' parabLens2D) (C.scaledEmbed '' {z : Euc4 | cliffRhoSq z ≤ cliffR0 ^ 2}))
    (hf_shell : f '' parabLens2D ⊆ U_shell)
    (hBout_avoid_out : Disjoint (C.scaledEmbed '' sub24CliffordSectorBoxOut ε_r a b c d D_dir) K_out)
    (hBout_avoid_bdry : Disjoint (C.scaledEmbed '' sub24CliffordSectorBoxOut ε_r a b c d D_dir)
      (f '' parabLensBdry2D))
    (hBout_shell : C.scaledEmbed '' sub24CliffordSectorBoxOut ε_r a b c d D_dir ⊆ U_shell) :
    ∃ f' : Euc 2 → M,
      ContinuousOn f' parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f' p = f p) ∧
      Disjoint (f' '' parabLens2D)
        (K_out ∪ C.scaledEmbed '' {z : Euc4 | cliffRhoSq z ≤ cliffR0 ^ 2} ∪
          C.scaledEmbed '' sub24CliffordSectorBox (cliffR0 + ε_r) a b c d D_dir) ∧
      f' '' parabLens2D ⊆ U_shell := by
  let B_box : Set Euc4 := sub24CliffordSectorBox (cliffR0 + ε_r) a b c d D_dir
  by_cases hBne : B_box.Nonempty
  · let lam : ℝ := (cliffR0 + 2 * ε_r) / cliffR0
    have hlam_gt1 : 1 < lam := by
      dsimp only [lam]; rw [one_lt_div cliffR0_pos]; linarith
    have hlam_le3 : lam ≤ 3 := by
      dsimp only [lam]; rw [div_le_iff₀ cliffR0_pos]
      have hsq : (1 / 16 : ℝ) ^ 2 < (3 * cliffR0) ^ 2 := by rw [mul_pow, cliffR0_sq]; norm_num
      have h3 : (1 / 16 : ℝ) < 3 * cliffR0 := by nlinarith [cliffR0_pos]
      linarith
    let s : ℝ := Real.log lam
    have hs0 : 0 < s := Real.log_pos hlam_gt1
    have hexp_s : Real.exp s = lam := Real.exp_log (by linarith)
    have hs3 : Real.exp s ≤ 3 := hexp_s.symm ▸ hlam_le3
    have hrmax0 : 0 ≤ cliffR0 + ε_r := by linarith [cliffR0_pos]
    have hrmax12 : cliffR0 + ε_r < 1 / 12 := by linarith
    have hBbox_cpt : IsCompact B_box :=
      isCompact_sub24CliffordSectorBox hrmax0 (by linarith) hD_cl
    let K_guard : Set M := K_out ∪ f '' parabLensBdry2D
    have hBdry_cpt : IsCompact (f '' parabLensBdry2D) :=
      sub24_isCompact_parabLensBdry2D.image_of_continuousOn
        (hf_cont.mono sub24_parabLensBdry2D_subset_parabLens2D)
    have hKguard_cl : IsClosed K_guard := hKout_cl.union hBdry_cpt.isClosed
    let U_good : Set M := K_guardᶜ ∩ U_shell
    have hUgood_open : IsOpen U_good := hKguard_cl.isOpen_compl.inter hU_open
    let V_12 : Set Euc4 := {z : Euc4 | cliffRhoSq z < (1 / 12 : ℝ) ^ 2}
    have hV12_open : IsOpen V_12 := isOpen_lt continuous_cliffRhoSq continuous_const
    have hV12_nz : ∀ z ∈ V_12, euc4FstCLM z ≠ 0 ∧ euc4SndCLM z ≠ 0 := fun z hz => by
      obtain ⟨h1, h2⟩ := sub24_cliffRhoSq_coord_bounds (by norm_num : (0 : ℝ) ≤ 1 / 12) hz.le
      exact ⟨norm_pos_iff.mp (by linarith [(abs_le.mp h1).1]),
        norm_pos_iff.mp (by linarith [(abs_le.mp h2).1])⟩
    let F_push : ℝ × Euc4 → M := fun p => C.scaledEmbed (sub24CliffordRadPush p.1 p.2)
    have hPush_b4 : ∀ p ∈ Set.Ioo (-1 : ℝ) (s + 1) ×ˢ V_12,
        Real.exp p.1 ≤ 3 → 0 ≤ p.1 → sub24CliffordRadPush p.1 p.2 ∈ Metric.ball (0 : Euc4) 4 := by
      rintro ⟨t, z⟩ ⟨_, hz⟩ het ht0
      have hrho : cliffRhoSq (sub24CliffordRadPush t z) ≤ (1 / 4 : ℝ) ^ 2 := by
        rw [sub24_cliffordRadPush_cliffRhoSq hz.le ht0 het, show (2 : ℝ) * t = t + t by ring,
          Real.exp_add]
        have hesq : Real.exp t * Real.exp t ≤ 9 := by nlinarith [Real.exp_pos t]
        have hzle : cliffRhoSq z ≤ 1 / 144 := by
          have hz' : cliffRhoSq z < (1 / 12 : ℝ) ^ 2 := hz; linarith
        nlinarith [cliffRhoSq_nonneg z]
      exact Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (cliffRhoSq_lt_bounds (by norm_num : (0 : ℝ) ≤ 1 / 4) le_rfl hrho).2.2.2.2
    let U_dom : Set (ℝ × Euc4) :=
      {p : ℝ × Euc4 | p.2 ∈ V_12 ∧ sub24CliffordRadPush p.1 p.2 ∈ Metric.ball (0 : Euc4) 4}
    have hPush_cont : ContinuousOn (fun p : ℝ × Euc4 => sub24CliffordRadPush p.1 p.2) (Set.univ ×ˢ V_12) :=
      sub24_cliffordRadPush_continuousOn.mono (Set.prod_mono Subset.rfl hV12_nz)
    have hUdom_open : IsOpen U_dom := by
      have hEq : U_dom = (Set.univ ×ˢ V_12) ∩ (fun p : ℝ × Euc4 => sub24CliffordRadPush p.1 p.2) ⁻¹'
          Metric.ball (0 : Euc4) 4 := by ext p; simp [U_dom]
      rw [hEq]
      exact hPush_cont.isOpen_inter_preimage (isOpen_univ.prod hV12_open) Metric.isOpen_ball
    have hFpush_cont : ContinuousOn F_push U_dom :=
      ((C.scaledEmbed_continuousOn hR4.le).mono Metric.ball_subset_closedBall).comp
        (hPush_cont.mono (by exact fun _ hp => ⟨trivial, hp.1⟩)) (fun _ hp => hp.2)
    let W_prod : Set (ℝ × Euc4) := U_dom ∩ F_push ⁻¹' U_good
    have hWprod_open : IsOpen W_prod := hFpush_cont.isOpen_inter_preimage hUdom_open hUgood_open
    have hSub_Wprod : Set.Icc (0 : ℝ) s ×ˢ B_box ⊆ W_prod := by
      rintro ⟨t, z⟩ ⟨⟨ht0, hts⟩, hzB⟩
      have hzV : z ∈ V_12 := by
        change cliffRhoSq z < (1 / 12 : ℝ) ^ 2
        have h1 := hzB.1; nlinarith
      have het3 : Real.exp t ≤ 3 := (Real.exp_le_exp.mpr hts).trans hs3
      have hmem_out : sub24CliffordRadPush t z ∈ sub24CliffordSectorBoxOut ε_r a b c d D_dir := by
        have h := sub24_cliffordSectorBox_push_subset hrmax0 hrmax12.le ht0 hts hs3 ⟨z, hzB, rfl⟩
        rwa [hexp_s] at h
      refine ⟨⟨hzV, hPush_b4 (t, z) ⟨⟨by linarith, by linarith⟩, hzV⟩ het3 ht0⟩, ?_, ?_⟩
      · rintro (hKo | hBd)
        · exact Set.disjoint_left.mp hBout_avoid_out ⟨_, hmem_out, rfl⟩ hKo
        · exact Set.disjoint_left.mp hBout_avoid_bdry ⟨_, hmem_out, rfl⟩ hBd
      · exact hBout_shell ⟨_, hmem_out, rfl⟩
    obtain ⟨V_t, V_z, _, hVz_open, hIt_Vt, hB_Vz, hProd_sub⟩ :=
      generalized_tube_lemma isCompact_Icc hBbox_cpt hWprod_open hSub_Wprod
    obtain ⟨η, hη0, hη_sub⟩ := hBbox_cpt.exists_thickening_subset_open hVz_open hB_Vz
    have hWmem : ∀ t : ℝ, 0 ≤ t → t ≤ s → ∀ z ∈ Metric.thickening η B_box, (t, z) ∈ W_prod :=
      fun t ht0 hts z hz => hProd_sub (Set.mk_mem_prod (hIt_Vt ⟨ht0, hts⟩) (hη_sub hz))
    have hTh_V12 : Metric.thickening η B_box ⊆ V_12 := fun z hz => (hWmem 0 le_rfl hs0.le z hz).1.1
    have hTh_b4 : Metric.thickening η B_box ⊆ Metric.ball (0 : Euc4) 4 := fun z hz =>
      Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (cliffRhoSq_lt_bounds (by norm_num : (0 : ℝ) ≤ 1 / 12) (by norm_num) (hTh_V12 hz).le).2.2.2.2
    let U_M : Set M := C.scaledEmbed '' Metric.thickening η B_box
    have hUM_open : IsOpen U_M := isOpen_scaledEmbed_image hR4 Metric.isOpen_thickening hTh_b4
    have hHalf_sub : Metric.cthickening (η / 2) B_box ⊆ Metric.thickening η B_box :=
      Metric.cthickening_subset_thickening' hη0 (half_lt_self hη0) B_box
    let K_half : Set M := C.scaledEmbed '' Metric.cthickening (η / 2) B_box
    have hKhalf_cl : IsClosed K_half :=
      (hBbox_cpt.cthickening.image_of_continuousOn
        ((C.scaledEmbed_continuousOn hR4.le).mono
          (hHalf_sub.trans (hTh_b4.trans Metric.ball_subset_closedBall)))).isClosed
    let cInv : M → Euc4 := fun y => C.scale⁻¹ • (C.e y - C.center)
    have hcInv_left : ∀ z ∈ Metric.ball (0 : Euc4) 4, cInv (C.scaledEmbed z) = z := fun z hz => by
      dsimp only [cInv, SmoothChart4D.scaledEmbed, SmoothChart4D.scaledAffine]
      have hbw : C.center + C.scale • z ∈ Metric.ball C.center C.radius := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg C.scale_pos.le]
        have h4 : ‖z‖ < 4 := mem_ball_zero_iff.mp hz; nlinarith [C.scale_pos]
      rw [C.e.right_inv (C.closedBall_subset_target (Metric.ball_subset_closedBall hbw)),
        add_sub_cancel_left, smul_smul, inv_mul_cancel₀ C.scale_pos.ne', one_smul]
    have hUM_src : U_M ⊆ C.e.source := by
      rintro _ ⟨z, hz, rfl⟩
      have hbw : C.center + C.scale • z ∈ Metric.ball C.center C.radius := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg C.scale_pos.le]
        have h4 : ‖z‖ < 4 := mem_ball_zero_iff.mp (hTh_b4 hz); nlinarith [C.scale_pos]
      exact C.e.map_target (C.closedBall_subset_target (Metric.ball_subset_closedBall hbw))
    have hcInv_cont : ContinuousOn cInv U_M :=
      ((C.e.continuousOn.mono hUM_src).sub continuousOn_const).const_smul C.scale⁻¹
    let ψ : Euc4 → ℝ := fun z => max 0 (min 1 (1 - Metric.infDist z B_box / (η / 2)))
    have hψ_cont : Continuous ψ :=
      continuous_const.max (continuous_const.min
        (continuous_const.sub ((Metric.continuous_infDist_pt B_box).div_const (η / 2))))
    have hψ_bounds : ∀ z : Euc4, 0 ≤ ψ z ∧ ψ z ≤ 1 := fun z =>
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have hψ_one : ∀ z ∈ B_box, ψ z = 1 := fun z hz => by
      dsimp only [ψ]
      rw [Metric.infDist_zero_of_mem hz, zero_div, sub_zero, min_self, max_eq_right zero_le_one]
    have hψ_zero : ∀ z : Euc4, z ∉ Metric.cthickening (η / 2) B_box → ψ z = 0 := fun z hz => by
      have hge : η / 2 ≤ Metric.infDist z B_box := by
        by_contra hlt; push Not at hlt
        exact hz (Metric.thickening_subset_cthickening (η / 2) B_box
          ((Metric.mem_thickening_iff_infDist_lt hBne).mpr hlt))
      have hdiv : 1 ≤ Metric.infDist z B_box / (η / 2) := (one_le_div (half_pos hη0)).mpr hge
      dsimp only [ψ]
      exact max_eq_left ((min_le_right _ _).trans (by linarith))
    let G_M : M → M := fun y =>
      if y ∈ U_M then C.scaledEmbed (sub24CliffordRadPush (s * ψ (cInv y)) (cInv y)) else y
    have hGM_eq_id_compl : ∀ y ∈ K_halfᶜ, G_M y = y := fun y hy => by
      dsimp only [G_M]
      split_ifs with hU
      · rcases hU with ⟨z, hz, rfl⟩
        have hz_not : z ∉ Metric.cthickening (η / 2) B_box := fun h => hy ⟨z, h, rfl⟩
        rw [hcInv_left z (hTh_b4 hz), hψ_zero z hz_not, mul_zero,
          sub24_cliffordRadPush_zero (hTh_V12 hz).le]
      · rfl
    have hGM_cont : Continuous G_M := by
      rw [continuous_iff_continuousAt]
      intro y
      by_cases hU : y ∈ U_M
      · have hOn : ContinuousOn G_M U_M := by
          have hEq : Set.EqOn G_M (fun x => F_push (s * ψ (cInv x), cInv x)) U_M := fun x hx => by
            simp [G_M, F_push, hx]
          refine (hFpush_cont.comp
            ((continuousOn_const.mul (hψ_cont.comp_continuousOn hcInv_cont)).prodMk hcInv_cont)
            ?_).congr hEq
          rintro _ ⟨z, hz, rfl⟩
          change (s * ψ (cInv (C.scaledEmbed z)), cInv (C.scaledEmbed z)) ∈ U_dom
          rw [hcInv_left z (hTh_b4 hz)]
          exact (hWmem (s * ψ z) (mul_nonneg hs0.le (hψ_bounds z).1)
            (mul_le_of_le_one_right hs0.le (hψ_bounds z).2) z hz).1
        exact hOn.continuousAt (hUM_open.mem_nhds hU)
      · have hyK : y ∈ K_halfᶜ := fun h => hU (Set.image_mono hHalf_sub h)
        exact (continuousOn_id.congr hGM_eq_id_compl).continuousAt (hKhalf_cl.isOpen_compl.mem_nhds hyK)
    refine ⟨G_M ∘ f, hGM_cont.comp_continuousOn hf_cont, ?_, ?_, ?_⟩
    · intro p hp
      change G_M (f p) = f p
      have hnotU : f p ∉ U_M := by
        rintro ⟨z, hz, hEq⟩
        have hG := (hWmem 0 le_rfl hs0.le z hz).2.1
        change F_push (0, z) ∉ K_guard at hG
        dsimp only [F_push] at hG
        rw [sub24_cliffordRadPush_zero (hTh_V12 hz).le, hEq] at hG
        exact hG (Or.inr ⟨p, hp, rfl⟩)
      dsimp only [G_M]; simp only [hnotU, ↓reduceIte]
    · rw [Set.disjoint_left]
      rintro _ ⟨p, hp, rfl⟩ ((hKo | hCar) | hBx)
      · change G_M (f p) ∈ K_out at hKo
        by_cases hU : f p ∈ U_M
        · rcases hU with ⟨z, hz, hEq⟩
          have hU' : f p ∈ U_M := ⟨z, hz, hEq⟩
          dsimp only [G_M] at hKo
          simp only [hU', ↓reduceIte] at hKo
          rw [← hEq, hcInv_left z (hTh_b4 hz)] at hKo
          have ht0 : 0 ≤ s * ψ z := mul_nonneg hs0.le (hψ_bounds z).1
          have hts : s * ψ z ≤ s := mul_le_of_le_one_right hs0.le (hψ_bounds z).2
          exact (hWmem (s * ψ z) ht0 hts z hz).2.1 (Or.inl hKo)
        · dsimp only [G_M] at hKo; simp only [hU, ↓reduceIte] at hKo
          exact Set.disjoint_left.mp hf_avoid_out ⟨p, hp, rfl⟩ hKo
      · change G_M (f p) ∈ C.scaledEmbed '' {z : Euc4 | cliffRhoSq z ≤ cliffR0 ^ 2} at hCar
        by_cases hU : f p ∈ U_M
        · rcases hU with ⟨z, hz, hEq⟩
          have hU' : f p ∈ U_M := ⟨z, hz, hEq⟩
          dsimp only [G_M] at hCar
          simp only [hU', ↓reduceIte] at hCar
          rw [← hEq, hcInv_left z (hTh_b4 hz)] at hCar
          rcases hCar with ⟨w, hw_rho, hwEq⟩
          have hw_le : cliffRhoSq w ≤ cliffR0 ^ 2 := hw_rho
          have ht0 : 0 ≤ s * ψ z := mul_nonneg hs0.le (hψ_bounds z).1
          have hts : s * ψ z ≤ s := mul_le_of_le_one_right hs0.le (hψ_bounds z).2
          have het3 : Real.exp (s * ψ z) ≤ 3 := (Real.exp_le_exp.mpr hts).trans hs3
          have hPush4 : sub24CliffordRadPush (s * ψ z) z ∈ Metric.closedBall (0 : Euc4) 4 :=
            Metric.ball_subset_closedBall (hWmem (s * ψ z) ht0 hts z hz).1.2
          have hw4 : w ∈ Metric.closedBall (0 : Euc4) 4 :=
            Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
              (cliffRhoSq_lt_bounds cliffR0_pos.le (by linarith [cliffR0_lt_16]) hw_rho).2.2.2.2)
          have hzw : sub24CliffordRadPush (s * ψ z) z = w :=
            C.scaledEmbed_injOn hR4.le hPush4 hw4 hwEq.symm
          have hz_gt : cliffR0 ^ 2 < cliffRhoSq z := by
            by_contra hle; push Not at hle
            exact Set.disjoint_left.mp hf_avoid_car ⟨p, hp, rfl⟩ ⟨z, hle, hEq⟩
          have he2 : 1 ≤ Real.exp (2 * (s * ψ z)) := Real.one_le_exp (by linarith)
          have hpush_rho : cliffRhoSq w = Real.exp (2 * (s * ψ z)) * cliffRhoSq z := by
            rw [← hzw, sub24_cliffordRadPush_cliffRhoSq (hTh_V12 hz).le ht0 het3]
          nlinarith [cliffRhoSq_nonneg z, hw_le]
        · dsimp only [G_M] at hCar; simp only [hU, ↓reduceIte] at hCar
          exact Set.disjoint_left.mp hf_avoid_car ⟨p, hp, rfl⟩ hCar
      · change G_M (f p) ∈ C.scaledEmbed '' B_box at hBx
        by_cases hU : f p ∈ U_M
        · rcases hU with ⟨z, hz, hEq⟩
          have hU' : f p ∈ U_M := ⟨z, hz, hEq⟩
          dsimp only [G_M] at hBx
          simp only [hU', ↓reduceIte] at hBx
          rw [← hEq, hcInv_left z (hTh_b4 hz)] at hBx
          rcases hBx with ⟨w, hwB, hwEq⟩
          have ht0 : 0 ≤ s * ψ z := mul_nonneg hs0.le (hψ_bounds z).1
          have hts : s * ψ z ≤ s := mul_le_of_le_one_right hs0.le (hψ_bounds z).2
          have het3 : Real.exp (s * ψ z) ≤ 3 := (Real.exp_le_exp.mpr hts).trans hs3
          have hPush4 : sub24CliffordRadPush (s * ψ z) z ∈ Metric.closedBall (0 : Euc4) 4 :=
            Metric.ball_subset_closedBall (hWmem (s * ψ z) ht0 hts z hz).1.2
          have hw4 : w ∈ Metric.closedBall (0 : Euc4) 4 :=
            Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
              (sub24_cliffordSectorBox_subset_ball2 hrmax0 (by linarith) hwB))
          have hzw : sub24CliffordRadPush (s * ψ z) z = w :=
            C.scaledEmbed_injOn hR4.le hPush4 hw4 hwEq.symm
          have hzB : z ∈ B_box :=
            sub24_cliffordSectorBox_backward_invariant (hTh_V12 hz).le ht0 het3 (hzw.symm ▸ hwB)
          have hψ1 : ψ z = 1 := hψ_one z hzB
          have hz_gt : cliffR0 ^ 2 < cliffRhoSq z := by
            by_contra hle; push Not at hle
            exact Set.disjoint_left.mp hf_avoid_car ⟨p, hp, rfl⟩ ⟨z, hle, hEq⟩
          have hpush_rho : cliffRhoSq w = lam ^ 2 * cliffRhoSq z := by
            rw [← hzw, hψ1, mul_one,
              sub24_cliffordRadPush_cliffRhoSq (hTh_V12 hz).le hs0.le hs3,
              show (2 : ℝ) * s = s + s by ring, Real.exp_add, hexp_s, sq]
          have hlam_mul : lam ^ 2 * cliffR0 ^ 2 = (cliffR0 + 2 * ε_r) ^ 2 := by
            dsimp only [lam]; field_simp [cliffR0_pos.ne']
          have hlt_sq : (cliffR0 + ε_r) ^ 2 < (cliffR0 + 2 * ε_r) ^ 2 := by
            nlinarith [cliffR0_pos]
          have hgt_w : (cliffR0 + 2 * ε_r) ^ 2 < cliffRhoSq w := by
            rw [hpush_rho, ← hlam_mul]
            exact mul_lt_mul_of_pos_left hz_gt (sq_pos_of_pos (by linarith))
          linarith [hwB.1]
        · dsimp only [G_M] at hBx; simp only [hU, ↓reduceIte] at hBx
          exact hU (Set.image_mono (Metric.self_subset_thickening hη0 B_box) hBx)
    · rintro _ ⟨p, hp, rfl⟩
      change G_M (f p) ∈ U_shell
      by_cases hU : f p ∈ U_M
      · rcases hU with ⟨z, hz, hEq⟩
        have hU' : f p ∈ U_M := ⟨z, hz, hEq⟩
        dsimp only [G_M]
        simp only [hU', ↓reduceIte]
        rw [← hEq, hcInv_left z (hTh_b4 hz)]
        exact (hWmem (s * ψ z) (mul_nonneg hs0.le (hψ_bounds z).1)
          (mul_le_of_le_one_right hs0.le (hψ_bounds z).2) z hz).2.2
      · dsimp only [G_M]; simp only [hU, ↓reduceIte]; exact hf_shell ⟨p, hp, rfl⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hBne
    refine ⟨f, hf_cont, fun _ _ => rfl, ?_, hf_shell⟩
    change Disjoint (f '' parabLens2D)
      (K_out ∪ C.scaledEmbed '' {z : Euc4 | cliffRhoSq z ≤ cliffR0 ^ 2} ∪ C.scaledEmbed '' B_box)
    rw [hBne, Set.image_empty, Set.union_empty]
    exact hf_avoid_out.union_right hf_avoid_car

end CliffordSectorBox

/-! ## Section 2: Pass-0 Narrow-Box Specification & Clearing (`< 1/4 * R → < 27/100 * R`) -/

section Pass0NarrowBoxes

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

private lemma sub24_p03_bodyNeckWithout_subset
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (l : Qv.Q.S.κ) :
    sub24BodyNeckObsWithoutCarrier Qv l ⊆ extra05_bodyAndNeckSlabObs Qv := by
  rintro y ((((hW | hCol) | hCar) | hNS) | hSlab)
  · exact Or.inl (Or.inl (Or.inl hW))
  · exact Or.inl (Or.inl (Or.inr hCol))
  · rcases Set.mem_iUnion.mp hCar with ⟨m, hm⟩
    exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m.1, hm⟩))
  · rcases Set.mem_iUnion.mp hNS with ⟨m, hm⟩
    exact Or.inr (Set.mem_iUnion.mpr ⟨m.1, hm⟩)
  · exact Or.inr (Set.mem_iUnion.mpr ⟨l, Or.inr hSlab⟩)

/-- Pass-0 Clifford radial push-out box specification at Whitney label `l` (independent of `S1`!). -/
structure Sub24Pass0BoxSpec
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (Z_bdry : Set M) (l : Qv.Q.S.κ) : Type where
  ε_r : ℝ
  y_lo : ℝ
  y_hi : ℝ
  D_dir : Set Euc4
  hε0 : 0 < ε_r
  hε16 : cliffR0 + 2 * ε_r ≤ 1 / 16
  hylo : y_lo ≤ 0
  hyhi : 0 ≤ y_hi
  hD_cl : IsClosed D_dir
  hBout_disj_static : Disjoint
    ((Qv.Q.cornerChart l).chart.scaledEmbed '' sub24CliffordRadBoxOut ε_r y_lo y_hi D_dir)
    (sub24BodyNeckObsWithoutCarrier Qv l ∪ Z_bdry)

/-- Closed Pass-0 target box `B_box(l) ⊆ (Qv.Q.cornerChart l).chart.imgBall`. -/
def Sub24Pass0BoxSpec.B_box
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {Z_bdry : Set M} {l : Qv.Q.S.κ} (s : Sub24Pass0BoxSpec Qv Z_bdry l) : Set M :=
  (Qv.Q.cornerChart l).chart.scaledEmbed ''
    sub24CliffordRadBox (cliffR0 + s.ε_r) s.y_lo s.y_hi s.D_dir

/-- Swept outer Pass-0 box `B_out(l) ⊆ (Qv.Q.cornerChart l).chart.imgBall`. -/
def Sub24Pass0BoxSpec.B_out
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {Z_bdry : Set M} {l : Qv.Q.S.κ} (s : Sub24Pass0BoxSpec Qv Z_bdry l) : Set M :=
  (Qv.Q.cornerChart l).chart.scaledEmbed ''
    sub24CliffordRadBoxOut s.ε_r s.y_lo s.y_hi s.D_dir

/-- Closed annular exterior `B_box_ann(l) ⊆ B_box(l)` with `cliffR0^2 ≤ cliffRhoSq`. -/
def Sub24Pass0BoxSpec.B_box_ann
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {Z_bdry : Set M} {l : Qv.Q.S.κ} (s : Sub24Pass0BoxSpec Qv Z_bdry l) : Set M :=
  (Qv.Q.cornerChart l).chart.scaledEmbed ''
    sub24CliffordRadBoxAnn (cliffR0 + s.ε_r) s.y_lo s.y_hi s.D_dir

lemma Sub24Pass0BoxSpec.B_out_sub_imgBall
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {Z_bdry : Set M} {l : Qv.Q.S.κ} (s : Sub24Pass0BoxSpec Qv Z_bdry l) :
    s.B_out ⊆ (Qv.Q.cornerChart l).chart.imgBall := by
  rintro _ ⟨z, hz, rfl⟩
  have hlam_le3 : (cliffR0 + 2 * s.ε_r) / cliffR0 ≤ 3 := by
    rw [div_le_iff₀ cliffR0_pos]
    have hsq : (1 / 16 : ℝ) ^ 2 < (3 * cliffR0) ^ 2 := by rw [mul_pow, cliffR0_sq]; norm_num
    have h3 : (1 / 16 : ℝ) < 3 * cliffR0 := by nlinarith [cliffR0_pos]
    linarith [s.hε16]
  have hlam_r : (cliffR0 + 2 * s.ε_r) / cliffR0 * (cliffR0 + s.ε_r) ≤ 1 / 4 := by
    have h1 : cliffR0 + s.ε_r ≤ 1 / 16 := by linarith [s.hε0, s.hε16]
    nlinarith [cliffR0_pos, s.hε0]
  exact (Qv.Q.cornerChart l).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart l).scale_four.le
    ⟨z, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
      (sub24_cliffordRadBox_subset_ball2 (by positivity [cliffR0_pos, s.hε0]) hlam_r hz)), rfl⟩

lemma Sub24Pass0BoxSpec.B_box_sub_B_out
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {Z_bdry : Set M} {l : Qv.Q.S.κ} (s : Sub24Pass0BoxSpec Qv Z_bdry l) :
    s.B_box ⊆ s.B_out := by
  rintro _ ⟨z, hz, rfl⟩
  have hlam_ge1 : 1 ≤ (cliffR0 + 2 * s.ε_r) / cliffR0 :=
    (one_le_div cliffR0_pos).mpr (by linarith [s.hε0])
  refine ⟨z, ⟨hz.1.trans ?_, ?_, ?_, hz.2.2.2⟩, rfl⟩
  · have h1 : cliffR0 + s.ε_r ≤ (cliffR0 + 2 * s.ε_r) / cliffR0 * (cliffR0 + s.ε_r) := by
      nlinarith [cliffR0_pos, s.hε0]
    nlinarith [cliffR0_pos, s.hε0]
  · nlinarith [hz.2.1, s.hylo]
  · nlinarith [hz.2.2.1, s.hyhi]

lemma Sub24Pass0BoxSpec.B_box_sub_imgBall
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {Z_bdry : Set M} {l : Qv.Q.S.κ} (s : Sub24Pass0BoxSpec Qv Z_bdry l) :
    s.B_box ⊆ (Qv.Q.cornerChart l).chart.imgBall :=
  s.B_box_sub_B_out.trans s.B_out_sub_imgBall

lemma Sub24Pass0BoxSpec.B_box_isClosed
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {Z_bdry : Set M} {l : Qv.Q.S.κ} (s : Sub24Pass0BoxSpec Qv Z_bdry l) :
    IsClosed s.B_box :=
  ((isCompact_sub24CliffordRadBox (by linarith [cliffR0_pos, s.hε0]) (by linarith [s.hε0, s.hε16])
    s.hD_cl).image_of_continuousOn
      (((Qv.Q.cornerChart l).chart.scaledEmbed_continuousOn (Qv.Q.cornerChart l).scale_four.le).mono
        fun _ hz => Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (sub24_cliffordRadBox_subset_ball2 (by linarith [cliffR0_pos, s.hε0])
            (by linarith [s.hε0, s.hε16]) hz)))).isClosed

lemma Sub24Pass0BoxSpec.B_box_ann_isClosed
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {Z_bdry : Set M} {l : Qv.Q.S.κ} (s : Sub24Pass0BoxSpec Qv Z_bdry l) :
    IsClosed s.B_box_ann :=
  ((isCompact_sub24CliffordRadBoxAnn (by linarith [cliffR0_pos, s.hε0]) (by linarith [s.hε0, s.hε16])
    s.hD_cl).image_of_continuousOn
      (((Qv.Q.cornerChart l).chart.scaledEmbed_continuousOn (Qv.Q.cornerChart l).scale_four.le).mono
        fun _ hz => Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (sub24_cliffordRadBox_subset_ball2 (by linarith [cliffR0_pos, s.hε0])
            (by linarith [s.hε0, s.hε16]) hz.1)))).isClosed

lemma Sub24Pass0BoxSpec.B_box_sub_ann_union_carrier
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    {Z_bdry : Set M} {l : Qv.Q.S.κ} (s : Sub24Pass0BoxSpec Qv Z_bdry l) :
    s.B_box ⊆ s.B_box_ann ∪ Qv.swarmClosedTorusCarrier l := by
  rintro _ ⟨z, hz, rfl⟩
  by_cases hc : cliffRhoSq z ≤ cliffR0 ^ 2
  · right
    rw [sub24_swarmClosedTorusCarrier_eq_cliffRhoSq_le Qv hLift l]
    exact ⟨z, hc, rfl⟩
  · left
    exact ⟨z, ⟨hz, le_of_not_ge hc⟩, rfl⟩

lemma sub24_pass0_boxUnion_isClosed
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift)
    {Z_bdry : Set M} (boxSpec : ∀ l : Qv.Q.S.κ, Sub24Pass0BoxSpec Qv Z_bdry l) :
    IsClosed (⋃ l : Qv.Q.S.κ, (boxSpec l).B_box) :=
  (hFull.cornerChart_lf.subset fun l => (boxSpec l).B_box_sub_imgBall).isClosed_iUnion
    fun l => (boxSpec l).B_box_isClosed

private lemma sub24_p03_cornerImgBall_step
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    {p₀ y₁ : M} {l : Qv.Q.S.κ} {c₁ c₂ : ℝ}
    (hc₁ : c₁ ≤ 32 / 100) (hc_gap : c₁ + 1 / 108 ≤ c₂)
    (hy₁ : y₁ ∈ (Qv.Q.cornerChart l).chart.imgBall)
    (hy₁_sh : dist (r p₀) (r y₁) < c₁ * extra05_r1SlabClearRadius η_fill (r p₀)) :
    (Qv.Q.cornerChart l).chart.imgBall ⊆
      {y : M | dist (r p₀) (r y) < c₂ * extra05_r1SlabClearRadius η_fill (r p₀)} := by
  intro y hy
  set R := extra05_r1SlabClearRadius η_fill (r p₀)
  have hR : 0 < R := (extra05_r1SlabClearRadius η_fill).pos (r p₀)
  have hη₁ : extra05_r1SlabClearRadius η_fill (r y₁) ≤ (4 / 3 : ℝ) * R := by
    have hlip := s24c_r1SlabClear_lipschitz η_fill (r p₀) (r y₁)
    have h1 := (abs_le.mp hlip).1
    have h2 := (abs_le.mp hlip).2
    have hlt32 : dist (r p₀) (r y₁) < (32 / 100 : ℝ) * R := hy₁_sh.trans_le (by nlinarith)
    linarith
  have hd : dist (r y₁) (r y) < extra05_r1SlabClearRadius η_fill (r y₁) / 144 := by
    have h1 := (Qv.Q.cornerChart l).imgBall_small y₁ hy₁ y hy
    have h2 : stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill) (r y₁) ≤
        stage4TwoRoundEta_v4 η_fill (r y₁) := by
      rw [stage4PieceRadius_eq_div_A3]
      have hdiv : _ / (7680 : ℝ) ≤ stage4TwoRoundEta_v4 η_fill (r y₁) / 7680 :=
        div_le_div_of_nonneg_right (stage4TargetRadius_lt_etaFill_A3 _ (r y₁)).le (by norm_num)
      have hpos := (stage4TwoRoundEta_v4 η_fill).pos (r y₁)
      linarith
    have h3 := (h1.trans_le h2).trans_le (sub24_twoRoundEta_le_preSlab2 η_fill (r y₁))
    rwa [s24c_r1PreSlab2_eq_div] at h3
  have htri := dist_triangle (r p₀) (r y₁) (r y)
  change dist (r p₀) (r y) < c₂ * R
  nlinarith

private lemma sub24_p03_ball_step
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {p₀ y₁ : M} {l : Qv.Q.S.κ} {j : Fin (S1.C l).g} {c₁ c₂ : ℝ}
    (hc₁ : c₁ ≤ 32 / 100) (hc_gap : c₁ + 1 / 108 ≤ c₂)
    (hy₁ : y₁ ∈ s24cPunctureClosedBall S1 l j)
    (hy₁_sh : dist (r p₀) (r y₁) < c₁ * extra05_r1SlabClearRadius η_fill (r p₀)) :
    s24cPunctureClosedBall S1 l j ⊆
      {y : M | dist (r p₀) (r y) < c₂ * extra05_r1SlabClearRadius η_fill (r p₀)} := by
  intro y hy
  set R := extra05_r1SlabClearRadius η_fill (r p₀)
  have hR : 0 < R := (extra05_r1SlabClearRadius η_fill).pos (r p₀)
  have hη₁ : extra05_r1SlabClearRadius η_fill (r y₁) ≤ (4 / 3 : ℝ) * R := by
    have hlip := s24c_r1SlabClear_lipschitz η_fill (r p₀) (r y₁)
    have h1 := (abs_le.mp hlip).1
    have h2 := (abs_le.mp hlip).2
    have hlt32 : dist (r p₀) (r y₁) < (32 / 100 : ℝ) * R := hy₁_sh.trans_le (by nlinarith)
    linarith
  have hd : dist (r y₁) (r y) < extra05_r1SlabClearRadius η_fill (r y₁) / 144 := by
    have h := (s24c_punctureClosedBall_small Qv hLift S1 l j y₁ hy₁ y hy).trans_le
      (sub24_twoRoundEta_le_preSlab2 η_fill (r y₁))
    rwa [s24c_r1PreSlab2_eq_div] at h
  have htri := dist_triangle (r p₀) (r y₁) (r y)
  change dist (r p₀) (r y) < c₂ * R
  nlinarith

set_option maxHeartbeats 1200000 in
/-- **Pass 0 (`sub24_pass0_clear_all_narrowBoxes`)**:
Runs BEFORE Pass 1 (no `.localFill` obstacle yet!), clearing ALL Pass-0 boxes
`⋃ l, (boxSpec l).B_box` from `f_raw` (`< (1 / 4) * R`) inside `< (27 / 100) * R`,
fixing `parabLensBdry2D` identically and preserving ALL of `extra05_bodyAndNeckSlabObs Qv`! -/
theorem sub24_pass0_clear_all_narrowBoxes
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {Z_bdry : Set M}
    (boxSpec : ∀ l : Qv.Q.S.κ, Sub24Pass0BoxSpec Qv Z_bdry l)
    {p₀ : M} {f_raw : Euc 2 → M}
    (hf_cont : ContinuousOn f_raw parabLens2D)
    (hf_bdry_Z : f_raw '' parabLensBdry2D ⊆ Z_bdry)
    (hf_disj : Disjoint (f_raw '' parabLens2D) (extra05_bodyAndNeckSlabObs Qv))
    (hf_shell : ∀ p ∈ parabLens2D,
      dist (r p₀) (r (f_raw p)) < (1 / 4 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)) :
    ∃ f₀ : Euc 2 → M,
      ContinuousOn f₀ parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f₀ p = f_raw p) ∧
      Disjoint (f₀ '' parabLens2D)
        (extra05_bodyAndNeckSlabObs Qv ∪ ⋃ l : Qv.Q.S.κ, (boxSpec l).B_box) ∧
      (∀ p ∈ parabLens2D,
        dist (r p₀) (r (f₀ p)) < (27 / 100 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)) := by
  classical
  let R := extra05_r1SlabClearRadius η_fill (r p₀)
  have hR : 0 < R := (extra05_r1SlabClearRadius η_fill).pos (r p₀)
  let U_27 : Set M := {y : M | dist (r p₀) (r y) < (27 / 100 : ℝ) * R}
  have hU27_open : IsOpen U_27 := isOpen_lt (continuous_const.dist P.continuous_r) continuous_const
  have hLbox_fin : {l : Qv.Q.S.κ |
      ((Qv.Q.cornerChart l).chart.imgBall ∩ {y : M | dist (r p₀) (r y) ≤ (27 / 100 : ℝ) * R}).Nonempty}.Finite := by
    refine hFull.cornerChart_lf.finite_nonempty_inter_compact ?_
    have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
    have hr_prop : IsProperMap r := isProperMap_iff_tendsto_cocompact.mpr ⟨P.continuous_r, P.proper_r⟩
    have hEq : {y : M | dist (r p₀) (r y) ≤ (27 / 100 : ℝ) * R} =
        r ⁻¹' Metric.closedBall (r p₀) ((27 / 100 : ℝ) * R) := by
      ext y; simp [Metric.mem_closedBall, dist_comm]
    rw [hEq]
    refine hr_prop.isCompact_preimage ?_
    have hsub : ((↑) : HalfLine → ℝ) '' Metric.closedBall (r p₀) ((27 / 100 : ℝ) * R) =
        Set.Ici (0 : ℝ) ∩ Metric.closedBall ((r p₀ : HalfLine) : ℝ) ((27 / 100 : ℝ) * R) := by
      ext s; constructor
      · rintro ⟨t, ht, rfl⟩; exact ⟨t.2, ht⟩
      · rintro ⟨hs0, hs1⟩; exact ⟨⟨s, hs0⟩, hs1, rfl⟩
    exact Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
      (hsub ▸ (isCompact_closedBall _ _).inter_left isClosed_Ici)
  let L_box : Finset Qv.Q.S.κ := hLbox_fin.toFinset
  have hInd : ∀ done : Finset Qv.Q.S.κ, done ⊆ L_box →
      ∃ f : Euc 2 → M,
        ContinuousOn f parabLens2D ∧
        (∀ p ∈ parabLensBdry2D, f p = f_raw p) ∧
        Disjoint (f '' parabLens2D)
          (extra05_bodyAndNeckSlabObs Qv ∪ ⋃ l ∈ done, (boxSpec l).B_box) ∧
        (∀ l ∈ L_box \ done, ∀ y ∈ f '' parabLens2D ∩ (boxSpec l).B_box,
          dist (r p₀) (r y) < (1 / 4 : ℝ) * R) ∧
        f '' parabLens2D ⊆ U_27 := by
    intro done
    induction done using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨f_raw, hf_cont, fun _ _ => rfl, by simpa using hf_disj,
        fun _ _ _ hy => by rcases hy.1 with ⟨p, hp, rfl⟩; exact hf_shell p hp,
        by rintro _ ⟨p, hp, rfl⟩; exact (hf_shell p hp).trans (by dsimp only [R]; linarith)⟩
    | @insert l s hl_not ih =>
      intro hsub
      have hlL : l ∈ L_box := hsub (Finset.mem_insert_self l s)
      have hsL : s ⊆ L_box := fun m hm => hsub (Finset.mem_insert_of_mem hm)
      obtain ⟨f, hf_c, hf_b, hf_d, hf_far, hf_u⟩ := ih hsL
      by_cases hAlready : Disjoint (f '' parabLens2D) (boxSpec l).B_box
      · refine ⟨f, hf_c, hf_b, ?_, fun m hm => hf_far m (by
            have := Finset.mem_sdiff.mp hm
            exact Finset.mem_sdiff.mpr ⟨this.1, fun h => this.2 (Finset.mem_insert_of_mem h)⟩), hf_u⟩
        rw [Set.disjoint_left]; rintro y hy (hObs | hU)
        · exact Set.disjoint_left.mp hf_d hy (Or.inl hObs)
        · rcases Set.mem_iUnion₂.mp hU with ⟨m, hm, hym⟩
          rcases Finset.mem_insert.mp hm with rfl | hms
          · exact Set.disjoint_left.mp hAlready hy hym
          · exact Set.disjoint_left.mp hf_d hy (Or.inr (Set.mem_iUnion₂.mpr ⟨m, hms, hym⟩))
      · obtain ⟨y₁, hy₁_f, hy₁_B⟩ := Set.not_disjoint_iff.mp hAlready
        have hImg_U27 : (Qv.Q.cornerChart l).chart.imgBall ⊆ U_27 :=
          sub24_p03_cornerImgBall_step Qv (by norm_num) (by norm_num)
            ((boxSpec l).B_box_sub_imgBall hy₁_B)
            (hf_far l (Finset.mem_sdiff.mpr ⟨hlL, hl_not⟩) y₁ ⟨hy₁_f, hy₁_B⟩)
        let K_far : Set M :=
          (⋃ m ∈ L_box \ insert l s, (boxSpec m).B_box) ∩ {y : M | (1 / 4 : ℝ) * R ≤ dist (r p₀) (r y)}
        let K_out : Set M :=
          sub24BodyNeckObsWithoutCarrier Qv l ∪ (⋃ m ∈ s, (boxSpec m).B_box) ∪ K_far
        have hKout_cl : IsClosed K_out :=
          ((sub24_bodyNeckObsWithoutCarrier_isClosed Qv hLift hFull.cornerChart_lf l).union
            (s.finite_toSet.isClosed_biUnion fun m _ => (boxSpec m).B_box_isClosed)).union
            (((L_box \ insert l s).finite_toSet.isClosed_biUnion fun m _ => (boxSpec m).B_box_isClosed).inter
              (isClosed_le continuous_const (continuous_const.dist P.continuous_r)))
        have hf_avoid_out : Disjoint (f '' parabLens2D) K_out := by
          rw [Set.disjoint_left]; rintro y hy ((hObs | hS) | hF)
          · exact Set.disjoint_left.mp hf_d hy (Or.inl (sub24_p03_bodyNeckWithout_subset Qv l hObs))
          · exact Set.disjoint_left.mp hf_d hy (Or.inr hS)
          · rcases Set.mem_iUnion₂.mp hF.1 with ⟨m, hm, hym⟩
            have hms := Finset.mem_sdiff.mp hm
            have hlt := hf_far m (Finset.mem_sdiff.mpr ⟨hms.1, fun h => hms.2 (Finset.mem_insert_of_mem h)⟩)
              y ⟨hy, hym⟩
            have hge : (1 / 4 : ℝ) * R ≤ dist (r p₀) (r y) := hF.2
            linarith
        have hf_avoid_car : Disjoint (f '' parabLens2D)
            ((Qv.Q.cornerChart l).chart.scaledEmbed '' {z : Euc4 | cliffRhoSq z ≤ cliffR0 ^ 2}) := by
          rw [← sub24_swarmClosedTorusCarrier_eq_cliffRhoSq_le Qv hLift l]
          exact hf_d.mono_right (fun _ h => Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, h⟩))))
        have hBout_avoid_out : Disjoint (boxSpec l).B_out K_out := by
          rw [Set.disjoint_left]; rintro y hy ((hObs | hS) | hF)
          · exact Set.disjoint_left.mp (boxSpec l).hBout_disj_static hy (Or.inl hObs)
          · rcases Set.mem_iUnion₂.mp hS with ⟨m, hm, hym⟩
            have hne : l ≠ m := fun h => hl_not (h ▸ hm)
            exact Set.disjoint_left.mp (hFull.cornerChart_imgBall_pairwise_disjoint hne)
              ((boxSpec l).B_out_sub_imgBall hy) ((boxSpec m).B_box_sub_imgBall hym)
          · rcases Set.mem_iUnion₂.mp hF.1 with ⟨m, hm, hym⟩
            have hne : l ≠ m := fun h => (Finset.mem_sdiff.mp hm).2 (h ▸ Finset.mem_insert_self l s)
            exact Set.disjoint_left.mp (hFull.cornerChart_imgBall_pairwise_disjoint hne)
              ((boxSpec l).B_out_sub_imgBall hy) ((boxSpec m).B_box_sub_imgBall hym)
        have hBout_avoid_bdry : Disjoint (boxSpec l).B_out (f '' parabLensBdry2D) :=
          (boxSpec l).hBout_disj_static.mono_right fun _ ⟨p, hp, hEq⟩ =>
            Or.inr (hf_bdry_Z ⟨p, hp, (hf_b p hp).symm.trans hEq⟩)
        obtain ⟨f', hf'_c, hf'_b, hf'_d, hf'_u⟩ :=
          sub24_cliffRadPush_clear_box_one (Qv.Q.cornerChart l).chart (Qv.Q.cornerChart l).scale_four
            (boxSpec l).hε0 (boxSpec l).hε16 (boxSpec l).hylo (boxSpec l).hyhi (boxSpec l).hD_cl
            hKout_cl hU27_open hf_c hf_avoid_out hf_avoid_car hf_u
            hBout_avoid_out hBout_avoid_bdry ((boxSpec l).B_out_sub_imgBall.trans hImg_U27)
        refine ⟨f', hf'_c, fun p hp => (hf'_b p hp).trans (hf_b p hp), ?_, ?_, hf'_u⟩
        · rw [Set.disjoint_left]; rintro y hy (hObs | hU)
          · rcases sub24_extra05_bodyAndNeckSlabObs_subset_split Qv hLift l hObs with hNo | hCar
            · exact Set.disjoint_left.mp hf'_d hy (Or.inl (Or.inl (Or.inl (Or.inl hNo))))
            · rw [sub24_swarmClosedTorusCarrier_eq_cliffRhoSq_le Qv hLift l] at hCar
              exact Set.disjoint_left.mp hf'_d hy (Or.inl (Or.inr hCar))
          · rcases Set.mem_iUnion₂.mp hU with ⟨m, hm, hym⟩
            rcases Finset.mem_insert.mp hm with rfl | hms
            · exact Set.disjoint_left.mp hf'_d hy (Or.inr hym)
            · exact Set.disjoint_left.mp hf'_d hy (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨m, hms, hym⟩)))))
        · intro m hm y ⟨hyf, hym⟩
          by_contra hge; push Not at hge
          exact Set.disjoint_left.mp hf'_d hyf
            (Or.inl (Or.inl (Or.inr ⟨Set.mem_iUnion₂.mpr ⟨m, hm, hym⟩, hge⟩)))
  obtain ⟨f₀, hf₀_c, hf₀_b, hf₀_d, _, hf₀_u⟩ := hInd L_box (Finset.Subset.refl _)
  refine ⟨f₀, hf₀_c, hf₀_b, ?_, fun p hp => hf₀_u ⟨p, hp, rfl⟩⟩
  rw [Set.disjoint_left]; rintro y hy (hObs | hB)
  · exact Set.disjoint_left.mp hf₀_d hy (Or.inl hObs)
  · rcases Set.mem_iUnion.mp hB with ⟨l, hl⟩
    have hl_lt : dist (r p₀) (r y) < (27 / 100 : ℝ) * R := hf₀_u hy
    have hlL : l ∈ L_box := hLbox_fin.mem_toFinset.mpr
      ⟨y, (boxSpec l).B_box_sub_imgBall hl, le_of_lt hl_lt⟩
    exact Set.disjoint_left.mp hf₀_d hy (Or.inr (Set.mem_iUnion₂.mpr ⟨l, hlL, hl⟩))

end Pass0NarrowBoxes

/-! ## Section 3: Box-Preserving & Sector-Capable Pass 1 (`< 27/100 * R → < 3/10 * R`) -/

section SectorPass1

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Exact 3-way trichotomy for every opaque `.localFill` closed ball `(l, j)` AFTER Pass 0:
1. `interior_covered`: already `⊆ carrier l ∪ (boxSpec l).B_box` (0-line Pass-1 no-op!),
2. `exterior`: disjoint from `extra05_bodyAndNeckSlabObs Qv ∪ ⋃ m, (boxSpec m).B_box` (Phase 1A!),
3. `sector_boundary`: covered by a tiny single-ray two-slope radial-sector box avoiding
   `sub24BodyNeckObsWithoutCarrier Qv l`, `Z_bdry`, `(boxSpec l).B_box_ann`, and all other
   `.localFill` balls (Phase 1B!). -/
inductive Sub24Pass1BoxLocalClass
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {Z_bdry : Set M}
    (boxSpec : ∀ m : Qv.Q.S.κ, Sub24Pass0BoxSpec Qv Z_bdry m)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) : Prop where
  | interior_covered
      (hsub : s24cPunctureClosedBall S1 l j ⊆ Qv.swarmClosedTorusCarrier l ∪ (boxSpec l).B_box)
  | exterior
      (hdisj : Disjoint (s24cPunctureClosedBall S1 l j)
        (extra05_bodyAndNeckSlabObs Qv ∪ ⋃ m : Qv.Q.S.κ, (boxSpec m).B_box))
  | sector_boundary
      (ε_r a b c d : ℝ) (D_dir : Set Euc4)
      (hε0 : 0 < ε_r) (hε16 : cliffR0 + 2 * ε_r ≤ 1 / 16) (hD_cl : IsClosed D_dir)
      (hball_sub : s24cPunctureClosedBall S1 l j ⊆
        (Qv.Q.cornerChart l).chart.scaledEmbed '' sub24CliffordSectorBox (cliffR0 + ε_r) a b c d D_dir)
      (hSout_disj_static : Disjoint
        ((Qv.Q.cornerChart l).chart.scaledEmbed '' sub24CliffordSectorBoxOut ε_r a b c d D_dir)
        (sub24BodyNeckObsWithoutCarrier Qv l ∪ (boxSpec l).B_box_ann ∪ Z_bdry))
      (hSout_disj_otherLoc : ∀ l' (j' : Fin (S1.C l').g), ¬ S1.isParTorus l' j' →
        (⟨l', j'⟩ : Σ m : Qv.Q.S.κ, Fin (S1.C m).g) ≠ ⟨l, j⟩ →
        ¬ (s24cPunctureClosedBall S1 l' j' ⊆ Qv.swarmClosedTorusCarrier l' ∪ (boxSpec l').B_box) →
        Disjoint
          ((Qv.Q.cornerChart l).chart.scaledEmbed '' sub24CliffordSectorBoxOut ε_r a b c d D_dir)
          (s24cPunctureClosedBall S1 l' j'))

set_option maxHeartbeats 1800000 in
/-- **Box-Preserving & Sector-Capable Pass 1 (`sub24_pass1_clear_localFill_preserve_bodyAndBoxes`)**:
Takes Pass 0's output `f₀` (avoiding `extra05_bodyAndNeckSlabObs Qv ∪ ⋃ m, (boxSpec m).B_box`
inside `< (27 / 100) * R`) and clears ALL `.localFill` balls `s24cLocalFillUnion S1` inside
`< (3 / 10) * R` while preserving ALL of `extra05_bodyAndNeckSlabObs Qv ∪ ⋃ m, (boxSpec m).B_box`! -/
theorem sub24_pass1_clear_localFill_preserve_bodyAndBoxes
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hCL : V0Stage1ClosedLocalFillClear S1)
    {Z_bdry : Set M}
    (boxSpec : ∀ m : Qv.Q.S.κ, Sub24Pass0BoxSpec Qv Z_bdry m)
    (hClass : ∀ l (j : Fin (S1.C l).g), ¬ S1.isParTorus l j →
      Sub24Pass1BoxLocalClass Qv hLift S1 boxSpec l j)
    {p₀ : M} {ρ_c : ℝ} {Φ_col : Euc4 → M}
    (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_bij : ∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z))
    (hΦ_disj : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D)
      (s24cStage1Obs Qv hLift S1 (s24cParTorusShellUnion Qv)))
    (hΦ_shell : ∀ y ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D,
      dist (r p₀) (r y) < (27 / 100 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀))
    {f₀ : Euc 2 → M}
    (hf₀_cont : ContinuousOn f₀ parabLens2D)
    (hf₀_bdry : ∀ p ∈ parabLensBdry2D, f₀ p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
    (hf₀_bdry_Z : f₀ '' parabLensBdry2D ⊆ Z_bdry)
    (hf₀_disj : Disjoint (f₀ '' parabLens2D)
      (extra05_bodyAndNeckSlabObs Qv ∪ ⋃ m : Qv.Q.S.κ, (boxSpec m).B_box))
    (hf₀_shell : ∀ p ∈ parabLens2D,
      dist (r p₀) (r (f₀ p)) < (27 / 100 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)) :
    ∃ f₁ : Euc 2 → M,
      ContinuousOn f₁ parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f₁ p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      Disjoint (f₁ '' parabLens2D)
        (extra05_bodyAndNeckSlabObs Qv ∪ s24cLocalFillUnion S1 ∪
          ⋃ m : Qv.Q.S.κ, (boxSpec m).B_box) ∧
      (∀ p ∈ parabLens2D,
        dist (r p₀) (r (f₁ p)) < (3 / 10 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)) := by
  classical
  let R := extra05_r1SlabClearRadius η_fill (r p₀)
  have hR : 0 < R := (extra05_r1SlabClearRadius η_fill).pos (r p₀)
  let B_all : Set M := ⋃ m : Qv.Q.S.κ, (boxSpec m).B_box
  have hBall_cl_all : IsClosed B_all := sub24_pass0_boxUnion_isClosed hFull boxSpec
  let K_base : Set M := extra05_bodyAndNeckSlabObs Qv ∪ B_all
  have hKbase_cl : IsClosed K_base := (extra05_isClosed_bodyAndNeckSlabObs Qv hLift).union hBall_cl_all
  -- Shrink `ρ_c` to `ρ_col` so `Φ_col '' thickening ρ_col parabLensBdry4D` also avoids `K_base`!
  have hBdry4_disj : Disjoint (Φ_col '' parabLensBdry4D) K_base := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, ⟨hz0, hz3, hz1, hz2⟩, rfl⟩ hObs
    let p : Euc 2 := WithLp.toLp 2 ![z 1, z 2]
    have hp : p ∈ parabLensBdry2D := ⟨hz1, hz2⟩
    have hzEq : WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] = z := by
      ext k; fin_cases k
      · exact hz0.symm
      · rfl
      · rfl
      · exact hz3.symm
    have hfp : f₀ p = Φ_col z := (hf₀_bdry p hp).trans (congrArg Φ_col hzEq)
    exact Set.disjoint_left.mp hf₀_disj ⟨p, sub24_parabLensBdry2D_subset_parabLens2D hp, hfp⟩ hObs
  let W_col : Set Euc4 := Metric.thickening ρ_c parabLensBdry4D ∩ Φ_col ⁻¹' K_baseᶜ
  have hWcol_open : IsOpen W_col :=
    hΦ_sm.continuousOn.isOpen_inter_preimage Metric.isOpen_thickening hKbase_cl.isOpen_compl
  obtain ⟨ρ_a, hρa0, hρa_sub⟩ :=
    isCompact_parabLensBdry4D.exists_thickening_subset_open hWcol_open fun z hz =>
      ⟨Metric.self_subset_thickening hρc0 parabLensBdry4D hz,
        fun h => Set.disjoint_left.mp hBdry4_disj ⟨z, hz, rfl⟩ h⟩
  let ρ_col : ℝ := min ρ_a ρ_c
  have hρcol0 : 0 < ρ_col := lt_min hρa0 hρc0
  have hρcol1 : ρ_col < 1 / 4 := (min_le_right _ _).trans_lt hρc1
  have hTh_sub_c : Metric.thickening ρ_col parabLensBdry4D ⊆ Metric.thickening ρ_c parabLensBdry4D :=
    Metric.thickening_mono (min_le_right _ _) _
  have hTh_sub_a : Metric.thickening ρ_col parabLensBdry4D ⊆ Metric.thickening ρ_a parabLensBdry4D :=
    Metric.thickening_mono (min_le_left _ _) _
  have hΦ_disj_base : Disjoint (Φ_col '' Metric.thickening ρ_col parabLensBdry4D) K_base := by
    rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ hObs
    exact (hρa_sub (hTh_sub_a hz)).2 hObs
  -- Finite index set of `.localFill` balls inside the `< (3 / 10) * R` shell:
  let L_fin : Finset Qv.Q.S.κ := (s24c_finite_stage1_in_shell Qv hLift S1 p₀ (3 / 10)).toFinset
  let LocIdx := Σ l : Qv.Q.S.κ, Fin (S1.C l).g
  let S_loc : Finset LocIdx :=
    (L_fin.sigma fun l => (Finset.univ : Finset (Fin (S1.C l).g))).filter
      fun x => ¬ S1.isParTorus x.1 x.2
  have hSloc_notPar : ∀ x ∈ S_loc, ¬ S1.isParTorus x.1 x.2 := fun x hx => (Finset.mem_filter.mp hx).2
  let S_ext : Finset LocIdx :=
    S_loc.filter fun x => Disjoint (s24cPunctureClosedBall S1 x.1 x.2) K_base
  let S_int : Finset LocIdx :=
    (S_loc \ S_ext).filter fun x =>
      s24cPunctureClosedBall S1 x.1 x.2 ⊆ Qv.swarmClosedTorusCarrier x.1 ∪ (boxSpec x.1).B_box
  let S_bdy : Finset LocIdx := (S_loc \ S_ext) \ S_int
  let ctr : LocIdx → M := fun x =>
    (S1.B.base x.1).F (S1.ρ x.1) (euc2ProdToEuc4 ((S1.C x.1).u x.2, 0))
  have hctr_in_ball : ∀ x : LocIdx, ctr x ∈ s24cPunctureClosedBall S1 x.1 x.2 := fun x => by
    let p : StandardHandle :=
      (⟨(S1.C x.1).u x.2, mem_closedBall_zero_iff.mpr
        (by linarith [(S1.C x.1).size_pos (S1.δ x.1) x.2, (S1.C x.1).size_in (S1.δ x.1) x.2])⟩,
       ⟨0, mem_closedBall_self zero_le_one⟩)
    exact ⟨handleToEuc4 p, ⟨p, by simpa [p] using ((S1.C x.1).size_pos (S1.δ x.1) x.2).le, rfl⟩, rfl⟩
  have hBall_in_union : ∀ x ∈ S_loc, s24cPunctureClosedBall S1 x.1 x.2 ⊆ s24cLocalFillUnion S1 := by
    intro x hx y hy
    refine Set.mem_iUnion.mpr ⟨x.1, Set.mem_iUnion.mpr ⟨x.2, ?_⟩⟩
    cases hk : S1.kind x.1 x.2 with
    | parallelTorus =>
        exact False.elim (hSloc_notPar x hx (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]))
    | localFill => exact hy
  have hBall_cl : ∀ x : LocIdx, IsClosed (s24cPunctureClosedBall S1 x.1 x.2) := fun x =>
    (s24cPunctureClosedBall_isCompact S1 x.1 x.2).isClosed
  -- Phase 1A: clear all exterior `.localFill` balls `S_ext` inside `< (288 / 1000) * R` preserving `K_base`!
  let P_pts : Set M := (S_ext.image ctr : Set M)
  have hΦ_disj_P : Disjoint (Φ_col '' Metric.thickening ρ_col parabLensBdry4D) P_pts := by
    refine (hΦ_disj.mono_left (Set.image_mono hTh_sub_c)).mono_right ?_
    rintro _ hx
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨x, hxS, rfl⟩
    exact Or.inr (hBall_in_union x (Finset.mem_filter.mp hxS).1 (hctr_in_ball x))
  obtain ⟨f_mid0, hfm0_c, hfm0_b, hfm0_d, hfm0_s⟩ :=
    s24c_resmooth_miss_finite_pts P.continuous_r
      (by norm_num : (0 : ℝ) < 275 / 1000) (by norm_num : (0 : ℝ) ≤ 1 / 12)
      (by norm_num : 2 * (275 / 1000 : ℝ) + (275 / 1000) * (1 / 12) ≤ 1)
      (s24c_r1SlabClear_lipschitz η_fill)
      hKbase_cl (Finset.finite_toSet _)
      hρcol0 hρcol1 (hΦ_sm.mono hTh_sub_c) (hΦ_inj.mono hTh_sub_c)
      (fun z hz => hΦ_bij z (hTh_sub_c hz))
      hΦ_disj_base hΦ_disj_P
      (fun y hy => (hΦ_shell y (Set.image_mono hTh_sub_c hy)).trans (by linarith [hR]))
      hf₀_cont hf₀_bdry hf₀_disj
      (fun p hp => (hf₀_shell p hp).trans (by linarith [hR]))
  let U_288 : Set M := {y : M | dist (r p₀) (r y) < (288 / 1000 : ℝ) * R}
  have hU288_open : IsOpen U_288 := isOpen_lt (continuous_const.dist P.continuous_r) continuous_const
  have hInd_ext : ∀ done : Finset LocIdx, done ⊆ S_ext →
      ∃ f : Euc 2 → M,
        ContinuousOn f parabLens2D ∧
        (∀ p ∈ parabLensBdry2D, f p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
        Disjoint (f '' parabLens2D)
          (K_base ∪ ⋃ x ∈ done, s24cPunctureClosedBall S1 x.1 x.2) ∧
        (∀ x ∈ S_ext \ done, ctr x ∉ f '' parabLens2D) ∧
        (∀ x ∈ S_ext \ done, ∀ y ∈ f '' parabLens2D ∩ s24cPunctureClosedBall S1 x.1 x.2,
          dist (r p₀) (r y) < (275 / 1000 : ℝ) * R) ∧
        f '' parabLens2D ⊆ U_288 := by
    intro done
    induction done using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨f_mid0, hfm0_c, hfm0_b, ?_, fun x hx hmem => ?_, fun x _ y hy => ?_, ?_⟩
      · simpa using hfm0_d.mono_right Set.subset_union_left
      · exact Set.disjoint_left.mp hfm0_d hmem
          (Or.inr (Finset.mem_coe.mpr (Finset.mem_image_of_mem ctr (Finset.mem_sdiff.mp hx).1)))
      · rcases hy.1 with ⟨p, hp, rfl⟩; exact hfm0_s p hp
      · rintro _ ⟨p, hp, rfl⟩; exact (hfm0_s p hp).trans (by dsimp only [R]; linarith)
    | @insert a s ha_not ih =>
      intro hsub
      have haE : a ∈ S_ext := hsub (Finset.mem_insert_self a s)
      have haS : a ∈ S_loc := (Finset.mem_filter.mp haE).1
      have haDisjBase : Disjoint (s24cPunctureClosedBall S1 a.1 a.2) K_base :=
        (Finset.mem_filter.mp haE).2
      have hsE : s ⊆ S_ext := fun x hx => hsub (Finset.mem_insert_of_mem hx)
      obtain ⟨f, hf_c, hf_b, hf_d, hf_ctr, hf_far, hf_u⟩ := ih hsE
      by_cases hAlready : Disjoint (f '' parabLens2D) (s24cPunctureClosedBall S1 a.1 a.2)
      · refine ⟨f, hf_c, hf_b, ?_, fun x hx => hf_ctr x (by
            have := Finset.mem_sdiff.mp hx
            exact Finset.mem_sdiff.mpr ⟨this.1, fun h => this.2 (Finset.mem_insert_of_mem h)⟩),
          fun x hx => hf_far x (by
            have := Finset.mem_sdiff.mp hx
            exact Finset.mem_sdiff.mpr ⟨this.1, fun h => this.2 (Finset.mem_insert_of_mem h)⟩), hf_u⟩
        rw [Set.disjoint_left]; rintro y hy (hb | hu)
        · exact Set.disjoint_left.mp hf_d hy (Or.inl hb)
        · rcases Set.mem_iUnion₂.mp hu with ⟨x, hx, hyx⟩
          rcases Finset.mem_insert.mp hx with rfl | hxs
          · exact Set.disjoint_left.mp hAlready hy hyx
          · exact Set.disjoint_left.mp hf_d hy (Or.inr (Set.mem_iUnion₂.mpr ⟨x, hxs, hyx⟩))
      · obtain ⟨y₁, hy₁_f, hy₁_a⟩ := Set.not_disjoint_iff.mp hAlready
        have ha_sd : a ∈ S_ext \ s := Finset.mem_sdiff.mpr ⟨haE, ha_not⟩
        have hBa_sub_U : s24cPunctureClosedBall S1 a.1 a.2 ⊆ U_288 :=
          sub24_p03_ball_step Qv hLift S1 (by norm_num) (by norm_num)
            hy₁_a (hf_far a ha_sd y₁ ⟨hy₁_f, hy₁_a⟩)
        let K_rem_ctr : Set M := ((S_ext \ insert a s).image ctr : Set M)
        let K_rem_far : Set M :=
          (⋃ x ∈ S_ext \ insert a s, s24cPunctureClosedBall S1 x.1 x.2) ∩
            {y : M | (275 / 1000 : ℝ) * R ≤ dist (r p₀) (r y)}
        let K_av : Set M :=
          (K_base ∪ ⋃ x ∈ s, s24cPunctureClosedBall S1 x.1 x.2) ∪ (K_rem_ctr ∪ K_rem_far)
        have hKav_cl : IsClosed K_av :=
          (hKbase_cl.union (s.finite_toSet.isClosed_biUnion fun x _ => hBall_cl x)).union
            ((Finset.finite_toSet _).isClosed.union
              (((S_ext \ insert a s).finite_toSet.isClosed_biUnion fun x _ => hBall_cl x).inter
                (isClosed_le continuous_const (continuous_const.dist P.continuous_r))))
        have hBa_av : Disjoint (s24cPunctureClosedBall S1 a.1 a.2) K_av := by
          rw [Set.disjoint_left]; rintro y hya ((hb | hs') | (hc' | hfar'))
          · exact Set.disjoint_left.mp haDisjBase hya hb
          · rcases Set.mem_iUnion₂.mp hs' with ⟨x, hxs, hyx⟩
            have hne : a ≠ x := fun h => ha_not (h ▸ hxs)
            exact Set.disjoint_left.mp
              (hCL.hLoc_pw a.1 a.2 x.1 x.2 (hSloc_notPar a haS)
                (hSloc_notPar x (Finset.mem_filter.mp (hsE hxs)).1) hne) hya hyx
          · rcases Finset.mem_image.mp (Finset.mem_coe.mp hc') with ⟨x, hx, rfl⟩
            have hxsd := Finset.mem_sdiff.mp hx
            have hne : a ≠ x := fun h => hxsd.2 (h ▸ Finset.mem_insert_self a s)
            exact Set.disjoint_left.mp
              (hCL.hLoc_pw a.1 a.2 x.1 x.2 (hSloc_notPar a haS)
                (hSloc_notPar x (Finset.mem_filter.mp hxsd.1).1) hne) hya (hctr_in_ball x)
          · rcases Set.mem_iUnion₂.mp hfar'.1 with ⟨x, hx, hyx⟩
            have hxsd := Finset.mem_sdiff.mp hx
            have hne : a ≠ x := fun h => hxsd.2 (h ▸ Finset.mem_insert_self a s)
            exact Set.disjoint_left.mp
              (hCL.hLoc_pw a.1 a.2 x.1 x.2 (hSloc_notPar a haS)
                (hSloc_notPar x (Finset.mem_filter.mp hxsd.1).1) hne) hya hyx
        have hf_av : Disjoint (f '' parabLens2D) K_av := by
          rw [Set.disjoint_left]; rintro y hy (hd' | (hc' | hfar'))
          · exact Set.disjoint_left.mp hf_d hy hd'
          · rcases Finset.mem_image.mp (Finset.mem_coe.mp hc') with ⟨x, hx, rfl⟩
            have hxsd := Finset.mem_sdiff.mp hx
            exact hf_ctr x (Finset.mem_sdiff.mpr ⟨hxsd.1, fun h => hxsd.2 (Finset.mem_insert_of_mem h)⟩) hy
          · rcases Set.mem_iUnion₂.mp hfar'.1 with ⟨x, hx, hyx⟩
            have hxsd := Finset.mem_sdiff.mp hx
            have hlt := hf_far x
              (Finset.mem_sdiff.mpr ⟨hxsd.1, fun h => hxsd.2 (Finset.mem_insert_of_mem h)⟩) y ⟨hy, hyx⟩
            have hge : (275 / 1000 : ℝ) * R ≤ dist (r p₀) (r y) := hfar'.2
            linarith
        have hf_bdry_a : Disjoint (f '' parabLensBdry2D) (s24cPunctureClosedBall S1 a.1 a.2) := by
          rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hya
          rw [hf_b p hp] at hya
          exact Set.disjoint_left.mp hΦ_disj
            ⟨_, Metric.self_subset_thickening hρc0 _ ⟨rfl, rfl, hp.1, hp.2⟩, rfl⟩
            (Or.inr (hBall_in_union a haS hya))
        obtain ⟨U_loc, hUloc_o, hB_sub, hF_cd, hF_bij, hF_inj⟩ :=
          hCL.hLoc_chart a.1 a.2 (hSloc_notPar a haS)
        obtain ⟨_, f', _, hf'_c, hf'_b, hf'_d, hf'_u⟩ :=
          v0d_clear_localFill_puncture_noUF S1 a.1 a.2 (hSloc_notPar a haS)
            hUloc_o hB_sub hF_cd hF_bij hF_inj hKav_cl hU288_open hBa_av hBa_sub_U
            hf_c hf_av hf_u hf_bdry_a (hf_ctr a ha_sd)
        refine ⟨f', hf'_c, fun p hp => (hf'_b p hp).trans (hf_b p hp), ?_, ?_, ?_, hf'_u⟩
        · rw [Set.disjoint_left]; rintro y hy (hb | hu)
          · exact Set.disjoint_left.mp hf'_d hy (Or.inl (Or.inl (Or.inl (Or.inl hb))))
          · rcases Set.mem_iUnion₂.mp hu with ⟨x, hx, hyx⟩
            rcases Finset.mem_insert.mp hx with rfl | hxs
            · exact Set.disjoint_left.mp hf'_d hy (Or.inl (Or.inr hyx))
            · exact Set.disjoint_left.mp hf'_d hy
                (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨x, hxs, hyx⟩)))))
        · intro x hx hmem
          exact Set.disjoint_left.mp hf'_d hmem
            (Or.inl (Or.inl (Or.inr (Or.inl (Finset.mem_coe.mpr (Finset.mem_image_of_mem ctr hx))))))
        · intro x hx y ⟨hyf, hyx⟩
          by_contra hge; push Not at hge
          exact Set.disjoint_left.mp hf'_d hyf
            (Or.inl (Or.inl (Or.inr (Or.inr ⟨Set.mem_iUnion₂.mpr ⟨x, hx, hyx⟩, hge⟩))))
  obtain ⟨f_ext, hfe_c, hfe_b, hfe_d, _, _, hfe_u⟩ := hInd_ext S_ext (Finset.Subset.refl _)
  -- Phase 1B: clear all radial-sector boundary `.localFill` balls `S_bdy` inside `< (3 / 10) * R`
  -- preserving `K_base` AND all already-cleared balls!
  let U_30 : Set M := {y : M | dist (r p₀) (r y) < (3 / 10 : ℝ) * R}
  have hU30_open : IsOpen U_30 := isOpen_lt (continuous_const.dist P.continuous_r) continuous_const
  have hForBox_cl (l : Qv.Q.S.κ) : IsClosed (⋃ m : {m : Qv.Q.S.κ // m ≠ l}, (boxSpec m.1).B_box) :=
    ((hFull.cornerChart_lf.comp_injective Subtype.val_injective).subset
      fun m => (boxSpec m.1).B_box_sub_imgBall).isClosed_iUnion
      fun m => (boxSpec m.1).B_box_isClosed
  have hInd_bdy : ∀ done : Finset LocIdx, done ⊆ S_bdy →
      ∃ f : Euc 2 → M,
        ContinuousOn f parabLens2D ∧
        (∀ p ∈ parabLensBdry2D, f p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
        Disjoint (f '' parabLens2D)
          (K_base ∪ (⋃ x ∈ S_ext, s24cPunctureClosedBall S1 x.1 x.2) ∪
            (⋃ x ∈ done, s24cPunctureClosedBall S1 x.1 x.2)) ∧
        (∀ x ∈ S_bdy \ done, ∀ y ∈ f '' parabLens2D ∩ s24cPunctureClosedBall S1 x.1 x.2,
          dist (r p₀) (r y) < (288 / 1000 : ℝ) * R) ∧
        f '' parabLens2D ⊆ U_30 := by
    intro done
    induction done using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨f_ext, hfe_c, hfe_b, ?_, fun x _ y hy => hfe_u hy.1,
        fun y hy => by
          have hlt : dist (r p₀) (r y) < (288 / 1000 : ℝ) * R := hfe_u hy
          change dist (r p₀) (r y) < (3 / 10 : ℝ) * R
          linarith [hR]⟩
      simpa using hfe_d
    | @insert a s ha_not ih =>
      intro hsub
      have haB : a ∈ S_bdy := hsub (Finset.mem_insert_self a s)
      have ha_s1 : a ∈ S_loc \ S_ext := (Finset.mem_sdiff.mp haB).1
      have haS : a ∈ S_loc := (Finset.mem_sdiff.mp ha_s1).1
      have ha_notExt : a ∉ S_ext := (Finset.mem_sdiff.mp ha_s1).2
      have ha_notInt : a ∉ S_int := (Finset.mem_sdiff.mp haB).2
      have hsB : s ⊆ S_bdy := fun x hx => hsub (Finset.mem_insert_of_mem hx)
      obtain ⟨f, hf_c, hf_b, hf_d, hf_far, hf_u⟩ := ih hsB
      by_cases hAlready : Disjoint (f '' parabLens2D) (s24cPunctureClosedBall S1 a.1 a.2)
      · refine ⟨f, hf_c, hf_b, ?_, fun x hx => hf_far x (by
            have := Finset.mem_sdiff.mp hx
            exact Finset.mem_sdiff.mpr ⟨this.1, fun h => this.2 (Finset.mem_insert_of_mem h)⟩), hf_u⟩
        rw [Set.disjoint_left]; rintro y hy ((hb | he) | hd)
        · exact Set.disjoint_left.mp hf_d hy (Or.inl (Or.inl hb))
        · exact Set.disjoint_left.mp hf_d hy (Or.inl (Or.inr he))
        · rcases Set.mem_iUnion₂.mp hd with ⟨x, hx, hyx⟩
          rcases Finset.mem_insert.mp hx with rfl | hxs
          · exact Set.disjoint_left.mp hAlready hy hyx
          · exact Set.disjoint_left.mp hf_d hy (Or.inr (Set.mem_iUnion₂.mpr ⟨x, hxs, hyx⟩))
      · obtain ⟨y₁, hy₁_f, hy₁_a⟩ := Set.not_disjoint_iff.mp hAlready
        have hNotExt : ¬ Disjoint (s24cPunctureClosedBall S1 a.1 a.2) K_base := fun hd =>
          ha_notExt (Finset.mem_filter.mpr ⟨haS, hd⟩)
        have hNotInt : ¬ (s24cPunctureClosedBall S1 a.1 a.2 ⊆
            Qv.swarmClosedTorusCarrier a.1 ∪ (boxSpec a.1).B_box) := fun hs' =>
          ha_notInt (Finset.mem_filter.mpr ⟨ha_s1, hs'⟩)
        have hCla := hClass a.1 a.2 (hSloc_notPar a haS)
        cases hCla with
        | interior_covered hsub' => exact False.elim (hNotInt hsub')
        | exterior hdisj' => exact False.elim (hNotExt hdisj')
        | sector_boundary ε_r a_s b_s c_s d_s D_dir hε0 hε16 hD_cl hball_sub hSout_stat hSout_loc =>
          have hSout_img : (Qv.Q.cornerChart a.1).chart.scaledEmbed ''
              sub24CliffordSectorBoxOut ε_r a_s b_s c_s d_s D_dir ⊆ (Qv.Q.cornerChart a.1).chart.imgBall := by
            rintro _ ⟨z, hz, rfl⟩
            have hlam_le3 : (cliffR0 + 2 * ε_r) / cliffR0 ≤ 3 := by
              rw [div_le_iff₀ cliffR0_pos]
              have hsq : (1 / 16 : ℝ) ^ 2 < (3 * cliffR0) ^ 2 := by rw [mul_pow, cliffR0_sq]; norm_num
              have h3 : (1 / 16 : ℝ) < 3 * cliffR0 := by nlinarith [cliffR0_pos]
              linarith
            have hlam_r : (cliffR0 + 2 * ε_r) / cliffR0 * (cliffR0 + ε_r) ≤ 1 / 4 := by
              have h1 : cliffR0 + ε_r ≤ 1 / 16 := by linarith
              nlinarith [cliffR0_pos, hε0]
            exact (Qv.Q.cornerChart a.1).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart a.1).scale_four.le
              ⟨z, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
                (sub24_cliffordSectorBox_subset_ball2 (by positivity [cliffR0_pos, hε0]) hlam_r hz)), rfl⟩
          have hy₁_img : y₁ ∈ (Qv.Q.cornerChart a.1).chart.imgBall := by
            rcases hball_sub hy₁_a with ⟨z, hz, rfl⟩
            exact (Qv.Q.cornerChart a.1).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart a.1).scale_four.le
              ⟨z, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
                (sub24_cliffordSectorBox_subset_ball2 (by linarith [cliffR0_pos, hε0])
                  (by linarith) hz)), rfl⟩
          have hImg_U30 : (Qv.Q.cornerChart a.1).chart.imgBall ⊆ U_30 :=
            sub24_p03_cornerImgBall_step Qv (by norm_num) (by norm_num) hy₁_img
              (hf_far a (Finset.mem_sdiff.mpr ⟨haB, ha_not⟩) y₁ ⟨hy₁_f, hy₁_a⟩)
          let K_rem_far : Set M :=
            (⋃ x ∈ S_bdy \ insert a s, s24cPunctureClosedBall S1 x.1 x.2) ∩
              {y : M | (288 / 1000 : ℝ) * R ≤ dist (r p₀) (r y)}
          let K_out : Set M :=
            (sub24BodyNeckObsWithoutCarrier Qv a.1 ∪ (boxSpec a.1).B_box_ann ∪
              ⋃ m : {m : Qv.Q.S.κ // m ≠ a.1}, (boxSpec m.1).B_box) ∪
            (⋃ x ∈ S_ext, s24cPunctureClosedBall S1 x.1 x.2) ∪
            (⋃ x ∈ s, s24cPunctureClosedBall S1 x.1 x.2) ∪
            K_rem_far
          have hKout_cl : IsClosed K_out :=
            ((((sub24_bodyNeckObsWithoutCarrier_isClosed Qv hLift hFull.cornerChart_lf a.1).union
                (boxSpec a.1).B_box_ann_isClosed).union (hForBox_cl a.1)).union
              (S_ext.finite_toSet.isClosed_biUnion fun x _ => hBall_cl x)).union
              (s.finite_toSet.isClosed_biUnion fun x _ => hBall_cl x) |>.union
              (((S_bdy \ insert a s).finite_toSet.isClosed_biUnion fun x _ => hBall_cl x).inter
                (isClosed_le continuous_const (continuous_const.dist P.continuous_r)))
          have hf_avoid_out : Disjoint (f '' parabLens2D) K_out := by
            rw [Set.disjoint_left]; rintro y hy (((((hObs | hAnn) | hForB) | hExt) | hS) | hF)
            · exact Set.disjoint_left.mp hf_d hy
                (Or.inl (Or.inl (Or.inl (sub24_p03_bodyNeckWithout_subset Qv a.1 hObs))))
            · rcases hAnn with ⟨z, hz, rfl⟩
              exact Set.disjoint_left.mp hf_d hy
                (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨a.1, z, hz.1, rfl⟩))))
            · rcases Set.mem_iUnion.mp hForB with ⟨m, hm⟩
              exact Set.disjoint_left.mp hf_d hy
                (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m.1, hm⟩))))
            · exact Set.disjoint_left.mp hf_d hy (Or.inl (Or.inr hExt))
            · exact Set.disjoint_left.mp hf_d hy (Or.inr hS)
            · rcases Set.mem_iUnion₂.mp hF.1 with ⟨x, hx, hyx⟩
              have hxsd := Finset.mem_sdiff.mp hx
              have hlt := hf_far x
                (Finset.mem_sdiff.mpr ⟨hxsd.1, fun h => hxsd.2 (Finset.mem_insert_of_mem h)⟩) y ⟨hy, hyx⟩
              have hge : (288 / 1000 : ℝ) * R ≤ dist (r p₀) (r y) := hF.2
              linarith
          have hf_avoid_car : Disjoint (f '' parabLens2D)
              ((Qv.Q.cornerChart a.1).chart.scaledEmbed '' {z : Euc4 | cliffRhoSq z ≤ cliffR0 ^ 2}) := by
            rw [← sub24_swarmClosedTorusCarrier_eq_cliffRhoSq_le Qv hLift a.1]
            exact hf_d.mono_right (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨a.1, h⟩))))))
          have hSout_avoid_out : Disjoint
              ((Qv.Q.cornerChart a.1).chart.scaledEmbed '' sub24CliffordSectorBoxOut ε_r a_s b_s c_s d_s D_dir) K_out := by
            rw [Set.disjoint_left]; rintro y hy (((((hObs | hAnn) | hForB) | hExt) | hS) | hF)
            · exact Set.disjoint_left.mp hSout_stat hy (Or.inl (Or.inl hObs))
            · exact Set.disjoint_left.mp hSout_stat hy (Or.inl (Or.inr hAnn))
            · rcases Set.mem_iUnion.mp hForB with ⟨m, hm⟩
              exact Set.disjoint_left.mp (hFull.cornerChart_imgBall_pairwise_disjoint m.2.symm)
                (hSout_img hy) ((boxSpec m.1).B_box_sub_imgBall hm)
            · rcases Set.mem_iUnion₂.mp hExt with ⟨x, hx, hyx⟩
              have hne : x ≠ a := fun h => ha_notExt (h ▸ hx)
              have hxNotInt : ¬ (s24cPunctureClosedBall S1 x.1 x.2 ⊆
                  Qv.swarmClosedTorusCarrier x.1 ∪ (boxSpec x.1).B_box) := fun hsub => by
                have hcx := hsub (hctr_in_ball x)
                have hcx_base : ctr x ∈ K_base := by
                  rcases hcx with hc | hb
                  · exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨x.1, hc⟩)))
                  · exact Or.inr (Set.mem_iUnion.mpr ⟨x.1, hb⟩)
                exact Set.disjoint_left.mp (Finset.mem_filter.mp hx).2 (hctr_in_ball x) hcx_base
              exact Set.disjoint_left.mp
                (hSout_loc x.1 x.2 (hSloc_notPar x (Finset.mem_filter.mp hx).1) hne hxNotInt) hy hyx
            · rcases Set.mem_iUnion₂.mp hS with ⟨x, hx, hyx⟩
              have hne : x ≠ a := fun h => ha_not (h ▸ hx)
              have hxB : x ∈ S_bdy := hsB hx
              have hxS : x ∈ S_loc := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxB).1).1
              have hxNotInt : ¬ (s24cPunctureClosedBall S1 x.1 x.2 ⊆
                  Qv.swarmClosedTorusCarrier x.1 ∪ (boxSpec x.1).B_box) := fun hsub =>
                (Finset.mem_sdiff.mp hxB).2
                  (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hxB).1, hsub⟩)
              exact Set.disjoint_left.mp (hSout_loc x.1 x.2 (hSloc_notPar x hxS) hne hxNotInt) hy hyx
            · rcases Set.mem_iUnion₂.mp hF.1 with ⟨x, hx, hyx⟩
              have hxsd := Finset.mem_sdiff.mp hx
              have hne : x ≠ a := fun h => hxsd.2 (h ▸ Finset.mem_insert_self a s)
              have hxS : x ∈ S_loc := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxsd.1).1).1
              have hxNotInt : ¬ (s24cPunctureClosedBall S1 x.1 x.2 ⊆
                  Qv.swarmClosedTorusCarrier x.1 ∪ (boxSpec x.1).B_box) := fun hsub =>
                (Finset.mem_sdiff.mp hxsd.1).2
                  (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hxsd.1).1, hsub⟩)
              exact Set.disjoint_left.mp (hSout_loc x.1 x.2 (hSloc_notPar x hxS) hne hxNotInt) hy hyx
          have hSout_avoid_bdry : Disjoint
              ((Qv.Q.cornerChart a.1).chart.scaledEmbed '' sub24CliffordSectorBoxOut ε_r a_s b_s c_s d_s D_dir)
              (f '' parabLensBdry2D) :=
            hSout_stat.mono_right fun _ ⟨p, hp, hEq⟩ => by
              rw [hf_b p hp, ← hf₀_bdry p hp] at hEq
              exact Or.inr (hf₀_bdry_Z ⟨p, hp, hEq⟩)
          obtain ⟨f', hf'_c, hf'_b, hf'_d, hf'_u⟩ :=
            sub24_cliffRadPush_clear_sectorBox_one (Qv.Q.cornerChart a.1).chart
              (Qv.Q.cornerChart a.1).scale_four hε0 hε16 hD_cl hKout_cl hU30_open
              hf_c hf_avoid_out hf_avoid_car hf_u hSout_avoid_out hSout_avoid_bdry
              (hSout_img.trans hImg_U30)
          refine ⟨f', hf'_c, fun p hp => (hf'_b p hp).trans (hf_b p hp), ?_, ?_, hf'_u⟩
          · rw [Set.disjoint_left]; rintro y hy (((hObs | hBall) | hExt) | hD)
            · rcases sub24_extra05_bodyAndNeckSlabObs_subset_split Qv hLift a.1 hObs with hNo | hCar
              · exact Set.disjoint_left.mp hf'_d hy
                  (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hNo)))))))
              · rw [sub24_swarmClosedTorusCarrier_eq_cliffRhoSq_le Qv hLift a.1] at hCar
                exact Set.disjoint_left.mp hf'_d hy (Or.inl (Or.inr hCar))
            · rcases Set.mem_iUnion.mp hBall with ⟨m, hm⟩
              by_cases hma : m = a.1
              · rcases (boxSpec a.1).B_box_sub_ann_union_carrier hLift (hma ▸ hm) with hAnn | hCar
                · exact Set.disjoint_left.mp hf'_d hy
                    (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hAnn)))))))
                · rw [sub24_swarmClosedTorusCarrier_eq_cliffRhoSq_le Qv hLift a.1] at hCar
                  exact Set.disjoint_left.mp hf'_d hy (Or.inl (Or.inr hCar))
              · exact Set.disjoint_left.mp hf'_d hy
                  (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨m, hma⟩, hm⟩)))))))
            · exact Set.disjoint_left.mp hf'_d hy (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hExt)))))
            · rcases Set.mem_iUnion₂.mp hD with ⟨x, hx, hyx⟩
              rcases Finset.mem_insert.mp hx with rfl | hxs
              · exact Set.disjoint_left.mp hf'_d hy (Or.inr (hball_sub hyx))
              · exact Set.disjoint_left.mp hf'_d hy (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨x, hxs, hyx⟩)))))
          · intro x hx y ⟨hyf, hyx⟩
            by_contra hge; push Not at hge
            exact Set.disjoint_left.mp hf'_d hyf
              (Or.inl (Or.inl (Or.inr ⟨Set.mem_iUnion₂.mpr ⟨x, hx, hyx⟩, hge⟩)))
  obtain ⟨f₁, hf₁_c, hf₁_b, hf₁_d, _, hf₁_u⟩ := hInd_bdy S_bdy (Finset.Subset.refl _)
  refine ⟨f₁, hf₁_c, hf₁_b, ?_, fun p hp => hf₁_u ⟨p, hp, rfl⟩⟩
  rw [Set.disjoint_left]; rintro y hy ((hObs | hLoc) | hBox)
  · exact Set.disjoint_left.mp hf₁_d hy (Or.inl (Or.inl (Or.inl hObs)))
  · rcases Set.mem_iUnion.mp hLoc with ⟨l, hl⟩
    rcases Set.mem_iUnion.mp hl with ⟨j, hj⟩
    cases hk : S1.kind l j with
    | parallelTorus => simp [hk] at hj
    | localFill =>
      simp only [hk] at hj
      have hnotP : ¬ S1.isParTorus l j := by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]
      have hy_lt : dist (r p₀) (r y) < (3 / 10 : ℝ) * R := hf₁_u hy
      have hlL : l ∈ L_fin :=
        (s24c_finite_stage1_in_shell Qv hLift S1 p₀ (3 / 10)).mem_toFinset.mpr
          ⟨y, Or.inr (Set.mem_iUnion.mpr ⟨j, by simp [hk, hj]⟩), le_of_lt hy_lt⟩
      let x : LocIdx := ⟨l, j⟩
      have hxS : x ∈ S_loc :=
        Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨hlL, Finset.mem_univ j⟩, hnotP⟩
      by_cases hxE : x ∈ S_ext
      · exact Set.disjoint_left.mp hf₁_d hy (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨x, hxE, hj⟩)))
      · by_cases hxI : x ∈ S_int
        · have hsubI := (Finset.mem_filter.mp hxI).2
          rcases hsubI hj with hCar | hBoxL
          · exact Set.disjoint_left.mp hf₁_d hy
              (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, hCar⟩))))))
          · exact Set.disjoint_left.mp hf₁_d hy
              (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, hBoxL⟩))))
        · have hxB : x ∈ S_bdy := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hxS, hxE⟩, hxI⟩
          exact Set.disjoint_left.mp hf₁_d hy (Or.inr (Set.mem_iUnion₂.mpr ⟨x, hxB, hj⟩))
  · exact Set.disjoint_left.mp hf₁_d hy (Or.inl (Or.inl (Or.inr hBox)))

/-- **Combined Pass-0 + Pass-1 Raw Family Wrapper (`sub24_pass01_rawFamily_preserve_bodyAndBoxes`)**:
Takes `B : S24CStepBRawCollars` directly (`< (1 / 4) * R`), runs Pass 0 (`< (27 / 100) * R`) and
box-preserving radial-sector Pass 1 (`< (3 / 10) * R`), and produces `f₁ : B.Idx → Euc 2 → M`
avoiding `extra05_bodyAndNeckSlabObs Qv ∪ s24cLocalFillUnion S1 ∪ ⋃ m, (boxSpec m).B_box`! -/
theorem sub24_pass01_rawFamily_preserve_bodyAndBoxes
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hCL : V0Stage1ClosedLocalFillClear S1)
    (boxSpec : ∀ m : Qv.Q.S.κ, Sub24Pass0BoxSpec Qv outCaps.toF3S2.clean.carrierUnion m)
    (hClass : ∀ l (j : Fin (S1.C l).g), ¬ S1.isParTorus l j →
      Sub24Pass1BoxLocalClass Qv hLift S1 boxSpec l j)
    {Z_slab : Set M}
    (C0 : Sub24Stage0CleanFamily η_fill Qv hLift outCaps S1 Z_slab)
    (B : S24CStepBRawCollars η_fill Qv hLift outCaps S1 Z_slab C0) :
    ∃ f₁ : B.Idx → Euc 2 → M,
      (∀ i, ContinuousOn (f₁ i) parabLens2D) ∧
      (∀ i p, p ∈ parabLensBdry2D →
        f₁ i p = B.Φ_col i (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      (∀ i, Disjoint (f₁ i '' parabLens2D)
        (extra05_bodyAndNeckSlabObs Qv ∪ s24cLocalFillUnion S1 ∪
          ⋃ m : Qv.Q.S.κ, (boxSpec m).B_box)) ∧
      (∀ i p, p ∈ parabLens2D →
        dist (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i))) (r (f₁ i p)) <
          (3 / 10 : ℝ) * extra05_r1SlabClearRadius η_fill
            (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i)))) := by
  have hEach : ∀ i : B.Idx, ∃ f : Euc 2 → M,
      ContinuousOn f parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f p = B.Φ_col i (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      Disjoint (f '' parabLens2D)
        (extra05_bodyAndNeckSlabObs Qv ∪ s24cLocalFillUnion S1 ∪
          ⋃ m : Qv.Q.S.κ, (boxSpec m).B_box) ∧
      (∀ p ∈ parabLens2D,
        dist (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i))) (r (f p)) <
          (3 / 10 : ℝ) * extra05_r1SlabClearRadius η_fill
            (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i)))) := fun i => by
    obtain ⟨f₀, hf₀_c, hf₀_b, hf₀_d, hf₀_s⟩ :=
      sub24_pass0_clear_all_narrowBoxes Qv hLift hFull boxSpec
        (B.hf_raw_cont i) (sub24_stepB_bdry_subset_carrierUnion B i)
        (B.hf_raw_disj_bodyNeckSlab i) (B.hf_raw_shell i)
    have hth_sub : Metric.thickening (B.ρ_c i) parabLensBdry4D ⊆
        Metric.thickening (B.ρ_hi i) parabLensBdry4D :=
      Metric.thickening_mono (B.hρc_lt_hi i).le _
    have hf₀_bdry_Z : f₀ '' parabLensBdry2D ⊆ outCaps.toF3S2.clean.carrierUnion := by
      rintro _ ⟨p, hp, rfl⟩
      rw [hf₀_b p hp]
      exact sub24_stepB_bdry_subset_carrierUnion B i ⟨p, hp, rfl⟩
    exact sub24_pass1_clear_localFill_preserve_bodyAndBoxes Qv hLift hFull S1 hCL boxSpec hClass
      (B.hρc0 i) ((B.hρc_lt_hi i).trans (B.hρhi_lt i))
      ((B.hΦ_sm i).mono hth_sub) ((B.hΦ_inj i).mono hth_sub)
      (fun z hz => B.hΦ_bij i z (hth_sub hz))
      ((B.hCol_disj_stage1Obs i).mono_left (Set.image_mono hth_sub))
      (fun y hy => (B.hCol_shell i y (Set.image_mono hth_sub hy)).trans (by
        have hpos := (extra05_r1SlabClearRadius η_fill).pos
          (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i)))
        linarith))
      hf₀_c (fun p hp => (hf₀_b p hp).trans (B.hf_raw_bdry i p hp))
      hf₀_bdry_Z hf₀_d hf₀_s
  choose f hf₁ hf₂ hf₃ hf₄ using hEach
  exact ⟨f, hf₁, hf₂, hf₃, hf₄⟩

end SectorPass1

#print axioms sub24_cliffRadPush_clear_sectorBox_one
#print axioms sub24_pass0_clear_all_narrowBoxes
#print axioms sub24_pass1_clear_localFill_preserve_bodyAndBoxes
#print axioms sub24_pass01_rawFamily_preserve_bodyAndBoxes

end Poincare4DModern.Core
