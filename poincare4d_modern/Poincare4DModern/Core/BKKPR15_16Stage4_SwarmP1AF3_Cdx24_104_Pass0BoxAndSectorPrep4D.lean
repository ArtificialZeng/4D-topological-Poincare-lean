import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_06C3_Pass0AndSectorPass1_4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_32_ConvexNarrowProjection4D

/-!
# Frontier #3 `Sub2.4` Closure — Module 104: Clifford Box/Sector Shrinking & Own-Contact Characterization
(`BKKPR15_16Stage4_SwarmP1AF3_Cdx24_104_Pass0BoxAndSectorPrep4D`)

Pure pre-Stage-1 Clifford geometry lemmas (independent of `S1`) strictly over already-compiled `.olean`s:
1. `cdx24ModelQuarterSlab` (`= cdx24P2QuarterModel '' cdx24P2ConvexQuarterGuard`) and
   `cdx24_radBoxOut_subset_thickening_M`: shrinks `sub24CliffordRadBoxOut` into any thickening
   of `cdx24ModelQuarterSlab`.
2. `cdx24_sectorBoxOut_subset_thickening_seg`: shrinks `sub24CliffordSectorBoxOut` into any
   thickening of the radial quarter segment `t ↦ cdx24P2QuarterModel (t • u₀)` (`t ∈ [0, 1]`).
3. `cdx24_core_mem_ownNarrowOrNeck_iff`: characterizes Whitney core contacts with
   `(C_l.scaledEmbed '' sub24ModelNarrowClosedShellC (1 / 256)) ∪ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l`
   as `x.1 ∈ D_q.φ '' cdx24P2ConvexQuarterGuard`.
4. `cdx24_radBox_exists_openCore` & `cdx24_sectorBox_exists_openCore`: explicit open cores inside
   `C_l.scaledEmbed '' sub24CliffordRadBox` and `C_l.scaledEmbed '' sub24CliffordSectorBox`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop SwarmV5Geom
open scoped Manifold ContDiff Classical

section CliffordBoxesAndSectors

/-- Canonical unit Clifford direction `(e₀, e₀) : Euc4`. -/
def cdx24Dir0 : Euc4 := euc2ProdToEuc4 (torusBaseE0, torusBaseE0)

/-- Compact model quarter slab `M_l = cdx24P2QuarterModel '' cdx24P2ConvexQuarterGuard`. -/
def cdx24ModelQuarterSlab : Set Euc4 :=
  cdx24P2QuarterModel '' cdx24P2ConvexQuarterGuard

lemma cdx24_quarterModel_dir {u : Euc 2} (hu : ‖u‖ < 2) :
    cliffDirPair (cdx24P2QuarterModel u) = cdx24Dir0 := by
  have hu0 : |u 0| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 0).trans_lt hu
  have hu1 : |u 1| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 1).trans_lt hu
  obtain ⟨hF, hS⟩ := cdx24P2_quarterModel_norms hu
  have hFvec : euc4FstCLM (cdx24P2QuarterModel u) = (1 + (1 / 20 : ℝ) * u 0) • torusBaseE0 := by
    ext i; fin_cases i <;> simp [cdx24P2QuarterModel, euc4FstCLM, euc4ToEuc2Prod, torusBaseE0]
  have hSvec : euc4SndCLM (cdx24P2QuarterModel u) = (1 + (1 / 20 : ℝ) * u 1) • torusBaseE0 := by
    ext i; fin_cases i <;> simp [cdx24P2QuarterModel, euc4SndCLM, euc4ToEuc2Prod, torusBaseE0]
  have hpos0 : 0 < 1 + (1 / 20 : ℝ) * u 0 := by linarith [(abs_lt.mp hu0).1]
  have hpos1 : 0 < 1 + (1 / 20 : ℝ) * u 1 := by linarith [(abs_lt.mp hu1).1]
  unfold cliffDirPair cdx24Dir0
  rw [hF, hS, hFvec, hSvec, smul_smul, smul_smul, inv_mul_cancel₀ hpos0.ne',
    inv_mul_cancel₀ hpos1.ne', one_smul]

lemma cdx24_quarterModel_cliffRhoSq {u : Euc 2} (hu : ‖u‖ < 2) :
    cliffRhoSq (cdx24P2QuarterModel u) = (1 / 400 : ℝ) * ‖u‖ ^ 2 := by
  obtain ⟨hF, hS⟩ := cdx24P2_quarterModel_norms hu
  unfold cliffRhoSq; rw [hF, hS, euc2_norm_sq_expand]; ring

lemma cdx24_quarterModel_continuous : Continuous cdx24P2QuarterModel := by
  unfold cdx24P2QuarterModel
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact continuous_const.add (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous)
  · exact continuous_const
  · exact continuous_const.add (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
  · exact continuous_const

lemma isCompact_cdx24ModelQuarterSlab : IsCompact cdx24ModelQuarterSlab :=
  cdx24P2_convexQuarterGuard_compact.image cdx24_quarterModel_continuous

lemma cdx24ModelQuarterSlab_subset_narrowShell :
    cdx24ModelQuarterSlab ⊆ sub24ModelNarrowClosedShellC (1 / 256) := by
  rintro _ ⟨u, hu, rfl⟩
  have hu2 : ‖u‖ < 2 := by nlinarith [hu.1, norm_nonneg u]
  obtain ⟨hF, hS⟩ := cdx24P2_quarterModel_norms hu2
  have hrho : cliffRhoSq (cdx24P2QuarterModel u) ≤ cliffR0 ^ 2 := by
    rw [cdx24_quarterModel_cliffRhoSq hu2, cliffR0_sq]; nlinarith [hu.1]
  refine ⟨⟨hrho, ?_, ?_⟩, ?_⟩
  · rw [hF, hS]; linarith [hu.2.1]
  · rw [hF]
    by_cases hu0 : 0 ≤ u 0
    · linarith
    · have h2 : 2 * u 0 ^ 2 ≤ 25 / 128 := by
        have := euc2_norm_sq_expand u; nlinarith [hu.1, hu.2.1]
      nlinarith
  · rw [hF, hS]; linarith [hu.2.2]

private lemma cdx24_euc4_dist_from_polar {z z' : Euc4}
    (hz1 : 0 < ‖euc4FstCLM z‖) (hz2 : 0 < ‖euc4SndCLM z‖)
    (hz'1 : 0 < ‖euc4FstCLM z'‖) (hz'2 : 0 < ‖euc4SndCLM z'‖)
    (hdir' : cliffDirPair z' = cdx24Dir0) :
    ‖z - z'‖ ≤ ‖euc4FstCLM z‖ * ‖cliffDirPair z - cdx24Dir0‖ +
      |‖euc4FstCLM z‖ - ‖euc4FstCLM z'‖| +
      ‖euc4SndCLM z‖ * ‖cliffDirPair z - cdx24Dir0‖ +
      |‖euc4SndCLM z‖ - ‖euc4SndCLM z'‖| := by
  have he1 : euc4FstCLM (cliffDirPair z) = ‖euc4FstCLM z‖⁻¹ • euc4FstCLM z := by
    simp [cliffDirPair, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
  have he2 : euc4SndCLM (cliffDirPair z) = ‖euc4SndCLM z‖⁻¹ • euc4SndCLM z := by
    simp [cliffDirPair, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
  have he1' : euc4FstCLM (cliffDirPair z') = torusBaseE0 := by
    rw [hdir']; simp [cdx24Dir0, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
  have he2' : euc4SndCLM (cliffDirPair z') = torusBaseE0 := by
    rw [hdir']; simp [cdx24Dir0, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hf_eq : euc4FstCLM z = ‖euc4FstCLM z‖ • euc4FstCLM (cliffDirPair z) := by
    rw [he1, smul_smul, mul_inv_cancel₀ hz1.ne', one_smul]
  have hs_eq : euc4SndCLM z = ‖euc4SndCLM z‖ • euc4SndCLM (cliffDirPair z) := by
    rw [he2, smul_smul, mul_inv_cancel₀ hz2.ne', one_smul]
  have hf'_eq : euc4FstCLM z' = ‖euc4FstCLM z'‖ • torusBaseE0 := by
    have h0 : euc4FstCLM (cliffDirPair z') = ‖euc4FstCLM z'‖⁻¹ • euc4FstCLM z' := by
      simp [cliffDirPair, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [← he1', h0, smul_smul, mul_inv_cancel₀ hz'1.ne', one_smul]
  have hs'_eq : euc4SndCLM z' = ‖euc4SndCLM z'‖ • torusBaseE0 := by
    have h0 : euc4SndCLM (cliffDirPair z') = ‖euc4SndCLM z'‖⁻¹ • euc4SndCLM z' := by
      simp [cliffDirPair, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [← he2', h0, smul_smul, mul_inv_cancel₀ hz'2.ne', one_smul]
  have hd_f : ‖euc4FstCLM (cliffDirPair z) - torusBaseE0‖ ≤ ‖cliffDirPair z - cdx24Dir0‖ := by
    have h1 : euc4FstCLM (cliffDirPair z) - torusBaseE0 = euc4FstCLM (cliffDirPair z - cdx24Dir0) := by
      rw [map_sub]; simp [cdx24Dir0, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [h1]
    nlinarith only [v0_euc4_norm_sq_split (cliffDirPair z - cdx24Dir0),
      sq_nonneg ‖euc4SndCLM (cliffDirPair z - cdx24Dir0)‖,
      norm_nonneg (euc4FstCLM (cliffDirPair z - cdx24Dir0)), norm_nonneg (cliffDirPair z - cdx24Dir0)]
  have hd_s : ‖euc4SndCLM (cliffDirPair z) - torusBaseE0‖ ≤ ‖cliffDirPair z - cdx24Dir0‖ := by
    have h1 : euc4SndCLM (cliffDirPair z) - torusBaseE0 = euc4SndCLM (cliffDirPair z - cdx24Dir0) := by
      rw [map_sub]; simp [cdx24Dir0, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [h1]
    nlinarith only [v0_euc4_norm_sq_split (cliffDirPair z - cdx24Dir0),
      sq_nonneg ‖euc4FstCLM (cliffDirPair z - cdx24Dir0)‖,
      norm_nonneg (euc4SndCLM (cliffDirPair z - cdx24Dir0)), norm_nonneg (cliffDirPair z - cdx24Dir0)]
  have hF_bd : ‖euc4FstCLM z - euc4FstCLM z'‖ ≤
      ‖euc4FstCLM z‖ * ‖cliffDirPair z - cdx24Dir0‖ + |‖euc4FstCLM z‖ - ‖euc4FstCLM z'‖| := by
    have hsp : euc4FstCLM z - euc4FstCLM z' =
        ‖euc4FstCLM z‖ • (euc4FstCLM (cliffDirPair z) - torusBaseE0) +
        (‖euc4FstCLM z‖ - ‖euc4FstCLM z'‖) • torusBaseE0 := by
      conv_lhs => rw [hf_eq, hf'_eq]
      module
    rw [hsp]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hz1.le, Real.norm_eq_abs, norm_torusBaseE0, mul_one]
    linarith only [mul_le_mul_of_nonneg_left hd_f hz1.le]
  have hS_bd : ‖euc4SndCLM z - euc4SndCLM z'‖ ≤
      ‖euc4SndCLM z‖ * ‖cliffDirPair z - cdx24Dir0‖ + |‖euc4SndCLM z‖ - ‖euc4SndCLM z'‖| := by
    have hsp : euc4SndCLM z - euc4SndCLM z' =
        ‖euc4SndCLM z‖ • (euc4SndCLM (cliffDirPair z) - torusBaseE0) +
        (‖euc4SndCLM z‖ - ‖euc4SndCLM z'‖) • torusBaseE0 := by
      conv_lhs => rw [hs_eq, hs'_eq]
      module
    rw [hsp]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hz2.le, Real.norm_eq_abs, norm_torusBaseE0, mul_one]
    linarith only [mul_le_mul_of_nonneg_left hd_s hz2.le]
  have hnorm_sum : ‖z - z'‖ ≤ ‖euc4FstCLM z - euc4FstCLM z'‖ + ‖euc4SndCLM z - euc4SndCLM z'‖ := by
    have hsq := v0_euc4_norm_sq_split (z - z')
    rw [map_sub, map_sub] at hsq
    nlinarith only [hsq, norm_nonneg (z - z'), norm_nonneg (euc4FstCLM z - euc4FstCLM z'),
      norm_nonneg (euc4SndCLM z - euc4SndCLM z')]
  linarith only [hF_bd, hS_bd, hnorm_sum]

set_option maxHeartbeats 800000 in
/-- Shrinks `sub24CliffordRadBoxOut` into any `η_m`-thickening of `cdx24ModelQuarterSlab`. -/
theorem cdx24_radBoxOut_subset_thickening_M {η_m : ℝ} (hηm : 0 < η_m) :
    ∃ (ε_r η_y η_dir : ℝ),
      0 < ε_r ∧ cliffR0 + 2 * ε_r ≤ 1 / 16 ∧ 0 < η_y ∧ 0 < η_dir ∧
      sub24CliffordRadBoxOut ε_r (-η_y) (1 / 256 + η_y) (Metric.closedBall cdx24Dir0 η_dir) ⊆
        Metric.thickening η_m cdx24ModelQuarterSlab := by
  let δ : ℝ := min (η_m / 16) (1 / 256)
  have hδ0 : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ256 : δ ≤ 1 / 256 := min_le_right _ _
  have h16 : 0 < (1 / 16 : ℝ) - cliffR0 := by linarith [cliffR0_lt_16]
  have hc0 := cliffR0_pos
  let ε_r : ℝ := min (min (cliffR0 / 4) (δ / 4)) (min (cliffR0 * δ / 4) (((1 / 16 : ℝ) - cliffR0) / 4))
  have hε0 : 0 < ε_r := lt_min (lt_min (by positivity) (by positivity))
    (lt_min (by positivity) (by positivity))
  have hε_cliff : ε_r ≤ cliffR0 / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hε_δ : ε_r ≤ δ / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hε_cδ : ε_r ≤ cliffR0 * δ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_16 : cliffR0 + 2 * ε_r ≤ 1 / 16 := by
    have : ε_r ≤ ((1 / 16 : ℝ) - cliffR0) / 4 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  let η_y : ℝ := δ / 4
  let η_dir : ℝ := δ
  refine ⟨ε_r, η_y, η_dir, hε0, hε_16, by positivity, hδ0, fun z hz => ?_⟩
  let lam : ℝ := (cliffR0 + 2 * ε_r) / cliffR0
  have hlam_ge1 : 1 ≤ lam := (one_le_div cliffR0_pos).mpr (by linarith)
  have hlam_le32 : lam ≤ 3 / 2 := by
    dsimp only [lam]; rw [div_le_iff₀ cliffR0_pos]; linarith
  have hrmax_le : lam * (cliffR0 + ε_r) ≤ cliffR0 + δ := by
    have hmul : lam * (cliffR0 + ε_r) = cliffR0 + 3 * ε_r + 2 * ε_r ^ 2 / cliffR0 := by
      dsimp only [lam]; field_simp [cliffR0_pos.ne']; ring
    have hsq : 2 * ε_r ^ 2 / cliffR0 ≤ ε_r := by
      rw [div_le_iff₀ cliffR0_pos]; nlinarith
    linarith
  have hrho_le : cliffRhoSq z ≤ (cliffR0 + δ) ^ 2 :=
    hz.1.trans (pow_le_pow_left₀ (by positivity) hrmax_le 2)
  have hrho_sqrt : Real.sqrt (cliffRhoSq z) ≤ cliffR0 + δ := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ cliffR0 + δ)]
    exact Real.sqrt_le_sqrt hrho_le
  obtain ⟨hb1, hb2⟩ := sub24_cliffRhoSq_coord_bounds (by positivity) hrho_le
  have hr1_pos : 0 < ‖euc4FstCLM z‖ := by linarith [(abs_le.mp hb1).1, cliffR0_lt_16, hδ256]
  have hr2_pos : 0 < ‖euc4SndCLM z‖ := by linarith [(abs_le.mp hb2).1, cliffR0_lt_16, hδ256]
  have hr1_le2 : ‖euc4FstCLM z‖ ≤ 2 := by linarith [(abs_le.mp hb1).2, cliffR0_lt_16, hδ256]
  have hr2_le2 : ‖euc4SndCLM z‖ ≤ 2 := by linarith [(abs_le.mp hb2).2, cliffR0_lt_16, hδ256]
  let x₁ : ℝ := ‖euc4FstCLM z‖ - 1
  let x₂ : ℝ := ‖euc4SndCLM z‖ - 1
  have hdiff_lo : -δ ≤ x₁ - x₂ := by
    have h1 : lam * (-η_y) ≤ ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖ := hz.2.1
    have h2 : -δ ≤ lam * (-η_y) := by dsimp only [η_y]; nlinarith
    dsimp only [x₁, x₂]; linarith
  have hdiff_hi : x₁ - x₂ ≤ 1 / 256 + δ := by
    have h1 : ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖ ≤ lam * (1 / 256 + η_y) := hz.2.2.1
    have h2 : lam * (1 / 256 + η_y) = 1 / 256 + (2 * ε_r / cliffR0) * (1 / 256) + lam * η_y := by
      dsimp only [lam]; field_simp [cliffR0_pos.ne']
    have h3 : 2 * ε_r / cliffR0 ≤ δ / 2 := by rw [div_le_iff₀ cliffR0_pos]; linarith
    have h4 : lam * η_y ≤ δ / 2 := by dsimp only [η_y]; nlinarith
    dsimp only [x₁, x₂]; linarith
  let d : ℝ := x₁ - x₂
  let d' : ℝ := max 0 (min (1 / 256 : ℝ) d)
  have hd'_lo : 0 ≤ d' := le_max_left _ _
  have hd'_hi : d' ≤ 1 / 256 := max_le (by norm_num) (min_le_left _ _)
  have hdd' : |d' - d| ≤ δ := by
    rw [abs_le]; dsimp only [d']
    constructor
    · by_cases h1 : d ≤ 1 / 256
      · rw [min_eq_right h1]
        by_cases h2 : 0 ≤ d
        · rw [max_eq_right h2]; linarith
        · rw [max_eq_left (le_of_not_ge h2)]; linarith
      · rw [min_eq_left (le_of_not_ge h1), max_eq_right (by norm_num)]; linarith
    · by_cases h1 : d ≤ 1 / 256
      · rw [min_eq_right h1]
        by_cases h2 : 0 ≤ d
        · rw [max_eq_right h2]; linarith
        · rw [max_eq_left (le_of_not_ge h2)]; linarith
      · rw [min_eq_left (le_of_not_ge h1), max_eq_right (by norm_num)]; linarith
  let y₁ : ℝ := ((x₁ + x₂) + d') / 2
  let y₂ : ℝ := ((x₁ + x₂) - d') / 2
  have hyx1 : |y₁ - x₁| ≤ δ / 2 := by
    have : y₁ - x₁ = (d' - d) / 2 := by dsimp only [y₁, d]; ring
    rw [this, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  have hyx2 : |y₂ - x₂| ≤ δ / 2 := by
    have : y₂ - x₂ = -(d' - d) / 2 := by dsimp only [y₂, d]; ring
    rw [this, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  let ρ' : ℝ := Real.sqrt (y₁ ^ 2 + y₂ ^ 2)
  have hρ'_le : ρ' ≤ cliffR0 + 2 * δ := by
    have hsq_tri : (Real.sqrt (y₁ ^ 2 + y₂ ^ 2)) ^ 2 ≤ (Real.sqrt (cliffRhoSq z) + δ) ^ 2 := by
      rw [Real.sq_sqrt (by positivity), add_sq, Real.sq_sqrt (cliffRhoSq_nonneg z)]
      have hcr : cliffRhoSq z = x₁ ^ 2 + x₂ ^ 2 := rfl
      rw [hcr]
      have hdiff_sq : (y₁ - x₁) ^ 2 + (y₂ - x₂) ^ 2 ≤ δ ^ 2 := by
        have ha : (y₁ - x₁) ^ 2 ≤ (δ / 2) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hyx1 2
        have hb : (y₂ - x₂) ^ 2 ≤ (δ / 2) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hyx2 2
        nlinarith
      have hcs : (y₁ - x₁) * x₁ + (y₂ - x₂) * x₂ ≤ δ * Real.sqrt (x₁ ^ 2 + x₂ ^ 2) := by
        have h1 : ((y₁ - x₁) * x₁ + (y₂ - x₂) * x₂) ^ 2 ≤
            ((y₁ - x₁) ^ 2 + (y₂ - x₂) ^ 2) * (x₁ ^ 2 + x₂ ^ 2) := by
          nlinarith [sq_nonneg ((y₁ - x₁) * x₂ - (y₂ - x₂) * x₁)]
        have h3 : ((y₁ - x₁) * x₁ + (y₂ - x₂) * x₂) ^ 2 ≤ (δ * Real.sqrt (x₁ ^ 2 + x₂ ^ 2)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          exact h1.trans (mul_le_mul_of_nonneg_right hdiff_sq (by positivity))
        nlinarith only [h3, mul_nonneg hδ0.le (Real.sqrt_nonneg (x₁ ^ 2 + x₂ ^ 2))]
      have hid : y₁ ^ 2 + y₂ ^ 2 = (x₁ ^ 2 + x₂ ^ 2) + 2 * ((y₁ - x₁) * x₁ + (y₂ - x₂) * x₂) +
          ((y₁ - x₁) ^ 2 + (y₂ - x₂) ^ 2) := by ring
      linarith only [hid, hdiff_sq, hcs]
    have hle1 : ρ' ≤ Real.sqrt (cliffRhoSq z) + δ := by
      dsimp only [ρ']
      nlinarith only [hsq_tri, Real.sqrt_nonneg (y₁ ^ 2 + y₂ ^ 2), Real.sqrt_nonneg (cliffRhoSq z), hδ0]
    linarith only [hle1, hrho_sqrt]
  let t : ℝ := if ρ' ≤ cliffR0 then 1 else cliffR0 / ρ'
  have ht0 : 0 < t := by
    dsimp only [t]; split_ifs with hle
    · exact zero_lt_one
    · exact div_pos cliffR0_pos (cliffR0_pos.trans (lt_of_not_ge hle))
  have ht1 : t ≤ 1 := by
    dsimp only [t]; split_ifs with hle
    · exact le_rfl
    · exact (div_le_one (cliffR0_pos.trans (lt_of_not_ge hle))).mpr (le_of_not_ge hle)
  let w₁ : ℝ := t * y₁
  let w₂ : ℝ := t * y₂
  have hw_sq : w₁ ^ 2 + w₂ ^ 2 ≤ cliffR0 ^ 2 := by
    have hEq : w₁ ^ 2 + w₂ ^ 2 = t ^ 2 * ρ' ^ 2 := by
      dsimp only [w₁, w₂, ρ']; rw [Real.sq_sqrt (by positivity)]; ring
    rw [hEq]; dsimp only [t]; split_ifs with hle
    · rw [one_pow, one_mul]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
    · have hρ'pos : 0 < ρ' := cliffR0_pos.trans (lt_of_not_ge hle)
      rw [div_pow, div_mul_cancel₀ _ (sq_pos_of_pos hρ'pos).ne']
  have hwy_bd : (1 - t) * ρ' ≤ 2 * δ := by
    dsimp only [t]; split_ifs with hle
    · simp; positivity
    · have hρ'pos : 0 < ρ' := cliffR0_pos.trans (lt_of_not_ge hle)
      have hEq : (1 - cliffR0 / ρ') * ρ' = ρ' - cliffR0 := by field_simp [hρ'pos.ne']
      rw [hEq]; linarith
  have hwy1 : |w₁ - y₁| ≤ 2 * δ := by
    have hEq : w₁ - y₁ = -(1 - t) * y₁ := by dsimp only [w₁]; ring
    rw [hEq, abs_mul, abs_neg, abs_of_nonneg (by linarith)]
    have hy1_le : |y₁| ≤ ρ' := by
      dsimp only [ρ']
      have : |y₁| ^ 2 ≤ (Real.sqrt (y₁ ^ 2 + y₂ ^ 2)) ^ 2 := by
        rw [sq_abs, Real.sq_sqrt (by positivity)]; nlinarith [sq_nonneg y₂]
      nlinarith [abs_nonneg y₁, Real.sqrt_nonneg (y₁ ^ 2 + y₂ ^ 2)]
    exact (mul_le_mul_of_nonneg_left hy1_le (by linarith)).trans hwy_bd
  have hwy2 : |w₂ - y₂| ≤ 2 * δ := by
    have hEq : w₂ - y₂ = -(1 - t) * y₂ := by dsimp only [w₂]; ring
    rw [hEq, abs_mul, abs_neg, abs_of_nonneg (by linarith)]
    have hy2_le : |y₂| ≤ ρ' := by
      dsimp only [ρ']
      have : |y₂| ^ 2 ≤ (Real.sqrt (y₁ ^ 2 + y₂ ^ 2)) ^ 2 := by
        rw [sq_abs, Real.sq_sqrt (by positivity)]; nlinarith [sq_nonneg y₁]
      nlinarith [abs_nonneg y₂, Real.sqrt_nonneg (y₁ ^ 2 + y₂ ^ 2)]
    exact (mul_le_mul_of_nonneg_left hy2_le (by linarith)).trans hwy_bd
  let u' : Euc 2 := WithLp.toLp 2 ![20 * w₁, 20 * w₂]
  have hu'_mem : u' ∈ cdx24P2ConvexQuarterGuard := by
    refine ⟨?_, ?_, ?_⟩
    · rw [euc2_norm_sq_expand]
      change (20 * w₁) ^ 2 + (20 * w₂) ^ 2 ≤ 25 / 128
      rw [cliffR0_sq] at hw_sq; linarith only [hw_sq]
    · change 0 ≤ 20 * w₁ - 20 * w₂
      have : w₁ - w₂ = t * d' := by dsimp only [w₁, w₂, y₁, y₂]; ring
      linarith only [this, mul_nonneg ht0.le hd'_lo]
    · change 20 * w₁ - 20 * w₂ ≤ 5 / 64
      have : w₁ - w₂ = t * d' := by dsimp only [w₁, w₂, y₁, y₂]; ring
      linarith only [this, hd'_hi, mul_le_of_le_one_left hd'_lo ht1]
  let z' : Euc4 := cdx24P2QuarterModel u'
  have hu'_lt2 : ‖u'‖ < 2 := by nlinarith only [hu'_mem.1, norm_nonneg u']
  obtain ⟨hz'F, hz'S⟩ := cdx24P2_quarterModel_norms hu'_lt2
  have hz'1_eq : ‖euc4FstCLM z'‖ = 1 + w₁ := by
    rw [hz'F]; change 1 + (1 / 20 : ℝ) * (20 * w₁) = 1 + w₁; ring
  have hz'2_eq : ‖euc4SndCLM z'‖ = 1 + w₂ := by
    rw [hz'S]; change 1 + (1 / 20 : ℝ) * (20 * w₂) = 1 + w₂; ring
  have hz'1_pos : 0 < ‖euc4FstCLM z'‖ := by
    rw [hz'1_eq]; have : |w₁| ≤ cliffR0 := by
      have : |w₁| ^ 2 ≤ cliffR0 ^ 2 := by rw [sq_abs]; nlinarith only [hw_sq, sq_nonneg w₂]
      nlinarith only [this, abs_nonneg w₁, cliffR0_pos]
    linarith only [(abs_le.mp this).1, cliffR0_lt_16]
  have hz'2_pos : 0 < ‖euc4SndCLM z'‖ := by
    rw [hz'2_eq]; have : |w₂| ≤ cliffR0 := by
      have : |w₂| ^ 2 ≤ cliffR0 ^ 2 := by rw [sq_abs]; nlinarith only [hw_sq, sq_nonneg w₁]
      nlinarith only [this, abs_nonneg w₂, cliffR0_pos]
    linarith only [(abs_le.mp this).1, cliffR0_lt_16]
  have hdist_dir : ‖cliffDirPair z - cdx24Dir0‖ ≤ δ := by
    simpa [Metric.mem_closedBall, dist_eq_norm, η_dir] using hz.2.2.2
  have hdx1 : |‖euc4FstCLM z‖ - ‖euc4FstCLM z'‖| ≤ 5 / 2 * δ := by
    rw [hz'1_eq, show ‖euc4FstCLM z‖ - (1 + w₁) = (x₁ - y₁) + (y₁ - w₁) by dsimp only [x₁]; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_sub_comm x₁ y₁, abs_sub_comm y₁ w₁]; linarith only [hyx1, hwy1]
  have hdx2 : |‖euc4SndCLM z‖ - ‖euc4SndCLM z'‖| ≤ 5 / 2 * δ := by
    rw [hz'2_eq, show ‖euc4SndCLM z‖ - (1 + w₂) = (x₂ - y₂) + (y₂ - w₂) by dsimp only [x₂]; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_sub_comm x₂ y₂, abs_sub_comm y₂ w₂]; linarith only [hyx2, hwy2]
  have hdist_z := cdx24_euc4_dist_from_polar hr1_pos hr2_pos hz'1_pos hz'2_pos
    (cdx24_quarterModel_dir hu'_lt2)
  refine Metric.mem_thickening_iff.mpr ⟨z', ⟨u', hu'_mem, rfl⟩, ?_⟩
  rw [dist_eq_norm]
  have hδ_le_m : δ ≤ η_m / 16 := min_le_left _ _
  nlinarith only [hdist_z, hdist_dir, hdx1, hdx2, hr1_pos, hr2_pos, hr1_le2, hr2_le2,
    norm_nonneg (cliffDirPair z - cdx24Dir0), hδ_le_m, hδ0, hηm]

set_option maxHeartbeats 800000 in
/-- Shrinks `sub24CliffordSectorBoxOut` around a boundary point `z₀ = cdx24P2QuarterModel u₀`
(`‖u₀‖^2 = 25/128`) into any `η_s`-thickening of the radial quarter segment
`{cdx24P2QuarterModel (t • u₀) | t ∈ [0, 1]}`. -/
theorem cdx24_sectorBoxOut_subset_thickening_seg {u₀ : Euc 2} (hu₀ : ‖u₀‖ ^ 2 = 25 / 128)
    {η_s : ℝ} (hηs : 0 < η_s) :
    let x₁₀ : ℝ := (1 / 20 : ℝ) * u₀ 0
    let x₂₀ : ℝ := (1 / 20 : ℝ) * u₀ 1
    let a₀ : ℝ := (x₁₀ - x₂₀) / cliffR0
    let c₀ : ℝ := (x₁₀ + x₂₀) / cliffR0
    ∃ (ε_r η : ℝ),
      0 < ε_r ∧ cliffR0 + 2 * ε_r ≤ 1 / 16 ∧ 0 < η ∧
      sub24CliffordSectorBoxOut ε_r (a₀ - η) (a₀ + η) (c₀ - η) (c₀ + η)
        (Metric.closedBall cdx24Dir0 η) ⊆
      Metric.thickening η_s ((fun t : ℝ => cdx24P2QuarterModel (t • u₀)) '' Set.Icc (0 : ℝ) 1) := by
  intro x₁₀ x₂₀ a₀ c₀
  have hc0 := cliffR0_pos
  have hx_sq : x₁₀ ^ 2 + x₂₀ ^ 2 = cliffR0 ^ 2 := by
    dsimp only [x₁₀, x₂₀]; rw [cliffR0_sq]; have := euc2_norm_sq_expand u₀; linarith
  have ha0_abs : |a₀| ≤ 2 := by
    dsimp only [a₀]; rw [abs_div, abs_of_pos cliffR0_pos, div_le_iff₀ cliffR0_pos]
    have h1 : |x₁₀| ≤ cliffR0 := by
      have : |x₁₀| ^ 2 ≤ cliffR0 ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg x₂₀]
      nlinarith [abs_nonneg x₁₀, cliffR0_pos]
    have h2 : |x₂₀| ≤ cliffR0 := by
      have : |x₂₀| ^ 2 ≤ cliffR0 ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg x₁₀]
      nlinarith [abs_nonneg x₂₀, cliffR0_pos]
    linarith [abs_sub x₁₀ x₂₀]
  have hc0_abs : |c₀| ≤ 2 := by
    dsimp only [c₀]; rw [abs_div, abs_of_pos cliffR0_pos, div_le_iff₀ cliffR0_pos]
    have h1 : |x₁₀| ≤ cliffR0 := by
      have : |x₁₀| ^ 2 ≤ cliffR0 ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg x₂₀]
      nlinarith [abs_nonneg x₁₀, cliffR0_pos]
    have h2 : |x₂₀| ≤ cliffR0 := by
      have : |x₂₀| ^ 2 ≤ cliffR0 ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg x₁₀]
      nlinarith [abs_nonneg x₂₀, cliffR0_pos]
    linarith [abs_add_le x₁₀ x₂₀]
  let δ : ℝ := min (η_s / 16) (1 / 256)
  have hδ0 : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ256 : δ ≤ 1 / 256 := min_le_right _ _
  have h16 : 0 < (1 / 16 : ℝ) - cliffR0 := by linarith [cliffR0_lt_16]
  let ε_r : ℝ := min (min (cliffR0 / 4) (δ / 4)) (((1 / 16 : ℝ) - cliffR0) / 4)
  have hε0 : 0 < ε_r := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hε_cliff : ε_r ≤ cliffR0 / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hε_δ : ε_r ≤ δ / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hε_16 : cliffR0 + 2 * ε_r ≤ 1 / 16 := by
    have : ε_r ≤ ((1 / 16 : ℝ) - cliffR0) / 4 := min_le_right _ _
    linarith
  refine ⟨ε_r, δ, hε0, hε_16, hδ0, fun z hz => ?_⟩
  let lam : ℝ := (cliffR0 + 2 * ε_r) / cliffR0
  have hrmax_le : lam * (cliffR0 + ε_r) ≤ cliffR0 + δ := by
    have hmul : lam * (cliffR0 + ε_r) = cliffR0 + 3 * ε_r + 2 * ε_r ^ 2 / cliffR0 := by
      dsimp only [lam]; field_simp [cliffR0_pos.ne']; ring
    have hsq : 2 * ε_r ^ 2 / cliffR0 ≤ ε_r := by
      rw [div_le_iff₀ cliffR0_pos]; nlinarith
    linarith
  have hrho_le : cliffRhoSq z ≤ (cliffR0 + δ) ^ 2 :=
    hz.1.trans (pow_le_pow_left₀ (by positivity) hrmax_le 2)
  let ρ : ℝ := Real.sqrt (cliffRhoSq z)
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ_le : ρ ≤ cliffR0 + δ := by
    dsimp only [ρ]; rw [← Real.sqrt_sq (by positivity : 0 ≤ cliffR0 + δ)]
    exact Real.sqrt_le_sqrt hrho_le
  have hρ_le1 : ρ ≤ 1 := by linarith [cliffR0_lt_16, hδ256]
  obtain ⟨hb1, hb2⟩ := sub24_cliffRhoSq_coord_bounds (by positivity) hrho_le
  have hr1_pos : 0 < ‖euc4FstCLM z‖ := by linarith [(abs_le.mp hb1).1, cliffR0_lt_16, hδ256]
  have hr2_pos : 0 < ‖euc4SndCLM z‖ := by linarith [(abs_le.mp hb2).1, cliffR0_lt_16, hδ256]
  have hr1_le2 : ‖euc4FstCLM z‖ ≤ 2 := by linarith [(abs_le.mp hb1).2, cliffR0_lt_16, hδ256]
  have hr2_le2 : ‖euc4SndCLM z‖ ≤ 2 := by linarith [(abs_le.mp hb2).2, cliffR0_lt_16, hδ256]
  let t : ℝ := min 1 (ρ / cliffR0)
  have ht0 : 0 ≤ t := le_min zero_le_one (div_nonneg hρ0 cliffR0_pos.le)
  have ht1 : t ≤ 1 := min_le_left _ _
  have hρ_t : |ρ - t * cliffR0| ≤ δ := by
    dsimp only [t]
    by_cases hle : ρ / cliffR0 ≤ 1
    · rw [min_eq_right hle, div_mul_cancel₀ _ cliffR0_pos.ne', sub_self, abs_zero]; exact hδ0.le
    · rw [min_eq_left (le_of_not_ge hle), one_mul]
      have hgt : cliffR0 ≤ ρ := (one_le_div cliffR0_pos).mp (le_of_not_ge hle)
      rw [abs_of_nonneg (by linarith)]; linarith
  let z' : Euc4 := cdx24P2QuarterModel (t • u₀)
  have htu_lt2 : ‖t • u₀‖ < 2 := by
    rw [norm_smul, Real.norm_of_nonneg ht0]
    have hu0_lt1 : ‖u₀‖ < 1 := by nlinarith [hu₀, norm_nonneg u₀]
    nlinarith [norm_nonneg u₀]
  obtain ⟨hz'F, hz'S⟩ := cdx24P2_quarterModel_norms htu_lt2
  have hz'1_eq : ‖euc4FstCLM z'‖ = 1 + t * x₁₀ := by
    rw [hz'F]; simp [x₁₀, PiLp.smul_apply, smul_eq_mul]; ring
  have hz'2_eq : ‖euc4SndCLM z'‖ = 1 + t * x₂₀ := by
    rw [hz'S]; simp [x₂₀, PiLp.smul_apply, smul_eq_mul]; ring
  have hz'1_pos : 0 < ‖euc4FstCLM z'‖ := by
    rw [hz'1_eq]
    have : |x₁₀| ≤ cliffR0 := by
      have : |x₁₀| ^ 2 ≤ cliffR0 ^ 2 := by rw [sq_abs]; nlinarith only [hx_sq, sq_nonneg x₂₀]
      nlinarith only [this, abs_nonneg x₁₀, cliffR0_pos]
    have h1 := (abs_le.mp this).1
    nlinarith only [ht0, ht1, h1, cliffR0_lt_16, cliffR0_pos]
  have hz'2_pos : 0 < ‖euc4SndCLM z'‖ := by
    rw [hz'2_eq]
    have : |x₂₀| ≤ cliffR0 := by
      have : |x₂₀| ^ 2 ≤ cliffR0 ^ 2 := by rw [sq_abs]; nlinarith only [hx_sq, sq_nonneg x₁₀]
      nlinarith only [this, abs_nonneg x₂₀, cliffR0_pos]
    have h1 := (abs_le.mp this).1
    nlinarith only [ht0, ht1, h1, cliffR0_lt_16, cliffR0_pos]
  let x₁ : ℝ := ‖euc4FstCLM z‖ - 1
  let x₂ : ℝ := ‖euc4SndCLM z‖ - 1
  have hda : |(x₁ - x₂) - a₀ * (t * cliffR0)| ≤ 3 * δ := by
    have h1 : |(x₁ - x₂) - a₀ * ρ| ≤ δ * ρ := by
      rw [abs_le]; dsimp only [x₁, x₂, ρ]
      constructor <;> linarith [hz.2.1, hz.2.2.1]
    have h2 : |a₀ * (ρ - t * cliffR0)| ≤ 2 * δ := by
      rw [abs_mul]; exact (mul_le_mul ha0_abs hρ_t (abs_nonneg _) (by norm_num)).trans (by linarith)
    have hsp : (x₁ - x₂) - a₀ * (t * cliffR0) = ((x₁ - x₂) - a₀ * ρ) + a₀ * (ρ - t * cliffR0) := by ring
    rw [hsp]; refine (abs_add_le _ _).trans ?_; nlinarith
  have hdc : |(x₁ + x₂) - c₀ * (t * cliffR0)| ≤ 3 * δ := by
    have h1 : |(x₁ + x₂) - c₀ * ρ| ≤ δ * ρ := by
      rw [abs_le]; dsimp only [x₁, x₂, ρ]
      constructor <;> linarith [hz.2.2.2.1, hz.2.2.2.2.1]
    have h2 : |c₀ * (ρ - t * cliffR0)| ≤ 2 * δ := by
      rw [abs_mul]; exact (mul_le_mul hc0_abs hρ_t (abs_nonneg _) (by norm_num)).trans (by linarith)
    have hsp : (x₁ + x₂) - c₀ * (t * cliffR0) = ((x₁ + x₂) - c₀ * ρ) + c₀ * (ρ - t * cliffR0) := by ring
    rw [hsp]; refine (abs_add_le _ _).trans ?_; nlinarith
  have ha0_mul : a₀ * (t * cliffR0) = t * x₁₀ - t * x₂₀ := by
    dsimp only [a₀]; field_simp [cliffR0_pos.ne']
  have hc0_mul : c₀ * (t * cliffR0) = t * x₁₀ + t * x₂₀ := by
    dsimp only [c₀]; field_simp [cliffR0_pos.ne']
  rw [ha0_mul] at hda; rw [hc0_mul] at hdc
  have hdx1 : |‖euc4FstCLM z‖ - ‖euc4FstCLM z'‖| ≤ 3 * δ := by
    rw [hz'1_eq, show ‖euc4FstCLM z‖ - (1 + t * x₁₀) =
        (((x₁ + x₂) - (t * x₁₀ + t * x₂₀)) + ((x₁ - x₂) - (t * x₁₀ - t * x₂₀))) / 2 by
      dsimp only [x₁, x₂]; ring]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_add_le ((x₁ + x₂) - (t * x₁₀ + t * x₂₀)) ((x₁ - x₂) - (t * x₁₀ - t * x₂₀))]
  have hdx2 : |‖euc4SndCLM z‖ - ‖euc4SndCLM z'‖| ≤ 3 * δ := by
    rw [hz'2_eq, show ‖euc4SndCLM z‖ - (1 + t * x₂₀) =
        (((x₁ + x₂) - (t * x₁₀ + t * x₂₀)) - ((x₁ - x₂) - (t * x₁₀ - t * x₂₀))) / 2 by
      dsimp only [x₁, x₂]; ring]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_sub ((x₁ + x₂) - (t * x₁₀ + t * x₂₀)) ((x₁ - x₂) - (t * x₁₀ - t * x₂₀))]
  have hdist_dir : ‖cliffDirPair z - cdx24Dir0‖ ≤ δ := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hz.2.2.2.2.2
  have hdist_z := cdx24_euc4_dist_from_polar hr1_pos hr2_pos hz'1_pos hz'2_pos
    (cdx24_quarterModel_dir htu_lt2)
  refine Metric.mem_thickening_iff.mpr ⟨z', ⟨t, ⟨ht0, ht1⟩, rfl⟩, ?_⟩
  rw [dist_eq_norm]
  have hδ_le : δ ≤ η_s / 16 := min_le_left _ _
  nlinarith only [hdist_z, hdist_dir, hdx1, hdx2, hr1_pos, hr2_pos, hr1_le2, hr2_le2,
    norm_nonneg (cliffDirPair z - cdx24Dir0), hδ_le, hδ0, hηs]

section ManifoldContacts

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Exact characterization of Whitney core contacts with own `narrowClosedShellC (1 / 256)` or
`exactNeckAndSlab`: occurs iff `x.1 ∈ D_q.φ '' cdx24P2ConvexQuarterGuard`. -/
theorem cdx24_core_mem_ownNarrowOrNeck_iff
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (l : Qv.Q.S.κ) (D_q : EmbeddedDisc2D)
    (hCover : ∀ x : ClosedD2, (Qv.Q.S.whitney l).core x ∈ Qv.swarmClosedTorusCarrier l →
      x.1 ∈ D_q.openImg)
    (hChart : ∀ u ∈ Metric.ball (0 : Euc 2) 2,
      discCoreMap4D (Qv.Q.S.whitney l) (D_q.φ u) =
        (Qv.Q.cornerChart l).chart.scaledEmbed (cdx24P2QuarterModel u))
    (x : ClosedD2) :
    (Qv.Q.S.whitney l).core x ∈
      ((Qv.Q.cornerChart l).chart.scaledEmbed '' sub24ModelNarrowClosedShellC (1 / 256)) ∪
        SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l ↔
      x.1 ∈ D_q.φ '' cdx24P2ConvexQuarterGuard := by
  constructor
  · rintro (hNar | hNS)
    · exact cdx24P2_narrowShell_core_contact_in_convexGuard hLift l D_q hCover hChart x
        (Set.mem_iUnion.mpr ⟨l, hNar⟩)
    · rcases hNS with ⟨q, hq_neck, hq_eq⟩ | ⟨z, ⟨p, hp, rfl⟩, hz_eq⟩
      · have hCar : (Qv.Q.S.whitney l).core x ∈ Qv.swarmClosedTorusCarrier l :=
          sub24_exactNeck_subset_carrier Qv hLift l ⟨q, hq_neck, hq_eq⟩
        obtain ⟨u, hu, huEq⟩ := D_q.maps_to.symm ▸ hCover x hCar
        have hc := hChart u hu
        rw [huEq, discCoreMap4D_eq_core _ x] at hc
        have hEq : cdx24P2QuarterModel u = swarmBlendNeckShifted (1 / 16) (q.1, 0) :=
          (Qv.Q.cornerChart l).chart.scaledEmbed_injOn (Qv.Q.cornerChart l).scale_four.le
            (cdx24P2_quarterModel_mem_closedBall4 (mem_ball_zero_iff.mp hu))
            (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
              (v0ModelExactNeck_fst_snd hq_neck).2.2.2.2.2))
            (hc.symm.trans hq_eq.symm)
        have hQuarter : cdx24P2QuarterModel u ∈ DiffTop.ModelWhitneyQuarter := by
          have h0 : |u 0| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 0).trans_lt (mem_ball_zero_iff.mp hu)
          have h1 : |u 1| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 1).trans_lt (mem_ball_zero_iff.mp hu)
          refine ⟨?_, ?_, ?_, ?_⟩
          · change 0 ≤ 1 + (1 / 20 : ℝ) * u 0; linarith [(abs_lt.mp h0).1]
          · rfl
          · change 0 ≤ 1 + (1 / 20 : ℝ) * u 1; linarith [(abs_lt.mp h1).1]
          · rfl
        have hq_pole : q = swarmContractionHitPole :=
          (swarmBlendNeckShifted_inter_whitneyQuarter_iff (1 / 16) hq_neck).mp (hEq.symm ▸ hQuarter)
        subst hq_pole
        rw [swarmBlendNeckShifted_hitPole (1 / 16)] at hEq
        have hu0 : u = 0 := by
          have h0 := congrArg (fun v : Euc4 => v 0) hEq
          have h2 := congrArg (fun v : Euc4 => v 2) hEq
          simp [cdx24P2QuarterModel, DiffTop.cliffordParam] at h0 h2
          ext i; fin_cases i
          · change u 0 = 0; linarith
          · change u 1 = 0; linarith
        subst hu0
        exact ⟨0, ⟨by norm_num, by norm_num, by norm_num⟩, huEq⟩
      · exfalso
        let MB0 := Qv.capSmooth l (extra05_capBIdx Qv l)
        have hcol : ∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
            MB0.disc.framing p = (Qv.Q.cornerChart l).chart.scaledEmbed (swarmModelMeridianB.framing p) :=
          fun q hq => by dsimp only [MB0]; rw [Qv.capSmooth_eq]; exact Qv.capB_matches_model_collar l q hq
        have hdisj := SwarmV5.swarm_twoRound_capB_collar_clear_collars_whitney Qv l MB0 hcol
        exact Set.disjoint_left.mp hdisj ⟨p, hp.1, (hcol p hp.1).trans hz_eq⟩
          (Or.inr (Set.mem_iUnion.mpr ⟨l, ⟨x, rfl⟩⟩))
  · rintro ⟨u, hu, huEq⟩
    have hu2 : u ∈ Metric.ball (0 : Euc 2) 2 :=
      mem_ball_zero_iff.mpr (by nlinarith [hu.1, norm_nonneg u])
    have hc := hChart u hu2
    rw [huEq, discCoreMap4D_eq_core _ x] at hc
    exact Or.inl ⟨cdx24P2QuarterModel u, cdx24ModelQuarterSlab_subset_narrowShell ⟨u, hu, rfl⟩, hc.symm⟩

/-- Open core inside `C.scaledEmbed '' sub24CliffordRadBox (cliffR0 + ε_r) (-η_y) (1/256 + η_y) (closedBall dir0 η_dir)`
containing `C.scaledEmbed '' cdx24ModelQuarterSlab`. -/
theorem cdx24_radBox_exists_openCore
    (C : SmoothChart4D M K) (hR4 : 4 * C.scale < C.radius)
    {ε_r η_y η_dir : ℝ} (hε0 : 0 < ε_r) (hε16 : cliffR0 + 2 * ε_r ≤ 1 / 16)
    (hηy : 0 < η_y) (hηd : 0 < η_dir) :
    ∃ O : Set M, IsOpen O ∧
      C.scaledEmbed '' cdx24ModelQuarterSlab ⊆ O ∧
      O ⊆ C.scaledEmbed ''
        sub24CliffordRadBox (cliffR0 + ε_r) (-η_y) (1 / 256 + η_y) (Metric.closedBall cdx24Dir0 η_dir) := by
  have hc0 := cliffR0_pos
  let W : Set Euc4 :=
    {z : Euc4 | cliffRhoSq z < (cliffR0 + ε_r) ^ 2 ∧
      -η_y < ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖ ∧
      ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖ < 1 / 256 + η_y ∧
      0 < ‖euc4FstCLM z‖ ∧ 0 < ‖euc4SndCLM z‖ ∧
      dist (cliffDirPair z) cdx24Dir0 < η_dir}
  have hW_sub4 : W ⊆ Metric.ball (0 : Euc4) 4 := fun z hz =>
    Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
      (cliffRhoSq_lt_bounds (by positivity) (by linarith) hz.1.le).2.2.2.2
  have hW_open : IsOpen W := by
    let W0 : Set Euc4 := {z : Euc4 | 0 < ‖euc4FstCLM z‖ ∧ 0 < ‖euc4SndCLM z‖}
    have hW0_open : IsOpen W0 :=
      (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
        (isOpen_lt continuous_const euc4SndCLM.continuous.norm)
    have hDir_cont : ContinuousOn cliffDirPair W0 :=
      continuousOn_cliffDirPair.mono fun z (hz : z ∈ W0) =>
        ⟨norm_pos_iff.mp hz.1, norm_pos_iff.mp hz.2⟩
    have hDir_open : IsOpen (W0 ∩ cliffDirPair ⁻¹' Metric.ball cdx24Dir0 η_dir) :=
      hDir_cont.isOpen_inter_preimage hW0_open Metric.isOpen_ball
    have hEq : W = ({z : Euc4 | cliffRhoSq z < (cliffR0 + ε_r) ^ 2} ∩
        ({z : Euc4 | -η_y < ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖} ∩
         {z : Euc4 | ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖ < 1 / 256 + η_y})) ∩
        (W0 ∩ cliffDirPair ⁻¹' Metric.ball cdx24Dir0 η_dir) := by
      ext z; exact ⟨fun h => ⟨⟨h.1, h.2.1, h.2.2.1⟩, ⟨h.2.2.2.1, h.2.2.2.2.1⟩, h.2.2.2.2.2⟩,
        fun h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2.1.1, h.2.1.2, h.2.2⟩⟩
    rw [hEq]
    exact ((isOpen_lt continuous_cliffRhoSq continuous_const).inter
      ((isOpen_lt continuous_const (euc4FstCLM.continuous.norm.sub euc4SndCLM.continuous.norm)).inter
       (isOpen_lt (euc4FstCLM.continuous.norm.sub euc4SndCLM.continuous.norm) continuous_const))).inter hDir_open
  refine ⟨C.scaledEmbed '' W, isOpen_scaledEmbed_image hR4 hW_open hW_sub4, ?_, ?_⟩
  · rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    have hu2 : ‖u‖ < 2 := by nlinarith [hu.1, norm_nonneg u]
    obtain ⟨hF, hS⟩ := cdx24P2_quarterModel_norms hu2
    refine ⟨cdx24P2QuarterModel u, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
    · rw [cdx24_quarterModel_cliffRhoSq hu2]
      have : (1 / 400 : ℝ) * ‖u‖ ^ 2 ≤ cliffR0 ^ 2 := by rw [cliffR0_sq]; nlinarith [hu.1]
      nlinarith [cliffR0_pos]
    · rw [hF, hS]; linarith [hu.2.1]
    · rw [hF, hS]; linarith [hu.2.2]
    · rw [hF]; have := (abs_lt.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 0).trans_lt hu2)).1; linarith
    · rw [hS]; have := (abs_lt.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 1).trans_lt hu2)).1; linarith
    · rw [cdx24_quarterModel_dir hu2, dist_self]; exact hηd
  · refine Set.image_mono fun z hz => ⟨hz.1.le, hz.2.1.le, hz.2.2.1.le, Metric.mem_closedBall.mpr hz.2.2.2.2.2.le⟩

/-- Open core inside `C.scaledEmbed '' sub24CliffordSectorBox (cliffR0 + ε_r) (a₀ - η) (a₀ + η) (c₀ - η) (c₀ + η) (closedBall dir0 η)`
containing `C.scaledEmbed (cdx24P2QuarterModel u₀)` when `‖u₀‖^2 = 25/128`. -/
theorem cdx24_sectorBox_exists_openCore
    (C : SmoothChart4D M K) (hR4 : 4 * C.scale < C.radius)
    {u₀ : Euc 2} (hu₀ : ‖u₀‖ ^ 2 = 25 / 128)
    {ε_r η : ℝ} (hε0 : 0 < ε_r) (hε16 : cliffR0 + 2 * ε_r ≤ 1 / 16) (hη0 : 0 < η) :
    let x₁₀ : ℝ := (1 / 20 : ℝ) * u₀ 0
    let x₂₀ : ℝ := (1 / 20 : ℝ) * u₀ 1
    let a₀ : ℝ := (x₁₀ - x₂₀) / cliffR0
    let c₀ : ℝ := (x₁₀ + x₂₀) / cliffR0
    ∃ O : Set M, IsOpen O ∧
      C.scaledEmbed (cdx24P2QuarterModel u₀) ∈ O ∧
      O ⊆ C.scaledEmbed ''
        sub24CliffordSectorBox (cliffR0 + ε_r) (a₀ - η) (a₀ + η) (c₀ - η) (c₀ + η)
          (Metric.closedBall cdx24Dir0 η) := by
  intro x₁₀ x₂₀ a₀ c₀
  have hc0 := cliffR0_pos
  let W : Set Euc4 :=
    {z : Euc4 | cliffRhoSq z < (cliffR0 + ε_r) ^ 2 ∧
      (a₀ - η) * Real.sqrt (cliffRhoSq z) < ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖ ∧
      ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖ < (a₀ + η) * Real.sqrt (cliffRhoSq z) ∧
      (c₀ - η) * Real.sqrt (cliffRhoSq z) < (‖euc4FstCLM z‖ - 1) + (‖euc4SndCLM z‖ - 1) ∧
      (‖euc4FstCLM z‖ - 1) + (‖euc4SndCLM z‖ - 1) < (c₀ + η) * Real.sqrt (cliffRhoSq z) ∧
      0 < ‖euc4FstCLM z‖ ∧ 0 < ‖euc4SndCLM z‖ ∧
      dist (cliffDirPair z) cdx24Dir0 < η}
  have hW_sub4 : W ⊆ Metric.ball (0 : Euc4) 4 := fun z hz =>
    Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
      (cliffRhoSq_lt_bounds (by positivity) (by linarith) hz.1.le).2.2.2.2
  have hW_open : IsOpen W := by
    let W0 : Set Euc4 := {z : Euc4 | 0 < ‖euc4FstCLM z‖ ∧ 0 < ‖euc4SndCLM z‖}
    have hW0_open : IsOpen W0 :=
      (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
        (isOpen_lt continuous_const euc4SndCLM.continuous.norm)
    have hDir_cont : ContinuousOn cliffDirPair W0 :=
      continuousOn_cliffDirPair.mono fun z (hz : z ∈ W0) =>
        ⟨norm_pos_iff.mp hz.1, norm_pos_iff.mp hz.2⟩
    have hDir_open : IsOpen (W0 ∩ cliffDirPair ⁻¹' Metric.ball cdx24Dir0 η) :=
      hDir_cont.isOpen_inter_preimage hW0_open Metric.isOpen_ball
    have hsq_c : Continuous (fun z : Euc4 => Real.sqrt (cliffRhoSq z)) :=
      Real.continuous_sqrt.comp continuous_cliffRhoSq
    have hdiff_c : Continuous (fun z : Euc4 => ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖) :=
      euc4FstCLM.continuous.norm.sub euc4SndCLM.continuous.norm
    have hsum_c : Continuous (fun z : Euc4 => (‖euc4FstCLM z‖ - 1) + (‖euc4SndCLM z‖ - 1)) :=
      (euc4FstCLM.continuous.norm.sub continuous_const).add
        (euc4SndCLM.continuous.norm.sub continuous_const)
    have hEq : W = ({z : Euc4 | cliffRhoSq z < (cliffR0 + ε_r) ^ 2} ∩
        (({z : Euc4 | (a₀ - η) * Real.sqrt (cliffRhoSq z) < ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖} ∩
          {z : Euc4 | ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖ < (a₀ + η) * Real.sqrt (cliffRhoSq z)}) ∩
         ({z : Euc4 | (c₀ - η) * Real.sqrt (cliffRhoSq z) < (‖euc4FstCLM z‖ - 1) + (‖euc4SndCLM z‖ - 1)} ∩
          {z : Euc4 | (‖euc4FstCLM z‖ - 1) + (‖euc4SndCLM z‖ - 1) < (c₀ + η) * Real.sqrt (cliffRhoSq z)}))) ∩
        (W0 ∩ cliffDirPair ⁻¹' Metric.ball cdx24Dir0 η) := by
      ext z
      exact ⟨fun h => ⟨⟨h.1, ⟨h.2.1, h.2.2.1⟩, ⟨h.2.2.2.1, h.2.2.2.2.1⟩⟩, ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩, h.2.2.2.2.2.2.2⟩,
        fun h => ⟨h.1.1, h.1.2.1.1, h.1.2.1.2, h.1.2.2.1, h.1.2.2.2, h.2.1.1, h.2.1.2, h.2.2⟩⟩
    rw [hEq]
    exact ((isOpen_lt continuous_cliffRhoSq continuous_const).inter
      (((isOpen_lt (continuous_const.mul hsq_c) hdiff_c).inter
        (isOpen_lt hdiff_c (continuous_const.mul hsq_c))).inter
       ((isOpen_lt (continuous_const.mul hsq_c) hsum_c).inter
        (isOpen_lt hsum_c (continuous_const.mul hsq_c))))).inter hDir_open
  refine ⟨C.scaledEmbed '' W, isOpen_scaledEmbed_image hR4 hW_open hW_sub4, ?_, ?_⟩
  · have hu2 : ‖u₀‖ < 2 := by nlinarith [hu₀, norm_nonneg u₀]
    obtain ⟨hF, hS⟩ := cdx24P2_quarterModel_norms hu2
    have hrho_eq : cliffRhoSq (cdx24P2QuarterModel u₀) = cliffR0 ^ 2 := by
      rw [cdx24_quarterModel_cliffRhoSq hu2, hu₀, cliffR0_sq]; norm_num
    have hsqrt_eq : Real.sqrt (cliffRhoSq (cdx24P2QuarterModel u₀)) = cliffR0 := by
      rw [hrho_eq, Real.sqrt_sq cliffR0_pos.le]
    have ha_mul : a₀ * cliffR0 = x₁₀ - x₂₀ := div_mul_cancel₀ _ cliffR0_pos.ne'
    have hc_mul : c₀ * cliffR0 = x₁₀ + x₂₀ := div_mul_cancel₀ _ cliffR0_pos.ne'
    refine ⟨cdx24P2QuarterModel u₀, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
    · rw [hrho_eq]; nlinarith [cliffR0_pos]
    · rw [hsqrt_eq, hF, hS, sub_mul, ha_mul]; dsimp only [x₁₀, x₂₀]; nlinarith [cliffR0_pos]
    · rw [hsqrt_eq, hF, hS, add_mul, ha_mul]; dsimp only [x₁₀, x₂₀]; nlinarith [cliffR0_pos]
    · rw [hsqrt_eq, hF, hS, sub_mul, hc_mul]; dsimp only [x₁₀, x₂₀]; nlinarith [cliffR0_pos]
    · rw [hsqrt_eq, hF, hS, add_mul, hc_mul]; dsimp only [x₁₀, x₂₀]; nlinarith [cliffR0_pos]
    · rw [hF]; have := (abs_lt.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u₀ 0).trans_lt hu2)).1; linarith
    · rw [hS]; have := (abs_lt.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u₀ 1).trans_lt hu2)).1; linarith
    · rw [cdx24_quarterModel_dir hu2, dist_self]; exact hη0
  · refine Set.image_mono fun z hz =>
      ⟨hz.1.le, hz.2.1.le, hz.2.2.1.le, hz.2.2.2.1.le, hz.2.2.2.2.1.le,
        Metric.mem_closedBall.mpr hz.2.2.2.2.2.2.2.le⟩

end ManifoldContacts

end CliffordBoxesAndSectors

#print axioms cdx24_radBoxOut_subset_thickening_M
#print axioms cdx24_sectorBoxOut_subset_thickening_seg
#print axioms cdx24_core_mem_ownNarrowOrNeck_iff
#print axioms cdx24_radBox_exists_openCore
#print axioms cdx24_sectorBox_exists_openCore

end Poincare4DModern.Core
