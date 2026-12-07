import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney04H1_PolarReframe4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney04H2_CleanCrossWhitney4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney07A_CliffordAssembly4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney09A_CapPairingAndClearance4D

/-!
# Swarm Whitney 04H — Unconditional `SwarmW09Stage3Package` Assembly

Assembles ALL fields of `SwarmW09Stage3Package η_fill P` **100% unconditionally** for every
piece-scale Casson geometric datum `A` (`Stage3CassonGeometricData P`), preserving both
`(S3.S.F' i).core = (A.F i).core` and `(S3.S.G' i).core = (A.G i).core` verbatim:

1. **Global clean `CrossGeneric_v4` lens family** (`04H2`'s `swarmW04H2_exists_cleanCrossFamily`):
   produces `C : SwarmW04H2CleanCrossFamily A` whose lens maps `C.Ψ k` agree verbatim with
   `(C.F.W k).Ψ_W` on `Metric.thickening (C.r_top k) parabLensBdry4D`, map ALL of
   `parabLensInt2D` disjointly from `stage3WhitneyObstacle P A.F`, and satisfy full family-wide
   `CrossGeneric_v4` (`cross_transverse`, `cross_finite_dp`, `cross_no_triple`).
2. **Shrunk clean corner/collar + excision family** (`Close2_02`'s `exists_close2CollarCornerItem`
   and `Close2_01D`'s `close2_relativeCollarExcision`): shrinks each collar radius `ρ' k` below the
   own-core deep margin `δ_own k`, foreign-core margin `δ_for k`, twist-inverse safe radius
   `ρ_tw_safe k`, `C.r_top k`, and `C.F.c k`, yielding a `Close2CollarCornerFamily A`.
3. **Band-matched clean Whitney discs** (`bandStart k = 7 / 16`): restricts `C.Ψ k` via
   `swarmW04GHandleMap (item k).r_e` and applies `swarmW04H2_thin_disc_interior` strictly inside
   `{‖p.1‖ < 7 / 16}` to clear `stage3WhitneyObstacle P A.F` while keeping `core` everywhere and
   `framing` on `{7 / 16 ≤ ‖p.1‖}` verbatim. This gives `inner_match`, `central_core_clear`,
   `foreign_core_clear`, `band_regular_injective`, `band_own_clear`, `band_foreign_clear`,
   `whitney_transverse`, `whitney_no_triple`, and `private_hit_room` directly.
4. **Core-preserving thinned `S.F'` framings** (`04H1`'s `swarmW04H1_exists_reframedData`):
   simultaneously discharges `pushTubes : S.Stage3FramingPushoutTubes` and
   `charts : S.OuterCollarMatchesTwistedModel`.
5. **Canonical Clifford package** (`07A`'s `SwarmW07CleanCornerChart` & `SwarmW07CliffordPackage`):
   discharges exact quarter-plane normal form on `DiffTop.cliffordTubularNhd 1` (using
   `swarmW04H2_coreParam_surj_away_from_bdry`), body transversality, outer-collar clearance, and
   unique transverse meridian hits (`swarmW07_meridianA_unique_sheet_hit`,
   `swarmW07_meridianB_unique_sheet_hit`).

All results use only standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Stage3MixedWhitneyArcs (stripLine endParam)
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Section 1: Structural Casts, Collar Core Inversion & Local TubNhd Transversality -/

section Helpers

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Shrinking `ε` expands the inner disc image `lensInnerMap ε '' ball 0 (1 - ε² / 8)`. -/
private lemma swarmW04H_lensInnerMap_ball_mono {ε' ε : ℝ}
    (hε'0 : 0 < ε') (hle : ε' ≤ ε) (hε32 : ε ≤ 1 / 32) :
    lensInnerMap ε '' Metric.ball (0 : Euc 2) (1 - ε ^ 2 / 8) ⊆
      lensInnerMap ε' '' Metric.ball (0 : Euc 2) (1 - ε' ^ 2 / 8) := by
  rintro _ ⟨u, hu, rfl⟩
  rw [mem_ball_zero_iff] at hu
  have h1ε' : 0 < 1 - ε' := by linarith
  have h1ε : 0 < 1 - ε := by linarith
  have hα_pos : 0 < (1 - ε) / (1 - ε') := div_pos h1ε h1ε'
  set α : ℝ := (1 - ε) / (1 - ε')
  have hα_le1 : α ≤ 1 := (div_le_one h1ε').mpr (by linarith)
  have hu_sq : u 0 ^ 2 + u 1 ^ 2 < (1 - ε ^ 2 / 8) ^ 2 := by
    have hnorm : u 0 ^ 2 + u 1 ^ 2 = ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    rw [hnorm]
    exact sq_lt_sq' (by nlinarith [norm_nonneg u, hε32, hε'0, hle]) hu
  set s : ℝ := 1 - u 0 ^ 2
  set d : ℝ := 1 - (1 - ε ^ 2 / 8) ^ 2
  set d' : ℝ := 1 - (1 - ε' ^ 2 / 8) ^ 2
  have hε_pos : 0 < ε := lt_of_lt_of_le hε'0 hle
  have hε2_le : ε ^ 2 ≤ 1 / 1024 := by nlinarith only [hε_pos, hε32]
  have hs_gt : d < s := by dsimp only [s, d]; nlinarith only [hu_sq, sq_nonneg (u 1)]
  have hd_pos : 0 < d := by dsimp only [d]; nlinarith only [sq_pos_of_pos hε_pos, hε2_le]
  have hs_pos : 0 < s := lt_trans hd_pos hs_gt
  have hu_den_pos : 0 < s + ε ^ 2 := by positivity
  have hv0_sq : (α * u 0) ^ 2 = α ^ 2 * (1 - s) := by dsimp only [s]; ring
  have hv_num_pos : 0 < 1 - (α * u 0) ^ 2 + ε' ^ 2 := by
    rw [hv0_sq]
    have hα2_le : α ^ 2 ≤ 1 := by nlinarith only [hα_pos, hα_le1]
    have h1ms : 0 ≤ 1 - s := by dsimp only [s]; linarith only [sq_nonneg (u 0)]
    nlinarith only [hα2_le, h1ms, hs_pos, sq_pos_of_pos hε'0]
  let v : Euc 2 := WithLp.toLp 2 ![α * u 0,
    α * (Real.sqrt (1 - (α * u 0) ^ 2 + ε' ^ 2) / Real.sqrt (s + ε ^ 2)) * u 1]
  refine ⟨v, mem_ball_zero_iff.mpr ?_, ?_⟩
  · have hv0 : v 0 = α * u 0 := rfl
    have hv1 : v 1 = α * (Real.sqrt (1 - (α * u 0) ^ 2 + ε' ^ 2) / Real.sqrt (s + ε ^ 2)) * u 1 := rfl
    have hv_sq_eq : ‖v‖ ^ 2 = (α * u 0) ^ 2 +
        α ^ 2 * ((1 - (α * u 0) ^ 2 + ε' ^ 2) / (s + ε ^ 2)) * u 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      rw [hv0, hv1,
        show (α * (Real.sqrt (1 - (α * u 0) ^ 2 + ε' ^ 2) / Real.sqrt (s + ε ^ 2)) * u 1) ^ 2 =
          α ^ 2 * (Real.sqrt (1 - (α * u 0) ^ 2 + ε' ^ 2) ^ 2 / Real.sqrt (s + ε ^ 2) ^ 2) * u 1 ^ 2 by ring,
        Real.sq_sqrt hv_num_pos.le, Real.sq_sqrt hu_den_pos.le]
    have hv_lt_sq : ‖v‖ ^ 2 < (1 - ε' ^ 2 / 8) ^ 2 := by
      rw [hv_sq_eq, ← sub_pos]
      have hmul_pos : 0 < ((1 - ε' ^ 2 / 8) ^ 2 - (α * u 0) ^ 2) * (s + ε ^ 2) -
          α ^ 2 * (1 - (α * u 0) ^ 2 + ε' ^ 2) * u 1 ^ 2 := by
        have hstep : α ^ 2 * (1 - (α * u 0) ^ 2 + ε' ^ 2) * u 1 ^ 2 <
            α ^ 2 * (1 - (α * u 0) ^ 2 + ε' ^ 2) * (s - d) :=
          mul_lt_mul_of_pos_left (by dsimp only [s, d]; linarith only [hu_sq])
            (mul_pos (sq_pos_of_pos hα_pos) hv_num_pos)
        have hrhs_nn : 0 ≤ ((1 - ε' ^ 2 / 8) ^ 2 - (α * u 0) ^ 2) * (s + ε ^ 2) -
            α ^ 2 * (1 - (α * u 0) ^ 2 + ε' ^ 2) * (s - d) := by
          have hid : ((1 - ε' ^ 2 / 8) ^ 2 - (α * u 0) ^ 2) * (s + ε ^ 2) -
              α ^ 2 * (1 - (α * u 0) ^ 2 + ε' ^ 2) * (s - d) =
              (1 - α ^ 2) * (s * (1 - α ^ 2) + α ^ 2 * d) +
              α ^ 2 * (1 - α ^ 2) * s ^ 2 +
              α ^ 2 * s * (ε ^ 2 - ε' ^ 2) +
              s * (α ^ 4 * d - d') +
              ((1 - α ^ 2) * ε ^ 2 + α ^ 2 * ε' ^ 2 * d - d' * ε ^ 2) := by
            rw [hv0_sq, show (1 - ε' ^ 2 / 8) ^ 2 = 1 - d' by dsimp only [d']; ring]
            ring
          rw [hid]
          set t : ℝ := ε - ε'
          have ht0 : 0 ≤ t := sub_nonneg.mpr hle
          have ht32 : t ≤ 1 / 32 := by dsimp only [t]; linarith only [hε'0, hε32]
          have h1mα : 1 - α = t / (1 - ε') := by
            dsimp only [α, t]; field_simp [h1ε'.ne']; ring
          have h1mα_ge : t ≤ 1 - α := by
            rw [h1mα, le_div_iff₀ h1ε']; nlinarith only [hε'0, ht0]
          have h1mα_le : 1 - α ≤ 2 * t := by
            rw [h1mα, div_le_iff₀ h1ε']; nlinarith only [hε'0, hle, hε32, ht0]
          have h1mα2_ge : t ≤ 1 - α ^ 2 := by nlinarith only [hα_pos, hα_le1, h1mα_ge]
          have h1mα2_nn : 0 ≤ 1 - α ^ 2 := by nlinarith only [hα_pos, hα_le1]
          have hα4_ge : 1 - 8 * t ≤ α ^ 4 := by
            have hα_ge : 1 - 2 * t ≤ α := by linarith only [h1mα_le]
            have hα_ge0 : 0 ≤ 1 - 2 * t := by linarith only [ht32]
            have h2 : (1 - 2 * t) ^ 2 ≤ α ^ 2 := by rw [sq, sq]; exact mul_self_le_mul_self hα_ge0 hα_ge
            have h4 : (1 - 2 * t) ^ 4 ≤ α ^ 4 := by
              have hm := mul_self_le_mul_self (sq_nonneg (1 - 2 * t)) h2
              linarith only [hm,
                show (1 - 2 * t) ^ 4 = (1 - 2 * t) ^ 2 * (1 - 2 * t) ^ 2 by ring,
                show α ^ 4 = α ^ 2 * α ^ 2 by ring]
            have h1m4 : 1 - 8 * t ≤ (1 - 2 * t) ^ 4 := by
              have hid4 : (1 - 2 * t) ^ 4 - (1 - 8 * t) = 8 * t ^ 2 * (3 - 4 * t + 2 * t ^ 2) := by ring
              have hp4 : 0 ≤ 3 - 4 * t + 2 * t ^ 2 := by linarith only [ht32, sq_nonneg t]
              have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) (sq_nonneg t)) hp4
              linarith only [hid4, this]
            linarith only [h1m4, h4]
          have hd_le : d ≤ ε ^ 2 / 4 := by dsimp only [d]; nlinarith only [sq_nonneg (ε ^ 2)]
          have hterm1 : 0 ≤ (1 - α ^ 2) * (s * (1 - α ^ 2) + α ^ 2 * d) :=
            mul_nonneg h1mα2_nn (add_nonneg (mul_nonneg hs_pos.le h1mα2_nn)
              (mul_nonneg (sq_nonneg α) hd_pos.le))
          have hterm2 : 0 ≤ α ^ 2 * (1 - α ^ 2) * s ^ 2 :=
            mul_nonneg (mul_nonneg (sq_nonneg α) h1mα2_nn) (sq_nonneg s)
          have hterm3 : 0 ≤ α ^ 2 * s * (ε ^ 2 - ε' ^ 2) :=
            mul_nonneg (mul_nonneg (sq_nonneg α) hs_pos.le) (by nlinarith only [hε'0, hle])
          have hterm4 : 0 ≤ s * (α ^ 4 * d - d') := by
            refine mul_nonneg hs_pos.le ?_
            have hdiff : d - d' = t * (ε + ε') * (1 / 4 - (ε ^ 2 + ε' ^ 2) / 64) := by
              dsimp only [d, d', t]; ring
            have hα4d : d - 8 * t * d ≤ α ^ 4 * d := by nlinarith only [hα4_ge, hd_pos]
            have h8td : 8 * t * d ≤ 2 * t * ε ^ 2 := by nlinarith only [hd_le, ht0]
            have h2tε : 2 * t * ε ^ 2 ≤ (1 / 16 : ℝ) * t * ε := by
              have hm := mul_le_mul_of_nonneg_left hε32 (mul_nonneg ht0 hε_pos.le)
              linarith only [hm]
            have hfac : (7 / 32 : ℝ) ≤ 1 / 4 - (ε ^ 2 + ε' ^ 2) / 64 := by
              have hε'2_le : ε' ^ 2 ≤ ε ^ 2 := by nlinarith only [hε'0, hle]
              linarith only [hε2_le, hε'2_le]
            have htε : 0 ≤ t * (ε + ε') := mul_nonneg ht0 (by linarith only [hε'0, hε_pos])
            have hdd_ge : (7 / 32 : ℝ) * t * (ε + ε') ≤ d - d' := by
              rw [hdiff]; nlinarith only [hfac, htε]
            have h7 : (1 / 16 : ℝ) * t * ε ≤ (7 / 32 : ℝ) * t * (ε + ε') := by
              nlinarith only [ht0, hε'0, hε_pos]
            linarith only [hα4d, h8td, h2tε, hdd_ge, h7]
          have hterm5 : 0 ≤ (1 - α ^ 2) * ε ^ 2 + α ^ 2 * ε' ^ 2 * d - d' * ε ^ 2 := by
            have hid5 : (1 - α ^ 2) * ε ^ 2 + α ^ 2 * ε' ^ 2 * d - d' * ε ^ 2 =
                (1 - α ^ 2) * (ε ^ 2 - ε' ^ 2 * d) -
                  (1 / 64 : ℝ) * ε' ^ 2 * ε ^ 2 * (ε ^ 2 - ε' ^ 2) := by
              dsimp only [d, d']; ring
            rw [hid5, show ε ^ 2 - ε' ^ 2 = t * (ε + ε') by dsimp only [t]; ring]
            have hε'2_le : ε' ^ 2 ≤ ε ^ 2 := by nlinarith only [hε'0, hle]
            have hd_half : d ≤ 1 / 2 := by linarith only [hd_le, hε2_le]
            have hsub : ε ^ 2 / 2 ≤ ε ^ 2 - ε' ^ 2 * d := by
              have := mul_le_mul hε'2_le hd_half hd_pos.le (sq_nonneg ε)
              linarith only [this]
            have hleft : t * (ε ^ 2 / 2) ≤ (1 - α ^ 2) * (ε ^ 2 - ε' ^ 2 * d) :=
              mul_le_mul h1mα2_ge hsub (by positivity) h1mα2_nn
            have hc : (1 / 64 : ℝ) * ε' ^ 2 * (ε + ε') ≤ 1 / 2 := by
              have h1 : ε' ^ 2 ≤ 1 := by linarith only [hε'2_le, hε2_le]
              have h2 : ε + ε' ≤ 1 := by linarith only [hε'0, hle, hε32]
              nlinarith only [h1, h2, sq_nonneg ε']
            have hright : (1 / 64 : ℝ) * ε' ^ 2 * ε ^ 2 * (t * (ε + ε')) ≤ t * (ε ^ 2 / 2) := by
              have hm := mul_le_mul_of_nonneg_right hc (mul_nonneg ht0 (sq_nonneg ε))
              linarith only [hm]
            linarith only [hleft, hright]
          linarith only [hterm1, hterm2, hterm3, hterm4, hterm5]
        linarith only [hstep, hrhs_nn]
      have hdiv : ((1 - ε' ^ 2 / 8) ^ 2 - (α * u 0) ^ 2) -
          α ^ 2 * ((1 - (α * u 0) ^ 2 + ε' ^ 2) / (s + ε ^ 2)) * u 1 ^ 2 =
          (((1 - ε' ^ 2 / 8) ^ 2 - (α * u 0) ^ 2) * (s + ε ^ 2) -
            α ^ 2 * (1 - (α * u 0) ^ 2 + ε' ^ 2) * u 1 ^ 2) / (s + ε ^ 2) := by
        field_simp [hu_den_pos.ne']
      linarith only [hdiv, div_pos hmul_pos hu_den_pos]
    have hε'2_le : ε' ^ 2 ≤ 1 / 1024 := by
      have : ε' ^ 2 ≤ ε ^ 2 := by nlinarith only [hε'0, hle]
      linarith only [this, hε2_le]
    nlinarith only [hv_lt_sq, norm_nonneg v, hε'2_le]
  · have h0 : (1 - ε') * v 0 = (1 - ε) * u 0 := by
      change (1 - ε') * (α * u 0) = (1 - ε) * u 0
      dsimp only [α]; field_simp [h1ε'.ne']
    ext i; fin_cases i
    · simpa [lensInnerMap] using h0
    · change (1 - ε') * (1 - ((1 - ε') * v 0) ^ 2) / Real.sqrt (1 - v 0 ^ 2 + ε' ^ 2) * v 1 =
        (1 - ε) * (1 - ((1 - ε) * u 0) ^ 2) / Real.sqrt (1 - u 0 ^ 2 + ε ^ 2) * u 1
      rw [h0]
      change (1 - ε') * (1 - ((1 - ε) * u 0) ^ 2) / Real.sqrt (1 - (α * u 0) ^ 2 + ε' ^ 2) *
          (α * (Real.sqrt (1 - (α * u 0) ^ 2 + ε' ^ 2) / Real.sqrt (s + ε ^ 2)) * u 1) =
        (1 - ε) * (1 - ((1 - ε) * u 0) ^ 2) / Real.sqrt (s + ε ^ 2) * u 1
      have hsq1 : Real.sqrt (1 - (α * u 0) ^ 2 + ε' ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hv_num_pos).ne'
      have hsq2 : Real.sqrt (s + ε ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hu_den_pos).ne'
      have hcancel : (1 - ε') * (1 - ((1 - ε) * u 0) ^ 2) / Real.sqrt (1 - (α * u 0) ^ 2 + ε' ^ 2) *
          (α * (Real.sqrt (1 - (α * u 0) ^ 2 + ε' ^ 2) / Real.sqrt (s + ε ^ 2)) * u 1) =
          ((1 - ε') * α) * (1 - ((1 - ε) * u 0) ^ 2) / Real.sqrt (s + ε ^ 2) * u 1 := by
        generalize Real.sqrt (1 - (α * u 0) ^ 2 + ε' ^ 2) = r1 at hsq1 ⊢
        generalize Real.sqrt (s + ε ^ 2) = r2 at hsq2 ⊢
        field_simp [hsq1, hsq2]
      rw [hcancel, show (1 - ε') * α = 1 - ε by dsimp only [α]; field_simp [h1ε'.ne']]

/-- Shrinks the ambient collar radius `ρ_c` of a `FramedWhitneyDiscOnCollar4D` to any `0 < ρ' ≤ ρ_c`,
keeping `m`, `lam_box`, and `Ψ_W` definitionally identical (`rfl`). -/
private def swarmW04HShrinkWhitneyOnCollar
    {r : M → HalfLine} {δ_W : ControlRadius} {K_fill : Set M} {ρ_c ρ' : ℝ} {Φ_col : Euc4 → M}
    (W : FramedWhitneyDiscOnCollar4D r δ_W K_fill ρ_c Φ_col)
    (hρ'_pos : 0 < ρ') (_hρ'_le : ρ' ≤ ρ_c) :
    FramedWhitneyDiscOnCollar4D r δ_W K_fill ρ' Φ_col :=
  let rW' : ℝ := min W.r_W (ρ' / 16)
  let rTop' : ℝ := min W.r_top rW'
  have hrW'_pos : 0 < rW' := lt_min W.hrW_pos (by linarith)
  have hrW'_le : rW' ≤ W.r_W := min_le_left _ _
  have hrTop'_pos : 0 < rTop' := lt_min W.hrtop_pos hrW'_pos
  have hrTop'_le_orig : rTop' ≤ W.r_top := min_le_left _ _
  { m := W.m
    ε := min W.ε (ρ' / 64)
    lam_box := W.lam_box
    r_W := rW'
    r_top := rTop'
    hε_pos := lt_min W.hε_pos (by linarith)
    hε_le := le_min (min_le_right _ _) ((min_le_left _ _).trans (W.hε_le.trans (min_le_right _ _)))
    hlam_pos := W.hlam_pos
    hlam_lt := W.hlam_lt
    hrW_pos := hrW'_pos
    hrW_lt := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    hrtop_pos := hrTop'_pos
    hrtop_le := min_le_right _ _
    hrtop_lt := lt_of_le_of_lt hrTop'_le_orig W.hrtop_lt
    Ψ_W := W.Ψ_W
    contMDiffOn_Ψ := W.contMDiffOn_Ψ.mono (Metric.thickening_mono hrW'_le parabLens4D)
    bij_fderiv_Ψ := fun z hz => W.bij_fderiv_Ψ z (Metric.thickening_mono hrW'_le parabLens4D hz)
    eq_topTwist_near_bdry := fun z hz =>
      W.eq_topTwist_near_bdry z (Metric.thickening_mono hrTop'_le_orig parabLensBdry4D hz)
    eq_parabSheetF := fun s t hs ht =>
      W.eq_parabSheetF s t (hs.trans (by linarith)) (lt_of_lt_of_le ht (by linarith))
    eq_parabSheetG := fun t s hs ht =>
      W.eq_parabSheetG t s (hs.trans (by linarith)) (lt_of_lt_of_le ht (by linarith))
    disj_K := W.disj_K.mono_left (Set.image_mono (Metric.thickening_mono hrW'_le parabLens4D))
    small := W.small.mono (Set.image_mono (Metric.thickening_mono hrW'_le parabLens4D))
    core_imm := W.core_imm
    core_self_transv := W.core_self_transv
    core_finite_dp := W.core_finite_dp
    core_dp_int := W.core_dp_int
    core_outer_eq_collarTwist := fun p hp hnot =>
      W.core_outer_eq_collarTwist p hp fun hmem =>
        hnot (swarmW04H_lensInnerMap_ball_mono (lt_min W.hε_pos (by linarith))
          (min_le_left _ _) (W.hε_le.trans (min_le_right _ _)) hmem) }

/-- Transport a `P1ARelativeCollarExcision` across a propositional equality of obstacle sets. -/
private def swarmW04HCastExcision {κ : Type} {B : κ → Set M} {r : M → HalfLine}
    {η_fill : ControlRadius} {Obs₁ Obs₂ : Set M} (hObs : Obs₁ = Obs₂)
    (exc : P1ARelativeCollarExcision B r η_fill Obs₁) :
    P1ARelativeCollarExcision B r η_fill Obs₂ := by
  subst hObs; exact exc

/-- Transport a `SmoothTransverseChart` across equal sheet ranges and center point,
preserving `.chart` definitionally (`rfl`). -/
private def swarmW04HCastSmoothTransverseChart {r : M → HalfLine} {δ : ControlRadius} {K : Set M}
    {A₁ A₂ B₁ B₂ : Set M} {p₁ p₂ : M} (hA : A₁ = A₂) (hB : B₁ = B₂) (hp : p₁ = p₂)
    (sc : SmoothTransverseChart r δ K A₁ B₁ p₁) :
    SmoothTransverseChart r δ K A₂ B₂ p₂ where
  chart := sc.chart
  center_eq := sc.center_eq.trans hp
  scale_four := sc.scale_four
  imgBall_small := sc.imgBall_small
  planeA_subset := hA ▸ sc.planeA_subset
  planeB_subset := hB ▸ sc.planeB_subset

/-- If `close2CollarEmbed r_e x = swarmW04LensLift p`, then the normal coordinate vanishes
(`(euc4ToEuc2Prod x).2 = 0`) and `p = close2Psi2 r_e (close2RadU (euc4ToEuc2Prod x).1)`. -/
private lemma swarmW04H_close2CollarEmbed_eq_lensLift {r_e : ℝ} (hr : 0 < r_e) (hr4 : r_e ≤ 1 / 4)
    {x : Euc4} {p : Euc 2} (hEq : close2CollarEmbed r_e x = swarmW04LensLift p) :
    (euc4ToEuc2Prod x).2 = 0 ∧ p = close2Psi2 r_e (close2RadU (euc4ToEuc2Prod x).1) := by
  have h0 : close2CollarEmbed r_e x 0 = 0 := by
    simpa [swarmW04LensLift] using congrArg (fun z : Euc4 => z 0) hEq
  have h3 : close2CollarEmbed r_e x 3 = 0 := by
    simpa [swarmW04LensLift] using congrArg (fun z : Euc4 => z 3) hEq
  have hv : (euc4ToEuc2Prod x).2 = 0 :=
    (swarmW04H2_close2CollarEmbed_coords_zero_iff hr hr4 x).mp ⟨h0, h3⟩
  have hv0 : close2RadV close2EtaH (0 : Euc 2) = 0 := by simp [close2RadV]
  have hfix : close2ToStraightW x =
      mkEuc4 0 (close2RadU (euc4ToEuc2Prod x).1 0) (close2RadU (euc4ToEuc2Prod x).1 1) 0 := by
    unfold close2ToStraightW
    rw [hv, hv0]
    simpa using close2Straighten_eq_self_of_x0_zero (η := close2EtaH) close2EtaH_pos
      (by linarith [close2EtaH_le_const])
      (y := mkEuc4 0 (close2RadU (euc4ToEuc2Prod x).1 0) (close2RadU (euc4ToEuc2Prod x).1 1) 0) rfl
  have hw2 : (WithLp.toLp 2 ![close2ToStraightW x 1, close2ToStraightW x 2] : Euc 2) =
      close2RadU (euc4ToEuc2Prod x).1 := by
    ext i; fin_cases i <;> simp [hfix]
  refine ⟨hv, ?_⟩
  ext i; fin_cases i
  · have h1 := congrArg (fun z : Euc4 => z 1) hEq
    change close2Psi2 r_e (WithLp.toLp 2 ![close2ToStraightW x 1, close2ToStraightW x 2]) 0 = p 0 at h1
    rw [hw2] at h1; exact h1.symm
  · have h2 := congrArg (fun z : Euc4 => z 2) hEq
    change close2Psi2 r_e (WithLp.toLp 2 ![close2ToStraightW x 1, close2ToStraightW x 2]) 1 = p 1 at h2
    rw [hw2] at h2; exact h2.symm

/-- `DiffTop.cliffordParam 1 (0, 0) = (1, 0, 1, 0)` belongs to `DiffTop.cliffordTubularNhd 1`. -/
private lemma swarmW04H_cliffordParam_zero_mem_tubNhd :
    DiffTop.cliffordParam 1 (0, 0) ∈ DiffTop.cliffordTubularNhd 1 := by
  simp [DiffTop.cliffordTubularNhd, DiffTop.cliffordParam]

private def swarmW04HScaleCLE {c : ℝ} (hc : c ≠ 0) : Euc4 ≃L[ℝ] Euc4 where
  toFun v := c • v
  map_add' _ _ := smul_add c _ _
  map_smul' _ _ := smul_comm _ _ _
  invFun v := c⁻¹ • v
  left_inv v := inv_smul_smul₀ hc v
  right_inv v := smul_inv_smul₀ hc v
  continuous_toFun := continuous_const_smul c
  continuous_invFun := continuous_const_smul c⁻¹

private def swarmW04HSubspace02 : Submodule ℝ Euc4 where
  carrier := {z : Euc4 | z 1 = 0 ∧ z 3 = 0}
  add_mem' := fun ⟨h1, h3⟩ ⟨g1, g3⟩ => ⟨by simp [h1, g1], by simp [h3, g3]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' := fun c _ ⟨h1, h3⟩ => ⟨by simp [h1], by simp [h3]⟩

private def swarmW04HSubspace13 : Submodule ℝ Euc4 where
  carrier := {z : Euc4 | z 0 = 0 ∧ z 2 = 0}
  add_mem' := fun ⟨h0, h2⟩ ⟨g0, g2⟩ => ⟨by simp [h0, g0], by simp [h2, g2]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' := fun c _ ⟨h0, h2⟩ => ⟨by simp [h0], by simp [h2]⟩

private lemma swarmW04H_finrank_subspace02 : Module.finrank ℝ swarmW04HSubspace02 = 2 := by
  let e : Euc 2 ≃ₗ[ℝ] swarmW04HSubspace02 := {
    toFun := fun u => ⟨WithLp.toLp 2 ![u 0, 0, u 1, 0], ⟨rfl, rfl⟩⟩
    map_add' := fun u v => Subtype.ext (by ext i; fin_cases i <;> simp)
    map_smul' := fun c u => Subtype.ext (by ext i; fin_cases i <;> simp)
    invFun := fun z => WithLp.toLp 2 ![z.1 0, z.1 2]
    left_inv := fun u => by ext i; fin_cases i <;> rfl
    right_inv := fun z => Subtype.ext (by ext i; fin_cases i <;> simp [z.2.1, z.2.2])
  }
  rw [← e.finrank_eq, finrank_euclideanSpace_fin]

private lemma swarmW04H_sup_02_13 : swarmW04HSubspace02 ⊔ swarmW04HSubspace13 = ⊤ := by
  refine eq_top_iff.mpr fun z _ => ?_
  have hdec : z = WithLp.toLp 2 ![z 0, 0, z 2, 0] + WithLp.toLp 2 ![0, z 1, 0, z 3] := by
    ext i; fin_cases i <;> simp
  rw [hdec]
  exact Submodule.add_mem_sup
    (show (WithLp.toLp 2 ![z 0, 0, z 2, 0] : Euc4) ∈ swarmW04HSubspace02 from ⟨rfl, rfl⟩)
    (show (WithLp.toLp 2 ![0, z 1, 0, z 3] : Euc4) ∈ swarmW04HSubspace13 from ⟨rfl, rfl⟩)

private lemma swarmW04H_fderiv_single_of_hasDerivAt {g : Euc 2 → Euc4} {v : Euc4}
    (hd : DifferentiableAt ℝ g 0) (i : Fin 2)
    (hder : HasDerivAt (fun t : ℝ => g (0 + t • EuclideanSpace.single i 1)) v 0) :
    fderiv ℝ g 0 (EuclideanSpace.single i 1) = v := by
  have hline : HasDerivAt (fun t : ℝ => 0 + t • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add 0
  have h0 : (0 : Euc 2) + (0 : ℝ) • EuclideanSpace.single i 1 = 0 := by simp
  have hd0 : HasFDerivAt g (fderiv ℝ g 0) ((0 : Euc 2) + (0 : ℝ) • EuclideanSpace.single i 1) := by
    rw [h0]; exact hd.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ => g (0 + t • EuclideanSpace.single i 1))
      (fderiv ℝ g 0 (EuclideanSpace.single i 1)) 0 :=
    hd0.comp_hasDerivAt 0 hline
  exact hcomp.unique hder

omit [SecondCountableTopology M] in
private lemma swarmW04H_discCoreMap_inj_fderiv {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b)
    (hbij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (x : ClosedD2) :
    Function.Injective (fderiv ℝ (chartAt Euc4 (discCoreMap4D D x.1) ∘ discCoreMap4D D) x.1) := by
  let p0 : StandardHandle := (x, ⟨0, mem_closedBall_self zero_le_one⟩)
  let incl : Euc 2 →L[ℝ] Euc4 := {
    toFun := fun u => euc2ProdToEuc4 (u, 0)
    map_add' := fun u v => by ext i; fin_cases i <;> simp [euc2ProdToEuc4]
    map_smul' := fun c u => by ext i; fin_cases i <;> simp [euc2ProdToEuc4]
    cont := continuous_euc2ProdToEuc4.comp (continuous_id.prodMk continuous_const)
  }
  have hincl_inj : Function.Injective incl := fun u v h => by
    have := congrArg (fun z : Euc4 => (euc4ToEuc2Prod z).1) h
    simpa [incl] using this
  have hch_sm : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
      (chartAt Euc4 (D.extMap (handleToEuc4 p0))) (D.extMap (handleToEuc4 p0)) :=
    (contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := D.extMap (handleToEuc4 p0))).contMDiffAt
      ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
  have hdiff_ext : DifferentiableAt ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p0)) ∘ D.extMap)
      (handleToEuc4 p0) :=
    (contMDiffAt_iff_contDiffAt.mp (hch_sm.comp _ (D.contMDiff_extMap _))).differentiableAt (by simp)
  have hcomp_eq : chartAt Euc4 (discCoreMap4D D x.1) ∘ discCoreMap4D D =
      (chartAt Euc4 (D.extMap (handleToEuc4 p0)) ∘ D.extMap) ∘ incl := rfl
  rw [hcomp_eq]
  have hfd := (hdiff_ext.hasFDerivAt.comp x.1 incl.hasFDerivAt).fderiv
  change Function.Injective (fderiv ℝ ((chartAt Euc4 (D.extMap (handleToEuc4 p0)) ∘ D.extMap) ∘ incl) x.1)
  rw [hfd]
  exact (hbij p0).1.comp hincl_inj

/-- **`body_transverse` from `cliffordTubularNhd 1` Quarter Normal Form** (avoids needing the
corner double point `0` itself to lie in `Set.range (S.whitney k).core`, since the seam of the
smooth outer collar cuts off a tiny neighborhood `r_e < ε_c / 8` around `0`). -/
private theorem swarmW04H_body_transverse_of_tubNhdNormalForm
    {r : M → HalfLine} {δ_geom δ_3 : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (S : Stage3CleanDualOutput P δ_3) {K' : Set M} (C : SmoothChart4D M K')
    (hR : 4 * C.scale < C.radius) (k : S.κ)
    (hQNF : Set.range (S.whitney k).core ∩ C.scaledEmbed '' DiffTop.cliffordTubularNhd 1 =
      C.scaledEmbed '' (DiffTop.ModelWhitneyQuarter ∩ DiffTop.cliffordTubularNhd 1))
    (hq_not_bdy : C.scaledEmbed (DiffTop.cliffordParam 1 (0, 0)) ∉ Set.range (S.b_W k).map) :
    ∃ x : ClosedD2, (S.whitney k).core x = C.scaledEmbed (DiffTop.cliffordParam 1 (0, 0)) ∧
      IsManifoldTransverseAt 4 (discCoreMap4D (S.whitney k))
        (fun u : Euc 2 => C.scaledEmbed (DiffTop.cliffordParam 1 (u 0, u 1))) x.1 0 := by
  let z₀ : Euc4 := DiffTop.cliffordParam 1 (0, 0)
  have hz₀_Q : z₀ ∈ DiffTop.ModelWhitneyQuarter := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [z₀, DiffTop.cliffordParam]
  have hz₀_tub : z₀ ∈ DiffTop.cliffordTubularNhd 1 := swarmW04H_cliffordParam_zero_mem_tubNhd
  have hz₀_ball4 : z₀ ∈ Metric.ball (0 : Euc4) 4 := close2_cliffordTubularNhd_one_subset_ball4 hz₀_tub
  have hmem : C.scaledEmbed z₀ ∈ Set.range (S.whitney k).core ∩
      C.scaledEmbed '' DiffTop.cliffordTubularNhd 1 := by
    rw [hQNF]; exact ⟨z₀, ⟨hz₀_Q, hz₀_tub⟩, rfl⟩
  obtain ⟨x, hx⟩ := hmem.1
  have hx_open : (x : Euc 2) ∈ OpenD2 := by
    by_contra hnot
    exact hq_not_bdy (hx ▸ swarmW03_core_mem_boundary_of_not_open (S.whitney k) x hnot)
  let invC : M → Euc4 := fun m => C.scale⁻¹ • (C.e m - C.center)
  have h4lt : (4 : ℝ) < C.radius / C.scale := (lt_div_iff₀ C.scale_pos).mpr hR
  have hB4_sub : Metric.ball (0 : Euc4) 4 ⊆ Metric.ball (0 : Euc4) (C.radius / C.scale) :=
    Metric.ball_subset_ball h4lt.le
  have hinv_left : ∀ z ∈ Metric.ball (0 : Euc4) 4, invC (C.scaledEmbed z) = z := fun z hz => by
    have haff : C.scaledAffine z ∈ C.e.target :=
      C.closedBall_subset_target (Metric.ball_subset_closedBall
        (C.scaledAffine_mem_ball_of_mem_ball (hB4_sub hz)))
    dsimp only [invC, SmoothChart4D.scaledEmbed]
    rw [C.e.right_inv haff]
    dsimp only [SmoothChart4D.scaledAffine]
    rw [add_sub_cancel_left, inv_smul_smul₀ C.scale_pos.ne']
  have hsrc : C.scaledEmbed z₀ ∈ C.e.source :=
    C.e.map_target (C.closedBall_subset_target (Metric.ball_subset_closedBall
      (C.scaledAffine_mem_ball_of_mem_ball (hB4_sub hz₀_ball4))))
  let γ : Euc 2 → Euc4 := fun u => DiffTop.cliffordParam 1 (u 0, u 1)
  have hγ_cd : ContDiff ℝ ∞ γ := by
    have hEq : γ = fun u : Euc 2 =>
        WithLp.toLp 2 ![Real.cos (u 0), Real.sin (u 0), Real.cos (u 1), Real.sin (u 1)] := by
      funext u; ext i; fin_cases i <;> simp [γ, DiffTop.cliffordParam]
    rw [hEq]
    have h0 : ContDiff ℝ ∞ (fun u : Euc 2 => u 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    have h1 : ContDiff ℝ ∞ (fun u : Euc 2 => u 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact Real.contDiff_cos.comp h0
    · exact Real.contDiff_sin.comp h0
    · exact Real.contDiff_cos.comp h1
    · exact Real.contDiff_sin.comp h1
  have hγ0 : γ 0 = z₀ := rfl
  have hC_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ C.scaledEmbed (Metric.ball (0 : Euc4) 4) :=
    (OpenChart4D_A4.ofSmoothChart4D C hR).smooth_on
  have hCγ_sm : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (C.scaledEmbed ∘ γ) 0 :=
    (hC_sm.contMDiffAt (Metric.isOpen_ball.mem_nhds (hγ0 ▸ hz₀_ball4))).comp 0 hγ_cd.contMDiff.contMDiffAt
  have hW_sm : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D (S.whitney k)) x.1 :=
    (swarmW03_contMDiff_discCoreMap4D (S.whitney k)).contMDiffAt
  have hW_eq : discCoreMap4D (S.whitney k) x.1 = C.scaledEmbed z₀ := (discCoreMap4D_eq_core _ x).trans hx
  refine ⟨x, hx, ?_⟩
  change IsManifoldTransverseAt 4 (discCoreMap4D (S.whitney k)) (C.scaledEmbed ∘ γ) x.1 0
  rw [isManifoldTransverseAt_iff_chart hW_sm hCγ_sm C.e_mem_atlas (hW_eq ▸ hsrc) (by simpa [hγ0] using hsrc)]
  let L_sc : Euc4 ≃L[ℝ] Euc4 := swarmW04HScaleCLE (inv_ne_zero C.scale_pos.ne')
  have hA_hfd (w : Euc4) : HasFDerivAt (fun t : Euc4 => C.scale⁻¹ • (t - C.center)) (L_sc : Euc4 →L[ℝ] Euc4) w := by
    have h2 : (C.scale⁻¹ • ContinuousLinearMap.id ℝ Euc4) = (L_sc : Euc4 →L[ℝ] Euc4) :=
      ContinuousLinearMap.ext fun _ => by simp [L_sc, swarmW04HScaleCLE]
    rw [← h2]
    exact ((hasFDerivAt_id w).sub_const C.center).const_smul C.scale⁻¹
  have he_sm : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ C.e (C.scaledEmbed z₀) :=
    (contMDiffOn_of_mem_maximalAtlas C.e_mem_atlas).contMDiffAt (C.e.open_source.mem_nhds hsrc)
  have heW_diff : DifferentiableAt ℝ (C.e ∘ discCoreMap4D (S.whitney k)) x.1 :=
    (contMDiffAt_iff_contDiffAt.mp ((hW_eq ▸ he_sm).comp x.1 hW_sm)).differentiableAt (by simp)
  have heγ_diff : DifferentiableAt ℝ (C.e ∘ (C.scaledEmbed ∘ γ)) 0 := by
    have he_sm' : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ C.e ((C.scaledEmbed ∘ γ) 0) := by
      simpa [hγ0] using he_sm
    exact (contMDiffAt_iff_contDiffAt.mp (he_sm'.comp 0 hCγ_sm)).differentiableAt (by simp)
  have hev_γ : invC ∘ (C.scaledEmbed ∘ γ) =ᶠ[𝓝 (0 : Euc 2)] γ := by
    filter_upwards [(Metric.isOpen_ball.preimage hγ_cd.continuous).mem_nhds (hγ0 ▸ hz₀_ball4)] with u hu
    exact hinv_left (γ u) hu
  have hγ_e0 : fderiv ℝ γ 0 (EuclideanSpace.single 0 1) = WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0] := by
    apply swarmW04H_fderiv_single_of_hasDerivAt (hγ_cd.differentiable (by simp) 0) 0
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_pi.mpr fun i => ?_)
    fin_cases i
    · have hEq : (fun t : ℝ => (γ (0 + t • EuclideanSpace.single 0 1)) 0) = Real.cos := by
        funext t; simp [γ, DiffTop.cliffordParam, EuclideanSpace.single]
      change HasDerivAt (fun t : ℝ => (γ (0 + t • EuclideanSpace.single 0 1)) 0) 0 0
      rw [hEq]; simpa using Real.hasDerivAt_cos 0
    · have hEq : (fun t : ℝ => (γ (0 + t • EuclideanSpace.single 0 1)) 1) = Real.sin := by
        funext t; simp [γ, DiffTop.cliffordParam, EuclideanSpace.single]
      change HasDerivAt (fun t : ℝ => (γ (0 + t • EuclideanSpace.single 0 1)) 1) 1 0
      rw [hEq]; simpa using Real.hasDerivAt_sin 0
    · have hEq : (fun t : ℝ => (γ (0 + t • EuclideanSpace.single 0 1)) 2) = fun _ => 1 := by
        funext t; simp [γ, DiffTop.cliffordParam, EuclideanSpace.single]
      change HasDerivAt (fun t : ℝ => (γ (0 + t • EuclideanSpace.single 0 1)) 2) 0 0
      rw [hEq]; exact hasDerivAt_const 0 1
    · have hEq : (fun t : ℝ => (γ (0 + t • EuclideanSpace.single 0 1)) 3) = fun _ => 0 := by
        funext t; simp [γ, DiffTop.cliffordParam, EuclideanSpace.single]
      change HasDerivAt (fun t : ℝ => (γ (0 + t • EuclideanSpace.single 0 1)) 3) 0 0
      rw [hEq]; exact hasDerivAt_const 0 0
  have hγ_e1 : fderiv ℝ γ 0 (EuclideanSpace.single 1 1) = WithLp.toLp 2 ![(0 : ℝ), 0, 0, 1] := by
    apply swarmW04H_fderiv_single_of_hasDerivAt (hγ_cd.differentiable (by simp) 0) 1
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_pi.mpr fun i => ?_)
    fin_cases i
    · have hEq : (fun t : ℝ => (γ (0 + t • EuclideanSpace.single 1 1)) 0) = fun _ => 1 := by
        funext t; simp [γ, DiffTop.cliffordParam, EuclideanSpace.single]
      change HasDerivAt (fun t : ℝ => (γ (0 + t • EuclideanSpace.single 1 1)) 0) 0 0
      rw [hEq]; exact hasDerivAt_const 0 1
    · have hEq : (fun t : ℝ => (γ (0 + t • EuclideanSpace.single 1 1)) 1) = fun _ => 0 := by
        funext t; simp [γ, DiffTop.cliffordParam, EuclideanSpace.single]
      change HasDerivAt (fun t : ℝ => (γ (0 + t • EuclideanSpace.single 1 1)) 1) 0 0
      rw [hEq]; exact hasDerivAt_const 0 0
    · have hEq : (fun t : ℝ => (γ (0 + t • EuclideanSpace.single 1 1)) 2) = Real.cos := by
        funext t; simp [γ, DiffTop.cliffordParam, EuclideanSpace.single]
      change HasDerivAt (fun t : ℝ => (γ (0 + t • EuclideanSpace.single 1 1)) 2) 0 0
      rw [hEq]; simpa using Real.hasDerivAt_cos 0
    · have hEq : (fun t : ℝ => (γ (0 + t • EuclideanSpace.single 1 1)) 3) = Real.sin := by
        funext t; simp [γ, DiffTop.cliffordParam, EuclideanSpace.single]
      change HasDerivAt (fun t : ℝ => (γ (0 + t • EuclideanSpace.single 1 1)) 3) 1 0
      rw [hEq]; simpa using Real.hasDerivAt_sin 0
  have hγ_rng : LinearMap.range (fderiv ℝ (invC ∘ (C.scaledEmbed ∘ γ)) 0).toLinearMap =
      swarmW04HSubspace13 := by
    rw [hev_γ.fderiv_eq]
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      have hv : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
        ext i; fin_cases i <;> simp [EuclideanSpace.single]
      rw [hv, map_add, map_smul, map_smul]
      change (v 0 • fderiv ℝ γ 0 (EuclideanSpace.single 0 1) +
        v 1 • fderiv ℝ γ 0 (EuclideanSpace.single 1 1)) ∈ swarmW04HSubspace13
      rw [hγ_e0, hγ_e1]
      exact ⟨by simp, by simp⟩
    · intro w hw
      refine ⟨WithLp.toLp 2 ![w 1, w 3], ?_⟩
      have hv : (WithLp.toLp 2 ![w 1, w 3] : Euc 2) =
          w 1 • EuclideanSpace.single 0 1 + w 3 • EuclideanSpace.single 1 1 := by
        ext i; fin_cases i <;> simp [EuclideanSpace.single]
      change fderiv ℝ γ 0 (WithLp.toLp 2 ![w 1, w 3]) = w
      rw [hv, map_add, map_smul, map_smul, hγ_e0, hγ_e1]
      ext i; fin_cases i <;> simp [hw.1, hw.2]
  have hW_inv_inj : Function.Injective (fderiv ℝ (invC ∘ discCoreMap4D (S.whitney k)) x.1) := by
    have hinj_c := swarmW04H_discCoreMap_inj_fderiv (S.whitney k) (S.whitney_bij_fderiv k) x
    let c := chartAt Euc4 (discCoreMap4D (S.whitney k) x.1)
    have hc_max := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (discCoreMap4D (S.whitney k) x.1)
    have hc_src : discCoreMap4D (S.whitney k) x.1 ∈ c.source := mem_chart_source Euc4 _
    have he_src : discCoreMap4D (S.whitney k) x.1 ∈ C.e.source := hW_eq ▸ hsrc
    have ht_cd : ContDiffAt ℝ ∞ (c ∘ C.e.symm) (C.e (discCoreMap4D (S.whitney k) x.1)) := by
      have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ C.e.symm (C.e (discCoreMap4D (S.whitney k) x.1)) :=
        (contMDiffOn_symm_of_mem_maximalAtlas C.e_mem_atlas).contMDiffAt
          (C.e.open_target.mem_nhds (C.e.map_source he_src))
      have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ c (C.e.symm (C.e (discCoreMap4D (S.whitney k) x.1))) := by
        rw [C.e.left_inv he_src]
        exact (contMDiffOn_of_mem_maximalAtlas hc_max).contMDiffAt (c.open_source.mem_nhds hc_src)
      exact contMDiffAt_iff_contDiffAt.mp (h2.comp _ h1)
    have hev : c ∘ discCoreMap4D (S.whitney k) =ᶠ[𝓝 x.1]
        (c ∘ C.e.symm) ∘ (C.e ∘ discCoreMap4D (S.whitney k)) := by
      filter_upwards [hW_sm.continuousAt.preimage_mem_nhds (C.e.open_source.mem_nhds he_src)] with u hu
      change c (discCoreMap4D (S.whitney k) u) = c (C.e.symm (C.e (discCoreMap4D (S.whitney k) u)))
      rw [C.e.left_inv hu]
    have hfd_c : fderiv ℝ (c ∘ discCoreMap4D (S.whitney k)) x.1 =
        (fderiv ℝ (c ∘ C.e.symm) (C.e (discCoreMap4D (S.whitney k) x.1))).comp
          (fderiv ℝ (C.e ∘ discCoreMap4D (S.whitney k)) x.1) := by
      rw [hev.fderiv_eq]
      exact ((ht_cd.differentiableAt (by simp)).hasFDerivAt.comp x.1 heW_diff.hasFDerivAt).fderiv
    have hce_inj : Function.Injective (fderiv ℝ (C.e ∘ discCoreMap4D (S.whitney k)) x.1) := by
      intro u₁ u₂ hu; apply hinj_c; rw [hfd_c]
      exact congrArg (fderiv ℝ (c ∘ C.e.symm) (C.e (discCoreMap4D (S.whitney k) x.1))) hu
    have hfd_inv : fderiv ℝ (invC ∘ discCoreMap4D (S.whitney k)) x.1 =
        (L_sc : Euc4 →L[ℝ] Euc4).comp (fderiv ℝ (C.e ∘ discCoreMap4D (S.whitney k)) x.1) :=
      ((hA_hfd (C.e (discCoreMap4D (S.whitney k) x.1))).comp x.1 heW_diff.hasFDerivAt).fderiv
    rw [hfd_inv]; exact L_sc.injective.comp hce_inj
  have hW_rng : LinearMap.range (fderiv ℝ (invC ∘ discCoreMap4D (S.whitney k)) x.1).toLinearMap =
      swarmW04HSubspace02 := by
    have hinv_diff : DifferentiableAt ℝ (invC ∘ discCoreMap4D (S.whitney k)) x.1 :=
      ((hA_hfd (C.e (discCoreMap4D (S.whitney k) x.1))).comp x.1 heW_diff.hasFDerivAt).differentiableAt
    have hopen_tub : IsOpen (C.scaledEmbed '' DiffTop.cliffordTubularNhd 1) :=
      C.scaledEmbed_isOpen_of_subset_ball (DiffTop.isOpen_cliffordTubularNhd 1)
        (close2_cliffordTubularNhd_one_subset_ball4.trans hB4_sub)
    have hW_sub : ∀ᶠ u in 𝓝 x.1, ∃ z ∈ Metric.ball (0 : Euc4) 4,
        discCoreMap4D (S.whitney k) u = C.scaledEmbed z ∧ z - z₀ ∈ swarmW04HSubspace02 := by
      have hnhds := hW_sm.continuousAt.preimage_mem_nhds
        (hopen_tub.mem_nhds (hW_eq ▸ ⟨z₀, hz₀_tub, rfl⟩))
      filter_upwards [Filter.inter_mem (Metric.isOpen_ball.mem_nhds hx_open) hnhds] with u ⟨hu_open, z, hztub, huz⟩
      have hu_cl : u ∈ ClosedD2 := Metric.ball_subset_closedBall hu_open
      have hmemQ : C.scaledEmbed z ∈ Set.range (S.whitney k).core ∩
          C.scaledEmbed '' DiffTop.cliffordTubularNhd 1 :=
        ⟨⟨⟨u, hu_cl⟩, (discCoreMap4D_eq_core _ ⟨u, hu_cl⟩).symm.trans huz.symm⟩, ⟨z, hztub, rfl⟩⟩
      rw [hQNF] at hmemQ
      obtain ⟨w, ⟨hwQ, hwtub⟩, hwz⟩ := hmemQ
      have hzw : z = w := C.scaledEmbed_injOn hR.le
        (Metric.ball_subset_closedBall (close2_cliffordTubularNhd_one_subset_ball4 hztub))
        (Metric.ball_subset_closedBall (close2_cliffordTubularNhd_one_subset_ball4 hwtub)) hwz.symm
      refine ⟨w, close2_cliffordTubularNhd_one_subset_ball4 hwtub, hzw ▸ huz.symm, ?_⟩
      change (w - z₀) 1 = 0 ∧ (w - z₀) 3 = 0
      simp [hwQ.2.1, hwQ.2.2.2, hz₀_Q.2.1, hz₀_Q.2.2.2]
    have hle : LinearMap.range (fderiv ℝ (invC ∘ discCoreMap4D (S.whitney k)) x.1).toLinearMap ≤
        swarmW04HSubspace02 := by
      rintro _ ⟨v, rfl⟩
      have hV_cl : IsClosed (swarmW04HSubspace02 : Set Euc4) :=
        Submodule.closed_of_finiteDimensional swarmW04HSubspace02
      have hline : HasDerivAt (fun t : ℝ => invC (discCoreMap4D (S.whitney k) (x.1 + t • v)))
          (fderiv ℝ (invC ∘ discCoreMap4D (S.whitney k)) x.1 v) 0 := by
        have hg : HasDerivAt (fun t : ℝ => x.1 + t • v) v 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x.1
        have h0 : x.1 + (0 : ℝ) • v = x.1 := by simp
        have hd0 : HasFDerivAt (invC ∘ discCoreMap4D (S.whitney k))
            (fderiv ℝ (invC ∘ discCoreMap4D (S.whitney k)) x.1) (x.1 + (0 : ℝ) • v) := by
          rw [h0]; exact hinv_diff.hasFDerivAt
        exact hd0.comp_hasDerivAt 0 hg
      have hslope := hline.tendsto_slope_zero
      have h0val : invC (discCoreMap4D (S.whitney k) (x.1 + (0 : ℝ) • v)) = z₀ := by
        simp [hW_eq, hinv_left z₀ hz₀_ball4]
      have hev_V : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ),
          t⁻¹ • (invC (discCoreMap4D (S.whitney k) (x.1 + t • v)) - z₀) ∈ (swarmW04HSubspace02 : Set Euc4) := by
        have hcont_l : ContinuousAt (fun t : ℝ => x.1 + t • v) 0 :=
          (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
        have hmem_l : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
            ∃ z ∈ Metric.ball (0 : Euc4) 4, discCoreMap4D (S.whitney k) (x.1 + t • v) = C.scaledEmbed z ∧
              z - z₀ ∈ swarmW04HSubspace02 :=
          hcont_l.eventually (by dsimp only; rw [zero_smul, add_zero]; exact hW_sub)
        filter_upwards [nhdsWithin_le_nhds hmem_l] with t ⟨z, hz4, hWz, hzV⟩
        rw [hWz, hinv_left z hz4]
        exact swarmW04HSubspace02.smul_mem t⁻¹ hzV
      rw [h0val] at hslope
      simp only [zero_add] at hslope
      exact hV_cl.mem_of_tendsto hslope hev_V
    have hfin : Module.finrank ℝ (LinearMap.range (fderiv ℝ (invC ∘ discCoreMap4D (S.whitney k)) x.1).toLinearMap) = 2 := by
      rw [LinearMap.finrank_range_of_inj hW_inv_inj, finrank_euclideanSpace_fin]
    exact Submodule.eq_of_le_of_finrank_eq hle (by rw [hfin, swarmW04H_finrank_subspace02])
  have hfd_W : fderiv ℝ (invC ∘ discCoreMap4D (S.whitney k)) x.1 =
      (L_sc : Euc4 →L[ℝ] Euc4).comp (fderiv ℝ (C.e ∘ discCoreMap4D (S.whitney k)) x.1) :=
    ((hA_hfd (C.e (discCoreMap4D (S.whitney k) x.1))).comp x.1 heW_diff.hasFDerivAt).fderiv
  have hfd_γ : fderiv ℝ (invC ∘ (C.scaledEmbed ∘ γ)) 0 =
      (L_sc : Euc4 →L[ℝ] Euc4).comp (fderiv ℝ (C.e ∘ (C.scaledEmbed ∘ γ)) 0) :=
    ((hA_hfd (C.e ((C.scaledEmbed ∘ γ) 0))).comp 0 heγ_diff.hasFDerivAt).fderiv
  intro _
  have hmap_top : Submodule.map (L_sc : Euc4 →ₗ[ℝ] Euc4)
      (LinearMap.range (fderiv ℝ (C.e ∘ discCoreMap4D (S.whitney k)) x.1).toLinearMap ⊔
        LinearMap.range (fderiv ℝ (C.e ∘ (C.scaledEmbed ∘ γ)) 0).toLinearMap) = ⊤ := by
    rw [Submodule.map_sup, ← LinearMap.range_comp, ← LinearMap.range_comp]
    change LinearMap.range ((L_sc : Euc4 →L[ℝ] Euc4).comp (fderiv ℝ (C.e ∘ discCoreMap4D (S.whitney k)) x.1)).toLinearMap ⊔
      LinearMap.range ((L_sc : Euc4 →L[ℝ] Euc4).comp (fderiv ℝ (C.e ∘ (C.scaledEmbed ∘ γ)) 0)).toLinearMap = ⊤
    rw [← hfd_W, ← hfd_γ, hW_rng, hγ_rng, swarmW04H_sup_02_13]
  refine eq_top_iff.mpr fun w _ => ?_
  have hw : (L_sc : Euc4 →ₗ[ℝ] Euc4) w ∈ Submodule.map (L_sc : Euc4 →ₗ[ℝ] Euc4)
      (LinearMap.range (fderiv ℝ (C.e ∘ discCoreMap4D (S.whitney k)) x.1).toLinearMap ⊔
        LinearMap.range (fderiv ℝ (C.e ∘ (C.scaledEmbed ∘ γ)) 0).toLinearMap) := by
    rw [hmap_top]; trivial
  obtain ⟨u, hu, huw⟩ := hw
  exact (L_sc.injective huw) ▸ hu

end Helpers

/-! ## Section 2: Shrunk Collar-Corner-Excision Setup on `SwarmW04H2CleanCrossFamily` -/

section SetupAndAssembly

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Bundled shrunk collar/corner family and pullback isolation margins attached to a
`SwarmW04H2CleanCrossFamily A`. -/
private structure SwarmW04HCollarCornerSetup
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (C : SwarmW04H2CleanCrossFamily A) where
  ρ' : C.F.D.κ → ℝ
  ρ_inj : C.F.D.κ → ℝ
  δ_own : C.F.D.κ → ℝ
  δ_for : C.F.D.κ → ℝ
  ρ_tw_safe : C.F.D.κ → ℝ
  W' : ∀ k : C.F.D.κ, FramedWhitneyDiscOnCollar4D r
    (p1aPreparedDiscWhitneyRadius (stage4PieceRadius_A3 η_fill))
    (K ∪ ⋃ i, Set.range (P.boundary i).map) (ρ' k) (C.F.Φ_col k)
  item : ∀ k : C.F.D.κ, Close2CollarCornerItem C.F.D k (C.F.N k) (ρ' k) (C.F.Φ_col k) (W' k)
  hW'_m : ∀ k, (W' k).m = (C.F.W k).m
  hW'_Ψ : ∀ k, (W' k).Ψ_W = (C.F.W k).Ψ_W
  hρ'_pos : ∀ k, 0 < ρ' k
  hρ'_le_ρc : ∀ k, ρ' k ≤ C.F.ρ_c k
  hρ'_le_ρcl : ∀ k, ρ' k ≤ C.F.ρ_cl k
  hρ'_le_rtop : ∀ k, ρ' k ≤ C.r_top k
  hρ'_le_c : ∀ k, ρ' k ≤ C.F.c k
  hρ'_le_own : ∀ k, ρ' k ≤ δ_own k
  hρ'_le_for : ∀ k, ρ' k ≤ δ_for k
  hρ'_le_tw : ∀ k, ρ' k ≤ ρ_tw_safe k
  hρ_inj_pos : ∀ k, 0 < ρ_inj k
  hρ_inj_le_top : ∀ k, ρ_inj k ≤ C.r_top k
  htw_inj_big : ∀ k, Set.InjOn (topTwistDiffeo (C.F.W k).m) (Metric.thickening (ρ_inj k) parabLensBdry4D)
  htw_safe_own : ∀ k, Set.MapsTo (topTwistDiffeo (C.F.W k).m)
    (Metric.thickening (ρ_tw_safe k) parabLensBdry4D) (Metric.thickening (δ_own k) parabLensBdry4D)
  htw_safe_for : ∀ k, Set.MapsTo (topTwistDiffeo (C.F.W k).m)
    (Metric.thickening (ρ_tw_safe k) parabLensBdry4D) (Metric.thickening (δ_for k) parabLensBdry4D)
  htw_safe_cl : ∀ k, Set.MapsTo (topTwistDiffeo (C.F.W k).m)
    (Metric.thickening (ρ_tw_safe k) parabLensBdry4D) (Metric.thickening (C.F.ρ_cl k) parabLensBdry4D)
  htw_safe_inv : ∀ k, ∀ z ∈ Metric.thickening (ρ_tw_safe k) parabLensBdry4D,
    topTwistDiffeo (-(C.F.W k).m) (topTwistDiffeo (C.F.W k).m z) = z
  hρ_tw_le_inj : ∀ k, ρ_tw_safe k ≤ ρ_inj k
  hOwn_pullback : ∀ k, ∀ p ∈ parabLens2D, ∀ w ∈ Metric.thickening (δ_own k) parabLensBdry4D,
    C.Ψ k (swarmW04LensLift p) = C.F.Φ_col k w →
    p ∈ Metric.thickening (ρ_inj k) parabLensBdry2D ∧
      topTwistDiffeo (C.F.W k).m (swarmW04LensLift p) = w
  hFor_disj : ∀ k l, l ≠ k →
    Disjoint (C.F.Φ_col k '' Metric.thickening (δ_for k) parabLensBdry4D)
      ((fun p => C.Ψ l (swarmW04LensLift p)) '' parabLens2D)
  hPt_eq : ∀ k (s : Bool),
    C.F.Φ_col k (mkEuc4 0 (if s then 1 else -1) 0 0) =
      (A.F (C.F.D.pair k).firstDisc).core ((C.F.D.pair k).firstPoint s)

private lemma swarmW04H_exists_margins
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (C : SwarmW04H2CleanCrossFamily A) :
    ∃ (ρ_inj δ_own δ_for : C.F.D.κ → ℝ),
      (∀ k, 0 < ρ_inj k) ∧
      (∀ k, ρ_inj k ≤ C.r_top k) ∧
      (∀ k, Set.InjOn (topTwistDiffeo (C.F.W k).m) (Metric.thickening (ρ_inj k) parabLensBdry4D)) ∧
      (∀ k, 0 < δ_own k) ∧ (∀ k, δ_own k ≤ C.F.ρ_cl k) ∧
      (∀ k, 0 < δ_for k) ∧ (∀ k, δ_for k ≤ C.F.ρ_cl k) ∧
      (∀ k, ∀ p ∈ parabLens2D, ∀ w ∈ Metric.thickening (δ_own k) parabLensBdry4D,
        C.Ψ k (swarmW04LensLift p) = C.F.Φ_col k w →
        p ∈ Metric.thickening (ρ_inj k) parabLensBdry2D ∧
          topTwistDiffeo (C.F.W k).m (swarmW04LensLift p) = w) ∧
      (∀ k l, l ≠ k →
        Disjoint (C.F.Φ_col k '' Metric.thickening (δ_for k) parabLensBdry4D)
          ((fun p => C.Ψ l (swarmW04LensLift p)) '' parabLens2D)) := by
  classical
  let F := C.F
  have hbdry_obs : ∀ k, ∀ z ∈ parabLensBdry4D, F.Φ_col k z ∈ stage3WhitneyObstacle P A.F := by
    intro k z hz
    rw [F.clean_sheets k z (Metric.self_subset_thickening (F.ρ_cl_pos k) parabLensBdry4D hz)]
    rcases hz.2.2.2 with hF | hG
    · left; refine ⟨WithLp.toLp 2 ![z 1, 0], ?_⟩
      ext i; fin_cases i <;> simp [parabSheetF, hz.1, hz.2.1, hF]
    · right; refine ⟨WithLp.toLp 2 ![0, z 1], ?_⟩
      ext i; fin_cases i <;> simp [parabSheetG, hz.1, hz.2.1, hG]
  have hnot_int_bdry : ∀ p ∈ parabLens2D, p ∉ parabLensInt2D → p ∈ parabLensBdry2D := by
    intro p hp hni
    refine ⟨hp.1, ?_⟩
    by_contra hnot; push Not at hnot
    have h1 : p 0 ^ 2 - 1 < p 1 := lt_of_le_of_ne hp.2.1 (Ne.symm hnot.1)
    have h2 : p 1 < 1 - p 0 ^ 2 := lt_of_le_of_ne hp.2.2 hnot.2
    have h0 : |p 0| < 1 := by
      have : p 0 ^ 2 < 1 := by linarith
      rw [← sq_abs] at this; nlinarith [abs_nonneg (p 0)]
    exact hni ⟨h0, h1, h2⟩
  have hcore_cpt : ∀ k, IsCompact ((fun p => C.Ψ k (swarmW04LensLift p)) '' parabLens2D) := fun k =>
    isCompact_parabLens2D.image_of_continuousOn
      ((C.contMDiffOn_Ψ k).continuousOn.comp swarmW04_contDiff_lensLift.continuous.continuousOn
        fun p hp => Metric.self_subset_thickening (C.hrW_pos k) parabLens4D
          ⟨rfl, rfl, hp.1, hp.2.1, hp.2.2⟩)
  have hper : ∀ k : F.D.κ, ∃ ρi δo δf : ℝ,
      0 < ρi ∧ ρi ≤ C.r_top k ∧
      Set.InjOn (topTwistDiffeo (F.W k).m) (Metric.thickening ρi parabLensBdry4D) ∧
      0 < δo ∧ δo ≤ F.ρ_cl k ∧
      0 < δf ∧ δf ≤ F.ρ_cl k ∧
      (∀ p ∈ parabLens2D, ∀ w ∈ Metric.thickening δo parabLensBdry4D,
        C.Ψ k (swarmW04LensLift p) = F.Φ_col k w →
        p ∈ Metric.thickening ρi parabLensBdry2D ∧
          topTwistDiffeo (F.W k).m (swarmW04LensLift p) = w) ∧
      (∀ l : F.D.κ, l ≠ k →
        Disjoint (F.Φ_col k '' Metric.thickening δf parabLensBdry4D)
          ((fun p => C.Ψ l (swarmW04LensLift p)) '' parabLens2D)) := by
    intro k
    have h0 : 0 < min (F.ρ_cl k) (1 / 8) := lt_min (F.ρ_cl_pos k) (by norm_num)
    have h1 : min (F.ρ_cl k) (1 / 8) < 1 / 4 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    obtain ⟨ρ', hρ'0, _, hm, _, hj⟩ := topTwistDiffeo_inv_on_thickening (F.W k).m h0 h1
    let ρi : ℝ := min (C.r_top k) ρ'
    have hρi0 : 0 < ρi := lt_min (C.hrtop_pos k) hρ'0
    have hρi_top : ρi ≤ C.r_top k := min_le_left _ _
    have hρi_ρ' : ρi ≤ ρ' := min_le_right _ _
    have htw_cl : ∀ z ∈ Metric.thickening ρi parabLensBdry4D,
        topTwistDiffeo (F.W k).m z ∈ Metric.thickening (F.ρ_cl k) parabLensBdry4D := fun z hz =>
      Metric.thickening_mono (min_le_left _ _) parabLensBdry4D
        (hm ⟨z, Metric.thickening_mono hρi_ρ' parabLensBdry4D hz, rfl⟩)
    -- Own deep-core margin `δo`
    let K_deep : Set (Euc 2) := parabLens2D \ Metric.thickening ρi parabLensBdry2D
    have hKd_cpt : IsCompact K_deep := isCompact_parabLens2D.diff Metric.isOpen_thickening
    have hOwn_cpt : IsCompact ((fun p => C.Ψ k (swarmW04LensLift p)) '' K_deep) :=
      hKd_cpt.image_of_continuousOn
        ((C.contMDiffOn_Ψ k).continuousOn.comp swarmW04_contDiff_lensLift.continuous.continuousOn
          fun p hp => Metric.self_subset_thickening (C.hrW_pos k) parabLens4D
            ⟨rfl, rfl, hp.1.1, hp.1.2.1, hp.1.2.2⟩)
    let Vo : Set Euc4 := Metric.thickening (F.ρ_cl k) parabLensBdry4D ∩
      F.Φ_col k ⁻¹' ((fun p => C.Ψ k (swarmW04LensLift p)) '' K_deep)ᶜ
    have hVo_open : IsOpen Vo :=
      ((F.Φ_smooth k).continuousOn.mono (Metric.thickening_mono (F.ρ_cl_le k) parabLensBdry4D)).isOpen_inter_preimage
        Metric.isOpen_thickening hOwn_cpt.isClosed.isOpen_compl
    have hbd_Vo : parabLensBdry4D ⊆ Vo := by
      intro z hz
      refine ⟨Metric.self_subset_thickening (F.ρ_cl_pos k) parabLensBdry4D hz, ?_⟩
      rintro ⟨p, ⟨hpL, hpNot⟩, hpEq⟩
      have hpInt : p ∈ parabLensInt2D := by
        by_contra hni
        exact hpNot (Metric.self_subset_thickening hρi0 parabLensBdry2D (hnot_int_bdry p hpL hni))
      dsimp only at hpEq
      exact C.clean_int k p hpInt (by rw [hpEq]; exact hbdry_obs k z hz)
    obtain ⟨δo_raw, hδo_raw0, hδo_sub⟩ :=
      isCompact_parabLensBdry4D.exists_thickening_subset_open hVo_open hbd_Vo
    let δo : ℝ := min δo_raw (F.ρ_cl k)
    have hδo0 : 0 < δo := lt_min hδo_raw0 (F.ρ_cl_pos k)
    have hδo_le : δo ≤ F.ρ_cl k := min_le_right _ _
    have hpb : ∀ p ∈ parabLens2D, ∀ w ∈ Metric.thickening δo parabLensBdry4D,
        C.Ψ k (swarmW04LensLift p) = F.Φ_col k w →
        p ∈ Metric.thickening ρi parabLensBdry2D ∧
          topTwistDiffeo (F.W k).m (swarmW04LensLift p) = w := by
      intro p hpL w hw hEq
      have hp_th : p ∈ Metric.thickening ρi parabLensBdry2D := by
        by_contra hnot
        exact (hδo_sub (Metric.thickening_mono (min_le_left _ _) parabLensBdry4D hw)).2
          ⟨p, ⟨hpL, hnot⟩, hEq⟩
      have hp4_th : swarmW04LensLift p ∈ Metric.thickening ρi parabLensBdry4D :=
        (swarmW04H2_lensLift_mem_thickening_bdry_iff p).mpr hp_th
      have hΨ_eq : C.Ψ k (swarmW04LensLift p) =
          F.Φ_col k (topTwistDiffeo (F.W k).m (swarmW04LensLift p)) := by
        rw [C.eq_orig_near_bdry k (swarmW04LensLift p)
              (Metric.thickening_mono hρi_top parabLensBdry4D hp4_th),
            (F.W k).eq_topTwist_near_bdry (swarmW04LensLift p)
              (Metric.thickening_mono (hρi_top.trans (C.hrtop_le_orig k)) parabLensBdry4D hp4_th)]
      rw [hΨ_eq] at hEq
      refine ⟨hp_th, F.Φ_inj k
        (Metric.thickening_mono (F.ρ_cl_le k) parabLensBdry4D (htw_cl _ hp4_th))
        (Metric.thickening_mono (hδo_le.trans (F.ρ_cl_le k)) parabLensBdry4D hw) hEq⟩
    -- Foreign-core margin `δf`
    let Bcl : Set Euc4 := Metric.cthickening (F.ρ_cl k / 2) parabLensBdry4D
    have hBcl_sub : Bcl ⊆ Metric.thickening (F.ρ_cl k) parabLensBdry4D :=
      Metric.cthickening_subset_thickening' (F.ρ_cl_pos k) (half_lt_self (F.ρ_cl_pos k)) parabLensBdry4D
    have hCk_cpt : IsCompact (F.Φ_col k '' Bcl) :=
      isCompact_parabLensBdry4D.cthickening.image_of_continuousOn
        ((F.Φ_smooth k).continuousOn.mono
          (hBcl_sub.trans (Metric.thickening_mono (F.ρ_cl_le k) parabLensBdry4D)))
    have hNear_fin : {l : F.D.κ | (C.Ψ l '' Metric.thickening (C.r_W l) parabLens4D ∩
        (F.Φ_col k '' Bcl)).Nonempty}.Finite :=
      C.lf.finite_nonempty_inter_compact hCk_cpt
    let ForU : Set M := ⋃ l ∈ hNear_fin.toFinset.erase k,
      (fun p => C.Ψ l (swarmW04LensLift p)) '' parabLens2D
    have hFor_cpt : IsCompact ForU :=
      (Finset.finite_toSet _).isCompact_biUnion fun l _ => hcore_cpt l
    let Vf : Set Euc4 := Metric.thickening (F.ρ_cl k) parabLensBdry4D ∩ F.Φ_col k ⁻¹' ForUᶜ
    have hVf_open : IsOpen Vf :=
      ((F.Φ_smooth k).continuousOn.mono (Metric.thickening_mono (F.ρ_cl_le k) parabLensBdry4D)).isOpen_inter_preimage
        Metric.isOpen_thickening hFor_cpt.isClosed.isOpen_compl
    have hbd_Vf : parabLensBdry4D ⊆ Vf := by
      intro z hz
      refine ⟨Metric.self_subset_thickening (F.ρ_cl_pos k) parabLensBdry4D hz, ?_⟩
      intro hmem
      obtain ⟨l, hl_in, p, hpL, hpEq⟩ := mem_iUnion₂.mp hmem
      have hlk : l ≠ k := Finset.ne_of_mem_erase hl_in
      dsimp only at hpEq
      by_cases hpInt : p ∈ parabLensInt2D
      · exact C.clean_int l p hpInt (by rw [hpEq]; exact hbdry_obs k z hz)
      · have hpB : p ∈ parabLensBdry2D := hnot_int_bdry p hpL hpInt
        have hlift_b : swarmW04LensLift p ∈ parabLensBdry4D := ⟨rfl, rfl, hpB.1, hpB.2⟩
        have h0l : 0 < min (F.ρ_cl l) (1 / 8) := lt_min (F.ρ_cl_pos l) (by norm_num)
        have h1l : min (F.ρ_cl l) (1 / 8) < 1 / 4 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
        obtain ⟨ρl', hρl'0, _, hml, _, _⟩ := topTwistDiffeo_inv_on_thickening (F.W l).m h0l h1l
        have hmem_Nl : C.Ψ l (swarmW04LensLift p) ∈ F.N l := by
          rw [C.eq_orig_near_bdry l (swarmW04LensLift p)
                (Metric.self_subset_thickening (C.hrtop_pos l) parabLensBdry4D hlift_b),
              (F.W l).eq_topTwist_near_bdry (swarmW04LensLift p)
                (Metric.self_subset_thickening (F.W l).hrtop_pos parabLensBdry4D hlift_b)]
          exact interior_subset (F.Φ_sub l ⟨topTwistDiffeo (F.W l).m (swarmW04LensLift p),
            Metric.thickening_mono ((min_le_left _ _).trans (F.ρ_cl_le l)) parabLensBdry4D
              (hml ⟨swarmW04LensLift p,
                Metric.self_subset_thickening hρl'0 parabLensBdry4D hlift_b, rfl⟩), rfl⟩)
        have hmem_Nk : F.Φ_col k z ∈ F.N k :=
          interior_subset (F.Φ_sub k ⟨z, Metric.self_subset_thickening (F.ρ_c_pos k) parabLensBdry4D hz, rfl⟩)
        exact Set.disjoint_left.mp (F.N_pw hlk) hmem_Nl (by rw [hpEq]; exact hmem_Nk)
    obtain ⟨δf_raw, hδf_raw0, hδf_sub⟩ :=
      isCompact_parabLensBdry4D.exists_thickening_subset_open hVf_open hbd_Vf
    let δf : ℝ := min δf_raw (F.ρ_cl k / 2)
    have hδf0 : 0 < δf := lt_min hδf_raw0 (half_pos (F.ρ_cl_pos k))
    have hδf_le : δf ≤ F.ρ_cl k := (min_le_right _ _).trans (by linarith [F.ρ_cl_pos k])
    refine ⟨ρi, δo, δf, hρi0, hρi_top,
      hj.mono (Metric.thickening_mono hρi_ρ' parabLensBdry4D),
      hδo0, hδo_le, hδf0, hδf_le, hpb, fun l hlk => ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨p, hpL, hpEq⟩
    have hz_B : z ∈ Bcl :=
      Metric.thickening_subset_cthickening _ _
        (Metric.thickening_mono (min_le_right _ _) parabLensBdry4D hz)
    have hl_near : l ∈ hNear_fin.toFinset := by
      rw [hNear_fin.mem_toFinset]
      exact ⟨F.Φ_col k z, ⟨swarmW04LensLift p,
        Metric.self_subset_thickening (C.hrW_pos l) parabLens4D ⟨rfl, rfl, hpL.1, hpL.2.1, hpL.2.2⟩,
        hpEq⟩, ⟨z, hz_B, rfl⟩⟩
    exact (hδf_sub (Metric.thickening_mono (min_le_left _ _) parabLensBdry4D hz)).2
      (mem_iUnion₂.mpr ⟨l, Finset.mem_erase.mpr ⟨hlk, hl_near⟩, p, hpL, hpEq⟩)
  choose ρ_inj δ_own δ_for hρi0 hρi_top hj hδo0 hδo_le hδf0 hδf_le hpb hfd using hper
  exact ⟨ρ_inj, δ_own, δ_for, hρi0, hρi_top, hj, hδo0, hδo_le, hδf0, hδf_le, hpb, hfd⟩

set_option maxHeartbeats 800000 in
private theorem swarmW04H_exists_collarCornerSetup
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (C : SwarmW04H2CleanCrossFamily A) :
    Nonempty (SwarmW04HCollarCornerSetup C) := by
  classical
  let F := C.F
  obtain ⟨ρ_inj, δ_own, δ_for, hρi0, hρi_top, hj_big, hδo0, hδo_le, hδf0, hδf_le, hpb, hfd⟩ :=
    swarmW04H_exists_margins C
  have htw_safe_ex : ∀ k : F.D.κ, ∃ ρt : ℝ, 0 < ρt ∧ ρt ≤ ρ_inj k ∧
      Set.MapsTo (topTwistDiffeo (F.W k).m) (Metric.thickening ρt parabLensBdry4D)
        (Metric.thickening (δ_own k) parabLensBdry4D) ∧
      Set.MapsTo (topTwistDiffeo (F.W k).m) (Metric.thickening ρt parabLensBdry4D)
        (Metric.thickening (δ_for k) parabLensBdry4D) ∧
      Set.MapsTo (topTwistDiffeo (F.W k).m) (Metric.thickening ρt parabLensBdry4D)
        (Metric.thickening (F.ρ_cl k) parabLensBdry4D) ∧
      (∀ z ∈ Metric.thickening ρt parabLensBdry4D,
        topTwistDiffeo (-(F.W k).m) (topTwistDiffeo (F.W k).m z) = z) := by
    intro k
    let δs : ℝ := min (δ_own k) (min (δ_for k) (min (F.ρ_cl k) (1 / 8)))
    have hδs0 : 0 < δs := lt_min (hδo0 k) (lt_min (hδf0 k) (lt_min (F.ρ_cl_pos k) (by norm_num)))
    have hδs4 : δs < 1 / 4 :=
      lt_of_le_of_lt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) (by norm_num)
    obtain ⟨ρ0, hρ0_pos, _, hm, hi, _⟩ := topTwistDiffeo_inv_on_thickening (F.W k).m hδs0 hδs4
    let ρt : ℝ := min ρ0 (ρ_inj k)
    refine ⟨ρt, lt_min hρ0_pos (hρi0 k), min_le_right _ _,
      fun z hz => Metric.thickening_mono (min_le_left _ _) parabLensBdry4D
        (hm ⟨z, Metric.thickening_mono (min_le_left _ _) parabLensBdry4D hz, rfl⟩),
      fun z hz => Metric.thickening_mono ((min_le_right _ _).trans (min_le_left _ _)) parabLensBdry4D
        (hm ⟨z, Metric.thickening_mono (min_le_left _ _) parabLensBdry4D hz, rfl⟩),
      fun z hz => Metric.thickening_mono
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) parabLensBdry4D
        (hm ⟨z, Metric.thickening_mono (min_le_left _ _) parabLensBdry4D hz, rfl⟩),
      fun z hz => hi z (Metric.thickening_mono (min_le_left _ _) parabLensBdry4D hz)⟩
  choose ρ_tw_safe hρt0 hρt_inj htw_own htw_for htw_cl htw_inv using htw_safe_ex
  let ρ' (k : F.D.κ) : ℝ :=
    min (ρ_tw_safe k) (min (δ_own k) (min (δ_for k) (min (C.r_top k) (min (F.c k) (F.ρ_cl k)))))
  have hρ'_pos : ∀ k, 0 < ρ' k := fun k =>
    lt_min (hρt0 k) (lt_min (hδo0 k) (lt_min (hδf0 k)
      (lt_min (C.hrtop_pos k) (lt_min (F.c_pos k) (F.ρ_cl_pos k)))))
  have hρ'_le_tw : ∀ k, ρ' k ≤ ρ_tw_safe k := fun k => min_le_left _ _
  have hρ'_le_own : ∀ k, ρ' k ≤ δ_own k := fun k => (min_le_right _ _).trans (min_le_left _ _)
  have hρ'_le_for : ∀ k, ρ' k ≤ δ_for k := fun k =>
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρ'_le_rtop : ∀ k, ρ' k ≤ C.r_top k := fun k =>
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hρ'_le_c : ∀ k, ρ' k ≤ F.c k := fun k =>
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hρ'_le_ρcl : ∀ k, ρ' k ≤ F.ρ_cl k := fun k =>
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))
  have hρ'_le_ρc : ∀ k, ρ' k ≤ F.ρ_c k := fun k => (hρ'_le_ρcl k).trans (F.ρ_cl_le k)
  have hρ'_lt : ∀ k, ρ' k < 1 / 4 := fun k => lt_of_le_of_lt (hρ'_le_ρc k) (F.ρ_c_lt k)
  let W' : ∀ k : F.D.κ, FramedWhitneyDiscOnCollar4D r
      (p1aPreparedDiscWhitneyRadius (stage4PieceRadius_A3 η_fill))
      (K ∪ ⋃ i, Set.range (P.boundary i).map) (ρ' k) (F.Φ_col k) :=
    fun k => swarmW04HShrinkWhitneyOnCollar (F.W k) (hρ'_pos k) (hρ'_le_ρc k)
  have hitem_ex : ∀ k : F.D.κ,
      Nonempty (Close2CollarCornerItem F.D k (F.N k) (ρ' k) (F.Φ_col k) (W' k)) := fun k => by
    let r₀ : ℝ := ρ' k / 8
    have hr₀0 : 0 < r₀ := by positivity [hρ'_pos k]
    have hr₀4 : r₀ ≤ 1 / 4 := by dsimp only [r₀]; linarith [hρ'_lt k]
    have hbo_sub : boostParabOpen r₀ (1 / 4) ⊆ Metric.thickening (ρ' k) parabLensBdry4D :=
      (boostParabOpen_subset_thickening hr₀0 hr₀4 (by norm_num) le_rfl).trans
        (Metric.thickening_mono (by dsimp only [r₀]; linarith [hρ'_pos k]) parabLensBdry4D)
    exact exists_close2CollarCornerItem F.D k (F.orient k) (W' k)
      (F.N_small k) (F.N_avoid k) (hρ'_pos k) (hρ'_lt k)
      ((F.Φ_smooth k).mono (Metric.thickening_mono (hρ'_le_ρc k) parabLensBdry4D))
      ((F.Φ_inj k).mono (Metric.thickening_mono (hρ'_le_ρc k) parabLensBdry4D))
      (fun z hz => F.Φ_bij k z (Metric.thickening_mono (hρ'_le_ρc k) parabLensBdry4D hz))
      ((Set.image_mono (Metric.thickening_mono (hρ'_le_ρc k) parabLensBdry4D)).trans (F.Φ_sub k))
      (fun s t hs ht => F.Φ_F k s t (hs.trans (by linarith [hρ'_le_ρc k]))
        (lt_of_lt_of_le ht (by linarith [hρ'_le_ρc k])))
      (fun t s hs ht => F.Φ_G k t s (hs.trans (by linarith [hρ'_le_ρc k]))
        (lt_of_lt_of_le ht (by linarith [hρ'_le_ρc k])))
      hr₀0 hr₀4 hbo_sub
      (fun x hx => F.clean_sheets k x (Metric.thickening_mono (hρ'_le_ρcl k) parabLensBdry4D (hbo_sub hx)))
  let item : ∀ k : F.D.κ, Close2CollarCornerItem F.D k (F.N k) (ρ' k) (F.Φ_col k) (W' k) :=
    fun k => Classical.choice (hitem_ex k)
  have hPt_eq : ∀ k (s : Bool),
      F.Φ_col k (mkEuc4 0 (if s then 1 else -1) 0 0) =
        (A.F (F.D.pair k).firstDisc).core ((F.D.pair k).firstPoint s) := by
    intro k s
    let sval : ℝ := if s then 1 else -1
    have hpt : mkEuc4 0 sval 0 0 = parabSheetF (WithLp.toLp 2 ![sval, 0]) := by
      ext i; fin_cases i <;> cases s <;> simp [sval, parabSheetF]
    rw [hpt, F.Φ_F k sval 0 (by cases s <;> norm_num [sval] <;> linarith [F.ρ_c_pos k])
      (by rw [abs_zero]; positivity [F.ρ_c_pos k])]
    have hbase_eq : F.D.firstStripBase k (flipEuc2 (F.orient k) (WithLp.toLp 2 ![sval, (0 : ℝ)])) =
        ((F.D.sideParam k true (endParam s) : ClosedD2) : Euc 2) := by
      change F.D.stripMap k true (stage3ArcAffine (F.D.stripY k true) false
        (flipEuc2 (F.orient k) (WithLp.toLp 2 ![sval, (0 : ℝ)]))) =
        F.D.stripMap k true (stripLine (F.D.stripY k true) (endParam s))
      congr 1
      cases F.orient k <;> cases s <;> ext j <;> fin_cases j <;>
        simp [sval, stripLine, endParam, stage3ArcAffine, flipEuc2] <;> norm_num
    have hz : (WithLp.toLp 2 ![sval, (0 : ℝ), 0, 0] : Euc4) =
        euc2ProdToEuc4 (WithLp.toLp 2 ![sval, (0 : ℝ)], 0) := by
      ext j; fin_cases j <;> rfl
    have hori : F.D.orientedFirstStripMap k (F.orient k) (WithLp.toLp 2 ![sval, (0 : ℝ), 0, 0]) =
        (A.F (F.D.pair k).firstDisc).core (F.D.sideParam k true (endParam s)) := by
      unfold Stage3DiscWhitneyArcs_A4.orientedFirstStripMap Stage3DiscWhitneyArcs_A4.firstStripMap
        stage3StripBaseLift
      rw [hz]
      simp only [Function.comp_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
      have harg : euc2ProdToEuc4 (F.D.firstStripBase k (flipEuc2 (F.orient k) (WithLp.toLp 2 ![sval, (0 : ℝ)])), 0) =
          handleToEuc4 (F.D.sideParam k true (endParam s), ⟨0, mem_closedBall_self zero_le_one⟩) := by
        rw [hbase_eq]; rfl
      rw [harg]
      exact (A.F (F.D.pair k).firstDisc).extMap_eq _
    rw [hori, F.D.sideParam_end k true s]; rfl
  exact ⟨{
    ρ' := ρ'
    ρ_inj := ρ_inj
    δ_own := δ_own
    δ_for := δ_for
    ρ_tw_safe := ρ_tw_safe
    W' := W'
    item := item
    hW'_m := fun _ => rfl
    hW'_Ψ := fun _ => rfl
    hρ'_pos := hρ'_pos
    hρ'_le_ρc := hρ'_le_ρc
    hρ'_le_ρcl := hρ'_le_ρcl
    hρ'_le_rtop := hρ'_le_rtop
    hρ'_le_c := hρ'_le_c
    hρ'_le_own := hρ'_le_own
    hρ'_le_for := hρ'_le_for
    hρ'_le_tw := hρ'_le_tw
    hρ_inj_pos := hρi0
    hρ_inj_le_top := hρi_top
    htw_inj_big := hj_big
    htw_safe_own := htw_own
    htw_safe_for := htw_for
    htw_safe_cl := htw_cl
    htw_safe_inv := htw_inv
    hρ_tw_le_inj := hρt_inj
    hOwn_pullback := hpb
    hFor_disj := hfd
    hPt_eq := hPt_eq
  }⟩

/-! ## Section 3: Master Unconditional `SwarmW09Stage3Package` Theorem -/

set_option maxHeartbeats 1600000 in
/-- **UNCONDITIONAL Stage 3 Package (`SwarmW09Stage3Package`)**:
For every control radius `η_fill`, two-scale smooth DET input `P`, and piece-scale Casson
geometric datum `A`, constructs a complete `S3 : SwarmW09Stage3Package η_fill P` discharging
every framing pushout tube, twisted collar model match, relative collar excision, protected-band
clearance/injectivity, full family-wide `CrossGeneric_v4`, canonical lifted Clifford package, and
private hit room obligation while preserving all disc cores `(S3.S.F' i).core = (A.F i).core` and
dual sphere cores `(S3.S.G' i).core = (A.G i).core` verbatim! -/
theorem swarmW04H_exists_stage3Package
    (η_fill : ControlRadius)
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))) :
    ∃ S3 : SwarmW09Stage3Package η_fill P,
      (∀ i : ι, (S3.S.F' i).core = (A.F i).core) ∧
      (∀ i : ι, (S3.S.G' i).core = (A.G i).core) := by
  classical
  -- Step 1: Global clean `CrossGeneric_v4` lens family (`04H2`)
  obtain ⟨C⟩ := swarmW04H2_exists_cleanCrossFamily A
  let F := C.F
  -- Step 2: Shrunk clean corner, smooth twisted collar & relative excision family (`Close2_02` + `Close2_01D`)
  obtain ⟨Setup⟩ := swarmW04H_exists_collarCornerSetup C
  -- Direct accessors avoiding dependent casts (`Setup.fam.D = F.D` is definitional, extract explicitly)
  have hr_e_lt_ρ' : ∀ k : F.D.κ, (Setup.item k).r_e < Setup.ρ' k := fun k =>
    lt_of_lt_of_le (Setup.item k).hr_e_lt_corner
      (by linarith [(Setup.item k).hε_c_ρ, Setup.hρ'_pos k])
  have hr_e_le_rtop : ∀ k : F.D.κ, (Setup.item k).r_e ≤ C.r_top k := fun k =>
    (hr_e_lt_ρ' k).le.trans (Setup.hρ'_le_rtop k)
  have hr_e_le_rW : ∀ k : F.D.κ, (Setup.item k).r_e ≤ C.r_W k := fun k =>
    (hr_e_le_rtop k).trans (C.hrtop_le k)
  have hr_e_le_tw : ∀ k : F.D.κ, (Setup.item k).r_e ≤ Setup.ρ_tw_safe k := fun k =>
    (hr_e_lt_ρ' k).le.trans (Setup.hρ'_le_tw k)
  have h16ε_le_ρ' : ∀ k : F.D.κ, 16 * (Setup.item k).ε_c ≤ Setup.ρ' k := fun k => by
    linarith [(Setup.item k).hε_c_ρ, Setup.hρ'_pos k]
  have hCol_eq_Ψ : ∀ k : F.D.κ, ∀ z ∈ close2CollarDomain,
      (Setup.item k).collarExt z = C.Ψ k (close2CollarEmbed (Setup.item k).r_e z) := fun k z hz => by
    rw [(Setup.item k).collarExt_eq_W z hz, Setup.hW'_Ψ k]
    exact (C.eq_orig_near_bdry k (close2CollarEmbed (Setup.item k).r_e z)
      (Metric.thickening_mono (hr_e_le_rtop k) parabLensBdry4D
        (close2CollarEmbed_mem_thickening (Setup.item k).hr_e_pos (Setup.item k).hr_e_le hz))).symm
  -- Step 3: Band-matched clean Whitney discs (`bandStart = 7 / 16`)
  have hObs_closed : IsClosed (stage3WhitneyObstacle P A.F) :=
    P.isClosed_K_union_bdy.union (swarmW04E_isClosed_coreUnion A)
  have hWd_ex : ∀ k : F.D.κ, ∃ Wd : CInfFramedDisc (Setup.item k).b_W,
      (∀ x : ClosedD2, Wd.core x =
        C.Ψ k (swarmW04LensLift (swarmW04GCoreParam (Setup.item k).r_e x.1))) ∧
      (∀ p : StandardHandle, (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
        Wd.framing p = (Setup.item k).collarExt (euc2ProdToEuc4 ((1 / 2 : ℝ) • p.1.1, p.2.1))) ∧
      Set.range Wd.framing ⊆ C.Ψ k '' Metric.thickening (C.r_W k) parabLens4D ∧
      SwarmW04EDiscBij Wd := by
    intro k
    let r_e := (Setup.item k).r_e
    have hr0 := (Setup.item k).hr_e_pos
    have hr4 := (Setup.item k).hr_e_le
    let ext_pre : Euc4 → M := C.Ψ k ∘ swarmW04GHandleMap r_e
    have hmem_W : ∀ z : Euc4, swarmW04GHandleMap r_e z ∈ Metric.thickening (C.r_W k) parabLens4D :=
      fun z => Metric.thickening_mono (hr_e_le_rW k) parabLens4D
        (swarmW04G_handleMap_mem_thickening hr0 hr4 z)
    have hext_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ext_pre := fun z =>
      ((C.contMDiffOn_Ψ k).contMDiffAt (Metric.isOpen_thickening.mem_nhds (hmem_W z))).comp z
        (swarmW04G_contDiff_handleMap hr0 hr4).contMDiff.contMDiffAt
    have hext_bij : ∀ z ∈ swarmW04GHandleOmega,
        Function.Bijective (fderiv ℝ (chartAt Euc4 (ext_pre z) ∘ ext_pre) z) := fun z hz => by
      obtain ⟨hd, hb⟩ := swarmW04G_handleMap_bij hr0 hr4 hz
      exact swarmW04D_bij_comp
        ((C.contMDiffOn_Ψ k).contMDiffAt (Metric.isOpen_thickening.mem_nhds (hmem_W z)))
        (C.bij_fderiv_Ψ k _ (hmem_W z)) hd hb
    have hband_dom : ∀ p : StandardHandle, (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
        euc2ProdToEuc4 ((1 / 2 : ℝ) • p.1.1, p.2.1) ∈ close2CollarDomain := fun p hp => by
      refine ⟨?_, ?_, ?_⟩ <;> rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        linarith [norm_le_one_of_closedD2 p.1]
      · linarith [norm_le_one_of_closedD2 p.2]
    have hband_eq : ∀ p : StandardHandle, (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
        ext_pre (handleToEuc4 p) =
          (Setup.item k).collarExt (euc2ProdToEuc4 ((1 / 2 : ℝ) • p.1.1, p.2.1)) := fun p hp => by
      change C.Ψ k (swarmW04GHandleMap r_e (handleToEuc4 p)) = _
      rw [swarmW04G_handleMap_eq_lin (swarmW04G_handleToEuc4_mem_omega p)]
      unfold swarmW04GHandleMapLin
      rw [euc4ToEuc2Prod_handleToEuc4]
      exact (hCol_eq_Ψ k _ (hband_dom p hp)).symm
    let b_K : FramedDiskBoundary M K := {
      map := (Setup.item k).b_W.map
      isEmbedding := (Setup.item k).b_W.isEmbedding
      disjoint_obstacle := (Setup.item k).b_W.disjoint_obstacle.mono_right
        (Set.subset_union_left.trans Set.subset_union_left)
    }
    have hrange_pre : Set.range (fun p : StandardHandle => ext_pre (handleToEuc4 p)) ⊆
        C.Ψ k '' Metric.thickening (C.r_W k) parabLens4D := by
      rintro _ ⟨p, rfl⟩; exact ⟨swarmW04GHandleMap r_e (handleToEuc4 p), hmem_W _, rfl⟩
    let D_pre : CInfFramedDisc b_K := {
      framing := ⟨fun p => ext_pre (handleToEuc4 p),
        hext_sm.continuous.comp isEmbedding_handleToEuc4.continuous⟩
      agrees_boundary := fun p => by
        change ext_pre (handleToEuc4 p.1) = (Setup.item k).b_W.map p
        have hp1 : (7 / 16 : ℝ) ≤ ‖(p.1.1 : Euc 2)‖ := by
          rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num
        rw [hband_eq p.1 hp1]
        have hseam := (Setup.item k).outerCollar.seam_eq p
        rw [← (Setup.item k).collarExt_eq] at hseam
        exact hseam
      disjoint_K := (C.disj_K k).mono_left hrange_pre
      locally_injective := fun p => by
        obtain ⟨V, hVo, hpV, -, hVinj, -⟩ := exists_open_injOn_of_contMDiffOn_bijective_fderiv
          swarmW04G_isOpen_handleOmega hext_sm.contMDiffOn hext_bij
          swarmW04G_isOpen_handleOmega subset_rfl (swarmW04G_handleToEuc4_mem_omega p)
        exact ⟨handleToEuc4 ⁻¹' V,
          isEmbedding_handleToEuc4.continuous.continuousAt.preimage_mem_nhds (hVo.mem_nhds hpV),
          fun q₁ h₁ q₂ h₂ h => isEmbedding_handleToEuc4.injective (hVinj h₁ h₂ h)⟩
      extMap := ext_pre
      contMDiff_extMap := hext_sm
      extMap_eq := fun _ => rfl
    }
    have hDpre_core : ∀ x : ClosedD2,
        D_pre.core x = C.Ψ k (swarmW04LensLift (swarmW04GCoreParam r_e x.1)) := fun x => by
      change C.Ψ k (swarmW04GHandleMap r_e (euc2ProdToEuc4 ((x : Euc 2), 0))) = _
      rw [swarmW04G_handleMap_core (norm_le_one_of_closedD2 x)]
    have hcore_av : ∀ x : ClosedD2, ‖(x : Euc 2)‖ ≤ 7 / 16 →
        D_pre.core x ∉ stage3WhitneyObstacle P A.F := fun x _ => by
      rw [hDpre_core x]
      exact C.clean_int k _ (swarmW04G_coreParam_mem_intLens hr0 hr4 (norm_le_one_of_closedD2 x))
    have hband_av : ∀ p : StandardHandle, (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
        D_pre.framing p ∉ stage3WhitneyObstacle P A.F := fun p hp => by
      change ext_pre (handleToEuc4 p) ∉ stage3WhitneyObstacle P A.F
      rw [hband_eq p hp, (Setup.item k).collarExt_obstacle_iff _ (hband_dom p hp)]
      refine close2CollarEmbed_inner_disj_sheets hr0 hr4 ?_
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith [norm_le_one_of_closedD2 p.1]
    obtain ⟨D_th, hDth_core, hDth_band, hDth_rng, hDth_bij, hDth_disj⟩ :=
      swarmW04H2_thin_disc_interior D_pre (fun p => hext_bij _ (swarmW04G_handleToEuc4_mem_omega p))
        (R := 7 / 16) (by norm_num) (by norm_num) hObs_closed hcore_av hband_av
    let Wd : CInfFramedDisc (Setup.item k).b_W := {
      framing := D_th.framing
      agrees_boundary := D_th.agrees_boundary
      disjoint_K := hDth_disj
      locally_injective := D_th.locally_injective
      extMap := D_th.extMap
      contMDiff_extMap := D_th.contMDiff_extMap
      extMap_eq := D_th.extMap_eq
    }
    exact ⟨Wd,
      fun x => by change D_th.core x = _; rw [hDth_core]; exact hDpre_core x,
      fun p hp => by change D_th.framing p = _; rw [hDth_band p hp]; exact hband_eq p hp,
      hDth_rng.trans hrange_pre, hDth_bij⟩
  choose Wd hWd_core hWd_band hWd_rng hWd_bij using hWd_ex
  -- Core-vs-collar key helper using `Setup.hOwn_pullback`!
  have hCore_eq_collar : ∀ k : F.D.κ, ∀ (x : ClosedD2) (z : Euc4), z ∈ close2CollarDomain →
      (Wd k).core x = (Setup.item k).collarExt z →
      (euc4ToEuc2Prod z).2 = 0 ∧ (1 / 2 : ℝ) • (x : Euc 2) = (euc4ToEuc2Prod z).1 := by
    intro k x z hz hEq
    rw [hWd_core k x, (Setup.item k).collarExt_def z, Setup.hW'_m k] at hEq
    have hce_tw : close2CollarEmbed (Setup.item k).r_e z ∈
        Metric.thickening (Setup.ρ_tw_safe k) parabLensBdry4D :=
      Metric.thickening_mono (hr_e_le_tw k) parabLensBdry4D
        (close2CollarEmbed_mem_thickening (Setup.item k).hr_e_pos (Setup.item k).hr_e_le hz)
    have hxp_l : swarmW04GCoreParam (Setup.item k).r_e x.1 ∈ parabLens2D :=
      parabLensInt2D_subset_parabLens2D
        (swarmW04G_coreParam_mem_intLens (Setup.item k).hr_e_pos (Setup.item k).hr_e_le
          (norm_le_one_of_closedD2 x))
    obtain ⟨hxp_th, htw_eq⟩ :=
      Setup.hOwn_pullback k _ hxp_l _ (Setup.htw_safe_own k hce_tw) hEq
    have hlift_eq : swarmW04LensLift (swarmW04GCoreParam (Setup.item k).r_e x.1) =
        close2CollarEmbed (Setup.item k).r_e z :=
      Setup.htw_inj_big k
        ((swarmW04H2_lensLift_mem_thickening_bdry_iff _).mpr hxp_th)
        (Metric.thickening_mono (Setup.hρ_tw_le_inj k) parabLensBdry4D hce_tw) htw_eq
    obtain ⟨hv0, hp_eq⟩ := swarmW04H_close2CollarEmbed_eq_lensLift
      (Setup.item k).hr_e_pos (Setup.item k).hr_e_le hlift_eq.symm
    exact ⟨hv0, injective_close2RadU (injective_close2Psi2
      (Setup.item k).hr_e_pos (Setup.item k).hr_e_le hp_eq)⟩
  have hsmall : ∀ k, HasControlDiameter r (stage4PieceRadius_A3 η_fill) (Set.range (Wd k).framing) :=
    fun k => (C.small k).mono (hWd_rng k)
  have hlf : LocallyFinite (fun k => Set.range (Wd k).framing) := C.lf.subset hWd_rng
  have hdo : ∀ k (x y : ClosedD2), x ≠ y → (Wd k).core x = (Wd k).core y →
      (x : Euc 2) ∈ OpenD2 ∧ (y : Euc 2) ∈ OpenD2 := by
    have hside : ∀ k (x y : ClosedD2), (Wd k).core x = (Wd k).core y →
        (x : Euc 2) ∉ OpenD2 → x = y := by
      intro k x y hEq hx_not
      have hx_ge : (7 / 16 : ℝ) ≤ ‖(x : Euc 2)‖ := by
        have hx1 : 1 ≤ ‖(x : Euc 2)‖ := by
          by_contra hlt; push Not at hlt; exact hx_not (mem_ball_zero_iff.mpr hlt)
        linarith
      have hdom : euc2ProdToEuc4 ((1 / 2 : ℝ) • x.1, 0) ∈ close2CollarDomain := by
        refine ⟨?_, ?_, ?_⟩ <;> rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
        · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          linarith [norm_le_one_of_closedD2 x]
        · norm_num
      have hx_col : (Wd k).core x = (Setup.item k).collarExt (euc2ProdToEuc4 ((1 / 2 : ℝ) • x.1, 0)) :=
        hWd_band k (x, ⟨0, mem_closedBall_self zero_le_one⟩) hx_ge
      have hsm := (hCore_eq_collar k y _ hdom (hEq.symm.trans hx_col)).2
      rw [euc4ToEuc2Prod_euc2ProdToEuc4] at hsm
      exact (Subtype.ext (smul_right_injective (Euc 2) (by norm_num : (1 / 2 : ℝ) ≠ 0) hsm)).symm
    intro k x y hne hEq
    exact ⟨by by_contra h; exact hne (hside k x y hEq h),
      by by_contra h; exact hne (hside k y x hEq.symm h).symm⟩
  have hdf : ∀ k, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (Wd k).core p.1 = (Wd k).core p.2}.Finite := by
    intro k
    let f : ClosedD2 × ClosedD2 → Euc 2 × Euc 2 := fun p =>
      (swarmW04GCoreParam (Setup.item k).r_e p.1.1, swarmW04GCoreParam (Setup.item k).r_e p.2.1)
    have hfinj : Function.Injective f := fun p q h => Prod.ext
      (Subtype.ext (swarmW04G_injective_coreParam (Setup.item k).hr_e_pos (Setup.item k).hr_e_le (congrArg Prod.fst h)))
      (Subtype.ext (swarmW04G_injective_coreParam (Setup.item k).hr_e_pos (Setup.item k).hr_e_le (congrArg Prod.snd h)))
    refine (C.cross_finite_dp k k).preimage hfinj.injOn |>.subset ?_
    rintro ⟨x, y⟩ ⟨hne, hEq⟩
    refine ⟨swarmW04G_coreParam_mem_intLens (Setup.item k).hr_e_pos (Setup.item k).hr_e_le (norm_le_one_of_closedD2 x),
      swarmW04G_coreParam_mem_intLens (Setup.item k).hr_e_pos (Setup.item k).hr_e_le (norm_le_one_of_closedD2 y),
      fun h => hne (Subtype.ext (swarmW04G_injective_coreParam (Setup.item k).hr_e_pos (Setup.item k).hr_e_le
        (Prod.mk.inj h).2)), ?_⟩
    rwa [hWd_core k x, hWd_core k y] at hEq
  -- Step 4: Polar reframing + radial thinning (`04H1`) → `S`, `pushTubes`, `charts`!
  -- Cast `Wd` across `Setup.fam_D` (note `Setup.fam` was constructed with `D := F.D`, `item := item`,
  -- so unpack `Setup` by `cases Setup` or use `rfl` directly — wait: `Setup.fam` is a structure field!)
  let fam : Close2CollarCornerFamily A := {
    D := F.D
    N := F.N
    b := F.orient
    ρ_c := Setup.ρ'
    Φ_col := F.Φ_col
    W := Setup.W'
    item := Setup.item
    N_cpt := F.N_compact
    N_avoid := F.N_avoid
    N_pw := F.N_pw
    N_lf := F.N_lf
    N_small := F.N_small
    hρ := fun k => ⟨Setup.hρ'_pos k, lt_of_le_of_lt (Setup.hρ'_le_ρc k) (F.ρ_c_lt k)⟩
    hΦ_F := fun k s t hs ht => F.Φ_F k s t (hs.trans (by linarith [Setup.hρ'_le_ρc k]))
      (lt_of_lt_of_le ht (by linarith [Setup.hρ'_le_ρc k]))
    hΦ_G := fun k t s hs ht => F.Φ_G k t s (hs.trans (by linarith [Setup.hρ'_le_ρc k]))
      (lt_of_lt_of_le ht (by linarith [Setup.hρ'_le_ρc k]))
    W_lf := F.W_lf.subset fun k => by
      have hΨ : (Setup.W' k).Ψ_W = (F.W k).Ψ_W := Setup.hW'_Ψ k
      have hr : (Setup.W' k).r_W ≤ (F.W k).r_W := by
        -- `Setup.W'` has `r_W < ρ' k / 8 ≤ C.r_top k ≤ (F.W k).r_W`
        exact (Setup.W' k).hrW_lt.le.trans
          (by linarith [Setup.hρ'_le_rtop k, C.hrtop_le_orig k, (F.W k).hrtop_le, Setup.hρ'_pos k])
      rw [hΨ]; exact Set.image_mono (Metric.thickening_mono hr parabLens4D)
    b_W_pw := fun k l hkl => (F.N_pw hkl).mono
      (by rintro _ ⟨p, rfl⟩; rw [← (Setup.item k).outerCollar.seam_eq p, ← (Setup.item k).collarExt_eq]
          exact interior_subset ((Setup.item k).collarExt_sub_N ⟨_, outerCollarAnnulus_mem_close2CollarDomain _, rfl⟩))
      (by rintro _ ⟨p, rfl⟩; rw [← (Setup.item l).outerCollar.seam_eq p, ← (Setup.item l).collarExt_eq]
          exact interior_subset ((Setup.item l).collarExt_sub_N ⟨_, outerCollarAnnulus_mem_close2CollarDomain _, rfl⟩))
    outerCollar_small := fun k => (hasControlDiameter_mono_radius
      (p1aPreparedDiscWhitneyLoopRadius_le_piece (stage4PieceRadius_A3 η_fill)) (F.N_small k)).mono
      (by rintro _ ⟨p, rfl⟩; rw [← (Setup.item k).collarExt_eq]
          exact interior_subset ((Setup.item k).collarExt_sub_N ⟨_, outerCollarAnnulus_mem_close2CollarDomain p, rfl⟩))
    outerCollar_lf := F.N_lf.subset fun k => by
      rintro _ ⟨p, rfl⟩; rw [← (Setup.item k).collarExt_eq]
      exact interior_subset ((Setup.item k).collarExt_sub_N ⟨_, outerCollarAnnulus_mem_close2CollarDomain p, rfl⟩)
    outerCollar_pw := fun k l hkl => (F.N_pw hkl).mono
      (by rintro _ ⟨p, rfl⟩; rw [← (Setup.item k).collarExt_eq]
          exact interior_subset ((Setup.item k).collarExt_sub_N ⟨_, outerCollarAnnulus_mem_close2CollarDomain p, rfl⟩))
      (by rintro _ ⟨p, rfl⟩; rw [← (Setup.item l).collarExt_eq]
          exact interior_subset ((Setup.item l).collarExt_sub_N ⟨_, outerCollarAnnulus_mem_close2CollarDomain p, rfl⟩))
    outerCollar_avoid_bdy := fun k i => (F.N_avoid k).mono
      (by rintro _ ⟨p, rfl⟩; rw [← (Setup.item k).collarExt_eq]
          exact interior_subset ((Setup.item k).collarExt_sub_N ⟨_, outerCollarAnnulus_mem_close2CollarDomain p, rfl⟩))
      ((Set.subset_iUnion (fun j => Set.range (P.boundary j).map) i).trans
        (Set.subset_union_right.trans Set.subset_union_left))
    body_disj_collar := fun k l => by
      by_cases hkl : k = l
      · subst l; exact (Setup.item k).body_disjoint_collar
      · exact (F.N_pw hkl).mono
          (((Setup.item k).lifted.body_in_tubNhd.trans
            ((Set.image_mono (close2_cliffordTubularNhd_one_subset_ball4.trans Metric.ball_subset_closedBall)).trans
              ((Setup.item k).cornerChart.chart.scaledEmbed_subset_imgBall (Setup.item k).cornerChart.scale_four.le))).trans
            ((Setup.item k).corner_imgBall_sub_N.trans interior_subset))
          (by rintro _ ⟨p, rfl⟩; rw [← (Setup.item l).collarExt_eq]
              exact interior_subset ((Setup.item l).collarExt_sub_N ⟨_, outerCollarAnnulus_mem_close2CollarDomain p, rfl⟩))
    puncture_disj_collar := fun k l => by
      by_cases hkl : k = l
      · subst l; exact (Setup.item k).puncture_disjoint_collar
      · exact (F.N_pw hkl).mono
          (((Setup.item k).lifted.puncture_in_tubNhd.trans
            ((Set.image_mono (close2_cliffordTubularNhd_one_subset_ball4.trans Metric.ball_subset_closedBall)).trans
              ((Setup.item k).cornerChart.chart.scaledEmbed_subset_imgBall (Setup.item k).cornerChart.scale_four.le))).trans
            ((Setup.item k).corner_imgBall_sub_N.trans interior_subset))
          (by rintro _ ⟨p, rfl⟩; rw [← (Setup.item l).collarExt_eq]
              exact interior_subset ((Setup.item l).collarExt_sub_N ⟨_, outerCollarAnnulus_mem_close2CollarDomain p, rfl⟩))
    body_pw := fun k l hkl => (F.N_pw hkl).mono
      (((Setup.item k).lifted.body_in_tubNhd.trans
        ((Set.image_mono (close2_cliffordTubularNhd_one_subset_ball4.trans Metric.ball_subset_closedBall)).trans
          ((Setup.item k).cornerChart.chart.scaledEmbed_subset_imgBall (Setup.item k).cornerChart.scale_four.le))).trans
        ((Setup.item k).corner_imgBall_sub_N.trans interior_subset))
      (((Setup.item l).lifted.body_in_tubNhd.trans
        ((Set.image_mono (close2_cliffordTubularNhd_one_subset_ball4.trans Metric.ball_subset_closedBall)).trans
          ((Setup.item l).cornerChart.chart.scaledEmbed_subset_imgBall (Setup.item l).cornerChart.scale_four.le))).trans
        ((Setup.item l).corner_imgBall_sub_N.trans interior_subset))
    corner_lf := F.N_lf.subset fun k => (Setup.item k).corner_imgBall_sub_N.trans interior_subset
    excision := by
      -- Build directly via `close2_relativeCollarExcision` so `fam.item = Setup.item` is `rfl`!
      let U : F.D.κ → Set M := fun k => (Setup.item k).collarExt '' boostAnnulusOpen (1 / 8)
      have hOh : ∀ k : F.D.κ, ∃ (hU : IsOpen (U k)) (e : boostAnnulusOpen (1 / 8) ≃ₜ U k),
          ∀ x : boostAnnulusOpen (1 / 8), (e x).1 = (Setup.item k).collarExt x.1 := fun k => by
        have hsd := boostAnnulusOpen_eighth_subset_close2CollarDomain
        obtain ⟨ec, _, hsrc, htgt, hsym, happ⟩ :=
          openPartialHomeomorph_of_injOn_bijective_fderiv isOpen_close2CollarDomain
            (Setup.item k).collarExt_smooth (Setup.item k).collarExt_injOn (Setup.item k).collarExt_regular
        have hUeq : U k = ec.symm '' boostAnnulusOpen (1 / 8) := by
          ext y; constructor
          · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, hsym x (hsd hx)⟩
          · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, (hsym x (hsd hx)).symm⟩
        have hUo_k : IsOpen (U k) := by
          rw [hUeq]
          have hsub_src : boostAnnulusOpen (1 / 8) ⊆ ec.symm.source := by
            change boostAnnulusOpen (1 / 8) ⊆ ec.target
            rw [htgt]; exact hsd
          exact (ec.symm.isOpen_image_iff_of_subset_source hsub_src).mpr
            (isOpen_boostAnnulusOpen (1 / 8))
        refine ⟨hUo_k,
          { toFun := fun x => ⟨(Setup.item k).collarExt x.1, ⟨x.1, x.2, rfl⟩⟩
            invFun := fun y => ⟨ec y.1, by rcases y.2 with ⟨x, hx, hEq⟩; rw [← hEq, happ x (hsd hx)]; exact hx⟩
            left_inv := fun x => Subtype.ext (happ x.1 (hsd x.2))
            right_inv := fun y => Subtype.ext (by
              rcases y.2 with ⟨x, hx, hEq⟩
              change (Setup.item k).collarExt (ec y.1) = y.1
              rw [← hEq, happ x (hsd hx)])
            continuous_toFun := continuous_induced_rng.mpr
              ((Setup.item k).collarExt_smooth.continuousOn.comp_continuous continuous_subtype_val fun x => hsd x.2)
            continuous_invFun := continuous_induced_rng.mpr
              (ec.continuousOn.comp_continuous continuous_subtype_val fun y =>
                (by rw [hsrc]; exact Set.image_mono hsd : U k ⊆ ec.source) y.2) },
          fun _ => rfl⟩
      choose hUo Φh hΦv using hOh
      have hUN : ∀ k, U k ⊆ F.N k := fun k =>
        (Set.image_mono boostAnnulusOpen_eighth_subset_close2CollarDomain).trans
          ((Setup.item k).collarExt_sub_N.trans interior_subset)
      exact close2_relativeCollarExcision U hUo (F.N_lf.subset hUN)
        (fun k l hkl => (F.N_pw hkl).mono (hUN k) (hUN l))
        (fun k => (hasControlDiameter_mono_radius
          (p1aPreparedDiscWhitneyLoopRadius_le_excision η_fill) (F.N_small k)).mono (hUN k))
        (fun k => (Setup.item k).r_e) (fun k => (Setup.item k).hr_e_pos) (fun k => (Setup.item k).hr_e_le)
        Φh
        (fun k x => by
          rw [hΦv k x]; constructor
          · rintro ⟨p, hp, hEq⟩
            rw [← (Setup.item k).collarExt_eq p] at hEq
            have hx_eq := (Setup.item k).collarExt_injOn (outerCollarAnnulus_mem_close2CollarDomain p)
              (boostAnnulusOpen_eighth_subset_close2CollarDomain x.2) hEq
            rw [← hx_eq]
            refine ⟨?_, ?_, ?_⟩ <;> rw [euc4ToEuc2Prod_handleToEuc4]
            · exact hp
            · exact norm_le_one_of_closedD2 p.1.1
            · exact norm_le_one_of_closedD2 p.1.2
          · intro hbox
            let p : outerCollarAnnulus :=
              ⟨(⟨(euc4ToEuc2Prod x.1).1, mem_closedBall_zero_iff.mpr hbox.2.1⟩,
                ⟨(euc4ToEuc2Prod x.1).2, mem_closedBall_zero_iff.mpr hbox.2.2⟩),
                by change (1 / 4 : ℝ) ≤ ‖(euc4ToEuc2Prod x.1).1‖; linarith only [hbox.1]⟩
            exact ⟨p, hbox.1, by rw [← (Setup.item k).collarExt_eq p,
              show handleToEuc4 p.1 = x.1 from euc2ProdToEuc4_euc4ToEuc2Prod x.1]⟩)
        (fun k => by
          rintro _ ⟨p, hp, rfl⟩
          rw [← (Setup.item k).collarExt_eq p]
          refine ⟨handleToEuc4 p.1, ?_, rfl⟩
          have hp12 : (1 / 2 : ℝ) ≤ ‖(p.1.1 : Euc 2)‖ := hp
          refine ⟨?_, ?_, ?_⟩ <;> rw [euc4ToEuc2Prod_handleToEuc4]
          · linarith only [hp12]
          · linarith only [norm_le_one_of_closedD2 p.1.1]
          · linarith only [norm_le_one_of_closedD2 p.1.2])
        (fun k x => by
          rw [hΦv k x]
          exact (Setup.item k).collarExt_obstacle_iff x.1 (boostAnnulusOpen_eighth_subset_close2CollarDomain x.2))
  }
  obtain ⟨ref⟩ := swarmW04H1_exists_reframedData fam
  let S : Stage3CleanDualOutput P (stage4PieceRadius_A3 η_fill) :=
    swarmW04H1BuildStage3 fam ref.A' ref.core_eq ref.discCoreMap_eq
      ref.movingDisc ref.movingPatch ref.movingPatch_open ref.moving_inj
      Wd hsmall hlf hWd_bij hdo hdf
  obtain ⟨⟨pushTubes⟩, charts⟩ :=
    ref.pushout_and_charts Wd hsmall hlf hWd_bij hdo hdf
  have hObs_eq : stage3WhitneyObstacle P A.F = stage3WhitneyObstacle P S.F' := by
    unfold stage3WhitneyObstacle; congr 1; ext y; simp [S, swarmW04H1BuildStage3, ref.core_eq]
  have hS_core_eq : ∀ k (x : ClosedD2), (S.whitney k).core x = (Wd k).core x := fun _ _ => rfl
  have hS_fram_eq : ∀ k (p : StandardHandle), (S.whitney k).framing p = (Wd k).framing p := fun _ _ => rfl
  have hS_col_eq : ∀ k (p : outerCollarAnnulus),
      (S.outerCollar k).collarMap p = (Setup.item k).outerCollar.collarMap p := fun _ _ => rfl
  -- Step 5: Clean corner charts `CC` and canonical Clifford package `pkg` (`07A`)
  let CC : SwarmW07CleanCornerChart S (stage4PieceRadius_A3 η_fill) (fun _ => true) := {
    chart := fun k => swarmW04HCastSmoothTransverseChart
      (by change Set.range (A.F (F.D.pair k).firstDisc).core = Set.range (ref.A'.F (F.D.pair k).firstDisc).core
          rw [ref.core_eq])
      (by change Set.range (A.F (F.D.pair k).secondDisc).core = Set.range (ref.A'.F (F.D.pair k).secondDisc).core
          rw [ref.core_eq])
      (by change (A.F (F.D.pair k).firstDisc).core ((F.D.pair k).firstPoint true) =
            (ref.A'.F (F.D.pair k).firstDisc).core ((F.D.pair k).firstPoint true)
          rw [ref.core_eq])
      (Setup.item k).cornerChart
    clean := fun k z hz hmem => by
      rw [← hObs_eq] at hmem
      exact ((Setup.item k).corner_obstacle_iff z hz).mp hmem
    planeA := fun k z hz ⟨hz2, hz3⟩ => by
      change (Setup.item k).cornerChart.chart.scaledEmbed z ∈ Set.range (ref.A'.F (F.D.pair k).firstDisc).core
      rw [ref.core_eq, (Setup.item k).corner_scaledEmbed_eq z hz]
      let ε_c := (Setup.item k).ε_c
      have hε0 := (Setup.item k).hε_c_pos
      have hε64 := (Setup.item k).hε_c_le
      have hεc : ε_c ≤ F.c k / 128 := (Setup.item k).hε_c_ρ.trans (by linarith [Setup.hρ'_le_c k])
      have hz' : ‖z‖ ≤ 4 := mem_closedBall_zero_iff.mp hz
      have hc0 : |z 0| ≤ 4 :=
        (show |z 0| ≤ ‖z‖ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z (0 : Fin 4)).trans hz'
      have hc1 : |z 1| ≤ 4 :=
        (show |z 1| ≤ ‖z‖ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z (1 : Fin 4)).trans hz'
      set s := Real.sqrt (1 - ε_c * z 0)
      set t := ε_c * z 1
      have hrad : 0 ≤ 1 - ε_c * z 0 := by have := (abs_le.mp hc0).2; nlinarith only [this, hε0, hε64]
      have hpt : close2CornerEmbedUnit true (ε_c • z) = parabSheetF (WithLp.toLp 2 ![s, t]) := by
        ext i; fin_cases i
        · change ε_c * z 3 = 0; rw [hz3, mul_zero]
        · change (1 : ℝ) * Real.sqrt (1 - (ε_c * z 0 + ε_c * z 2)) = s
          rw [hz2, mul_zero, add_zero, one_mul]
        · change ε_c * z 2 - ε_c * z 0 = s ^ 2 - 1
          rw [hz2, mul_zero, zero_sub, Real.sq_sqrt hrad]; ring
        · rfl
      rw [hpt]
      refine F.model_F_core k s t ?_ ?_
      · rw [abs_of_nonneg (Real.sqrt_nonneg _)]
        refine Real.sqrt_lt' (by linarith [F.c_pos k]) |>.mpr ?_
        have := (abs_le.mp hc0).1; nlinarith only [this, hε0, hεc, F.c_pos k]
      · dsimp only [t]; rw [abs_mul, abs_of_pos hε0]; nlinarith only [hc1, hε0, hεc, F.c_pos k]
    planeB := fun k z hz ⟨hz0, hz1⟩ => by
      change (Setup.item k).cornerChart.chart.scaledEmbed z ∈ Set.range (ref.A'.F (F.D.pair k).secondDisc).core
      rw [ref.core_eq, (Setup.item k).corner_scaledEmbed_eq z hz]
      let ε_c := (Setup.item k).ε_c
      have hε0 := (Setup.item k).hε_c_pos
      have hε64 := (Setup.item k).hε_c_le
      have hεc : ε_c ≤ F.c k / 128 := (Setup.item k).hε_c_ρ.trans (by linarith [Setup.hρ'_le_c k])
      have hz' : ‖z‖ ≤ 4 := mem_closedBall_zero_iff.mp hz
      have hc2 : |z 2| ≤ 4 :=
        (show |z 2| ≤ ‖z‖ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z (2 : Fin 4)).trans hz'
      have hc3 : |z 3| ≤ 4 :=
        (show |z 3| ≤ ‖z‖ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z (3 : Fin 4)).trans hz'
      set s := Real.sqrt (1 - ε_c * z 2)
      set t := ε_c * z 3
      have hrad : 0 ≤ 1 - ε_c * z 2 := by have := (abs_le.mp hc2).2; nlinarith only [this, hε0, hε64]
      have hpt : close2CornerEmbedUnit true (ε_c • z) = parabSheetG (WithLp.toLp 2 ![t, s]) := by
        ext i; fin_cases i
        · rfl
        · change (1 : ℝ) * Real.sqrt (1 - (ε_c * z 0 + ε_c * z 2)) = s
          rw [hz0, mul_zero, zero_add, one_mul]
        · change ε_c * z 2 - ε_c * z 0 = 1 - s ^ 2
          rw [hz0, mul_zero, sub_zero, Real.sq_sqrt hrad]; ring
        · change ε_c * z 1 = 0; rw [hz1, mul_zero]
      rw [hpt]
      refine F.model_G_core k s t ?_ ?_
      · rw [abs_of_nonneg (Real.sqrt_nonneg _)]
        refine Real.sqrt_lt' (by linarith [F.c_pos k]) |>.mpr ?_
        have := (abs_le.mp hc2).1; nlinarith only [this, hε0, hεc, F.c_pos k]
      · dsimp only [t]; rw [abs_mul, abs_of_pos hε0]; nlinarith only [hc3, hε0, hεc, F.c_pos k]
    avoids_K_bdy := fun k => (F.N_avoid k).mono
      ((Setup.item k).corner_imgBall_sub_N.trans interior_subset) Set.subset_union_left
    no_other_dp := fun k z hz hzne i j x y hne hx hy => by
      change (ref.A'.F i).core x = (Setup.item k).cornerChart.chart.scaledEmbed z at hx
      change (ref.A'.F j).core y = (Setup.item k).cornerChart.chart.scaledEmbed z at hy
      rw [ref.core_eq i] at hx; rw [ref.core_eq j] at hy
      obtain ⟨l, s, h | h⟩ := F.D.covers i j x y hne (hx.trans hy.symm)
      · have hdp : (Setup.item k).cornerChart.chart.scaledEmbed z =
            (A.F (F.D.pair l).firstDisc).core ((F.D.pair l).firstPoint s) := by
          rw [← hx]
          have h1 := (Prod.mk.inj h.1).1; have h2 := (Prod.mk.inj h.1).2
          subst h1; rw [h2]
        by_cases hlk : l = k
        · subst hlk
          cases s
          · rw [(Setup.item l).corner_scaledEmbed_eq z hz, ← Setup.hPt_eq l false] at hdp
            have hbd := close2CornerEmbedUnit_scaled_bounds true (Setup.item l).hε_c_pos
              (Setup.item l).hε_c_le (Metric.closedBall_subset_closedBall (by norm_num) hz)
            have h1_mem : close2CornerEmbedUnit true ((Setup.item l).ε_c • z) ∈
                Metric.thickening (F.ρ_c l) parabLensBdry4D :=
              Metric.thickening_mono ((h16ε_le_ρ' l).trans (Setup.hρ'_le_ρc l)) parabLensBdry4D hbd.2.1
            have h2_mem : mkEuc4 0 (-1) 0 0 ∈ Metric.thickening (F.ρ_c l) parabLensBdry4D :=
              Metric.self_subset_thickening (F.ρ_c_pos l) parabLensBdry4D
                ⟨rfl, rfl, by norm_num, Or.inl (by norm_num)⟩
            have hcoord := congrArg (fun v : Euc4 => v 1) (F.Φ_inj l h1_mem h2_mem hdp)
            change (1 : ℝ) * Real.sqrt (1 - ((Setup.item l).ε_c * z 0 + (Setup.item l).ε_c * z 2)) = -1 at hcoord
            linarith [Real.sqrt_nonneg (1 - ((Setup.item l).ε_c * z 0 + (Setup.item l).ε_c * z 2))]
          · exact hzne ((Setup.item l).cornerChart.chart.scaledEmbed_injOn
              (Setup.item l).cornerChart.scale_four.le hz (mem_closedBall_self (by norm_num))
              (hdp.trans (Setup.item l).cornerChart.center_eq.symm))
        · have hmem_k : (Setup.item k).cornerChart.chart.scaledEmbed z ∈ F.N k :=
            interior_subset ((Setup.item k).corner_imgBall_sub_N
              ((Setup.item k).cornerChart.chart.scaledEmbed_subset_imgBall
                (Setup.item k).cornerChart.scale_four.le ⟨z, hz, rfl⟩))
          have hmem_l : (A.F (F.D.pair l).firstDisc).core ((F.D.pair l).firstPoint s) ∈ F.N l := by
            rw [← Setup.hPt_eq l s]
            refine interior_subset (F.Φ_sub l ⟨mkEuc4 0 (if s then 1 else -1) 0 0,
              Metric.self_subset_thickening (F.ρ_c_pos l) parabLensBdry4D ?_, rfl⟩)
            cases s <;> exact ⟨rfl, rfl, by norm_num, Or.inl (by norm_num)⟩
          exact Set.disjoint_left.mp (F.N_pw hlk) hmem_l (hdp ▸ hmem_k)
      · have hdp : (Setup.item k).cornerChart.chart.scaledEmbed z =
            (A.F (F.D.pair l).firstDisc).core ((F.D.pair l).firstPoint s) := by
          rw [← hx]
          have h1 := (Prod.mk.inj h.2).1; have h2 := (Prod.mk.inj h.2).2
          subst h1; rw [← h2]; exact ((F.D.pair l).same_image s).symm
        by_cases hlk : l = k
        · subst hlk
          cases s
          · rw [(Setup.item l).corner_scaledEmbed_eq z hz, ← Setup.hPt_eq l false] at hdp
            have hbd := close2CornerEmbedUnit_scaled_bounds true (Setup.item l).hε_c_pos
              (Setup.item l).hε_c_le (Metric.closedBall_subset_closedBall (by norm_num) hz)
            have h1_mem : close2CornerEmbedUnit true ((Setup.item l).ε_c • z) ∈
                Metric.thickening (F.ρ_c l) parabLensBdry4D :=
              Metric.thickening_mono ((h16ε_le_ρ' l).trans (Setup.hρ'_le_ρc l)) parabLensBdry4D hbd.2.1
            have h2_mem : mkEuc4 0 (-1) 0 0 ∈ Metric.thickening (F.ρ_c l) parabLensBdry4D :=
              Metric.self_subset_thickening (F.ρ_c_pos l) parabLensBdry4D
                ⟨rfl, rfl, by norm_num, Or.inl (by norm_num)⟩
            have hcoord := congrArg (fun v : Euc4 => v 1) (F.Φ_inj l h1_mem h2_mem hdp)
            change (1 : ℝ) * Real.sqrt (1 - ((Setup.item l).ε_c * z 0 + (Setup.item l).ε_c * z 2)) = -1 at hcoord
            linarith [Real.sqrt_nonneg (1 - ((Setup.item l).ε_c * z 0 + (Setup.item l).ε_c * z 2))]
          · exact hzne ((Setup.item l).cornerChart.chart.scaledEmbed_injOn
              (Setup.item l).cornerChart.scale_four.le hz (mem_closedBall_self (by norm_num))
              (hdp.trans (Setup.item l).cornerChart.center_eq.symm))
        · have hmem_k : (Setup.item k).cornerChart.chart.scaledEmbed z ∈ F.N k :=
            interior_subset ((Setup.item k).corner_imgBall_sub_N
              ((Setup.item k).cornerChart.chart.scaledEmbed_subset_imgBall
                (Setup.item k).cornerChart.scale_four.le ⟨z, hz, rfl⟩))
          have hmem_l : (A.F (F.D.pair l).firstDisc).core ((F.D.pair l).firstPoint s) ∈ F.N l := by
            rw [← Setup.hPt_eq l s]
            refine interior_subset (F.Φ_sub l ⟨mkEuc4 0 (if s then 1 else -1) 0 0,
              Metric.self_subset_thickening (F.ρ_c_pos l) parabLensBdry4D ?_, rfl⟩)
            cases s <;> exact ⟨rfl, rfl, by norm_num, Or.inl (by norm_num)⟩
          exact Set.disjoint_left.mp (F.N_pw hlk) hmem_l (hdp ▸ hmem_k)
    avoids_G := fun k i => by
      change Disjoint (Setup.item k).cornerChart.chart.imgBall (Set.range (ref.A'.G i).core)
      rw [ref.G_eq]
      exact (F.N_avoid k).mono ((Setup.item k).corner_imgBall_sub_N.trans interior_subset)
        ((Set.subset_iUnion (fun j => Set.range (A.G j).core) i).trans Set.subset_union_right)
    pairwise_disjoint := fun k l hkl => (F.N_pw hkl).mono
      ((Setup.item k).corner_imgBall_sub_N.trans interior_subset)
      ((Setup.item l).corner_imgBall_sub_N.trans interior_subset)
    locally_finite := F.N_lf.subset fun k => (Setup.item k).corner_imgBall_sub_N.trans interior_subset
  }
  -- Exact quarter-plane normal form on `DiffTop.cliffordTubularNhd 1`
  have hQNF_tub : ∀ k : S.κ,
      Set.range (S.whitney k).core ∩ (CC.chart k).chart.scaledEmbed '' DiffTop.cliffordTubularNhd 1 =
        (CC.chart k).chart.scaledEmbed '' (DiffTop.ModelWhitneyQuarter ∩ DiffTop.cliffordTubularNhd 1) := by
    intro k
    ext y; constructor
    · rintro ⟨⟨x, hx⟩, ⟨z, hztub, rfl⟩⟩
      have hz4 : z ∈ Metric.closedBall (0 : Euc4) 4 :=
        Metric.ball_subset_closedBall (close2_cliffordTubularNhd_one_subset_ball4 hztub)
      have hbd := close2CornerEmbedUnit_scaled_bounds true (Setup.item k).hε_c_pos
        (Setup.item k).hε_c_le (Metric.closedBall_subset_closedBall (by norm_num) hz4)
      have hw_own : close2CornerEmbedUnit true ((Setup.item k).ε_c • z) ∈
          Metric.thickening (Setup.δ_own k) parabLensBdry4D :=
        Metric.thickening_mono ((h16ε_le_ρ' k).trans (Setup.hρ'_le_own k)) parabLensBdry4D hbd.2.1
      rw [hS_core_eq, hWd_core k x] at hx
      change C.Ψ k (swarmW04LensLift (swarmW04GCoreParam (Setup.item k).r_e x.1)) =
        (Setup.item k).cornerChart.chart.scaledEmbed z at hx
      rw [(Setup.item k).corner_scaledEmbed_eq z hz4] at hx
      have hxp_l : swarmW04GCoreParam (Setup.item k).r_e x.1 ∈ parabLens2D :=
        parabLensInt2D_subset_parabLens2D
          (swarmW04G_coreParam_mem_intLens (Setup.item k).hr_e_pos (Setup.item k).hr_e_le
            (norm_le_one_of_closedD2 x))
      obtain ⟨hxp_th, htw_eq⟩ := Setup.hOwn_pullback k _ hxp_l _ hw_own hx
      have hfix : topTwistDiffeo (-(F.W k).m) (close2CornerEmbedUnit true ((Setup.item k).ε_c • z)) =
          close2CornerEmbedUnit true ((Setup.item k).ε_c • z) :=
        topTwistDiffeo_eq_self_of_abs_ge (-(F.W k).m) (by linarith only [hbd.2.2])
      have h0 := congrArg (topTwistDiffeo (-(F.W k).m)) htw_eq
      rw [hfix] at h0
      have hlift_eq : swarmW04LensLift (swarmW04GCoreParam (Setup.item k).r_e x.1) =
          close2CornerEmbedUnit true ((Setup.item k).ε_c • z) := by
        have hw_ρi : close2CornerEmbedUnit true ((Setup.item k).ε_c • z) ∈
            Metric.thickening (Setup.ρ_inj k) parabLensBdry4D :=
          Metric.thickening_mono ((h16ε_le_ρ' k).trans ((Setup.hρ'_le_tw k).trans (Setup.hρ_tw_le_inj k)))
            parabLensBdry4D hbd.2.1
        have hfix' : topTwistDiffeo (F.W k).m (close2CornerEmbedUnit true ((Setup.item k).ε_c • z)) =
            close2CornerEmbedUnit true ((Setup.item k).ε_c • z) :=
          topTwistDiffeo_eq_self_of_abs_ge (F.W k).m (by linarith only [hbd.2.2])
        exact Setup.htw_inj_big k ((swarmW04H2_lensLift_mem_thickening_bdry_iff _).mpr hxp_th)
          hw_ρi (htw_eq.trans hfix'.symm)
      have hw_lens : close2CornerEmbedUnit true ((Setup.item k).ε_c • z) ∈ parabLens4D := by
        rw [← hlift_eq]; exact ⟨rfl, rfl, hxp_l.1, hxp_l.2.1, hxp_l.2.2⟩
      have hεz_Q : (Setup.item k).ε_c • z ∈ DiffTop.ModelWhitneyQuarter :=
        (close2CornerEmbedUnit_mem_parabLens4D_iff true hbd.1).mp hw_lens
      have hε0 := (Setup.item k).hε_c_pos
      have hz_Q : z ∈ DiffTop.ModelWhitneyQuarter := by
        obtain ⟨h0q, h1q, h2q, h3q⟩ := hεz_Q
        exact ⟨nonneg_of_mul_nonneg_right h0q hε0,
          (mul_eq_zero.mp h1q).resolve_left hε0.ne',
          nonneg_of_mul_nonneg_right h2q hε0,
          (mul_eq_zero.mp h3q).resolve_left hε0.ne'⟩
      exact ⟨z, ⟨hz_Q, hztub⟩, rfl⟩
    · rintro ⟨z, ⟨hzQ, hztub⟩, rfl⟩
      refine ⟨?_, ⟨z, hztub, rfl⟩⟩
      have hz4 : z ∈ Metric.closedBall (0 : Euc4) 4 :=
        Metric.ball_subset_closedBall (close2_cliffordTubularNhd_one_subset_ball4 hztub)
      have hbd := close2CornerEmbedUnit_scaled_bounds true (Setup.item k).hε_c_pos
        (Setup.item k).hε_c_le (Metric.closedBall_subset_closedBall (by norm_num) hz4)
      have hε0 := (Setup.item k).hε_c_pos
      have hεz_Q : (Setup.item k).ε_c • z ∈ DiffTop.ModelWhitneyQuarter :=
        ⟨mul_nonneg hε0.le hzQ.1, by change (Setup.item k).ε_c * z 1 = 0; rw [hzQ.2.1, mul_zero],
          mul_nonneg hε0.le hzQ.2.2.1, by change (Setup.item k).ε_c * z 3 = 0; rw [hzQ.2.2.2, mul_zero]⟩
      set w := close2CornerEmbedUnit true ((Setup.item k).ε_c • z)
      have hw_lens : w ∈ parabLens4D :=
        (close2CornerEmbedUnit_mem_parabLens4D_iff true hbd.1).mpr hεz_Q
      have hw_not_th : w ∉ Metric.thickening (Setup.item k).r_e parabLensBdry4D :=
        Set.disjoint_left.mp
          (close2CornerEmbedUnit_tubNhd_disjoint_thickening true hε0
            (by linarith [(Setup.item k).hε_c_le]) (Setup.item k).hr_e_lt_corner)
          ⟨(Setup.item k).ε_c • z, ⟨z, hztub, rfl⟩, rfl⟩
      let p : Euc 2 := WithLp.toLp 2 ![w 1, w 2]
      have hw_lift : swarmW04LensLift p = w := by
        ext i; fin_cases i <;> simp [p, swarmW04LensLift, hw_lens.1, hw_lens.2.1]
      have hp_not_th : p ∉ Metric.thickening (Setup.item k).r_e parabLensBdry2D := fun h =>
        hw_not_th (hw_lift ▸ (swarmW04H2_lensLift_mem_thickening_bdry_iff p).mpr h)
      have hp_int : p ∈ parabLensInt2D := by
        by_contra hni
        have hpB : p ∈ parabLensBdry2D := by
          refine ⟨hw_lens.2.2.1, ?_⟩
          by_contra hnot; push Not at hnot
          have h1 : p 0 ^ 2 - 1 < p 1 := lt_of_le_of_ne hw_lens.2.2.2.1 (Ne.symm hnot.1)
          have h2 : p 1 < 1 - p 0 ^ 2 := lt_of_le_of_ne hw_lens.2.2.2.2 hnot.2
          have h0 : |p 0| < 1 := by
            have : p 0 ^ 2 < 1 := by linarith
            rw [← sq_abs] at this; nlinarith [abs_nonneg (p 0)]
          exact hni ⟨h0, h1, h2⟩
        exact hp_not_th (Metric.self_subset_thickening (Setup.item k).hr_e_pos parabLensBdry2D hpB)
      obtain ⟨u, hu_open, hu_eq⟩ := swarmW04H2_coreParam_surj_away_from_bdry
        (Setup.item k).hr_e_pos (Setup.item k).hr_e_le hp_int hp_not_th
      refine ⟨⟨u, Metric.ball_subset_closedBall hu_open⟩, ?_⟩
      rw [hS_core_eq, hWd_core k, hu_eq, hw_lift,
        C.eq_orig_near_bdry k w (Metric.thickening_mono ((h16ε_le_ρ' k).trans (Setup.hρ'_le_rtop k))
          parabLensBdry4D hbd.2.1),
        ← Setup.hW'_Ψ k]
      exact ((Setup.item k).corner_whitneyQuarter_eq z hz4 hzQ).symm
  have hQNF_foreign : ∀ k l : S.κ, k ≠ l →
      Disjoint ((CC.chart k).chart.scaledEmbed '' Metric.ball (0 : Euc4) 2)
        (Set.range (S.whitney l).core) := by
    intro k l hkl
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz2, rfl⟩ ⟨x, hx⟩
    have hz4 : z ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) hz2)
    have hbd := close2CornerEmbedUnit_scaled_bounds true (Setup.item k).hε_c_pos
      (Setup.item k).hε_c_le (Metric.closedBall_subset_closedBall (by norm_num) hz4)
    have hw_for : close2CornerEmbedUnit true ((Setup.item k).ε_c • z) ∈
        Metric.thickening (Setup.δ_for k) parabLensBdry4D :=
      Metric.thickening_mono ((h16ε_le_ρ' k).trans (Setup.hρ'_le_for k)) parabLensBdry4D hbd.2.1
    change (S.whitney l).core x = (Setup.item k).cornerChart.chart.scaledEmbed z at hx
    rw [hS_core_eq, hWd_core l x, (Setup.item k).corner_scaledEmbed_eq z hz4] at hx
    exact Set.disjoint_left.mp (Setup.hFor_disj k l hkl.symm)
      ⟨close2CornerEmbedUnit true ((Setup.item k).ε_c • z), hw_for, rfl⟩
      ⟨swarmW04GCoreParam (Setup.item l).r_e x.1,
        parabLensInt2D_subset_parabLens2D
          (swarmW04G_coreParam_mem_intLens (Setup.item l).hr_e_pos (Setup.item l).hr_e_le
            (norm_le_one_of_closedD2 x)), hx⟩
  have hTub_disj_col : ∀ k l : S.κ,
      Disjoint ((CC.chart k).chart.scaledEmbed '' DiffTop.cliffordTubularNhd 1)
        (Set.range (S.outerCollar l).collarMap) := by
    intro k l
    by_cases hkl : k = l
    · subst hkl
      rw [Set.disjoint_left]
      rintro _ ⟨z, hztub, rfl⟩ ⟨p, hp⟩
      have hz4 : z ∈ Metric.closedBall (0 : Euc4) 4 :=
        Metric.ball_subset_closedBall (close2_cliffordTubularNhd_one_subset_ball4 hztub)
      have hbd := close2CornerEmbedUnit_scaled_bounds true (Setup.item k).hε_c_pos
        (Setup.item k).hε_c_le (Metric.closedBall_subset_closedBall (by norm_num) hz4)
      rw [hS_col_eq, ← (Setup.item k).collarExt_eq p, (Setup.item k).collarExt_def, Setup.hW'_m k] at hp
      change F.Φ_col k (topTwistDiffeo (F.W k).m (close2CollarEmbed (Setup.item k).r_e (handleToEuc4 p.1))) =
        (Setup.item k).cornerChart.chart.scaledEmbed z at hp
      rw [(Setup.item k).corner_scaledEmbed_eq z hz4] at hp
      have hce_tw : close2CollarEmbed (Setup.item k).r_e (handleToEuc4 p.1) ∈
          Metric.thickening (Setup.ρ_tw_safe k) parabLensBdry4D :=
        Metric.thickening_mono (hr_e_le_tw k) parabLensBdry4D
          (close2CollarEmbed_mem_thickening (Setup.item k).hr_e_pos (Setup.item k).hr_e_le
            (outerCollarAnnulus_mem_close2CollarDomain p))
      have hEq_tw := F.Φ_inj k
        (Metric.thickening_mono (F.ρ_cl_le k) parabLensBdry4D (Setup.htw_safe_cl k hce_tw))
        (Metric.thickening_mono ((h16ε_le_ρ' k).trans (Setup.hρ'_le_ρc k)) parabLensBdry4D hbd.2.1) hp
      have hfix : topTwistDiffeo (-(F.W k).m) (close2CornerEmbedUnit true ((Setup.item k).ε_c • z)) =
          close2CornerEmbedUnit true ((Setup.item k).ε_c • z) :=
        topTwistDiffeo_eq_self_of_abs_ge (-(F.W k).m) (by linarith only [hbd.2.2])
      have hEq_ce : close2CollarEmbed (Setup.item k).r_e (handleToEuc4 p.1) =
          close2CornerEmbedUnit true ((Setup.item k).ε_c • z) := by
        have := congrArg (topTwistDiffeo (-(F.W k).m)) hEq_tw
        rwa [Setup.htw_safe_inv k _ hce_tw, hfix] at this
      exact Set.disjoint_left.mp
        (close2CornerEmbedUnit_tubNhd_disjoint_thickening true (Setup.item k).hε_c_pos
          (by linarith [(Setup.item k).hε_c_le]) (Setup.item k).hr_e_lt_corner)
        ⟨(Setup.item k).ε_c • z, ⟨z, hztub, rfl⟩, rfl⟩
        (hEq_ce ▸ close2CollarEmbed_mem_thickening (Setup.item k).hr_e_pos (Setup.item k).hr_e_le
          (outerCollarAnnulus_mem_close2CollarDomain p))
    · refine (F.N_pw hkl).mono ?_ ?_
      · exact ((Set.image_mono (close2_cliffordTubularNhd_one_subset_ball4.trans Metric.ball_subset_closedBall)).trans
          ((Setup.item k).cornerChart.chart.scaledEmbed_subset_imgBall (Setup.item k).cornerChart.scale_four.le)).trans
          ((Setup.item k).corner_imgBall_sub_N.trans interior_subset)
      · rintro _ ⟨p, rfl⟩; rw [hS_col_eq, ← (Setup.item l).collarExt_eq p]
        exact interior_subset ((Setup.item l).collarExt_sub_N ⟨_, outerCollarAnnulus_mem_close2CollarDomain p, rfl⟩)
  let L (k : S.κ) := CC.cliffordModel k
  let q (k : S.κ) : M := (CC.chart k).chart.scaledEmbed (DiffTop.cliffordParam 1 (0, 0))
  have hbody_hit (k : S.κ) : (L k).model.toThickened.coreSurface ∩ Set.range (S.whitney k).core = {q k} := by
    have hcore_tub : (L k).model.toThickened.coreSurface ⊆
        (CC.chart k).chart.scaledEmbed '' DiffTop.cliffordTubularNhd 1 :=
      (L k).model.toThickened.coreSurface_subset.trans (L k).body_in_tubNhd
    have htub_cl4 : DiffTop.cliffordTubularNhd 1 ⊆ Metric.closedBall (0 : Euc4) 4 :=
      close2_cliffordTubularNhd_one_subset_ball4.trans Metric.ball_subset_closedBall
    rw [← (L k).body_core_inter_whitney]
    ext y; constructor
    · rintro ⟨hyC, hyW⟩
      have hmem : y ∈ Set.range (S.whitney k).core ∩
          (CC.chart k).chart.scaledEmbed '' DiffTop.cliffordTubularNhd 1 := ⟨hyW, hcore_tub hyC⟩
      rw [hQNF_tub k] at hmem
      obtain ⟨z, ⟨hzQ, hztub⟩, rfl⟩ := hmem
      exact ⟨hyC, ⟨z, ⟨hzQ, htub_cl4 hztub⟩, rfl⟩⟩
    · rintro ⟨hyC, ⟨z, ⟨hzQ, hz4⟩, rfl⟩⟩
      obtain ⟨z', hz'tub, hz'eq⟩ := hcore_tub hyC
      have hzz' : z = z' := (CC.chart k).chart.scaledEmbed_injOn (CC.chart k).scale_four.le
        hz4 (htub_cl4 hz'tub) hz'eq.symm
      have hmem : (CC.chart k).chart.scaledEmbed z ∈
          (CC.chart k).chart.scaledEmbed '' (DiffTop.ModelWhitneyQuarter ∩ DiffTop.cliffordTubularNhd 1) :=
        ⟨z, ⟨hzQ, hzz' ▸ hz'tub⟩, rfl⟩
      rw [← hQNF_tub k] at hmem
      exact ⟨hyC, hmem.1⟩
  have hq_mem (k : S.κ) : q k ∈ (L k).model.toThickened.coreSurface ∩ Set.range (S.whitney k).core := by
    rw [hbody_hit k]; exact Set.mem_singleton _
  have hq_not_bdy (k : S.κ) : q k ∉ Set.range (S.b_W k).map := by
    rintro ⟨p, hp⟩
    exact Set.disjoint_left.mp (hTub_disj_col k k)
      ((L k).body_in_tubNhd ((L k).model.toThickened.coreSurface_subset (hq_mem k).1))
      ⟨_, ((S.outerCollar k).seam_eq p).trans hp⟩
  have hbody_sub_img (k : S.κ) : (L k).model.toThickened.thickening ⊆ (CC.chart k).chart.imgBall :=
    (L k).body_in_ball2.trans
      ((Set.image_mono (Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (by norm_num : (2 : ℝ) ≤ 4)))).trans
        ((CC.chart k).chart.scaledEmbed_subset_imgBall (CC.chart k).scale_four.le))
  have hpunc_sub_img (k : S.κ) : Set.range (L k).punctureCap.disc.framing ⊆ (CC.chart k).chart.imgBall :=
    (L k).puncture_in_ball2.trans
      ((Set.image_mono (Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (by norm_num : (2 : ℝ) ≤ 4)))).trans
        ((CC.chart k).chart.scaledEmbed_subset_imgBall (CC.chart k).scale_four.le))
  let pkg : SwarmW07CliffordPackage S (fun _ => true) := {
    CC := CC
    clifford := fun k => swarmW07CliffordData (CC.chart k).chart (CC.chart k).scale_four
    clifford_torus := fun _ => rfl
    clifford_tubNhd := fun _ => rfl
    clifford_capA := fun _ => rfl
    clifford_capB := fun _ => rfl
    lift := L
    lift_eq_canonical := fun _ => rfl
    q := q
    q_eq := fun _ => rfl
    q_core := fun k => (hq_mem k).2
    q_clean := fun k l hkl => Set.disjoint_left.mp
      ((hQNF_foreign k l hkl).mono_left (L k).body_in_ball2)
      ((L k).model.toThickened.coreSurface_subset (hq_mem k).1)
    body_hit := hbody_hit
    body_off_diag := fun k l hkl =>
      (hQNF_foreign k l hkl).mono_left ((L k).model.toThickened.coreSurface_subset.trans (L k).body_in_ball2)
    body_foreign_whitney_clear := fun k l hkl => (hQNF_foreign k l hkl).mono_left (L k).body_in_ball2
    body_own_whitney_model := fun k => by
      rintro y ⟨hyW, hyBP⟩
      have hytub : y ∈ (CC.chart k).chart.scaledEmbed '' DiffTop.cliffordTubularNhd 1 := by
        rcases hyBP with hyB | hyP
        · exact (L k).body_in_tubNhd hyB
        · exact (L k).puncture_in_tubNhd hyP
      have hmem : y ∈ Set.range (S.whitney k).core ∩
          (CC.chart k).chart.scaledEmbed '' DiffTop.cliffordTubularNhd 1 := ⟨hyW, hytub⟩
      rw [hQNF_tub k] at hmem
      obtain ⟨z, ⟨hzQ, hztub⟩, rfl⟩ := hmem
      exact ⟨z, ⟨hzQ, Metric.ball_subset_closedBall (close2_cliffordTubularNhd_one_subset_ball4 hztub)⟩, rfl⟩
    body_transverse := fun k => by
      obtain ⟨x, hx, htr⟩ := swarmW04H_body_transverse_of_tubNhdNormalForm S
        (CC.chart k).chart (CC.chart k).scale_four k (hQNF_tub k) (hq_not_bdy k)
      exact ⟨x, hx, rfl, htr⟩
    body_pw := fun k l hkl => (CC.pairwise_disjoint hkl).mono (hbody_sub_img k) (hbody_sub_img l)
    puncture_avoids_whitney := fun k => by
      rw [Set.disjoint_iUnion_right]; intro l
      by_cases hlk : l = k
      · subst hlk
        rw [Set.disjoint_left]; intro y hyP hyW
        have hmem : y ∈ Set.range (S.whitney l).core ∩
            (CC.chart l).chart.scaledEmbed '' DiffTop.cliffordTubularNhd 1 :=
          ⟨hyW, (L l).puncture_in_tubNhd hyP⟩
        rw [hQNF_tub l] at hmem
        obtain ⟨z, ⟨hzQ, hztub⟩, rfl⟩ := hmem
        exact Set.disjoint_left.mp (L l).puncture_disjoint_whitney hyP
          ⟨z, ⟨hzQ, Metric.ball_subset_closedBall (close2_cliffordTubularNhd_one_subset_ball4 hztub)⟩, rfl⟩
      · exact (hQNF_foreign k l (Ne.symm hlk)).mono_left (L k).puncture_in_ball2
    puncture_foreign_clear := fun k l hkl =>
      (CC.pairwise_disjoint hkl).mono (hpunc_sub_img k)
        (Set.union_subset (hbody_sub_img l) (hpunc_sub_img l))
    body_collar_clear := fun k l => (hTub_disj_col k l).mono_left (L k).body_in_tubNhd
    puncture_collar_clear := fun k l => (hTub_disj_col k l).mono_left (L k).puncture_in_tubNhd
    meridianA_unique_hit := fun k => swarmW07_meridianA_unique_sheet_hit CC k
    meridianB_unique_hit := fun k => swarmW07_meridianB_unique_sheet_hit CC k
  }
  -- Step 6: Assemble `SwarmW09Stage3Package η_fill P`!
  refine ⟨{
    S := S
    pushTubes := pushTubes
    charts := charts
    excision := swarmW04HCastExcision hObs_eq fam.excision
    collarDomain := fun _ => close2CollarDomain
    collarExt := fun k => (Setup.item k).collarExt
    collarDomain_open := fun _ => isOpen_close2CollarDomain
    collarDomain_contains := fun _ p => outerCollarAnnulus_mem_close2CollarDomain p
    collarExt_smooth := fun k => (Setup.item k).collarExt_smooth
    collarExt_regular := fun k z hz => (Setup.item k).collarExt_regular z hz
    collarExt_eq := fun k p => (Setup.item k).collarExt_eq p
    inner_match := fun k p hp => by
      rw [hS_col_eq, hS_fram_eq, ← (Setup.item k).collarExt_eq p]
      have hge : (7 / 16 : ℝ) ≤ ‖((preparedInnerHandle p hp).1 : Euc 2)‖ := by
        change (7 / 16 : ℝ) ≤ ‖(2 : ℝ) • (p.1.1 : Euc 2)‖
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hp4 : (1 / 4 : ℝ) ≤ ‖(p.1.1 : Euc 2)‖ := p.2
        linarith
      rw [hWd_band k (preparedInnerHandle p hp) hge]
      congr 1
      change handleToEuc4 p.1 = euc2ProdToEuc4 ((1 / 2 : ℝ) • ((2 : ℝ) • (p.1.1 : Euc 2)), (p.1.2 : Euc 2))
      rw [smul_smul]; norm_num; rfl
    central_core_clear := fun k x hx => by
      rintro ⟨p, hp, hEq⟩
      rw [hS_col_eq, ← (Setup.item k).collarExt_eq p] at hEq
      have hsm := (hCore_eq_collar k x (handleToEuc4 p.1)
        (outerCollarAnnulus_mem_close2CollarDomain p) hEq.symm).2
      rw [euc4ToEuc2Prod_handleToEuc4] at hsm
      dsimp only at hsm
      have hn : ‖(p.1.1 : Euc 2)‖ = (1 / 2 : ℝ) * ‖(x : Euc 2)‖ := by
        rw [← hsm, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hp12 : (1 / 2 : ℝ) ≤ ‖(p.1.1 : Euc 2)‖ := hp
      linarith
    foreign_core_clear := fun k l hkl => by
      rw [Set.disjoint_left]
      rintro _ ⟨x, rfl⟩ ⟨p, hp⟩
      rw [hS_col_eq, ← (Setup.item l).collarExt_eq p, (Setup.item l).collarExt_def, Setup.hW'_m l] at hp
      rw [hS_core_eq, hWd_core k x] at hp
      have hce_tw : close2CollarEmbed (Setup.item l).r_e (handleToEuc4 p.1) ∈
          Metric.thickening (Setup.ρ_tw_safe l) parabLensBdry4D :=
        Metric.thickening_mono (hr_e_le_tw l) parabLensBdry4D
          (close2CollarEmbed_mem_thickening (Setup.item l).hr_e_pos (Setup.item l).hr_e_le
            (outerCollarAnnulus_mem_close2CollarDomain p))
      exact Set.disjoint_left.mp (Setup.hFor_disj l k hkl)
        ⟨_, Setup.htw_safe_for l hce_tw, rfl⟩
        ⟨swarmW04GCoreParam (Setup.item k).r_e x.1,
          parabLensInt2D_subset_parabLens2D
            (swarmW04G_coreParam_mem_intLens (Setup.item k).hr_e_pos (Setup.item k).hr_e_le
              (norm_le_one_of_closedD2 x)), hp.symm⟩
    bandStart := fun _ => 7 / 16
    bandStart_pos := fun _ => by norm_num
    bandStart_lt_half := fun _ => by norm_num
    band_regular_injective := fun k p q hp hq hnz hEq => by
      rw [hS_fram_eq, hS_fram_eq] at hEq
      have hdom : ∀ u : StandardHandle, (7 / 16 : ℝ) ≤ ‖(u.1 : Euc 2)‖ →
          euc2ProdToEuc4 ((1 / 2 : ℝ) • u.1.1, u.2.1) ∈ close2CollarDomain := fun u hu => by
        refine ⟨?_, ?_, ?_⟩ <;> rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
        · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          linarith [norm_le_one_of_closedD2 u.1]
        · linarith [norm_le_one_of_closedD2 u.2]
      by_cases hp7 : (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖
      · by_cases hq7 : (7 / 16 : ℝ) ≤ ‖(q.1 : Euc 2)‖
        · rw [hWd_band k p hp7, hWd_band k q hq7] at hEq
          have h4 := (Setup.item k).collarExt_injOn (hdom p hp7) (hdom q hq7) hEq
          have hpr := congrArg euc4ToEuc2Prod h4
          rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at hpr
          exact Prod.ext
            (Subtype.ext (smul_right_injective (Euc 2) (by norm_num : (1 / 2 : ℝ) ≠ 0) (Prod.mk.inj hpr).1))
            (Subtype.ext (Prod.mk.inj hpr).2)
        · have hq0 : (q.2 : Euc 2) = 0 := hq.resolve_right hq7
          have hp0 : (p.2 : Euc 2) ≠ 0 := hnz.resolve_right (not_not.mpr hq0)
          rw [hWd_band k p hp7] at hEq
          have hqcore : (Wd k).framing q = (Wd k).core q.1 := by
            change (Wd k).framing q = (Wd k).framing (q.1, ⟨0, mem_closedBall_self zero_le_one⟩)
            congr 1; exact Prod.ext rfl (Subtype.ext hq0)
          rw [hqcore] at hEq
          have hv := (hCore_eq_collar k q.1 _ (hdom p hp7) hEq.symm).1
          rw [euc4ToEuc2Prod_euc2ProdToEuc4] at hv
          exact absurd hv hp0
      · have hp0 : (p.2 : Euc 2) = 0 := hp.resolve_right hp7
        have hq0 : (q.2 : Euc 2) ≠ 0 := hnz.resolve_left (not_not.mpr hp0)
        have hq7 : (7 / 16 : ℝ) ≤ ‖(q.1 : Euc 2)‖ := hq.resolve_left hq0
        rw [hWd_band k q hq7] at hEq
        have hpcore : (Wd k).framing p = (Wd k).core p.1 := by
          change (Wd k).framing p = (Wd k).framing (p.1, ⟨0, mem_closedBall_self zero_le_one⟩)
          congr 1; exact Prod.ext rfl (Subtype.ext hp0)
        rw [hpcore] at hEq
        have hv := (hCore_eq_collar k p.1 _ (hdom q hq7) hEq).1
        rw [euc4ToEuc2Prod_euc2ProdToEuc4] at hv
        exact absurd hv hq0
    band_own_clear := fun k p hp7 hp1 => by
      rintro ⟨q, hq, hEq⟩
      rw [hS_fram_eq, hWd_band k p hp7, hS_col_eq, ← (Setup.item k).collarExt_eq q] at hEq
      have hdom : euc2ProdToEuc4 ((1 / 2 : ℝ) • p.1.1, p.2.1) ∈ close2CollarDomain := by
        refine ⟨?_, ?_, ?_⟩ <;> rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
        · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
        · linarith [norm_le_one_of_closedD2 p.2]
      have h4 := (Setup.item k).collarExt_injOn (outerCollarAnnulus_mem_close2CollarDomain q) hdom hEq
      have h1 := congrArg (fun z : Euc4 => (euc4ToEuc2Prod z).1) h4
      rw [euc4ToEuc2Prod_handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h1
      dsimp only at h1
      have hn : ‖(q.1.1 : Euc 2)‖ = (1 / 2 : ℝ) * ‖(p.1 : Euc 2)‖ := by
        rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hq12 : (1 / 2 : ℝ) ≤ ‖(q.1.1 : Euc 2)‖ := hq
      linarith
    band_foreign_clear := fun k l hkl p hp7 => by
      rintro ⟨q, hq⟩
      rw [hS_fram_eq, hWd_band k p hp7, hS_col_eq, ← (Setup.item l).collarExt_eq q] at hq
      have hdom : euc2ProdToEuc4 ((1 / 2 : ℝ) • p.1.1, p.2.1) ∈ close2CollarDomain := by
        refine ⟨?_, ?_, ?_⟩ <;> rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
        · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          linarith [norm_le_one_of_closedD2 p.1]
        · linarith [norm_le_one_of_closedD2 p.2]
      exact Set.disjoint_left.mp (F.N_pw hkl)
        (interior_subset ((Setup.item k).collarExt_sub_N ⟨_, hdom, rfl⟩))
        (hq ▸ interior_subset ((Setup.item l).collarExt_sub_N ⟨_, outerCollarAnnulus_mem_close2CollarDomain q, rfl⟩))
    whitney_transverse := fun k l x y hne hEq => by
      have hEq_core : (Wd k).core x = (Wd l).core y := by
        simpa [discCoreMap4D_eq_core, hS_core_eq] using hEq
      have hEq_Ψ : C.Ψ k (swarmW04LensLift (swarmW04GCoreParam (Setup.item k).r_e x.1)) =
          C.Ψ l (swarmW04LensLift (swarmW04GCoreParam (Setup.item l).r_e y.1)) := by
        rwa [hWd_core k x, hWd_core l y] at hEq_core
      have hne_p : (k, swarmW04GCoreParam (Setup.item k).r_e x.1) ≠
          (l, swarmW04GCoreParam (Setup.item l).r_e y.1) := fun h => hne (by
        obtain ⟨rfl, hp⟩ := Prod.mk.inj h
        exact Prod.ext rfl (Subtype.ext (swarmW04G_injective_coreParam
          (Setup.item k).hr_e_pos (Setup.item k).hr_e_le hp)))
      have hx_int := swarmW04G_coreParam_mem_intLens (Setup.item k).hr_e_pos (Setup.item k).hr_e_le
        (norm_le_one_of_closedD2 x)
      have hy_int := swarmW04G_coreParam_mem_intLens (Setup.item l).hr_e_pos (Setup.item l).hr_e_le
        (norm_le_one_of_closedD2 y)
      have htr0 := C.cross_transverse k l _ hx_int _ hy_int hne_p
      have hsign1 := swarmW04H2_tr_transport P.orient (C.hrW_pos k)
        (Setup.item k).hr_e_pos (Setup.item k).hr_e_le (C.contMDiffOn_Ψ k)
        (norm_le_one_of_closedD2 x) hEq_Ψ htr0
      have htr1 : IsManifoldTransverseAt 4
          (fun p => C.Ψ l (swarmW04LensLift p))
          (fun v => C.Ψ k (swarmW04LensLift (swarmW04GCoreParam (Setup.item k).r_e v)))
          (swarmW04GCoreParam (Setup.item l).r_e y.1) x.1 := by
        refine (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
          (α := fun p => C.Ψ l (swarmW04LensLift p))
          (β := fun v => C.Ψ k (swarmW04LensLift (swarmW04GCoreParam (Setup.item k).r_e v)))
          hEq_Ψ.symm).mp ?_
        rw [manifoldTransverseSign4D_swap P.orient
          (α := fun v => C.Ψ k (swarmW04LensLift (swarmW04GCoreParam (Setup.item k).r_e v)))
          (β := fun p => C.Ψ l (swarmW04LensLift p)) hEq_Ψ]
        exact hsign1
      have hsign2 := swarmW04H2_tr_transport P.orient (C.hrW_pos l)
        (Setup.item l).hr_e_pos (Setup.item l).hr_e_le (C.contMDiffOn_Ψ l)
        (norm_le_one_of_closedD2 y) hEq_Ψ.symm htr1
      have hsign3 : manifoldTransverseSign4D P.orient
          (fun v => C.Ψ k (swarmW04LensLift (swarmW04GCoreParam (Setup.item k).r_e v)))
          (fun v => C.Ψ l (swarmW04LensLift (swarmW04GCoreParam (Setup.item l).r_e v)))
          x.1 y.1 ≠ 0 := by
        rw [← manifoldTransverseSign4D_swap P.orient
          (α := fun v => C.Ψ k (swarmW04LensLift (swarmW04GCoreParam (Setup.item k).r_e v)))
          (β := fun v => C.Ψ l (swarmW04LensLift (swarmW04GCoreParam (Setup.item l).r_e v))) hEq_Ψ]
        exact hsign2
      -- Transport across `OpenD2` (since both `x.1` and `y.1` are strictly interior!)
      have hxy_open : (x : Euc 2) ∈ OpenD2 ∧ (y : Euc 2) ∈ OpenD2 := by
        by_cases hkl : k = l
        · subst hkl; exact hdo k x y (fun h => hne (Prod.ext rfl h)) hEq_core
        · constructor
          · by_contra hxnot
            have hxge : (7 / 16 : ℝ) ≤ ‖(x : Euc 2)‖ := by
              have : 1 ≤ ‖(x : Euc 2)‖ := by
                by_contra hlt; push Not at hlt; exact hxnot (mem_ball_zero_iff.mpr hlt)
              linarith
            have hdom : euc2ProdToEuc4 ((1 / 2 : ℝ) • x.1, 0) ∈ close2CollarDomain := by
              refine ⟨?_, ?_, ?_⟩ <;> rw [euc4ToEuc2Prod_euc2ProdToEuc4]
              · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
              · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
                linarith [norm_le_one_of_closedD2 x]
              · norm_num
            have hxcol := hWd_band k (x, ⟨0, mem_closedBall_self zero_le_one⟩) hxge
            change (Wd k).core x = (Setup.item k).collarExt _ at hxcol
            rw [hxcol, (Setup.item k).collarExt_def, Setup.hW'_m k, hWd_core l y] at hEq_core
            exact Set.disjoint_left.mp (Setup.hFor_disj k l (Ne.symm hkl))
              ⟨_, Setup.htw_safe_for k (Metric.thickening_mono (hr_e_le_tw k) parabLensBdry4D
                (close2CollarEmbed_mem_thickening (Setup.item k).hr_e_pos (Setup.item k).hr_e_le hdom)), rfl⟩
              ⟨_, parabLensInt2D_subset_parabLens2D hy_int, hEq_core.symm⟩
          · by_contra hynot
            have hyge : (7 / 16 : ℝ) ≤ ‖(y : Euc 2)‖ := by
              have : 1 ≤ ‖(y : Euc 2)‖ := by
                by_contra hlt; push Not at hlt; exact hynot (mem_ball_zero_iff.mpr hlt)
              linarith
            have hdom : euc2ProdToEuc4 ((1 / 2 : ℝ) • y.1, 0) ∈ close2CollarDomain := by
              refine ⟨?_, ?_, ?_⟩ <;> rw [euc4ToEuc2Prod_euc2ProdToEuc4]
              · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
              · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
                linarith [norm_le_one_of_closedD2 y]
              · norm_num
            have hycol := hWd_band l (y, ⟨0, mem_closedBall_self zero_le_one⟩) hyge
            change (Wd l).core y = (Setup.item l).collarExt _ at hycol
            rw [hycol, (Setup.item l).collarExt_def, Setup.hW'_m l, hWd_core k x] at hEq_core
            exact Set.disjoint_left.mp (Setup.hFor_disj l k hkl)
              ⟨_, Setup.htw_safe_for l (Metric.thickening_mono (hr_e_le_tw l) parabLensBdry4D
                (close2CollarEmbed_mem_thickening (Setup.item l).hr_e_pos (Setup.item l).hr_e_le hdom)), rfl⟩
              ⟨_, parabLensInt2D_subset_parabLens2D hx_int, hEq_core⟩
      have hgk : discCoreMap4D (S.whitney k) =ᶠ[𝓝 x.1]
          (fun v => C.Ψ k (swarmW04LensLift (swarmW04GCoreParam (Setup.item k).r_e v))) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hxy_open.1] with v hv
        rw [discCoreMap4D_eq_core (S.whitney k) ⟨v, Metric.ball_subset_closedBall hv⟩,
          hS_core_eq, hWd_core k]
      have hgl : discCoreMap4D (S.whitney l) =ᶠ[𝓝 y.1]
          (fun v => C.Ψ l (swarmW04LensLift (swarmW04GCoreParam (Setup.item l).r_e v))) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hxy_open.2] with v hv
        rw [discCoreMap4D_eq_core (S.whitney l) ⟨v, Metric.ball_subset_closedBall hv⟩,
          hS_core_eq, hWd_core l]
      have hsign_final : manifoldTransverseSign4D P.orient
          (discCoreMap4D (S.whitney k)) (discCoreMap4D (S.whitney l)) x.1 y.1 ≠ 0 := by
        rw [swarmW04E_sign_congr_nhds P.orient hgk]
        have hEq_m : C.Ψ k (swarmW04LensLift (swarmW04GCoreParam (Setup.item k).r_e x.1)) =
            discCoreMap4D (S.whitney l) y.1 := by
          rw [discCoreMap4D_eq_core (S.whitney l) y, hS_core_eq, hWd_core l y]; exact hEq_Ψ
        rw [← manifoldTransverseSign4D_swap P.orient
          (α := fun v => C.Ψ k (swarmW04LensLift (swarmW04GCoreParam (Setup.item k).r_e v)))
          (β := discCoreMap4D (S.whitney l)) hEq_m,
          swarmW04E_sign_congr_nhds P.orient hgl,
          manifoldTransverseSign4D_swap P.orient
            (α := fun v => C.Ψ k (swarmW04LensLift (swarmW04GCoreParam (Setup.item k).r_e v)))
            (β := fun v => C.Ψ l (swarmW04LensLift (swarmW04GCoreParam (Setup.item l).r_e v))) hEq_Ψ]
        exact hsign3
      exact (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
        (α := discCoreMap4D (S.whitney k))
        (β := discCoreMap4D (S.whitney l)) hEq).mp hsign_final hEq
    whitney_no_triple := fun k l m x y z hkl hkm hlm hEq1 hEq2 => by
      rw [hS_core_eq, hS_core_eq, hWd_core k x, hWd_core l y] at hEq1
      rw [hS_core_eq, hS_core_eq, hWd_core k x, hWd_core m z] at hEq2
      exact C.cross_no_triple k l m
        _ (swarmW04G_coreParam_mem_intLens (Setup.item k).hr_e_pos (Setup.item k).hr_e_le (norm_le_one_of_closedD2 x))
        _ (swarmW04G_coreParam_mem_intLens (Setup.item l).hr_e_pos (Setup.item l).hr_e_le (norm_le_one_of_closedD2 y))
        _ (swarmW04G_coreParam_mem_intLens (Setup.item m).hr_e_pos (Setup.item m).hr_e_le (norm_le_one_of_closedD2 z))
        (fun h => hkl (by obtain ⟨rfl, hp⟩ := Prod.mk.inj h
                          exact Prod.ext rfl (Subtype.ext (swarmW04G_injective_coreParam
                            (Setup.item k).hr_e_pos (Setup.item k).hr_e_le hp))))
        (fun h => hkm (by obtain ⟨rfl, hp⟩ := Prod.mk.inj h
                          exact Prod.ext rfl (Subtype.ext (swarmW04G_injective_coreParam
                            (Setup.item k).hr_e_pos (Setup.item k).hr_e_le hp))))
        (fun h => hlm (by obtain ⟨rfl, hp⟩ := Prod.mk.inj h
                          exact Prod.ext rfl (Subtype.ext (swarmW04G_injective_coreParam
                            (Setup.item l).hr_e_pos (Setup.item l).hr_e_le hp))))
        hEq1 hEq2
    cornerSide := fun _ => true
    pkg := pkg
    private_hit_room := fun k => by
      obtain ⟨x, hx⟩ := pkg.q_core k
      let z₀ : Euc4 := DiffTop.cliffordParam 1 (0, 0)
      have hz₀_tub : z₀ ∈ DiffTop.cliffordTubularNhd 1 := swarmW04H_cliffordParam_zero_mem_tubNhd
      have hz₀_4 : z₀ ∈ Metric.closedBall (0 : Euc4) 4 :=
        Metric.ball_subset_closedBall (close2_cliffordTubularNhd_one_subset_ball4 hz₀_tub)
      have hbd := close2CornerEmbedUnit_scaled_bounds true (Setup.item k).hε_c_pos
        (Setup.item k).hε_c_le (Metric.closedBall_subset_closedBall (by norm_num) hz₀_4)
      have hlift_q : ∀ y : ClosedD2, (S.whitney k).core y = q k →
          swarmW04LensLift (swarmW04GCoreParam (Setup.item k).r_e y.1) =
            close2CornerEmbedUnit true ((Setup.item k).ε_c • z₀) := by
        intro y hy
        rw [hS_core_eq, hWd_core k y] at hy
        change C.Ψ k (swarmW04LensLift (swarmW04GCoreParam (Setup.item k).r_e y.1)) =
          (Setup.item k).cornerChart.chart.scaledEmbed z₀ at hy
        rw [(Setup.item k).corner_scaledEmbed_eq z₀ hz₀_4] at hy
        have hyp_l := parabLensInt2D_subset_parabLens2D
          (swarmW04G_coreParam_mem_intLens (Setup.item k).hr_e_pos (Setup.item k).hr_e_le
            (norm_le_one_of_closedD2 y))
        obtain ⟨hyp_th, htw_eq⟩ := Setup.hOwn_pullback k _ hyp_l _
          (Metric.thickening_mono ((h16ε_le_ρ' k).trans (Setup.hρ'_le_own k)) parabLensBdry4D hbd.2.1) hy
        have hfix' : topTwistDiffeo (F.W k).m (close2CornerEmbedUnit true ((Setup.item k).ε_c • z₀)) =
            close2CornerEmbedUnit true ((Setup.item k).ε_c • z₀) :=
          topTwistDiffeo_eq_self_of_abs_ge (F.W k).m (by linarith only [hbd.2.2])
        exact Setup.htw_inj_big k ((swarmW04H2_lensLift_mem_thickening_bdry_iff _).mpr hyp_th)
          (Metric.thickening_mono ((h16ε_le_ρ' k).trans ((Setup.hρ'_le_tw k).trans (Setup.hρ_tw_le_inj k)))
            parabLensBdry4D hbd.2.1) (htw_eq.trans hfix'.symm)
      have hxl := hlift_q x hx
      refine ⟨x, hx, ?_, ?_, ?_⟩
      · refine norm_pos_iff.mpr fun hx0 => ?_
        rw [hx0, swarmW04H2_coreParam_zero (Setup.item k).hr_e_pos (Setup.item k).hr_e_le] at hxl
        have h1 := congrArg (fun v : Euc4 => v 1) hxl
        simp [swarmW04LensLift] at h1
        have := hbd.2.2; rw [← h1, abs_zero] at this; linarith
      · by_contra hge; push Not at hge
        have h12 : (3 / 16 : ℝ) ≤ ‖(1 / 2 : ℝ) • (x : Euc 2)‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
        obtain ⟨q0, hq0, hd0⟩ := close2Psi2_mem_thickening (Setup.item k).hr_e_pos (Setup.item k).hr_e_le
          (norm_close2RadU_quarter_ge h12)
        have hmem_th : swarmW04LensLift (swarmW04GCoreParam (Setup.item k).r_e x.1) ∈
            Metric.thickening (Setup.item k).r_e parabLensBdry4D :=
          (swarmW04H2_lensLift_mem_thickening_bdry_iff _).mpr
            (Metric.thickening_mono (by linarith [(Setup.item k).hr_e_pos]) parabLensBdry2D
              (Metric.mem_thickening_iff.mpr ⟨q0, hq0, hd0⟩))
        rw [hxl] at hmem_th
        exact Set.disjoint_left.mp
          (close2CornerEmbedUnit_tubNhd_disjoint_thickening true (Setup.item k).hε_c_pos
            (by linarith [(Setup.item k).hε_c_le]) (Setup.item k).hr_e_lt_corner)
          ⟨(Setup.item k).ε_c • z₀, ⟨z₀, hz₀_tub, rfl⟩, rfl⟩ hmem_th
      · intro l y hy
        by_cases hlk : l = k
        · subst hlk
          have hyl := hlift_q y hy
          have hpeq : swarmW04GCoreParam (Setup.item l).r_e y.1 =
              swarmW04GCoreParam (Setup.item l).r_e x.1 := by
            have := hyl.trans hxl.symm
            ext i; fin_cases i
            · simpa [swarmW04LensLift] using congrArg (fun v : Euc4 => v 1) this
            · simpa [swarmW04LensLift] using congrArg (fun v : Euc4 => v 2) this
          exact Prod.ext rfl (Subtype.ext (swarmW04G_injective_coreParam
            (Setup.item l).hr_e_pos (Setup.item l).hr_e_le hpeq))
        · exact absurd ⟨y, hy⟩ (pkg.q_clean k l (Ne.symm hlk))
  }, ref.core_eq, fun i => by change (ref.A'.G i).core = (A.G i).core; rw [ref.G_eq]⟩

end SetupAndAssembly

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.swarmW04H_exists_stage3Package
