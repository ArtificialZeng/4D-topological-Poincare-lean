/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_03A_MeridianCapPrimitives4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_04B_GlobalBBridge2Cycle4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwCaseAAlt_05_RealChartSignedWallFiberIff4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Seal_03_MultiCrossingV3BAssembly4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Path Alpha `V3B` Explicit Affine Straight-Chord 4D Tubular Chart on Actual Partner Cap `G.C y` (`SwAlphaBody_05`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwAlphaBody_05_AffineCleanChordOnPartnerCap4D`)

Zero-ODE, ultra-compact geometric keystone built strictly on **ALREADY-COMPILED** `.olean`s
(`R2B_03A`, `Sub25BInj_04B`, `SwCaseAAlt_05`, `Sub24Seal_03`) for direct consumption by
`@alpha-v3b-glue` (`SwV3BGlue_04_GuidedArcTubeChart4D`), `@alpha-finger-patch` (`SwFPatch_01`),
and `@sub25-bb-push` (`SwBBPush_03`):

1. **`swAlphaBody05_exists_clean_unit_ray_avoiding_finset`**:
   Given ANY `v₀ : Euc 2` and finite `F : Finset (Euc 2)` (`v₀ ∉ F`), produces a unit vector
   `d : Euc 2` (`‖d‖ = 1`) whose entire ray `{v₀ + t • d | 0 ≤ t}` misses `F`.
2. **`swAlphaBody05_chord_hit_boundary`**:
   Explicit positive exit time `t_max = -⟪v₀, d⟫ + √(⟪v₀, d⟫² + (1 - ‖v₀‖²)) > 0` where the
   straight chord `s ↦ v₀ + (s * t_max) • d` stays strictly in `OpenD2` on `[0, 1)`, hits `∂D²`
   transversely at `s = 1` (`0 < ⟪v₀ + t_max • d, d⟫`), and is globally affine.
3. **`swAlphaBody05_affineStrip4D`**:
   Global affine `SmoothEucDiffeo 4` sending `![s, y, n₁, n₂] ↦ (v₀ + (s * t_max) • d + y • d⊥, (n₁, n₂))`.
4. **`swAlphaBody05_actualPartnerCap_straightTubeChart`**:
   On the ACTUAL `(G, Sel, p : S2BPuncIdx Sel)` with partner `y = (Sel.partner p.1 p.2).1`,
   composes `(G.C y).disc.extMap` with `swAlphaBody05_affineStrip4D` and invokes compiled
   `r2b_injOn_open_nhds_of_compact` to deliver an **OPEN, `C^∞`, `Bijective fderiv`, GLOBALLY
   INJECTIVE 4D TUBULAR STRAIGHTENING CHART** `Φ_tube` on `Metric.thickening ε K_seg` containing
   `[0, 1] × {0}³`, sending:
   - `![0, 0, 0, 0] ↦ (G.C p.1).disc.core p.2.1` (the actual selected crossing!),
   - `![1, 0, 0, 0] ↦ (G.C y).disc.core (boundaryS1ToD2 w_att)` (actual boundary attaching point!),
   - `![s, 0, 0, 0]` (`0 < s < 1`) strictly off `s2bZopen Qv S1`, `s2bZcore sep y`, and EVERY other
     cap core `(G.C w).disc.core u`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical RealInnerProductSpace

/-! ## Section 1: Elementary Clean Unit Ray & Straight Chord to `∂D²` -/

section CleanStraightChord

/-- For any `v₀ : Euc 2` and finite `F : Finset (Euc 2)` (`v₀ ∉ F`), there exists a unit direction
`d : Euc 2` (`‖d‖ = 1`) whose entire closed half-ray `{v₀ + t • d | 0 ≤ t}` misses `F`. -/
theorem swAlphaBody05_exists_clean_unit_ray_avoiding_finset
    (v₀ : Euc 2) (F : Finset (Euc 2)) (hv₀ : v₀ ∉ F) :
    ∃ d : Euc 2, ‖d‖ = 1 ∧ ∀ t : ℝ, 0 ≤ t → v₀ + t • d ∉ (F : Set (Euc 2)) := by
  classical
  let dir : Euc 2 → Euc 2 := fun z => ‖z - v₀‖⁻¹ • (z - v₀)
  let B : Finset (Euc 2) := F.image dir
  let uOf : ℝ → Euc 2 := fun θ => WithLp.toLp 2 ![Real.cos θ, Real.sin θ]
  have huOf_inj : Set.InjOn uOf (Set.Ioo (0 : ℝ) 1) := by
    intro θ₁ h₁ θ₂ h₂ hEq
    have hsin : Real.sin θ₁ = Real.sin θ₂ := by
      simpa [uOf] using congrArg (fun w : Euc 2 => w 1) hEq
    have hpi : (1 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
    have hm₁ : θ₁ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [h₁.1], by linarith [h₁.2]⟩
    have hm₂ : θ₂ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [h₂.1], by linarith [h₂.2]⟩
    exact Real.strictMonoOn_sin.injOn hm₁ hm₂ hsin
  have hInf : (uOf '' Set.Ioo (0 : ℝ) 1).Infinite :=
    (Set.Ioo_infinite zero_lt_one).image huOf_inj
  obtain ⟨d, ⟨θ, _, rfl⟩, hd_notB⟩ := (hInf.sdiff B.finite_toSet).nonempty
  have hd_norm : ‖uOf θ‖ = 1 := by
    have hsq : ‖uOf θ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [uOf, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      exact Real.cos_sq_add_sin_sq θ
    nlinarith [norm_nonneg (uOf θ)]
  refine ⟨uOf θ, hd_norm, fun t ht hmem => ?_⟩
  rcases eq_or_lt_of_le ht with rfl | ht0
  · simp only [zero_smul, add_zero] at hmem; exact hv₀ hmem
  · have hsub : (v₀ + t • uOf θ) - v₀ = t • uOf θ := add_sub_cancel_left _ _
    have hnt : ‖(v₀ + t • uOf θ) - v₀‖ = t := by
      rw [hsub, norm_smul, Real.norm_of_nonneg ht0.le, hd_norm, mul_one]
    have hdir : dir (v₀ + t • uOf θ) = uOf θ := by
      dsimp only [dir]; rw [hnt, hsub, smul_smul, inv_mul_cancel₀ ht0.ne', one_smul]
    exact hd_notB (Finset.mem_image.mpr ⟨v₀ + t • uOf θ, hmem, hdir⟩)

/-- Explicit positive boundary-exit time `t_max > 0` for the straight chord `s ↦ v₀ + (s * t_max) • d`
from `‖v₀‖ < 1` along unit vector `d` (`‖d‖ = 1`), hitting `∂D²` transversely at `s = 1`. -/
theorem swAlphaBody05_chord_hit_boundary
    {v₀ d : Euc 2} (hv₀ : ‖v₀‖ < 1) (hd : ‖d‖ = 1) :
    let b : ℝ := ⟪v₀, d⟫
    let disc : ℝ := b ^ 2 + (1 - ‖v₀‖ ^ 2)
    let t_max : ℝ := -b + Real.sqrt disc
    0 < t_max ∧ ‖v₀ + t_max • d‖ = 1 ∧
    (∀ s : ℝ, 0 ≤ s → s < 1 → ‖v₀ + (s * t_max) • d‖ < 1) ∧
    0 < ⟪v₀ + t_max • d, d⟫ := by
  intro b disc t_max
  have hv2 : ‖v₀‖ ^ 2 < 1 := by nlinarith [norm_nonneg v₀]
  have hdisc_gt : b ^ 2 < disc := by dsimp [disc]; linarith
  have hdisc_nn : 0 ≤ disc := le_trans (sq_nonneg b) hdisc_gt.le
  have hsqrt_pos : 0 < Real.sqrt disc := Real.sqrt_pos.mpr (lt_of_le_of_lt (sq_nonneg b) hdisc_gt)
  have hsqrt_sq : Real.sqrt disc ^ 2 = disc := Real.sq_sqrt hdisc_nn
  have hsqrt_gt_abs : |b| < Real.sqrt disc := by
    have h1 : |b| ^ 2 < Real.sqrt disc ^ 2 := by rw [sq_abs, hsqrt_sq]; exact hdisc_gt
    nlinarith [abs_nonneg b, hsqrt_pos]
  have ht_pos : 0 < t_max := by dsimp [t_max]; linarith [(abs_lt.mp hsqrt_gt_abs).2]
  have hnorm_sq : ∀ t : ℝ, ‖v₀ + t • d‖ ^ 2 = ‖v₀‖ ^ 2 + 2 * t * b + t ^ 2 := fun t => by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, hd, mul_one, sq_abs]
    change ‖v₀‖ ^ 2 + 2 * (t * b) + t ^ 2 = _
    ring
  have h1_sq : ‖v₀ + t_max • d‖ ^ 2 = 1 := by
    rw [hnorm_sq t_max]
    have hcalc : ‖v₀‖ ^ 2 + 2 * t_max * b + t_max ^ 2 = ‖v₀‖ ^ 2 - b ^ 2 + Real.sqrt disc ^ 2 := by
      dsimp [t_max]; ring
    rw [hcalc, hsqrt_sq]; dsimp [disc]; ring
  have h1 : ‖v₀ + t_max • d‖ = 1 := by nlinarith [norm_nonneg (v₀ + t_max • d)]
  have hlt : ∀ s : ℝ, 0 ≤ s → s < 1 → ‖v₀ + (s * t_max) • d‖ < 1 := fun s hs0 hs1 => by
    set t := s * t_max
    have ht0 : 0 ≤ t := mul_nonneg hs0 ht_pos.le
    have htt : t < t_max := by nlinarith [ht_pos]
    have hfac : ‖v₀ + t • d‖ ^ 2 - 1 = (t - t_max) * (t + b + Real.sqrt disc) := by
      rw [hnorm_sq t]
      have hsub : ‖v₀‖ ^ 2 - 1 = b ^ 2 - Real.sqrt disc ^ 2 := by rw [hsqrt_sq]; dsimp [disc]; ring
      calc ‖v₀‖ ^ 2 + 2 * t * b + t ^ 2 - 1
          = (‖v₀‖ ^ 2 - 1) + 2 * t * b + t ^ 2 := by ring
        _ = (b ^ 2 - Real.sqrt disc ^ 2) + 2 * t * b + t ^ 2 := by rw [hsub]
        _ = (t - (-b + Real.sqrt disc)) * (t + b + Real.sqrt disc) := by ring
    have hpos2 : 0 < t + b + Real.sqrt disc := by linarith [(abs_lt.mp hsqrt_gt_abs).1]
    have hneg : ‖v₀ + t • d‖ ^ 2 < 1 := by nlinarith [mul_neg_of_neg_of_pos (sub_neg.mpr htt) hpos2]
    nlinarith [norm_nonneg (v₀ + t • d)]
  have htrans : 0 < ⟪v₀ + t_max • d, d⟫ := by
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hd, one_pow, mul_one]
    change 0 < b + t_max
    dsimp [t_max]; linarith
  exact ⟨ht_pos, h1, hlt, htrans⟩

/-! ## Section 2: Global Affine 4D Strip Diffeomorphism `swAlphaBody05_affineStrip4D` -/

/-- Orthogonal unit vector `d⊥ = (-d 1, d 0)` in `Euc 2`. -/
def swAlphaBody05Ortho (d : Euc 2) : Euc 2 :=
  WithLp.toLp 2 ![-d 1, d 0]

private lemma swAlphaBody05_ortho_props {d : Euc 2} (hd : ‖d‖ = 1) :
    ‖swAlphaBody05Ortho d‖ = 1 ∧ ⟪d, swAlphaBody05Ortho d⟫ = 0 ∧ ⟪swAlphaBody05Ortho d, d⟫ = 0 := by
  have hnsq : ‖swAlphaBody05Ortho d‖ ^ 2 = ‖d‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [swAlphaBody05Ortho, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, abs_neg, sq_abs]
    ring
  have hn1 : ‖swAlphaBody05Ortho d‖ = 1 := by
    rw [hd, one_pow] at hnsq; nlinarith [norm_nonneg (swAlphaBody05Ortho d)]
  have hdot : ⟪d, swAlphaBody05Ortho d⟫ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [swAlphaBody05Ortho, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      star_trivial]
    ring
  exact ⟨hn1, hdot, by rw [real_inner_comm, hdot]⟩

/-- Global affine 4D strip diffeomorphism `![s, y, n₁, n₂] ↦ (v₀ + (s * t_max) • d + y • d⊥, (n₁, n₂))`. -/
def swAlphaBody05_affineStrip4D (v₀ d : Euc 2) {t_max : ℝ} (hd : ‖d‖ = 1) (ht : 0 < t_max) :
    SmoothEucDiffeo 4 := by
  let dPerp := swAlphaBody05Ortho d
  have hO := swAlphaBody05_ortho_props hd
  let toF : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 (v₀ + (z 0 * t_max) • d + z 1 • dPerp, WithLp.toLp 2 ![z 2, z 3])
  let invF : Euc4 → Euc4 := fun w =>
    let u := (euc4ToEuc2Prod w).1 - v₀
    let v := (euc4ToEuc2Prod w).2
    WithLp.toLp 2 ![⟪u, d⟫ / t_max, ⟪u, dPerp⟫, v 0, v 1]
  have hleft : ∀ z : Euc4, invF (toF z) = z := fun z => by
    have hu : (euc4ToEuc2Prod (toF z)).1 - v₀ = (z 0 * t_max) • d + z 1 • dPerp := by
      dsimp only [toF]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, add_assoc, add_sub_cancel_left]
    have hv : (euc4ToEuc2Prod (toF z)).2 = WithLp.toLp 2 ![z 2, z 3] := by
      dsimp only [toF]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    ext i; fin_cases i
    · change ⟪(euc4ToEuc2Prod (toF z)).1 - v₀, d⟫ / t_max = z 0
      rw [hu, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hd, one_pow, mul_one, hO.2.2, mul_zero, add_zero,
        mul_div_cancel_right₀ _ ht.ne']
    · change ⟪(euc4ToEuc2Prod (toF z)).1 - v₀, dPerp⟫ = z 1
      rw [hu, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        hO.2.1, mul_zero, zero_add, real_inner_self_eq_norm_sq, hO.1, one_pow, mul_one]
    · change (euc4ToEuc2Prod (toF z)).2 0 = z 2; rw [hv]; rfl
    · change (euc4ToEuc2Prod (toF z)).2 1 = z 3; rw [hv]; rfl
  have hright : ∀ w : Euc4, toF (invF w) = w := fun w => by
    let u := (euc4ToEuc2Prod w).1 - v₀
    have hu_decomp : (⟪u, d⟫ / t_max * t_max) • d + ⟪u, dPerp⟫ • dPerp = u := by
      rw [div_mul_cancel₀ _ ht.ne']
      have hd2 : d 0 * d 0 + d 1 * d 1 = 1 := by
        have h := EuclideanSpace.norm_sq_eq d
        rw [Fin.sum_univ_two, hd, one_pow] at h
        simp only [Real.norm_eq_abs, sq_abs] at h; nlinarith
      have hd0 : dPerp 0 = -d 1 := rfl
      have hd1 : dPerp 1 = d 0 := rfl
      have hu_d : ⟪u, d⟫ = d 0 * u 0 + d 1 * u 1 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
        simp only [star_trivial]
      have hu_dp : ⟪u, dPerp⟫ = (-d 1) * u 0 + d 0 * u 1 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
        simp only [hd0, hd1, star_trivial]
      ext i; fin_cases i
      · change ⟪u, d⟫ * d 0 + ⟪u, dPerp⟫ * dPerp 0 = u 0
        rw [hu_d, hu_dp, hd0]; linear_combination u 0 * hd2
      · change ⟪u, d⟫ * d 1 + ⟪u, dPerp⟫ * dPerp 1 = u 1
        rw [hu_d, hu_dp, hd1]; linear_combination u 1 * hd2
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod w]
    dsimp only [toF, invF]
    congr 1; apply Prod.ext
    · change v₀ + (⟪u, d⟫ / t_max * t_max) • d + ⟪u, dPerp⟫ • dPerp = (euc4ToEuc2Prod w).1
      rw [add_assoc, hu_decomp]; dsimp only [u]; exact add_sub_cancel _ _
    · ext i; fin_cases i <;> rfl
  have hto_cd : ContDiff ℝ ∞ toF := by
    have hcoord (i : Fin 4) : ContDiff ℝ ∞ (fun z : Euc4 => z i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    have h1 : ContDiff ℝ ∞ (fun z : Euc4 => v₀ + (z 0 * t_max) • d + z 1 • dPerp) :=
      (contDiff_const.add (((hcoord 0).mul contDiff_const).smul contDiff_const)).add
        ((hcoord 1).smul contDiff_const)
    have h2 : ContDiff ℝ ∞ (fun z : Euc4 => (WithLp.toLp 2 ![z 2, z 3] : Euc 2)) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.contDiff.comp
        (contDiff_pi.mpr fun i => by fin_cases i; exact hcoord 2; exact hcoord 3)
    exact euc2ProdToEuc4CLM.contDiff.comp (h1.prodMk h2)
  have hinv_cd : ContDiff ℝ ∞ invF := by
    have hu_cd : ContDiff ℝ ∞ (fun w : Euc4 => (euc4ToEuc2Prod w).1 - v₀) :=
      euc4FstCLM.contDiff.sub contDiff_const
    have hv_cd : ContDiff ℝ ∞ (fun w : Euc4 => (euc4ToEuc2Prod w).2) := euc4SndCLM.contDiff
    have h_in (v : Euc 2) : ContDiff ℝ ∞ (fun w : Euc4 => ⟪(euc4ToEuc2Prod w).1 - v₀, v⟫) := by
      have hEq : (fun w : Euc4 => ⟪(euc4ToEuc2Prod w).1 - v₀, v⟫) =
          fun w => v 0 * ((euc4ToEuc2Prod w).1 - v₀) 0 + v 1 * ((euc4ToEuc2Prod w).1 - v₀) 1 := by
        funext w
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
        simp only [star_trivial]
      rw [hEq]
      exact (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hu_cd)).add
        (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hu_cd))
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.contDiff.comp
      (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact (h_in d).div_const t_max
    · exact h_in dPerp
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hv_cd
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hv_cd
  exact ⟨⟨toF, invF, hleft, hright⟩, hto_cd, hinv_cd⟩

lemma swAlphaBody05_affineStrip4D_axis (v₀ d : Euc 2) {t_max : ℝ} (hd : ‖d‖ = 1) (ht : 0 < t_max)
    (s : ℝ) :
    (swAlphaBody05_affineStrip4D v₀ d hd ht).toEquiv (WithLp.toLp 2 ![s, 0, 0, 0]) =
      euc2ProdToEuc4 (v₀ + (s * t_max) • d, 0) := by
  unfold swAlphaBody05_affineStrip4D
  dsimp only [Equiv.coe_fn_mk]
  congr 1; apply Prod.ext
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_smul, add_zero]
  · ext i; fin_cases i <;> rfl

end CleanStraightChord

/-! ## Section 3: Actual Partner-Cap Injective `C^∞` 4D Tubular Straightening Chart -/

section ActualPartnerCapTubeChart

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}

private lemma swAlphaBody05_crossingPreimages_finite
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
    {v : ClosedD2 | ∃ (w : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (u : ClosedD2),
      (w, u) ≠ (y, v) ∧ (G.C y).disc.core v = (G.C w).disc.core u}.Finite := by
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hCpt : IsCompact (Set.range (G.C y).disc.core) := isCompact_range (G.C y).disc.core.continuous
  have hHitIdx_fin := G.lf.finite_nonempty_inter_compact hCpt
  have hSelf : {v : ClosedD2 | ∃ u : ClosedD2, u ≠ v ∧ (G.C y).disc.core v = (G.C y).disc.core u}.Finite :=
    ((G.self_fin y).image Prod.fst).subset fun v ⟨u, huv, heq⟩ => ⟨(v, u), ⟨huv.symm, heq⟩, rfl⟩
  have hCross : (⋃ w ∈ {w | (Set.range (G.C w).disc.framing ∩ Set.range (G.C y).disc.core).Nonempty},
      if hne : y = w then (∅ : Set ClosedD2) else
        Prod.fst '' {p : ClosedD2 × ClosedD2 | (G.C y).disc.core p.1 = (G.C w).disc.core p.2}).Finite :=
    hHitIdx_fin.biUnion fun w _ => by
      split_ifs with hne
      · exact Set.finite_empty
      · exact (G.pair_fin y w hne).image Prod.fst
  refine (hSelf.union hCross).subset ?_
  rintro v ⟨w, u, hne, heq⟩
  by_cases hwy : y = w
  · subst hwy; exact Or.inl ⟨u, fun huv => hne (by rw [huv]), heq⟩
  · refine Or.inr (Set.mem_iUnion₂.mpr ⟨w, ⟨(G.C y).disc.core v,
      heq ▸ (G.C w).disc.range_core_subset ⟨u, rfl⟩, ⟨v, rfl⟩⟩, ?_⟩)
    rw [dite_eq_right hwy]; exact ⟨(v, u), heq, rfl⟩

/-- **Actual Partner-Cap Injective `C^∞` 4D Tubular Straightening Chart (`swAlphaBody05_actualPartnerCap_straightTubeChart`)**:
On the ACTUAL `(G, Sel, p : S2BPuncIdx Sel)` with partner `y = (Sel.partner p.1 p.2).1`, constructs:
- a unit direction `d` (`‖d‖ = 1`), exit time `t_max > 0`, boundary exit `w_att : BoundaryS1`,
- an affine 4D strip diffeo `Ψ_aff : SmoothEucDiffeo 4`,
- an open 4D tube `U_tube := Metric.thickening ε K_seg` around `[0, 1] × {0}³` (`ε > 0`),
such that `Φ_tube := (G.C y).disc.extMap ∘ Ψ_aff.toEquiv` is:
1. `ContMDiffOn ∞`, `Bijective (fderiv ℝ ...)`, and **GLOBALLY `InjOn Φ_tube U_tube`**,
2. `Φ_tube ![0, 0, 0, 0] = (G.C p.1).disc.core p.2.1` (actual selected crossing!),
3. `Φ_tube ![1, 0, 0, 0] = (G.C y).disc.core (boundaryS1ToD2 w_att)` (actual boundary attaching core!),
4. For every `s ∈ (0, 1)`: `Φ_tube ![s, 0, 0, 0]` avoids `s2bZopen Qv S1`, `s2bZcore sep y`, AND
   every other cap core `(G.C w).disc.core u`! -/
theorem swAlphaBody05_actualPartnerCap_straightTubeChart
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G)
    (p : S2BPuncIdx Sel) :
    let y := (Sel.partner p.1 p.2).1
    let v₀ : ClosedD2 := (Sel.partner p.1 p.2).2
    let K_seg : Set Euc4 := {z : Euc4 | z 0 ∈ Set.Icc (0 : ℝ) 1 ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0}
    ∃ (d : Euc 2) (t_max ε : ℝ) (w_att : BoundaryS1) (Ψ_aff : SmoothEucDiffeo 4),
      ‖d‖ = 1 ∧ 0 < t_max ∧ 0 < ε ∧
      w_att.1 = v₀.1 + t_max • d ∧
      (∀ s : ℝ, Ψ_aff.toEquiv (WithLp.toLp 2 ![s, 0, 0, 0]) = euc2ProdToEuc4 (v₀.1 + (s * t_max) • d, 0)) ∧
      let Φ_tube : Euc4 → M := (G.C y).disc.extMap ∘ Ψ_aff.toEquiv
      let U_tube : Set Euc4 := Metric.thickening ε K_seg
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_tube U_tube ∧
      (∀ z ∈ U_tube, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_tube z) ∘ Φ_tube) z)) ∧
      Set.InjOn Φ_tube U_tube ∧
      Φ_tube (WithLp.toLp 2 ![0, 0, 0, 0]) = (G.C p.1).disc.core p.2.1 ∧
      Φ_tube (WithLp.toLp 2 ![1, 0, 0, 0]) = (G.C y).disc.core (boundaryS1ToD2 w_att) ∧
      (∀ s : ℝ, 0 ≤ s → s < 1 →
        Φ_tube (WithLp.toLp 2 ![s, 0, 0, 0]) ∉ s2bZopen Qv S1 ∧
        Φ_tube (WithLp.toLp 2 ![s, 0, 0, 0]) ∉ s2bZcore sep y) ∧
      (∀ s : ℝ, 0 < s → s ≤ 1 →
        ∀ (w : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (u : ClosedD2),
          (w, u.1) ≠ (y, v₀.1 + (s * t_max) • d) →
            Φ_tube (WithLp.toLp 2 ![s, 0, 0, 0]) ≠ (G.C w).disc.core u) := by
  classical
  intro y v₀ K_seg
  have hv₀_lt : ‖v₀.1‖ < 1 := (Sel.partner_lt_rcol p.1 p.2).trans (G.hr_col y).2
  let S_all : Set ClosedD2 := {v : ClosedD2 | ∃ (w : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (u : ClosedD2), (w, u) ≠ (y, v) ∧ (G.C y).disc.core v = (G.C w).disc.core u}
  have hS_fin : S_all.Finite := swAlphaBody05_crossingPreimages_finite G y
  let F_other : Finset (Euc 2) := (hS_fin.image (fun v : ClosedD2 => v.1)).toFinset.erase v₀.1
  have hv₀_ok : v₀.1 ∉ F_other := Finset.notMem_erase v₀.1 _
  obtain ⟨d, hd, hray⟩ := swAlphaBody05_exists_clean_unit_ray_avoiding_finset v₀.1 F_other hv₀_ok
  obtain ⟨ht0, h1, hlt, _⟩ := swAlphaBody05_chord_hit_boundary hv₀_lt hd
  let t_max : ℝ := -⟪v₀.1, d⟫ + Real.sqrt (⟪v₀.1, d⟫ ^ 2 + (1 - ‖v₀.1‖ ^ 2))
  change 0 < t_max at ht0
  change ‖v₀.1 + t_max • d‖ = 1 at h1
  change ∀ s : ℝ, 0 ≤ s → s < 1 → ‖v₀.1 + (s * t_max) • d‖ < 1 at hlt
  let w_att : BoundaryS1 := ⟨v₀.1 + t_max • d, mem_sphere_zero_iff_norm.mpr h1⟩
  let Ψ_aff : SmoothEucDiffeo 4 := swAlphaBody05_affineStrip4D v₀.1 d hd ht0
  let Φ_tube : Euc4 → M := (G.C y).disc.extMap ∘ Ψ_aff.toEquiv
  have hchord_le1 : ∀ s : ℝ, s ∈ Set.Icc (0 : ℝ) 1 → ‖v₀.1 + (s * t_max) • d‖ ≤ 1 := fun s hs => by
    rcases eq_or_lt_of_le hs.2 with rfl | hlt1
    · rw [one_mul, h1]
    · exact (hlt s hs.1 hlt1).le
  have haxis_core : ∀ (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1),
      Φ_tube (WithLp.toLp 2 ![s, 0, 0, 0]) =
        (G.C y).disc.core ⟨v₀.1 + (s * t_max) • d, mem_closedBall_zero_iff.mpr (hchord_le1 s hs)⟩ := fun s hs => by
    change (G.C y).disc.extMap (Ψ_aff.toEquiv (WithLp.toLp 2 ![s, 0, 0, 0])) = _
    rw [swAlphaBody05_affineStrip4D_axis v₀.1 d hd ht0 s]
    exact (G.C y).disc.extMap_eq (⟨v₀.1 + (s * t_max) • d, mem_closedBall_zero_iff.mpr (hchord_le1 s hs)⟩,
      ⟨0, mem_closedBall_self zero_le_one⟩)
  have haxis_avoid_all : ∀ (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1)
      (w : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (u : ClosedD2),
      (w, u.1) ≠ (y, v₀.1 + (s * t_max) • d) →
      Φ_tube (WithLp.toLp 2 ![s, 0, 0, 0]) ≠ (G.C w).disc.core u := by
    intro s hs0 hs1 w u hne hhit
    let vs : ClosedD2 := ⟨v₀.1 + (s * t_max) • d, mem_closedBall_zero_iff.mpr (hchord_le1 s ⟨hs0.le, hs1⟩)⟩
    rw [haxis_core s ⟨hs0.le, hs1⟩] at hhit
    have hne_pair : (w, u) ≠ (y, vs) := fun he => hne (by
      have h1' := congrArg Prod.fst he
      have h2' := congrArg (fun q => (q.2 : Euc 2)) he
      exact Prod.ext h1' h2')
    have hne_v₀ : vs.1 ≠ v₀.1 := fun he => by
      have h0 : (s * t_max) • d = 0 := by
        have : v₀.1 + (s * t_max) • d = v₀.1 := he
        exact add_left_cancel (this.trans (add_zero v₀.1).symm)
      have hn := congrArg norm h0
      rw [norm_smul, norm_zero, Real.norm_of_nonneg (mul_nonneg hs0.le ht0.le), hd, mul_one] at hn
      exact (mul_pos hs0 ht0).ne' hn
    have hmemF : v₀.1 + (s * t_max) • d ∈ (F_other : Set (Euc 2)) :=
      Finset.mem_erase.mpr ⟨hne_v₀, (Set.Finite.mem_toFinset _).mpr ⟨vs, ⟨w, u, hne_pair, hhit⟩, rfl⟩⟩
    exact hray (s * t_max) (mul_nonneg hs0.le ht0.le) hmemF
  -- Build open injective tube via `r2b_injOn_open_nhds_of_compact` on `K_seg`.
  obtain ⟨U_bij, hUbij_open, hUbij_sub, hUbij⟩ := (G.C y).exists_open_bij_nhds
  let UF : Set Euc4 := Ψ_aff.toEquiv ⁻¹' U_bij
  have hUF_open : IsOpen UF := hUbij_open.preimage Ψ_aff.contDiff_toFun.continuous
  have hK_eq_img : K_seg = (fun s : ℝ => (WithLp.toLp 2 ![s, 0, 0, 0] : Euc4)) '' Set.Icc 0 1 := by
    ext z; constructor
    · rintro ⟨hs, h1', h2', h3'⟩
      refine ⟨z 0, hs, ?_⟩
      ext i; fin_cases i <;> simp [h1', h2', h3']
    · rintro ⟨s, hs, rfl⟩; exact ⟨hs, rfl, rfl, rfl⟩
  have hK_cpt : IsCompact K_seg := by
    rw [hK_eq_img]
    have hcont : Continuous (fun s : ℝ => (WithLp.toLp 2 ![s, 0, 0, 0] : Euc4)) :=
      (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp
        (continuous_pi fun i => by fin_cases i; exact continuous_id; all_goals exact continuous_const)
    exact isCompact_Icc.image hcont
  have hK_sub : K_seg ⊆ UF := by
    intro z hz
    rw [hK_eq_img] at hz
    rcases hz with ⟨s, hs, rfl⟩
    change Ψ_aff.toEquiv (WithLp.toLp 2 ![s, 0, 0, 0]) ∈ U_bij
    rw [swAlphaBody05_affineStrip4D_axis v₀.1 d hd ht0 s]
    exact hUbij_sub ⟨(⟨v₀.1 + (s * t_max) • d, mem_closedBall_zero_iff.mpr (hchord_le1 s hs)⟩,
      ⟨0, mem_closedBall_self zero_le_one⟩), trivial, rfl⟩
  have hΦ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_tube UF :=
    ((G.C y).disc.contMDiff_extMap.contMDiffOn (s := Set.univ)).comp
      Ψ_aff.contDiff_toFun.contMDiff.contMDiffOn (fun _ _ => Set.mem_univ _)
  have hΦ_bij : ∀ z ∈ UF, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_tube z) ∘ Φ_tube) z) := by
    intro z hz
    let c := chartAt Euc4 (Φ_tube z)
    have hD1 : DifferentiableAt ℝ (c ∘ (G.C y).disc.extMap) (Ψ_aff.toEquiv z) :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (c.open_source.mem_nhds (mem_chart_source Euc4 _))).comp (Ψ_aff.toEquiv z)
          ((G.C y).disc.contMDiff_extMap.contMDiffAt))).differentiableAt (by simp)
    have hD2 : DifferentiableAt ℝ Ψ_aff.toEquiv z :=
      (Ψ_aff.contDiff_toFun.differentiable (by simp)) z
    change Function.Bijective (fderiv ℝ ((c ∘ (G.C y).disc.extMap) ∘ Ψ_aff.toEquiv) z)
    rw [fderiv_comp z hD1 hD2]
    exact (hUbij (Ψ_aff.toEquiv z) hz).comp (Ψ_aff.bijective_fderiv z)
  have hΦ_inj_K : Set.InjOn Φ_tube K_seg := by
    intro z₁ hz₁ z₂ hz₂ hEq
    rw [hK_eq_img] at hz₁ hz₂
    rcases hz₁ with ⟨s₁, hs₁, rfl⟩
    rcases hz₂ with ⟨s₂, hs₂, rfl⟩
    by_contra hne_z
    have hne_s : s₁ ≠ s₂ := fun hs => hne_z (by rw [hs])
    have hne_pt : v₀.1 + (s₁ * t_max) • d ≠ v₀.1 + (s₂ * t_max) • d := fun hp => by
      have h0 : ((s₁ - s₂) * t_max) • d = 0 := by
        have : (s₁ * t_max) • d = (s₂ * t_max) • d := add_left_cancel hp
        calc ((s₁ - s₂) * t_max) • d = (s₁ * t_max) • d - (s₂ * t_max) • d := by
              rw [sub_mul, sub_smul]
          _ = 0 := sub_eq_zero.mpr this
      have hn := congrArg norm h0
      rw [norm_smul, norm_zero, Real.norm_eq_abs, hd, mul_one, abs_eq_zero] at hn
      exact hne_s (sub_eq_zero.mp ((mul_eq_zero.mp hn).resolve_right ht0.ne'))
    rcases eq_or_lt_of_le hs₁.1 with rfl | hs₁_pos
    · have hs₂_pos : 0 < s₂ := lt_of_le_of_ne hs₂.1 hne_s
      let u₁ : ClosedD2 := ⟨v₀.1 + ((0 : ℝ) * t_max) • d, mem_closedBall_zero_iff.mpr (hchord_le1 0 hs₁)⟩
      exact haxis_avoid_all s₂ hs₂_pos hs₂.2 y u₁ (fun hp => hne_pt (congrArg Prod.snd hp))
        (hEq.symm.trans (haxis_core 0 hs₁))
    · let u₂ : ClosedD2 := ⟨v₀.1 + (s₂ * t_max) • d, mem_closedBall_zero_iff.mpr (hchord_le1 s₂ hs₂)⟩
      exact haxis_avoid_all s₁ hs₁_pos hs₁.2 y u₂ (fun hp => hne_pt (congrArg Prod.snd hp).symm)
        (hEq.trans (haxis_core s₂ hs₂))
  obtain ⟨ε, hε0, hε_sub, hε_inj⟩ :=
    r2b_injOn_open_nhds_of_compact hUF_open hK_cpt hK_sub hΦ_cd hΦ_bij hΦ_inj_K
  refine ⟨d, t_max, ε, w_att, Ψ_aff, hd, ht0, hε0, rfl,
    swAlphaBody05_affineStrip4D_axis v₀.1 d hd ht0,
    hΦ_cd.mono hε_sub, fun z hz => hΦ_bij z (hε_sub hz), hε_inj, ?_, ?_, ?_, haxis_avoid_all⟩
  · change Φ_tube (WithLp.toLp 2 ![0, 0, 0, 0]) = _
    rw [haxis_core 0 ⟨le_rfl, zero_le_one⟩]
    have h0 : (⟨v₀.1 + ((0 : ℝ) * t_max) • d, mem_closedBall_zero_iff.mpr (hchord_le1 0 ⟨le_rfl, zero_le_one⟩)⟩ : ClosedD2) = v₀ :=
      Subtype.ext (by simp)
    rw [h0]
    exact (Sel.partner_hit p.1 p.2).symm
  · change Φ_tube (WithLp.toLp 2 ![1, 0, 0, 0]) = _
    rw [haxis_core 1 ⟨zero_le_one, le_rfl⟩]
    congr 1; exact Subtype.ext (by simp [w_att, boundaryS1ToD2])
  · intro s hs0 hs1
    change Φ_tube (WithLp.toLp 2 ![s, 0, 0, 0]) ∉ s2bZopen Qv S1 ∧
      Φ_tube (WithLp.toLp 2 ![s, 0, 0, 0]) ∉ s2bZcore sep y
    rw [haxis_core s ⟨hs0, hs1.le⟩]
    exact ⟨G.open_disj y _ (mem_ball_zero_iff.mpr (hlt s hs0 hs1)),
      Set.disjoint_left.mp (G.core_disj y) ⟨_, rfl⟩⟩

end ActualPartnerCapTubeChart

#print axioms swAlphaBody05_exists_clean_unit_ray_avoiding_finset
#print axioms swAlphaBody05_chord_hit_boundary
#print axioms swAlphaBody05_affineStrip4D
#print axioms swAlphaBody05_affineStrip4D_axis
#print axioms swAlphaBody05_actualPartnerCap_straightTubeChart

end Poincare4DModern.Core
