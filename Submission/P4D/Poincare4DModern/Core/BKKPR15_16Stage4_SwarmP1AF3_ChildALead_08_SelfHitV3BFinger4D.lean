/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_07B_ControlledSelfBBTransfer4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_02_AnnulusSeam4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Path Alpha — Module `ChildALead_08`: Exact `#235` Exit-Rim Regular Annulus, `#229` `rotAngle2D` Fiber-Constancy (`hFiber_iff`), & Single-Branch Self-Hit / Multi-Crossing Localized Finger-Push Engine
(`BKKPR15_16Stage4_SwarmP1AF3_ChildALead_08_SelfHitV3BFinger4D`)

Zero-overlap Path Alpha geometry & multi-crossing support module designed directly for consumption
by `@sub25-bb-push` (`SwBBPush_02`), `@p1b-1a-sub4` (`Sub24Prot_04A`), `@f3-sub2-45` (`Sub24_07B`),
and `@sub24-seal` (`Sub24Seal_03`):

1. **Section 1 — Exact `#235` Exit-Rim `Cdx25B2RegularAnnulus Euc4` (`childALead08_exitRim_regularAnnulus4D`)**:
   For BOTH `isB = false` and `isB = true`, ANY exterior shell band `R_v ∈ (1, 9/8)`,
   `0 < δ_r ≤ (R_v - 1) / 4`, `0 < q₁ ≤ 1/16`, `θ_p : BoundaryS1`, and ANY distinct flank angles
   `s₂_in ≠ s₂_exit` in `[-3/4, 3/4]` (in particular `K_safe`: `|s₂| ∈ [3/8, 5/8]`):
   - Builds a literal `A : Cdx25B2RegularAnnulus Euc4` via an explicit `C^∞` left-inverse on
     `torusThickOpenDom` (`contDiffOn_torusThickInv` + `Real.contDiffAt_arcsin`, zero 4×4 determinants!),
   - Outer face (`z = euc2ProdToEuc4 ((3/2 : ℝ) • q.1.1.1, q.1.2.1)`) matches `#235` verbatim:
     - `isB = false`: `torusThickMap (rotAngle2D (q₁ * q.1.2.1 0) θ_p.1) (rotAngle2D s₂_exit torusAntiE0) ((R_v + δ_r * q.1.2.1 1) • q.1.1.1)`,
     - `isB = true`: `torusThickMap (rotAngle2D s₂_exit torusAntiE0) (rotAngle2D (q₁ * q.1.2.1 0) θ_p.1) ((R_v + δ_r * q.1.2.1 1) • q.1.1.1)`,
   - Inner face (`z = handleToEuc4 q.1`) matches the identical formula at `s₂_in`,
   - Image is 100% disjoint from `modelPuncturedTorus4D` (`‖v‖ ≥ R_v - δ_r > 1`), strictly inside
     `{1 < ‖v‖ < R_v + 2 * δ_r < 9/8}`, and automatically pairwise disjoint across distinct radial
     bands `[R_v - δ_r, R_v + δ_r]`.

2. **Section 2 — Exact `#229` `rotAngle2D (ε * n 1)` Fiber-Constancy (`childALead08_rotAngle2D_fiber_iff_bB`)**:
   Constructs the smooth blended normal framing `childALead08_blendedNormalFrame` (`rotAngle2D` on
   `1/2 ≤ |w₀|`, linear translation on `|w₀| ≤ 1/4`) and proves the exact `↔` fiber-constancy
   invariant `(r_u u = 1 ∧ ‖w_framed u n‖ ≤ 1) ↔ (r_u u = 1 ∧ ‖(w₀ u, w₁ u)‖ ≤ 1)` for all
   `n : ClosedD2`, plus strict flank avoidance for `|w₀ u| > 1` (directly supporting
   `SwAlphaBodyV3BStageClear.hFiber_iff`!).

3. **Section 3 — Pairwise-Disjoint Multi-Crossing & Single-Branch Self-Hit (`x = y`) Localized Engine**:
   - `childALead08_compose_disj_diffeos`: composes `Fin m` pairwise-disjointly supported
     `SmoothDiffeo4D M` into a single `SmoothDiffeo4D M` agreeing with `Ψ i` on `S i` and `id`
     outside `⋃ i, S i`.
   - `childALead08_multiCrossing_and_selfHit_localized_push`: given `Fin m` localized crossing
     diffeos on ONE branch `G.C x` (handling BOTH distinct-branch `x ≠ y` AND single-branch
     self-hit `x = y` simultaneously!), preserves `{3/4 ≤ ‖p.1‖}` verbatim (`#236`/`#238`
     `hOuter_clear`), preserves all retained self-hit sheets and third-sheet / Class-I clearances,
     deletes ALL `m` selected crossings, and isolates all `K_bB` contacts strictly inside
     `⋃ i, ball (u_i) (r_i) ⊂ ball 0 (1/2)`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Exact `#235` Exit-Rim Regular Annulus `Cdx25B2RegularAnnulus Euc4` -/

section ExitRimRegularAnnulus

private lemma childALead08_euc2_norm_sq (w : Euc 2) : ‖w‖ ^ 2 = (w 0) ^ 2 + (w 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma childALead08_rotAngle2D_contDiff {U : Set Euc4} {α : Euc 4 → ℝ} (hα : ContDiffOn ℝ ∞ α U)
    (u₀ : Euc 2) :
    ContDiffOn ℝ ∞ (fun z : Euc 4 => rotAngle2D (α z) u₀) U := by
  have hc : ContDiffOn ℝ ∞ (fun z => Real.cos (α z)) U := Real.contDiff_cos.comp_contDiffOn hα
  have hs : ContDiffOn ℝ ∞ (fun z => Real.sin (α z)) U := Real.contDiff_sin.comp_contDiffOn hα
  have hpi : ContDiffOn ℝ ∞ (fun z : Euc 4 =>
      (EuclideanSpace.equiv (Fin 2) ℝ).symm
        ![Real.cos (α z) * u₀ 0 - Real.sin (α z) * u₀ 1,
          Real.sin (α z) * u₀ 0 + Real.cos (α z) * u₀ 1]) U :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
      (contDiffOn_pi.mpr fun i => by
        fin_cases i
        · exact (hc.mul contDiffOn_const).sub (hs.mul contDiffOn_const)
        · exact (hs.mul contDiffOn_const).add (hc.mul contDiffOn_const))
  exact hpi.congr fun z _ => by ext i; fin_cases i <;> rfl

private lemma childALead08_rotAngle2D_det_sin (t : ℝ) {u₀ : Euc 2} (hu : ‖u₀‖ = 1) :
    u₀ 0 * (rotAngle2D t u₀) 1 - u₀ 1 * (rotAngle2D t u₀) 0 = Real.sin t := by
  simp only [rotAngle2D, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hsq : (u₀ 0) ^ 2 + (u₀ 1) ^ 2 = 1 := by
    have := childALead08_euc2_norm_sq u₀; rw [hu, one_pow] at this; exact this.symm
  calc u₀ 0 * (Real.sin t * u₀ 0 + Real.cos t * u₀ 1) -
        u₀ 1 * (Real.cos t * u₀ 0 - Real.sin t * u₀ 1)
      = Real.sin t * ((u₀ 0) ^ 2 + (u₀ 1) ^ 2) := by ring
    _ = Real.sin t := by rw [hsq, mul_one]

private lemma childALead08_rotAngle2D_anti_y (s : ℝ) :
    -(rotAngle2D s torusAntiE0 1) = Real.sin s := by
  simp [rotAngle2D, torusAntiE0]

private lemma childALead08_abs_sin_lt_one {t : ℝ} (ht : |t| < 1) :
    -1 < Real.sin t ∧ Real.sin t < 1 := by
  have h := (Real.abs_sin_le_abs (x := t)).trans_lt ht
  exact abs_lt.mp h

private lemma childALead08_arcsin_sin_of_abs_lt_one {t : ℝ} (ht : |t| < 1) :
    Real.arcsin (Real.sin t) = t := by
  have hpi := Real.two_le_pi
  have h1 := abs_lt.mp ht
  exact Real.arcsin_sin (by linarith) (by linarith)

/-- **Exact `#235` Exit-Rim Regular Annulus `Cdx25B2RegularAnnulus Euc4` (Both `isB = false` & `isB = true`)**:
Connects the inner flank circle at `s₂_in` (`‖fst z‖ = 1`) to the outer `#235` flank circle at
`s₂_exit` (`‖fst z‖ = 3/2`) strictly inside the exterior normal shell `{1 < ‖v‖ < R_v + 2 * δ_r < 9/8}`,
disjoint from `modelPuncturedTorus4D` and matching `@sub25-bb-push`'s `#235` formula verbatim! -/
theorem childALead08_exitRim_regularAnnulus4D
    (isB : Bool) {R_v δ_r q₁ s₂_in s₂_exit : ℝ} (θ_p : BoundaryS1)
    (hRv_lo : 1 < R_v) (hRv_hi : R_v < 9 / 8)
    (hδ_pos : 0 < δ_r) (hδ_le : δ_r ≤ (R_v - 1) / 4)
    (hq₁_pos : 0 < q₁) (hq₁_le : q₁ ≤ 1 / 16)
    (hs_ne : s₂_in ≠ s₂_exit)
    (hs_in_le : |s₂_in| ≤ 3 / 4) (hs_ex_le : |s₂_exit| ≤ 3 / 4) :
    ∃ A : Cdx25B2RegularAnnulus Euc4,
      (∀ q : attachingRegion,
        A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          if isB then
            torusThickMap (rotAngle2D s₂_exit torusAntiE0)
              (rotAngle2D (q₁ * (q.1.2 : Euc 2) 0) θ_p.1)
              ((R_v + δ_r * (q.1.2 : Euc 2) 1) • q.1.1.1)
          else
            torusThickMap (rotAngle2D (q₁ * (q.1.2 : Euc 2) 0) θ_p.1)
              (rotAngle2D s₂_exit torusAntiE0)
              ((R_v + δ_r * (q.1.2 : Euc 2) 1) • q.1.1.1)) ∧
      (∀ q : attachingRegion,
        A.F (handleToEuc4 q.1) =
          if isB then
            torusThickMap (rotAngle2D s₂_in torusAntiE0)
              (rotAngle2D (q₁ * (q.1.2 : Euc 2) 0) θ_p.1)
              ((R_v + δ_r * (q.1.2 : Euc 2) 1) • q.1.1.1)
          else
            torusThickMap (rotAngle2D (q₁ * (q.1.2 : Euc 2) 0) θ_p.1)
              (rotAngle2D s₂_in torusAntiE0)
              ((R_v + δ_r * (q.1.2 : Euc 2) 1) • q.1.1.1)) ∧
      Disjoint (A.F '' cdx25B_annulus) modelPuncturedTorus4D ∧
      (∀ z ∈ cdx25B_annulus,
        A.F z ∈ torusThickOpenDom ∧
        R_v - δ_r ≤ ‖torusThickInvV (A.F z)‖ ∧
        ‖torusThickInvV (A.F z)‖ ≤ R_v + δ_r) := by
  -- Choose open neighborhood `U` around `cdx25B_annulus` where `|s₂(r)| < 7/8 < 1`, `|q₁ n₀| < 1/4 < 1`,
  -- and `1 < R_v + δ_r n₁ < 7/4 < 2`!
  have hs_diff_pos : 0 < |s₂_exit - s₂_in| := abs_pos.mpr (sub_ne_zero.mpr hs_ne.symm)
  let δ_u : ℝ := min (1 / 16) (1 / (32 * |s₂_exit - s₂_in|))
  have hδu_pos : 0 < δ_u := lt_min (by norm_num) (by positivity)
  have hδu_16 : δ_u ≤ 1 / 16 := min_le_left _ _
  have hδu_s : 2 * δ_u * |s₂_exit - s₂_in| ≤ 1 / 16 := by
    have h1 : δ_u ≤ 1 / (32 * |s₂_exit - s₂_in|) := min_le_right _ _
    have h2 : 32 * |s₂_exit - s₂_in| > 0 := by positivity
    have h3 : δ_u * (32 * |s₂_exit - s₂_in|) ≤ 1 := (le_div_iff₀ h2).mp h1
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
  let s2Fun : ℝ → ℝ := fun r => s₂_in + 2 * (r - 1) * (s₂_exit - s₂_in)
  let F : Euc4 → Euc4 := fun z =>
    let r := ‖euc4FstCLM z‖
    let u := r⁻¹ • euc4FstCLM z
    let n := euc4SndCLM z
    let θ_rot := rotAngle2D (q₁ * n 0) θ_p.1
    let φ_rot := rotAngle2D (s2Fun r) torusAntiE0
    let v_vec := (R_v + δ_r * n 1) • u
    if isB then torusThickMap φ_rot θ_rot v_vec else torusThickMap θ_rot φ_rot v_vec
  -- Bounds on `U`:
  have hU_r_pos : ∀ z ∈ U, 0 < ‖euc4FstCLM z‖ := fun z hz => by linarith [hz.1, hδu_16]
  have hU_s2_lt : ∀ z ∈ U, |s2Fun ‖euc4FstCLM z‖| < 1 := fun z hz => by
    let r := ‖euc4FstCLM z‖
    have hlin : |s2Fun r| ≤ 3 / 4 + 2 * δ_u * |s₂_exit - s₂_in| := by
      by_cases hr1 : r < 1
      · have h1 : s2Fun r = s₂_in + 2 * (r - 1) * (s₂_exit - s₂_in) := rfl
        have h2 : |2 * (r - 1) * (s₂_exit - s₂_in)| ≤ 2 * δ_u * |s₂_exit - s₂_in| := by
          rw [abs_mul, abs_mul, abs_of_pos two_pos]
          have : |r - 1| ≤ δ_u := by rw [abs_of_neg (by linarith)]; linarith [hz.1]
          nlinarith [abs_nonneg (s₂_exit - s₂_in)]
        calc |s2Fun r| ≤ |s₂_in| + |2 * (r - 1) * (s₂_exit - s₂_in)| := abs_add_le _ _
          _ ≤ 3 / 4 + 2 * δ_u * |s₂_exit - s₂_in| := by linarith
      · by_cases hr32 : r ≤ 3 / 2
        · have ht0 : 0 ≤ 2 * (r - 1) := by linarith
          have ht1 : 2 * (r - 1) ≤ 1 := by linarith
          have hconv : s2Fun r = (1 - 2 * (r - 1)) * s₂_in + (2 * (r - 1)) * s₂_exit := by
            dsimp only [s2Fun]; ring
          rw [hconv]
          have h1 : |(1 - 2 * (r - 1)) * s₂_in + (2 * (r - 1)) * s₂_exit| ≤
              (1 - 2 * (r - 1)) * |s₂_in| + (2 * (r - 1)) * |s₂_exit| := by
            calc |(1 - 2 * (r - 1)) * s₂_in + (2 * (r - 1)) * s₂_exit|
                ≤ |(1 - 2 * (r - 1)) * s₂_in| + |(2 * (r - 1)) * s₂_exit| := abs_add_le _ _
              _ = (1 - 2 * (r - 1)) * |s₂_in| + (2 * (r - 1)) * |s₂_exit| := by
                  rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg ht0]
          nlinarith [abs_nonneg (s₂_exit - s₂_in)]
        · have hconv : s2Fun r = s₂_exit + 2 * (r - 3 / 2) * (s₂_exit - s₂_in) := by
            dsimp only [s2Fun]; ring
          have h2 : |2 * (r - 3 / 2) * (s₂_exit - s₂_in)| ≤ 2 * δ_u * |s₂_exit - s₂_in| := by
            rw [abs_mul, abs_mul, abs_of_pos two_pos]
            have : |r - 3 / 2| ≤ δ_u := by rw [abs_of_pos (by linarith)]; linarith [hz.2.1]
            nlinarith [abs_nonneg (s₂_exit - s₂_in)]
          calc |s2Fun r| = |s₂_exit + 2 * (r - 3 / 2) * (s₂_exit - s₂_in)| := by rw [hconv]
            _ ≤ |s₂_exit| + |2 * (r - 3 / 2) * (s₂_exit - s₂_in)| := abs_add_le _ _
            _ ≤ 3 / 4 + 2 * δ_u * |s₂_exit - s₂_in| := by linarith
    linarith
  have hU_q1_lt : ∀ z ∈ U, |q₁ * (euc4SndCLM z) 0| < 1 := fun z hz => by
    have hn0 : |(euc4SndCLM z) 0| < 2 :=
      ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM z) 0)).trans_lt hz.2.2
    rw [abs_mul, abs_of_pos hq₁_pos]; nlinarith
  have hU_rad_bounds : ∀ z ∈ U, 1 / 2 < R_v + δ_r * (euc4SndCLM z) 1 ∧ R_v + δ_r * (euc4SndCLM z) 1 < 7 / 4 := fun z hz => by
    have hn1 : |(euc4SndCLM z) 1| < 2 :=
      ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM z) 1)).trans_lt hz.2.2
    have h1 := abs_lt.mp hn1
    constructor <;> nlinarith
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
      childALead08_rotAngle2D_contDiff (contDiffOn_const.mul hn0_cd) θ_p.1
    have hφ_cd : ContDiffOn ℝ ∞ (fun z : Euc4 => rotAngle2D (s2Fun ‖euc4FstCLM z‖) torusAntiE0) U :=
      childALead08_rotAngle2D_contDiff
        (contDiffOn_const.add ((contDiffOn_const.mul (hr_cd.sub contDiffOn_const)).mul contDiffOn_const))
        torusAntiE0
    have hv_cd : ContDiffOn ℝ ∞ (fun z : Euc4 => (R_v + δ_r * (euc4SndCLM z) 1) • (‖euc4FstCLM z‖⁻¹ • euc4FstCLM z)) U :=
      (contDiffOn_const.add (contDiffOn_const.mul hn1_cd)).smul hu_cd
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
  -- Explicit `C^∞` left inverse `F_inv` on `torusThickOpenDom`!
  let F_inv : Euc4 → Euc4 := fun w =>
    let θ := if isB then torusThickInvPhi w else torusThickInvTheta w
    let φ := if isB then torusThickInvTheta w else torusThickInvPhi w
    let v := torusThickInvV w
    let n0 := q₁⁻¹ * Real.arcsin (θ_p.1 0 * θ 1 - θ_p.1 1 * θ 0)
    let n1 := δ_r⁻¹ * (‖v‖ - R_v)
    let s2 := Real.arcsin (-(φ 1))
    let r := 1 + (s2 - s₂_in) / (2 * (s₂_exit - s₂_in))
    let u := ‖v‖⁻¹ • v
    euc2ProdToEuc4 (r • u, WithLp.toLp 2 ![n0, n1])
  -- Verify `F z ∈ torusThickOpenDom` and `F_inv (F z) = z` for all `z ∈ U`!
  have hF_dom_and_inv : ∀ z ∈ U,
      F z ∈ torusThickOpenDom ∧
      torusThickInvV (F z) = (R_v + δ_r * (euc4SndCLM z) 1) • (‖euc4FstCLM z‖⁻¹ • euc4FstCLM z) ∧
      F_inv (F z) = z := fun z hz => by
    have hr_pos := hU_r_pos z hz
    have hrad := hU_rad_bounds z hz
    let u := ‖euc4FstCLM z‖⁻¹ • euc4FstCLM z
    have hu_norm : ‖u‖ = 1 := by
      dsimp only [u]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le),
        inv_mul_cancel₀ hr_pos.ne']
    let v_vec := (R_v + δ_r * (euc4SndCLM z) 1) • u
    have hv_norm : ‖v_vec‖ = R_v + δ_r * (euc4SndCLM z) 1 := by
      dsimp only [v_vec]; rw [norm_smul, Real.norm_of_nonneg (by linarith [hrad.1]), hu_norm, mul_one]
    have hv0_lt : |v_vec 0| < 2 :=
      ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_vec 0)).trans_lt (by rw [hv_norm]; linarith [hrad.2])
    have hv1_lt : |v_vec 1| < 2 :=
      ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_vec 1)).trans_lt (by rw [hv_norm]; linarith [hrad.2])
    have hθ_norm : ‖rotAngle2D (q₁ * (euc4SndCLM z) 0) θ_p.1‖ = 1 := by
      rw [norm_rotAngle2D, mem_sphere_zero_iff_norm.mp θ_p.2]
    have hφ_norm : ‖rotAngle2D (s2Fun ‖euc4FstCLM z‖) torusAntiE0‖ = 1 := by
      rw [norm_rotAngle2D, norm_torusAntiE0]
    have hinv_triple :
        F z ∈ torusThickOpenDom ∧
        (if isB then torusThickInvPhi (F z) else torusThickInvTheta (F z)) =
          rotAngle2D (q₁ * (euc4SndCLM z) 0) θ_p.1 ∧
        (if isB then torusThickInvTheta (F z) else torusThickInvPhi (F z)) =
          rotAngle2D (s2Fun ‖euc4FstCLM z‖) torusAntiE0 ∧
        torusThickInvV (F z) = v_vec := by
      cases isB
      · obtain ⟨h1, h2, h3, hdom⟩ := torusThickInv_leftInverse_open hθ_norm hφ_norm hv0_lt hv1_lt
        exact ⟨by simpa [F] using hdom, by simpa [F] using h1, by simpa [F] using h2, by simpa [F] using h3⟩
      · obtain ⟨h1, h2, h3, hdom⟩ := torusThickInv_leftInverse_open hφ_norm hθ_norm hv0_lt hv1_lt
        exact ⟨by simpa [F] using hdom, by simpa [F] using h2, by simpa [F] using h1, by simpa [F] using h3⟩
    obtain ⟨hdom, hθ_eq, hφ_eq, hv_eq⟩ := hinv_triple
    refine ⟨hdom, hv_eq, ?_⟩
    dsimp only [F_inv]
    rw [hθ_eq, hφ_eq, hv_eq, hv_norm]
    have hn0_eq : q₁⁻¹ * Real.arcsin (θ_p.1 0 * (rotAngle2D (q₁ * (euc4SndCLM z) 0) θ_p.1) 1 -
        θ_p.1 1 * (rotAngle2D (q₁ * (euc4SndCLM z) 0) θ_p.1) 0) = (euc4SndCLM z) 0 := by
      rw [childALead08_rotAngle2D_det_sin _ (mem_sphere_zero_iff_norm.mp θ_p.2),
        childALead08_arcsin_sin_of_abs_lt_one (hU_q1_lt z hz), inv_mul_cancel_left₀ hq₁_pos.ne']
    have hn1_eq : δ_r⁻¹ * (R_v + δ_r * (euc4SndCLM z) 1 - R_v) = (euc4SndCLM z) 1 := by
      rw [add_sub_cancel_left, inv_mul_cancel_left₀ hδ_pos.ne']
    have hs2_eq : Real.arcsin (-(rotAngle2D (s2Fun ‖euc4FstCLM z‖) torusAntiE0 1)) = s2Fun ‖euc4FstCLM z‖ := by
      rw [childALead08_rotAngle2D_anti_y, childALead08_arcsin_sin_of_abs_lt_one (hU_s2_lt z hz)]
    have hr_eq : 1 + (s2Fun ‖euc4FstCLM z‖ - s₂_in) / (2 * (s₂_exit - s₂_in)) = ‖euc4FstCLM z‖ := by
      dsimp only [s2Fun]; have hne : (2 : ℝ) * (s₂_exit - s₂_in) ≠ 0 := by
        exact mul_ne_zero two_ne_zero (sub_ne_zero.mpr hs_ne.symm)
      field_simp [hne]; ring
    have hu_eq : (R_v + δ_r * (euc4SndCLM z) 1)⁻¹ • v_vec = u := by
      dsimp only [v_vec]; rw [smul_smul, inv_mul_cancel₀ (by linarith [hrad.1]), one_smul]
    rw [hn0_eq, hn1_eq, hs2_eq, hr_eq, hu_eq]
    have hru : ‖euc4FstCLM z‖ • u = euc4FstCLM z := by
      dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
    have hnvec : (WithLp.toLp 2 ![(euc4SndCLM z) 0, (euc4SndCLM z) 1] : Euc 2) = euc4SndCLM z := by
      ext i; fin_cases i <;> rfl
    rw [hru, hnvec]
    exact euc2ProdToEuc4_euc4ToEuc2Prod z
  -- Smoothness of `F_inv` at `F z` for every `z ∈ U` ⇒ `fderiv ℝ F z` is bijective!
  have hF_bij : ∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z) := fun z hz => by
    obtain ⟨hdom, hv_eq, hlinv⟩ := hF_dom_and_inv z hz
    have hrad := hU_rad_bounds z hz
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
        cases isB
        · simpa using hth_at
        · simpa using hph_at
      have hφ_at : ContDiffAt ℝ ∞ (fun w => if isB then torusThickInvTheta w else torusThickInvPhi w) (F z) := by
        cases isB
        · simpa using hph_at
        · simpa using hth_at
      have hv_ne0 : torusThickInvV (F z) ≠ 0 := by
        rw [hv_eq]; intro h0
        have hn := congrArg norm h0
        have hu_norm : ‖‖euc4FstCLM z‖⁻¹ • euc4FstCLM z‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hU_r_pos z hz).le),
            inv_mul_cancel₀ (hU_r_pos z hz).ne']
        rw [norm_smul, Real.norm_of_nonneg (by linarith [hrad.1]), hu_norm, mul_one, norm_zero] at hn
        linarith [hrad.1]
      have hvnorm_at : ContDiffAt ℝ ∞ (fun w => ‖torusThickInvV w‖) (F z) := hv_at.norm ℝ hv_ne0
      have hu_at : ContDiffAt ℝ ∞ (fun w => ‖torusThickInvV w‖⁻¹ • torusThickInvV w) (F z) :=
        (hvnorm_at.inv (norm_ne_zero_iff.mpr hv_ne0)).smul hv_at
      have hθ_val : (if isB then torusThickInvPhi (F z) else torusThickInvTheta (F z)) =
          rotAngle2D (q₁ * (euc4SndCLM z) 0) θ_p.1 := by
        have hθ_norm : ‖rotAngle2D (q₁ * (euc4SndCLM z) 0) θ_p.1‖ = 1 := by
          rw [norm_rotAngle2D, mem_sphere_zero_iff_norm.mp θ_p.2]
        have hφ_norm : ‖rotAngle2D (s2Fun ‖euc4FstCLM z‖) torusAntiE0‖ = 1 := by
          rw [norm_rotAngle2D, norm_torusAntiE0]
        have hu_norm : ‖‖euc4FstCLM z‖⁻¹ • euc4FstCLM z‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hU_r_pos z hz).le),
            inv_mul_cancel₀ (hU_r_pos z hz).ne']
        let v_vec : Euc 2 := (R_v + δ_r * (euc4SndCLM z) 1) • (‖euc4FstCLM z‖⁻¹ • euc4FstCLM z)
        have hv_norm : ‖v_vec‖ = R_v + δ_r * (euc4SndCLM z) 1 := by
          dsimp only [v_vec]; rw [norm_smul, Real.norm_of_nonneg (by linarith [hrad.1]), hu_norm, mul_one]
        have hv0 : |v_vec 0| < 2 :=
          ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_vec (0 : Fin 2))).trans_lt (by rw [hv_norm]; linarith [hrad.2])
        have hv1 : |v_vec 1| < 2 :=
          ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_vec (1 : Fin 2))).trans_lt (by rw [hv_norm]; linarith [hrad.2])
        cases isB
        · obtain ⟨h1, _, _, _⟩ := torusThickInv_leftInverse_open hθ_norm hφ_norm hv0 hv1; simpa [F, v_vec] using h1
        · obtain ⟨_, h2, _, _⟩ := torusThickInv_leftInverse_open hφ_norm hθ_norm hv0 hv1; simpa [F, v_vec] using h2
      have hφ_val : (if isB then torusThickInvTheta (F z) else torusThickInvPhi (F z)) =
          rotAngle2D (s2Fun ‖euc4FstCLM z‖) torusAntiE0 := by
        have hθ_norm : ‖rotAngle2D (q₁ * (euc4SndCLM z) 0) θ_p.1‖ = 1 := by
          rw [norm_rotAngle2D, mem_sphere_zero_iff_norm.mp θ_p.2]
        have hφ_norm : ‖rotAngle2D (s2Fun ‖euc4FstCLM z‖) torusAntiE0‖ = 1 := by
          rw [norm_rotAngle2D, norm_torusAntiE0]
        have hu_norm : ‖‖euc4FstCLM z‖⁻¹ • euc4FstCLM z‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hU_r_pos z hz).le),
            inv_mul_cancel₀ (hU_r_pos z hz).ne']
        let v_vec : Euc 2 := (R_v + δ_r * (euc4SndCLM z) 1) • (‖euc4FstCLM z‖⁻¹ • euc4FstCLM z)
        have hv_norm : ‖v_vec‖ = R_v + δ_r * (euc4SndCLM z) 1 := by
          dsimp only [v_vec]; rw [norm_smul, Real.norm_of_nonneg (by linarith [hrad.1]), hu_norm, mul_one]
        have hv0 : |v_vec 0| < 2 :=
          ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_vec (0 : Fin 2))).trans_lt (by rw [hv_norm]; linarith [hrad.2])
        have hv1 : |v_vec 1| < 2 :=
          ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_vec (1 : Fin 2))).trans_lt (by rw [hv_norm]; linarith [hrad.2])
        cases isB
        · obtain ⟨_, h2, _, _⟩ := torusThickInv_leftInverse_open hθ_norm hφ_norm hv0 hv1; simpa [F, v_vec] using h2
        · obtain ⟨h1, _, _, _⟩ := torusThickInv_leftInverse_open hφ_norm hθ_norm hv0 hv1; simpa [F, v_vec] using h1
      have harg1_at : ContDiffAt ℝ ∞ (fun w =>
          θ_p.1 0 * (if isB then torusThickInvPhi w else torusThickInvTheta w) 1 -
          θ_p.1 1 * (if isB then torusThickInvPhi w else torusThickInvTheta w) 0) (F z) :=
        (contDiffAt_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp (F z) hθ_at)).sub
          (contDiffAt_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.comp (F z) hθ_at))
      have harg1_b := childALead08_abs_sin_lt_one (hU_q1_lt z hz)
      have hn0_at : ContDiffAt ℝ ∞ (fun w => q₁⁻¹ * Real.arcsin (
          θ_p.1 0 * (if isB then torusThickInvPhi w else torusThickInvTheta w) 1 -
          θ_p.1 1 * (if isB then torusThickInvPhi w else torusThickInvTheta w) 0)) (F z) :=
        contDiffAt_const.mul ((Real.contDiffAt_arcsin (n := ∞)
          (by rw [hθ_val, childALead08_rotAngle2D_det_sin _ (mem_sphere_zero_iff_norm.mp θ_p.2)]; exact harg1_b.1.ne')
          (by rw [hθ_val, childALead08_rotAngle2D_det_sin _ (mem_sphere_zero_iff_norm.mp θ_p.2)]; exact harg1_b.2.ne)).comp (F z) harg1_at)
      have hn1_at : ContDiffAt ℝ ∞ (fun w => δ_r⁻¹ * (‖torusThickInvV w‖ - R_v)) (F z) :=
        contDiffAt_const.mul (hvnorm_at.sub contDiffAt_const)
      have harg2_at : ContDiffAt ℝ ∞ (fun w => -((if isB then torusThickInvTheta w else torusThickInvPhi w) 1)) (F z) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp (F z) hφ_at).neg
      have harg2_b := childALead08_abs_sin_lt_one (hU_s2_lt z hz)
      have hs2_at : ContDiffAt ℝ ∞ (fun w => Real.arcsin (-((if isB then torusThickInvTheta w else torusThickInvPhi w) 1))) (F z) :=
        (Real.contDiffAt_arcsin (n := ∞)
          (by rw [hφ_val, childALead08_rotAngle2D_anti_y]; exact harg2_b.1.ne')
          (by rw [hφ_val, childALead08_rotAngle2D_anti_y]; exact harg2_b.2.ne)).comp (F z) harg2_at
      have hr_at : ContDiffAt ℝ ∞ (fun w => 1 + (Real.arcsin (-((if isB then torusThickInvTheta w else torusThickInvPhi w) 1)) - s₂_in) / (2 * (s₂_exit - s₂_in))) (F z) :=
        contDiffAt_const.add ((hs2_at.sub contDiffAt_const).div_const _)
      have hnvec_at : ContDiffAt ℝ ∞ (fun w => (WithLp.toLp 2 ![
          q₁⁻¹ * Real.arcsin (θ_p.1 0 * (if isB then torusThickInvPhi w else torusThickInvTheta w) 1 -
            θ_p.1 1 * (if isB then torusThickInvPhi w else torusThickInvTheta w) 0),
          δ_r⁻¹ * (‖torusThickInvV w‖ - R_v)] : Euc 2)) (F z) :=
        (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp (F z)
          (contDiffAt_pi.mpr fun i => by fin_cases i; exacts [hn0_at, hn1_at])
      exact euc2ProdToEuc4CLM.contDiff.contDiffAt.comp (F z) ((hr_at.smul hu_at).prodMk hnvec_at)
    have hev : (F_inv ∘ F) =ᶠ[𝓝 z] id :=
      Filter.eventually_of_mem (hU_open.mem_nhds hz) fun y hy => (hF_dom_and_inv y hy).2.2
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
    rw [← (hF_dom_and_inv z₁ (hSub hz₁)).2.2, ← (hF_dom_and_inv z₂ (hSub hz₂)).2.2, hEq]
  let A : Cdx25B2RegularAnnulus Euc4 := {
    U := U
    F := F
    hU := hU_open
    hSub := hSub
    hcd := hF_cd.contMDiffOn
    hbij := hF_bij
    hinj := hF_inj
  }
  have hNorm_band : ∀ z ∈ cdx25B_annulus,
      A.F z ∈ torusThickOpenDom ∧
      R_v - δ_r ≤ ‖torusThickInvV (A.F z)‖ ∧
      ‖torusThickInvV (A.F z)‖ ≤ R_v + δ_r := fun z hz => by
    obtain ⟨hdom, hv_eq, _⟩ := hF_dom_and_inv z (hSub hz)
    have hrad := hU_rad_bounds z (hSub hz)
    have hu_norm : ‖‖euc4FstCLM z‖⁻¹ • euc4FstCLM z‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hU_r_pos z (hSub hz)).le),
        inv_mul_cancel₀ (hU_r_pos z (hSub hz)).ne']
    have hv_norm : ‖torusThickInvV (A.F z)‖ = R_v + δ_r * (euc4SndCLM z) 1 := by
      change ‖torusThickInvV (F z)‖ = _; rw [hv_eq, norm_smul, Real.norm_of_nonneg (by linarith [hrad.1]), hu_norm, mul_one]
    have hn1 : |(euc4SndCLM z) 1| ≤ 1 :=
      ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM z) 1)).trans hz.2.2
    have h1 := abs_le.mp hn1
    exact ⟨hdom, by rw [hv_norm]; nlinarith, by rw [hv_norm]; nlinarith⟩
  refine ⟨A, ?_, ?_, ?_, hNorm_band⟩
  · intro q
    have hfst : euc4FstCLM (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = (3 / 2 : ℝ) • q.1.1.1 := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hsnd : euc4SndCLM (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = q.1.2.1 := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hn : ‖(3 / 2 : ℝ) • q.1.1.1‖ = 3 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), mem_sphere_zero_iff_norm.mp q.2, mul_one]
    have hu : (3 / 2 : ℝ)⁻¹ • ((3 / 2 : ℝ) • q.1.1.1) = q.1.1.1 := by
      rw [smul_smul]; norm_num
    have hs2 : s2Fun (3 / 2) = s₂_exit := by dsimp only [s2Fun]; ring
    change F _ = _; dsimp only [F]; rw [hfst, hsnd, hn, hu, hs2]
  · intro q
    have hfst : euc4FstCLM (handleToEuc4 q.1) = q.1.1.1 := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hsnd : euc4SndCLM (handleToEuc4 q.1) = q.1.2.1 := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hn : ‖q.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have hs2 : s2Fun 1 = s₂_in := by dsimp only [s2Fun]; ring
    change F _ = _; dsimp only [F]; rw [hfst, hsnd, hn, inv_one, one_smul, hs2]
  · rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨⟨⟨θ, φ⟩, v⟩, ⟨_, _⟩, hEq⟩
    have h1 := (hNorm_band z hz).2.1
    have hv0 : |v.1 0| < 2 :=
      ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 0)).trans_lt ((mem_closedBall_zero_iff.mp v.2).trans_lt (by norm_num))
    have hv1 : |v.1 1| < 2 :=
      ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 1)).trans_lt ((mem_closedBall_zero_iff.mp v.2).trans_lt (by norm_num))
    obtain ⟨_, _, hv_inv, _⟩ := torusThickInv_leftInverse_open
      (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2) hv0 hv1
    rw [← hEq, hv_inv] at h1
    linarith [mem_closedBall_zero_iff.mp v.2]

end ExitRimRegularAnnulus

/-! ## Section 2: Exact `#229` `rotAngle2D` Fiber-Constancy (`hFiber_iff`) -/

section FiberConstancy

/-- Smooth radial/flat-top cutoff equal to `0` on `|s| ≤ 1/4` and `1` on `|s| ≥ 1/2`. -/
def childALead08_rotBlendCutoff (s : ℝ) : ℝ :=
  Real.smoothTransition ((s ^ 2 - (1 / 4 : ℝ) ^ 2) / ((1 / 2 : ℝ) ^ 2 - (1 / 4 : ℝ) ^ 2))

lemma childALead08_rotBlendCutoff_contDiff : ContDiff ℝ ∞ childALead08_rotBlendCutoff :=
  Real.smoothTransition.contDiff.comp (((contDiff_id.pow 2).sub contDiff_const).div_const _)

lemma childALead08_rotBlendCutoff_bounds (s : ℝ) :
    0 ≤ childALead08_rotBlendCutoff s ∧ childALead08_rotBlendCutoff s ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma childALead08_rotBlendCutoff_eq_one {s : ℝ} (hs : 1 / 2 ≤ |s|) :
    childALead08_rotBlendCutoff s = 1 := by
  unfold childALead08_rotBlendCutoff
  have hge : 1 ≤ (s ^ 2 - (1 / 4 : ℝ) ^ 2) / ((1 / 2 : ℝ) ^ 2 - (1 / 4 : ℝ) ^ 2) := by
    rw [one_le_div (by norm_num)]; nlinarith [sq_abs s, abs_nonneg s]
  exact Real.smoothTransition.one_of_one_le hge

/-- Exact `#229` blended normal framing in `(w₀, w₁)` coordinates: pure isometric `rotAngle2D (ε * n 1)`
on `1/2 ≤ |w₀|` and linear translation on `|w₀| ≤ 1/4`, preserving `‖w‖ ≤ 1` identically across ALL
`n ∈ ClosedD2`! -/
def childALead08_blendedNormalFrame (ε w₀ w₁ : ℝ) (n : Euc 2) : Euc 2 :=
  let χ := childALead08_rotBlendCutoff w₀
  rotAngle2D (ε * χ * n 1) (WithLp.toLp 2 ![w₀, w₁]) +
    WithLp.toLp 2 ![0, ε * (1 - χ) * n 1]

lemma childALead08_blendedNormalFrame_zero (ε w₀ w₁ : ℝ) :
    childALead08_blendedNormalFrame ε w₀ w₁ 0 = WithLp.toLp 2 ![w₀, w₁] := by
  simp [childALead08_blendedNormalFrame, rotAngle2D_zero]

lemma childALead08_blendedNormalFrame_contDiff {ε : ℝ} {w₀ w₁ : Euc 2 → ℝ}
    (hw₀ : ContDiff ℝ ∞ w₀) (hw₁ : ContDiff ℝ ∞ w₁) :
    ContDiff ℝ ∞ (fun p : Euc 2 × Euc 2 => childALead08_blendedNormalFrame ε (w₀ p.1) (w₁ p.1) p.2) := by
  have hw0p : ContDiff ℝ ∞ (fun p : Euc 2 × Euc 2 => w₀ p.1) := hw₀.comp contDiff_fst
  have hw1p : ContDiff ℝ ∞ (fun p : Euc 2 × Euc 2 => w₁ p.1) := hw₁.comp contDiff_fst
  have hχ : ContDiff ℝ ∞ (fun p : Euc 2 × Euc 2 => childALead08_rotBlendCutoff (w₀ p.1)) :=
    childALead08_rotBlendCutoff_contDiff.comp hw0p
  have hn1 : ContDiff ℝ ∞ (fun p : Euc 2 × Euc 2 => p.2 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd
  have hang : ContDiff ℝ ∞ (fun p : Euc 2 × Euc 2 => ε * childALead08_rotBlendCutoff (w₀ p.1) * p.2 1) :=
    (contDiff_const.mul hχ).mul hn1
  have hrot : ContDiff ℝ ∞ (fun p : Euc 2 × Euc 2 =>
      rotAngle2D (ε * childALead08_rotBlendCutoff (w₀ p.1) * p.2 1) (WithLp.toLp 2 ![w₀ p.1, w₁ p.1])) := by
    have hc := Real.contDiff_cos.comp hang
    have hs := Real.contDiff_sin.comp hang
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.contDiff.comp
      (contDiff_pi.mpr fun i => by
        fin_cases i
        · exact (hc.mul hw0p).sub (hs.mul hw1p)
        · exact (hs.mul hw0p).add (hc.mul hw1p))
  have hlin : ContDiff ℝ ∞ (fun p : Euc 2 × Euc 2 =>
      (WithLp.toLp 2 ![0, ε * (1 - childALead08_rotBlendCutoff (w₀ p.1)) * p.2 1] : Euc 2)) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.contDiff.comp
      (contDiff_pi.mpr fun i => by
        fin_cases i
        · exact contDiff_const
        · exact (contDiff_const.mul (contDiff_const.sub hχ)).mul hn1)
  exact hrot.add hlin

/-- **Exact `#229` Fiber-Constancy Theorem (`childALead08_rotAngle2D_fiber_iff_bB`)**:
Whenever `0 ≤ ε < 1/4`, `|w₁| ≤ 1/4`, and `‖n‖ ≤ 1`, membership in the B-cap thickening
`{r_u = 1 ∧ ‖w‖ ≤ 1}` is **identically independent of `n : ClosedD2`**, and on the flanks `|w₀| > 1`
every fiber point strictly avoids `{‖w‖ ≤ 1}`! -/
theorem childALead08_rotAngle2D_fiber_iff_bB {ε r_u w₀ w₁ : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε < 1 / 4) (hw₁ : |w₁| ≤ 1 / 4) (n : ClosedD2) :
    ((r_u = 1 ∧ ‖childALead08_blendedNormalFrame ε w₀ w₁ n.1‖ ≤ 1) ↔
      (r_u = 1 ∧ ‖(WithLp.toLp 2 ![w₀, w₁] : Euc 2)‖ ≤ 1)) ∧
    (1 < |w₀| → 1 < ‖childALead08_blendedNormalFrame ε w₀ w₁ n.1‖) := by
  have hnorm_iff : ‖childALead08_blendedNormalFrame ε w₀ w₁ n.1‖ ≤ 1 ↔
      ‖(WithLp.toLp 2 ![w₀, w₁] : Euc 2)‖ ≤ 1 := by
    by_cases hw₀ : 1 / 2 ≤ |w₀|
    · have hχ1 := childALead08_rotBlendCutoff_eq_one hw₀
      have hEq : childALead08_blendedNormalFrame ε w₀ w₁ n.1 =
          rotAngle2D (ε * 1 * n.1 1) (WithLp.toLp 2 ![w₀, w₁]) := by
        unfold childALead08_blendedNormalFrame; dsimp only; rw [hχ1, sub_self, mul_zero, zero_mul]
        ext i; fin_cases i <;> simp
      rw [hEq, norm_rotAngle2D]
    · push Not at hw₀
      have hbase_lt : ‖(WithLp.toLp 2 ![w₀, w₁] : Euc 2)‖ < 3 / 4 := by
        have hsq := childALead08_euc2_norm_sq (WithLp.toLp 2 ![w₀, w₁])
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hsq
        have h1 : w₀ ^ 2 < (1 / 2 : ℝ) ^ 2 := by nlinarith [sq_abs w₀, abs_nonneg w₀]
        have h2 : w₁ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith [sq_abs w₁, abs_nonneg w₁]
        nlinarith [norm_nonneg (WithLp.toLp 2 ![w₀, w₁] : Euc 2)]
      have hlin_le : ‖(WithLp.toLp 2 ![0, ε * (1 - childALead08_rotBlendCutoff w₀) * n.1 1] : Euc 2)‖ ≤ 1 / 4 := by
        have hsq := childALead08_euc2_norm_sq (WithLp.toLp 2 ![0, ε * (1 - childALead08_rotBlendCutoff w₀) * n.1 1])
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at hsq
        have hn1 : |n.1 1| ≤ 1 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le n.1 1)).trans (mem_closedBall_zero_iff.mp n.2)
        have hχb := childALead08_rotBlendCutoff_bounds w₀
        have habs : |ε * (1 - childALead08_rotBlendCutoff w₀) * n.1 1| ≤ 1 / 4 := by
          rw [abs_mul, abs_mul, abs_of_nonneg hε0, abs_of_nonneg (sub_nonneg.mpr hχb.2)]
          have : ε * (1 - childALead08_rotBlendCutoff w₀) ≤ 1 / 4 := by nlinarith
          nlinarith [abs_nonneg (n.1 1)]
        nlinarith [sq_abs (ε * (1 - childALead08_rotBlendCutoff w₀) * n.1 1),
          abs_nonneg (ε * (1 - childALead08_rotBlendCutoff w₀) * n.1 1),
          norm_nonneg (WithLp.toLp 2 ![0, ε * (1 - childALead08_rotBlendCutoff w₀) * n.1 1] : Euc 2)]
      have htot : ‖childALead08_blendedNormalFrame ε w₀ w₁ n.1‖ ≤ 1 := by
        unfold childALead08_blendedNormalFrame
        calc ‖rotAngle2D (ε * childALead08_rotBlendCutoff w₀ * n.1 1) (WithLp.toLp 2 ![w₀, w₁]) +
              WithLp.toLp 2 ![0, ε * (1 - childALead08_rotBlendCutoff w₀) * n.1 1]‖
            ≤ ‖rotAngle2D (ε * childALead08_rotBlendCutoff w₀ * n.1 1) (WithLp.toLp 2 ![w₀, w₁])‖ +
              ‖(WithLp.toLp 2 ![0, ε * (1 - childALead08_rotBlendCutoff w₀) * n.1 1] : Euc 2)‖ := norm_add_le _ _
          _ = ‖(WithLp.toLp 2 ![w₀, w₁] : Euc 2)‖ +
              ‖(WithLp.toLp 2 ![0, ε * (1 - childALead08_rotBlendCutoff w₀) * n.1 1] : Euc 2)‖ := by rw [norm_rotAngle2D]
          _ ≤ 1 := by linarith
      exact iff_of_true htot (hbase_lt.le.trans (by norm_num))
  refine ⟨⟨fun ⟨h1, h2⟩ => ⟨h1, hnorm_iff.mp h2⟩, fun ⟨h1, h2⟩ => ⟨h1, hnorm_iff.mpr h2⟩⟩, fun hgt => ?_⟩
  have hbase_gt : 1 < ‖(WithLp.toLp 2 ![w₀, w₁] : Euc 2)‖ := by
    have hsq := childALead08_euc2_norm_sq (WithLp.toLp 2 ![w₀, w₁])
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hsq
    nlinarith [sq_abs w₀, sq_nonneg w₁, norm_nonneg (WithLp.toLp 2 ![w₀, w₁] : Euc 2)]
  exact lt_of_not_ge fun hle => hbase_gt.not_ge (hnorm_iff.mp hle)

end FiberConstancy

/-! ## Section 3: Pairwise-Disjoint Multi-Crossing & Single-Branch Self-Hit (`x = y`) Localized Engine -/

section SelfHitAndMultiCrossingComposer

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Compose a `Fin m` family of `SmoothDiffeo4D M`. -/
def childALead08_composeDiffeoFin : {m : ℕ} → (Fin m → SmoothDiffeo4D M) → SmoothDiffeo4D M
  | 0, _ => SmoothDiffeo4D.refl M
  | _ + 1, Ψ => (childALead08_composeDiffeoFin (fun i => Ψ i.castSucc)).trans (Ψ (Fin.last _))

/-- **Pairwise-Disjoint Support Composition Theorem (`childALead08_compose_disj_diffeos`)**:
If `Ψ : Fin m → SmoothDiffeo4D M` have pairwise-disjoint invariant support sets `S : Fin m → Set M`
(`∀ i, ∀ x ∉ S i, Ψ i x = x`), then their composite `Ψ_all := childALead08_composeDiffeoFin Ψ`
agrees identically with `Ψ i` on `S i`, equals `id` outside `⋃ i, S i`, and fixes every set
disjoint from `⋃ i, S i` pointwise! -/
theorem childALead08_compose_disj_diffeos {m : ℕ}
    (Ψ : Fin m → SmoothDiffeo4D M) (S : Fin m → Set M)
    (hFix : ∀ i (x : M), x ∉ S i → Ψ i x = x)
    (hDisj : Pairwise fun i j => Disjoint (S i) (S j)) :
    let Ψ_all := childALead08_composeDiffeoFin Ψ
    (∀ i (x : M), x ∈ S i → Ψ_all x = Ψ i x) ∧
    (∀ x : M, x ∉ ⋃ i, S i → Ψ_all x = x) ∧
    (∀ i, MapsTo (Ψ i) (S i) (S i)) := by
  have hMap : ∀ i, MapsTo (Ψ i) (S i) (S i) := fun i x hx => by
    by_contra hnot
    have h1 := hFix i (Ψ i x) hnot
    have h2 : Ψ i x = x := (Ψ i).injective h1
    exact hnot (h2.symm ▸ hx)
  suffices hMain : ∀ (k : ℕ) (Φ : Fin k → SmoothDiffeo4D M) (T : Fin k → Set M),
      (∀ i x, x ∉ T i → Φ i x = x) →
      Pairwise (fun i j => Disjoint (T i) (T j)) →
      (∀ i x, x ∈ T i → childALead08_composeDiffeoFin Φ x = Φ i x) ∧
      (∀ x, x ∉ ⋃ i, T i → childALead08_composeDiffeoFin Φ x = x) by
    obtain ⟨h1, h2⟩ := hMain m Ψ S hFix hDisj
    exact ⟨h1, h2, hMap⟩
  intro k
  induction k with
  | zero =>
    intro Φ T _ _
    exact ⟨fun i => i.elim0, fun _ _ => rfl⟩
  | succ k ih =>
    intro Φ T hF hD
    have hF' : ∀ i : Fin k, ∀ x, x ∉ T i.castSucc → Φ i.castSucc x = x := fun i => hF i.castSucc
    have hD' : Pairwise (fun i j : Fin k => Disjoint (T i.castSucc) (T j.castSucc)) :=
      fun i j hij => hD (Fin.castSucc_injective k |>.ne hij)
    obtain ⟨ih_in, ih_out⟩ := ih (fun i => Φ i.castSucc) (fun i => T i.castSucc) hF' hD'
    have hM' : ∀ i : Fin (k + 1), MapsTo (Φ i) (T i) (T i) := fun i x hx => by
      by_contra hnot
      exact hnot (((Φ i).injective (hF i (Φ i x) hnot)).symm ▸ hx)
    constructor
    · intro i x hx
      revert hx
      refine Fin.lastCases ?_ (fun j => ?_) i
      · intro hx
        change Φ (Fin.last k) (childALead08_composeDiffeoFin (fun j => Φ j.castSucc) x) = Φ (Fin.last k) x
        have hnot : x ∉ ⋃ j : Fin k, T j.castSucc := by
          intro hm; obtain ⟨j, hj⟩ := mem_iUnion.mp hm
          exact Set.disjoint_left.mp (hD (Fin.castSucc_lt_last j).ne) hj hx
        rw [ih_out x hnot]
      · intro hx
        change Φ (Fin.last k) (childALead08_composeDiffeoFin (fun j => Φ j.castSucc) x) = Φ j.castSucc x
        rw [ih_in j x hx]
        have hmem : Φ j.castSucc x ∈ T j.castSucc := hM' j.castSucc hx
        have hnot : Φ j.castSucc x ∉ T (Fin.last k) :=
          Set.disjoint_left.mp (hD (Fin.castSucc_lt_last j).ne) hmem
        exact hF (Fin.last k) _ hnot
    · intro x hx
      change Φ (Fin.last k) (childALead08_composeDiffeoFin (fun j => Φ j.castSucc) x) = x
      have hnot1 : x ∉ ⋃ j : Fin k, T j.castSucc := fun hm =>
        hx (by obtain ⟨j, hj⟩ := mem_iUnion.mp hm; exact mem_iUnion.mpr ⟨j.castSucc, hj⟩)
      have hnot2 : x ∉ T (Fin.last k) := fun hm => hx (mem_iUnion.mpr ⟨Fin.last k, hm⟩)
      rw [ih_out x hnot1, hF (Fin.last k) x hnot2]

/-- **Multi-Crossing & Single-Branch Self-Hit (`x = y`) Localized Regular Disc Pushforward**:
Given a `SmoothCap4D b` (`C`) and `Fin m` pairwise-disjoint localized ambient finger-push diffeos
`Ψ i : SmoothDiffeo4D M` supported on pairwise-disjoint sets `S i` such that:
- each `S i` only meets `C.disc.framing` inside `{p : StandardHandle | p.1.1 ∈ ball (u i) (r i)}`
  for pairwise-disjoint interior balls `ball (u i) (r i) ⊆ ball 0 (1/2)`,
- each `S i` is disjoint from `K`, from `Z_fixed` (e.g., `M_A1 ∪ exactDualCore M_B1`, foreign
  third sheets, and `3/4 ≤ ‖p.1‖`),
- and for every `i`, `Ψ i (C.disc.core (u i))` clears `T_avoid i` (deleting the `i`-th crossing,
  whether distinct-branch `x ≠ y` OR single-branch self-hit `x = y` with retained partner
  `v i ∉ ⋃ j, ball (u j) (r j)`!),
outputs a globally regular `W' : CInfFramedDisc b` preserving `{3/4 ≤ ‖p.1‖}` identically (`#236`/`#238`
`hOuter_clear`), preserving every point of `C.disc.core` outside `⋃ i, ball (u i) (r i)` (hence
all retained self-hit sheets `v i`!), preserving `Z_fixed` clearance, and confining ALL new `K_bB`
contacts strictly inside `⋃ i, ball (u i) (r i) ⊂ ball 0 (1/2)`! -/
theorem childALead08_multiCrossing_and_selfHit_localized_push
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    {m : ℕ} (u : Fin m → ClosedD2) (rad : Fin m → ℝ)
    (hBall_half : ∀ i, Metric.ball (u i).1 (rad i) ⊆ Metric.ball (0 : Euc 2) (1 / 2))
    (Ψ : Fin m → SmoothDiffeo4D M) (S : Fin m → Set M)
    (hFix : ∀ i x, x ∉ S i → Ψ i x = x)
    (hDisjS : Pairwise fun i j => Disjoint (S i) (S j))
    (hS_disj_K : ∀ i, Disjoint (S i) K)
    (hS_local : ∀ i (p : StandardHandle), C.disc.framing p ∈ S i → (p.1 : Euc 2) ∈ Metric.ball (u i).1 (rad i))
    {Z_fixed K_bB : Set M}
    (hS_disj_Z : ∀ i, Disjoint (S i) Z_fixed)
    (hC_disj_Z : Disjoint (Set.range C.disc.core) Z_fixed)
    (hC_out_bB : ∀ p : StandardHandle,
      (∀ i, (p.1 : Euc 2) ∉ Metric.ball (u i).1 (rad i)) → C.disc.framing p ∉ K_bB) :
    ∃ (W' : CInfFramedDisc b) (Ψ_all : SmoothDiffeo4D M),
      Ψ_all = childALead08_composeDiffeoFin Ψ ∧
      (∀ p : StandardHandle, W'.framing p = Ψ_all (C.disc.framing p)) ∧
      (∀ w : ClosedD2, W'.core w = Ψ_all (C.disc.core w)) ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (W'.extMap (handleToEuc4 p)) ∘ W'.extMap) (handleToEuc4 p))) ∧
      (∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ → W'.framing p = C.disc.framing p) ∧
      (∀ p : StandardHandle, (3 / 4 : ℝ) ≤ ‖(p.1 : Euc 2)‖ → W'.framing p = C.disc.framing p) ∧
      (∀ w : ClosedD2, (∀ i, (w : Euc 2) ∉ Metric.ball (u i).1 (rad i)) → W'.core w = C.disc.core w) ∧
      (∀ i (w : ClosedD2), C.disc.core w ∈ S i → W'.core w = Ψ i (C.disc.core w)) ∧
      Disjoint (Set.range W'.core) Z_fixed ∧
      (∀ p : StandardHandle, W'.framing p ∈ K_bB → ∃ i, (p.1 : Euc 2) ∈ Metric.ball (u i).1 (rad i)) ∧
      (∀ p : StandardHandle, (3 / 4 : ℝ) ≤ ‖(p.1 : Euc 2)‖ → W'.framing p ∉ K_bB) := by
  let Ψ_all := childALead08_composeDiffeoFin Ψ
  obtain ⟨hΨ_in, hΨ_out, hΨ_map⟩ := childALead08_compose_disj_diffeos Ψ S hFix hDisjS
  have hK_disj : Disjoint (Ψ_all '' Set.range C.disc.framing) K := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hxK
    by_cases hmem : x ∈ ⋃ i, S i
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hmem
      rw [hΨ_in i x hi] at hxK
      exact Set.disjoint_left.mp (hS_disj_K i) (hΨ_map i hi) hxK
    · rw [hΨ_out x hmem] at hxK
      exact Set.disjoint_left.mp C.disc.disjoint_K hx hxK
  have hb_fix : ∀ p : attachingRegion, Ψ_all (b.map p) = b.map p := fun p => by
    apply hΨ_out
    intro hm
    obtain ⟨i, hi⟩ := mem_iUnion.mp hm
    rw [← C.disc.agrees_boundary p] at hi
    have hlt : ‖(p.1.1 : Euc 2)‖ < 1 / 2 := mem_ball_zero_iff.mp (hBall_half i (hS_local i p.1 hi))
    have h1 : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    linarith
  obtain ⟨W', hW'_fr, hW'_core, _, _, hW'_bij⟩ :=
    sub25BInj_cinfFramedDisc_mapDiffeoRel C.disc C.bij_fderiv Ψ_all hK_disj hb_fix
  have hFix_ge_half : ∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ → W'.framing p = C.disc.framing p := by
    intro p hp
    rw [hW'_fr p]
    apply hΨ_out
    intro hm; obtain ⟨i, hi⟩ := mem_iUnion.mp hm
    have hlt : ‖(p.1 : Euc 2)‖ < 1 / 2 := mem_ball_zero_iff.mp (hBall_half i (hS_local i p hi))
    linarith
  have hConfined : ∀ p : StandardHandle, W'.framing p ∈ K_bB → ∃ i, (p.1 : Euc 2) ∈ Metric.ball (u i).1 (rad i) := by
    intro p hp
    by_contra hnot
    push Not at hnot
    have hnot_S : C.disc.framing p ∉ ⋃ i, S i := by
      intro hm; obtain ⟨i, hi⟩ := mem_iUnion.mp hm
      exact hnot i (hS_local i p hi)
    rw [hW'_fr p, hΨ_out _ hnot_S] at hp
    exact hC_out_bB p hnot hp
  refine ⟨W', Ψ_all, rfl, hW'_fr, hW'_core, hW'_bij, hFix_ge_half,
    fun p hp => hFix_ge_half p (by linarith), ?_, ?_, ?_, hConfined, ?_⟩
  · intro w hw
    rw [hW'_core w]
    apply hΨ_out
    intro hm; obtain ⟨i, hi⟩ := mem_iUnion.mp hm
    exact hw i (hS_local i (w, ⟨0, mem_closedBall_self zero_le_one⟩) hi)
  · intro i w hw
    rw [hW'_core w, hΨ_in i _ hw]
  · rw [Set.disjoint_left]
    rintro _ ⟨w, rfl⟩ hz
    rw [hW'_core w] at hz
    by_cases hmem : C.disc.core w ∈ ⋃ i, S i
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hmem
      rw [hΨ_in i _ hi] at hz
      exact Set.disjoint_left.mp (hS_disj_Z i) (hΨ_map i hi) hz
    · rw [hΨ_out _ hmem] at hz
      exact Set.disjoint_left.mp hC_disj_Z ⟨w, rfl⟩ hz
  · intro p hp34 hmem
    obtain ⟨i, hi⟩ := hConfined p hmem
    have hlt : ‖(p.1 : Euc 2)‖ < 1 / 2 := mem_ball_zero_iff.mp (hBall_half i hi)
    linarith

/-- **Single-Branch Self-Hit (`x = y`) Localized Finger-Push Theorem**:
Specializing `childALead08_multiCrossing_and_selfHit_localized_push` to a single self-intersection
`(u, v : ClosedD2)` (`u ≠ v`, `‖u‖ + r ≤ 1/2`, `r ≤ dist u v`) of one cap `C : SmoothCap4D b`:
pushing only the `u`-sheet inside `S` (meeting `C.disc.framing` solely over `ball u r`) leaves
the retained partner sheet `v` (and all of `C.disc.core` outside `ball u r`) fixed pointwise,
preserves `{3/4 ≤ ‖p.1‖}` identically and free of `K_bB` (`hOuter_clear`), preserves `Z_fixed`
clearance, confines all `K_bB` contacts strictly to `ball u r ⊂ ball 0 (1/2)`, and eliminates
the pushed-sheet collision with `C.disc.core v` whenever `Ψ` moves `C.disc.core '' ball u r`
off `C.disc.core v`! -/
theorem childALead08_selfHit_localized_push_preserves_partner
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    (u v : ClosedD2) (r : ℝ)
    (hr_half : ‖(u : Euc 2)‖ + r ≤ 1 / 2)
    (hr_sep : r ≤ dist (u : Euc 2) (v : Euc 2))
    (Ψ : SmoothDiffeo4D M) (S : Set M)
    (hFix : ∀ x, x ∉ S → Ψ x = x)
    (hS_disj_K : Disjoint S K)
    (hS_local : ∀ p : StandardHandle, C.disc.framing p ∈ S → (p.1 : Euc 2) ∈ Metric.ball (u : Euc 2) r)
    {Z_fixed K_bB : Set M}
    (hS_disj_Z : Disjoint S Z_fixed)
    (hC_disj_Z : Disjoint (Set.range C.disc.core) Z_fixed)
    (hC_out_bB : ∀ p : StandardHandle, (p.1 : Euc 2) ∉ Metric.ball (u : Euc 2) r → C.disc.framing p ∉ K_bB)
    (hClear_v : ∀ w : ClosedD2, (w : Euc 2) ∈ Metric.ball (u : Euc 2) r → Ψ (C.disc.core w) ≠ C.disc.core v) :
    ∃ (W' : CInfFramedDisc b),
      (∀ p : StandardHandle, W'.framing p = Ψ (C.disc.framing p)) ∧
      (∀ w : ClosedD2, W'.core w = Ψ (C.disc.core w)) ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (W'.extMap (handleToEuc4 p)) ∘ W'.extMap) (handleToEuc4 p))) ∧
      W'.core v = C.disc.core v ∧
      (∀ w : ClosedD2, (w : Euc 2) ∈ Metric.ball (u : Euc 2) r → W'.core w ≠ W'.core v) ∧
      (∀ w : ClosedD2, (w : Euc 2) ∉ Metric.ball (u : Euc 2) r → W'.core w = C.disc.core w) ∧
      (∀ p : StandardHandle, (3 / 4 : ℝ) ≤ ‖(p.1 : Euc 2)‖ → W'.framing p = C.disc.framing p) ∧
      (∀ p : StandardHandle, (3 / 4 : ℝ) ≤ ‖(p.1 : Euc 2)‖ → W'.framing p ∉ K_bB) ∧
      Disjoint (Set.range W'.core) Z_fixed ∧
      (∀ p : StandardHandle, W'.framing p ∈ K_bB → (p.1 : Euc 2) ∈ Metric.ball (u : Euc 2) r) := by
  have hBall_half : ∀ _ : Fin 1, Metric.ball (u : Euc 2) r ⊆ Metric.ball (0 : Euc 2) (1 / 2) := fun _ x hx => by
    rw [mem_ball_zero_iff]
    have h1 : dist x (u : Euc 2) < r := Metric.mem_ball.mp hx
    have h2 : ‖x‖ ≤ dist x (u : Euc 2) + ‖(u : Euc 2)‖ := by
      simpa [dist_eq_norm, sub_add_cancel] using norm_add_le (x - (u : Euc 2)) (u : Euc 2)
    linarith
  have hDisjS : Pairwise (fun (i j : Fin 1) => Disjoint S S) := fun i j hij =>
    absurd (Subsingleton.elim i j) hij
  obtain ⟨W', Ψ_all, hΨ_def, hW'_fr, hW'_core, hW'_bij, _, hFix34, hCore_out, _, hZ, hConf, hOut34⟩ :=
    childALead08_multiCrossing_and_selfHit_localized_push C
      (fun _ : Fin 1 => u) (fun _ : Fin 1 => r) hBall_half
      (fun _ : Fin 1 => Ψ) (fun _ : Fin 1 => S)
      (fun _ => hFix) hDisjS (fun _ => hS_disj_K) (fun _ => hS_local)
      (fun _ => hS_disj_Z) hC_disj_Z
      (fun p hp => hC_out_bB p (hp 0))
  have hΨ_eq : ∀ x : M, Ψ_all x = Ψ x := fun x => by
    rw [hΨ_def]; rfl
  have hv_not : (v : Euc 2) ∉ Metric.ball (u : Euc 2) r := by
    intro hm
    have hlt : dist (v : Euc 2) (u : Euc 2) < r := Metric.mem_ball.mp hm
    rw [dist_comm] at hlt
    linarith
  have hv_fix : W'.core v = C.disc.core v := hCore_out v (fun _ => hv_not)
  refine ⟨W', fun p => by rw [hW'_fr p, hΨ_eq], fun w => by rw [hW'_core w, hΨ_eq],
    hW'_bij, hv_fix, ?_, fun w hw => hCore_out w (fun _ => hw), hFix34, hOut34, hZ, ?_⟩
  · intro w hw
    rw [hW'_core w, hΨ_eq, hv_fix]
    exact hClear_v w hw
  · intro p hp
    obtain ⟨_, hi⟩ := hConf p hp
    exact hi

end SelfHitAndMultiCrossingComposer

#print axioms childALead08_exitRim_regularAnnulus4D
#print axioms childALead08_blendedNormalFrame_contDiff
#print axioms childALead08_rotAngle2D_fiber_iff_bB
#print axioms childALead08_compose_disj_diffeos
#print axioms childALead08_multiCrossing_and_selfHit_localized_push
#print axioms childALead08_selfHit_localized_push_preserves_partner

end Poincare4DModern.Core
