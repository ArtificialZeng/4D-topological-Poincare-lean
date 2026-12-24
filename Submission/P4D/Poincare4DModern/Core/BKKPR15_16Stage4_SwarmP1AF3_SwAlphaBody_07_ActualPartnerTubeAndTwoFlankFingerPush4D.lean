/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwAlphaBody_03_PrePunctureRealChartV3BStage4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwAlphaBody_06_SimultaneousCleanChordTubes4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwBBPush_01_Model2HitFingerAndFiberInv4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildALead_10_ExteriorShellTorGlueToNeck4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwCaseAAlt_07_FiberImageSourceLocalV3BBridge4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwRootWire_06_OffsetWallTipAdapter4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_05B2_ParTorusExactWall4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_07D_ControlledSupplyFromDirectBranches4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusTwoRoundS2_02A_TubeStretch

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Path Alpha `V3B` Actual A-Partner Torus 2-Hit Finger Push, `#235` Exit Rims & Mixed A+B 3-Radius Source-Local Assembly (`SwAlphaBody_07`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwAlphaBody_07_ActualPartnerTubeAndTwoFlankFingerPush4D`)

Zero-overlap Link-A closing engine built strictly on **ALREADY-COMPILED** `.olean`s:

1. **Section 1 — Global `C^∞` Radial Exterior-Collar Squeeze (`swAlphaBody07_radialSqueeze2D`)**:
   Explicit global `SmoothEucDiffeo 2` `ρ_c` (`0 < c < 1`) with `g(r) = r + τ((r - 1/2)/(1/4))(1 - c)(1 - r)`
   fixing `ball 0 (1/2)` pointwise, preserving `{‖v‖ ≤ 1}` identically (`‖ρ_c v‖ ≤ 1 ↔ ‖v‖ ≤ 1`),
   and acting as exact affine `r ↦ 1 + c * (r - 1)` on `{‖v‖ ≥ 3/4}` — squeezing `SwBBPush_01`'s
   entire 2-hit finger box `{‖v‖ < 2}` into `{‖v‖ < 1 + c}` for ANY `V0Stage1ExtClear` collar width
   `ε_ext > 0` while linearly preserving `#235` exterior normal-shell rims!
2. **Section 2 — A-Partner (`isB = false`) `GPT-V3B-39` Half-Offset Avoidance & Stage-1 Torus 2-Hit Finger Push + Two `#235` Exit Rims**:
   - `swAlphaBody07_parA_halfOffset_avoids_ownA_and_v6KbB`: A-side half-offset (`α' = α / 2`) strict
     avoidance of BOTH full-width `v6StepDKbB Qv` AND the entire own A-branch attaching region
     (`open_disj_bdy`-safe even on A self-hits `x = y`!).
   - `swAlphaBody07_torusDockA_chart_and_v6KbB_clear`: explicit `C^∞` regular globally injective 4D
     A-partner Stage-1 torus docking chart `Φ_sqDockA : U_box → M` on the lower-right quadrant
     `t_p ∈ [-π/2 + 1/4, -1/4]` with `Disjoint (Φ_sqDockA '' U_box) (v6StepDKbB Qv)` via compiled
     `r2b_parTorus_neg_quad_disj_v6KbB` + `V0Stage1ExtClear` and exact `modelPuncturedTorus4D` test.
   - `swAlphaBody07_parA_actual_twoHitFinger_and_exitRims`: lifts compiled
     `SwBBPush_01.swBBPush_model2HitFingerDiffeo4D` + BOTH `SwBBPush_01.swBBPush_quarterBend_regularAnnulus`
     into a global compactly-supported `SmoothDiffeo4D M` (`Φ_pushA`) and TWO mutually-disjoint
     full-framed `Cdx25B2RegularAnnulus M` (`A_plus, A_minus`) clearing `(S1.t k).torusMap j' ''
     modelPuncturedTorus4D`, `range (basisA j).map` (`open_disj_bdy`-safe even for A self-hits!),
     AND full-width `v6StepDKbB Qv`, landing point-for-point on `ChildALead_10`'s `#235` exit rims!
3. **Section 3 — Unified 3-Radius (`0 < r_p < a < d`) Self-Hit-Safe Mixed A+B Source-Local Assembly → `SwAlphaBody_03` / `Sub24_07C/07D` → `hP1A_v3`**:
   - `swAlphaBody07_mixedAB_sourceLocal_threeRadius_cap`: pre-compresses `ball 0 R₀` (`0 < R₀ < 1`)
     into `ball 0 (3/8)` and splices `m` pairwise-disjoint A-partner (`v6StepDKbB`-free) and B-partner
     (3-radius `0 < r_p < a < d`, `GPT-V3B-38` fiber-image `∀ v, ∃ n : ClosedD2`, `GPT-V3B-39` half-offset
     compatible) source-local patches simultaneously on `CdxAstraV3B_02P`.
   - `swAlphaBody07_mixedAB_height1Grope_stagePaths`: re-indexes the B-partner subset cleanly into
     compiled `SwAlphaBody_03.swAlphaBody03_realChart_height1Grope_stagePaths` to output a literal
     height-1 `SmoothModelGrope4D b 1` carrying BOTH `Sub24V3BStageClearAt` AND `CdxAstraV3BStagePaths`
     (zero `hExit`, zero `n = v`), `doublePoints.Finite`, and `CdxUltra25TopCapGood` children!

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
open scoped Manifold ContDiff Classical RealInnerProductSpace

/-! ## Section 1: Global `C^∞` Radial Exterior-Collar Squeeze `swAlphaBody07_radialSqueeze2D` -/

section RadialSqueeze

/-- Smooth 1D radial profile equal to `r` for `r ≤ 1/2` and exact linear `1 + c * (r - 1)` for
`r ≥ 3/4`, with `deriv ≥ c > 0` everywhere on `ℝ` for `0 < c < 1`. -/
def swAlphaBody07RadProf (c r : ℝ) : ℝ :=
  r + Real.smoothTransition ((r - 1 / 2) / (1 / 4)) * (1 - c) * (1 - r)

lemma swAlphaBody07RadProf_contDiff (c : ℝ) : ContDiff ℝ ∞ (swAlphaBody07RadProf c) :=
  contDiff_id.add
    (((Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      contDiff_const).mul (contDiff_const.sub contDiff_id))

lemma swAlphaBody07RadProf_eq_id {c r : ℝ} (hr : r ≤ 1 / 2) :
    swAlphaBody07RadProf c r = r := by
  unfold swAlphaBody07RadProf
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))]
  ring

lemma swAlphaBody07RadProf_eq_lin {c r : ℝ} (hr : 3 / 4 ≤ r) :
    swAlphaBody07RadProf c r = 1 + c * (r - 1) := by
  unfold swAlphaBody07RadProf
  rw [Real.smoothTransition.one_of_one_le ((one_le_div (by norm_num)).mpr (by linarith))]
  ring

lemma swAlphaBody07RadProf_deriv_ge {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (r : ℝ) :
    c ≤ deriv (swAlphaBody07RadProf c) r := by
  by_cases hlt : r < 1 / 2
  · have hev : swAlphaBody07RadProf c =ᶠ[𝓝 r] id :=
      Filter.Eventually.mono ((isOpen_lt continuous_id continuous_const).mem_nhds hlt)
        fun t ht => swAlphaBody07RadProf_eq_id ht.le
    rw [hev.deriv_eq, deriv_id]; linarith
  · by_cases hgt : 3 / 4 < r
    · have hev : swAlphaBody07RadProf c =ᶠ[𝓝 r] fun t => 1 + c * (t - 1) :=
        Filter.Eventually.mono ((isOpen_lt continuous_const continuous_id).mem_nhds hgt)
          fun t ht => swAlphaBody07RadProf_eq_lin ht.le
      have hd : HasDerivAt (fun t : ℝ => 1 + c * (t - 1)) c r := by
        simpa using (((hasDerivAt_id r).sub_const 1).const_mul c).const_add 1
      rw [hev.deriv_eq, hd.deriv]
    · push Not at hlt hgt
      let u : ℝ := (r - 1 / 2) / (1 / 4)
      have hτ_diff : DifferentiableAt ℝ Real.smoothTransition u :=
        (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) u
      have hu_d : HasDerivAt (fun t : ℝ => (t - 1 / 2) / (1 / 4)) 4 r :=
        (((hasDerivAt_id r).sub_const (1 / 2 : ℝ)).div_const (1 / 4 : ℝ)).congr_deriv (by norm_num)
      have hτ_d : HasDerivAt (fun t : ℝ => Real.smoothTransition ((t - 1 / 2) / (1 / 4)))
          (deriv Real.smoothTransition u * 4) r :=
        HasDerivAt.comp (h₂ := Real.smoothTransition) r hτ_diff.hasDerivAt hu_d
      have hprod : HasDerivAt
          (fun t : ℝ => Real.smoothTransition ((t - 1 / 2) / (1 / 4)) * (1 - c) * (1 - t))
          ((deriv Real.smoothTransition u * 4 * (1 - c)) * (1 - r) +
            (Real.smoothTransition u * (1 - c)) * (-1)) r := by
        have h1 := hτ_d.mul_const (1 - c)
        have h2 : HasDerivAt (fun t : ℝ => (1 : ℝ) - t) (-1) r := (hasDerivAt_id r).const_sub (1 : ℝ)
        exact h1.mul h2
      have htot : HasDerivAt (swAlphaBody07RadProf c)
          (1 + ((deriv Real.smoothTransition u * 4 * (1 - c)) * (1 - r) +
            (Real.smoothTransition u * (1 - c)) * (-1))) r :=
        (hasDerivAt_id r).add hprod
      rw [htot.deriv]
      have hτ1 : Real.smoothTransition u ≤ 1 := Real.smoothTransition.le_one u
      have hτd0 : 0 ≤ deriv Real.smoothTransition u := swBBPush_smoothTransition_deriv_props.1 u
      have hterm1 : c ≤ 1 - Real.smoothTransition u * (1 - c) := by nlinarith
      have hterm2 : 0 ≤ deriv Real.smoothTransition u * 4 * (1 - c) * (1 - r) := by
        have : 0 ≤ 1 - r := by linarith
        positivity
      linarith

/-- **Global `C^∞` 2D Radial Exterior-Collar Squeeze (`swAlphaBody07_radialSqueeze2D`)**:
For any `0 < c < 1`, yields a global `SmoothEucDiffeo 2` `ρ_c` fixing `closedBall 0 (1/2)` pointwise,
preserving `{‖v‖ ≤ 1}` identically, and acting as exact linear `r ↦ 1 + c * (r - 1)` on `‖v‖ ≥ 3/4`
(hence squeezing `{‖v‖ < 2}` strictly into `{‖v‖ < 1 + c}`). -/
theorem swAlphaBody07_radialSqueeze2D {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ ρ : SmoothEucDiffeo 2,
      (∀ v : Euc 2, ‖ρ.toEquiv v‖ = swAlphaBody07RadProf c ‖v‖) ∧
      (∀ v : Euc 2, ‖v‖ ≤ 1 / 2 → ρ.toEquiv v = v) ∧
      (∀ (r : ℝ) (u : Euc 2), 3 / 4 ≤ r → ‖u‖ = 1 →
        ρ.toEquiv (r • u) = (1 + c * (r - 1)) • u) ∧
      (∀ v : Euc 2, ‖ρ.toEquiv v‖ ≤ 1 ↔ ‖v‖ ≤ 1) ∧
      (∀ v : Euc 2, ‖v‖ < 2 → ‖ρ.toEquiv v‖ < 1 + c) := by
  let g : ℝ → ℝ := swAlphaBody07RadProf c
  have hg_cd : ContDiff ℝ ∞ g := swAlphaBody07RadProf_contDiff c
  have hg_deriv : ∀ r : ℝ, c ≤ deriv g r := swAlphaBody07RadProf_deriv_ge hc0 hc1
  have hg_strict : StrictMono g :=
    strictMono_of_deriv_pos fun r => lt_of_lt_of_le hc0 (hg_deriv r)
  -- Build `C^∞` inverse `g_inv` via compiled `swBBPush_fiberwise_euc4_diffeo 0`.
  let F4 : Euc4 → Euc4 := fun z => WithLp.toLp 2 ![g (z 0), z 1, z 2, z 3]
  have hF4_cd : ContDiff ℝ ∞ F4 := by
    have hcoord (i : Fin 4) : ContDiff ℝ ∞ (fun z : Euc4 => z i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.contDiff.comp
      (contDiff_pi.mpr fun i => by
        fin_cases i
        · exact hg_cd.comp (hcoord 0)
        · exact hcoord 1
        · exact hcoord 2
        · exact hcoord 3)
  have hF4_other : ∀ (z : Euc4) (k : Fin 4), k ≠ 0 → F4 z k = z k := fun z k hk => by
    fin_cases k
    · exact (hk rfl).elim
    all_goals rfl
  have hF4_deriv : ∀ z : Euc4,
      c ≤ deriv (fun t : ℝ => F4 (z + t • EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) 0) 0 := fun z => by
    have hEq : (fun t : ℝ => F4 (z + t • EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) 0) =
        fun t => g (z 0 + t) := by
      funext t; simp [F4, EuclideanSpace.single]
    rw [hEq]
    have hd : HasDerivAt (fun t : ℝ => g (z 0 + t)) (deriv g (z 0 + 0) * 1) 0 :=
      HasDerivAt.comp (h₂ := g) 0 ((hg_cd.differentiable (by simp) _).hasDerivAt)
        ((hasDerivAt_id (0 : ℝ)).const_add (z 0))
    rw [hd.deriv, add_zero, mul_one]; exact hg_deriv (z 0)
  obtain ⟨Φ4, hΦ4_eq, _, hΦ4_symm_cd⟩ :=
    swBBPush_fiberwise_euc4_diffeo 0 hF4_cd hF4_other hc0 hF4_deriv
  let g_inv : ℝ → ℝ := fun s => (Φ4.symm (WithLp.toLp 2 ![s, 0, 0, 0])) 0
  have hginv_cd : ContDiff ℝ ∞ g_inv := by
    have hinj_euc : ContDiff ℝ ∞ (fun s : ℝ => (WithLp.toLp 2 ![s, 0, 0, 0] : Euc4)) :=
      (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.contDiff.comp
        (contDiff_pi.mpr fun i => by fin_cases i; exact contDiff_id; all_goals exact contDiff_const)
    exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.comp (hΦ4_symm_cd.comp hinj_euc)
  have hginv_left : ∀ r : ℝ, g_inv (g r) = r := fun r => by
    have h1 : Φ4 (WithLp.toLp 2 ![r, 0, 0, 0]) = WithLp.toLp 2 ![g r, 0, 0, 0] := by
      rw [hΦ4_eq]; ext i; fin_cases i <;> rfl
    dsimp only [g_inv]; rw [← h1, Φ4.symm_apply_apply]; rfl
  have hginv_right : ∀ s : ℝ, g (g_inv s) = s := fun s => by
    set w := Φ4.symm (WithLp.toLp 2 ![s, 0, 0, 0])
    have h1 : Φ4 w = WithLp.toLp 2 ![s, 0, 0, 0] := Φ4.apply_symm_apply _
    rw [hΦ4_eq] at h1
    exact congrArg (fun z : Euc4 => z 0) h1
  have hg_half : g (1 / 2) = 1 / 2 := swAlphaBody07RadProf_eq_id le_rfl
  have hg_zero : g 0 = 0 := swAlphaBody07RadProf_eq_id (by norm_num)
  have hg_one : g 1 = 1 := by simpa using swAlphaBody07RadProf_eq_lin (c := c) (r := 1) (by norm_num)
  have hginv_id : ∀ s : ℝ, s ≤ 1 / 2 → g_inv s = s := fun s hs => by
    have h1 := hginv_left s
    rwa [show g s = s from swAlphaBody07RadProf_eq_id hs] at h1
  have hg_le_half_iff : ∀ r : ℝ, g r ≤ 1 / 2 ↔ r ≤ 1 / 2 := fun r =>
    ⟨fun h => hg_strict.le_iff_le.mp (hg_half.symm ▸ h),
     fun h => hg_half ▸ hg_strict.monotone h⟩
  have hginv_le_half_iff : ∀ s : ℝ, g_inv s ≤ 1 / 2 ↔ s ≤ 1 / 2 := fun s => by
    rw [← hg_le_half_iff (g_inv s), hginv_right s]
  have hg_pos_of_gt : ∀ r : ℝ, 1 / 2 < r → 0 < g r := fun r hr => by
    have h1 : g (1 / 2) < g r := hg_strict hr
    rw [hg_half] at h1; linarith
  have hginv_pos_of_gt : ∀ s : ℝ, 1 / 2 < s → 0 < g_inv s := fun s hs => by
    by_contra! hle
    have h1 : g (g_inv s) ≤ g 0 := hg_strict.monotone hle
    rw [hginv_right s, hg_zero] at h1; linarith
  let toF : Euc 2 → Euc 2 := fun v => if ‖v‖ ≤ 1 / 2 then v else (g ‖v‖ / ‖v‖) • v
  let invF : Euc 2 → Euc 2 := fun w => if ‖w‖ ≤ 1 / 2 then w else (g_inv ‖w‖ / ‖w‖) • w
  have hto_norm : ∀ v : Euc 2, ‖toF v‖ = g ‖v‖ := fun v => by
    dsimp only [toF]; split_ifs with hv
    · exact (swAlphaBody07RadProf_eq_id hv).symm
    · have hv_gt : 1 / 2 < ‖v‖ := not_le.mp hv
      have hv_pos : 0 < ‖v‖ := by linarith
      have hg_pos : 0 < g ‖v‖ := hg_pos_of_gt ‖v‖ hv_gt
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hg_pos.le hv_pos.le), div_mul_cancel₀ _ hv_pos.ne']
  have hinv_norm : ∀ w : Euc 2, ‖invF w‖ = g_inv ‖w‖ := fun w => by
    dsimp only [invF]; split_ifs with hw
    · exact (hginv_id ‖w‖ hw).symm
    · have hw_gt : 1 / 2 < ‖w‖ := not_le.mp hw
      have hw_pos : 0 < ‖w‖ := by linarith
      have hgi_pos : 0 < g_inv ‖w‖ := hginv_pos_of_gt ‖w‖ hw_gt
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hgi_pos.le hw_pos.le), div_mul_cancel₀ _ hw_pos.ne']
  have hleft : ∀ v : Euc 2, invF (toF v) = v := fun v => by
    by_cases hv : ‖v‖ ≤ 1 / 2
    · have h1 : toF v = v := by dsimp only [toF]; split_ifs; rfl
      rw [h1]; dsimp only [invF]; split_ifs; rfl
    · have htv_not : ¬ ‖toF v‖ ≤ 1 / 2 := by rw [hto_norm, hg_le_half_iff]; exact hv
      have hv_pos : 0 < ‖v‖ := by linarith [not_le.mp hv]
      have hg_pos : 0 < g ‖v‖ := hg_pos_of_gt ‖v‖ (not_le.mp hv)
      have h1 : toF v = (g ‖v‖ / ‖v‖) • v := by dsimp only [toF]; split_ifs; rfl
      dsimp only [invF]; rw [ite_eq_right_iff.mpr fun h => (htv_not h).elim, hto_norm, hginv_left, h1, smul_smul]
      have hmul : (‖v‖ / g ‖v‖) * (g ‖v‖ / ‖v‖) = 1 := by field_simp [hv_pos.ne', hg_pos.ne']
      rw [hmul, one_smul]
  have hright : ∀ w : Euc 2, toF (invF w) = w := fun w => by
    by_cases hw : ‖w‖ ≤ 1 / 2
    · have h1 : invF w = w := by dsimp only [invF]; split_ifs; rfl
      rw [h1]; dsimp only [toF]; split_ifs; rfl
    · have hiw_not : ¬ ‖invF w‖ ≤ 1 / 2 := by rw [hinv_norm, hginv_le_half_iff]; exact hw
      have hw_pos : 0 < ‖w‖ := by linarith [not_le.mp hw]
      have hgi_pos : 0 < g_inv ‖w‖ := hginv_pos_of_gt ‖w‖ (not_le.mp hw)
      have h1 : invF w = (g_inv ‖w‖ / ‖w‖) • w := by dsimp only [invF]; split_ifs; rfl
      dsimp only [toF]; rw [ite_eq_right_iff.mpr fun h => (hiw_not h).elim, hinv_norm, hginv_right, h1, smul_smul]
      have hmul : (‖w‖ / g_inv ‖w‖) * (g_inv ‖w‖ / ‖w‖) = 1 := by field_simp [hw_pos.ne', hgi_pos.ne']
      rw [hmul, one_smul]
  have hto_cd : ContDiff ℝ ∞ toF := by
    rw [contDiff_iff_contDiffAt]
    intro v
    by_cases hv : ‖v‖ < 1 / 2
    · refine contDiffAt_id.congr_of_eventuallyEq
        (Filter.Eventually.mono ((isOpen_lt continuous_norm continuous_const).mem_nhds hv)
          fun x hx => by dsimp only [toF]; split_ifs; rfl; linarith)
    · have hv_gt : 1 / 4 < ‖v‖ := by linarith [not_lt.mp hv]
      have hfn_cd : ContDiffAt ℝ ∞ (fun x : Euc 2 => (g ‖x‖ / ‖x‖) • x) v := by
        have hn : ContDiffAt ℝ ∞ (fun x : Euc 2 => ‖x‖) v :=
          contDiffAt_norm ℝ (norm_pos_iff.mp (by linarith))
        exact ((hg_cd.contDiffAt.comp v hn).div hn (by linarith)).smul contDiffAt_id
      refine hfn_cd.congr_of_eventuallyEq
        (Filter.Eventually.mono ((isOpen_lt continuous_const continuous_norm).mem_nhds hv_gt)
          fun x hx => ?_)
      dsimp only [toF]; split_ifs with hxle
      · rw [show g ‖x‖ = ‖x‖ from swAlphaBody07RadProf_eq_id hxle, div_self (by linarith), one_smul]
      · rfl
  have hinv_cd : ContDiff ℝ ∞ invF := by
    rw [contDiff_iff_contDiffAt]
    intro w
    by_cases hw : ‖w‖ < 1 / 2
    · refine contDiffAt_id.congr_of_eventuallyEq
        (Filter.Eventually.mono ((isOpen_lt continuous_norm continuous_const).mem_nhds hw)
          fun x hx => by dsimp only [invF]; split_ifs; rfl; linarith)
    · have hw_gt : 1 / 4 < ‖w‖ := by linarith [not_lt.mp hw]
      have hfn_cd : ContDiffAt ℝ ∞ (fun x : Euc 2 => (g_inv ‖x‖ / ‖x‖) • x) w := by
        have hn : ContDiffAt ℝ ∞ (fun x : Euc 2 => ‖x‖) w :=
          contDiffAt_norm ℝ (norm_pos_iff.mp (by linarith))
        exact ((hginv_cd.contDiffAt.comp w hn).div hn (by linarith)).smul contDiffAt_id
      refine hfn_cd.congr_of_eventuallyEq
        (Filter.Eventually.mono ((isOpen_lt continuous_const continuous_norm).mem_nhds hw_gt)
          fun x hx => ?_)
      dsimp only [invF]; split_ifs with hxle
      · rw [hginv_id ‖x‖ hxle, div_self (by linarith), one_smul]
      · rfl
  let ρ : SmoothEucDiffeo 2 :=
    { toEquiv := ⟨toF, invF, hleft, hright⟩
      contDiff_toFun := hto_cd
      contDiff_invFun := hinv_cd }
  refine ⟨ρ, hto_norm, fun v hv => by change toF v = v; dsimp only [toF]; split_ifs; rfl, ?_, ?_, ?_⟩
  · intro r u hr hu
    have hr_pos : 0 < r := by linarith
    have hn : ‖r • u‖ = r := by rw [norm_smul, Real.norm_of_nonneg hr_pos.le, hu, mul_one]
    change toF (r • u) = _
    dsimp only [toF]
    split_ifs with hle
    · linarith
    · rw [hn, show g r = 1 + c * (r - 1) from swAlphaBody07RadProf_eq_lin hr, smul_smul,
        div_mul_cancel₀ _ hr_pos.ne']
  · intro v
    change ‖toF v‖ ≤ 1 ↔ ‖v‖ ≤ 1
    rw [hto_norm]
    exact ⟨fun h => hg_strict.le_iff_le.mp (hg_one.symm ▸ h),
      fun h => hg_one ▸ hg_strict.monotone h⟩
  · intro v hv
    change ‖toF v‖ < 1 + c
    rw [hto_norm]
    have h2 : g 2 = 1 + c := by
      have h := swAlphaBody07RadProf_eq_lin (c := c) (r := 2) (by norm_num)
      linarith
    rw [← h2]; exact hg_strict hv

end RadialSqueeze

/-! ## Section 2: A-Partner Half-Offset Avoidance, Stage-1 Torus Docking Chart & Lifted 2-Hit Finger + `#235` Exit Rims -/

section APartnerTorusDockAndPush

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

/-- **`GPT-V3B-39` A-Partner Half-Offset (`α' = α / 2`) Strict Own-Attachment & `v6StepDKbB` Avoidance**:
For any actual Stage-1 `.parallelTorus l sgn α ρ` handle `(k, j)` under `P1AStage4Stage1Clear`,
every point of the half-offset A-side normal disc (`w₁ = 4 * α + e * n₁`, `|e| ≤ α`, `|w₀| ≤ 1/2`)
strictly avoids BOTH literal full-width `v6StepDKbB Qv` AND the entire own A-branch attaching region
`range (basisA j).map` (`open_disj_bdy`-safe even on A self-hits `x = y`!). -/
theorem swAlphaBody07_parA_halfOffset_avoids_ownA_and_v6KbB
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g)
    (l : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ} {hα : |α| ≤ 1 / 16} {hρ : 0 < ρ} {hρ' : ρ ≤ 1 / 32}
    {hA hB} (hk : S1.kind k j = .parallelTorus l sgn α ρ hα hρ hρ' hA hB)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z : Set M} (hClear : P1AStage4Stage1Clear ε Z S1)
    (θ₀ : BoundaryS1) {w₀ e : ℝ} (hw₀ : |w₀| ≤ 1 / 2) (he : |e| ≤ α) (n : ClosedD2) :
    ∃ att_pt : attachingRegion,
      att_pt.1.1.1 = rotAngle2D (e * n.1 0) θ₀.1 ∧
      att_pt.1.2.1 = WithLp.toLp 2 ![w₀, 4 * α + e * n.1 1] ∧
      let x := (preparedCapBoundary (Qv.Q.transverseSurface l) (extra05_capAIdx Qv l)).map att_pt
      x ∉ v6StepDKbB Qv ∧
      x ∉ Set.range ((S1.T k).stage.toThickened.basisA (j.cast (S1.stage1_basis_props k).1.symm)).map := by
  have hpar : S1.isParTorus k j := by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]
  have hb := hClear.1 ⟨k, j, hpar⟩
  obtain ⟨_, _, hαeq, hρeq⟩ := S1.parTorus_eq_of_kind k j hk hpar
  have hα0 : 0 < α := hαeq ▸ hb.1
  have hα200 : α ≤ 1 / 200 := hαeq ▸ hb.2.1
  have hρ8 : ρ ≤ α / 8 := by rw [← hαeq, ← hρeq]; exact hb.2.2.1
  have hcoord (v : ClosedD2) : |v.1 1| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 1).trans (mem_closedBall_zero_iff.mp v.2)
  have hen1 : |e * n.1 1| ≤ α := by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (hcoord n)).trans he
  let u_vec : Euc 2 := rotAngle2D (e * n.1 0) θ₀.1
  have hu_norm : ‖u_vec‖ = 1 := by
    rw [norm_rotAngle2D, mem_sphere_zero_iff_norm.mp θ₀.2]
  let w_vec : Euc 2 := WithLp.toLp 2 ![w₀, 4 * α + e * n.1 1]
  have hw_le1 : ‖w_vec‖ ≤ 1 := by
    have h1 : w₀ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg w₀]
    have h2_abs : |4 * α + e * n.1 1| ≤ 5 * α := by
      have := abs_add_le (4 * α) (e * n.1 1); rw [abs_of_pos (by positivity : 0 < 4 * α)] at this; linarith
    have h2 : (4 * α + e * n.1 1) ^ 2 ≤ (5 * α) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2_abs 2
    have hsq : ‖w_vec‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [w_vec, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      nlinarith
    nlinarith [norm_nonneg w_vec]
  let att_pt : attachingRegion :=
    ⟨(⟨u_vec, mem_closedBall_zero_iff.mpr hu_norm.le⟩, ⟨w_vec, mem_closedBall_zero_iff.mpr hw_le1⟩),
     mem_sphere_zero_iff_norm.mpr hu_norm⟩
  refine ⟨att_pt, rfl, rfl, ?_, ?_⟩
  · -- Disjoint from full-width `v6StepDKbB Qv` via `swarmModelMeridians_disjoint`.
    rintro hmem
    rcases Set.mem_iUnion.mp hmem with ⟨m, p, hp⟩
    have hA_eq : (preparedCapBoundary (Qv.Q.transverseSurface l) (extra05_capAIdx Qv l)).map att_pt =
        (Qv.Q.cornerChart l).chart.scaledEmbed (swarmModelMeridianA.framing att_pt.1) := by
      rw [hLift.basisA_map_eq l att_pt]
      exact congrArg _ (swarmModelMeridianA.agrees_boundary att_pt).symm
    have hB_eq : (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map p =
        (Qv.Q.cornerChart m).chart.scaledEmbed (swarmModelMeridianB.framing p.1) := by
      rw [hLift.basisB_map_eq m p]
      exact congrArg _ (swarmModelMeridianB.agrees_boundary p).symm
    have hA4 : swarmModelMeridianA.framing att_pt.1 ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num)
        (swarmModelMeridianA_framing_subset_ball2 ⟨att_pt.1, rfl⟩))
    have hB4 : swarmModelMeridianB.framing p.1 ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num)
        (swarmModelMeridianB_framing_subset_ball2 ⟨p.1, rfl⟩))
    by_cases hml : m = l
    · subst hml
      have hmod := (Qv.Q.cornerChart m).chart.scaledEmbed_injOn (Qv.Q.cornerChart m).scale_four.le
        hA4 hB4 (hA_eq.symm.trans (hp.symm.trans hB_eq))
      exact Set.disjoint_left.mp swarmModelMeridians_disjoint ⟨att_pt.1, rfl⟩ ⟨p.1, hmod.symm⟩
    · have h1 := (Qv.Q.cornerChart l).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart l).scale_four.le ⟨_, hA4, rfl⟩
      have h2 := (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le ⟨_, hB4, rfl⟩
      rw [← hA_eq, ← hp, hB_eq] at h1
      exact Set.disjoint_left.mp (hCorner_pw hml) h2 h1
  · -- Disjoint from own A-branch attaching region via `(preparedCapBoundary ...).isEmbedding.injective`.
    rintro ⟨p, hp⟩
    let q := swarmParAttachingCoord sgn (show |8 * α| ≤ 1 / 2 by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith [hα200]) hρ hρ' p
    have hAtt : ((S1.T k).stage.toThickened.basisA (j.cast (S1.stage1_basis_props k).1.symm)).map p =
        (preparedCapBoundary (Qv.Q.transverseSurface l) (extra05_capAIdx Qv l)).map q := by
      rw [(S1.stage1_basis_props k).2.2.1 j p, hA p,
        ((Qv.capSmooth l (extra05_capAIdx Qv l)).swarmParSubCap sgn _ hρ hρ').disc.agrees_boundary p]
      rfl
    rw [hAtt] at hp
    have hqp : q = att_pt :=
      (preparedCapBoundary (Qv.Q.transverseSurface l) (extra05_capAIdx Qv l)).isEmbedding.injective hp
    have h1 := congrArg (fun r : attachingRegion => (r.1.2 : Euc 2) 1) hqp
    change 8 * α + (if sgn then -ρ else ρ) * (p.1.2 : Euc 2) 1 = 4 * α + e * n.1 1 at h1
    have hpert : |(if sgn then -ρ else ρ) * (p.1.2 : Euc 2) 1| ≤ ρ := by
      rw [abs_mul]
      have hs : |if sgn then -ρ else ρ| = ρ := by cases sgn <;> simp [abs_of_pos hρ]
      rw [hs]; exact mul_le_of_le_one_right hρ.le (hcoord p.1.2)
    linarith [(abs_le.mp hpert).1, (abs_le.mp hen1).2]

/-- Model 4D A-partner torus-collar chart centered at lower-quadrant angle `t_p`:
`(s₁, s₂, v₁, v₂) ↦ torusThickMap (rotAngle2D (t_p + s₁) e₀) (rotAngle2D s₂ (-e₀)) (v₁, v₂)`. -/
def swAlphaBody07TorusDockAModel (t_p : ℝ) (z : Euc4) : Euc4 :=
  torusThickMap
    (rotAngle2D (t_p + z 0) torusBaseE0)
    (rotAngle2D (z 1) torusAntiE0)
    (euc4SndCLM z)

private lemma swAlphaBody07_rotAngle2D_add (a b : ℝ) (u : Euc 2) :
    rotAngle2D a (rotAngle2D b u) = rotAngle2D (a + b) u := by
  ext i; fin_cases i <;> simp [rotAngle2D, Real.cos_add, Real.sin_add] <;> ring

private lemma swAlphaBody07_rotAngle2D_det_sin (t : ℝ) {u₀ : Euc 2} (hu : ‖u₀‖ = 1) :
    u₀ 0 * (rotAngle2D t u₀) 1 - u₀ 1 * (rotAngle2D t u₀) 0 = Real.sin t := by
  simp only [rotAngle2D, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hsq : (u₀ 0) ^ 2 + (u₀ 1) ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq u₀
    rw [Fin.sum_univ_two, hu, one_pow] at h
    simp only [Real.norm_eq_abs, sq_abs] at h; exact h.symm
  calc u₀ 0 * (Real.sin t * u₀ 0 + Real.cos t * u₀ 1) -
        u₀ 1 * (Real.cos t * u₀ 0 - Real.sin t * u₀ 1)
      = Real.sin t * ((u₀ 0) ^ 2 + (u₀ 1) ^ 2) := by ring
    _ = Real.sin t := by rw [hsq, mul_one]

private lemma swAlphaBody07_contDiff_torusThickMap :
    ContDiff ℝ ∞ (fun p : (Euc 2 × Euc 2) × Euc 2 => torusThickMap p.1.1 p.1.2 p.2) := by
  unfold torusThickMap
  exact euc2ProdToEuc4CLM.contDiff.comp
    (((contDiff_const.add (contDiff_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd))).smul
        (contDiff_fst.comp contDiff_fst)).prodMk
     ((contDiff_const.add (contDiff_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd))).smul
        (contDiff_snd.comp contDiff_fst)))

private lemma swAlphaBody07_torusDockAModel_regular (t_p : ℝ) :
    let U₀ : Set Euc4 := {z : Euc4 | |z 0| < 1 / 2 ∧ |z 1| < 1 ∧ ‖euc4SndCLM z‖ < 3 / 2}
    IsOpen U₀ ∧
    ContDiffOn ℝ ∞ (swAlphaBody07TorusDockAModel t_p) U₀ ∧
    (∀ z ∈ U₀, swAlphaBody07TorusDockAModel t_p z ∈ torusThickOpenDom) ∧
    (∀ z ∈ U₀, Function.Bijective (fderiv ℝ (swAlphaBody07TorusDockAModel t_p) z)) ∧
    Set.InjOn (swAlphaBody07TorusDockAModel t_p) U₀ := by
  intro U₀
  have hU₀_open : IsOpen U₀ :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  have hcoord (i : Fin 4) : ContDiff ℝ ∞ (fun z : Euc4 => z i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hrot_cd : ∀ (α : Euc4 → ℝ) (u₀ : Euc 2), ContDiff ℝ ∞ α →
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
  have hcd : ContDiff ℝ ∞ (swAlphaBody07TorusDockAModel t_p) := by
    have hEq : swAlphaBody07TorusDockAModel t_p = fun z =>
        torusThickMap (rotAngle2D (t_p + z 0) torusBaseE0)
          (rotAngle2D (z 1) torusAntiE0) (euc4SndCLM z) := rfl
    rw [hEq]
    exact swAlphaBody07_contDiff_torusThickMap.comp
      (((hrot_cd _ _ (contDiff_const.add (hcoord 0))).prodMk
        (hrot_cd _ _ (hcoord 1))).prodMk euc4SndCLM.contDiff)
  let u₀ : Euc 2 := rotAngle2D t_p torusBaseE0
  have hu₀ : ‖u₀‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
  let F_inv : Euc4 → Euc4 := fun w =>
    let θ := torusThickInvTheta w
    let φ := torusThickInvPhi w
    let v := torusThickInvV w
    WithLp.toLp 2 ![Real.arcsin (u₀ 0 * θ 1 - u₀ 1 * θ 0), Real.arcsin (-(φ 1)), v 0, v 1]
  have hdom_and_inv : ∀ z ∈ U₀,
      swAlphaBody07TorusDockAModel t_p z ∈ torusThickOpenDom ∧
      F_inv (swAlphaBody07TorusDockAModel t_p z) = z ∧
      ContDiffAt ℝ ∞ F_inv (swAlphaBody07TorusDockAModel t_p z) := by
    intro z hz
    have hθn : ‖rotAngle2D (t_p + z 0) torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
    have hφn : ‖rotAngle2D (z 1) torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
    have hv0 : |euc4SndCLM z 0| < 2 :=
      ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM z) 0).trans_lt hz.2.2).trans (by norm_num)
    have hv1 : |euc4SndCLM z 1| < 2 :=
      ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM z) 1).trans_lt hz.2.2).trans (by norm_num)
    obtain ⟨hθ_eq, hφ_eq, hv_eq, hdom⟩ := torusThickInv_leftInverse_open hθn hφn hv0 hv1
    have hdet0 : u₀ 0 * (rotAngle2D (t_p + z 0) torusBaseE0) 1 -
        u₀ 1 * (rotAngle2D (t_p + z 0) torusBaseE0) 0 = Real.sin (z 0) := by
      have hr : rotAngle2D (t_p + z 0) torusBaseE0 = rotAngle2D (z 0) u₀ := by
        rw [add_comm]; exact (swAlphaBody07_rotAngle2D_add (z 0) t_p torusBaseE0).symm
      rw [hr]; exact swAlphaBody07_rotAngle2D_det_sin (z 0) hu₀
    have hanti1 : -(rotAngle2D (z 1) torusAntiE0 1) = Real.sin (z 1) := by
      simp [rotAngle2D, torusAntiE0]
    have hpi := Real.two_le_pi
    have hz0_abs : |z 0| < 1 := hz.1.trans (by norm_num)
    have hsin0_lt : -1 < Real.sin (z 0) ∧ Real.sin (z 0) < 1 :=
      abs_lt.mp ((Real.abs_sin_le_abs (x := z 0)).trans_lt hz0_abs)
    have hsin1_lt : -1 < Real.sin (z 1) ∧ Real.sin (z 1) < 1 :=
      abs_lt.mp ((Real.abs_sin_le_abs (x := z 1)).trans_lt hz.2.1)
    have hleft : F_inv (swAlphaBody07TorusDockAModel t_p z) = z := by
      dsimp only [F_inv, swAlphaBody07TorusDockAModel]
      rw [hθ_eq, hφ_eq, hv_eq, hdet0, hanti1,
        Real.arcsin_sin (by linarith [(abs_lt.mp hz0_abs).1]) (by linarith [(abs_lt.mp hz0_abs).2]),
        Real.arcsin_sin (by linarith [(abs_lt.mp hz.2.1).1]) (by linarith [(abs_lt.mp hz.2.1).2])]
      ext i; fin_cases i <;> rfl
    have hinv_cd : ContDiffAt ℝ ∞ F_inv (swAlphaBody07TorusDockAModel t_p z) := by
      have hth_at : ContDiffAt ℝ ∞ torusThickInvTheta (swAlphaBody07TorusDockAModel t_p z) :=
        (contDiff_fst.comp_contDiffOn contDiffOn_torusThickInv).contDiffAt
          (isOpen_torusThickOpenDom.mem_nhds hdom)
      have hph_at : ContDiffAt ℝ ∞ torusThickInvPhi (swAlphaBody07TorusDockAModel t_p z) :=
        ((contDiff_fst.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).contDiffAt
          (isOpen_torusThickOpenDom.mem_nhds hdom)
      have hv_at : ContDiffAt ℝ ∞ torusThickInvV (swAlphaBody07TorusDockAModel t_p z) :=
        ((contDiff_snd.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).contDiffAt
          (isOpen_torusThickOpenDom.mem_nhds hdom)
      have hs0_at : ContDiffAt ℝ ∞ (fun w => u₀ 0 * torusThickInvTheta w 1 - u₀ 1 * torusThickInvTheta w 0)
          (swAlphaBody07TorusDockAModel t_p z) :=
        (contDiffAt_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp _ hth_at)).sub
          (contDiffAt_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.comp _ hth_at))
      have hs1_at : ContDiffAt ℝ ∞ (fun w => -(torusThickInvPhi w 1)) (swAlphaBody07TorusDockAModel t_p z) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp _ hph_at).neg
      have hval0 : u₀ 0 * torusThickInvTheta (swAlphaBody07TorusDockAModel t_p z) 1 -
          u₀ 1 * torusThickInvTheta (swAlphaBody07TorusDockAModel t_p z) 0 = Real.sin (z 0) := by
        dsimp only [swAlphaBody07TorusDockAModel]; rw [hθ_eq, hdet0]
      have hval1 : -(torusThickInvPhi (swAlphaBody07TorusDockAModel t_p z) 1) = Real.sin (z 1) := by
        dsimp only [swAlphaBody07TorusDockAModel]; rw [hφ_eq, hanti1]
      have harc0 : ContDiffAt ℝ ∞ (fun w => Real.arcsin (u₀ 0 * torusThickInvTheta w 1 - u₀ 1 * torusThickInvTheta w 0))
          (swAlphaBody07TorusDockAModel t_p z) :=
        (Real.contDiffAt_arcsin (by rw [hval0]; exact hsin0_lt.1.ne')
          (by rw [hval0]; exact hsin0_lt.2.ne)).comp _ hs0_at
      have harc1 : ContDiffAt ℝ ∞ (fun w => Real.arcsin (-(torusThickInvPhi w 1)))
          (swAlphaBody07TorusDockAModel t_p z) :=
        (Real.contDiffAt_arcsin (by rw [hval1]; exact hsin1_lt.1.ne')
          (by rw [hval1]; exact hsin1_lt.2.ne)).comp _ hs1_at
      have hpi : ContDiffAt ℝ ∞ (fun w =>
          ![Real.arcsin (u₀ 0 * torusThickInvTheta w 1 - u₀ 1 * torusThickInvTheta w 0),
            Real.arcsin (-(torusThickInvPhi w 1)), torusThickInvV w 0, torusThickInvV w 1])
          (swAlphaBody07TorusDockAModel t_p z) :=
        contDiffAt_pi.mpr fun i => by
          fin_cases i
          · exact harc0
          · exact harc1
          · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.comp _ hv_at
          · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp _ hv_at
      exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp _ hpi
    exact ⟨hdom, hleft, hinv_cd⟩
  refine ⟨hU₀_open, hcd.contDiffOn, fun z hz => (hdom_and_inv z hz).1, ?_, ?_⟩
  · intro z hz
    have hev : (F_inv ∘ swAlphaBody07TorusDockAModel t_p) =ᶠ[𝓝 z] id :=
      Filter.Eventually.mono (hU₀_open.mem_nhds hz) fun w hw => (hdom_and_inv w hw).2.1
    have hcomp : fderiv ℝ F_inv (swAlphaBody07TorusDockAModel t_p z) ∘L
        fderiv ℝ (swAlphaBody07TorusDockAModel t_p) z = ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp z ((hdom_and_inv z hz).2.2.differentiableAt (by simp))
        (hcd.differentiable (by simp) z), hev.fderiv_eq, fderiv_id]
    have hinj : Function.Injective (fderiv ℝ (swAlphaBody07TorusDockAModel t_p) z) :=
      Function.LeftInverse.injective (f := fderiv ℝ (swAlphaBody07TorusDockAModel t_p) z)
        (g := fderiv ℝ F_inv (swAlphaBody07TorusDockAModel t_p z)) fun v => by
          have := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v) hcomp
          simpa using this
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  · intro z₁ hz₁ z₂ hz₂ hEq
    rw [← (hdom_and_inv z₁ hz₁).2.1, ← (hdom_and_inv z₂ hz₂).2.1, hEq]

/-- **Actual Stage-1 A-Partner Squeezed Torus Docking Chart (`swAlphaBody07_torusDockA_chart_and_v6KbB_clear`)**:
For ANY actual Stage-1 `.parallelTorus l sgn α ρ` handle `(k, j)` under `P1AStage4Stage1Clear` +
`V0Stage1ExtClear` and ANY lower-right-quadrant angle `t_p ∈ [-π/2 + 1/4, -1/4]`, composes
`(S1.t k).torusMap j ∘ swAlphaBody07TorusDockAModel t_p ∘ Ψ_sq4` into a `C^∞`, `Bijective fderiv`,
globally injective 4D chart `Φ_sqDockA` on `U_box = {|z 0| < 1/4, |z 1| < 3/4, ‖(z 2, z 3)‖ < 2}`
that is **100% DISJOINT from literal full-width `v6StepDKbB Qv`** and satisfies
`Φ_sqDockA z ∈ (S1.t k).torusMap j '' modelPuncturedTorus4D ↔ ‖(z 2, z 3)‖ ≤ 1`! -/
theorem swAlphaBody07_torusDockA_chart_and_v6KbB_clear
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
    {t_p : ℝ} (htp_lo : -(Real.pi / 2) + 1 / 4 ≤ t_p) (htp_hi : t_p ≤ -(1 / 4)) :
    let U_box : Set Euc4 := {z : Euc4 | |z 0| < 1 / 4 ∧ |z 1| < 3 / 4 ∧ ‖euc4SndCLM z‖ < 2}
    ∃ (c_sq : ℝ) (ρ_sq : SmoothEucDiffeo 2),
      0 < c_sq ∧ c_sq ≤ 1 / 16 ∧
      (∀ (r_v : ℝ) (u : Euc 2), 3 / 4 ≤ r_v → ‖u‖ = 1 →
        ρ_sq.toEquiv (r_v • u) = (1 + c_sq * (r_v - 1)) • u) ∧
      (∀ v : Euc 2, ‖ρ_sq.toEquiv v‖ ≤ 1 ↔ ‖v‖ ≤ 1) ∧
      let Ψ_sq : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (euc4FstCLM z, ρ_sq.toEquiv (euc4SndCLM z))
      let M_sq : Euc4 → Euc4 := swAlphaBody07TorusDockAModel t_p ∘ Ψ_sq
      let Φ_sq : Euc4 → M := (S1.t k).torusMap j ∘ M_sq
      IsOpen U_box ∧
      (∀ z ∈ U_box, M_sq z ∈ (S1.t k).torusOpenDom j ∧ M_sq z ∈ torusThickOpenDom ∧
        ‖torusThickInvV (M_sq z)‖ = ‖ρ_sq.toEquiv (euc4SndCLM z)‖) ∧
      Set.InjOn ((S1.t k).torusMap j) (modelPuncturedTorus4D ∪ M_sq '' U_box) ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_sq U_box ∧
      (∀ z ∈ U_box, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_sq z) ∘ Φ_sq) z)) ∧
      Set.InjOn Φ_sq U_box ∧
      Disjoint (Φ_sq '' U_box) (v6StepDKbB Qv) ∧
      (∀ z ∈ U_box, Φ_sq z ∈ (S1.t k).torusMap j '' modelPuncturedTorus4D ↔ ‖euc4SndCLM z‖ ≤ 1) := by
  intro U_box
  have hpar : S1.isParTorus k j := by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]
  have hb := hClear.1 ⟨k, j, hpar⟩
  obtain ⟨_, _, hαeq, hρeq⟩ := S1.parTorus_eq_of_kind k j hk hpar
  have hα0 : 0 < α := hαeq ▸ hb.1
  have hα200 : α ≤ 1 / 200 := hαeq ▸ hb.2.1
  have hρ8 : ρ ≤ α / 8 := by rw [← hαeq, ← hρeq]; exact hb.2.2.1
  have hExt_kj := hExt k j
  simp only [hk] at hExt_kj
  obtain ⟨ε_ext, hεext0, hεext_eq⟩ := hExt_kj
  -- Step 1: Open injective neighborhood of compact `modelPuncturedTorus4D` for `(S1.t k).torusMap j`.
  obtain ⟨ε_inj, hεinj0, hεinj_sub, hεinj_inj⟩ :=
    r2b_injOn_open_nhds_of_compact ((S1.t k).htor_open j) s2b_isCompact_modelPuncturedTorus4D
      ((S1.t k).htor_dom j) ((S1.t k).htor_cd j) ((S1.t k).htor_bij j) ((S1.t k).htor_inj j)
  let W_tor : Set Euc4 := Metric.thickening ε_inj modelPuncturedTorus4D ∩ (S1.t k).torusOpenDom j
  have hWtor_open : IsOpen W_tor := Metric.isOpen_thickening.inter ((S1.t k).htor_open j)
  -- Step 2: Find `ε_dock > 0` so `swAlphaBody07TorusDockAModel t_p` maps `{|z 0| ≤ 1/4, |z 1| ≤ 3/4, ‖v‖ < 1 + ε_dock}` into `W_tor`.
  let K_base : Set Euc4 := {z : Euc4 | |z 0| ≤ 1 / 4 ∧ |z 1| ≤ 3 / 4 ∧ ‖euc4SndCLM z‖ ≤ 1}
  have hKbase_cl : IsClosed K_base :=
    (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
      ((isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const).inter
        (isClosed_le euc4SndCLM.continuous.norm continuous_const))
  have hKbase_cpt : IsCompact K_base := by
    refine (isCompact_closedBall (0 : Euc4) 2).of_isClosed_subset hKbase_cl fun z hz => ?_
    rw [mem_closedBall_zero_iff]
    have hsq : ‖z‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 + ‖euc4SndCLM z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [euc4SndCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]; ring
    have h0 : (z 0) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 0), hz.1]
    have h1 : (z 1) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 1), hz.2.1]
    have h2 : ‖euc4SndCLM z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (euc4SndCLM z), hz.2.2]
    nlinarith [norm_nonneg z]
  have hQ_gt : ∀ (θ : BoundaryS1) {s₂ : ℝ}, |s₂| ≤ 3 / 4 →
      (7 / 16 : ℝ) ^ 2 < ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 +
        ‖rotAngle2D s₂ torusAntiE0 - torusBaseE0‖ ^ 2 := fun θ s₂ hs₂ => by
    have hcos : (1 / 2 : ℝ) < Real.cos s₂ := by
      have h1 := Real.one_sub_sq_div_two_le_cos (x := s₂)
      have h2 : s₂ ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg s₂]
      linarith
    have hphi_sq : ‖rotAngle2D s₂ torusAntiE0 - torusBaseE0‖ ^ 2 ≥ (3 / 2 : ℝ) ^ 2 := by
      have h0 : (rotAngle2D s₂ torusAntiE0 - torusBaseE0) 0 = -Real.cos s₂ - 1 := by
        simp [rotAngle2D, torusAntiE0, torusBaseE0]
      have hsq := EuclideanSpace.norm_sq_eq (rotAngle2D s₂ torusAntiE0 - torusBaseE0)
      rw [Fin.sum_univ_two, h0] at hsq
      simp only [Real.norm_eq_abs, sq_abs] at hsq
      nlinarith [sq_nonneg ((rotAngle2D s₂ torusAntiE0 - torusBaseE0) 1)]
    nlinarith [sq_nonneg ‖(θ : Euc 2) - torusBaseE0‖]
  have hKbase_to_mod : ∀ z ∈ K_base, swAlphaBody07TorusDockAModel t_p z ∈ modelPuncturedTorus4D := by
    intro z hz
    let θ : BoundaryS1 := ⟨rotAngle2D (t_p + z 0) torusBaseE0, by
      rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusBaseE0]⟩
    let φ : BoundaryS1 := ⟨rotAngle2D (z 1) torusAntiE0, by
      rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusAntiE0]⟩
    let v : ClosedD2 := ⟨euc4SndCLM z, mem_closedBall_zero_iff.mpr hz.2.2⟩
    refine ⟨((θ, φ), v), ⟨?_, Set.mem_univ _⟩, rfl⟩
    have hQ := hQ_gt θ hz.2.1
    change (1 / 16 : ℝ) ≤ ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2
    linarith
  obtain ⟨hU₀_open, hM_cd, hM_dom, hM_bij, hM_inj⟩ := swAlphaBody07_torusDockAModel_regular t_p
  let U_pre : Set Euc4 :=
    {z : Euc4 | |z 0| < 1 / 2 ∧ |z 1| < 1 ∧ ‖euc4SndCLM z‖ < 3 / 2} ∩
      swAlphaBody07TorusDockAModel t_p ⁻¹' W_tor
  have hUpre_open : IsOpen U_pre :=
    hM_cd.continuousOn.isOpen_inter_preimage hU₀_open hWtor_open
  have hKbase_sub_Upre : K_base ⊆ U_pre := fun z hz =>
    ⟨⟨hz.1.trans_lt (by norm_num), hz.2.1.trans_lt (by norm_num), hz.2.2.trans_lt (by norm_num)⟩,
     ⟨Metric.self_subset_thickening hεinj0 _ (hKbase_to_mod z hz),
      (S1.t k).htor_dom j (hKbase_to_mod z hz)⟩⟩
  obtain ⟨δ_box, hδbox0, hδbox_sub⟩ :=
    hKbase_cpt.exists_thickening_subset_open hUpre_open hKbase_sub_Upre
  -- Step 3: Pick `c_sq` strictly smaller than `δ_box`, `ε_ext`, `1/16`.
  let c_sq : ℝ := min (min (δ_box / 2) (ε_ext / 2)) (1 / 16)
  have hcsq0 : 0 < c_sq := lt_min (lt_min (half_pos hδbox0) (half_pos hεext0)) (by norm_num)
  have hcsq16 : c_sq ≤ 1 / 16 := min_le_right _ _
  have hcsq_lt1 : c_sq < 1 := hcsq16.trans_lt (by norm_num)
  have hcsq_lt_δ : c_sq < δ_box :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδbox0)
  have hcsq_lt_ext : c_sq < ε_ext :=
    ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hεext0)
  obtain ⟨ρ_sq, hρ_norm, _, hρ_lin, hρ_le1, hρ_lt2⟩ := swAlphaBody07_radialSqueeze2D hcsq0 hcsq_lt1
  let Ψ_sq : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (euc4FstCLM z, ρ_sq.toEquiv (euc4SndCLM z))
  let M_sq : Euc4 → Euc4 := swAlphaBody07TorusDockAModel t_p ∘ Ψ_sq
  let Φ_sq : Euc4 → M := (S1.t k).torusMap j ∘ M_sq
  have hUbox_open : IsOpen U_box :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  have hΨ_cd : ContDiff ℝ ∞ Ψ_sq :=
    euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk (ρ_sq.contDiff_toFun.comp euc4SndCLM.contDiff))
  have hΨ_inv_cd : ContDiff ℝ ∞ (fun w : Euc4 => euc2ProdToEuc4 (euc4FstCLM w, ρ_sq.toEquiv.symm (euc4SndCLM w))) :=
    euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk (ρ_sq.contDiff_invFun.comp euc4SndCLM.contDiff))
  have hΨ_left : ∀ z : Euc4,
      euc2ProdToEuc4 (euc4FstCLM (Ψ_sq z), ρ_sq.toEquiv.symm (euc4SndCLM (Ψ_sq z))) = z := fun z => by
    have h1 : euc4FstCLM (Ψ_sq z) = euc4FstCLM z := by ext i; fin_cases i <;> rfl
    have h2 : euc4SndCLM (Ψ_sq z) = ρ_sq.toEquiv (euc4SndCLM z) := by ext i; fin_cases i <;> rfl
    rw [h1, h2, ρ_sq.toEquiv.symm_apply_apply]; exact euc2ProdToEuc4_euc4ToEuc2Prod z
  have hΨ_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ Ψ_sq z) := fun z => by
    have hcomp : fderiv ℝ (fun w : Euc4 => euc2ProdToEuc4 (euc4FstCLM w, ρ_sq.toEquiv.symm (euc4SndCLM w)))
        (Ψ_sq z) ∘L fderiv ℝ Ψ_sq z = ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp z (hΨ_inv_cd.differentiable (by simp) _) (hΨ_cd.differentiable (by simp) z)]
      have hEq : (fun w => euc2ProdToEuc4 (euc4FstCLM (Ψ_sq w), ρ_sq.toEquiv.symm (euc4SndCLM (Ψ_sq w)))) = id :=
        funext hΨ_left
      change fderiv ℝ (fun w => euc2ProdToEuc4 (euc4FstCLM (Ψ_sq w), ρ_sq.toEquiv.symm (euc4SndCLM (Ψ_sq w)))) z = _
      rw [hEq, fderiv_id]
    have hinj : Function.Injective (fderiv ℝ Ψ_sq z) :=
      Function.LeftInverse.injective fun v => by
        have := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v) hcomp; simpa using this
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  have hΨ_inj : Function.Injective Ψ_sq :=
    Function.LeftInverse.injective
      (g := fun w : Euc4 => euc2ProdToEuc4 (euc4FstCLM w, ρ_sq.toEquiv.symm (euc4SndCLM w)))
      hΨ_left
  -- For every `z ∈ U_box`, `Ψ_sq z ∈ Metric.thickening δ_box K_base ⊆ U_pre`!
  have hΨ_in_Upre : ∀ z ∈ U_box, Ψ_sq z ∈ U_pre := by
    intro z hz
    have h0 : Ψ_sq z 0 = z 0 := rfl
    have h1 : Ψ_sq z 1 = z 1 := rfl
    have hv : euc4SndCLM (Ψ_sq z) = ρ_sq.toEquiv (euc4SndCLM z) := by ext i; fin_cases i <;> rfl
    have hvn_lt : ‖euc4SndCLM (Ψ_sq z)‖ < 1 + c_sq := by rw [hv]; exact hρ_lt2 _ hz.2.2
    apply hδbox_sub
    rw [Metric.mem_thickening_iff]
    by_cases hle1 : ‖euc4SndCLM (Ψ_sq z)‖ ≤ 1
    · exact ⟨Ψ_sq z, ⟨by rw [h0]; exact hz.1.le, by rw [h1]; exact hz.2.1.le, hle1⟩, by simpa using hδbox0⟩
    · have hgt1 : 1 < ‖euc4SndCLM (Ψ_sq z)‖ := not_le.mp hle1
      have hpos : 0 < ‖euc4SndCLM (Ψ_sq z)‖ := by linarith
      let w0 : Euc 2 := ‖euc4SndCLM (Ψ_sq z)‖⁻¹ • euc4SndCLM (Ψ_sq z)
      have hw0_n : ‖w0‖ = 1 := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hpos.le, inv_mul_cancel₀ hpos.ne']
      let z_proj : Euc4 := euc2ProdToEuc4 (euc4FstCLM (Ψ_sq z), w0)
      have hzproj_K : z_proj ∈ K_base := by
        refine ⟨?_, ?_, ?_⟩
        · change |z 0| ≤ 1 / 4; exact hz.1.le
        · change |z 1| ≤ 3 / 4; exact hz.2.1.le
        · have hs : euc4SndCLM z_proj = w0 := by ext i; fin_cases i <;> rfl
          rw [hs, hw0_n]
      have hdist_eq : dist (Ψ_sq z) z_proj = ‖euc4SndCLM (Ψ_sq z)‖ - 1 := by
        rw [dist_eq_norm]
        have hdiff : Ψ_sq z - z_proj = euc2ProdToEuc4 (0, (1 - ‖euc4SndCLM (Ψ_sq z)‖⁻¹) • euc4SndCLM (Ψ_sq z)) := by
          ext i; fin_cases i <;>
            simp [z_proj, w0, euc2ProdToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod, sub_smul]
        rw [hdiff]
        have hn_euc : ∀ v : Euc 2, ‖euc2ProdToEuc4 (0, v)‖ = ‖v‖ := fun v => by
          have hsq : ‖euc2ProdToEuc4 (0, v)‖ ^ 2 = ‖v‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
            simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
          nlinarith [norm_nonneg (euc2ProdToEuc4 (0, v)), norm_nonneg v]
        rw [hn_euc, norm_smul, Real.norm_of_nonneg (by
          have : ‖euc4SndCLM (Ψ_sq z)‖⁻¹ < 1 := (inv_lt_one₀ hpos).mpr hgt1
          linarith), sub_mul, one_mul, inv_mul_cancel₀ hpos.ne']
      exact ⟨z_proj, hzproj_K, by rw [hdist_eq]; linarith⟩
  have hMsq_props : ∀ z ∈ U_box, M_sq z ∈ (S1.t k).torusOpenDom j ∧ M_sq z ∈ torusThickOpenDom ∧
      ‖torusThickInvV (M_sq z)‖ = ‖ρ_sq.toEquiv (euc4SndCLM z)‖ := by
    intro z hz
    have hpre := hΨ_in_Upre z hz
    have hv_eq : euc4SndCLM (Ψ_sq z) = ρ_sq.toEquiv (euc4SndCLM z) := by ext i; fin_cases i <;> rfl
    have hvn : ‖ρ_sq.toEquiv (euc4SndCLM z)‖ < 1 + c_sq := hρ_lt2 _ hz.2.2
    have hv0 : |euc4SndCLM (Ψ_sq z) 0| < 2 := by
      rw [hv_eq]
      exact ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (ρ_sq.toEquiv (euc4SndCLM z)) (0 : Fin 2)).trans_lt hvn).trans (by linarith)
    have hv1 : |euc4SndCLM (Ψ_sq z) 1| < 2 := by
      rw [hv_eq]
      exact ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (ρ_sq.toEquiv (euc4SndCLM z)) (1 : Fin 2)).trans_lt hvn).trans (by linarith)
    have hθn : ‖rotAngle2D (t_p + (Ψ_sq z) 0) torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
    have hφn : ‖rotAngle2D ((Ψ_sq z) 1) torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
    obtain ⟨_, _, hv_inv, hdom⟩ := torusThickInv_leftInverse_open hθn hφn hv0 hv1
    exact ⟨hpre.2.2, hdom, by
      dsimp only [M_sq, Function.comp_apply, swAlphaBody07TorusDockAModel]
      rw [hv_inv, hv_eq]⟩
  have hUnion_sub_thick : modelPuncturedTorus4D ∪ M_sq '' U_box ⊆ Metric.thickening ε_inj modelPuncturedTorus4D := by
    rintro w (hw | ⟨z, hz, rfl⟩)
    · exact Metric.self_subset_thickening hεinj0 _ hw
    · exact (hΨ_in_Upre z hz).2.1
  have hInj_union : Set.InjOn ((S1.t k).torusMap j) (modelPuncturedTorus4D ∪ M_sq '' U_box) :=
    hεinj_inj.mono hUnion_sub_thick
  have hMsq_cd : ContDiffOn ℝ ∞ M_sq U_box :=
    hM_cd.comp hΨ_cd.contDiffOn fun z hz => (hΨ_in_Upre z hz).1
  have hMsq_bij : ∀ z ∈ U_box, Function.Bijective (fderiv ℝ M_sq z) := fun z hz => by
    change Function.Bijective (fderiv ℝ (swAlphaBody07TorusDockAModel t_p ∘ Ψ_sq) z)
    rw [fderiv_comp z ((hM_cd.contDiffAt (hU₀_open.mem_nhds (hΨ_in_Upre z hz).1)).differentiableAt (by simp))
      (hΨ_cd.differentiable (by simp) z)]
    exact (hM_bij (Ψ_sq z) (hΨ_in_Upre z hz).1).comp (hΨ_bij z)
  have hMsq_inj : Set.InjOn M_sq U_box := fun z₁ hz₁ z₂ hz₂ hEq =>
    hΨ_inj (hM_inj (hΨ_in_Upre z₁ hz₁).1 (hΨ_in_Upre z₂ hz₂).1 hEq)
  have hΦ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_sq U_box :=
    ((S1.t k).htor_cd j).comp hMsq_cd.contMDiffOn fun z hz => (hMsq_props z hz).1
  have hΦ_bij : ∀ z ∈ U_box, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_sq z) ∘ Φ_sq) z) := by
    intro z hz
    let ch := chartAt Euc4 (Φ_sq z)
    have hD1 : DifferentiableAt ℝ (ch ∘ (S1.t k).torusMap j) (M_sq z) :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (ch.open_source.mem_nhds (mem_chart_source Euc4 _))).comp (M_sq z)
          (((S1.t k).htor_cd j).contMDiffAt (((S1.t k).htor_open j).mem_nhds (hMsq_props z hz).1)))).differentiableAt
        (by simp)
    have hD2 : DifferentiableAt ℝ M_sq z :=
      (hMsq_cd.contDiffAt (hUbox_open.mem_nhds hz)).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ ((ch ∘ (S1.t k).torusMap j) ∘ M_sq) z)
    rw [fderiv_comp z hD1 hD2]
    exact ((S1.t k).htor_bij j (M_sq z) (hMsq_props z hz).1).comp (hMsq_bij z hz)
  have hΦ_inj : Set.InjOn Φ_sq U_box := fun z₁ hz₁ z₂ hz₂ hEq =>
    hMsq_inj hz₁ hz₂ (hInj_union (Or.inr ⟨z₁, hz₁, rfl⟩) (Or.inr ⟨z₂, hz₂, rfl⟩) hEq)
  have hDisj_v6 : Disjoint (Φ_sq '' U_box) (v6StepDKbB Qv) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hmem
    let θ : BoundaryS1 := ⟨rotAngle2D (t_p + z 0) torusBaseE0, by
      rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusBaseE0]⟩
    let φ : BoundaryS1 := ⟨rotAngle2D (z 1) torusAntiE0, by
      rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusAntiE0]⟩
    let v : Euc 2 := ρ_sq.toEquiv (euc4SndCLM z)
    have hv_lt : ‖v‖ < 1 + ε_ext := (hρ_lt2 _ hz.2.2).trans (by linarith)
    have hv_eq : M_sq z = torusThickMap θ.1 φ.1 v := by
      change torusThickMap (rotAngle2D (t_p + (Ψ_sq z) 0) torusBaseE0)
        (rotAngle2D ((Ψ_sq z) 1) torusAntiE0) (euc4SndCLM (Ψ_sq z)) = _
      have h0 : (Ψ_sq z) 0 = z 0 := rfl
      have h1 : (Ψ_sq z) 1 = z 1 := rfl
      have h2 : euc4SndCLM (Ψ_sq z) = v := by ext i; fin_cases i <;> rfl
      rw [h0, h1, h2]
    have hEq_lift := (hεext_eq θ φ v (hQ_gt θ hz.2.1.le) hv_lt).2
    change (S1.t k).torusMap j (M_sq z) ∈ v6StepDKbB Qv at hmem
    rw [hv_eq, hEq_lift] at hmem
    have hv0 : |v 0| < 5 / 4 :=
      ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans_lt (hρ_lt2 _ hz.2.2)).trans (by linarith)
    have hv1 : |v 1| < 5 / 4 :=
      ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans_lt (hρ_lt2 _ hz.2.2)).trans (by linarith)
    exact r2b_parTorus_neg_quad_disj_v6KbB Qv hLift hCorner_pw l sgn hα0 hα200 hρ hρ8
      (by linarith [(abs_lt.mp hz.1).1]) (by linarith [(abs_lt.mp hz.1).2]) φ hv0 hv1 hmem
  have hMod_iff : ∀ z ∈ U_box, Φ_sq z ∈ (S1.t k).torusMap j '' modelPuncturedTorus4D ↔ ‖euc4SndCLM z‖ ≤ 1 := by
    intro z hz
    constructor
    · rintro ⟨w, hw, hEq⟩
      have hzw : M_sq z = w := hInj_union (Or.inr ⟨z, hz, rfl⟩) (Or.inl hw) hEq.symm
      rcases hw with ⟨⟨⟨θ, φ⟩, v⟩, ⟨_, _⟩, rfl⟩
      have hv0 : |v.1 0| < 2 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 0).trans_lt ((mem_closedBall_zero_iff.mp v.2).trans_lt (by norm_num))
      have hv1 : |v.1 1| < 2 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 1).trans_lt ((mem_closedBall_zero_iff.mp v.2).trans_lt (by norm_num))
      obtain ⟨_, _, hv_inv, _⟩ := torusThickInv_leftInverse_open
        (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2) hv0 hv1
      have hnorm_eq := (hMsq_props z hz).2.2
      rw [hzw, hv_inv] at hnorm_eq
      exact (hρ_le1 _).mp (hnorm_eq ▸ mem_closedBall_zero_iff.mp v.2)
    · intro hle1
      refine ⟨M_sq z, ?_, rfl⟩
      have hK : Ψ_sq z ∈ K_base := by
        refine ⟨?_, ?_, ?_⟩
        · change |z 0| ≤ 1 / 4; exact hz.1.le
        · change |z 1| ≤ 3 / 4; exact hz.2.1.le
        · have hv : euc4SndCLM (Ψ_sq z) = ρ_sq.toEquiv (euc4SndCLM z) := by ext i; fin_cases i <;> rfl
          rw [hv]; exact (hρ_le1 _).mpr hle1
      exact hKbase_to_mod (Ψ_sq z) hK
  exact ⟨c_sq, ρ_sq, hcsq0, hcsq16, hρ_lin, hρ_le1, hUbox_open, hMsq_props, hInj_union,
    hΦ_cd, hΦ_bij, hΦ_inj, hDisj_v6, hMod_iff⟩

/-- **Actual Stage-1 A-Partner 4D 2-Hit Finger-Push Diffeomorphism + Two Full-Framed `#235` Exit Rims**:
Lifts compiled `SwBBPush_01.swBBPush_model2HitFingerDiffeo4D` and BOTH
`SwBBPush_01.swBBPush_quarterBend_regularAnnulus` through `swAlphaBody07_torusDockA_chart_and_v6KbB_clear`
onto any actual Stage-1 `.parallelTorus` A-partner `(k, j)` (`isB = false`), delivering:
1. A global compactly-supported `SmoothDiffeo4D M` (`Φ_pushA`) fixing everything outside the
   `v6StepDKbB Qv`-free docking box, pushing the front sheet cleanly over `(S1.t k).torusMap j ''
   modelPuncturedTorus4D` with strictly `‖v‖ > 1` (hence avoiding BOTH `modelPuncturedTorus4D` AND
   own `range (basisA j).map` — 100% `open_disj_bdy`-safe even for A self-hits `x = y`!) everywhere
   outside the two excised flat flank discs at `s₂ = ±1/2`;
2. TWO mutually-disjoint full-framed `Cdx25B2RegularAnnulus M` (`A_plus, A_minus`) connecting those
   two excised flat meridian rims directly onto `ChildALead_10`'s literal `#235` exit rims
   (`isB = false`), 100% disjoint from `(S1.t k).torusMap j '' modelPuncturedTorus4D` AND from
   literal full-width `v6StepDKbB Qv`! -/
theorem swAlphaBody07_parA_actual_twoHitFinger_and_exitRims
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
    {t_p : ℝ} (htp_lo : -(Real.pi / 2) + 1 / 4 ≤ t_p) (htp_hi : t_p ≤ -(1 / 4)) :
    let θ_p : BoundaryS1 := ⟨rotAngle2D t_p torusBaseE0, by
      rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusBaseE0]⟩
    ∃ (c_sq R_v' δ_r' : ℝ) (Φ_sq : Euc4 → M) (Φ_pushA : SmoothDiffeo4D M)
      (A_plus A_minus : Cdx25B2RegularAnnulus M),
      0 < c_sq ∧ c_sq ≤ 1 / 16 ∧
      1 < R_v' ∧ R_v' < 9 / 8 ∧ 0 < δ_r' ∧ δ_r' ≤ (R_v' - 1) / 4 ∧
      let U_box : Set Euc4 := {z : Euc4 | |z 0| < 1 / 4 ∧ |z 1| < 3 / 4 ∧ ‖euc4SndCLM z‖ < 2}
      let B_supp : Set Euc4 := {z : Euc4 | |z 0| < 1 / 8 ∧ |z 1| < 5 / 8 ∧ |z 2| < 73 / 64 ∧ |z 3| < 9 / 8}
      Disjoint (Φ_sq '' U_box) (v6StepDKbB Qv) ∧
      (∀ x : M, x ∉ Φ_sq '' B_supp → Φ_pushA x = x) ∧
      MapsTo Φ_pushA (Φ_sq '' B_supp) (Φ_sq '' B_supp) ∧
      (∀ s₂ v₂ : ℝ, |s₂| ≤ 3 / 8 → |v₂| ≤ 1 / 16 →
        Φ_pushA (Φ_sq (WithLp.toLp 2 ![0, s₂, 9 / 8, v₂])) =
          Φ_sq (WithLp.toLp 2 ![0, s₂, -(9 / 8), v₂])) ∧
      (∀ s₂ v₂ : ℝ, |s₂| < 3 / 4 → |v₂| ≤ 1 / 16 →
        ((17 / 16 : ℝ) / (8 * (9 / 8)) < |s₂ - 1 / 2| ∨
          (17 / 16 : ℝ) ^ 2 < (8 * (9 / 8) * (s₂ - 1 / 2)) ^ 2 + ((1 / 8 / (2 * (35 / 32)))⁻¹ * v₂) ^ 2) →
        ((17 / 16 : ℝ) / (8 * (9 / 8)) < |s₂ + 1 / 2| ∨
          (17 / 16 : ℝ) ^ 2 < (8 * (9 / 8) * (s₂ + 1 / 2)) ^ 2 + ((1 / 8 / (2 * (35 / 32)))⁻¹ * v₂) ^ 2) →
        Φ_pushA (Φ_sq (WithLp.toLp 2 ![0, s₂, 9 / 8, v₂])) ∉
          (S1.t k).torusMap j '' modelPuncturedTorus4D ∧
        Φ_pushA (Φ_sq (WithLp.toLp 2 ![0, s₂, 9 / 8, v₂])) ∉ v6StepDKbB Qv) ∧
      Disjoint (A_plus.F '' cdx25B_annulus) (A_minus.F '' cdx25B_annulus) ∧
      Disjoint (A_plus.F '' cdx25B_annulus ∪ A_minus.F '' cdx25B_annulus)
        ((S1.t k).torusMap j '' modelPuncturedTorus4D) ∧
      Disjoint (A_plus.F '' cdx25B_annulus ∪ A_minus.F '' cdx25B_annulus) (v6StepDKbB Qv) ∧
      (∀ q : attachingRegion,
        A_plus.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          (S1.t k).torusMap j (torusThickMap
            (rotAngle2D ((1 / 32 : ℝ) * (q.1.2 : Euc 2) 0) θ_p.1)
            (rotAngle2D (1 / 2 + 1 / 64) torusAntiE0)
            ((R_v' + δ_r' * (q.1.2 : Euc 2) 1) • q.1.1.1))) ∧
      (∀ q : attachingRegion,
        A_minus.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          (S1.t k).torusMap j (torusThickMap
            (rotAngle2D ((1 / 32 : ℝ) * (q.1.2 : Euc 2) 0) θ_p.1)
            (rotAngle2D (-(1 / 2) - 1 / 64) torusAntiE0)
            ((R_v' + δ_r' * (q.1.2 : Euc 2) 1) • q.1.1.1))) := by
  intro θ_p
  obtain ⟨c_sq, ρ_sq, hcsq0, hcsq16, hρ_lin, hρ_le1, hUbox_open, hMsq_props, hInj_union,
      hΦ_cd, hΦ_bij, hΦ_inj, hDisj_v6, hMod_iff⟩ :=
    swAlphaBody07_torusDockA_chart_and_v6KbB_clear Qv hLift hCorner_pw S1 k j l sgn hk
      hClear hExt htp_lo htp_hi
  let U_box : Set Euc4 := {z : Euc4 | |z 0| < 1 / 4 ∧ |z 1| < 3 / 4 ∧ ‖euc4SndCLM z‖ < 2}
  let Ψ_sq : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (euc4FstCLM z, ρ_sq.toEquiv (euc4SndCLM z))
  let M_sq : Euc4 → Euc4 := swAlphaBody07TorusDockAModel t_p ∘ Ψ_sq
  let Φ_sq : Euc4 → M := (S1.t k).torusMap j ∘ M_sq
  -- Step 1: Instantiate `SwBBPush_01.swBBPush_model2HitFingerDiffeo4D` and lift to `SmoothDiffeo4D M`.
  obtain ⟨Φ_euc, hΦe_cd, hΦe_symm_cd, hΦe_fix, hΦe_mid, _, _, hΦe_out⟩ :=
    swBBPush_model2HitFingerDiffeo4D
      (R := 9 / 8) (R₁ := 17 / 16) (δ_v := 1 / 64) (ρ₁ := 1 / 16)
      (r_a := 1 / 8) (r₀ := 1 / 2) (R_b := 35 / 32) (R_c := 9 / 8)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let B_supp : Set Euc4 := {z : Euc4 | |z 0| < 1 / 8 ∧ |z 1| < 5 / 8 ∧ |z 2| < 73 / 64 ∧ |z 3| < 9 / 8}
  let K_supp : Set Euc4 := {z : Euc4 | |z 0| ≤ 1 / 8 ∧ |z 1| ≤ 5 / 8 ∧ |z 2| ≤ 73 / 64 ∧ |z 3| ≤ 9 / 8}
  have hBsupp_open : IsOpen B_supp :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const).inter
        ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous.abs continuous_const).inter
          (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.abs continuous_const)))
  have hKsupp_cl : IsClosed K_supp :=
    (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
      ((isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const).inter
        ((isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous.abs continuous_const).inter
          (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.abs continuous_const)))
  have hKsupp_sub_U : K_supp ⊆ U_box := fun z hz => by
    refine ⟨hz.1.trans_lt (by norm_num), hz.2.1.trans_lt (by norm_num), ?_⟩
    have hsq : ‖euc4SndCLM z‖ ^ 2 = (z 2) ^ 2 + (z 3) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [euc4SndCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]
    have h2 : (z 2) ^ 2 ≤ (73 / 64 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 2), hz.2.2.1]
    have h3 : (z 3) ^ 2 ≤ (9 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 3), hz.2.2.2]
    nlinarith [norm_nonneg (euc4SndCLM z)]
  have hKsupp_cpt : IsCompact K_supp := by
    refine (isCompact_closedBall (0 : Euc4) 3).of_isClosed_subset hKsupp_cl fun z hz => ?_
    rw [mem_closedBall_zero_iff]
    have hsq : ‖z‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 + (z 2) ^ 2 + (z 3) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [Real.norm_eq_abs, sq_abs]
    have h0 : (z 0) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 0), hz.1]
    have h1 : (z 1) ^ 2 ≤ (5 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 1), hz.2.1]
    have h2 : (z 2) ^ 2 ≤ (73 / 64 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 2), hz.2.2.1]
    have h3 : (z 3) ^ 2 ≤ (9 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 3), hz.2.2.2]
    nlinarith [norm_nonneg z]
  have hBK : B_supp ⊆ K_supp := fun _ hz => ⟨hz.1.le, hz.2.1.le, hz.2.2.1.le, hz.2.2.2.le⟩
  let g_euc : SmoothEucDiffeo 4 := ⟨Φ_euc.toEquiv, hΦe_cd, hΦe_symm_cd⟩
  have hg_fix : ∀ z : Euc4, z ∉ B_supp → g_euc.toEquiv z = z := fun z hz => by
    apply (hΦe_fix z _).1
    by_contra hnot
    push Not at hnot
    exact hz ⟨by linarith [hnot.1], hnot.2.1, by linarith [hnot.2.2.1], hnot.2.2.2⟩
  obtain ⟨Φ_pushA, hPush_on_K, hPush_fix, hPush_maps⟩ :=
    exists_smoothDiffeo4D_of_compact_supported hUbox_open hBsupp_open hKsupp_cpt hBK hKsupp_sub_U
      hΦ_cd hΦ_bij hΦ_inj g_euc hg_fix
  have hPush_on_U : ∀ z ∈ U_box, Φ_pushA (Φ_sq z) = Φ_sq (Φ_euc z) := by
    intro z hz
    by_cases hzB : z ∈ B_supp
    · exact hPush_on_K z (hBK hzB)
    · have hnotImg : Φ_sq z ∉ Φ_sq '' B_supp := by
        rintro ⟨w, hwB, hEq⟩
        exact hzB ((hΦ_inj (hKsupp_sub_U (hBK hwB)) hz hEq) ▸ hwB)
      have hfix : Φ_euc z = z := hg_fix z hzB
      rw [hPush_fix _ hnotImg, hfix]
  -- Step 2: Lift BOTH `swBBPush_quarterBend_regularAnnulus` (`±1/2`) through `Φ_sq` into `Cdx25B2RegularAnnulus M`.
  let R_v' : ℝ := 1 + c_sq * (67 / 64 - 1)
  let δ_r' : ℝ := c_sq * (1 / 256)
  have hRv'_lo : 1 < R_v' := by dsimp only [R_v']; nlinarith
  have hRv'_hi : R_v' < 9 / 8 := by dsimp only [R_v']; nlinarith
  have hδr'_pos : 0 < δ_r' := by dsimp only [δ_r']; positivity
  have hδr'_le : δ_r' ≤ (R_v' - 1) / 4 := by dsimp only [R_v', δ_r']; nlinarith
  obtain ⟨Ap_euc, _, _, hAp_out, hAp_bds⟩ :=
    swBBPush_quarterBend_regularAnnulus (R_v := 67 / 64) (a := 1 / 64) (q₁ := 1 / 32) (δ_r := 1 / 256)
      (1 / 2) true (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨Am_euc, _, _, hAm_out, hAm_bds⟩ :=
    swBBPush_quarterBend_regularAnnulus (R_v := 67 / 64) (a := 1 / 64) (q₁ := 1 / 32) (δ_r := 1 / 256)
      (-(1 / 2)) false (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have liftQuarter : ∀ (A_e : Cdx25B2RegularAnnulus Euc4),
      (∀ z ∈ cdx25B_annulus, A_e.F z ∈ U_box ∧ 1 < ‖euc4SndCLM (A_e.F z)‖) →
      ∃ A_M : Cdx25B2RegularAnnulus M,
        (∀ z ∈ cdx25B_annulus, A_M.F z = Φ_sq (A_e.F z)) ∧
        A_M.F '' cdx25B_annulus = Φ_sq '' (A_e.F '' cdx25B_annulus) ∧
        A_M.F '' cdx25B_annulus ⊆ Φ_sq '' U_box ∧
        Disjoint (A_M.F '' cdx25B_annulus) ((S1.t k).torusMap j '' modelPuncturedTorus4D) := by
    intro A_e hAe
    have hAe_cd : ContDiffOn ℝ ∞ A_e.F A_e.U := contMDiffOn_iff_contDiffOn.mp A_e.hcd
    have hAe_bij : ∀ z ∈ A_e.U, Function.Bijective (fderiv ℝ A_e.F z) := fun z hz => by
      simpa [chartAt_self_eq] using A_e.hbij z hz
    obtain ⟨hW_open, hComp_cd, hComp_bij⟩ :=
      cdx25B2_precomp_regular A_e.hU hUbox_open hΦ_cd hΦ_bij hAe_cd hAe_bij
    let A_M : Cdx25B2RegularAnnulus M :=
      { U := A_e.U ∩ A_e.F ⁻¹' U_box
        F := Φ_sq ∘ A_e.F
        hU := hW_open
        hSub := fun z hz => ⟨A_e.hSub hz, (hAe z hz).1⟩
        hcd := hComp_cd
        hbij := hComp_bij
        hinj := fun z₁ hz₁ z₂ hz₂ hEq =>
          A_e.hinj hz₁ hz₂ (hΦ_inj (hAe z₁ hz₁).1 (hAe z₂ hz₂).1 hEq) }
    refine ⟨A_M, fun _ _ => rfl, Set.image_comp Φ_sq A_e.F cdx25B_annulus, ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩; exact ⟨A_e.F z, (hAe z hz).1, rfl⟩
    · rw [Set.disjoint_left]
      rintro _ ⟨z, hz, rfl⟩ hmod
      have hle := (hMod_iff (A_e.F z) (hAe z hz).1).mp hmod
      linarith [(hAe z hz).2]
  have hAp_in : ∀ z ∈ cdx25B_annulus, Ap_euc.F z ∈ U_box ∧ 1 < ‖euc4SndCLM (Ap_euc.F z)‖ := by
    intro z hz
    obtain ⟨h0, h1, hlo, hhi⟩ := hAp_bds z hz
    have hs1 : |Ap_euc.F z 1| < 3 / 4 := by
      have := abs_add_le (Ap_euc.F z 1 - 1 / 2) (1 / 2)
      rw [sub_add_cancel] at this; norm_num at this; linarith
    exact ⟨⟨by linarith, hs1, by linarith⟩, by linarith⟩
  have hAm_in : ∀ z ∈ cdx25B_annulus, Am_euc.F z ∈ U_box ∧ 1 < ‖euc4SndCLM (Am_euc.F z)‖ := by
    intro z hz
    obtain ⟨h0, h1, hlo, hhi⟩ := hAm_bds z hz
    have hs1 : |Am_euc.F z 1| < 3 / 4 := by
      have htri := abs_sub_abs_le_abs_sub (Am_euc.F z 1) (-(1 / 2))
      rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at htri
      linarith
    exact ⟨⟨by linarith, hs1, by linarith⟩, by linarith⟩
  obtain ⟨A_plus, hApM_eq, _, hApM_subU, hApM_disjT⟩ := liftQuarter Ap_euc hAp_in
  obtain ⟨A_minus, hAmM_eq, _, hAmM_subU, hAmM_disjT⟩ := liftQuarter Am_euc hAm_in
  have hAp_Am_disj : Disjoint (A_plus.F '' cdx25B_annulus) (A_minus.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
    rw [hApM_eq z₁ hz₁, hAmM_eq z₂ hz₂] at hEq
    have hF_eq : Ap_euc.F z₁ = Am_euc.F z₂ :=
      hΦ_inj (hAp_in z₁ hz₁).1 (hAm_in z₂ hz₂).1 hEq.symm
    have h1 := (hAp_bds z₁ hz₁).2.1
    have h2 := (hAm_bds z₂ hz₂).2.1
    have hc := congrArg (fun z : Euc4 => z 1) hF_eq
    linarith [(abs_le.mp h1).1, (abs_le.mp h2).2]
  have hOut_mem : ∀ q : attachingRegion, euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1) ∈ cdx25B_annulus :=
    fun q => by
      refine ⟨?_, ?_, ?_⟩
      · rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by norm_num),
          mem_sphere_zero_iff_norm.mp q.2]; norm_num
      · rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by norm_num),
          mem_sphere_zero_iff_norm.mp q.2]; norm_num
      · rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_closedBall_zero_iff.mp q.1.2.2
  have hΦsq_eval : ∀ (s₁ s₂ r_v : ℝ) (u : Euc 2), 3 / 4 ≤ r_v → ‖u‖ = 1 →
      Φ_sq (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u)) =
        (S1.t k).torusMap j (torusThickMap (rotAngle2D s₁ θ_p.1) (rotAngle2D s₂ torusAntiE0)
          ((1 + c_sq * (r_v - 1)) • u)) := fun s₁ s₂ r_v u hr hu => by
    change (S1.t k).torusMap j (torusThickMap _ _ _) = _
    congr 1
    have hfst : euc4FstCLM (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u)) = WithLp.toLp 2 ![s₁, s₂] := by
      ext i; fin_cases i <;> rfl
    have hsnd : euc4SndCLM (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u)) = r_v • u := by
      ext i; fin_cases i <;> rfl
    have hrot : rotAngle2D (t_p + s₁) torusBaseE0 = rotAngle2D s₁ θ_p.1 := by
      rw [add_comm]; exact (swAlphaBody07_rotAngle2D_add s₁ t_p torusBaseE0).symm
    have h0 : (Ψ_sq (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u))) 0 = s₁ := rfl
    have h1 : (Ψ_sq (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u))) 1 = s₂ := rfl
    have h2 : euc4SndCLM (Ψ_sq (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u))) =
        (1 + c_sq * (r_v - 1)) • u := by
      have : euc4SndCLM (Ψ_sq (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u))) =
          ρ_sq.toEquiv (r_v • u) := by
        dsimp only [Ψ_sq]; rw [hsnd]; ext i; fin_cases i <;> rfl
      rw [this, hρ_lin r_v u hr hu]
    rw [h0, h1, h2, hrot]
  refine ⟨c_sq, R_v', δ_r', Φ_sq, Φ_pushA, A_plus, A_minus,
    hcsq0, hcsq16, hRv'_lo, hRv'_hi, hδr'_pos, hδr'_le,
    hDisj_v6, hPush_fix, hPush_maps, ?_, ?_, hAp_Am_disj,
    hApM_disjT.union_left hAmM_disjT,
    (hDisj_v6.mono_left hApM_subU).union_left (hDisj_v6.mono_left hAmM_subU), ?_, ?_⟩
  · intro s₂ v₂ hs₂ hv₂
    have hzK : (WithLp.toLp 2 ![(0 : ℝ), s₂, 9 / 8, v₂] : Euc4) ∈ K_supp := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp
      · simpa using hs₂.trans (by norm_num)
      · simp; norm_num
      · simpa using hv₂.trans (by norm_num)
    rw [hPush_on_K _ hzK]
    exact congrArg Φ_sq (hΦe_mid s₂ v₂ hs₂ (by linarith))
  · intro s₂ v₂ hs₂ hv₂ hfl1 hfl2
    let z0 : Euc4 := WithLp.toLp 2 ![(0 : ℝ), s₂, 9 / 8, v₂]
    have hz0_U : z0 ∈ U_box := by
      refine ⟨by simp [z0], by simpa [z0] using hs₂, ?_⟩
      have hsq : ‖euc4SndCLM z0‖ ^ 2 = (9 / 8 : ℝ) ^ 2 + v₂ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [z0, euc4SndCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]
      have hv2_sq : v₂ ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg v₂]
      nlinarith [norm_nonneg (euc4SndCLM z0)]
    have hlam : ((1 / 8 : ℝ) / (2 * (35 / 32))) * (35 / 32) = 1 / 16 := by norm_num
    have hgt_R1 := hΦe_out s₂ v₂ (by linarith) hfl1 hfl2
    have hImg_U : Φ_euc z0 ∈ U_box := by
      by_cases hzB : z0 ∈ B_supp
      · have hmemB : Φ_euc z0 ∈ B_supp := by
          by_contra hnot
          have h1 := (hΦe_fix (Φ_euc z0) (by
            by_contra hlt; push Not at hlt
            exact hnot ⟨by linarith [hlt.1], hlt.2.1, by linarith [hlt.2.2.1], hlt.2.2.2⟩)).2
          rw [Φ_euc.symm_apply_apply] at h1
          exact hnot (h1 ▸ hzB)
        exact hKsupp_sub_U (hBK hmemB)
      · rw [show Φ_euc z0 = z0 from hg_fix z0 hzB]; exact hz0_U
    rw [hPush_on_U z0 hz0_U]
    refine ⟨fun hmod => ?_, Set.disjoint_left.mp hDisj_v6 ⟨Φ_euc z0, hImg_U, rfl⟩⟩
    have hle1 := (hMod_iff (Φ_euc z0) hImg_U).mp hmod
    have hsq : ‖euc4SndCLM (Φ_euc z0)‖ ^ 2 = (Φ_euc z0 2) ^ 2 + (Φ_euc z0 3) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [euc4SndCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg (euc4SndCLM (Φ_euc z0))]
  · intro q
    rw [hApM_eq _ (hOut_mem q), hAp_out q]
    have hq1 : |(q.1.2 : Euc 2) 1| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 1).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hrv_ge : (3 / 4 : ℝ) ≤ 67 / 64 + 1 / 256 * (q.1.2 : Euc 2) 1 := by linarith [(abs_le.mp hq1).1]
    have h1 := hΦsq_eval ((1 / 32 : ℝ) * (q.1.2 : Euc 2) 0) (1 / 2 + 1 / 64)
      (67 / 64 + 1 / 256 * (q.1.2 : Euc 2) 1) q.1.1.1 hrv_ge (mem_sphere_zero_iff_norm.mp q.2)
    have hsc : 1 + c_sq * (67 / 64 + 1 / 256 * (q.1.2 : Euc 2) 1 - 1) =
        R_v' + δ_r' * (q.1.2 : Euc 2) 1 := by dsimp only [R_v', δ_r']; ring
    rw [show (if true = true then (1 : ℝ) else -1) = 1 from rfl, one_mul]
    rw [hsc] at h1; exact h1
  · intro q
    rw [hAmM_eq _ (hOut_mem q), hAm_out q]
    have hq1 : |(q.1.2 : Euc 2) 1| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 1).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hrv_ge : (3 / 4 : ℝ) ≤ 67 / 64 + 1 / 256 * (q.1.2 : Euc 2) 1 := by linarith [(abs_le.mp hq1).1]
    have h1 := hΦsq_eval ((1 / 32 : ℝ) * (q.1.2 : Euc 2) 0) (-(1 / 2) - 1 / 64)
      (67 / 64 + 1 / 256 * (q.1.2 : Euc 2) 1) q.1.1.1 hrv_ge (mem_sphere_zero_iff_norm.mp q.2)
    have hs_eq : -(1 / 2 : ℝ) + (-1 : ℝ) * (1 / 64 : ℝ) = -(1 / 2 : ℝ) - 1 / 64 := by norm_num
    have hsc : 1 + c_sq * (67 / 64 + 1 / 256 * (q.1.2 : Euc 2) 1 - 1) =
        R_v' + δ_r' * (q.1.2 : Euc 2) 1 := by dsimp only [R_v', δ_r']; ring
    rw [show (if false then (1 : ℝ) else -1) = -1 from rfl, hs_eq]
    rw [hsc] at h1; exact h1

end APartnerTorusDockAndPush

/-! ## Section 3: Unified 3-Radius Mixed A+B Source-Local Assembly → `SwAlphaBody_03` / `Sub24_07C/07D` → `hP1A_v3` -/

section MixedABSourceLocalAssembly

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- **Unified 3-Radius (`0 < r_p < a < d`) Self-Hit-Safe Pre-Compressed Mixed A+B Source-Local Cap Assembly**:
Handles BOTH A-partner (`isB i = false`, 100% `v6StepDKbB Qv`-clear across the entire patch ball!)
and B-partner (`isB i = true`, 3-radius `0 < r_p i < a i < d i` with `GPT-V3B-38` fiber-image
matching `∀ v, ∃ n : ClosedD2` and `GPT-V3B-39` half-offset compatibility!) crossings simultaneously
on ONE source cap `C : SmoothCap4D b` inside ANY `ball 0 R₀` (`0 < R₀ < 1`), pre-compressing into
`ball 0 (3/8) ⊂ ball 0 (1/2)` and patching source-locally via `CdxAstraV3B_02P`! -/
theorem swAlphaBody07_mixedAB_sourceLocal_threeRadius_cap
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs} (C : SmoothCap4D b)
    {R₀ : ℝ} (hR₀0 : 0 < R₀) (hR₀1 : R₀ < 1)
    {m : ℕ} (isB : Fin m → Bool) (c : Fin m → Euc 2) (r_p a d : Fin m → ℝ)
    (hrp : ∀ i, 0 < r_p i) (hrpa : ∀ i, r_p i < a i) (had : ∀ i, a i < d i)
    (hInR₀ : ∀ i, ‖c i‖ + d i ≤ R₀)
    (hSep : Pairwise fun i j => Disjoint (ball (c i) (d i)) (ball (c j) (d j)))
    (Φ : Fin m → SmoothDiffeo4D M)
    (hAnn : ∀ i (z : Euc4), a i < ‖(euc4ToEuc2Prod z).1 - c i‖ →
      ‖(euc4ToEuc2Prod z).1 - c i‖ < d i → Φ i (C.disc.extMap z) = C.disc.extMap z)
    (hAvoid : ∀ i, Disjoint ((Φ i) '' (C.disc.framing '' {p : StandardHandle |
      (p.1 : Euc 2) ∈ ball (c i) (d i)})) (K_obs ∪ Set.range b.map))
    (l_of : Fin m → Qv.Q.S.κ) (θ_of θ₀_of e_of : Fin m → ℝ)
    (hθ_of : ∀ i, isB i = true → |θ_of i| ≤ 3 / 4)
    (he_of : ∀ i, isB i = true → |e_of i| ≤ 1 / 4)
    (ru_of w_of : Fin m → Euc 2 → ℝ)
    (hru_pos : ∀ i, isB i = true → ∀ u ∈ closedBall (c i) (r_p i), 0 < ru_of i u)
    (hru_le : ∀ i, isB i = true → ∀ u ∈ closedBall (c i) (r_p i), ru_of i u ≤ 3 / 2)
    (hw_le : ∀ i, isB i = true → ∀ u ∈ closedBall (c i) (r_p i), |w_of i u| ≤ 2)
    (hA_clear : ∀ i, isB i = false → ∀ u ∈ ball (c i) (d i), ∀ v : ClosedD2,
      Φ i (C.disc.extMap (euc2ProdToEuc4 (u, v.1))) ∉ v6StepDKbB Qv)
    (hB_fiberImage : ∀ i, isB i = true → ∀ u ∈ closedBall (c i) (r_p i), ∀ v : ClosedD2,
      ∃ n : ClosedD2,
        Φ i (C.disc.extMap (euc2ProdToEuc4 (u, v.1))) =
          swCaseAAltRealWallChart Qv (l_of i) (θ_of i) (θ₀_of i) (e_of i)
            (WithLp.toLp 2 ![ru_of i u, w_of i u, n.1 0, n.1 1]))
    (hB_transition : ∀ i, isB i = true → ∀ u ∈ ball (c i) (d i), u ∉ closedBall (c i) (r_p i) →
      ∀ v : ClosedD2, Φ i (C.disc.extMap (euc2ProdToEuc4 (u, v.1))) ∉ v6StepDKbB Qv)
    (hOutside : ∀ u, ‖u‖ < 1 → (∀ i, u ∉ ball (c i) (d i)) →
      ∀ v : ClosedD2, C.disc.extMap (euc2ProdToEuc4 (u, v.1)) ∉ v6StepDKbB Qv) :
    let scale : ℝ := (3 / 8 : ℝ) / R₀
    let c' : Fin m → Euc 2 := fun i => scale • c i
    let r_p' : Fin m → ℝ := fun i => scale * r_p i
    let d' : Fin m → ℝ := fun i => scale * d i
    ∃ (ψ : SmoothEucDiffeo 2) (C' : SmoothCap4D b),
      (∀ z : Euc 2, ‖z‖ ≤ 3 / 8 → ψ.toEquiv z = (R₀ / (3 / 8 : ℝ)) • z) ∧
      (∀ i, ‖c' i‖ + d' i ≤ 3 / 8) ∧
      (∀ i, isB i = true → ∀ u ∈ closedBall (c' i) (r_p' i), ∀ v : ClosedD2, ∃ n : ClosedD2,
        C'.disc.extMap (euc2ProdToEuc4 (u, v.1)) =
          swCaseAAltRealWallChart Qv (l_of i) (θ_of i) (θ₀_of i) (e_of i)
            (WithLp.toLp 2 ![ru_of i (ψ.toEquiv u), w_of i (ψ.toEquiv u), n.1 0, n.1 1])) ∧
      (∀ u, ‖u‖ < 1 → (∀ i, isB i = true → u ∉ closedBall (c' i) (r_p' i)) →
        ∀ v : ClosedD2, C'.disc.extMap (euc2ProdToEuc4 (u, v.1)) ∉ v6StepDKbB Qv) ∧
      (∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
        C'.disc.framing p = C.disc.extMap (euc2ProdToEuc4 (ψ.toEquiv p.1.1, p.2.1))) ∧
      (∀ u, ‖u‖ < 1 → ∀ v : ClosedD2,
        C'.disc.extMap (euc2ProdToEuc4 (u, v.1)) ∈ v6StepDKbB Qv ↔
        C'.disc.extMap (euc2ProdToEuc4 (u, 0)) ∈ v6StepDKbB Qv) ∧
      (∀ u, (1 / 2 : ℝ) ≤ ‖u‖ → ‖u‖ < 1 → ∀ v : ClosedD2,
        C'.disc.extMap (euc2ProdToEuc4 (u, v.1)) ∉ v6StepDKbB Qv) := by
  intro scale c' r_p' d'
  let a' : Fin m → ℝ := fun i => scale * a i
  have hsc0 : 0 < scale := div_pos (by norm_num) hR₀0
  obtain ⟨ψ, C_comp, hExt_comp, _, hlt1, hlin, _, _, _, hBall⟩ :=
    sub24Seal_radialCompress_cap C hR₀0 hR₀1 (by norm_num : (0 : ℝ) < 3 / 8) (by norm_num : (3 / 8 : ℝ) < 1)
  have hd0 : ∀ i, 0 < d i := fun i => ((hrp i).trans (hrpa i)).trans (had i)
  have ha0 : ∀ i, 0 < a i := fun i => (hrp i).trans (hrpa i)
  have hBd : ∀ i, ‖c' i‖ + d' i ≤ 3 / 8 ∧
      (∀ z : Euc 2, ‖ψ.toEquiv z - c i‖ < d i ↔ ‖z - c' i‖ < d' i) := fun i =>
    let h := hBall (c i) (d i) (hd0 i) (hInR₀ i)
    ⟨h.1, h.2.2.1⟩
  have hBa : ∀ i, ∀ z : Euc 2, ‖ψ.toEquiv z - c i‖ ≤ a i ↔ ‖z - c' i‖ ≤ a' i := fun i =>
    (hBall (c i) (a i) (ha0 i) (by linarith [hInR₀ i, had i])).2.2.2.2
  have hBrp : ∀ i, ∀ z : Euc 2, ‖ψ.toEquiv z - c i‖ ≤ r_p i ↔ ‖z - c' i‖ ≤ r_p' i := fun i =>
    (hBall (c i) (r_p i) (hrp i) (by linarith [hInR₀ i, hrpa i, had i])).2.2.2.2
  have hInt' : ∀ i, closedBall (c' i) (d' i) ⊆ OpenD2 := fun i z hz => by
    rw [mem_ball_zero_iff]
    have h1 : ‖z - c' i‖ ≤ d' i := by simpa [mem_closedBall, dist_eq_norm] using hz
    have htri := norm_add_le (z - c' i) (c' i); rw [sub_add_cancel] at htri
    linarith [(hBd i).1]
  have hSep' : Pairwise fun i j => Disjoint (ball (c' i) (d' i)) (ball (c' j) (d' j)) :=
    fun i j hij => Set.disjoint_left.mpr fun z hzi hzj => by
      have hi : ψ.toEquiv z ∈ ball (c i) (d i) := by
        rw [mem_ball, dist_eq_norm]; exact ((hBd i).2 z).mpr (by simpa [mem_ball, dist_eq_norm] using hzi)
      have hj : ψ.toEquiv z ∈ ball (c j) (d j) := by
        rw [mem_ball, dist_eq_norm]; exact ((hBd j).2 z).mpr (by simpa [mem_ball, dist_eq_norm] using hzj)
      exact Set.disjoint_left.mp (hSep hij) hi hj
  have hAnn' : ∀ i (z : Euc4), a' i < ‖(euc4ToEuc2Prod z).1 - c' i‖ →
      ‖(euc4ToEuc2Prod z).1 - c' i‖ < d' i → Φ i (C_comp.disc.extMap z) = C_comp.disc.extMap z := by
    intro i z hlo hhi
    rw [hExt_comp z]
    apply hAnn i
    · simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using mt (hBa i (euc4ToEuc2Prod z).1).mp (not_le.mpr hlo)
    · simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using ((hBd i).2 (euc4ToEuc2Prod z).1).mpr hhi
  have hAvoid' : ∀ i, Disjoint ((Φ i) '' (C_comp.disc.framing '' {p : StandardHandle |
      (p.1 : Euc 2) ∈ ball (c' i) (d' i)})) (K_obs ∪ Set.range b.map) := by
    intro i
    refine (hAvoid i).mono_left ?_
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    have hu : ψ.toEquiv p.1.1 ∈ ball (c i) (d i) := by
      rw [mem_ball, dist_eq_norm]; exact ((hBd i).2 p.1.1).mpr (by simpa [mem_ball, dist_eq_norm] using hp)
    have hu_in : ‖ψ.toEquiv p.1.1‖ ≤ 1 := by
      have h1 := mem_ball.mp hu; rw [dist_eq_norm] at h1
      have htri := norm_add_le (ψ.toEquiv p.1.1 - c i) (c i); rw [sub_add_cancel] at htri
      linarith [hInR₀ i]
    let p_pre : StandardHandle := (⟨ψ.toEquiv p.1.1, mem_closedBall_zero_iff.mpr hu_in⟩, p.2)
    have hfr_eq : C_comp.disc.framing p = C.disc.framing p_pre := by
      rw [← C_comp.disc.extMap_eq, hExt_comp, ← C.disc.extMap_eq]
      simp [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, p_pre]
    exact ⟨C.disc.framing p_pre, ⟨p_pre, hu, rfl⟩, hfr_eq.symm ▸ rfl⟩
  obtain ⟨C', hIn_C', hOut_C'⟩ :=
    cdxAstraV3B_simultaneous_source_patches C_comp c' a' d' (fun i => mul_pos hsc0 (ha0 i))
      (fun i => mul_lt_mul_of_pos_left (had i) hsc0) hInt' hSep' Φ hAnn' hAvoid'
  have hInHalf : ∀ i, ball (c' i) (d' i) ⊆ ball (0 : Euc 2) (1 / 2) := fun i z hz => by
    rw [mem_ball_zero_iff]
    have h1 : ‖z - c' i‖ < d' i := by simpa [mem_ball, dist_eq_norm] using hz
    have htri := norm_add_le (z - c' i) (c' i); rw [sub_add_cancel] at htri
    linarith [(hBd i).1]
  have hPatchB : ∀ i, isB i = true → ∀ u ∈ closedBall (c' i) (r_p' i), ∀ v : ClosedD2, ∃ n : ClosedD2,
      C'.disc.extMap (euc2ProdToEuc4 (u, v.1)) =
        swCaseAAltRealWallChart Qv (l_of i) (θ_of i) (θ₀_of i) (e_of i)
          (WithLp.toLp 2 ![ru_of i (ψ.toEquiv u), w_of i (ψ.toEquiv u), n.1 0, n.1 1]) := by
    intro i hiB u hu v
    have hu_d' : u ∈ ball (c' i) (d' i) :=
      closedBall_subset_ball (mul_lt_mul_of_pos_left ((hrpa i).trans (had i)) hsc0) hu
    rw [hIn_C' i _ (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hu_d'),
      hExt_comp, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hu_pre : ψ.toEquiv u ∈ closedBall (c i) (r_p i) := by
      rw [mem_closedBall, dist_eq_norm]
      exact (hBrp i u).mpr (by simpa [mem_closedBall, dist_eq_norm] using hu)
    exact hB_fiberImage i hiB (ψ.toEquiv u) hu_pre v
  have hClear_out : ∀ u, ‖u‖ < 1 → (∀ i, isB i = true → u ∉ closedBall (c' i) (r_p' i)) →
      ∀ v : ClosedD2, C'.disc.extMap (euc2ProdToEuc4 (u, v.1)) ∉ v6StepDKbB Qv := by
    intro u hu hu_notB v
    by_cases hin : ∃ i, u ∈ ball (c' i) (d' i)
    · obtain ⟨i, hi⟩ := hin
      rw [hIn_C' i _ (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hi),
        hExt_comp, euc4ToEuc2Prod_euc2ProdToEuc4]
      have hu_pre : ψ.toEquiv u ∈ ball (c i) (d i) := by
        rw [mem_ball, dist_eq_norm]
        exact ((hBd i).2 u).mpr (by simpa [mem_ball, dist_eq_norm] using hi)
      cases hbi : isB i
      · exact hA_clear i hbi (ψ.toEquiv u) hu_pre v
      · have hnot_pre : ψ.toEquiv u ∉ closedBall (c i) (r_p i) := fun hmem =>
          hu_notB i hbi (mem_closedBall.mpr (by
            rw [dist_eq_norm]; exact (hBrp i u).mp (by simpa [mem_closedBall, dist_eq_norm] using hmem)))
        exact hB_transition i hbi (ψ.toEquiv u) hu_pre hnot_pre v
    · have hout' : ∀ i, u ∉ ball (c' i) (d' i) := fun i hi => hin ⟨i, hi⟩
      rw [hOut_C' _ (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hout'),
        hExt_comp, euc4ToEuc2Prod_euc2ProdToEuc4]
      refine hOutside (ψ.toEquiv u) ((hlt1 u).mpr hu) (fun i hi => hout' i ?_) v
      rw [mem_ball, dist_eq_norm]
      exact ((hBd i).2 u).mp (by simpa [mem_ball, dist_eq_norm] using hi)
  refine ⟨ψ, C', hlin, fun i => (hBd i).1, hPatchB, hClear_out, ?_, ?_, ?_⟩
  · intro p hp
    rw [← C'.disc.extMap_eq, hOut_C' (handleToEuc4 p) (by
      intro i hi
      have h1 := mem_ball_zero_iff.mp (hInHalf i (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hi))
      linarith), hExt_comp]
    simp [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
  · intro u hu v
    let z0 : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
    by_cases hin : ∃ i, isB i = true ∧ u ∈ closedBall (c' i) (r_p' i)
    · obtain ⟨i, hiB, hi⟩ := hin
      obtain ⟨nv, hnv⟩ := hPatchB i hiB u hi v
      obtain ⟨n0, hn0⟩ := hPatchB i hiB u hi z0
      have hu_pre : ψ.toEquiv u ∈ closedBall (c i) (r_p i) := by
        rw [mem_closedBall, dist_eq_norm]
        exact (hBrp i u).mpr (by simpa [mem_closedBall, dist_eq_norm] using hi)
      change C'.disc.extMap (euc2ProdToEuc4 (u, v.1)) ∈ v6StepDKbB Qv ↔
        C'.disc.extMap (euc2ProdToEuc4 (u, z0.1)) ∈ v6StepDKbB Qv
      rw [hnv, hn0,
        swCaseAAlt_realChart_signedWall_mem_v6StepDKbB_iff Qv hLift hCorner_pw (l_of i)
          (hθ_of i hiB) (he_of i hiB) (hru_pos i hiB _ hu_pre) (hru_le i hiB _ hu_pre)
          (hw_le i hiB _ hu_pre) nv,
        swCaseAAlt_realChart_signedWall_mem_v6StepDKbB_iff Qv hLift hCorner_pw (l_of i)
          (hθ_of i hiB) (he_of i hiB) (hru_pos i hiB _ hu_pre) (hru_le i hiB _ hu_pre)
          (hw_le i hiB _ hu_pre) n0]
    · have houtB : ∀ i, isB i = true → u ∉ closedBall (c' i) (r_p' i) := fun i hiB hi => hin ⟨i, hiB, hi⟩
      exact ⟨fun h => (hClear_out u hu houtB v h).elim, fun h => (hClear_out u hu houtB z0 h).elim⟩
  · intro u hu_lo hu_lt v
    refine hClear_out u hu_lt (fun i _ hi => ?_) v
    have h1 := mem_ball_zero_iff.mp (hInHalf i (closedBall_subset_ball
      (mul_lt_mul_of_pos_left ((hrpa i).trans (had i)) hsc0) hi))
    linarith

/-- **Mixed A+B Pre-Puncture Cap → Literal Height-1 `V3B` Grope (`swAlphaBody07_mixedAB_height1Grope_stagePaths`)**:
Filters the B-partner wall indices of a mixed A+B cap `C'` (from `swAlphaBody07_mixedAB_sourceLocal_threeRadius_cap`)
and invokes compiled `SwAlphaBody_03.swAlphaBody03_realChart_height1Grope_stagePaths`, delivering a
literal height-1 `G_par : SmoothModelGrope4D b 1` carrying BOTH `Sub24V3BStageClearAt G_par.stage (1/2)
(v6StepDKbB Qv)` AND `CdxAstraV3BStagePaths G_par.stage (v6StepDKbB Qv)` (ZERO `hExit`, ZERO `n = v`!),
`doublePoints.Finite`, and `CdxUltra25TopCapGood` children — ready for 1-call wiring into compiled
`Sub24_07D.sub24_07D_hP1A_v3_of_enriched_direct_v3b_branch_provider → Poincare4DModern.Core.hP1A_v3`! -/
theorem swAlphaBody07_mixedAB_height1Grope_stagePaths
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
    {S_lower : Set M} (hb_sub : Set.range b.map ⊆ S_lower)
    (C' : SmoothCap4D b) {g m : ℕ} (hg : 1 ≤ g) (isB : Fin m → Bool)
    (u : Fin g → Euc 2) (δ : Fin g → ℝ)
    (hδ0 : ∀ j, 0 < δ j)
    (hu_in : ∀ j, ‖u j‖ + δ j < 1 / 2)
    (hu_disj : Pairwise fun j₁ j₂ : Fin g => δ j₁ + δ j₂ < ‖u j₁ - u j₂‖)
    (hC_inj : Set.InjOn C'.disc.extMap
      (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖}))
    (hC_punc_lower : Disjoint
      (C'.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧ ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖})
      S_lower)
    (torusMap : Fin g → Euc4 → M) (torusOpenDom : Fin g → Set Euc4)
    (htor_open : ∀ j, IsOpen (torusOpenDom j))
    (htor_cd : ∀ j, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (torusMap j) (torusOpenDom j))
    (htor_bij : ∀ j, ∀ z ∈ torusOpenDom j,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (torusMap j z) ∘ torusMap j) z))
    (htor_dom : ∀ j, modelPuncturedTorus4D ⊆ torusOpenDom j)
    (htor_inj : ∀ j, Set.InjOn (torusMap j) modelPuncturedTorus4D)
    (htor_pw : Pairwise fun j₁ j₂ : Fin g =>
      Disjoint (torusMap j₁ '' modelPuncturedTorus4D) (torusMap j₂ '' modelPuncturedTorus4D))
    (htor_K : ∀ j, Disjoint (torusMap j '' modelPuncturedTorus4D) (stage3WhitneyObstacle P Qv.Q.S.F'))
    (htor_lower : ∀ j, Disjoint (torusMap j '' modelPuncturedTorus4D) S_lower)
    (hTor_clear : ∀ j : Fin g, Disjoint (torusMap j '' modelPuncturedTorus4D) (v6StepDKbB Qv))
    (seamParam : Fin g → (BoundaryS1 ≃ₜ torusPuncturedBdry))
    (hseam_glue : ∀ (j : Fin g) (p : attachingRegion),
      C'.disc.extMap (handleToEuc4 (⟨u j + δ j • (p.1.1 : Euc 2), by
        rw [mem_closedBall_zero_iff]
        calc ‖u j + δ j • (p.1.1 : Euc 2)‖ ≤ ‖u j‖ + ‖δ j • (p.1.1 : Euc 2)‖ := norm_add_le _ _
          _ = ‖u j‖ + δ j := by rw [norm_smul, Real.norm_of_nonneg (hδ0 j).le,
              mem_sphere_zero_iff_norm.mp p.2, mul_one]
          _ ≤ 1 := ((hu_in j).trans (by norm_num)).le⟩, p.1.2)) =
      torusMap j (torusThickMap
        (seamParam j ⟨p.1.1.1, p.2⟩).1.1.1
        (seamParam j ⟨p.1.1.1, p.2⟩).1.2.1 p.1.2.1))
    (hbase_inter_torus : ∀ j : Fin g,
      (C'.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin g, δ l ≤ ‖(p.1 : Euc 2) - u l‖})) ∩
        (torusMap j '' modelPuncturedTorus4D) =
      C'.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc 2) - u j‖ = δ j}))
    (hseam_open : ∀ (j : Fin g) (p : StandardHandle),
      ‖(p.1 : Euc 2) - u j‖ = δ j → (p.2 : Euc 2) ∈ OpenD2 →
      ∃ W : Set M, IsOpen W ∧ C'.disc.extMap (handleToEuc4 p) ∈ W ∧
        W ⊆ C'.disc.extMap '' (handleToEuc4 '' (handleInterior ∩ {q : StandardHandle | ∀ l : Fin g, δ l < ‖(q.1 : Euc 2) - u l‖})) ∪
          (torusMap j '' modelPuncturedTorus4DInt) ∪
          C'.disc.extMap '' (handleToEuc4 '' ({q : StandardHandle | ‖(q.1 : Euc 2) - u j‖ = δ j} ∩ {q : StandardHandle | (q.2 : Euc 2) ∈ OpenD2})))
    (c : Fin m → Euc 2) (r_wall R_wall : Fin m → ℝ)
    (hr0 : ∀ i, isB i = true → 0 < r_wall i)
    (hrR : ∀ i, isB i = true → r_wall i < R_wall i)
    (hc_in : ∀ i, isB i = true → ‖c i‖ + R_wall i < 1 / 2)
    (hc_disj : Pairwise fun i₁ i₂ : Fin m =>
      isB i₁ = true → isB i₂ = true → R_wall i₁ + R_wall i₂ < ‖c i₁ - c i₂‖)
    (hc_avoid_u : ∀ (i : Fin m) (j : Fin g), isB i = true → R_wall i + δ j < ‖c i - u j‖)
    (l_of : Fin m → Qv.Q.S.κ) (θ_of θ₀_of e_of s_r s_w : Fin m → ℝ)
    (hθ_of : ∀ i, isB i = true → |θ_of i| ≤ 3 / 4)
    (he_of : ∀ i, isB i = true → |e_of i| ≤ 1 / 4)
    (hsr0 : ∀ i, isB i = true → 0 < s_r i) (hsw0 : ∀ i, isB i = true → 0 < s_w i)
    (hru_pos : ∀ i, isB i = true → ∀ u' ∈ closedBall (c i) (r_wall i), 0 < 1 + s_r i * (u' 0 - c i 0))
    (hru_le : ∀ i, isB i = true → ∀ u' ∈ closedBall (c i) (r_wall i), 1 + s_r i * (u' 0 - c i 0) ≤ 3 / 2)
    (hw_le : ∀ i, isB i = true → ∀ u' ∈ closedBall (c i) (r_wall i), |s_w i * (u' 1 - c i 1)| ≤ 2)
    (hseg_fit : ∀ i, isB i = true → Real.sqrt (1 - Real.sin (θ_of i) ^ 2) / s_w i ≤ r_wall i)
    (hB_fiberImage : ∀ i, isB i = true → ∀ u' ∈ closedBall (c i) (r_wall i), ∀ v : ClosedD2,
      ∃ n : ClosedD2,
        C'.disc.extMap (euc2ProdToEuc4 (u', v.1)) =
          swCaseAAltRealWallChart Qv (l_of i) (θ_of i) (θ₀_of i) (e_of i)
            (WithLp.toLp 2 ![1 + s_r i * (u' 0 - c i 0), s_w i * (u' 1 - c i 1), n.1 0, n.1 1]))
    (hOutside_full : ∀ u' : Euc 2, ‖u'‖ < 1 →
      (∀ j : Fin g, δ j ≤ ‖u' - u j‖) →
      (∀ i : Fin m, isB i = true → u' ∉ closedBall (c i) (r_wall i)) →
      ∀ v : ClosedD2, C'.disc.extMap (euc2ProdToEuc4 (u', v.1)) ∉ v6StepDKbB Qv)
    (bA bB : Fin g → FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F'))
    (hbA_eq : ∀ j p, (bA j).map p = torusMap j (torusBasisAMap p))
    (hbB_eq : ∀ j p, (bB j).map p = torusMap j (torusBasisBMap p))
    (CA : ∀ j : Fin g, SmoothCap4D (bA j)) (CB : ∀ j : Fin g, SmoothCap4D (bB j))
    (hCA_disj : ∀ j, Disjoint ((CA j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      (C'.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin g, δ l ≤ ‖(p.1 : Euc 2) - u l‖}) ∪
       ⋃ l : Fin g, torusMap l '' modelPuncturedTorus4D))
    (hCB_disj : ∀ j, Disjoint ((CB j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      (C'.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin g, δ l ≤ ‖(p.1 : Euc 2) - u l‖}) ∪
       ⋃ l : Fin g, torusMap l '' modelPuncturedTorus4D))
    (hFinA : ∀ j, (CA j).disc.doublePoints.Finite) (hFinB : ∀ j, (CB j).disc.doublePoints.Finite)
    (hGoodA : ∀ j, CdxUltra25TopCapGood (sep := sep) (CA j))
    (hGoodB : ∀ j, CdxUltra25TopCapGood (sep := sep) (CB j)) :
    ∃ G_par : SmoothModelGrope4D b 1,
      Sub24V3BStageClearAt G_par.stage (1 / 2) (v6StepDKbB Qv) ∧
      CdxAstraV3BStagePaths G_par.stage (v6StepDKbB Qv) ∧
      G_par.bodyCarrier =
        C'.disc.framing '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖} ∪
        ⋃ j : Fin g, torusMap j '' modelPuncturedTorus4D ∧
      G_par.openCapsCarrier =
        (⋃ j : Fin g, (CA j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) ∪
        (⋃ j : Fin g, (CB j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) ∧
      G_par.bodyCarrier ∩ S_lower = Set.range b.map ∧
      (∀ i, (G_par.childA i).disc.doublePoints.Finite) ∧
      (∀ i, (G_par.childB i).disc.doublePoints.Finite) ∧
      (∀ i, CdxUltra25TopCapGood (sep := sep) (G_par.childA i)) ∧
      (∀ i, CdxUltra25TopCapGood (sep := sep) (G_par.childB i)) := by
  classical
  let eB := Fintype.equivFin {i : Fin m // isB i = true}
  let idxB : Fin (Fintype.card {i : Fin m // isB i = true}) → Fin m := fun k => (eB.symm k).1
  have hisB : ∀ k, isB (idxB k) = true := fun k => (eB.symm k).2
  let n_map : Fin (Fintype.card {i : Fin m // isB i = true}) → Euc 2 → ClosedD2 → ClosedD2 :=
    fun k u' v =>
      if hu : u' ∈ closedBall (c (idxB k)) (r_wall (idxB k)) then
        Classical.choose (hB_fiberImage (idxB k) (hisB k) u' hu v)
      else ⟨0, mem_closedBall_self zero_le_one⟩
  refine swAlphaBody03_realChart_height1Grope_stagePaths (sep := sep) hCorner_pw hb_sub C' hg
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (by norm_num : (1 / 4 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4)
    u δ hδ0 hu_in hu_disj hC_inj hC_punc_lower
    torusMap torusOpenDom htor_open htor_cd htor_bij htor_dom htor_inj htor_pw htor_K htor_lower
    seamParam hseam_glue hbase_inter_torus hseam_open hTor_clear
    (fun k => c (idxB k)) (fun k => r_wall (idxB k)) (fun k => R_wall (idxB k))
    (fun k => hr0 (idxB k) (hisB k)) (fun k => hrR (idxB k) (hisB k))
    (fun k => hc_in (idxB k) (hisB k))
    (fun k₁ k₂ hne => hc_disj (fun h => hne (eB.symm.injective (Subtype.ext h))) (hisB k₁) (hisB k₂))
    (fun k j => hc_avoid_u (idxB k) j (hisB k))
    (fun k => l_of (idxB k)) (fun k => θ_of (idxB k)) (fun k => θ₀_of (idxB k))
    (fun k => e_of (idxB k)) (fun k => s_r (idxB k)) (fun k => s_w (idxB k))
    (fun k => hθ_of (idxB k) (hisB k)) (fun k => he_of (idxB k) (hisB k))
    (fun k => hsr0 (idxB k) (hisB k)) (fun k => hsw0 (idxB k) (hisB k))
    (fun k u' hu => hru_pos (idxB k) (hisB k) u' hu)
    (fun k u' hu => hru_le (idxB k) (hisB k) u' hu)
    (fun k u' hu => hw_le (idxB k) (hisB k) u' hu)
    (fun k => hseg_fit (idxB k) (hisB k)) n_map
    (fun k u' hu v => by
      dsimp only [n_map]; split_ifs
      exact Classical.choose_spec (hB_fiberImage (idxB k) (hisB k) u' hu v))
    (fun u' hu hp hout v => hOutside_full u' hu hp (fun i hiB hi => hout (eB ⟨i, hiB⟩) (by
      simpa [idxB] using hi)) v)
    bA bB hbA_eq hbB_eq CA CB hCA_disj hCB_disj hFinA hFinB hGoodA hGoodB

end MixedABSourceLocalAssembly

#print axioms swAlphaBody07_radialSqueeze2D
#print axioms swAlphaBody07_parA_halfOffset_avoids_ownA_and_v6KbB
#print axioms swAlphaBody07_torusDockA_chart_and_v6KbB_clear
#print axioms swAlphaBody07_parA_actual_twoHitFinger_and_exitRims
#print axioms swAlphaBody07_mixedAB_sourceLocal_threeRadius_cap
#print axioms swAlphaBody07_mixedAB_height1Grope_stagePaths

end Poincare4DModern.Core
