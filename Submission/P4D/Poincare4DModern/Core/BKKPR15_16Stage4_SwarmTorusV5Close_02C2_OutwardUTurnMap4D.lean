import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusV5Close_02C_OutwardUTurnProfile4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# AGY #63 — Frontier #3 `v5_canon` Closer — Module 02C2: Localized `C^∞` Outward A-Cap 4D U-Turn Map
(`BKKPR15_16Stage4_SwarmTorusV5Close_02C2_OutwardUTurnMap4D`)

Builds the 2D normal ribbon `v5cUTurnG` / `v5cUTurnXY` around Module `02C`'s core curve `γ(s)` and
lifts it to the `C^∞` 4D outward-collar U-turn `v5cUTurnExt4D h δ₂ lam0 : Euc4 → Euc4`, exporting:
1. `v5c_exists_uturn_lam0`: uniform small `lam0 ∈ (0, 1/64]` guaranteeing negative Jacobian determinant,
   `Y > 0`, `(cliffR0/2)² < X² + Y² < (cliffR0 + 2h)²`, strict outwardness on `[1/32, 3/8]`, peak
   `≥ (cliffR0 + h/2)²` on `[3/16, 3/8]`, and boundary-arc disjointness on `[1/32, 1]`.
2. `v5cUTurnExt4D_eq_on_boundary` & `v5cUTurnExt4D_eq_on_inner`: exact boundary match with
   `swarmMeridianAExt` on `‖u‖ = 1` and exact inner collar match with
   `swarmMeridianAExt (u, (w 0, -lam0 * w 1))` on `1 - δ₂ ≤ ‖u‖ ≤ 1 - 15 * δ₂ / 16`.
   (Regularity and full 4D clearances are proved in `02C3_OutwardUTurnRegularity4D`.)
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

namespace SwarmV5Close

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section UTurn2DRibbon

/-- Blend `χ₁(s)`: `0` on `s ≤ 1/32`, `1` on `s ≥ 1/16`. -/
def v5cUTurnChi1 (s : ℝ) : ℝ := Real.smoothTransition ((s - 1 / 32) / (1 / 32))

/-- Blend `χ₂(s)`: `0` on `s ≤ 7/8`, `1` on `s ≥ 15/16`. -/
def v5cUTurnChi2 (s : ℝ) : ℝ := Real.smoothTransition ((s - 7 / 8) / (1 / 16))

/-- Scale-free 2D ribbon `G(s, τ)` for `s ∈ [1/32, 1]` and small `τ = lam0 * w₁`. -/
def v5cUTurnG (h δ₂ s τ : ℝ) : ℝ × ℝ :=
  let c1 := v5cUTurnChi1 s
  let c2 := v5cUTurnChi2 s
  let fs : ℝ × ℝ :=
    (v5cUTurnRho h δ₂ s * Real.cos (Real.pi / 4 - τ / 8),
     v5cUTurnRho h δ₂ s * Real.sin (Real.pi / 4 - τ / 8))
  let mr : ℝ × ℝ :=
    (v5cUTurnX0 h δ₂ s + τ * deriv (v5cUTurnY0 h δ₂) s,
     v5cUTurnY0 h δ₂ s - τ * deriv (v5cUTurnX0 h δ₂) s)
  let fe : ℝ × ℝ :=
    ((1 - δ₂ * s) * (1 + (Real.cos (τ / 8) - Real.sin (τ / 8)) / 64) - 1,
     (Real.cos (τ / 8) + Real.sin (τ / 8)) / 64)
  ((1 - c1) * fs.1 + c1 * ((1 - c2) * mr.1 + c2 * fe.1),
   (1 - c1) * fs.2 + c1 * ((1 - c2) * mr.2 + c2 * fe.2))

private lemma v5c_contDiff_deriv_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (deriv f) := by
  have h1 : ContDiff ℝ ∞ (fun x : ℝ => fderiv ℝ f x 1) :=
    (hf.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)).clm_apply contDiff_const
  convert h1 using 1
  funext x
  rw [(hf.differentiable (by simp) x).hasDerivAt.hasFDerivAt.fderiv]
  simp

lemma contDiff_v5cUTurnG (h δ₂ : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => v5cUTurnG h δ₂ p.1 p.2) := by
  have hc1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => v5cUTurnChi1 p.1) :=
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).comp contDiff_fst
  have hc2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => v5cUTurnChi2 p.1) :=
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).comp contDiff_fst
  have hρ : ContDiff ℝ ∞ (fun p : ℝ × ℝ => v5cUTurnRho h δ₂ p.1) :=
    (contDiff_v5cUTurnRho h δ₂).comp contDiff_fst
  have hX0 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => v5cUTurnX0 h δ₂ p.1) :=
    (contDiff_v5cUTurnX0 h δ₂).comp contDiff_fst
  have hY0 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => v5cUTurnY0 h δ₂ p.1) :=
    (contDiff_v5cUTurnY0 h δ₂).comp contDiff_fst
  have hdX0 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => deriv (v5cUTurnX0 h δ₂) p.1) :=
    (v5c_contDiff_deriv_of_contDiff (contDiff_v5cUTurnX0 h δ₂)).comp contDiff_fst
  have hdY0 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => deriv (v5cUTurnY0 h δ₂) p.1) :=
    (v5c_contDiff_deriv_of_contDiff (contDiff_v5cUTurnY0 h δ₂)).comp contDiff_fst
  have hτ8 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => p.2 / 8) := contDiff_snd.div_const 8
  have hcos1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => Real.cos (Real.pi / 4 - p.2 / 8)) :=
    Real.contDiff_cos.comp (contDiff_const.sub hτ8)
  have hsin1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => Real.sin (Real.pi / 4 - p.2 / 8)) :=
    Real.contDiff_sin.comp (contDiff_const.sub hτ8)
  have hcos2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => Real.cos (p.2 / 8)) := Real.contDiff_cos.comp hτ8
  have hsin2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => Real.sin (p.2 / 8)) := Real.contDiff_sin.comp hτ8
  have hfs1 := hρ.mul hcos1
  have hfs2 := hρ.mul hsin1
  have hmr1 := hX0.add (contDiff_snd.mul hdY0)
  have hmr2 := hY0.sub (contDiff_snd.mul hdX0)
  have hfe1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
      (1 - δ₂ * p.1) * (1 + (Real.cos (p.2 / 8) - Real.sin (p.2 / 8)) / 64) - 1) :=
    ((contDiff_const.sub (contDiff_const.mul contDiff_fst)).mul
      (contDiff_const.add ((hcos2.sub hsin2).div_const 64))).sub contDiff_const
  have hfe2 := (hcos2.add hsin2).div_const 64
  exact (((contDiff_const.sub hc1).mul hfs1).add
      (hc1.mul (((contDiff_const.sub hc2).mul hmr1).add (hc2.mul hfe1)))).prodMk
    (((contDiff_const.sub hc1).mul hfs2).add
      (hc1.mul (((contDiff_const.sub hc2).mul hmr2).add (hc2.mul hfe2))))

/-- At `τ = 0`, `v5cUTurnG h δ₂ s 0 = (X₀(s), Y₀(s))` identically on `(0, 9/8)` (in particular `[1/32, 1]`). -/
lemma v5cUTurnG_zero {h δ₂ s : ℝ} (_hs0 : 0 < s) (_hs1 : s < 9 / 8) :
    v5cUTurnG h δ₂ s 0 = (v5cUTurnX0 h δ₂ s, v5cUTurnY0 h δ₂ s) := by
  have hfs : (v5cUTurnChi1 s = 1) ∨
      (v5cUTurnRho h δ₂ s * Real.cos (Real.pi / 4) = v5cUTurnX0 h δ₂ s ∧
       v5cUTurnRho h δ₂ s * Real.sin (Real.pi / 4) = v5cUTurnY0 h δ₂ s) := by
    by_cases h16 : 1 / 16 ≤ s
    · left; unfold v5cUTurnChi1
      exact Real.smoothTransition.one_of_one_le ((one_le_div (by norm_num : (0 : ℝ) < 1 / 32)).mpr (by linarith))
    · right; push Not at h16
      have hBX : v5cUTurnBX s = 0 :=
        Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))
      have hBY : v5cUTurnBY s = 0 :=
        Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))
      unfold v5cUTurnX0 v5cUTurnY0; rw [hBX, hBY, v5cUTurnAlpha_eq_pi4 (by linarith)]; simp
  have hfe : (v5cUTurnChi2 s = 0) ∨
      ((1 - δ₂ * s) * (65 / 64) - 1 = v5cUTurnX0 h δ₂ s ∧
       (1 / 64 : ℝ) = v5cUTurnY0 h δ₂ s) := by
    by_cases h78 : s ≤ 7 / 8
    · left; unfold v5cUTurnChi2
      exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))
    · right; push Not at h78
      have hBX : v5cUTurnBX s = 1 :=
        Real.smoothTransition.one_of_one_le ((one_le_div (by norm_num : (0 : ℝ) < 5 / 32)).mpr (by linarith))
      have hBY : v5cUTurnBY s = 1 :=
        Real.smoothTransition.one_of_one_le ((one_le_div (by norm_num : (0 : ℝ) < 1 / 8)).mpr (by linarith))
      unfold v5cUTurnX0 v5cUTurnY0; rw [hBX, hBY]; simp
  unfold v5cUTurnG
  simp only [zero_div, sub_zero, zero_mul, add_zero, Real.cos_zero, Real.sin_zero]
  have h65 : (1 : ℝ) + 1 / 64 = 65 / 64 := by norm_num
  rw [h65]
  rcases hfs with hc1 | ⟨h1a, h1b⟩
  · rcases hfe with hc2 | ⟨h2a, h2b⟩
    · rw [hc1, hc2]; ext <;> ring
    · rw [hc1, h2a, h2b]; ext <;> ring
  · rcases hfe with hc2 | ⟨h2a, h2b⟩
    · rw [hc2, h1a, h1b]; ext <;> ring
    · rw [h1a, h1b, h2a, h2b]; ext <;> ring

/-- Jacobian determinant of `G(s, τ)` at `(s, τ)`. -/
def v5cUTurnGDet (h δ₂ : ℝ) (p : ℝ × ℝ) : ℝ :=
  (fderiv ℝ (fun q : ℝ × ℝ => v5cUTurnG h δ₂ q.1 q.2) p (1, 0)).1 *
    (fderiv ℝ (fun q : ℝ × ℝ => v5cUTurnG h δ₂ q.1 q.2) p (0, 1)).2 -
  (fderiv ℝ (fun q : ℝ × ℝ => v5cUTurnG h δ₂ q.1 q.2) p (1, 0)).2 *
    (fderiv ℝ (fun q : ℝ × ℝ => v5cUTurnG h δ₂ q.1 q.2) p (0, 1)).1

lemma continuous_v5cUTurnGDet (h δ₂ : ℝ) : Continuous (v5cUTurnGDet h δ₂) := by
  have hfd : Continuous (fderiv ℝ (fun q : ℝ × ℝ => v5cUTurnG h δ₂ q.1 q.2)) :=
    (contDiff_v5cUTurnG h δ₂).continuous_fderiv (by simp)
  have h1 : Continuous fun p : ℝ × ℝ => fderiv ℝ (fun q : ℝ × ℝ => v5cUTurnG h δ₂ q.1 q.2) p (1, 0) :=
    hfd.clm_apply continuous_const
  have h2 : Continuous fun p : ℝ × ℝ => fderiv ℝ (fun q : ℝ × ℝ => v5cUTurnG h δ₂ q.1 q.2) p (0, 1) :=
    hfd.clm_apply continuous_const
  exact ((continuous_fst.comp h1).mul (continuous_snd.comp h2)).sub
    ((continuous_snd.comp h1).mul (continuous_fst.comp h2))

/-- Strictly negative Jacobian determinant of `G(s, τ)` along `τ = 0` for all `s ∈ [1/32, 1]`. -/
lemma v5cUTurnGDet_neg_on_zero {h δ₂ s : ℝ}
    (hh0 : 0 < h) (hh1 : h ≤ 1 / 64) (hδ0 : 0 < δ₂) (hδ1 : δ₂ ≤ 1 / 1024)
    (hs0 : 1 / 32 ≤ s) (hs1 : s ≤ 1) :
    v5cUTurnGDet h δ₂ (s, 0) < 0 := by
  have hDF := ((contDiff_v5cUTurnG h δ₂).differentiable (by simp) (s, 0)).hasFDerivAt
  have hds : fderiv ℝ (fun q : ℝ × ℝ => v5cUTurnG h δ₂ q.1 q.2) (s, 0) (1, 0) =
      (deriv (v5cUTurnX0 h δ₂) s, deriv (v5cUTurnY0 h δ₂) s) := by
    have hcomp : HasDerivAt (fun x : ℝ => v5cUTurnG h δ₂ x 0)
        (fderiv ℝ (fun q : ℝ × ℝ => v5cUTurnG h δ₂ q.1 q.2) (s, 0) (1, 0)) s := by
      have hi : HasDerivAt (fun x : ℝ => (x, (0 : ℝ))) (1, 0) s := (hasDerivAt_id s).prodMk (hasDerivAt_const s 0)
      exact hDF.comp_hasDerivAt s hi
    have hev : (fun x : ℝ => v5cUTurnG h δ₂ x 0) =ᶠ[𝓝 s] fun x => (v5cUTurnX0 h δ₂ x, v5cUTurnY0 h δ₂ x) :=
      Filter.eventually_of_mem (Ioo_mem_nhds (by linarith : (0 : ℝ) < s) (by linarith : s < 9 / 8))
        fun x hx => v5cUTurnG_zero hx.1 hx.2
    have hRHS : HasDerivAt (fun x : ℝ => (v5cUTurnX0 h δ₂ x, v5cUTurnY0 h δ₂ x))
        (deriv (v5cUTurnX0 h δ₂) s, deriv (v5cUTurnY0 h δ₂) s) s :=
      ((contDiff_v5cUTurnX0 h δ₂).differentiable (by simp) s).hasDerivAt.prodMk
        ((contDiff_v5cUTurnY0 h δ₂).differentiable (by simp) s).hasDerivAt
    exact (hcomp.congr_of_eventuallyEq hev.symm).unique hRHS
  have hdτ : fderiv ℝ (fun q : ℝ × ℝ => v5cUTurnG h δ₂ q.1 q.2) (s, 0) (0, 1) =
      ((1 - v5cUTurnChi1 s) * (v5cUTurnRho h δ₂ s * (Real.sin (Real.pi / 4) / 8)) +
          v5cUTurnChi1 s * ((1 - v5cUTurnChi2 s) * deriv (v5cUTurnY0 h δ₂) s +
            v5cUTurnChi2 s * (-((1 - δ₂ * s) / 512))),
       (1 - v5cUTurnChi1 s) * (-(v5cUTurnRho h δ₂ s * (Real.cos (Real.pi / 4) / 8))) +
          v5cUTurnChi1 s * ((1 - v5cUTurnChi2 s) * (-deriv (v5cUTurnX0 h δ₂) s) +
            v5cUTurnChi2 s * (1 / 512))) := by
    have hcomp : HasDerivAt (fun τ : ℝ => v5cUTurnG h δ₂ s τ)
        (fderiv ℝ (fun q : ℝ × ℝ => v5cUTurnG h δ₂ q.1 q.2) (s, 0) (0, 1)) 0 := by
      have hi : HasDerivAt (fun τ : ℝ => (s, τ)) (0, 1) 0 := (hasDerivAt_const 0 s).prodMk (hasDerivAt_id 0)
      exact hDF.comp_hasDerivAt 0 hi
    have hτ8 : HasDerivAt (fun τ : ℝ => τ / 8) (1 / 8) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).div_const (8 : ℝ)
    have hcos_fs : HasDerivAt (fun τ : ℝ => Real.cos (Real.pi / 4 - τ / 8)) (Real.sin (Real.pi / 4) / 8) 0 := by
      have h := ((hasDerivAt_const (0 : ℝ) (Real.pi / 4)).fun_sub hτ8).cos
      simpa [zero_div, sub_zero, neg_mul, neg_neg, div_eq_mul_inv] using h
    have hsin_fs : HasDerivAt (fun τ : ℝ => Real.sin (Real.pi / 4 - τ / 8)) (-(Real.cos (Real.pi / 4) / 8)) 0 := by
      have h := ((hasDerivAt_const (0 : ℝ) (Real.pi / 4)).fun_sub hτ8).sin
      simpa [zero_div, sub_zero, mul_neg, div_eq_mul_inv] using h
    have hcos0 : HasDerivAt (fun τ : ℝ => Real.cos (τ / 8)) 0 0 := by
      have h := hτ8.cos; simpa using h
    have hsin0 : HasDerivAt (fun τ : ℝ => Real.sin (τ / 8)) (1 / 8) 0 := by
      have h := hτ8.sin; simpa using h
    have hfs1 := hcos_fs.const_mul (v5cUTurnRho h δ₂ s)
    have hfs2 := hsin_fs.const_mul (v5cUTurnRho h δ₂ s)
    have hmr1 : HasDerivAt (fun τ : ℝ => v5cUTurnX0 h δ₂ s + τ * deriv (v5cUTurnY0 h δ₂) s)
        (deriv (v5cUTurnY0 h δ₂) s) 0 := by
      have h := (hasDerivAt_const (0 : ℝ) (v5cUTurnX0 h δ₂ s)).fun_add
        ((hasDerivAt_id 0).mul_const (deriv (v5cUTurnY0 h δ₂) s))
      simpa using h
    have hmr2 : HasDerivAt (fun τ : ℝ => v5cUTurnY0 h δ₂ s - τ * deriv (v5cUTurnX0 h δ₂) s)
        (-deriv (v5cUTurnX0 h δ₂) s) 0 := by
      have h := (hasDerivAt_const (0 : ℝ) (v5cUTurnY0 h δ₂ s)).fun_sub
        ((hasDerivAt_id 0).mul_const (deriv (v5cUTurnX0 h δ₂) s))
      simpa using h
    have hfe1 : HasDerivAt (fun τ : ℝ => (1 - δ₂ * s) * (1 + (Real.cos (τ / 8) - Real.sin (τ / 8)) / 64) - 1)
        (-((1 - δ₂ * s) / 512)) 0 := by
      have h := ((((hcos0.fun_sub hsin0).div_const 64).const_add 1).const_mul (1 - δ₂ * s)).sub_const 1
      have hval : (1 - δ₂ * s) * ((0 - 1 / 8) / 64) = -((1 - δ₂ * s) / 512) := by ring
      rwa [hval] at h
    have hfe2 : HasDerivAt (fun τ : ℝ => (Real.cos (τ / 8) + Real.sin (τ / 8)) / 64) (1 / 512) 0 := by
      have h := (hcos0.fun_add hsin0).div_const 64
      have hval : ((0 : ℝ) + 1 / 8) / 64 = 1 / 512 := by norm_num
      rwa [hval] at h
    have hfs2' : HasDerivAt (fun τ : ℝ => v5cUTurnRho h δ₂ s * Real.sin (Real.pi / 4 - τ / 8))
        (-(v5cUTurnRho h δ₂ s * (Real.cos (Real.pi / 4) / 8))) 0 := by
      have hval : v5cUTurnRho h δ₂ s * -(Real.cos (Real.pi / 4) / 8) =
          -(v5cUTurnRho h δ₂ s * (Real.cos (Real.pi / 4) / 8)) := by ring
      rwa [hval] at hfs2
    have hg1 := (hfs1.const_mul (1 - v5cUTurnChi1 s)).fun_add
      (((hmr1.const_mul (1 - v5cUTurnChi2 s)).fun_add (hfe1.const_mul (v5cUTurnChi2 s))).const_mul (v5cUTurnChi1 s))
    have hg2 := (hfs2'.const_mul (1 - v5cUTurnChi1 s)).fun_add
      (((hmr2.const_mul (1 - v5cUTurnChi2 s)).fun_add (hfe2.const_mul (v5cUTurnChi2 s))).const_mul (v5cUTurnChi1 s))
    exact hcomp.unique (hg1.prodMk hg2)
  unfold v5cUTurnGDet
  rw [hds, hdτ]
  have hc1_0 := Real.smoothTransition.nonneg ((s - 1 / 32) / (1 / 32))
  have hc1_1 := Real.smoothTransition.le_one ((s - 1 / 32) / (1 / 32))
  have hc2_0 := Real.smoothTransition.nonneg ((s - 7 / 8) / (1 / 16))
  have hc2_1 := Real.smoothTransition.le_one ((s - 7 / 8) / (1 / 16))
  have hspd := v5cUTurnGamma_speed_pos hh0 hh1 hδ0 hδ1 (by linarith) hs1
  by_cases h16 : s < 1 / 16
  · have hc2 : v5cUTurnChi2 s = 0 :=
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))
    have hevX : v5cUTurnX0 h δ₂ =ᶠ[𝓝 s] fun x => (SwarmV5Geom.cliffR0 + (16 * h / 3) * x) * Real.cos (Real.pi / 4) :=
      Filter.eventually_of_mem (Iio_mem_nhds (by linarith : s < 1 / 8)) fun x (hx : x < 1 / 8) => by
        have hBX : v5cUTurnBX x = 0 :=
          Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))
        unfold v5cUTurnX0; rw [hBX, v5cUTurnRho_eq_linear hx.le, v5cUTurnAlpha_eq_pi4 (by linarith)]; ring
    have hevY : v5cUTurnY0 h δ₂ =ᶠ[𝓝 s] fun x => (SwarmV5Geom.cliffR0 + (16 * h / 3) * x) * Real.sin (Real.pi / 4) :=
      Filter.eventually_of_mem (Iio_mem_nhds (by linarith : s < 1 / 8)) fun x (hx : x < 1 / 8) => by
        have hBY : v5cUTurnBY x = 0 :=
          Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))
        unfold v5cUTurnY0; rw [hBY, v5cUTurnRho_eq_linear hx.le, v5cUTurnAlpha_eq_pi4 (by linarith)]; ring
    have hdX_eq : deriv (v5cUTurnX0 h δ₂) s = (16 * h / 3) * Real.cos (Real.pi / 4) := by
      rw [hevX.deriv_eq]
      have h1 := (((hasDerivAt_id' s).const_mul (16 * h / 3)).const_add SwarmV5Geom.cliffR0).mul_const (Real.cos (Real.pi / 4))
      rw [h1.deriv]; ring
    have hdY_eq : deriv (v5cUTurnY0 h δ₂) s = (16 * h / 3) * Real.sin (Real.pi / 4) := by
      rw [hevY.deriv_eq]
      have h1 := (((hasDerivAt_id' s).const_mul (16 * h / 3)).const_add SwarmV5Geom.cliffR0).mul_const (Real.sin (Real.pi / 4))
      rw [h1.deriv]; ring
    have hρ_pos : 0 < v5cUTurnRho h δ₂ s := by
      rw [v5cUTurnRho_eq_linear (by linarith)]; nlinarith [SwarmV5Geom.cliffR0_pos]
    have hsc := Real.sin_sq_add_cos_sq (Real.pi / 4)
    dsimp only [v5cUTurnChi1, v5cUTurnChi2] at hc2 ⊢
    rw [hc2, hdX_eq, hdY_eq]
    have hsim :
        (16 * h / 3) * Real.cos (Real.pi / 4) *
            ((1 - Real.smoothTransition ((s - 1 / 32) / (1 / 32))) * -(v5cUTurnRho h δ₂ s * (Real.cos (Real.pi / 4) / 8)) +
              Real.smoothTransition ((s - 1 / 32) / (1 / 32)) *
                ((1 - 0) * -((16 * h / 3) * Real.cos (Real.pi / 4)) + 0 * (1 / 512))) -
          (16 * h / 3) * Real.sin (Real.pi / 4) *
            ((1 - Real.smoothTransition ((s - 1 / 32) / (1 / 32))) * (v5cUTurnRho h δ₂ s * (Real.sin (Real.pi / 4) / 8)) +
              Real.smoothTransition ((s - 1 / 32) / (1 / 32)) *
                ((1 - 0) * ((16 * h / 3) * Real.sin (Real.pi / 4)) + 0 * -((1 - δ₂ * s) / 512))) =
        -((16 * h / 3) * ((1 - Real.smoothTransition ((s - 1 / 32) / (1 / 32))) * (v5cUTurnRho h δ₂ s / 8) +
            Real.smoothTransition ((s - 1 / 32) / (1 / 32)) * (16 * h / 3)) *
          (Real.sin (Real.pi / 4) ^ 2 + Real.cos (Real.pi / 4) ^ 2)) := by ring
    rw [hsim, hsc, mul_one]
    have hmid_pos : 0 < (1 - Real.smoothTransition ((s - 1 / 32) / (1 / 32))) * (v5cUTurnRho h δ₂ s / 8) +
        Real.smoothTransition ((s - 1 / 32) / (1 / 32)) * (16 * h / 3) := by
      by_cases ht : Real.smoothTransition ((s - 1 / 32) / (1 / 32)) = 0
      · rw [ht]; linarith
      · have hpos : 0 < Real.smoothTransition ((s - 1 / 32) / (1 / 32)) := lt_of_le_of_ne hc1_0 (Ne.symm ht)
        have h1 : 0 ≤ (1 - Real.smoothTransition ((s - 1 / 32) / (1 / 32))) * (v5cUTurnRho h δ₂ s / 8) :=
          mul_nonneg (by linarith) (by linarith)
        have h2 : 0 < Real.smoothTransition ((s - 1 / 32) / (1 / 32)) * (16 * h / 3) :=
          mul_pos hpos (by linarith)
        linarith
    nlinarith only [hmid_pos, hh0]
  · push Not at h16
    have hc1 : v5cUTurnChi1 s = 1 :=
      Real.smoothTransition.one_of_one_le ((one_le_div (by norm_num : (0 : ℝ) < 1 / 32)).mpr (by linarith))
    by_cases h78 : s ≤ 7 / 8
    · have hc2 : v5cUTurnChi2 s = 0 :=
        Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))
      dsimp only; rw [hc1, hc2]; nlinarith
    · push Not at h78
      have hevX : v5cUTurnX0 h δ₂ =ᶠ[𝓝 s] fun x => (1 - δ₂ * x) * (65 / 64) - 1 :=
        Filter.eventually_of_mem (Ioi_mem_nhds (by linarith : 3 / 4 < s)) fun x (hx : 3 / 4 < x) => by
          have hBX : v5cUTurnBX x = 1 :=
            Real.smoothTransition.one_of_one_le ((one_le_div (by norm_num : (0 : ℝ) < 5 / 32)).mpr (by linarith))
          unfold v5cUTurnX0; rw [hBX]; ring
      have hevY : v5cUTurnY0 h δ₂ =ᶠ[𝓝 s] fun _ => (1 / 64 : ℝ) :=
        Filter.eventually_of_mem (Ioi_mem_nhds h78) fun x (hx : 7 / 8 < x) => by
          have hBY : v5cUTurnBY x = 1 :=
            Real.smoothTransition.one_of_one_le ((one_le_div (by norm_num : (0 : ℝ) < 1 / 8)).mpr (by linarith))
          unfold v5cUTurnY0; rw [hBY]; ring
      have hdX_eq : deriv (v5cUTurnX0 h δ₂) s = -(65 / 64) * δ₂ := by
        rw [hevX.deriv_eq]
        have h1 := (((hasDerivAt_const s (1 : ℝ)).fun_sub ((hasDerivAt_id' s).const_mul δ₂)).mul_const (65 / 64 : ℝ)).sub_const 1
        rw [h1.deriv]; ring
      have hdY_eq : deriv (v5cUTurnY0 h δ₂) s = 0 := by rw [hevY.deriv_eq, deriv_const]
      dsimp only; rw [hc1, hdX_eq, hdY_eq]
      simp only [sub_self, zero_mul, zero_add, one_mul, sub_zero]
      have hc2_1' : v5cUTurnChi2 s ≤ 1 := hc2_1
      have hmid_pos : 0 < (1 - v5cUTurnChi2 s) * ((65 / 64) * δ₂) + v5cUTurnChi2 s * (1 / 512) := by
        by_cases ht : v5cUTurnChi2 s = 0
        · rw [ht]; linarith
        · have hpos : 0 < v5cUTurnChi2 s := lt_of_le_of_ne hc2_0 (Ne.symm ht)
          have h1 : 0 ≤ (1 - v5cUTurnChi2 s) * ((65 / 64) * δ₂) := mul_nonneg (by linarith) (by linarith)
          linarith
      nlinarith only [hmid_pos, hδ0]

/-- Uniform small `lam0 ∈ (0, 1/64]` selecting all open compactness properties of `G(s, τ)` on `[1/32, 1] × [-lam0, lam0]`. -/
lemma v5c_exists_uturn_lam0 {h δ₂ : ℝ}
    (hh0 : 0 < h) (hh1 : h ≤ 1 / 64) (hδ0 : 0 < δ₂) (hδ1 : δ₂ ≤ 1 / 1024) :
    ∃ lam0 : ℝ, 0 < lam0 ∧ lam0 ≤ 1 / 64 ∧
      ∀ s τ : ℝ, 1 / 32 ≤ s → s ≤ 1 → |τ| ≤ lam0 →
        v5cUTurnGDet h δ₂ (s, τ) < 0 ∧
        0 < (v5cUTurnG h δ₂ s τ).2 ∧
        (SwarmV5Geom.cliffR0 / 2) ^ 2 < (v5cUTurnG h δ₂ s τ).1 ^ 2 + (v5cUTurnG h δ₂ s τ).2 ^ 2 ∧
        (v5cUTurnG h δ₂ s τ).1 ^ 2 + (v5cUTurnG h δ₂ s τ).2 ^ 2 < (SwarmV5Geom.cliffR0 + 2 * h) ^ 2 ∧
        (s ≤ 3 / 8 → SwarmV5Geom.cliffR0 ^ 2 < (v5cUTurnG h δ₂ s τ).1 ^ 2 + (v5cUTurnG h δ₂ s τ).2 ^ 2) ∧
        (3 / 16 ≤ s → s ≤ 3 / 8 → (SwarmV5Geom.cliffR0 + h / 2) ^ 2 ≤ (v5cUTurnG h δ₂ s τ).1 ^ 2 + (v5cUTurnG h δ₂ s τ).2 ^ 2) ∧
        (∀ β : ℝ, |β| ≤ 1 / 8 →
          v5cUTurnG h δ₂ s τ ≠
            (SwarmV5Geom.cliffR0 * Real.cos (Real.pi / 4 - β), SwarmV5Geom.cliffR0 * Real.sin (Real.pi / 4 - β))) := by
  let K_bdy : Set (ℝ × ℝ) :=
    (fun β : ℝ => (SwarmV5Geom.cliffR0 * Real.cos (Real.pi / 4 - β), SwarmV5Geom.cliffR0 * Real.sin (Real.pi / 4 - β))) ''
      Set.Icc (-(1 / 8 : ℝ)) (1 / 8)
  have hKbdy_cl : IsClosed K_bdy :=
    (isCompact_Icc.image ((continuous_const.mul (Real.continuous_cos.comp (continuous_const.sub continuous_id))).prodMk
      (continuous_const.mul (Real.continuous_sin.comp (continuous_const.sub continuous_id))))).isClosed
  have hG_cont : Continuous (fun p : ℝ × ℝ => v5cUTurnG h δ₂ p.1 p.2) :=
    (contDiff_v5cUTurnG h δ₂).continuous
  have hSq_cont : Continuous (fun p : ℝ × ℝ => (v5cUTurnG h δ₂ p.1 p.2).1 ^ 2 + (v5cUTurnG h δ₂ p.1 p.2).2 ^ 2) :=
    ((continuous_fst.comp hG_cont).pow 2).add ((continuous_snd.comp hG_cont).pow 2)
  let U_all : Set (ℝ × ℝ) :=
    {p | v5cUTurnGDet h δ₂ p < 0} ∩
    {p | 0 < (v5cUTurnG h δ₂ p.1 p.2).2} ∩
    {p | (SwarmV5Geom.cliffR0 / 2) ^ 2 < (v5cUTurnG h δ₂ p.1 p.2).1 ^ 2 + (v5cUTurnG h δ₂ p.1 p.2).2 ^ 2} ∩
    {p | (v5cUTurnG h δ₂ p.1 p.2).1 ^ 2 + (v5cUTurnG h δ₂ p.1 p.2).2 ^ 2 < (SwarmV5Geom.cliffR0 + 2 * h) ^ 2} ∩
    ((fun p : ℝ × ℝ => v5cUTurnG h δ₂ p.1 p.2) ⁻¹' K_bdyᶜ)
  have hUall_open : IsOpen U_all :=
    (((isOpen_lt (continuous_v5cUTurnGDet h δ₂) continuous_const).inter
      (isOpen_lt continuous_const (continuous_snd.comp hG_cont))).inter
      (isOpen_lt continuous_const hSq_cont)).inter
      (isOpen_lt hSq_cont continuous_const) |>.inter
      (hKbdy_cl.isOpen_compl.preimage hG_cont)
  have hUall_sub : ∀ s ∈ Set.Icc (1 / 32 : ℝ) 1, (s, (0 : ℝ)) ∈ U_all := fun s ⟨hs0, hs1⟩ => by
    have hg := v5cUTurnGamma_geom hh0 hh1 hδ0 hδ1 (by linarith) hs1
    have h0 := v5cUTurnG_zero (h := h) (δ₂ := δ₂) (s := s) (by linarith) (by linarith)
    refine ⟨⟨⟨⟨v5cUTurnGDet_neg_on_zero hh0 hh1 hδ0 hδ1 hs0 hs1, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · change 0 < (v5cUTurnG h δ₂ s 0).2; rw [h0]; exact hg.1
    · change (SwarmV5Geom.cliffR0 / 2) ^ 2 < (v5cUTurnG h δ₂ s 0).1 ^ 2 + (v5cUTurnG h δ₂ s 0).2 ^ 2
      rw [h0]; exact hg.2.1
    · change (v5cUTurnG h δ₂ s 0).1 ^ 2 + (v5cUTurnG h δ₂ s 0).2 ^ 2 < (SwarmV5Geom.cliffR0 + 2 * h) ^ 2
      rw [h0]; exact lt_trans hg.2.2.1 (by nlinarith [SwarmV5Geom.cliffR0_pos])
    · rintro ⟨β, hβ, hEq⟩
      dsimp only at hEq
      rw [h0] at hEq
      exact hg.2.2.2.2.2 hs0 β (abs_le.mpr hβ) hEq.symm
  let U_out : Set (ℝ × ℝ) :=
    {p | SwarmV5Geom.cliffR0 ^ 2 < (v5cUTurnG h δ₂ p.1 p.2).1 ^ 2 + (v5cUTurnG h δ₂ p.1 p.2).2 ^ 2}
  have hUout_sub : ∀ s ∈ Set.Icc (1 / 32 : ℝ) (3 / 8), (s, (0 : ℝ)) ∈ U_out := fun s ⟨hs0, hs1⟩ => by
    have hg := v5cUTurnGamma_geom hh0 hh1 hδ0 hδ1 (by linarith) (by linarith)
    change SwarmV5Geom.cliffR0 ^ 2 < _
    rw [v5cUTurnG_zero (h := h) (δ₂ := δ₂) (s := s) (by linarith) (by linarith)]
    exact hg.2.2.2.1 (by linarith) hs1
  let U_hi : Set (ℝ × ℝ) :=
    {p | (SwarmV5Geom.cliffR0 + h / 2) ^ 2 < (v5cUTurnG h δ₂ p.1 p.2).1 ^ 2 + (v5cUTurnG h δ₂ p.1 p.2).2 ^ 2}
  have hUhi_sub : ∀ s ∈ Set.Icc (3 / 16 : ℝ) (3 / 8), (s, (0 : ℝ)) ∈ U_hi := fun s ⟨hs0, hs1⟩ => by
    have hg := v5cUTurnGamma_geom hh0 hh1 hδ0 hδ1 (by linarith) (by linarith)
    change (SwarmV5Geom.cliffR0 + h / 2) ^ 2 < _
    rw [v5cUTurnG_zero (h := h) (δ₂ := δ₂) (s := s) (by linarith) (by linarith), ← hg.2.2.2.2.1 hs0 hs1]
    nlinarith [SwarmV5Geom.cliffR0_pos]
  have htube (a b : ℝ) {U : Set (ℝ × ℝ)} (hUo : IsOpen U)
      (hU : ∀ s ∈ Set.Icc a b, (s, (0 : ℝ)) ∈ U) :
      ∃ ε : ℝ, 0 < ε ∧ ∀ s ∈ Set.Icc a b, ∀ τ : ℝ, |τ| ≤ ε → (s, τ) ∈ U := by
    have hprod : Set.Icc a b ×ˢ ({0} : Set ℝ) ⊆ U := by
      rintro ⟨s, τ⟩ ⟨hs, hτ⟩; dsimp only at hs hτ; rw [mem_singleton_iff.mp hτ]; exact hU s hs
    obtain ⟨V, W, _, hWo, hsubV, hsubW, hVW⟩ :=
      generalized_tube_lemma isCompact_Icc isCompact_singleton hUo hprod
    obtain ⟨ε, hε0, hball⟩ := Metric.isOpen_iff.mp hWo 0 (hsubW rfl)
    refine ⟨ε / 2, half_pos hε0, fun s hs τ hτ => hVW ⟨hsubV hs, hball ?_⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]; linarith
  obtain ⟨ε₁, hε₁, h1⟩ := htube (1 / 32) 1 hUall_open hUall_sub
  obtain ⟨ε₂, hε₂, h2⟩ := htube (1 / 32) (3 / 8) (isOpen_lt continuous_const hSq_cont) hUout_sub
  obtain ⟨ε₃, hε₃, h3⟩ := htube (3 / 16) (3 / 8) (isOpen_lt continuous_const hSq_cont) hUhi_sub
  let lam0 : ℝ := min (min ε₁ (min ε₂ ε₃)) (1 / 64)
  have hlam0 : 0 < lam0 := lt_min (lt_min hε₁ (lt_min hε₂ hε₃)) (by norm_num)
  refine ⟨lam0, hlam0, min_le_right _ _, fun s τ hs0 hs1 hτ => ?_⟩
  have hτ1 : |τ| ≤ ε₁ := hτ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hτ2 : |τ| ≤ ε₂ := hτ.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hτ3 : |τ| ≤ ε₃ := hτ.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hp1 := h1 s ⟨hs0, hs1⟩ τ hτ1
  refine ⟨hp1.1.1.1.1, hp1.1.1.1.2, hp1.1.1.2, hp1.1.2,
    fun h38 => h2 s ⟨hs0, h38⟩ τ hτ2,
    fun h316 h38 => (h3 s ⟨h316, h38⟩ τ hτ3).le,
    fun β hβ hEq => hp1.2 ⟨β, abs_le.mp hβ, hEq.symm⟩⟩

/-- Normal-fiber thinning `λ_start(s)`: drops from `1` at `s = 0` to `lam0` on `s ≥ 1/32`. -/
def v5cUTurnLambda (lam0 s : ℝ) : ℝ :=
  (1 - Real.smoothTransition (s / (1 / 32))) + Real.smoothTransition (s / (1 / 32)) * lam0

lemma contDiff_v5cUTurnLambda (lam0 : ℝ) : ContDiff ℝ ∞ (v5cUTurnLambda lam0) :=
  (contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.div_const _))).add
    ((Real.smoothTransition.contDiff.comp (contDiff_id.div_const _)).mul contDiff_const)

lemma v5cUTurnLambda_zero (lam0 : ℝ) : v5cUTurnLambda lam0 0 = 1 := by
  unfold v5cUTurnLambda; rw [zero_div, Real.smoothTransition.zero_of_nonpos le_rfl]; ring

lemma v5cUTurnLambda_ge {lam0 s : ℝ} (hs : 1 / 32 ≤ s) : v5cUTurnLambda lam0 s = lam0 := by
  unfold v5cUTurnLambda
  rw [Real.smoothTransition.one_of_one_le ((one_le_div (by norm_num : (0 : ℝ) < 1 / 32)).mpr hs)]
  ring

lemma v5cUTurnLambda_pos {lam0 s : ℝ} (hlam0 : 0 < lam0) : 0 < v5cUTurnLambda lam0 s := by
  have hb0 := Real.smoothTransition.nonneg (s / (1 / 32))
  have hb1 := Real.smoothTransition.le_one (s / (1 / 32))
  unfold v5cUTurnLambda
  by_cases ht : Real.smoothTransition (s / (1 / 32)) = 0
  · rw [ht]; norm_num
  · have hpos : 0 < Real.smoothTransition (s / (1 / 32)) := lt_of_le_of_ne hb0 (Ne.symm ht)
    have h2 : 0 < Real.smoothTransition (s / (1 / 32)) * lam0 := mul_pos hpos hlam0
    linarith

/-- Full 2D U-turn map `(s, w₁) ↦ (X, Y)`. -/
def v5cUTurnXY (h δ₂ lam0 s w₁ : ℝ) : ℝ × ℝ :=
  v5cUTurnG h δ₂ s (v5cUTurnLambda lam0 s * w₁)

lemma contDiff_v5cUTurnXY (h δ₂ lam0 : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => v5cUTurnXY h δ₂ lam0 p.1 p.2) :=
  (contDiff_v5cUTurnG h δ₂).comp
    (contDiff_fst.prodMk (((contDiff_v5cUTurnLambda lam0).comp contDiff_fst).mul contDiff_snd))

/-- **4D Localized Outward A-Cap U-Turn Map (`v5cUTurnExt4D`)**. -/
def v5cUTurnExt4D (h δ₂ lam0 : ℝ) (z : Euc4) : Euc4 :=
  euc2ProdToEuc4
    (((1 + (v5cUTurnXY h δ₂ lam0 ((1 - ‖euc4FstCLM z‖) / δ₂) (euc4SndCLM z 1)).1) / ‖euc4FstCLM z‖) •
      swarmDiskShift2D (-euc4FstCLM z),
     (1 + (v5cUTurnXY h δ₂ lam0 ((1 - ‖euc4FstCLM z‖) / δ₂) (euc4SndCLM z 1)).2) •
      rotAngle2D (swarmShiftAngle (euc4SndCLM z 0 / 8)) torusBaseE0)

private lemma v5c_contDiff_rotAngle2D_base :
    ContDiff ℝ ∞ (fun t : ℝ => rotAngle2D t torusBaseE0) := by
  have hEq : (fun t : ℝ => rotAngle2D t torusBaseE0) =
      fun t => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.cos t, Real.sin t] := by
    funext t; ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0]
  rw [hEq]
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i; exact Real.contDiff_cos; exact Real.contDiff_sin

private lemma v5c_contDiffOn_norm_fst :
    ContDiffOn ℝ ∞ (fun q : Euc4 => ‖euc4FstCLM q‖) {z : Euc4 | 0 < ‖euc4FstCLM z‖} := by
  have hr_eq : (fun q : Euc4 => ‖euc4FstCLM q‖) =
      fun q => Real.sqrt ((euc4FstCLM q 0) ^ 2 + (euc4FstCLM q 1) ^ 2) := by
    funext q
    have hsq := EuclideanSpace.norm_sq_eq (euc4FstCLM q)
    rw [Fin.sum_univ_two] at hsq
    simp only [Real.norm_eq_abs, sq_abs] at hsq
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  rw [hr_eq]
  have h0 : ContDiff ℝ ∞ (fun q : Euc4 => euc4FstCLM q 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp euc4FstCLM.contDiff
  have h1 : ContDiff ℝ ∞ (fun q : Euc4 => euc4FstCLM q 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp euc4FstCLM.contDiff
  refine ((h0.pow 2).add (h1.pow 2)).contDiffOn.sqrt fun z hz => ?_
  have hsq := EuclideanSpace.norm_sq_eq (euc4FstCLM z)
  rw [Fin.sum_univ_two] at hsq
  simp only [Real.norm_eq_abs, sq_abs] at hsq
  have hp : 0 < ‖euc4FstCLM z‖ ^ 2 := sq_pos_of_pos hz
  linarith

private lemma contDiffOn_v5cUTurnExt4D_general {F : ℝ × ℝ → ℝ × ℝ} (hF : ContDiff ℝ ∞ F) (δ₂ : ℝ) :
    ContDiffOn ℝ ∞ (fun z : Euc4 =>
      euc2ProdToEuc4
        (((1 + (F ((1 - ‖euc4FstCLM z‖) / δ₂, euc4SndCLM z 1)).1) / ‖euc4FstCLM z‖) •
          swarmDiskShift2D (-euc4FstCLM z),
         (1 + (F ((1 - ‖euc4FstCLM z‖) / δ₂, euc4SndCLM z 1)).2) •
          rotAngle2D (swarmShiftAngle (euc4SndCLM z 0 / 8)) torusBaseE0))
      {z : Euc4 | 0 < ‖euc4FstCLM z‖} := by
  have hr : ContDiffOn ℝ ∞ (fun q : Euc4 => ‖euc4FstCLM q‖) {z : Euc4 | 0 < ‖euc4FstCLM z‖} :=
    v5c_contDiffOn_norm_fst
  have hs : ContDiffOn ℝ ∞ (fun q : Euc4 => (1 - ‖euc4FstCLM q‖) / δ₂) {z : Euc4 | 0 < ‖euc4FstCLM z‖} :=
    (contDiffOn_const.sub hr).div_const δ₂
  have hw0 : ContDiff ℝ ∞ (fun q : Euc4 => euc4SndCLM q 0 / 8) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp euc4SndCLM.contDiff).div_const 8
  have hw1 : ContDiff ℝ ∞ (fun q : Euc4 => euc4SndCLM q 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp euc4SndCLM.contDiff
  have hxy : ContDiffOn ℝ ∞ (fun q : Euc4 =>
      F ((1 - ‖euc4FstCLM q‖) / δ₂, euc4SndCLM q 1)) {z : Euc4 | 0 < ‖euc4FstCLM z‖} :=
    hF.comp_contDiffOn (hs.prodMk hw1.contDiffOn)
  have hfst_sc : ContDiffOn ℝ ∞ (fun q : Euc4 =>
      (1 + (F ((1 - ‖euc4FstCLM q‖) / δ₂, euc4SndCLM q 1)).1) / ‖euc4FstCLM q‖)
      {z : Euc4 | 0 < ‖euc4FstCLM z‖} :=
    (contDiffOn_const.add (contDiff_fst.comp_contDiffOn hxy)).div hr fun _ hz => ne_of_gt hz
  have hsnd_sc : ContDiffOn ℝ ∞ (fun q : Euc4 =>
      1 + (F ((1 - ‖euc4FstCLM q‖) / δ₂, euc4SndCLM q 1)).2)
      {z : Euc4 | 0 < ‖euc4FstCLM z‖} :=
    contDiffOn_const.add (contDiff_snd.comp_contDiffOn hxy)
  have hshift : ContDiff ℝ ∞ (fun q : Euc4 => swarmDiskShift2D (-euc4FstCLM q)) :=
    contDiff_swarmDiskShift2D.comp euc4FstCLM.contDiff.neg
  have hrot : ContDiff ℝ ∞ (fun q : Euc4 => rotAngle2D (swarmShiftAngle (euc4SndCLM q 0 / 8)) torusBaseE0) :=
    v5c_contDiff_rotAngle2D_base.comp (contDiff_swarmShiftAngle.comp hw0)
  exact euc2ProdToEuc4CLM.contDiff.comp_contDiffOn
    ((hfst_sc.smul hshift.contDiffOn).prodMk (hsnd_sc.smul hrot.contDiffOn))

lemma contDiffOn_v5cUTurnExt4D (h δ₂ lam0 : ℝ) :
    ContDiffOn ℝ ∞ (v5cUTurnExt4D h δ₂ lam0) {z : Euc4 | 0 < ‖euc4FstCLM z‖} :=
  contDiffOn_v5cUTurnExt4D_general (contDiff_v5cUTurnXY h δ₂ lam0) δ₂

lemma v5cUTurnExt4D_eq_on_boundary {h δ₂ lam0 : ℝ}
    {z : Euc4} (hz : ‖euc4FstCLM z‖ = 1) :
    v5cUTurnExt4D h δ₂ lam0 z = swarmMeridianAExt z := by
  unfold v5cUTurnExt4D swarmMeridianAExt v5cUTurnXY v5cUTurnG
  dsimp only
  rw [hz, sub_self, zero_div, v5cUTurnLambda_zero, one_mul, div_one]
  have hc1 : v5cUTurnChi1 0 = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by norm_num))
  have hρ0 : v5cUTurnRho h δ₂ 0 = SwarmV5Geom.cliffR0 := by
    rw [v5cUTurnRho_eq_linear (by norm_num)]; ring
  rw [hc1, hρ0]
  have hmul : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
    rw [← mul_div_assoc, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hcos : SwarmV5Geom.cliffR0 * Real.cos (Real.pi / 4 - euc4SndCLM z 1 / 8) =
      (Real.cos (euc4SndCLM z 1 / 8) + Real.sin (euc4SndCLM z 1 / 8)) / 64 := by
    rw [v5c_cliffR0_eq, Real.cos_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
    calc Real.sqrt 2 / 64 * (Real.sqrt 2 / 2 * Real.cos (euc4SndCLM z 1 / 8) +
            Real.sqrt 2 / 2 * Real.sin (euc4SndCLM z 1 / 8))
        = (Real.sqrt 2 * (Real.sqrt 2 / 2)) * (Real.cos (euc4SndCLM z 1 / 8) + Real.sin (euc4SndCLM z 1 / 8)) / 64 := by ring
      _ = _ := by rw [hmul, one_mul]
  have hsin : SwarmV5Geom.cliffR0 * Real.sin (Real.pi / 4 - euc4SndCLM z 1 / 8) =
      (Real.cos (euc4SndCLM z 1 / 8) - Real.sin (euc4SndCLM z 1 / 8)) / 64 := by
    rw [v5c_cliffR0_eq, Real.sin_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
    calc Real.sqrt 2 / 64 * (Real.sqrt 2 / 2 * Real.cos (euc4SndCLM z 1 / 8) -
            Real.sqrt 2 / 2 * Real.sin (euc4SndCLM z 1 / 8))
        = (Real.sqrt 2 * (Real.sqrt 2 / 2)) * (Real.cos (euc4SndCLM z 1 / 8) - Real.sin (euc4SndCLM z 1 / 8)) / 64 := by ring
      _ = _ := by rw [hmul, one_mul]
  simp only [sub_zero, one_mul, zero_mul, add_zero, hcos, hsin]

lemma v5cUTurnExt4D_eq_on_inner {h δ₂ lam0 : ℝ} (hδ0 : 0 < δ₂) (hδ1 : δ₂ ≤ 1 / 1024)
    {z : Euc4} (hr_lo : 1 - δ₂ ≤ ‖euc4FstCLM z‖) (hr_hi : ‖euc4FstCLM z‖ ≤ 1 - 15 * δ₂ / 16) :
    v5cUTurnExt4D h δ₂ lam0 z =
      swarmMeridianAExt (euc2ProdToEuc4 (euc4FstCLM z,
        (WithLp.toLp 2 ![euc4SndCLM z 0, -(lam0 * euc4SndCLM z 1)] : Euc 2))) := by
  have hr_pos : 0 < ‖euc4FstCLM z‖ := by linarith
  have hs_ge : 15 / 16 ≤ (1 - ‖euc4FstCLM z‖) / δ₂ := (le_div_iff₀ hδ0).mpr (by linarith)
  have hc1 : v5cUTurnChi1 ((1 - ‖euc4FstCLM z‖) / δ₂) = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div (by norm_num : (0 : ℝ) < 1 / 32)).mpr (by linarith))
  have hc2 : v5cUTurnChi2 ((1 - ‖euc4FstCLM z‖) / δ₂) = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div (by norm_num : (0 : ℝ) < 1 / 16)).mpr (by linarith))
  have hlam : v5cUTurnLambda lam0 ((1 - ‖euc4FstCLM z‖) / δ₂) = lam0 := v5cUTurnLambda_ge (by linarith)
  have hr_eq : 1 - δ₂ * ((1 - ‖euc4FstCLM z‖) / δ₂) = ‖euc4FstCLM z‖ := by
    rw [mul_div_cancel₀ _ hδ0.ne']; ring
  unfold v5cUTurnExt4D swarmMeridianAExt v5cUTurnXY v5cUTurnG
  dsimp only
  rw [hc1, hc2, hlam, hr_eq, euc4FstCLM_euc2ProdToEuc4, euc4SndCLM_euc2ProdToEuc4]
  simp only [sub_self, zero_mul, zero_add, one_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    neg_div, Real.cos_neg, Real.sin_neg]
  apply congrArg euc2ProdToEuc4
  refine Prod.ext ?_ ?_
  · apply congrArg (· • swarmDiskShift2D (-euc4FstCLM z))
    have h1 : 1 + (‖euc4FstCLM z‖ * (1 + (Real.cos (lam0 * euc4SndCLM z 1 / 8) - Real.sin (lam0 * euc4SndCLM z 1 / 8)) / 64) - 1) =
        ‖euc4FstCLM z‖ * (1 + (Real.cos (lam0 * euc4SndCLM z 1 / 8) - Real.sin (lam0 * euc4SndCLM z 1 / 8)) / 64) := by ring
    rw [h1, mul_div_cancel_left₀ _ hr_pos.ne']; ring
  · apply congrArg (· • rotAngle2D (swarmShiftAngle (euc4SndCLM z 0 / 8)) torusBaseE0); ring

end UTurn2DRibbon

#print axioms v5c_exists_uturn_lam0
#print axioms v5cUTurnExt4D_eq_on_inner

end SwarmV5Close

end Poincare4DModern.Core
