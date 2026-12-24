/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1SigmaGraphB1_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Step 1 Slice A3b: 2D Radial-Squeeze Graph Inversion (`SwFinal_99B_Step1SigmaGraphB_4D`)
Zero-`SwFinal_99B`-dependency 2D graph inversion `s1sg_2d_graphInv_of_radialSqueeze`:
constructs global `C^∞` graph functions `g₁, g₃` (`|g₁|, |g₃| ≤ ε_g`) with BOTH exact
existence AND exact uniqueness on the collar `|s₁| ≤ 11/64, 1 - δ_col ≤ r ≤ 1`. -/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section SigmaGraphEucB

/-- **Theorem 3 (`s1sg_2d_graphInv_of_radialSqueeze`)**:
Produces collar radius `δ_col` and squeeze cap `s_cap` such that for ANY `0 < s_sq ≤ s_cap`,
`swAlphaBody07_radialSqueeze2D` yields global `C^∞` graph functions `g₁, g₃` (`|g₁|, |g₃| ≤ ε_g`)
giving BOTH exact graph parametrization on `|w₀| ≤ 5/32, 1 ≤ w₂ ≤ 47/32` AND uniqueness on the
entire collar `|s₁| ≤ 11/64, 1 - δ_col ≤ r ≤ 1`. -/
theorem s1sg_2d_graphInv_of_radialSqueeze
    {c₁ δ_r ε_g : ℝ} (hδr0 : 0 < δ_r) (hεg0 : 0 < ε_g)
    (h_core : Euc 2 → Euc4)
    (h_cd : ContDiffOn ℝ ∞ h_core {q : Euc 2 | |q 0| < 3 / 16 ∧ |q 1 - 1| < δ_r})
    (h_bdy : ∀ s₁ : ℝ, |s₁| < 3 / 16 → h_core (WithLp.toLp 2 ![s₁, 1]) = WithLp.toLp 2 ![s₁, c₁, 1, 0])
    (h_cr_pos : ∀ s₁ : ℝ, |s₁| ≤ 23 / 128 → 0 < -(deriv (fun r : ℝ => h_core (WithLp.toLp 2 ![s₁, r]) 2) 1)) :
    ∃ (δ_col s_cap : ℝ), 0 < δ_col ∧ δ_col < δ_r ∧ 0 < s_cap ∧ s_cap ≤ 1 / 2 ∧
      ∀ {s_sq : ℝ}, 0 < s_sq → s_sq ≤ s_cap →
        ∃ (ρ_sh : SmoothEucDiffeo 2) (g₁ g₃ : ℝ × ℝ → ℝ),
          (∀ v : Euc 2, ‖ρ_sh.toEquiv v‖ = swAlphaBody07RadProf s_sq ‖v‖) ∧
          (∀ v : Euc 2, ‖v‖ ≤ 1 / 2 → ρ_sh.toEquiv v = v) ∧
          (∀ (r : ℝ) (u : Euc 2), 3 / 4 ≤ r → ‖u‖ = 1 →
            ρ_sh.toEquiv (r • u) = (1 + s_sq * (r - 1)) • u) ∧
          (∀ v : Euc 2, ‖ρ_sh.toEquiv v‖ ≤ 1 ↔ ‖v‖ ≤ 1) ∧
          (∀ v : Euc 2, ‖v‖ < 2 → ‖ρ_sh.toEquiv v‖ < 1 + s_sq) ∧
          ContDiff ℝ ∞ g₁ ∧ ContDiff ℝ ∞ g₃ ∧
          (∀ p, |g₁ p| ≤ ε_g) ∧ (∀ p, |g₃ p| ≤ ε_g) ∧
          (∀ w₀ w₂ : ℝ, |w₀| ≤ 5 / 32 → 1 ≤ w₂ → w₂ ≤ 47 / 32 →
            ∃ s₁ r : ℝ, |s₁| ≤ 11 / 64 ∧ 1 - δ_col ≤ r ∧ r ≤ 1 ∧
              euc2ProdToEuc4 (euc4FstCLM (h_core (WithLp.toLp 2 ![s₁, r])),
                ρ_sh.toEquiv.symm (euc4SndCLM (h_core (WithLp.toLp 2 ![s₁, r])))) =
              WithLp.toLp 2 ![w₀, c₁ + g₁ (w₀, w₂), w₂, g₃ (w₀, w₂)]) ∧
          (∀ (s₁ r : ℝ) (w : Euc4), |s₁| ≤ 11 / 64 → 1 - δ_col ≤ r → r ≤ 1 →
            euc2ProdToEuc4 (euc4FstCLM w, ρ_sh.toEquiv (euc4SndCLM w)) = h_core (WithLp.toLp 2 ![s₁, r]) →
            |w 0| ≤ 5 / 32 → 1 ≤ w 2 → w 2 ≤ 47 / 32 → ‖euc4SndCLM w‖ < 2 →
            w 1 = c₁ + g₁ (w 0, w 2) ∧ w 3 = g₃ (w 0, w 2)) ∧
          (∀ s₁ r : ℝ, |s₁| ≤ 11 / 64 → 1 - δ_col ≤ r → r ≤ 1 → 1 ≤ h_core (WithLp.toLp 2 ![s₁, r]) 2) := by
  classical
  let c_r : ℝ → ℝ := fun s₁ => -(deriv (fun r : ℝ => h_core (WithLp.toLp 2 ![s₁, r]) 2) 1)
  obtain ⟨c_min, c_max, M_all, R_τ, δ_τ, M_b1, δ_col, s_cap, u_of, c_lin,
    hcmin0, hcmax1, hMall1, hRτ_eq, hδτ0, hδτ_half, hMb10, hMb1_bd, hδcol0, hδcol_r, hscap0, hscap_half,
    hu_cd, hclin_cd, hclin_eq, hclin_ge, hcr_bd, hu_left, h2_ge, hMain⟩ :=
    s1sg_2d_Wraw_deriv_bounds hδr0 hεg0 h_core h_cd h_bdy h_cr_pos
  have hRτ0 : 0 < R_τ := by rw [hRτ_eq]; exact div_pos (by norm_num) hcmin0
  let R_ext : ℝ := R_τ + δ_τ
  have hRext0 : 0 < R_ext := add_pos hRτ0 hδτ0
  let Ω : Set (Euc 2) := {q : Euc 2 | |q 0| < 3 / 16 ∧ |q 1 - 1| < δ_r}
  have hΩ_open : IsOpen Ω :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
      (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.sub continuous_const).abs continuous_const)
  let mk2 (s r : ℝ) : Euc 2 := WithLp.toLp 2 ![s, r]
  have hmk2_cd : ContDiff ℝ ∞ (fun p : ℝ × ℝ => mk2 p.1 p.2) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.contDiff.comp
      (contDiff_pi.mpr fun i => by fin_cases i; exact contDiff_fst; exact contDiff_snd)
  refine ⟨δ_col, s_cap, hδcol0, hδcol_r, hscap0, hscap_half, ?_⟩
  intro s_sq hsq0 hsq_le
  obtain ⟨hsq_dcol, ρ_sh, hρ_n, hρ_id, hρ_lin, hρ_le1, hρ_lt2, hW⟩ := hMain hsq0 hsq_le
  let W_raw : ℝ → ℝ → ℝ := fun w₀ τ =>
    (ρ_sh.toEquiv.symm (euc4SndCLM (h_core (mk2 (u_of (w₀, 1 - s_sq * τ)) (1 - s_sq * τ))))) 0
  let χ_1 (z : Euc4) : ℝ :=
    swBBPushPlateau1D (5 / 32 + 1 / 256) (5 / 32 + 1 / 128) (z 0) * swV3BGlue04Bump1D 0 R_τ δ_τ (z 1)
  have hproj (k : Fin 4) : ContDiff ℝ ∞ (fun z : Euc4 => z k) := (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  have hχ1_cd : ContDiff ℝ ∞ χ_1 :=
    ((swBBPushPlateau1D_contDiff _ _).comp (hproj 0)).mul ((swV3BGlue04Bump1D_contDiff _ _ _).comp (hproj 1))
  let F_T1 : Euc4 → Euc4 := fun z =>
    WithLp.toLp 2 ![z 0, (1 + c_lin (z 0) * z 1) + χ_1 z * (W_raw (z 0) (z 1) - (1 + c_lin (z 0) * z 1)), z 2, z 3]
  have hFT1_cd : ContDiff ℝ ∞ F_T1 := by
    have hlin_cd : ContDiff ℝ ∞ (fun z : Euc4 => 1 + c_lin (z 0) * z 1) :=
      contDiff_const.add ((hclin_cd.comp (hproj 0)).mul (hproj 1))
    have h1_cd : ContDiff ℝ ∞ (fun z : Euc4 => χ_1 z * (W_raw (z 0) (z 1) - (1 + c_lin (z 0) * z 1))) := by
      rw [contDiff_iff_contDiffAt]; intro z
      by_cases hz : |u_of (z 0, 1 - s_sq * z 1)| < 3 / 16 ∧ |(1 - s_sq * z 1) - 1| < δ_r
      · have harg : ContDiff ℝ ∞ (fun w : Euc4 => mk2 (u_of (w 0, 1 - s_sq * w 1)) (1 - s_sq * w 1)) :=
          hmk2_cd.comp ((hu_cd.comp ((hproj 0).prodMk (contDiff_const.sub (contDiff_const.mul (hproj 1))))).prodMk
            (contDiff_const.sub (contDiff_const.mul (hproj 1))))
        have hW_at : ContDiffAt ℝ ∞ (fun w : Euc4 => W_raw (w 0) (w 1)) z :=
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.comp _
            (ρ_sh.contDiff_invFun.contDiffAt.comp _ (euc4SndCLM.contDiff.contDiffAt.comp _
              ((h_cd.contDiffAt (hΩ_open.mem_nhds hz)).comp z harg.contDiffAt))))
        exact hχ1_cd.contDiffAt.mul (hW_at.sub hlin_cd.contDiffAt)
      · have hnot : 5 / 32 + 1 / 128 < |z 0| ∨ z 1 < -δ_τ ∨ R_ext < z 1 := by
          by_contra h; push Not at h
          have hG := hW (z 0) (z 1) h.1 h.2.1 h.2.2
          exact hz ⟨hG.2.1.trans_lt (by norm_num), hG.1.trans_lt (by linarith [hδcol_r])⟩
        have hzero : (fun w : Euc4 => χ_1 w * (W_raw (w 0) (w 1) - (1 + c_lin (w 0) * w 1))) =ᶠ[nhds z] fun _ => (0 : ℝ) := by
          rcases hnot with h | h | h
          · filter_upwards [(isOpen_lt continuous_const (hproj 0).continuous.abs).mem_nhds h] with w hw
            dsimp only [χ_1]
            rw [swBBPushPlateau1D_zero_of_ge (a := 5 / 32 + 1 / 256) (b := 5 / 32 + 1 / 128) (by norm_num) (by norm_num)
              (show (5 / 32 + 1 / 128 : ℝ) ≤ |w 0| from hw.le)]; ring
          · filter_upwards [(isOpen_lt (hproj 1).continuous continuous_const).mem_nhds h] with w hw
            dsimp only [χ_1]
            rw [swV3BGlue04Bump1D_eq_zero (a := 0) (b := R_τ) (δ := δ_τ) hδτ0 (Or.inl (by linarith [show w 1 < -δ_τ from hw]))]; ring
          · filter_upwards [(isOpen_lt continuous_const (hproj 1).continuous).mem_nhds h] with w hw
            dsimp only [χ_1]
            rw [swV3BGlue04Bump1D_eq_zero (a := 0) (b := R_τ) (δ := δ_τ) hδτ0 (Or.inr (by linarith [show R_ext < w 1 from hw]))]; ring
        exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hzero
    exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.contDiff.comp (contDiff_pi.mpr fun i => by
      fin_cases i; exact hproj 0; exact hlin_cd.add h1_cd; exact hproj 2; exact hproj 3)
  have hFT1_oth (z : Euc4) (k : Fin 4) (hk : k ≠ 1) : F_T1 z k = z k := by fin_cases k <;> first | rfl | exact (hk rfl).elim
  have hFT1_der (z : Euc4) : c_min / 2 ≤ deriv (fun t : ℝ => F_T1 (z + t • EuclideanSpace.single 1 (1 : ℝ)) 1) 0 := by
    by_cases hz : |z 0| ≤ 5 / 32 + 1 / 128 ∧ -δ_τ ≤ z 1 ∧ z 1 ≤ R_ext
    · have hG := hW (z 0) (z 1) hz.1 hz.2.1 hz.2.2
      have hcl : c_lin (z 0) = c_r (z 0) := hclin_eq (z 0) (hz.1.trans (by norm_num))
      let b0 : ℝ := swBBPushPlateau1D (5 / 32 + 1 / 256) (5 / 32 + 1 / 128) (z 0)
      have hb0 : 0 ≤ b0 ∧ b0 ≤ 1 := swBBPushPlateau1D_bounds _ _ _
      have hb1 : 0 ≤ swV3BGlue04Bump1D 0 R_τ δ_τ (z 1) ∧ swV3BGlue04Bump1D 0 R_τ δ_τ (z 1) ≤ 1 := swV3BGlue04Bump1D_bounds _ _ _ _
      have hEq : (fun t : ℝ => F_T1 (z + t • EuclideanSpace.single 1 (1 : ℝ)) 1) =
          fun t : ℝ => (1 + c_r (z 0) * (z 1 + t)) + (b0 * swV3BGlue04Bump1D 0 R_τ δ_τ (z 1 + t)) *
            (W_raw (z 0) (z 1 + t) - (1 + c_r (z 0) * (z 1 + t))) := by
        funext t; change (1 + c_lin (z 0 + t * 0) * (z 1 + t * 1)) +
          (swBBPushPlateau1D (5 / 32 + 1 / 256) (5 / 32 + 1 / 128) (z 0 + t * 0) *
            swV3BGlue04Bump1D 0 R_τ δ_τ (z 1 + t * 1)) *
          (W_raw (z 0 + t * 0) (z 1 + t * 1) - (1 + c_lin (z 0 + t * 0) * (z 1 + t * 1))) = _
        simp only [mul_zero, add_zero, mul_one, hcl, b0]
      rw [hEq]
      have hd_t : HasDerivAt (fun t : ℝ => z 1 + t) 1 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_add (z 1)
      have hd_lin : HasDerivAt (fun t : ℝ => 1 + c_r (z 0) * (z 1 + t)) (c_r (z 0)) 0 := by
        simpa using (hd_t.const_mul (c_r (z 0))).const_add (1 : ℝ)
      have hd_b1 : HasDerivAt (fun t : ℝ => swV3BGlue04Bump1D 0 R_τ δ_τ (z 1 + t))
          (deriv (swV3BGlue04Bump1D 0 R_τ δ_τ) (z 1)) 0 := by
        have h : HasDerivAt (swV3BGlue04Bump1D 0 R_τ δ_τ)
            (deriv (swV3BGlue04Bump1D 0 R_τ δ_τ) (z 1 + 0)) (z 1 + 0) :=
          ((swV3BGlue04Bump1D_contDiff 0 R_τ δ_τ).differentiable (by simp) _).hasDerivAt
        simpa [Function.comp_def, add_zero] using h.comp (0 : ℝ) hd_t
      have hd_W : HasDerivAt (fun t : ℝ => W_raw (z 0) (z 1 + t)) (deriv (W_raw (z 0)) (z 1)) 0 := by
        have h : HasDerivAt (W_raw (z 0)) (deriv (W_raw (z 0)) (z 1 + 0)) (z 1 + 0) := by
          simpa [add_zero] using hG.2.2.2.2.2.1
        simpa [Function.comp_def, add_zero] using h.comp (0 : ℝ) hd_t
      have hder : deriv (fun t : ℝ => (1 + c_r (z 0) * (z 1 + t)) +
          (b0 * swV3BGlue04Bump1D 0 R_τ δ_τ (z 1 + t)) * (W_raw (z 0) (z 1 + t) - (1 + c_r (z 0) * (z 1 + t)))) 0 =
          c_r (z 0) + (b0 * deriv (swV3BGlue04Bump1D 0 R_τ δ_τ) (z 1) * (W_raw (z 0) (z 1 + 0) - (1 + c_r (z 0) * (z 1 + 0))) +
            b0 * swV3BGlue04Bump1D 0 R_τ δ_τ (z 1 + 0) * (deriv (W_raw (z 0)) (z 1) - c_r (z 0))) :=
        (hd_lin.add ((hd_b1.const_mul b0).mul (hd_W.sub hd_lin))).deriv
      rw [hder]; simp only [add_zero]
      have hz1_abs : |z 1| ≤ R_ext := abs_le.mpr ⟨by linarith [hRτ0, hz.2.1], hz.2.2⟩
      have ht1 : |b0 * deriv (swV3BGlue04Bump1D 0 R_τ δ_τ) (z 1) * (W_raw (z 0) (z 1) - (1 + c_r (z 0) * z 1))| ≤ c_min / 8 := by
        rw [abs_mul, abs_mul, abs_of_nonneg hb0.1]
        have h1 : |deriv (swV3BGlue04Bump1D 0 R_τ δ_τ) (z 1)| * |W_raw (z 0) (z 1) - (1 + c_r (z 0) * z 1)| ≤
            M_b1 * (c_min / (8 * (M_b1 * R_ext + 1)) * R_ext) := by
          have hW_bd : |W_raw (z 0) (z 1) - (1 + c_r (z 0) * z 1)| ≤ c_min / (8 * (M_b1 * R_ext + 1)) * R_ext :=
            hG.2.2.2.2.2.2.2.trans (mul_le_mul_of_nonneg_left hz1_abs (by positivity))
          exact mul_le_mul (hMb1_bd (z 1)) hW_bd (abs_nonneg _) hMb10.le
        have h2 : M_b1 * (c_min / (8 * (M_b1 * R_ext + 1)) * R_ext) ≤ c_min / 8 := by
          rw [show M_b1 * (c_min / (8 * (M_b1 * R_ext + 1)) * R_ext) = c_min * (M_b1 * R_ext) / (8 * (M_b1 * R_ext + 1)) by ring,
            div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [hcmin0, hMb10, hRext0]
        nlinarith [abs_nonneg (deriv (swV3BGlue04Bump1D 0 R_τ δ_τ) (z 1)), abs_nonneg (W_raw (z 0) (z 1) - (1 + c_r (z 0) * z 1))]
      have ht2 : |b0 * swV3BGlue04Bump1D 0 R_τ δ_τ (z 1) * (deriv (W_raw (z 0)) (z 1) - c_r (z 0))| ≤ c_min / 8 := by
        rw [abs_mul, abs_of_nonneg (mul_nonneg hb0.1 hb1.1)]
        have hle1 : b0 * swV3BGlue04Bump1D 0 R_τ δ_τ (z 1) ≤ 1 := by nlinarith
        have hdiv : c_min / (8 * (M_b1 * R_ext + 1)) ≤ c_min / 8 :=
          div_le_div_of_nonneg_left hcmin0.le (by norm_num) (by nlinarith [hMb10, hRext0])
        nlinarith [hG.2.2.2.2.2.2.1, abs_nonneg (deriv (W_raw (z 0)) (z 1) - c_r (z 0))]
      have hcr_ge := (hcr_bd (z 0) (hz.1.trans (by norm_num))).1
      linarith [(abs_le.mp ht1).1, (abs_le.mp ht2).1]
    · have hnot : 5 / 32 + 1 / 128 < |z 0| ∨ z 1 < -δ_τ ∨ R_ext < z 1 := by
        by_contra h; push Not at h; exact hz ⟨h.1, h.2.1, h.2.2⟩
      have hloc : (fun t : ℝ => F_T1 (z + t • EuclideanSpace.single 1 (1 : ℝ)) 1) =ᶠ[nhds 0]
          fun t : ℝ => 1 + c_lin (z 0) * (z 1 + t) := by
        rcases hnot with h | h | h
        · exact Filter.Eventually.of_forall fun t => by
            change (1 + c_lin (z 0 + t * 0) * (z 1 + t * 1)) +
              (swBBPushPlateau1D (5 / 32 + 1 / 256) (5 / 32 + 1 / 128) (z 0 + t * 0) * _) * _ = _
            rw [mul_zero, add_zero, mul_one,
              swBBPushPlateau1D_zero_of_ge (a := 5 / 32 + 1 / 256) (b := 5 / 32 + 1 / 128) (by norm_num) (by norm_num) h.le]; ring
        · filter_upwards [(isOpen_lt (continuous_const.add continuous_id) continuous_const).mem_nhds
            (by simpa using h : z 1 + 0 < -δ_τ)] with t ht
          change (1 + c_lin (z 0 + t * 0) * (z 1 + t * 1)) +
            (_ * swV3BGlue04Bump1D 0 R_τ δ_τ (z 1 + t * 1)) * _ = _
          rw [mul_zero, add_zero, mul_one,
            swV3BGlue04Bump1D_eq_zero (a := 0) (b := R_τ) (δ := δ_τ) hδτ0 (Or.inl (by linarith [show z 1 + t < -δ_τ from ht]))]; ring
        · filter_upwards [(isOpen_lt continuous_const (continuous_const.add continuous_id)).mem_nhds
            (by simpa using h : R_ext < z 1 + 0)] with t ht
          change (1 + c_lin (z 0 + t * 0) * (z 1 + t * 1)) +
            (_ * swV3BGlue04Bump1D 0 R_τ δ_τ (z 1 + t * 1)) * _ = _
          rw [mul_zero, add_zero, mul_one,
            swV3BGlue04Bump1D_eq_zero (a := 0) (b := R_τ) (δ := δ_τ) hδτ0 (Or.inr (by linarith [show R_ext < z 1 + t from ht]))]; ring
      have hd_lin : HasDerivAt (fun t : ℝ => 1 + c_lin (z 0) * (z 1 + t)) (c_lin (z 0)) 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).const_add (z 1)).const_mul (c_lin (z 0))).const_add (1 : ℝ)
      rw [hloc.deriv_eq, hd_lin.deriv]; linarith [hclin_ge (z 0)]
  obtain ⟨T₁, hT1_eq, hT1_cd, hT1_inv⟩ := swBBPush_fiberwise_euc4_diffeo 1 hFT1_cd hFT1_oth (half_pos hcmin0) hFT1_der
  let τ_of : ℝ × ℝ → ℝ := fun p => T₁.symm (WithLp.toLp 2 ![p.1, p.2, 0, 0]) 1
  have hτ_cd : ContDiff ℝ ∞ τ_of :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.comp (hT1_inv.comp
      ((EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.contDiff.comp
        (contDiff_pi.mpr fun i => by fin_cases i; exact contDiff_fst; exact contDiff_snd; exact contDiff_const; exact contDiff_const)))
  have hT1_on (w₀ τ : ℝ) (hw : |w₀| ≤ 5 / 32 + 1 / 256) (hτ1 : 0 ≤ τ) (hτ2 : τ ≤ R_τ) :
      T₁ (WithLp.toLp 2 ![w₀, τ, 0, 0]) = WithLp.toLp 2 ![w₀, W_raw w₀ τ, 0, 0] := by
    rw [hT1_eq]; ext k; fin_cases k
    · rfl
    · change (1 + c_lin w₀ * τ) + (swBBPushPlateau1D (5 / 32 + 1 / 256) (5 / 32 + 1 / 128) w₀ *
        swV3BGlue04Bump1D 0 R_τ δ_τ τ) * (W_raw w₀ τ - (1 + c_lin w₀ * τ)) = W_raw w₀ τ
      rw [swBBPushPlateau1D_one_of_le (a := 5 / 32 + 1 / 256) (b := 5 / 32 + 1 / 128) (by norm_num) (by norm_num) hw,
        swV3BGlue04Bump1D_eq_one (a := 0) (b := R_τ) (δ := δ_τ) hδτ0 hτ1 hτ2]; ring
    · rfl
    · rfl
  have hT1_symm_oth (w₀ w₂ : ℝ) : T₁.symm (WithLp.toLp 2 ![w₀, w₂, 0, 0]) = WithLp.toLp 2 ![w₀, τ_of (w₀, w₂), 0, 0] := by
    have hq := T₁.apply_symm_apply (WithLp.toLp 2 ![w₀, w₂, 0, 0]); rw [hT1_eq] at hq
    ext k; fin_cases k
    · simpa [F_T1] using congrArg (fun v : Euc4 => v 0) hq
    · rfl
    · simpa [F_T1] using congrArg (fun v : Euc4 => v 2) hq
    · simpa [F_T1] using congrArg (fun v : Euc4 => v 3) hq
  have hT1_mono (w₀ : ℝ) : StrictMono (fun τ : ℝ => T₁ (WithLp.toLp 2 ![w₀, τ, 0, 0]) 1) := by
    apply strictMono_of_deriv_pos; intro τ
    have hEq : (fun t : ℝ => T₁ (WithLp.toLp 2 ![w₀, t, 0, 0]) 1) =
        fun t : ℝ => F_T1 (WithLp.toLp 2 ![w₀, τ, 0, 0] + (t - τ) • EuclideanSpace.single 1 (1 : ℝ)) 1 := by
      funext t; rw [hT1_eq]; apply congrArg (fun v : Euc4 => F_T1 v 1); ext i; fin_cases i <;> simp [EuclideanSpace.single]
    rw [hEq]
    have hd : HasDerivAt (fun t : ℝ => F_T1 (WithLp.toLp 2 ![w₀, τ, 0, 0] + t • EuclideanSpace.single 1 (1 : ℝ)) 1)
        (deriv (fun t : ℝ => F_T1 (WithLp.toLp 2 ![w₀, τ, 0, 0] + t • EuclideanSpace.single 1 (1 : ℝ)) 1) 0) 0 := by
      have hcd : ContDiff ℝ ∞ (fun t : ℝ => F_T1 (WithLp.toLp 2 ![w₀, τ, 0, 0] + t • EuclideanSpace.single 1 (1 : ℝ)) 1) :=
        (hproj 1).comp (hFT1_cd.comp (contDiff_const.add (contDiff_id.smul contDiff_const)))
      exact (hcd.differentiable (by simp) 0).hasDerivAt
    have hsub : HasDerivAt (fun t : ℝ => t - τ) 1 τ := by simpa using (hasDerivAt_id τ).sub_const τ
    have hd0 : HasDerivAt (fun t : ℝ => F_T1 (WithLp.toLp 2 ![w₀, τ, 0, 0] + t • EuclideanSpace.single 1 (1 : ℝ)) 1)
        (deriv (fun t : ℝ => F_T1 (WithLp.toLp 2 ![w₀, τ, 0, 0] + t • EuclideanSpace.single 1 (1 : ℝ)) 1) 0) (τ - τ) := by
      simpa [sub_self] using hd
    have hcomp := HasDerivAt.comp (h := fun t : ℝ => t - τ) τ hd0 hsub
    rw [show deriv (fun t : ℝ => F_T1 (WithLp.toLp 2 ![w₀, τ, 0, 0] + (t - τ) • EuclideanSpace.single 1 (1 : ℝ)) 1) τ =
      deriv (fun t : ℝ => F_T1 (WithLp.toLp 2 ![w₀, τ, 0, 0] + t • EuclideanSpace.single 1 (1 : ℝ)) 1) 0 by
      simpa [Function.comp_def, mul_one] using hcomp.deriv]
    exact lt_of_lt_of_le (half_pos hcmin0) (hFT1_der _)
  let δ_w2 : ℝ := min (1 / 64) (c_min * δ_τ / 2)
  have hδw2_0 : 0 < δ_w2 := lt_min (by norm_num) (by positivity)
  have hτ_range (w₀ w₂ : ℝ) (hw : |w₀| ≤ 5 / 32 + 1 / 256) (hlo : 1 - δ_w2 ≤ w₂) (hhi : w₂ ≤ 47 / 32 + δ_w2) :
      -δ_τ ≤ τ_of (w₀, w₂) ∧ τ_of (w₀, w₂) ≤ R_τ := by
    have hval : T₁ (WithLp.toLp 2 ![w₀, τ_of (w₀, w₂), 0, 0]) 1 = w₂ := by
      rw [← hT1_symm_oth]; exact congrArg (fun v : Euc4 => v 1) (T₁.apply_symm_apply _)
    have hLo : T₁ (WithLp.toLp 2 ![w₀, -δ_τ, 0, 0]) 1 ≤ w₂ := by
      rw [hT1_eq]; change (1 + c_lin w₀ * (-δ_τ)) + (_ * swV3BGlue04Bump1D 0 R_τ δ_τ (-δ_τ)) * _ ≤ w₂
      rw [swV3BGlue04Bump1D_eq_zero (a := 0) (b := R_τ) (δ := δ_τ) hδτ0 (Or.inl (by linarith))]
      have h1 : δ_w2 ≤ c_min * δ_τ / 2 := min_le_right _ _
      nlinarith [hclin_ge w₀, hδτ0]
    have hHi : w₂ ≤ T₁ (WithLp.toLp 2 ![w₀, R_τ, 0, 0]) 1 := by
      rw [hT1_on w₀ R_τ hw hRτ0.le le_rfl]
      change w₂ ≤ W_raw w₀ R_τ
      have hG := hW w₀ R_τ (hw.trans (by norm_num)) (by linarith [hδτ0, hRτ0]) (by linarith [hδτ0])
      have hcr := (hcr_bd w₀ (hw.trans (by norm_num))).1
      have hcrR : 2 ≤ c_r w₀ * R_τ := by
        rw [hRτ_eq]; calc (2 : ℝ) = c_min * (2 / c_min) := by field_simp [hcmin0.ne']
          _ ≤ c_r w₀ * (2 / c_min) := mul_le_mul_of_nonneg_right hcr (by positivity)
      have herr : c_min / (8 * (M_b1 * (R_τ + δ_τ) + 1)) * |R_τ| ≤ 1 / 4 := by
        rw [abs_of_pos hRτ0, hRτ_eq]
        have hEq : c_min / (8 * (M_b1 * (2 / c_min + δ_τ) + 1)) * (2 / c_min) = 1 / (4 * (M_b1 * (2 / c_min + δ_τ) + 1)) := by
          field_simp [hcmin0.ne']; ring
        rw [hEq, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [hMb10, hcmin0, hδτ0, div_pos (by norm_num : (0 : ℝ) < 2) hcmin0]
      have h1 : δ_w2 ≤ 1 / 64 := min_le_left _ _
      linarith [(abs_le.mp hG.2.2.2.2.2.2.2).1]
    exact ⟨(hT1_mono w₀).le_iff_le.mp (by rw [hval]; exact hLo), (hT1_mono w₀).le_iff_le.mp (by rw [hval]; exact hHi)⟩
  have hτ_nonneg (w₀ w₂ : ℝ) (hw : |w₀| ≤ 5 / 32 + 1 / 256) (hlo : 1 ≤ w₂) : 0 ≤ τ_of (w₀, w₂) := by
    have hval : T₁ (WithLp.toLp 2 ![w₀, τ_of (w₀, w₂), 0, 0]) 1 = w₂ := by
      rw [← hT1_symm_oth]; exact congrArg (fun v : Euc4 => v 1) (T₁.apply_symm_apply _)
    have h0 : T₁ (WithLp.toLp 2 ![w₀, 0, 0, 0]) 1 = 1 := by
      rw [hT1_on w₀ 0 hw le_rfl hRτ0.le]
      have hG := hW w₀ 0 (hw.trans (by norm_num)) (by linarith [hδτ0]) hRext0.le
      have h1 : |W_raw w₀ 0 - 1| ≤ 0 := by simpa [W_raw] using hG.2.2.2.2.2.2.2
      change W_raw w₀ 0 = 1; linarith [(abs_le.mp h1).1, (abs_le.mp h1).2]
    exact (hT1_mono w₀).le_iff_le.mp (by rw [h0, hval]; exact hlo)
  let β_g (p : ℝ × ℝ) : ℝ := swBBPushPlateau1D (5 / 32) (5 / 32 + 1 / 256) p.1 * swV3BGlue04Bump1D 1 (47 / 32) δ_w2 p.2
  have hβg_cd : ContDiff ℝ ∞ β_g :=
    ((swBBPushPlateau1D_contDiff _ _).comp contDiff_fst).mul ((swV3BGlue04Bump1D_contDiff _ _ _).comp contDiff_snd)
  have hβg_bd (p : ℝ × ℝ) : 0 ≤ β_g p ∧ β_g p ≤ 1 := by
    have a := swBBPushPlateau1D_bounds (5 / 32) (5 / 32 + 1 / 256) p.1
    have b := swV3BGlue04Bump1D_bounds 1 (47 / 32) δ_w2 p.2
    dsimp only [β_g]; exact ⟨mul_nonneg a.1 b.1, by nlinarith⟩
  let q_of (p : ℝ × ℝ) : Euc 2 := mk2 (u_of (p.1, 1 - s_sq * τ_of p)) (1 - s_sq * τ_of p)
  have hq_cd : ContDiff ℝ ∞ q_of :=
    hmk2_cd.comp ((hu_cd.comp (contDiff_fst.prodMk (contDiff_const.sub (contDiff_const.mul hτ_cd)))).prodMk
      (contDiff_const.sub (contDiff_const.mul hτ_cd)))
  let g₁ (p : ℝ × ℝ) : ℝ := β_g p * (h_core (q_of p) 1 - c₁)
  let g₃ (p : ℝ × ℝ) : ℝ := β_g p * (ρ_sh.toEquiv.symm (euc4SndCLM (h_core (q_of p)))) 1
  have hClamp_cd (F : Euc4 → ℝ) (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (fun p : ℝ × ℝ => β_g p * F (h_core (q_of p))) := by
    rw [contDiff_iff_contDiffAt]; intro p
    by_cases hp : q_of p ∈ Ω
    · exact hβg_cd.contDiffAt.mul (hF.contDiffAt.comp _ ((h_cd.contDiffAt (hΩ_open.mem_nhds hp)).comp p hq_cd.contDiffAt))
    · have hnot : 5 / 32 + 1 / 256 < |p.1| ∨ p.2 < 1 - δ_w2 ∨ 47 / 32 + δ_w2 < p.2 := by
        by_contra h; push Not at h
        have htr := hτ_range p.1 p.2 h.1 h.2.1 h.2.2
        have hG := hW p.1 (τ_of p) (h.1.trans (by norm_num)) htr.1 (htr.2.trans (by linarith [hδτ0]))
        exact hp ⟨hG.2.1.trans_lt (by norm_num), hG.1.trans_lt (by linarith [hδcol_r])⟩
      have hzero : (fun x : ℝ × ℝ => β_g x * F (h_core (q_of x))) =ᶠ[nhds p] fun _ => (0 : ℝ) := by
        rcases hnot with h | h | h
        · filter_upwards [(isOpen_lt continuous_const continuous_fst.abs).mem_nhds h] with x hx
          dsimp only [β_g]
          rw [swBBPushPlateau1D_zero_of_ge (a := 5 / 32) (b := 5 / 32 + 1 / 256) (by norm_num) (by norm_num)
            (show (5 / 32 + 1 / 256 : ℝ) ≤ |x.1| from hx.le)]; ring
        · filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds h] with x hx
          dsimp only [β_g]
          rw [swV3BGlue04Bump1D_eq_zero (a := 1) (b := 47 / 32) (δ := δ_w2) hδw2_0 (Or.inl (by linarith [show x.2 < 1 - δ_w2 from hx]))]; ring
        · filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds h] with x hx
          dsimp only [β_g]
          rw [swV3BGlue04Bump1D_eq_zero (a := 1) (b := 47 / 32) (δ := δ_w2) hδw2_0 (Or.inr (by linarith [show 47 / 32 + δ_w2 < x.2 from hx]))]; ring
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hzero
  have hg1_cd : ContDiff ℝ ∞ g₁ := hClamp_cd (fun v => v 1 - c₁) ((hproj 1).sub contDiff_const)
  have hg3_cd : ContDiff ℝ ∞ g₃ := hClamp_cd (fun v => (ρ_sh.toEquiv.symm (euc4SndCLM v)) 1)
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp (ρ_sh.contDiff_invFun.comp euc4SndCLM.contDiff))
  have hg_bd (p : ℝ × ℝ) : |g₁ p| ≤ ε_g ∧ |g₃ p| ≤ ε_g := by
    by_cases hp : |p.1| ≤ 5 / 32 + 1 / 256 ∧ 1 - δ_w2 ≤ p.2 ∧ p.2 ≤ 47 / 32 + δ_w2
    · have htr := hτ_range p.1 p.2 hp.1 hp.2.1 hp.2.2
      have hG := hW p.1 (τ_of p) (hp.1.trans (by norm_num)) htr.1 (htr.2.trans (by linarith [hδτ0]))
      have hb := hβg_bd p
      constructor
      · dsimp only [g₁]; rw [abs_mul, abs_of_nonneg hb.1]; nlinarith [hG.2.2.2.1, abs_nonneg (h_core (q_of p) 1 - c₁)]
      · dsimp only [g₃]; rw [abs_mul, abs_of_nonneg hb.1]; nlinarith [hG.2.2.2.2.1, abs_nonneg ((ρ_sh.toEquiv.symm (euc4SndCLM (h_core (q_of p)))) 1)]
    · have h0 : β_g p = 0 := by
        have hnot : 5 / 32 + 1 / 256 < |p.1| ∨ p.2 < 1 - δ_w2 ∨ 47 / 32 + δ_w2 < p.2 := by
          by_contra h; push Not at h; exact hp ⟨h.1, h.2.1, h.2.2⟩
        dsimp only [β_g]
        rcases hnot with h | h | h
        · rw [swBBPushPlateau1D_zero_of_ge (a := 5 / 32) (b := 5 / 32 + 1 / 256) (by norm_num) (by norm_num) h.le]; ring
        · rw [swV3BGlue04Bump1D_eq_zero (a := 1) (b := 47 / 32) (δ := δ_w2) hδw2_0 (Or.inl h.le)]; ring
        · rw [swV3BGlue04Bump1D_eq_zero (a := 1) (b := 47 / 32) (δ := δ_w2) hδw2_0 (Or.inr h.le)]; ring
      exact ⟨by dsimp only [g₁]; rw [h0, zero_mul, abs_zero]; exact hεg0.le,
        by dsimp only [g₃]; rw [h0, zero_mul, abs_zero]; exact hεg0.le⟩
  refine ⟨ρ_sh, g₁, g₃, hρ_n, hρ_id, hρ_lin, hρ_le1, hρ_lt2, hg1_cd, hg3_cd,
    fun p => (hg_bd p).1, fun p => (hg_bd p).2, ?_, ?_, fun s₁ r hs hlo hhi => by
      have h := h2_ge s₁ r hs hlo hhi; nlinarith [hcmin0]⟩
  · intro w₀ w₂ hw0 hlo hhi
    have htr := hτ_range w₀ w₂ (hw0.trans (by norm_num)) (by linarith [hδw2_0]) (by linarith [hδw2_0])
    have hτ0 := hτ_nonneg w₀ w₂ (hw0.trans (by norm_num)) hlo
    set τ := τ_of (w₀, w₂)
    set r := 1 - s_sq * τ
    set s₁ := u_of (w₀, r)
    have hG := hW w₀ τ (hw0.trans (by norm_num)) htr.1 (htr.2.trans (by linarith [hδτ0]))
    have hβ1 : β_g (w₀, w₂) = 1 := by
      dsimp only [β_g]
      rw [swBBPushPlateau1D_one_of_le (a := 5 / 32) (b := 5 / 32 + 1 / 256) (by norm_num) (by norm_num) hw0,
        swV3BGlue04Bump1D_eq_one (a := 1) (b := 47 / 32) (δ := δ_w2) hδw2_0 hlo hhi, one_mul]
    have hW_eq : W_raw w₀ τ = w₂ := by
      have h1 := hT1_on w₀ τ (hw0.trans (by norm_num)) hτ0 htr.2
      rw [← hT1_symm_oth, T₁.apply_symm_apply] at h1
      exact (congrArg (fun v : Euc4 => v 1) h1).symm
    refine ⟨s₁, r, hG.2.1, by linarith [(abs_le.mp hG.1).1, hδcol0], by dsimp only [r]; nlinarith, ?_⟩
    ext k; fin_cases k
    · exact hG.2.2.1
    · change h_core (mk2 s₁ r) 1 = c₁ + g₁ (w₀, w₂)
      dsimp only [g₁, q_of]; rw [hβ1, one_mul]; ring
    · exact hW_eq
    · change (ρ_sh.toEquiv.symm (euc4SndCLM (h_core (mk2 s₁ r)))) 1 = g₃ (w₀, w₂)
      dsimp only [g₃, q_of]; rw [hβ1, one_mul]
  · intro s₁ r w hs₁ hrlo hrhi hw_eq hw0 hlo hhi hlt2
    have hβ1 : β_g (w 0, w 2) = 1 := by
      dsimp only [β_g]
      rw [swBBPushPlateau1D_one_of_le (a := 5 / 32) (b := 5 / 32 + 1 / 256) (by norm_num) (by norm_num) hw0,
        swV3BGlue04Bump1D_eq_one (a := 1) (b := 47 / 32) (δ := δ_w2) hδw2_0 hlo hhi, one_mul]
    have hw0_eq : h_core (mk2 s₁ r) 0 = w 0 := (congrArg (fun v : Euc4 => v 0) hw_eq).symm
    have hw1_eq : h_core (mk2 s₁ r) 1 = w 1 := (congrArg (fun v : Euc4 => v 1) hw_eq).symm
    have hsnd_eq : ρ_sh.toEquiv (euc4SndCLM w) = euc4SndCLM (h_core (mk2 s₁ r)) := by
      ext i; fin_cases i
      · exact congrArg (fun v : Euc4 => v 2) hw_eq
      · exact congrArg (fun v : Euc4 => v 3) hw_eq
    have hsnd_inv : ρ_sh.toEquiv.symm (euc4SndCLM (h_core (mk2 s₁ r))) = euc4SndCLM w := by
      rw [← hsnd_eq, ρ_sh.toEquiv.symm_apply_apply]
    have hu_eq : u_of (w 0, r) = s₁ := by rw [← hw0_eq]; exact hu_left s₁ r hs₁ (abs_le.mpr ⟨by linarith, by linarith⟩)
    set τ : ℝ := (1 - r) / s_sq
    have hr_τ : 1 - s_sq * τ = r := by dsimp only [τ]; field_simp [hsq0.ne']; ring
    have hτ0 : 0 ≤ τ := div_nonneg (by linarith) hsq0.le
    have hτ_le : τ ≤ R_τ := by
      have h2 := h2_ge s₁ r hs₁ hrlo hrhi
      have hnv : ‖euc4SndCLM (h_core (mk2 s₁ r))‖ < 1 + s_sq := by rw [← hsnd_eq]; exact hρ_lt2 _ hlt2
      have hle_n : h_core (mk2 s₁ r) 2 ≤ ‖euc4SndCLM (h_core (mk2 s₁ r))‖ := by
        have hsq := s1sg_snd_norm_sq (h_core (mk2 s₁ r)); nlinarith [sq_nonneg (h_core (mk2 s₁ r) 3), norm_nonneg (euc4SndCLM (h_core (mk2 s₁ r)))]
      have h1 : (c_min / 2) * (1 - r) ≤ s_sq := by linarith
      dsimp only [τ]; rw [hRτ_eq, div_le_div_iff₀ hsq0 hcmin0]; linarith
    have hW_τ : W_raw (w 0) τ = w 2 := by
      dsimp only [W_raw]; rw [hr_τ, hu_eq, hsnd_inv]; rfl
    have hτ_eq : τ_of (w 0, w 2) = τ := by
      have h1 := hT1_on (w 0) τ (hw0.trans (by norm_num)) hτ0 hτ_le
      rw [hW_τ] at h1
      have h2 := congrArg (fun v : Euc4 => (T₁.symm v) 1) h1
      rw [T₁.symm_apply_apply] at h2; exact h2.symm
    have hq_eq : q_of (w 0, w 2) = mk2 s₁ r := by dsimp only [q_of]; rw [hτ_eq, hr_τ, hu_eq]
    constructor
    · dsimp only [g₁]; rw [hβ1, one_mul, hq_eq, hw1_eq]; ring
    · dsimp only [g₃]; rw [hβ1, one_mul, hq_eq, hsnd_inv]; rfl

end SigmaGraphEucB

#print axioms Poincare4DModern.Core.s1sg_2d_graphInv_of_radialSqueeze

end Poincare4DModern.Core
