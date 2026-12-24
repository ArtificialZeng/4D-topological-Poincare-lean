/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwAlphaBody_05_AffineCleanChordOnPartnerCap4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusTwoRoundS2_02A_TubeStretch
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18AmbientTransv4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Path Alpha `V3B` Guided-Tube Rigid-Box Slide & Zero-ODE Planar `SO(4)` Rotation (`SwV3BGlue_04A`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwV3BGlue_04A_GuidedTubeSlideAndRot4D`)

Compact zero-ODE 4D diffeomorphism toolkit built strictly on compiled `.olean`s:
1. `swV3BGlue04Bump1D` & `swV3BGlue04_coord0_iterShift_diffeo`: generic compactly-supported iterated
   coord-0 shift `SmoothEucDiffeo 4` preserving `(z 1, z 2, z 3)` identically.
2. `swV3BGlue04_rigidBox_slide_euc4` & `swV3BGlue04_guidedTube_slide_diffeo`: compactly-supported
   global `SmoothDiffeo4D M` on ANY regular injective 4D tubular chart `Φ_tube : U_tube → M` rigidly
   translating a full 4D box around `![s₀, 0, 0, 0]` to `![s₁, 0, 0, 0]`.
3. `swV3BGlue04_actualPartnerCap_guidedSlide`: direct 1-call instantiation on `SwAlphaBody_05`'s
   actual partner-cap straight 4D tube chart for any `s₁ ∈ (0, 1]`.
4. `swV3BGlue04_planarRot4D`: explicit compactly-supported `SO(2) ⊂ SO(4)` rotation in any pair `(i, j)`.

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

/-- Smooth 1D plateau bump equal to `1` on `[a, b]` and `0` outside `(a - δ, b + δ)`. -/
def swV3BGlue04Bump1D (a b δ t : ℝ) : ℝ :=
  Real.smoothTransition ((t - (a - δ)) / δ) * Real.smoothTransition (((b + δ) - t) / δ)

lemma swV3BGlue04Bump1D_contDiff (a b δ : ℝ) : ContDiff ℝ ∞ (swV3BGlue04Bump1D a b δ) :=
  (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const δ)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const δ))

lemma swV3BGlue04Bump1D_bounds (a b δ t : ℝ) :
    0 ≤ swV3BGlue04Bump1D a b δ t ∧ swV3BGlue04Bump1D a b δ t ≤ 1 := by
  unfold swV3BGlue04Bump1D
  have h1 := Real.smoothTransition.nonneg ((t - (a - δ)) / δ)
  have h2 := Real.smoothTransition.nonneg (((b + δ) - t) / δ)
  have h3 := Real.smoothTransition.le_one ((t - (a - δ)) / δ)
  have h4 := Real.smoothTransition.le_one (((b + δ) - t) / δ)
  exact ⟨mul_nonneg h1 h2, by nlinarith⟩

lemma swV3BGlue04Bump1D_eq_one {a b δ t : ℝ} (hδ : 0 < δ) (h1 : a ≤ t) (h2 : t ≤ b) :
    swV3BGlue04Bump1D a b δ t = 1 := by
  unfold swV3BGlue04Bump1D
  have hL : Real.smoothTransition ((t - (a - δ)) / δ) = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div hδ).mpr (by linarith))
  have hR : Real.smoothTransition (((b + δ) - t) / δ) = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div hδ).mpr (by linarith))
  rw [hL, hR, mul_one]

lemma swV3BGlue04Bump1D_eq_zero {a b δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ a - δ ∨ b + δ ≤ t) :
    swV3BGlue04Bump1D a b δ t = 0 := by
  unfold swV3BGlue04Bump1D
  rcases ht with h1 | h2
  · have hL : Real.smoothTransition ((t - (a - δ)) / δ) = 0 :=
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
    rw [hL, zero_mul]
  · have hR : Real.smoothTransition (((b + δ) - t) / δ) = 0 :=
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
    rw [hR, mul_zero]

private lemma swV3BGlue04_hasDerivAt_eval0 {f : Euc4 → Euc4} (hf : ContDiff ℝ ∞ f)
    (z : Euc4) (d : ℝ) (hd : HasDerivAt (fun t : ℝ => (f (z + t • EuclideanSpace.single 0 1)) 0) d 0) :
    (fderiv ℝ f z (EuclideanSpace.single 0 1)) 0 = d := by
  have hpath : HasDerivAt (fun t : ℝ => z + t • EuclideanSpace.single (0 : Fin 4) (1 : ℝ))
      (EuclideanSpace.single 0 1) (0 : ℝ) := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single (0 : Fin 4) (1 : ℝ))).const_add z
  have hcomp : HasDerivAt (fun t : ℝ => (f (z + t • EuclideanSpace.single 0 1)) 0)
      ((fderiv ℝ f z (EuclideanSpace.single 0 1)) 0) (0 : ℝ) := by
    have hfd : HasFDerivAt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) ∘ f)
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).comp (fderiv ℝ f z))
        (z + (0 : ℝ) • EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) := by
      simpa using (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt.comp z
        (hf.differentiable (by simp) z).hasFDerivAt
    simpa [Function.comp_def] using hfd.comp_hasDerivAt (0 : ℝ) hpath
  exact hcomp.unique hd

/-- **Generic Zero-ODE Iterated Coord-0 Shift (`swV3BGlue04_coord0_iterShift_diffeo`)**:
Given any `C^∞` compactly-supported 1D cutoff `bx : ℝ → [0, 1]` and any `C^∞` amplitude `A : Euc4 → [-1, 1]`
depending only on coordinates `(1, 2, 3)`, builds a global `SmoothEucDiffeo 4` `g` preserving `(z 1, z 2, z 3)`
identically, fixing `{bx (z 0) = 0 ∨ A z = 0}`, and acting as exact translation `z 0 ↦ z 0 + Δ * A z`
whenever both `z 0` and `z 0 + Δ * A z` lie in a plateau `[t_lo, t_hi]` where `bx = 1`. -/
theorem swV3BGlue04_coord0_iterShift_diffeo
    {a b : ℝ} (_hab : a < b) {bx : ℝ → ℝ}
    (hbx_cd : ContDiff ℝ ∞ bx) (hbx_bd : ∀ t, 0 ≤ bx t ∧ bx t ≤ 1)
    (hbx_supp : ∀ t, t ≤ a ∨ b ≤ t → bx t = 0)
    {A : Euc4 → ℝ} (hA_cd : ContDiff ℝ ∞ A) (hA_bd : ∀ z, |A z| ≤ 1)
    (hA_indep : ∀ z₁ z₂ : Euc4, z₁ 1 = z₂ 1 → z₁ 2 = z₂ 2 → z₁ 3 = z₂ 3 → A z₁ = A z₂)
    (Δ : ℝ) :
    ∃ g : SmoothEucDiffeo 4,
      (∀ z : Euc4, (g.toEquiv z) 1 = z 1 ∧ (g.toEquiv z) 2 = z 2 ∧ (g.toEquiv z) 3 = z 3) ∧
      (∀ z : Euc4, bx (z 0) = 0 ∨ A z = 0 → g.toEquiv z = z) ∧
      (∀ z : Euc4, 0 ≤ Δ → 0 ≤ A z → z 0 ≤ (g.toEquiv z) 0) ∧
      (∀ t_lo t_hi : ℝ, (∀ t ∈ Set.Icc t_lo t_hi, bx t = 1) →
        ∀ z : Euc4, t_lo ≤ z 0 → z 0 ≤ t_hi → t_lo ≤ z 0 + Δ * A z → z 0 + Δ * A z ≤ t_hi →
          g.toEquiv z = WithLp.toLp 2 ![z 0 + Δ * A z, z 1, z 2, z 3]) := by
  obtain ⟨M0, hM0⟩ := (isCompact_Icc (a := a - 1) (b := b + 1)).exists_bound_of_continuousOn
    (hbx_cd.continuous_deriv (by simp)).continuousOn
  let M : ℝ := max M0 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hbx_deriv : ∀ t : ℝ, |deriv bx t| ≤ M := fun t => by
    by_cases ht : t ∈ Set.Icc (a - 1) (b + 1)
    · rw [← Real.norm_eq_abs]; exact (hM0 t ht).trans (le_max_left _ _)
    · have hfar : t < a ∨ b < t := by
        simp only [Set.mem_Icc, not_and_or, not_le] at ht
        rcases ht with h1 | h2
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
      have hev : bx =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        rcases hfar with h1 | h2
        · exact Filter.eventually_of_mem (isOpen_Iio.mem_nhds h1) fun s hs => hbx_supp s (Or.inl hs.le)
        · exact Filter.eventually_of_mem (isOpen_Ioi.mem_nhds h2) fun s hs => hbx_supp s (Or.inr hs.le)
      rw [hev.deriv_eq, deriv_const, abs_zero]; exact hM_pos.le
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * |Δ| * M)
  let N : ℕ := K + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  let c : ℝ := Δ / (N : ℝ)
  have hcM : |c| * M ≤ 1 / 2 := by
    dsimp only [c]; rw [abs_div, abs_of_pos hN_pos, div_mul_eq_mul_div, div_le_iff₀ hN_pos]
    have hK1 : (K : ℝ) < (N : ℝ) := by exact_mod_cast Nat.lt_succ_self K
    linarith
  let stepFun : Euc4 → Euc4 := fun z => WithLp.toLp 2 ![z 0 + c * bx (z 0) * A z, z 1, z 2, z 3]
  have hstep_cd : ContDiff ℝ ∞ stepFun := by
    have hp (i : Fin 4) : ContDiff ℝ ∞ (fun z : Euc4 => z i) := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact (hp 0).add ((contDiff_const.mul (hbx_cd.comp (hp 0))).mul hA_cd)
    · exact hp 1
    · exact hp 2
    · exact hp 3
  have h1d_mono : ∀ (a0 : ℝ), |a0| ≤ 1 → ∀ t₁ t₂ : ℝ, t₁ ≤ t₂ →
      (1 / 2 : ℝ) * (t₂ - t₁) ≤ (t₂ + c * bx t₂ * a0) - (t₁ + c * bx t₁ * a0) := fun a0 ha0 t₁ t₂ hle => by
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f := bx)
      (fun t _ => hbx_cd.differentiable (by simp) t) (fun t _ => by simpa [Real.norm_eq_abs] using hbx_deriv t)
      (convex_Icc t₁ t₂) (Set.left_mem_Icc.mpr hle) (Set.right_mem_Icc.mpr hle)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle)] at hmv
    have habs : |c * bx t₂ * a0 - c * bx t₁ * a0| ≤ (1 / 2 : ℝ) * (t₂ - t₁) := by
      have hfac : c * bx t₂ * a0 - c * bx t₁ * a0 = (c * a0) * (bx t₂ - bx t₁) := by ring
      rw [hfac, abs_mul, abs_mul]
      have hca : |c| * |a0| ≤ |c| := by nlinarith [abs_nonneg c]
      calc |c| * |a0| * |bx t₂ - bx t₁|
          ≤ |c| * (M * (t₂ - t₁)) := mul_le_mul hca hmv (abs_nonneg _) (abs_nonneg c)
        _ = (|c| * M) * (t₂ - t₁) := by ring
        _ ≤ (1 / 2 : ℝ) * (t₂ - t₁) := mul_le_mul_of_nonneg_right hcM (sub_nonneg.mpr hle)
    linarith [(abs_le.mp habs).1]
  have hstep_bij : Function.Bijective stepFun := by
    constructor
    · intro z₁ z₂ hEq
      have h1 : z₁ 1 = z₂ 1 := by simpa [stepFun] using congrArg (fun w : Euc4 => w 1) hEq
      have h2 : z₁ 2 = z₂ 2 := by simpa [stepFun] using congrArg (fun w : Euc4 => w 2) hEq
      have h3 : z₁ 3 = z₂ 3 := by simpa [stepFun] using congrArg (fun w : Euc4 => w 3) hEq
      have hAeq : A z₁ = A z₂ := hA_indep z₁ z₂ h1 h2 h3
      have h0 : z₁ 0 + c * bx (z₁ 0) * A z₁ = z₂ 0 + c * bx (z₂ 0) * A z₁ := by
        simpa [stepFun, hAeq] using congrArg (fun w : Euc4 => w 0) hEq
      have hz0 : z₁ 0 = z₂ 0 := by
        rcases le_total (z₁ 0) (z₂ 0) with hle | hle
        · linarith [h1d_mono (A z₁) (hA_bd z₁) (z₁ 0) (z₂ 0) hle]
        · linarith [h1d_mono (A z₁) (hA_bd z₁) (z₂ 0) (z₁ 0) hle]
      ext i; fin_cases i <;> assumption
    · intro y
      let a0 : ℝ := A y
      let f : ℝ → ℝ := fun t => t + c * bx t * a0
      have hf_cont : Continuous f :=
        continuous_id.add ((continuous_const.mul hbx_cd.continuous).mul continuous_const)
      have hfb (t : ℝ) : |c * bx t * a0| ≤ |c| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (hbx_bd t).1]
        have h1 : |c| * bx t ≤ |c| := by nlinarith [abs_nonneg c, (hbx_bd t).2]
        nlinarith [abs_nonneg a0, hA_bd y, (hbx_bd t).1, abs_nonneg c]
      have hlo : f (y 0 - |c| - 1) ≤ y 0 := by
        dsimp only [f]; linarith [(abs_le.mp (hfb (y 0 - |c| - 1))).2]
      have hhi : y 0 ≤ f (y 0 + |c| + 1) := by
        dsimp only [f]; linarith [(abs_le.mp (hfb (y 0 + |c| + 1))).1]
      obtain ⟨t, _, ht⟩ := intermediate_value_Icc (by linarith [abs_nonneg c] : y 0 - |c| - 1 ≤ y 0 + |c| + 1)
        hf_cont.continuousOn ⟨hlo, hhi⟩
      let z : Euc4 := WithLp.toLp 2 ![t, y 1, y 2, y 3]
      have hAz : A z = a0 := hA_indep z y rfl rfl rfl
      refine ⟨z, ?_⟩
      ext i; fin_cases i
      · change t + c * bx t * A z = y 0; rw [hAz]; exact ht
      · rfl
      · rfl
      · rfl
  have hstep_fd : ∀ z : Euc4, Function.Bijective (fderiv ℝ stepFun z) := fun z => by
    have hinj : Function.Injective (fderiv ℝ stepFun z) := by
      rw [injective_iff_map_eq_zero]; intro v hv
      have hdiff := hstep_cd.differentiable (by simp) z
      have hproj (k : Fin 4) (hk : k ≠ 0) : v k = 0 := by
        have hEq : (EuclideanSpace.proj (𝕜 := ℝ) k) ∘ stepFun = EuclideanSpace.proj (𝕜 := ℝ) k := by
          funext w; fin_cases k
          · exact absurd rfl hk
          · rfl
          · rfl
          · rfl
        have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp z hdiff.hasFDerivAt)
        rw [hEq] at h1
        have huniq := h1.unique (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt
        have := congrArg (fun L : Euc4 →L[ℝ] ℝ => L v) huniq
        simpa [hv] using this.symm
      have hv1 : v 1 = 0 := hproj 1 (by decide)
      have hv2 : v 2 = 0 := hproj 2 (by decide)
      have hv3 : v 3 = 0 := hproj 3 (by decide)
      have hv_eq : v = v 0 • EuclideanSpace.single 0 1 := by
        ext i; fin_cases i <;> simp [EuclideanSpace.single, hv1, hv2, hv3]
      have hd0 : HasDerivAt (fun t : ℝ => (stepFun (z + t • EuclideanSpace.single 0 1)) 0)
          (1 + c * deriv bx (z 0) * A z) (0 : ℝ) := by
        have hEq : (fun t : ℝ => (stepFun (z + t • EuclideanSpace.single 0 1)) 0) =
            fun t => (z 0 + t) + c * bx (z 0 + t) * A z := by
          funext t
          have hAi : A (z + t • EuclideanSpace.single 0 1) = A z :=
            hA_indep _ _ (by simp [EuclideanSpace.single]) (by simp [EuclideanSpace.single])
              (by simp [EuclideanSpace.single])
          simp [stepFun, EuclideanSpace.single, hAi]
        rw [hEq]
        have hlin : HasDerivAt (fun t : ℝ => z 0 + t) 1 (0 : ℝ) := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_add (z 0)
        have hbx_at : HasDerivAt (fun t : ℝ => bx (z 0 + t)) (deriv bx (z 0)) (0 : ℝ) := by
          have hc := ((hbx_cd.differentiable (by simp) (z 0 + 0)).hasDerivAt).comp (0 : ℝ) hlin
          simpa [Function.comp_def, add_zero] using hc
        exact hlin.add ((hbx_at.const_mul c).mul_const (A z))
      have heval := swV3BGlue04_hasDerivAt_eval0 hstep_cd z _ hd0
      have hv0_mul : v 0 * (1 + c * deriv bx (z 0) * A z) = 0 := by
        have h := congrArg (fun w : Euc4 => w 0) hv
        rw [hv_eq, map_smul] at h
        simpa [heval] using h
      have hpos : (1 / 2 : ℝ) ≤ 1 + c * deriv bx (z 0) * A z := by
        have habs : |c * deriv bx (z 0) * A z| ≤ 1 / 2 := by
          rw [abs_mul, abs_mul]
          have h1 : |c| * |deriv bx (z 0)| ≤ |c| * M :=
            mul_le_mul_of_nonneg_left (hbx_deriv (z 0)) (abs_nonneg c)
          nlinarith [abs_nonneg (A z), hA_bd z, abs_nonneg c, abs_nonneg (deriv bx (z 0))]
        linarith [(abs_le.mp habs).1]
      have hv0 : v 0 = 0 := (mul_eq_zero.mp hv0_mul).resolve_right (by linarith)
      ext i; fin_cases i <;> assumption
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  obtain ⟨stepInv, hinv_cd, hleft, hright⟩ := exists_global_contDiff_inv_euc4 hstep_cd hstep_bij hstep_fd
  let step : SmoothEucDiffeo 4 := ⟨⟨stepFun, stepInv, hleft, hright⟩, hstep_cd, hinv_cd⟩
  let g : SmoothEucDiffeo 4 := step.iterate4D N
  have hkeep : ∀ k : ℕ, ∀ z : Euc4,
      ((step.iterate4D k).toEquiv z) 1 = z 1 ∧
      ((step.iterate4D k).toEquiv z) 2 = z 2 ∧
      ((step.iterate4D k).toEquiv z) 3 = z 3 := by
    intro k; induction k with
    | zero => intro z; exact ⟨rfl, rfl, rfl⟩
    | succ m ih =>
      intro z; rw [SmoothEucDiffeo.iterate4D_apply_succ]
      exact ih (step.toEquiv z)
  have hfix : ∀ k : ℕ, ∀ z : Euc4, bx (z 0) = 0 ∨ A z = 0 → (step.iterate4D k).toEquiv z = z := by
    intro k; induction k with
    | zero => intro z _; rfl
    | succ m ih =>
      intro z hz; rw [SmoothEucDiffeo.iterate4D_apply_succ]
      have hst : step.toEquiv z = z := by
        ext i; fin_cases i
        · change z 0 + c * bx (z 0) * A z = z 0
          rcases hz with h0 | h0 <;> simp [h0]
        · rfl
        · rfl
        · rfl
      rw [hst]; exact ih z hz
  have hmono : ∀ k : ℕ, ∀ z : Euc4, 0 ≤ Δ → 0 ≤ A z → z 0 ≤ ((step.iterate4D k).toEquiv z) 0 := by
    intro k; induction k with
    | zero => intro z _ _; exact le_rfl
    | succ m ih =>
      intro z hΔ hAz; rw [SmoothEucDiffeo.iterate4D_apply_succ]
      have hc0 : 0 ≤ c := div_nonneg hΔ hN_pos.le
      have hstep0 : z 0 ≤ (step.toEquiv z) 0 := by
        change z 0 ≤ z 0 + c * bx (z 0) * A z
        nlinarith [mul_nonneg (mul_nonneg hc0 (hbx_bd (z 0)).1) hAz]
      have hAst : A (step.toEquiv z) = A z := hA_indep _ _ rfl rfl rfl
      exact hstep0.trans (ih (step.toEquiv z) hΔ (hAst.symm ▸ hAz))
  have hplat : ∀ (t_lo t_hi : ℝ), (∀ t ∈ Set.Icc t_lo t_hi, bx t = 1) →
      ∀ (k : ℕ), k ≤ N → ∀ z : Euc4,
        t_lo ≤ z 0 → z 0 ≤ t_hi → t_lo ≤ z 0 + Δ * A z → z 0 + Δ * A z ≤ t_hi →
        (step.iterate4D k).toEquiv z = WithLp.toLp 2 ![z 0 + (k : ℝ) * (c * A z), z 1, z 2, z 3] := by
    intro t_lo t_hi hbx1 k
    induction k with
    | zero =>
      intro _ z _ _ _ _; ext i; fin_cases i <;> simp [SmoothEucDiffeo.iterate4D_apply_zero]
    | succ m ih =>
      intro hm z hzlo hzhi hdestlo hdesthi
      have hmle : m ≤ N := Nat.le_of_succ_le hm
      have hiter := ih hmle z hzlo hzhi hdestlo hdesthi
      have hcomm : ∀ n : ℕ, ∀ w : Euc4,
          (step.iterate4D (n + 1)).toEquiv w = step.toEquiv ((step.iterate4D n).toEquiv w) := by
        intro n; induction n with
        | zero => intro w; rfl
        | succ r ihr =>
          intro w
          rw [SmoothEucDiffeo.iterate4D_apply_succ, ihr (step.toEquiv w),
            ← SmoothEucDiffeo.iterate4D_apply_succ]
      rw [hcomm m z, hiter]
      let w : Euc4 := WithLp.toLp 2 ![z 0 + (m : ℝ) * (c * A z), z 1, z 2, z 3]
      have hAw : A w = A z := hA_indep w z rfl rfl rfl
      have hfrac_lo : (0 : ℝ) ≤ (m : ℝ) / (N : ℝ) := by positivity
      have hfrac_hi : (m : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast hmle)
      have hw0_eq : w 0 = (1 - (m : ℝ) / (N : ℝ)) * z 0 + ((m : ℝ) / (N : ℝ)) * (z 0 + Δ * A z) := by
        change z 0 + (m : ℝ) * (c * A z) = _
        dsimp only [c]; field_simp [hN_pos.ne']; ring
      have hw_mem : w 0 ∈ Set.Icc t_lo t_hi := by
        rw [hw0_eq]
        exact ⟨by nlinarith, by nlinarith⟩
      have hbxw : bx (w 0) = 1 := hbx1 (w 0) hw_mem
      ext i; fin_cases i
      · change w 0 + c * bx (w 0) * A w = z 0 + ((m + 1 : ℕ) : ℝ) * (c * A z)
        rw [hbxw, hAw]; change (z 0 + (m : ℝ) * (c * A z)) + c * 1 * A z = _; push_cast; ring
      · rfl
      · rfl
      · rfl
  refine ⟨g, hkeep N, hfix N, hmono N, fun t_lo t_hi hbx1 z h1 h2 h3 h4 => ?_⟩
  have hN_eq := hplat t_lo t_hi hbx1 N le_rfl z h1 h2 h3 h4
  have hcN : (N : ℝ) * (c * A z) = Δ * A z := by dsimp only [c]; field_simp [hN_pos.ne']
  rwa [hcN] at hN_eq

/-- **Rigid 4D Box Slide on `Euc4` (`swV3BGlue04_rigidBox_slide_euc4`)**:
Global `SmoothEucDiffeo 4` supported strictly inside `(s₀ - r_t - δ_t, s₁ + r_t + δ_t) × (-r_s, r_s) × ball 0 r_out`
preserving coordinates `(1, 2, 3)` identically and rigidly translating the entire 4D box
`![s₀ + t, y₁, w 0, w 1] ↦ ![s₁ + t, y₁, w 0, w 1]` for all `|t| ≤ r_t`, `|y₁| ≤ r_s / 3`, `‖w‖ ≤ r_in`. -/
theorem swV3BGlue04_rigidBox_slide_euc4
    {s₀ s₁ r_t δ_t r_s r_in r_out : ℝ}
    (hs : s₀ < s₁) (hrt : 0 < r_t) (hδt : 0 < δ_t) (hrs : 0 < r_s)
    (hrin : 0 < r_in) (hrio : r_in < r_out) :
    let boxOpen : Set Euc4 :=
      {z : Euc4 | z 0 ∈ Set.Ioo (s₀ - r_t - δ_t) (s₁ + r_t + δ_t) ∧
        z 1 ∈ Set.Ioo (-r_s) r_s ∧ ‖(euc4ToEuc2Prod z).2‖ < r_out}
    ∃ g : SmoothEucDiffeo 4,
      (∀ z : Euc4, z ∉ boxOpen → g.toEquiv z = z) ∧
      (∀ z : Euc4, (g.toEquiv z) 1 = z 1 ∧ (g.toEquiv z) 2 = z 2 ∧ (g.toEquiv z) 3 = z 3) ∧
      (∀ z : Euc4, z 0 ≤ (g.toEquiv z) 0) ∧
      (∀ (t y₁ : ℝ) (w : Euc 2), |t| ≤ r_t → |y₁| ≤ r_s / 3 → ‖w‖ ≤ r_in →
        g.toEquiv (WithLp.toLp 2 ![s₀ + t, y₁, w 0, w 1]) =
          WithLp.toLp 2 ![s₁ + t, y₁, w 0, w 1]) := by
  intro boxOpen
  let bx : ℝ → ℝ := swV3BGlue04Bump1D (s₀ - r_t) (s₁ + r_t) δ_t
  let by_ : ℝ → ℝ := swV3BGlue04Bump1D (-(r_s / 3)) (r_s / 3) (2 * r_s / 3)
  let bw : Euc 2 → ℝ := fun w =>
    Real.smoothTransition ((r_out ^ 2 - ‖w‖ ^ 2) / (r_out ^ 2 - r_in ^ 2))
  let A : Euc4 → ℝ := fun z => by_ (z 1) * bw (euc4SndCLM z)
  have hbw_cd : ContDiff ℝ ∞ (fun z : Euc4 => bw (euc4SndCLM z)) := by
    have hsq : ContDiff ℝ ∞ (fun z : Euc4 => ‖euc4SndCLM z‖ ^ 2) := by
      have hEq : (fun z : Euc4 => ‖euc4SndCLM z‖ ^ 2) = fun z => (z 2) ^ 2 + (z 3) ^ 2 := by
        funext z; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [euc4SndCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]
      rw [hEq]
      exact ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff.pow 2).add
        ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.pow 2)
    exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub hsq).div_const _)
  have hA_cd : ContDiff ℝ ∞ A :=
    ((swV3BGlue04Bump1D_contDiff _ _ _).comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff).mul hbw_cd
  have hA_nn : ∀ z : Euc4, 0 ≤ A z := fun z =>
    mul_nonneg (swV3BGlue04Bump1D_bounds _ _ _ _).1 (Real.smoothTransition.nonneg _)
  have hA_le1 : ∀ z : Euc4, A z ≤ 1 := fun z => by
    have h1 := swV3BGlue04Bump1D_bounds (-(r_s / 3)) (r_s / 3) (2 * r_s / 3) (z 1)
    have h2 := Real.smoothTransition.nonneg ((r_out ^ 2 - ‖euc4SndCLM z‖ ^ 2) / (r_out ^ 2 - r_in ^ 2))
    have h3 := Real.smoothTransition.le_one ((r_out ^ 2 - ‖euc4SndCLM z‖ ^ 2) / (r_out ^ 2 - r_in ^ 2))
    dsimp only [A, by_, bw]; nlinarith
  have hA_bd : ∀ z : Euc4, |A z| ≤ 1 := fun z => by rw [abs_of_nonneg (hA_nn z)]; exact hA_le1 z
  have hA_indep : ∀ z₁ z₂ : Euc4, z₁ 1 = z₂ 1 → z₁ 2 = z₂ 2 → z₁ 3 = z₂ 3 → A z₁ = A z₂ := by
    intro z₁ z₂ h1 h2 h3
    have hsnd : euc4SndCLM z₁ = euc4SndCLM z₂ := by
      ext i; fin_cases i
      · simpa [euc4SndCLM, euc4ToEuc2Prod] using h2
      · simpa [euc4SndCLM, euc4ToEuc2Prod] using h3
    simp [A, h1, hsnd]
  obtain ⟨g, hkeep, hfix, hmono, hplat⟩ := swV3BGlue04_coord0_iterShift_diffeo
    (a := s₀ - r_t - δ_t) (b := s₁ + r_t + δ_t) (by linarith)
    (swV3BGlue04Bump1D_contDiff _ _ _) (swV3BGlue04Bump1D_bounds _ _ _)
    (fun t ht => swV3BGlue04Bump1D_eq_zero hδt ht) hA_cd hA_bd hA_indep (s₁ - s₀)
  refine ⟨g, fun z hz => hfix z ?_, hkeep, fun z => hmono z (by linarith) (hA_nn z),
    fun t y₁ w ht hy₁ hw => ?_⟩
  · by_cases h0 : z 0 ∈ Set.Ioo (s₀ - r_t - δ_t) (s₁ + r_t + δ_t)
    · by_cases h1 : z 1 ∈ Set.Ioo (-r_s) r_s
      · right
        have hw_ge : r_out ≤ ‖euc4SndCLM z‖ := by
          by_contra hlt; push Not at hlt; exact hz ⟨h0, h1, hlt⟩
        have hden : 0 < r_out ^ 2 - r_in ^ 2 := by nlinarith
        have hbw0 : bw (euc4SndCLM z) = 0 :=
          Real.smoothTransition.zero_of_nonpos
            (div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg (euc4SndCLM z)]) hden.le)
        simp [A, hbw0]
      · right
        have h1' : z 1 ≤ -(r_s / 3) - 2 * r_s / 3 ∨ r_s / 3 + 2 * r_s / 3 ≤ z 1 := by
          simp only [Set.mem_Ioo, not_and_or, not_lt] at h1
          rcases h1 with h | h <;> [exact Or.inl (by linarith); exact Or.inr (by linarith)]
        have hby0 : by_ (z 1) = 0 := swV3BGlue04Bump1D_eq_zero (by positivity) h1'
        simp [A, hby0]
    · left
      simp only [Set.mem_Ioo, not_and_or, not_lt] at h0
      exact swV3BGlue04Bump1D_eq_zero hδt h0
  · let z : Euc4 := WithLp.toLp 2 ![s₀ + t, y₁, w 0, w 1]
    have hby1 : by_ y₁ = 1 :=
      swV3BGlue04Bump1D_eq_one (by positivity) (abs_le.mp hy₁).1 (abs_le.mp hy₁).2
    have hden : 0 < r_out ^ 2 - r_in ^ 2 := by nlinarith
    have hbw1 : bw w = 1 :=
      Real.smoothTransition.one_of_one_le
        ((one_le_div hden).mpr (by nlinarith [norm_nonneg w]))
    have hAz : A z = 1 := by
      have hsnd : euc4SndCLM z = w := by ext i; fin_cases i <;> rfl
      change by_ y₁ * bw (euc4SndCLM z) = 1
      rw [hsnd, hby1, hbw1, mul_one]
    have hz0_eq : z 0 = s₀ + t := rfl
    have h1 := hplat (s₀ - r_t) (s₁ + r_t) (fun x hx => swV3BGlue04Bump1D_eq_one hδt hx.1 hx.2) z
      (by rw [hz0_eq]; linarith [(abs_le.mp ht).1]) (by rw [hz0_eq]; linarith [(abs_le.mp ht).2])
      (by rw [hz0_eq, hAz]; linarith [(abs_le.mp ht).1]) (by rw [hz0_eq, hAz]; linarith [(abs_le.mp ht).2])
    rw [h1]; ext i; fin_cases i
    · change z 0 + (s₁ - s₀) * A z = s₁ + t; rw [hz0_eq, hAz]; ring
    · rfl
    · rfl
    · rfl

/-- **Guided-Tube 4D Rigid-Box Slide Diffeomorphism (`swV3BGlue04_guidedTube_slide_diffeo`)**:
On ANY open injective regular `C^∞` 4D tubular chart `Φ_tube : U_tube → M` containing the compact box
`[s₀ - r_t - δ_t, s₁ + r_t + δ_t] × [-r_s, r_s] × closedBall 0 r_out`, constructs a compactly-supported
global `SmoothDiffeo4D M` `Φ_slide` fixing `M \ Φ_tube '' boxOpen` pointwise, mapping `Φ_tube '' boxOpen`
into itself, and rigidly translating `Φ_tube ![s₀ + t, y₁, w 0, w 1] ↦ Φ_tube ![s₁ + t, y₁, w 0, w 1]`! -/
theorem swV3BGlue04_guidedTube_slide_diffeo
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {U_tube : Set Euc4} {Φ_tube : Euc4 → M}
    (hU_open : IsOpen U_tube)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_tube U_tube)
    (hΦ_bij : ∀ z ∈ U_tube, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_tube z) ∘ Φ_tube) z))
    (hΦ_inj : Set.InjOn Φ_tube U_tube)
    {s₀ s₁ r_t δ_t r_s r_in r_out : ℝ}
    (hs : s₀ < s₁) (hrt : 0 < r_t) (hδt : 0 < δ_t) (hrs : 0 < r_s)
    (hrin : 0 < r_in) (hrio : r_in < r_out)
    (hK_sub : {z : Euc4 | z 0 ∈ Set.Icc (s₀ - r_t - δ_t) (s₁ + r_t + δ_t) ∧
      z 1 ∈ Set.Icc (-r_s) r_s ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ r_out} ⊆ U_tube) :
    let boxOpen : Set Euc4 :=
      {z : Euc4 | z 0 ∈ Set.Ioo (s₀ - r_t - δ_t) (s₁ + r_t + δ_t) ∧
        z 1 ∈ Set.Ioo (-r_s) r_s ∧ ‖(euc4ToEuc2Prod z).2‖ < r_out}
    ∃ Φ_slide : SmoothDiffeo4D M,
      (∀ x : M, x ∉ Φ_tube '' boxOpen → Φ_slide x = x) ∧
      MapsTo Φ_slide (Φ_tube '' boxOpen) (Φ_tube '' boxOpen) ∧
      (∀ (t y₁ : ℝ) (w : Euc 2), |t| ≤ r_t → |y₁| ≤ r_s / 3 → ‖w‖ ≤ r_in →
        Φ_slide (Φ_tube (WithLp.toLp 2 ![s₀ + t, y₁, w 0, w 1])) =
          Φ_tube (WithLp.toLp 2 ![s₁ + t, y₁, w 0, w 1])) := by
  intro boxOpen
  let K_box : Set Euc4 :=
    {z : Euc4 | z 0 ∈ Set.Icc (s₀ - r_t - δ_t) (s₁ + r_t + δ_t) ∧
      z 1 ∈ Set.Icc (-r_s) r_s ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ r_out}
  have hB_open : IsOpen boxOpen :=
    (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous).inter
      ((isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  have hK_cpt : IsCompact K_box := by
    let S_p : Set (Euc 2 × Euc 2) :=
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm '' Set.pi Set.univ (fun i : Fin 2 =>
        match i with | ⟨0, _⟩ => Set.Icc (s₀ - r_t - δ_t) (s₁ + r_t + δ_t) | ⟨1, _⟩ => Set.Icc (-r_s) r_s)) ×ˢ
      Metric.closedBall (0 : Euc 2) r_out
    have hEq : K_box = euc2ProdToEuc4 '' S_p := by
      ext z; constructor
      · rintro ⟨h0, h1, hw⟩
        refine ⟨euc4ToEuc2Prod z, ⟨⟨fun i => (euc4ToEuc2Prod z).1 i, fun i _ => ?_, by ext i; rfl⟩,
          mem_closedBall_zero_iff.mpr hw⟩, euc2ProdToEuc4_euc4ToEuc2Prod z⟩
        fin_cases i; exact h0; exact h1
      · rintro ⟨⟨u, w⟩, ⟨⟨v, hv, rfl⟩, hw⟩, rfl⟩
        exact ⟨hv 0 (mem_univ _), hv 1 (mem_univ _),
          by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_closedBall_zero_iff.mp hw⟩
    rw [hEq]
    exact (((isCompact_univ_pi fun i => by fin_cases i; exact isCompact_Icc; exact isCompact_Icc).image
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous).prod (isCompact_closedBall _ _)).image
        euc2ProdToEuc4CLM.continuous
  have hBK : boxOpen ⊆ K_box := fun _ h =>
    ⟨Set.Ioo_subset_Icc_self h.1, Set.Ioo_subset_Icc_self h.2.1, h.2.2.le⟩
  obtain ⟨g, hg_id, _, _, hg_shift⟩ := swV3BGlue04_rigidBox_slide_euc4 hs hrt hδt hrs hrin hrio
  obtain ⟨Ψ, hΨ_on, hΨ_out, hΨ_maps⟩ :=
    exists_smoothDiffeo4D_of_compact_supported hU_open hB_open hK_cpt hBK hK_sub hΦ_cd hΦ_bij hΦ_inj g hg_id
  refine ⟨Ψ, hΨ_out, hΨ_maps, fun t y₁ w ht hy₁ hw => ?_⟩
  let z : Euc4 := WithLp.toLp 2 ![s₀ + t, y₁, w 0, w 1]
  have hzK : z ∈ K_box := by
    refine ⟨⟨by change s₀ - r_t - δ_t ≤ s₀ + t; linarith [(abs_le.mp ht).1],
      by change s₀ + t ≤ s₁ + r_t + δ_t; linarith [(abs_le.mp ht).2]⟩,
      ⟨by change -r_s ≤ y₁; linarith [(abs_le.mp hy₁).1],
       by change y₁ ≤ r_s; linarith [(abs_le.mp hy₁).2]⟩, ?_⟩
    have hsnd : (euc4ToEuc2Prod z).2 = w := by ext i; fin_cases i <;> rfl
    rw [hsnd]; linarith
  rw [hΨ_on z hzK, hg_shift t y₁ w ht hy₁ hw]

/-- **Actual Partner-Cap Straight-Tube Guided Finger Slide (`swV3BGlue04_actualPartnerCap_guidedSlide`)**:
Direct 1-call instantiation of `swV3BGlue04_guidedTube_slide_diffeo` onto `SwAlphaBody_05`'s actual
partner-cap tubular chart (`swAlphaBody05_actualPartnerCap_straightTubeChart`) for any `s₁ ∈ (0, 1]`. -/
theorem swV3BGlue04_actualPartnerCap_guidedSlide
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G)
    (p : S2BPuncIdx Sel) {s₁ : ℝ} (hs₁0 : 0 < s₁) (hs₁1 : s₁ ≤ 1) :
    let y := (Sel.partner p.1 p.2).1
    let v₀ : ClosedD2 := (Sel.partner p.1 p.2).2
    let K_seg : Set Euc4 := {z : Euc4 | z 0 ∈ Set.Icc (0 : ℝ) 1 ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0}
    ∃ (d : Euc 2) (t_max ε δ : ℝ) (w_att : BoundaryS1) (Ψ_aff : SmoothEucDiffeo 4)
      (Φ_slide : SmoothDiffeo4D M),
      ‖d‖ = 1 ∧ 0 < t_max ∧ 0 < ε ∧ 0 < δ ∧ w_att.1 = v₀.1 + t_max • d ∧
      let Φ_tube : Euc4 → M := (G.C y).disc.extMap ∘ Ψ_aff.toEquiv
      let U_tube : Set Euc4 := Metric.thickening ε K_seg
      (∀ x : M, x ∉ Φ_tube '' U_tube → Φ_slide x = x) ∧
      Φ_tube (WithLp.toLp 2 ![0, 0, 0, 0]) = (G.C p.1).disc.core p.2.1 ∧
      Φ_tube (WithLp.toLp 2 ![1, 0, 0, 0]) = (G.C y).disc.core (boundaryS1ToD2 w_att) ∧
      (∀ (t y₁ : ℝ) (w : Euc 2), |t| ≤ δ → |y₁| ≤ δ → ‖w‖ ≤ δ →
        Φ_slide (Φ_tube (WithLp.toLp 2 ![t, y₁, w 0, w 1])) =
          Φ_tube (WithLp.toLp 2 ![s₁ + t, y₁, w 0, w 1])) := by
  intro y v₀ K_seg
  obtain ⟨d, t_max, ε, w_att, Ψ_aff, hd, ht0, hε, hw_att, _, hcd, hbij, hinj, h0, h1, _, _⟩ :=
    swAlphaBody05_actualPartnerCap_straightTubeChart G Sel p
  let Φ_tube : Euc4 → M := (G.C y).disc.extMap ∘ Ψ_aff.toEquiv
  let U_tube : Set Euc4 := Metric.thickening ε K_seg
  let r_t : ℝ := ε / 8
  let δ_t : ℝ := ε / 8
  let r_s : ℝ := 3 * (ε / 16)
  let r_in : ℝ := ε / 16
  let r_out : ℝ := ε / 8
  have hK_sub : {z : Euc4 | z 0 ∈ Set.Icc (0 - r_t - δ_t) (s₁ + r_t + δ_t) ∧
      z 1 ∈ Set.Icc (-r_s) r_s ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ r_out} ⊆ U_tube := fun z ⟨hz0, hz1, hzw⟩ => by
    let t_cl : ℝ := max 0 (min 1 (z 0))
    let q : Euc4 := WithLp.toLp 2 ![t_cl, 0, 0, 0]
    have hqK : q ∈ K_seg := ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, rfl, rfl, rfl⟩
    refine Metric.mem_thickening_iff.mpr ⟨q, hqK, ?_⟩
    rw [dist_eq_norm]
    have hdt : |z 0 - t_cl| ≤ ε / 4 := by
      dsimp only [t_cl, r_t, δ_t] at hz0 ⊢
      by_cases hlt0 : z 0 < 0
      · rw [min_eq_right (by linarith), max_eq_left hlt0.le, sub_zero, abs_of_neg hlt0]; linarith [hz0.1]
      · by_cases hgt1 : 1 < z 0
        · rw [min_eq_left hgt1.le, max_eq_right zero_le_one, abs_of_pos (by linarith)]; linarith [hz0.2, hs₁1]
        · push Not at hlt0 hgt1
          rw [min_eq_right hgt1, max_eq_right hlt0, sub_self, abs_zero]; positivity
    have hz1_abs : |z 1| ≤ 3 * ε / 16 := by dsimp only [r_s] at hz1; exact abs_le.mpr ⟨by linarith [hz1.1], by linarith [hz1.2]⟩
    have hw_sq : (z 2) ^ 2 + (z 3) ^ 2 ≤ (ε / 8) ^ 2 := by
      have hsq : ‖(euc4ToEuc2Prod z).2‖ ^ 2 = (z 2) ^ 2 + (z 3) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]
      rw [← hsq]; dsimp only [r_out] at hzw; nlinarith [norm_nonneg (euc4ToEuc2Prod z).2]
    have hsq : ‖z - q‖ ^ 2 < ε ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp only [q, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, sub_zero, Real.norm_eq_abs, sq_abs]
      have h1' : (z 0 - t_cl) ^ 2 ≤ (ε / 4) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 0 - t_cl)]
      have h2' : (z 1) ^ 2 ≤ (3 * ε / 16) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 1)]
      nlinarith
    nlinarith [norm_nonneg (z - q)]
  obtain ⟨Φ_slide, hΦ_out, _, hΦ_shift⟩ := swV3BGlue04_guidedTube_slide_diffeo
    Metric.isOpen_thickening hcd hbij hinj hs₁0 (by show 0 < ε / 8; linarith) (by show 0 < ε / 8; linarith)
    (by show 0 < 3 * (ε / 16); linarith) (by show 0 < ε / 16; linarith)
    (by show ε / 16 < ε / 8; linarith) hK_sub
  refine ⟨d, t_max, ε, ε / 16, w_att, Ψ_aff, Φ_slide, hd, ht0, hε, by linarith, hw_att,
    fun x hx => hΦ_out x fun ⟨z, hz, hzEq⟩ => hx ⟨z, hK_sub ⟨Set.Ioo_subset_Icc_self hz.1,
      Set.Ioo_subset_Icc_self hz.2.1, hz.2.2.le⟩, hzEq⟩,
    h0, h1, fun t y₁ w ht hy₁ hw => ?_⟩
  have hsh := hΦ_shift t y₁ w (by show |t| ≤ ε / 8; linarith) (by show |y₁| ≤ 3 * (ε / 16) / 3; linarith) hw
  simpa only [zero_add] using hsh

/-- **Compactly-Supported Zero-ODE Planar `SO(4)` Rotation (`swV3BGlue04_planarRot4D`)**:
Rotates coordinates `(i, j)` (`i ≠ j : Fin 4`) by `α` on `‖z‖ ≤ r_in` and equals `id` for `‖z‖ ≥ r_out`,
preserving `‖z‖²` identically everywhere (exact closed-form inverse `-α`). -/
def swV3BGlue04_planarRot4D (i j : Fin 4) (hij : i ≠ j) {r_in r_out : ℝ}
    (_hrin : 0 < r_in) (_hrio : r_in < r_out) (α : ℝ) : SmoothEucDiffeo 4 := by
  let cut : Euc4 → ℝ := fun z =>
    1 - Real.smoothTransition ((‖z‖ ^ 2 - r_in ^ 2) / (r_out ^ 2 - r_in ^ 2))
  let R : ℝ → Euc4 → Euc4 := fun a z =>
    WithLp.toLp 2 fun k : Fin 4 =>
      if k = i then Real.cos (a * cut z) * z i - Real.sin (a * cut z) * z j
      else if k = j then Real.sin (a * cut z) * z i + Real.cos (a * cut z) * z j
      else z k
  have hnsq_eq (a : ℝ) (z : Euc4) : ‖R a z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    have hcs := Real.cos_sq_add_sin_sq (a * cut z)
    have hpair : ((R a z) i) ^ 2 + ((R a z) j) ^ 2 = (z i) ^ 2 + (z j) ^ 2 := by
      have hRi : (R a z) i = Real.cos (a * cut z) * z i - Real.sin (a * cut z) * z j := by simp [R]
      have hRj : (R a z) j = Real.sin (a * cut z) * z i + Real.cos (a * cut z) * z j := by simp [R, hij.symm]
      rw [hRi, hRj]; linear_combination ((z i) ^ 2 + (z j) ^ 2) * hcs
    have hother : ∀ k ∈ (Finset.univ.erase i).erase j, ((R a z) k) ^ 2 = (z k) ^ 2 := fun k hk => by
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [R, hki, hkj]
    have hsum_eq (f : Fin 4 → ℝ) :
        ∑ x : Fin 4, f x = f i + f j + ∑ x ∈ (Finset.univ.erase i).erase j, f x := by
      rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i),
          ← Finset.add_sum_erase (Finset.univ.erase i) f (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
          add_assoc]
    rw [hsum_eq (fun x => ((R a z) x) ^ 2), hsum_eq (fun x => (z x) ^ 2), hpair, Finset.sum_congr rfl hother]
  have hcut_inv (a : ℝ) (z : Euc4) : cut (R a z) = cut z := by dsimp only [cut]; rw [hnsq_eq]
  have hinv (a : ℝ) (z : Euc4) : R (-a) (R a z) = z := by
    have hc : cut (R a z) = cut z := hcut_inv a z
    have hcs := Real.cos_sq_add_sin_sq (a * cut z)
    have hRi : (R a z) i = Real.cos (a * cut z) * z i - Real.sin (a * cut z) * z j := by simp [R]
    have hRj : (R a z) j = Real.sin (a * cut z) * z i + Real.cos (a * cut z) * z j := by simp [R, hij.symm]
    ext k
    by_cases hki : k = i
    · subst hki
      change (if k = k then Real.cos (-a * cut (R a z)) * (R a z) k - Real.sin (-a * cut (R a z)) * (R a z) j else _) = z k
      rw [ite_eq_left rfl, hc, hRi, hRj, neg_mul, Real.cos_neg, Real.sin_neg]
      linear_combination z k * hcs
    · by_cases hkj : k = j
      · subst hkj
        change (if k = i then _ else if k = k then Real.sin (-a * cut (R a z)) * (R a z) i + Real.cos (-a * cut (R a z)) * (R a z) k else _) = z k
        rw [ite_eq_right hki, ite_eq_left rfl, hc, hRi, hRj, neg_mul, Real.cos_neg, Real.sin_neg]
        linear_combination z k * hcs
      · change (if k = i then _ else if k = j then _ else (R a z) k) = z k
        rw [ite_eq_right hki, ite_eq_right hkj]
        simp [R, hki, hkj]
  have hcut_cd : ContDiff ℝ ∞ cut := by
    have hsq : ContDiff ℝ ∞ (fun z : Euc4 => ‖z‖ ^ 2) := by
      have hEq : (fun z : Euc4 => ‖z‖ ^ 2) = fun z => (z 0) ^ 2 + (z 1) ^ 2 + (z 2) ^ 2 + (z 3) ^ 2 := by
        funext z; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        simp only [Real.norm_eq_abs, sq_abs]
      rw [hEq]
      exact ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.pow 2).add
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.pow 2)).add
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff.pow 2)).add
        ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.pow 2)
    exact contDiff_const.sub (Real.smoothTransition.contDiff.comp ((hsq.sub contDiff_const).div_const _))
  have hR_cd (a : ℝ) : ContDiff ℝ ∞ (R a) := by
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.contDiff.comp (contDiff_pi.mpr fun k => ?_)
    have hp (m : Fin 4) : ContDiff ℝ ∞ (fun z : Euc4 => z m) := (EuclideanSpace.proj (𝕜 := ℝ) m).contDiff
    have hco : ContDiff ℝ ∞ (fun z : Euc4 => Real.cos (a * cut z)) := Real.contDiff_cos.comp (contDiff_const.mul hcut_cd)
    have hsi : ContDiff ℝ ∞ (fun z : Euc4 => Real.sin (a * cut z)) := Real.contDiff_sin.comp (contDiff_const.mul hcut_cd)
    by_cases hki : k = i
    · subst hki; simpa using (hco.mul (hp k)).sub (hsi.mul (hp j))
    · by_cases hkj : k = j
      · subst hkj; simpa [hki] using (hsi.mul (hp i)).add (hco.mul (hp k))
      · simpa [hki, hkj] using hp k
  exact ⟨⟨R α, R (-α), hinv α, fun z => by simpa [neg_neg] using hinv (-α) z⟩, hR_cd α, hR_cd (-α)⟩

lemma swV3BGlue04_planarRot4D_id_outside (i j : Fin 4) (hij : i ≠ j) {r_in r_out : ℝ}
    (hrin : 0 < r_in) (hrio : r_in < r_out) (α : ℝ) {z : Euc4} (hz : r_out ≤ ‖z‖) :
    (swV3BGlue04_planarRot4D i j hij hrin hrio α).toEquiv z = z := by
  have hden : 0 < r_out ^ 2 - r_in ^ 2 := by nlinarith
  have htr : Real.smoothTransition ((‖z‖ ^ 2 - r_in ^ 2) / (r_out ^ 2 - r_in ^ 2)) = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div hden).mpr (by nlinarith [norm_nonneg z]))
  ext k; unfold swV3BGlue04_planarRot4D; simp only [Equiv.coe_fn_mk, htr, sub_self,
    mul_zero, Real.cos_zero, Real.sin_zero, one_mul, zero_mul, sub_zero, zero_add]
  split_ifs with h1 h2
  · rw [h1]
  · rw [h2]
  · rfl

lemma swV3BGlue04_planarRot4D_inner (i j : Fin 4) (hij : i ≠ j) {r_in r_out : ℝ}
    (hrin : 0 < r_in) (hrio : r_in < r_out) (α : ℝ) {z : Euc4} (hz : ‖z‖ ≤ r_in) :
    (swV3BGlue04_planarRot4D i j hij hrin hrio α).toEquiv z =
      WithLp.toLp 2 fun k : Fin 4 =>
        if k = i then Real.cos α * z i - Real.sin α * z j
        else if k = j then Real.sin α * z i + Real.cos α * z j
        else z k := by
  have hden : 0 < r_out ^ 2 - r_in ^ 2 := by nlinarith
  have htr : Real.smoothTransition ((‖z‖ ^ 2 - r_in ^ 2) / (r_out ^ 2 - r_in ^ 2)) = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg z]) hden.le)
  ext k; unfold swV3BGlue04_planarRot4D
  simp only [Equiv.coe_fn_mk, htr, sub_zero, mul_one]

#print axioms swV3BGlue04_coord0_iterShift_diffeo
#print axioms swV3BGlue04_rigidBox_slide_euc4
#print axioms swV3BGlue04_guidedTube_slide_diffeo
#print axioms swV3BGlue04_actualPartnerCap_guidedSlide
#print axioms swV3BGlue04_planarRot4D

end Poincare4DModern.Core
