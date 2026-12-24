/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1PreFlatA0_4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02Y3_OrientedSourceGerms4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Endgame Step 1 Pre-Slide Slice A: Subspace-Fixing Local Germ (`SwFinal_99B_Step1PreFlatA_4D`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1PreFlatA_4D`)

Zero-`SwFinal_99B`-dependency universal Banach-contraction germ realization
`s1pf_subspace_fixing_local_germ`: for ANY linear subspace `W : Submodule ℝ Euc4`,
any continuous invertible path `T t` fixing `W` with `T 0 = id`, and any `C^∞` germ `f`
fixing `W` near `0` with `fderiv ℝ f 0 = T 1`, constructs `ψ : SmoothEucDiffeo 4`
supported in `ball 0 R` matching `f` near `0` and fixing EVERY `w ∈ W` pointwise!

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

section SubspaceGerm

private def s1pfRadCut (r : ℝ) (x : Euc 4) : ℝ :=
  Real.smoothTransition ((4 * r ^ 2 - ‖x‖ ^ 2) / (3 * r ^ 2))

private lemma s1pfRadCut_cd (r : ℝ) : ContDiff ℝ ∞ (s1pfRadCut r) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _)

private lemma s1pfRadCut_one {r : ℝ} (hr : 0 < r) {x : Euc 4} (hx : ‖x‖ ≤ r) : s1pfRadCut r x = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by positivity)]; nlinarith [norm_nonneg x])

private lemma s1pfRadCut_zero {r : ℝ} (hr : 0 < r) {x : Euc 4} (hx : 2 * r ≤ ‖x‖) : s1pfRadCut r x = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg x]) (by positivity))

private lemma s1pfRadCut_scale {r : ℝ} (hr : 0 < r) (x : Euc 4) :
    s1pfRadCut r x = s1pfRadCut 1 (r⁻¹ • x) := by
  unfold s1pfRadCut; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), mul_pow]
  congr 1; field_simp [hr.ne']

private theorem s1pf_localLinearStep_fixW (W : Submodule ℝ Euc4) {R : ℝ} (hR : 0 < R) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ A : Euc4 →L[ℝ] Euc4, ‖A‖ < δ → (∀ w ∈ W, A w = 0) →
      ∃ ψ : SmoothEucDiffeo 4, (∀ x, R ≤ ‖x‖ → ψ.toEquiv x = x) ∧
        (∀ w ∈ W, ψ.toEquiv w = w) ∧ (ψ.toEquiv : Euc4 → Euc4) =ᶠ[𝓝 0] fun x => x + A x := by
  let χ : ContDiffBump (0 : Euc4) := ⟨R / 2, R, half_pos hR, half_lt_self hR⟩
  let b : Euc4 → Euc4 := fun x => χ x • x
  have hb : ContDiff ℝ ∞ b := χ.contDiff.smul contDiff_id
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Euc4) R).exists_bound_of_continuousOn
    (hb.continuous_fderiv (by simp)).continuousOn
  let B := max C 1
  have hB : 0 < B := zero_lt_one.trans_le (le_max_right _ _)
  have hbound (x : Euc4) : ‖fderiv ℝ b x‖ ≤ B := by
    by_cases hx : ‖x‖ ≤ R
    · exact (hC x (mem_closedBall_zero_iff.mpr hx)).trans (le_max_left _ _)
    · have he : b =ᶠ[𝓝 x] fun _ => (0 : Euc4) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (lt_of_not_ge hx)] with y hy
        change χ y • y = 0; rw [χ.zero_of_le_dist (by simpa [χ, dist_zero_right] using hy.le), zero_smul]
      rw [he.fderiv_eq]; simpa using hB.le
  refine ⟨1 / (2 * B), by positivity, fun A hA hAW => ?_⟩
  let g : Euc4 → Euc4 := fun x => A (b x)
  have hg : ContDiff ℝ ∞ g := A.contDiff.comp hb
  have hsmall (x : Euc4) : ‖fderiv ℝ g x‖ ≤ 1 / 2 := by
    rw [show fderiv ℝ g x = A.comp (fderiv ℝ b x) from
      (A.hasFDerivAt.comp x ((hb.differentiable (by simp) x).hasFDerivAt)).fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul_of_nonneg_left (hbound x) (norm_nonneg A)).trans
        (by have := (lt_div_iff₀ (by positivity : 0 < 2 * B)).mp hA; linarith))
  refine ⟨banachContractionDiffeoEuc g hg hsmall, fun x hx => ?_, fun w hw => ?_, ?_⟩
  · change x + A (χ x • x) = x
    rw [χ.zero_of_le_dist (by simpa [χ, dist_zero_right] using hx), zero_smul, map_zero, add_zero]
  · change w + A (χ w • w) = w
    rw [hAW (χ w • w) (W.smul_mem (χ w) hw), add_zero]
  · filter_upwards [Metric.ball_mem_nhds (0 : Euc4) (half_pos hR)] with x hx
    change x + A (χ x • x) = x + A x
    rw [χ.one_of_mem_closedBall (ball_subset_closedBall hx), one_smul]

private theorem s1pf_realizeError_fixW (W : Submodule ℝ Euc4) {r_dom : ℝ} (hr_dom : 0 < r_dom)
    {h : Euc4 → Euc4} (hh_cd : ContDiffOn ℝ ∞ h (Metric.ball (0 : Euc4) r_dom))
    (hh_0 : h 0 = 0) (hh_fd0 : fderiv ℝ h 0 = 0)
    (hh_W : ∀ w ∈ Metric.ball (0 : Euc4) r_dom, w ∈ W → h w = 0) :
    ∃ (r₁ : ℝ) (Ψ_err : SmoothEucDiffeo 4),
      0 < r₁ ∧ 2 * r₁ < r_dom ∧
      (∀ x : Euc4, 2 * r₁ ≤ ‖x‖ → Ψ_err.toEquiv x = x) ∧
      (∀ w ∈ W, Ψ_err.toEquiv w = w) ∧
      (∀ x : Euc4, ‖x‖ ≤ r₁ → Ψ_err.toEquiv x = x + h x) := by
  obtain ⟨Cχ, hCχ⟩ := (isCompact_closedBall (0 : Euc4) 2).exists_bound_of_continuousOn
    ((s1pfRadCut_cd 1).continuous_fderiv (by simp)).continuousOn
  let C_b : ℝ := max 1 Cχ
  have hCb_pos : 0 < C_b := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hχ1_bd (y : Euc4) : ‖fderiv ℝ (s1pfRadCut 1) y‖ ≤ C_b := by
    by_cases hy : ‖y‖ ≤ 2
    · exact (hCχ y (mem_closedBall_zero_iff.mpr hy)).trans (le_max_right _ _)
    · have hev : s1pfRadCut 1 =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (not_le.mp hy)] with z hz
        exact s1pfRadCut_zero zero_lt_one (by linarith)
      rw [hev.fderiv_eq, fderiv_fun_const]; simp [hCb_pos.le]
  let ε : ℝ := 1 / (4 * (2 * C_b + 1))
  have hε_pos : 0 < ε := by positivity
  have hfd_cont : ContinuousAt (fderiv ℝ h) 0 := by
    have hca := (hh_cd.continuousOn_fderivWithin Metric.isOpen_ball.uniqueDiffOn (by simp)).continuousAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_dom))
    refine hca.congr ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_dom)] with x hx
    exact fderivWithin_of_isOpen Metric.isOpen_ball hx
  obtain ⟨ρ₀, hρ₀_pos, hρ₀_lt⟩ := Metric.continuousAt_iff.mp hfd_cont ε hε_pos
  let r₁ : ℝ := min (r_dom / 4) (ρ₀ / 4)
  have hr₁_pos : 0 < r₁ := lt_min (by positivity) (by positivity)
  have h2r₁_dom : 2 * r₁ < r_dom := by have : r₁ ≤ r_dom / 4 := min_le_left _ _; linarith
  have h2r₁_ρ₀ : 2 * r₁ < ρ₀ := by have : r₁ ≤ ρ₀ / 4 := min_le_right _ _; linarith
  have hfd_small (x : Euc4) (hx : ‖x‖ ≤ 2 * r₁) : ‖fderiv ℝ h x‖ ≤ ε := by
    have h1 := hρ₀_lt (show dist x 0 < ρ₀ by rw [dist_zero_right]; linarith)
    rw [hh_fd0, dist_zero_right] at h1; exact h1.le
  have hh_small (x : Euc4) (hx : ‖x‖ ≤ 2 * r₁) : ‖h x‖ ≤ 2 * r₁ * ε := by
    have hmv := (convex_closedBall (0 : Euc4) (2 * r₁)).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hh_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr
        (by linarith [mem_closedBall_zero_iff.mp hz])))).differentiableAt (by simp))
      (fun z hz => hfd_small z (mem_closedBall_zero_iff.mp hz))
      (Metric.mem_closedBall_self (by positivity)) (mem_closedBall_zero_iff.mpr hx)
    rw [hh_0, sub_zero, sub_zero] at hmv; nlinarith [hε_pos]
  let g (x : Euc4) : Euc4 := s1pfRadCut r₁ x • h x
  have hg_zero (x : Euc4) (hx : 2 * r₁ ≤ ‖x‖) : g x = 0 := by simp [g, s1pfRadCut_zero hr₁_pos hx]
  have hg_cd : ContDiff ℝ ∞ g := by
    rw [contDiff_iff_contDiffAt]; intro x
    by_cases hx : ‖x‖ < r_dom
    · exact (s1pfRadCut_cd r₁).contDiffAt.smul (hh_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx)))
    · have hev : g =ᶠ[𝓝 x] fun _ => (0 : Euc4) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (show 2 * r₁ < ‖x‖ by linarith [not_lt.mp hx])] with y hy
        exact hg_zero y hy.le
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hχr_bd (x : Euc4) : ‖fderiv ℝ (s1pfRadCut r₁) x‖ ≤ C_b / r₁ := by
    rw [show s1pfRadCut r₁ = fun y => s1pfRadCut 1 (r₁⁻¹ • y) from funext (s1pfRadCut_scale hr₁_pos)]
    have hcomp := ((s1pfRadCut_cd 1).differentiable (by simp) _).hasFDerivAt.comp x
      ((r₁⁻¹ • ContinuousLinearMap.id ℝ Euc4).hasFDerivAt)
    change ‖fderiv ℝ (s1pfRadCut 1 ∘ (r₁⁻¹ • ContinuousLinearMap.id ℝ Euc4)) x‖ ≤ C_b / r₁
    rw [hcomp.fderiv]
    calc ‖(fderiv ℝ (s1pfRadCut 1) (r₁⁻¹ • x)).comp (r₁⁻¹ • ContinuousLinearMap.id ℝ Euc4)‖
        ≤ ‖fderiv ℝ (s1pfRadCut 1) (r₁⁻¹ • x)‖ * ‖r₁⁻¹ • ContinuousLinearMap.id ℝ Euc4‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ C_b * r₁⁻¹ := mul_le_mul (hχ1_bd _)
          (by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr₁_pos.le)]
              exact mul_le_of_le_one_right (inv_nonneg.mpr hr₁_pos.le) ContinuousLinearMap.norm_id_le)
          (norm_nonneg _) hCb_pos.le
      _ = C_b / r₁ := by rw [div_eq_mul_inv]
  have hg_bd (x : Euc4) : ‖fderiv ℝ g x‖ ≤ 1 / 2 := by
    by_cases hx : ‖x‖ ≤ 2 * r₁
    · have hh_d : DifferentiableAt ℝ h x :=
        (hh_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (by linarith)))).differentiableAt (by simp)
      have hfd := (((s1pfRadCut_cd r₁).differentiable (by simp) x).hasFDerivAt.smul hh_d.hasFDerivAt).fderiv
      change ‖fderiv ℝ (s1pfRadCut r₁ • h) x‖ ≤ 1 / 2; rw [hfd]
      have h1 : ‖(fderiv ℝ (s1pfRadCut r₁) x).smulRight (h x)‖ ≤ (C_b / r₁) * (2 * r₁ * ε) :=
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => by
          simp only [ContinuousLinearMap.smulRight_apply, norm_smul]
          calc ‖fderiv ℝ (s1pfRadCut r₁) x y‖ * ‖h x‖
              ≤ (‖fderiv ℝ (s1pfRadCut r₁) x‖ * ‖y‖) * ‖h x‖ := mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
            _ ≤ ((C_b / r₁) * ‖y‖) * (2 * r₁ * ε) := mul_le_mul (mul_le_mul_of_nonneg_right (hχr_bd x) (norm_nonneg _)) (hh_small x hx) (norm_nonneg _) (by positivity)
            _ = (C_b / r₁) * (2 * r₁ * ε) * ‖y‖ := by ring
      have h2 : ‖s1pfRadCut r₁ x • fderiv ℝ h x‖ ≤ ε := by
        dsimp only [s1pfRadCut]
        rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)).trans (hfd_small x hx)
      have hsimp : (C_b / r₁) * (2 * r₁ * ε) + ε = 1 / 4 := by
        dsimp only [ε]; field_simp [hr₁_pos.ne', (show (2 * C_b + 1 : ℝ) ≠ 0 by positivity)]
      exact (norm_add_le _ _).trans (by linarith [h1, h2, hsimp])
    · have hev : g =ᶠ[𝓝 x] fun _ => (0 : Euc4) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (not_le.mp hx)] with y hy
        exact hg_zero y hy.le
      rw [hev.fderiv_eq, fderiv_fun_const]; norm_num
  refine ⟨r₁, banachContractionDiffeoEuc g hg_cd hg_bd, hr₁_pos, h2r₁_dom,
    fun x hx => by change x + g x = x; rw [hg_zero x hx, add_zero],
    fun w hw => ?_, fun x hx => by change x + s1pfRadCut r₁ x • h x = x + h x; rw [s1pfRadCut_one hr₁_pos hx, one_smul]⟩
  change w + g w = w
  by_cases hwr : ‖w‖ < r_dom
  · simp [g, hh_W w (mem_ball_zero_iff.mpr hwr) hw]
  · rw [hg_zero w (by linarith [not_lt.mp hwr]), add_zero]

/-- **Universal Subspace-Fixing Local Germ (`s1pf_subspace_fixing_local_germ`)**:
For any linear subspace `W : Submodule ℝ Euc4`, any continuous invertible path `T t` fixing `W`
with `T 0 = id`, and any `C^∞` germ `f` fixing `W` near `0` with `fderiv ℝ f 0 = T 1`, produces
`ψ : SmoothEucDiffeo 4` supported in `ball 0 R` with `ψ =ᶠ[𝓝 0] f` and `∀ w ∈ W, ψ w = w`! -/
theorem s1pf_subspace_fixing_local_germ (W : Submodule ℝ Euc4)
    {T : ℝ → Euc4 →L[ℝ] Euc4} (hT : Continuous T) (hdet : ∀ t, (T t).det ≠ 0)
    (hT0 : T 0 = ContinuousLinearMap.id ℝ Euc4) (hTW : ∀ t, ∀ w ∈ W, T t w = w)
    {f : Euc4 → Euc4} {U : Set Euc4} (hU : U ∈ 𝓝 (0 : Euc4)) (hf : ContDiffOn ℝ ∞ f U)
    (hf0 : f 0 = 0) (hfd : fderiv ℝ f 0 = T 1)
    (hfW : ∀ᶠ x in 𝓝 (0 : Euc4), x ∈ W → f x = x) {R : ℝ} (hR : 0 < R) :
    ∃ ψ : SmoothEucDiffeo 4, (∀ x, R ≤ ‖x‖ → ψ.toEquiv x = x) ∧
      (∀ w ∈ W, ψ.toEquiv w = w) ∧ (ψ.toEquiv : Euc4 → Euc4) =ᶠ[𝓝 0] f := by
  have hLin : ∃ φ : SmoothEucDiffeo 4, (∀ x, R ≤ ‖x‖ → φ.toEquiv x = x) ∧
      (∀ w ∈ W, φ.toEquiv w = w) ∧ (φ.toEquiv : Euc4 → Euc4) =ᶠ[𝓝 0] (T 1 : Euc4 → Euc4) := by
    obtain ⟨δ, hδ, step⟩ := s1pf_localLinearStep_fixW W hR
    let P_set : Set ℝ := {t : ℝ | ∃ φ : SmoothEucDiffeo 4, (∀ x, R ≤ ‖x‖ → φ.toEquiv x = x) ∧
      (∀ w ∈ W, φ.toEquiv w = w) ∧ (φ.toEquiv : Euc4 → Euc4) =ᶠ[𝓝 0] (T t : Euc4 → Euc4)}
    have loc (t : ℝ) : ∀ᶠ s in 𝓝 t, s ∈ P_set ↔ t ∈ P_set := by
      let E := (T t).toContinuousLinearEquivOfDetNeZero (hdet t)
      have hEW_inv (w : Euc4) (hw : w ∈ W) : E.symm w = w := E.symm_apply_eq.mpr (hTW t w hw).symm
      let a (s : ℝ) := (T s - T t).comp E.symm.toContinuousLinearMap
      have hc : Continuous a := (hT.sub continuous_const).clm_comp continuous_const
      have haW (s : ℝ) (w : Euc4) (hw : w ∈ W) : a s w = 0 := by
        simp [a, hEW_inv w hw, hTW s w hw, hTW t w hw]
      have near : ∀ᶠ s in 𝓝 t, ‖a s‖ < δ :=
        (isOpen_lt hc.norm continuous_const).mem_nhds (by simpa [a] using hδ)
      filter_upwards [near] with s hs
      obtain ⟨ψ, hout, hfixW, hin⟩ := step (a s) hs (haW s)
      have htend : Tendsto (T t) (𝓝 0) (𝓝 0) := by simpa using (T t).continuous.tendsto (0 : Euc4)
      have transport : ∀ᶠ x in 𝓝 0, ψ.toEquiv (T t x) = T s x := by
        filter_upwards [htend.eventually hin] with x hx
        change ψ.toEquiv (T t x) = T t x + a s (T t x) at hx
        rw [hx]; have he : E.symm (T t x) = x := E.symm_apply_apply x
        simp only [a, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, he, sub_apply]; abel
      constructor
      · rintro ⟨φ, hφ, hφW, hg⟩
        refine ⟨φ.trans ψ.symm, fun x hx => ?_, fun w hw => ?_, ?_⟩
        · change ψ.toEquiv.symm (φ.toEquiv x) = x; rw [hφ x hx]; exact ψ.toEquiv.symm_apply_eq.mpr (hout x hx).symm
        · change ψ.toEquiv.symm (φ.toEquiv w) = w; rw [hφW w hw]; exact ψ.toEquiv.symm_apply_eq.mpr (hfixW w hw).symm
        · filter_upwards [hg, transport] with x hx hy
          change ψ.toEquiv.symm (φ.toEquiv x) = T t x; rw [hx, ← hy, Equiv.symm_apply_apply]
      · rintro ⟨φ, hφ, hφW, hg⟩
        refine ⟨φ.trans ψ, fun x hx => by change ψ.toEquiv (φ.toEquiv x) = x; rw [hφ x hx, hout x hx],
          fun w hw => by change ψ.toEquiv (φ.toEquiv w) = w; rw [hφW w hw, hfixW w hw], ?_⟩
        filter_upwards [hg, transport] with x hx hy; change ψ.toEquiv (φ.toEquiv x) = T s x; rw [hx, hy]
    have hP_clopen : IsClopen P_set :=
      ⟨isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun t ht => (loc t).mono fun s hs hu => ht (hs.mp hu)),
       isOpen_iff_mem_nhds.mpr fun t ht => (loc t).mono fun s hs => hs.mpr ht⟩
    have h0 : (0 : ℝ) ∈ P_set := ⟨SmoothEucDiffeo.refl 4, fun _ _ => rfl, fun _ _ => rfl, by rw [hT0]; exact EventuallyEq.rfl⟩
    have huniv := hP_clopen.eq_univ ⟨0, h0⟩
    change (1 : ℝ) ∈ P_set; rw [huniv]; exact Set.mem_univ _
  obtain ⟨φ, hφ_out, hφ_W, hφ_ev⟩ := hLin
  let L := (T 1).toContinuousLinearEquivOfDetNeZero (hdet 1)
  have hLW_inv (w : Euc4) (hw : w ∈ W) : L.symm w = w := L.symm_apply_eq.mpr (hTW 1 w hw).symm
  let g : Euc4 → Euc4 := fun x => L.symm (f x)
  let h : Euc4 → Euc4 := fun x => g x - x
  have hGood : ∀ᶠ x in 𝓝 (0 : Euc4), x ∈ U ∧ (x ∈ W → f x = x) := Filter.eventually_and.mpr ⟨hU, hfW⟩
  obtain ⟨r_u, hru0, hru_sub⟩ := Metric.eventually_nhds_iff.mp hGood
  let r_dom : ℝ := min r_u R
  have hrd0 : 0 < r_dom := lt_min hru0 hR
  have hdom_sub : Metric.ball (0 : Euc4) r_dom ⊆ U := fun x hx =>
    (hru_sub (lt_of_lt_of_le (Metric.mem_ball.mp hx) (min_le_left _ _))).1
  have hh_cd : ContDiffOn ℝ ∞ h (Metric.ball (0 : Euc4) r_dom) :=
    (L.symm.contDiff.comp_contDiffOn (hf.mono hdom_sub)).sub contDiffOn_id
  have hh_0 : h 0 = 0 := by simp [h, g, hf0]
  have hh_fd0 : fderiv ℝ h 0 = 0 := by
    have hdg : HasFDerivAt g (L.symm.toContinuousLinearMap.comp (T 1)) 0 := by
      have h1 := ((hf.contDiffAt hU).differentiableAt (by simp)).hasFDerivAt
      rw [hfd] at h1; exact L.symm.hasFDerivAt.comp 0 h1
    have hdh : HasFDerivAt h (L.symm.toContinuousLinearMap.comp (T 1) - ContinuousLinearMap.id ℝ Euc4) 0 :=
      hdg.sub (hasFDerivAt_id 0)
    rw [hdh.fderiv]; ext v : 1
    change L.symm (T 1 v) - v = 0
    have heq : L.symm (T 1 v) = v := L.symm_apply_apply v
    rw [heq, sub_self]
  have hh_W (w : Euc4) (hw_ball : w ∈ Metric.ball (0 : Euc4) r_dom) (hwW : w ∈ W) : h w = 0 := by
    have hfw : f w = w := (hru_sub (lt_of_lt_of_le (Metric.mem_ball.mp hw_ball) (min_le_left _ _))).2 hwW
    simp [h, g, hfw, hLW_inv w hwW]
  obtain ⟨r₁, ψ_err, hr₁0, h2r₁, hψe_out, hψe_W, hψe_in⟩ := s1pf_realizeError_fixW W hrd0 hh_cd hh_0 hh_fd0 hh_W
  have htend_g : Tendsto g (𝓝 0) (𝓝 0) := by
    have hc : ContinuousAt g 0 := L.symm.continuous.continuousAt.comp ((hf.continuousOn.continuousAt hU))
    simpa [g, hf0] using hc.tendsto
  refine ⟨ψ_err.trans φ, fun x hx => ?_, fun w hw => ?_, ?_⟩
  · change φ.toEquiv (ψ_err.toEquiv x) = x
    rw [hψe_out x (by linarith [h2r₁.trans_le (min_le_right r_u R)]), hφ_out x hx]
  · change φ.toEquiv (ψ_err.toEquiv w) = w; rw [hψe_W w hw, hφ_W w hw]
  · filter_upwards [Metric.ball_mem_nhds (0 : Euc4) hr₁0, htend_g.eventually hφ_ev] with x hx hφg
    change φ.toEquiv (ψ_err.toEquiv x) = f x
    have hxe : ψ_err.toEquiv x = g x := by rw [hψe_in x (mem_ball_zero_iff.mp hx).le]; simp [h]
    rw [hxe, hφg]; exact L.apply_symm_apply (f x)

end SubspaceGerm

#print axioms Poincare4DModern.Core.s1pf_subspace_fixing_local_germ

end Poincare4DModern.Core
