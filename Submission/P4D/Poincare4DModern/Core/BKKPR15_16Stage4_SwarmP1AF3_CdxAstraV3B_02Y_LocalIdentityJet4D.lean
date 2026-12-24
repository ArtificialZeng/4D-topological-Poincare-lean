import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18SmoothSurgeryCore4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Localize the nonlinear part of a framed source coordinate change.
The derivative estimate is the four-dimensional version of the radial cutoff
argument in S31S_00E2. -/

noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

private def radialCutoff (r : ℝ) (x : Euc 4) : ℝ :=
  Real.smoothTransition ((4 * r ^ 2 - ‖x‖ ^ 2) / (3 * r ^ 2))

private lemma radialCutoff_cd (r : ℝ) : ContDiff ℝ ∞ (radialCutoff r) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _)

private lemma radialCutoff_bounds (r : ℝ) (x : Euc 4) :
    0 ≤ radialCutoff r x ∧ radialCutoff r x ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private lemma radialCutoff_one {r : ℝ} (hr : 0 < r) {x : Euc 4} (hx : ‖x‖ ≤ r) :
    radialCutoff r x = 1 :=
  Real.smoothTransition.one_of_one_le (by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 3 * r ^ 2)]
    nlinarith [norm_nonneg x])

private lemma radialCutoff_zero {r : ℝ} (hr : 0 < r) {x : Euc 4} (hx : 2 * r ≤ ‖x‖) :
    radialCutoff r x = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg x]) (by positivity))

private lemma radialCutoff_scale {r : ℝ} (hr : 0 < r) (x : Euc 4) :
    radialCutoff r x = radialCutoff 1 (r⁻¹ • x) := by
  unfold radialCutoff
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), mul_pow]
  congr 1; field_simp [hr.ne']

private lemma realizeError
    {r_dom : ℝ} (hr_dom : 0 < r_dom)
    {h : Euc 4 → Euc 4} (hh_cd : ContDiffOn ℝ ∞ h (Metric.ball (0 : Euc 4) r_dom))
    (hh_0 : h 0 = 0) (hh_fd0 : fderiv ℝ h 0 = 0) :
    ∃ (r₁ : ℝ) (Ψ_err : SmoothEucDiffeo 4),
      0 < r₁ ∧ 2 * r₁ < r_dom ∧
      (∀ x : Euc 4, 2 * r₁ ≤ ‖x‖ → Ψ_err.toEquiv x = x) ∧
      (∀ x : Euc 4, ‖x‖ ≤ r₁ → Ψ_err.toEquiv x = x + h x) := by
  obtain ⟨Cχ, hCχ⟩ := (isCompact_closedBall (0 : Euc 4) 2).exists_bound_of_continuousOn
    ((radialCutoff_cd 1).continuous_fderiv (by simp)).continuousOn
  let C_b : ℝ := max 1 Cχ
  have hCb_pos : 0 < C_b := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hχ1_bd (y : Euc 4) : ‖fderiv ℝ (radialCutoff 1) y‖ ≤ C_b := by
    by_cases hy : ‖y‖ ≤ 2
    · exact (hCχ y (mem_closedBall_zero_iff.mpr hy)).trans (le_max_right _ _)
    · have hev : radialCutoff 1 =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (not_le.mp hy)] with z hz
        exact radialCutoff_zero zero_lt_one (by linarith)
      rw [hev.fderiv_eq, fderiv_fun_const]; simp [hCb_pos.le]
  let ε : ℝ := 1 / (4 * (2 * C_b + 1))
  have hε_pos : 0 < ε := by positivity
  have hfd_cont : ContinuousAt (fderiv ℝ h) 0 := by
    have h1 := hh_cd.continuousOn_fderivWithin Metric.isOpen_ball.uniqueDiffOn (by simp)
    have hca := h1.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_dom))
    refine hca.congr ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_dom)] with x hx
    exact fderivWithin_of_isOpen Metric.isOpen_ball hx
  obtain ⟨ρ₀, hρ₀_pos, hρ₀_lt⟩ := Metric.continuousAt_iff.mp hfd_cont ε hε_pos
  let r₁ : ℝ := min (r_dom / 4) (ρ₀ / 4)
  have hr₁_pos : 0 < r₁ := lt_min (by positivity) (by positivity)
  have h2r₁_dom : 2 * r₁ < r_dom := by have : r₁ ≤ r_dom / 4 := min_le_left _ _; linarith
  have h2r₁_ρ₀ : 2 * r₁ < ρ₀ := by have : r₁ ≤ ρ₀ / 4 := min_le_right _ _; linarith
  have hfd_small : ∀ x : Euc 4, ‖x‖ ≤ 2 * r₁ → ‖fderiv ℝ h x‖ ≤ ε := fun x hx => by
    have h1 := hρ₀_lt (show dist x 0 < ρ₀ by rw [dist_zero_right]; linarith)
    rw [hh_fd0, dist_zero_right] at h1; exact h1.le
  have hh_small : ∀ x : Euc 4, ‖x‖ ≤ 2 * r₁ → ‖h x‖ ≤ 2 * r₁ * ε := fun x hx => by
    have hdiff : ∀ z ∈ Metric.closedBall (0 : Euc 4) (2 * r₁), DifferentiableAt ℝ h z :=
      fun z hz => (hh_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr
        (by linarith [mem_closedBall_zero_iff.mp hz])))).differentiableAt (by simp)
    have hbd : ∀ z ∈ Metric.closedBall (0 : Euc 4) (2 * r₁), ‖fderiv ℝ h z‖ ≤ ε :=
      fun z hz => hfd_small z (mem_closedBall_zero_iff.mp hz)
    have hmv := (convex_closedBall (0 : Euc 4) (2 * r₁)).norm_image_sub_le_of_norm_fderiv_le hdiff hbd
      (Metric.mem_closedBall_self (by positivity)) (mem_closedBall_zero_iff.mpr hx)
    rw [hh_0, sub_zero, sub_zero] at hmv; nlinarith [hε_pos]
  let g (x : Euc 4) : Euc 4 := radialCutoff r₁ x • h x
  have hg_zero : ∀ x : Euc 4, 2 * r₁ ≤ ‖x‖ → g x = 0 := fun x hx => by
    simp [g, radialCutoff_zero hr₁_pos hx]
  have hg_cd : ContDiff ℝ ∞ g := by
    rw [contDiff_iff_contDiffAt]; intro x
    by_cases hx : ‖x‖ < r_dom
    · exact ((radialCutoff_cd r₁).contDiffAt).smul (hh_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx)))
    · have hev : g =ᶠ[𝓝 x] fun _ => (0 : Euc 4) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (show 2 * r₁ < ‖x‖ by linarith [not_lt.mp hx])] with y hy
        exact hg_zero y hy.le
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hχr_bd (x : Euc 4) : ‖fderiv ℝ (radialCutoff r₁) x‖ ≤ C_b / r₁ := by
    have heq : radialCutoff r₁ = fun y => radialCutoff 1 (r₁⁻¹ • y) := funext (radialCutoff_scale hr₁_pos)
    rw [heq]
    have hcomp := ((radialCutoff_cd 1).differentiable (by simp) _).hasFDerivAt.comp x
      ((r₁⁻¹ • ContinuousLinearMap.id ℝ (Euc 4)).hasFDerivAt)
    change ‖fderiv ℝ (radialCutoff 1 ∘ (r₁⁻¹ • ContinuousLinearMap.id ℝ (Euc 4))) x‖ ≤ C_b / r₁
    rw [hcomp.fderiv]
    calc ‖(fderiv ℝ (radialCutoff 1) (r₁⁻¹ • x)).comp (r₁⁻¹ • ContinuousLinearMap.id ℝ (Euc 4))‖
        ≤ ‖fderiv ℝ (radialCutoff 1) (r₁⁻¹ • x)‖ * ‖r₁⁻¹ • ContinuousLinearMap.id ℝ (Euc 4)‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ C_b * r₁⁻¹ := by
          refine mul_le_mul (hχ1_bd _) ?_ (norm_nonneg _) hCb_pos.le
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr₁_pos.le)]
          exact mul_le_of_le_one_right (inv_nonneg.mpr hr₁_pos.le) (ContinuousLinearMap.norm_id_le)
      _ = C_b / r₁ := by rw [div_eq_mul_inv]
  have hg_bd (x : Euc 4) : ‖fderiv ℝ g x‖ ≤ 1 / 2 := by
    by_cases hx : ‖x‖ ≤ 2 * r₁
    · have hh_d : DifferentiableAt ℝ h x :=
        (hh_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (by linarith)))).differentiableAt (by simp)
      have hχ_d : DifferentiableAt ℝ (radialCutoff r₁) x := (radialCutoff_cd r₁).differentiable (by simp) x
      have hfd := (hχ_d.hasFDerivAt.smul hh_d.hasFDerivAt).fderiv
      change ‖fderiv ℝ (radialCutoff r₁ • h) x‖ ≤ 1 / 2
      rw [hfd]
      have h1 : ‖(fderiv ℝ (radialCutoff r₁) x).smulRight (h x)‖ ≤ (C_b / r₁) * (2 * r₁ * ε) := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
        simp only [ContinuousLinearMap.smulRight_apply, norm_smul]
        calc ‖fderiv ℝ (radialCutoff r₁) x y‖ * ‖h x‖
            ≤ (‖fderiv ℝ (radialCutoff r₁) x‖ * ‖y‖) * ‖h x‖ :=
              mul_le_mul_of_nonneg_right ((fderiv ℝ (radialCutoff r₁) x).le_opNorm y) (norm_nonneg _)
          _ = (‖fderiv ℝ (radialCutoff r₁) x‖ * ‖h x‖) * ‖y‖ := by ring
          _ ≤ ((C_b / r₁) * (2 * r₁ * ε)) * ‖y‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul (hχr_bd x) (hh_small x hx) (norm_nonneg _) (by positivity)) (norm_nonneg _)
      have h2 : ‖radialCutoff r₁ x • fderiv ℝ h x‖ ≤ ε := by
        rw [norm_smul, Real.norm_of_nonneg (radialCutoff_bounds r₁ x).1]
        exact (mul_le_mul_of_nonneg_left (hfd_small x hx) (radialCutoff_bounds r₁ x).1).trans
          (mul_le_of_le_one_left hε_pos.le (radialCutoff_bounds r₁ x).2)
      have hcalc : (C_b / r₁) * (2 * r₁ * ε) + ε = (2 * C_b + 1) * ε := by field_simp [hr₁_pos.ne']
      have hval : (2 * C_b + 1) * ε = 1 / 4 := by dsimp only [ε]; field_simp [show 2 * C_b + 1 ≠ 0 by linarith]
      exact (norm_add_le _ _).trans (by linarith [h1, h2, hcalc, hval])
    · have hev : g =ᶠ[𝓝 x] fun _ => (0 : Euc 4) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (not_le.mp hx)] with y hy using hg_zero y hy.le
      rw [hev.fderiv_eq, fderiv_fun_const]; norm_num
  refine ⟨r₁, banachContractionDiffeoEuc g hg_cd hg_bd, hr₁_pos, h2r₁_dom,
    fun x hx => by change x + g x = x; rw [hg_zero x hx, add_zero],
    fun x hx => by change x + radialCutoff r₁ x • h x = x + h x; rw [radialCutoff_one hr₁_pos hx, one_smul]⟩


/-- A smooth source-coordinate germ tangent to the identity extends to a
diffeomorphism supported in any prescribed ball about the origin. -/
theorem cdxAstraV3B_local_identity_jet {f : Euc4 → Euc4}
    {U : Set Euc4} (hU : U ∈ 𝓝 0) (hf : ContDiffOn ℝ ∞ f U) (h0 : f 0 = 0)
    (hder : fderiv ℝ f 0 = ContinuousLinearMap.id ℝ Euc4)
    {R : ℝ} (hR : 0 < R) :
    ∃ ψ : SmoothEucDiffeo 4,
      (∀ x, R ≤ ‖x‖ → ψ.toEquiv x = x) ∧
      (ψ.toEquiv : Euc4 → Euc4) =ᶠ[𝓝 0] f := by
  let e : Euc4 → Euc4 := fun x => f x - x
  have hcd : ContDiffOn ℝ ∞ e U := hf.sub contDiffOn_id
  obtain ⟨a,ha,haU⟩ := Metric.mem_nhds_iff.mp hU
  have hdf := ((hf.contDiffAt hU).differentiableAt (by simp)).hasFDerivAt.sub (hasFDerivAt_id (0 : Euc4))
  have hde : fderiv ℝ e 0 = 0 := by
    rw [show fderiv ℝ e 0 = _ from hdf.fderiv,hder,sub_self]
  obtain ⟨s,ψ,hs,hsR,hout,hin⟩ := realizeError (lt_min ha hR)
    (hcd.mono ((ball_subset_ball (min_le_left a R)).trans haU))
    (show e 0 = 0 by simp [e,h0]) hde
  refine ⟨ψ,fun x hx => hout x ((hsR.le.trans (min_le_right a R)).trans hx),?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : Euc4) hs] with x hx
  simpa [e,add_comm] using hin x (mem_ball_zero_iff.mp hx).le

#print axioms cdxAstraV3B_local_identity_jet
end Poincare4DModern.Core
