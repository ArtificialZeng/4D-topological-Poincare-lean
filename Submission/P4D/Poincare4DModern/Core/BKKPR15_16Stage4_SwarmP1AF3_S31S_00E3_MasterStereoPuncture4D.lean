import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31S_00E2_TinyStereoPuncture4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3DiscAvoidingArcs4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.5` `ChildB` Dual Sphere (`S31S`) — Module 00E3: Master Stereographic Sphere Puncture
(`BKKPR15_16Stage4_SwarmP1AF3_S31S_00E3_MasterStereoPuncture4D`)

Upgrades the tiny-disc stereographic puncture (`S31S_00E2`) via global smooth radial stretching
(`exists_radialShrink2DR_diffeo`) conjugated into `γ_punc` via South-pole stereographic projection
`s31sStereoSouth`, producing `S31SStereoPunctureData`: a smooth immersion/embedding
`σ : ball 0 (1 + δ_σ) → S²` mapping `ClosedD2` onto `S² \ γ_punc (ball 0 (1 + ε_punc))`,
matching `γ_punc (γ_rad ‖u‖ • (‖u‖⁻¹ • u))` on `[1 - δ_col, 1 + δ_σ / 2]`, and matching the two
exact convex Euclidean cap balls `B_+, B_- ⊆ ball 0 (1/2)`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators RealInnerProductSpace Classical

section S31SMasterStereoPuncture

/-- Helper bundle: radial stretching diffeomorphism `Ψ_v : Euc 2 ≃ Euc 2` taking `closedBall 0 r_tiny`
linearly onto `closedBall 0 (1 + ε_punc)` and fixing `‖v‖ ≥ 1 + (7/4)*ε_punc`. -/
private structure S31SRadialStretch2D (ε_punc r_tiny : ℝ) where
  Ψ_v : Euc 2 → Euc 2
  Ψ_v_inv : Euc 2 → Euc 2
  β_rad : ℝ → ℝ
  hΨv_cd : ContDiff ℝ ∞ Ψ_v
  hΨvinv_cd : ContDiff ℝ ∞ Ψ_v_inv
  hΨv_left : ∀ v, Ψ_v_inv (Ψ_v v) = v
  hΨv_right : ∀ w, Ψ_v (Ψ_v_inv w) = w
  hΨv_bij : ∀ v, Function.Bijective (fderiv ℝ Ψ_v v)
  hΨv_out : ∀ {v : Euc 2}, 1 + (7 / 4) * ε_punc ≤ ‖v‖ → Ψ_v v = v ∧ Ψ_v_inv v = v
  hΨv_ray : ∀ {r : ℝ}, 0 < r → ∀ {θ : Euc 2}, ‖θ‖ = 1 → Ψ_v (r • θ) = β_rad r • θ
  hβ_pos : ∀ {r : ℝ}, 0 < r → 0 < β_rad r
  hβ_cd : ContDiffOn ℝ ∞ β_rad (Set.Ioi (0 : ℝ))
  hβ_deriv_pos : ∀ {r : ℝ}, 0 < r → 0 < deriv β_rad r
  hβ_rtiny : β_rad r_tiny = 1 + ε_punc
  hΨv_ball_tiny : ∀ v : Euc 2, ‖Ψ_v v‖ < 1 + ε_punc ↔ ‖v‖ < r_tiny
  hΨv_ball_buf : ∀ v : Euc 2, ‖Ψ_v v‖ < 1 + (7 / 4) * ε_punc ↔ ‖v‖ < 1 + (7 / 4) * ε_punc

private lemma s31s_exists_radialStretch2D
    {ε_punc r_tiny : ℝ} (hε_pos : 0 < ε_punc) (hrtiny_pos : 0 < r_tiny)
    (hrtiny_lt : r_tiny < 1 + ε_punc) :
    Nonempty (S31SRadialStretch2D ε_punc r_tiny) := by
  let R_buf : ℝ := (1 + (7 / 4) * ε_punc) / (1 + ε_punc)
  have hRbuf_gt1 : 1 < R_buf := by dsimp only [R_buf]; rw [one_lt_div (by linarith)]; linarith
  let ε_sh : ℝ := r_tiny / (1 + ε_punc)
  have hεsh_pos : 0 < ε_sh := div_pos hrtiny_pos (by linarith)
  have hεsh_lt1 : ε_sh < 1 := by dsimp only [ε_sh]; rw [div_lt_one (by linarith)]; exact hrtiny_lt
  obtain ⟨Φ_sh, hΦsh_eq, hΦsh_cd, hΦsh_symm_cd, hΦsh_out, _⟩ :=
    exists_radialShrink2DR_diffeo hRbuf_gt1 hεsh_pos hεsh_lt1
  let Ψ_v (v : Euc 2) : Euc 2 := (1 + ε_punc) • Φ_sh.symm ((1 + ε_punc)⁻¹ • v)
  let Ψ_v_inv (w : Euc 2) : Euc 2 := (1 + ε_punc) • Φ_sh ((1 + ε_punc)⁻¹ • w)
  have hΨv_cd : ContDiff ℝ ∞ Ψ_v :=
    (hΦsh_symm_cd.comp (contDiff_id.const_smul (1 + ε_punc)⁻¹)).const_smul (1 + ε_punc)
  have hΨvinv_cd : ContDiff ℝ ∞ Ψ_v_inv :=
    (hΦsh_cd.comp (contDiff_id.const_smul (1 + ε_punc)⁻¹)).const_smul (1 + ε_punc)
  have hΨv_left (v : Euc 2) : Ψ_v_inv (Ψ_v v) = v := by
    dsimp only [Ψ_v, Ψ_v_inv]
    rw [smul_smul, inv_mul_cancel₀ (by linarith), one_smul, Φ_sh.apply_symm_apply, smul_smul,
      mul_inv_cancel₀ (by linarith), one_smul]
  have hΨv_right (w : Euc 2) : Ψ_v (Ψ_v_inv w) = w := by
    dsimp only [Ψ_v, Ψ_v_inv]
    rw [smul_smul, inv_mul_cancel₀ (by linarith), one_smul, Φ_sh.symm_apply_apply, smul_smul,
      mul_inv_cancel₀ (by linarith), one_smul]
  have hΨv_bij (v : Euc 2) : Function.Bijective (fderiv ℝ Ψ_v v) := by
    have hcomp := fderiv_comp v (hΨvinv_cd.differentiable (by simp) (Ψ_v v)) (hΨv_cd.differentiable (by simp) v)
    have hid : (Ψ_v_inv ∘ Ψ_v) = id := funext hΨv_left
    rw [hid, fderiv_id] at hcomp
    have hinj : Function.Injective (fderiv ℝ Ψ_v v) := by
      intro x₁ x₂ hx
      have h1 := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L x₁) hcomp
      have h2 := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L x₂) hcomp
      simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply] at h1 h2; rw [h1, h2, hx]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hΨv_out {v : Euc 2} (hv : 1 + (7 / 4) * ε_punc ≤ ‖v‖) : Ψ_v v = v ∧ Ψ_v_inv v = v := by
    have h1 : R_buf ≤ ‖(1 + ε_punc)⁻¹ • v‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]
      dsimp only [R_buf]; rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left hv (by positivity)
    obtain ⟨hfa, hfb⟩ := hΦsh_out _ h1
    exact ⟨by dsimp only [Ψ_v]; rw [hfb, smul_smul, mul_inv_cancel₀ (by linarith), one_smul],
           by dsimp only [Ψ_v_inv]; rw [hfa, smul_smul, mul_inv_cancel₀ (by linarith), one_smul]⟩
  have hΨvinv_on_inner {w : Euc 2} (hw : ‖w‖ ≤ 1 + ε_punc) : Ψ_v_inv w = (r_tiny / (1 + ε_punc)) • w := by
    dsimp only [Ψ_v_inv]; rw [hΦsh_eq]
    have h1 : ‖(1 + ε_punc)⁻¹ • w‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)), inv_mul_le_iff₀ (by linarith), mul_one]; exact hw
    rw [radialShrink2DR_on_unit hRbuf_gt1 h1, smul_smul, smul_smul]
    congr 1; dsimp only [ε_sh]; field_simp [(by linarith : 1 + ε_punc ≠ 0)]
  have hΨv_on_tiny {v : Euc 2} (hv : ‖v‖ ≤ r_tiny) : Ψ_v v = ((1 + ε_punc) / r_tiny) • v := by
    let w : Euc 2 := ((1 + ε_punc) / r_tiny) • v
    have hw : ‖w‖ ≤ 1 + ε_punc := by
      dsimp only [w]; rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_iff₀ hrtiny_pos]; nlinarith
    have hinv : Ψ_v_inv w = v := by
      rw [hΨvinv_on_inner hw]; dsimp only [w]; rw [smul_smul]; field_simp [hrtiny_pos.ne', (by linarith : 1 + ε_punc ≠ 0)]; simp
    calc Ψ_v v = Ψ_v (Ψ_v_inv w) := congrArg Ψ_v hinv.symm
      _ = w := hΨv_right w
  let e0 : Euc 2 := WithLp.toLp 2 ![(1 : ℝ), 0]
  have he0_norm : ‖e0‖ = 1 := by
    have hsq : ‖e0‖ ^ 2 = 1 := by rw [s31s_euc2_norm_sq]; simp [e0]
    nlinarith [norm_nonneg e0]
  have hΨvinv_ray (t : ℝ) (ht : 0 ≤ t) (θ : Euc 2) (hθ : ‖θ‖ = 1) :
      Ψ_v_inv (t • θ) = (t * radialShrink2DScaleR R_buf ε_sh ((t / (1 + ε_punc)) ^ 2)) • θ := by
    dsimp only [Ψ_v_inv]; rw [hΦsh_eq]; unfold radialShrink2DR
    have hn : ‖(1 + ε_punc)⁻¹ • (t • θ)‖ = t / (1 + ε_punc) := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)),
        Real.norm_of_nonneg ht, hθ, mul_one, inv_mul_eq_div]
    rw [hn, smul_smul, smul_smul, smul_smul]; congr 1; field_simp [(by linarith : 1 + ε_punc ≠ 0)]
  let β_rad (r : ℝ) : ℝ := ‖Ψ_v (r • e0)‖
  have hΨv_ray {r : ℝ} (hr : 0 < r) {θ : Euc 2} (hθ : ‖θ‖ = 1) : Ψ_v (r • θ) = β_rad r • θ := by
    let w := Ψ_v (r • θ)
    have hw_ne : w ≠ 0 := by
      intro h0; have h1 := hΨv_left (r • θ); rw [show Ψ_v (r • θ) = 0 from h0] at h1
      rw [hΨvinv_on_inner (by simp; linarith), smul_zero] at h1
      have h2 := congrArg norm h1; rw [norm_zero, norm_smul, Real.norm_of_nonneg hr.le, hθ, mul_one] at h2; linarith
    have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    have hdir : w = ‖w‖ • (‖w‖⁻¹ • w) := by rw [smul_smul, mul_inv_cancel₀ hwn.ne', one_smul]
    have hdir_n : ‖‖w‖⁻¹ • w‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwn.le), inv_mul_cancel₀ hwn.ne']
    have hinv_ray := hΨvinv_ray ‖w‖ hwn.le (‖w‖⁻¹ • w) hdir_n
    rw [← hdir, hΨv_left (r • θ)] at hinv_ray
    have hsc_pos : 0 < ‖w‖ * radialShrink2DScaleR R_buf ε_sh ((‖w‖ / (1 + ε_punc)) ^ 2) := by
      unfold radialShrink2DScaleR
      have hnn := Real.smoothTransition.nonneg (((‖w‖ / (1 + ε_punc)) ^ 2 - 1) / (R_buf ^ 2 - 1))
      exact mul_pos hwn (by nlinarith [hεsh_pos, hεsh_lt1, hnn])
    have hnorm_eq : r = ‖w‖ * radialShrink2DScaleR R_buf ε_sh ((‖w‖ / (1 + ε_punc)) ^ 2) := by
      have h := congrArg norm hinv_ray
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hr.le, hθ, mul_one, Real.norm_of_nonneg hsc_pos.le,
        hdir_n, mul_one] at h; exact h
    rw [← hnorm_eq] at hinv_ray
    have hθ_eq : ‖w‖⁻¹ • w = θ := (smul_right_injective (Euc 2) hr.ne' hinv_ray).symm
    have he0_inv : Ψ_v_inv (‖w‖ • e0) = r • e0 := by rw [hΨvinv_ray ‖w‖ hwn.le e0 he0_norm, ← hnorm_eq]
    have hβ_eq : β_rad r = ‖w‖ := by
      dsimp only [β_rad]; rw [← he0_inv, hΨv_right, norm_smul, Real.norm_of_nonneg hwn.le, he0_norm, mul_one]
    calc Ψ_v (r • θ) = w := rfl
      _ = ‖w‖ • (‖w‖⁻¹ • w) := hdir
      _ = β_rad r • θ := by rw [hβ_eq, hθ_eq]
  have hβ_pos {r : ℝ} (hr : 0 < r) : 0 < β_rad r := by
    have h := hΨv_ray hr he0_norm
    by_contra hle; push Not at hle
    have h0 : β_rad r = 0 := le_antisymm hle (norm_nonneg _)
    rw [h0, zero_smul] at h
    have h1 := hΨv_left (r • e0); rw [h, hΨvinv_on_inner (by simp; linarith), smul_zero] at h1
    have hn := congrArg norm h1; rw [norm_zero, norm_smul, Real.norm_of_nonneg hr.le, he0_norm, mul_one] at hn; linarith
  have hβ_cd : ContDiffOn ℝ ∞ β_rad (Set.Ioi (0 : ℝ)) := by
    intro r hr
    have hne : Ψ_v (r • e0) ≠ 0 := by
      intro h0; have := hβ_pos (Set.mem_Ioi.mp hr); dsimp only [β_rad] at this; rw [h0, norm_zero] at this; linarith
    have hsq : ContDiffAt ℝ ∞ (fun t : ℝ => ‖Ψ_v (t • e0)‖ ^ 2) r :=
      s31s_contDiff_norm_sq_euc2.contDiffAt.comp r (hΨv_cd.contDiffAt.comp r (contDiff_id.smul contDiff_const).contDiffAt)
    have hrt := (Real.contDiffAt_sqrt (by positivity : ‖Ψ_v (r • e0)‖ ^ 2 ≠ 0)).comp r hsq
    have hEq_ev : β_rad =ᶠ[𝓝 r] Real.sqrt ∘ (fun t : ℝ => ‖Ψ_v (t • e0)‖ ^ 2) :=
      Eventually.of_forall fun t => (Real.sqrt_sq (norm_nonneg (Ψ_v (t • e0)))).symm
    exact (hrt.congr_of_eventuallyEq hEq_ev).contDiffWithinAt
  have hβ_inv_eq {r : ℝ} (hr : 0 < r) :
      β_rad r * radialShrink2DScaleR R_buf ε_sh ((β_rad r / (1 + ε_punc)) ^ 2) = r := by
    have h1 := hΨv_left (r • e0)
    rw [hΨv_ray hr he0_norm, hΨvinv_ray (β_rad r) (hβ_pos hr).le e0 he0_norm] at h1
    simpa [e0] using congrArg (fun v : Euc 2 => v 0) h1
  have hβ_deriv_pos {r : ℝ} (hr : 0 < r) : 0 < deriv β_rad r := by
    let g_inv (s : ℝ) : ℝ := s * radialShrink2DScaleR R_buf ε_sh ((s / (1 + ε_punc)) ^ 2)
    have hgi_cd : ContDiff ℝ ∞ g_inv :=
      contDiff_id.mul (contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp
        ((((contDiff_id.div_const _).pow 2).sub contDiff_const).div_const _))))
    have hgi_der_pos : 0 < deriv g_inv (β_rad r) := by
      have hsc_pos : ε_sh ≤ radialShrink2DScaleR R_buf ε_sh ((β_rad r / (1 + ε_punc)) ^ 2) := by
        unfold radialShrink2DScaleR
        nlinarith [hεsh_lt1, Real.smoothTransition.nonneg (((β_rad r / (1 + ε_punc)) ^ 2 - 1) / (R_buf ^ 2 - 1))]
      have hden_pos : 0 < R_buf ^ 2 - 1 := by nlinarith [hRbuf_gt1]
      have h1 : HasDerivAt (fun s : ℝ => ((s / (1 + ε_punc)) ^ 2 - 1) / (R_buf ^ 2 - 1))
          (2 * (β_rad r / (1 + ε_punc)) * (1 / (1 + ε_punc)) / (R_buf ^ 2 - 1)) (β_rad r) :=
        ((((hasDerivAt_id (β_rad r)).div_const (1 + ε_punc)).pow 2).sub_const 1 |>.div_const (R_buf ^ 2 - 1)).congr_deriv
          (by dsimp only [id_eq]; ring)
      have h2 : HasDerivAt (fun s : ℝ => radialShrink2DScaleR R_buf ε_sh ((s / (1 + ε_punc)) ^ 2))
          ((1 - ε_sh) * (deriv Real.smoothTransition (((β_rad r / (1 + ε_punc)) ^ 2 - 1) / (R_buf ^ 2 - 1)) *
            (2 * (β_rad r / (1 + ε_punc)) * (1 / (1 + ε_punc)) / (R_buf ^ 2 - 1)))) (β_rad r) := by
        unfold radialShrink2DScaleR
        exact ((hasDerivAt_const (β_rad r) ε_sh).add
          ((((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable (by norm_num) _).hasDerivAt.comp (β_rad r) h1).const_mul (1 - ε_sh))).congr_deriv (by ring)
      have hmul : HasDerivAt g_inv
          (1 * radialShrink2DScaleR R_buf ε_sh ((β_rad r / (1 + ε_punc)) ^ 2) +
            β_rad r * ((1 - ε_sh) * (deriv Real.smoothTransition (((β_rad r / (1 + ε_punc)) ^ 2 - 1) / (R_buf ^ 2 - 1)) *
              (2 * (β_rad r / (1 + ε_punc)) * (1 / (1 + ε_punc)) / (R_buf ^ 2 - 1))))) (β_rad r) :=
        (hasDerivAt_id (β_rad r)).mul h2
      rw [hmul.deriv]
      have hnn : 0 ≤ deriv Real.smoothTransition (((β_rad r / (1 + ε_punc)) ^ 2 - 1) / (R_buf ^ 2 - 1)) :=
        deriv_smoothTransition_nonneg _
      have hpos1 : 0 < β_rad r := hβ_pos hr
      have hpos2 : 0 < 1 - ε_sh := by linarith
      have hpos3 : 0 < 2 * (β_rad r / (1 + ε_punc)) * (1 / (1 + ε_punc)) / (R_buf ^ 2 - 1) := by positivity
      have hterm2 : 0 ≤ β_rad r * ((1 - ε_sh) * (deriv Real.smoothTransition (((β_rad r / (1 + ε_punc)) ^ 2 - 1) / (R_buf ^ 2 - 1)) *
          (2 * (β_rad r / (1 + ε_punc)) * (1 / (1 + ε_punc)) / (R_buf ^ 2 - 1)))) := by positivity
      linarith [hεsh_pos]
    have hcomp : (fun t : ℝ => g_inv (β_rad t)) =ᶠ[𝓝 r] id := by
      filter_upwards [isOpen_Ioi.mem_nhds hr] with t ht using hβ_inv_eq ht
    have hhd : HasDerivAt (fun t : ℝ => g_inv (β_rad t)) (deriv g_inv (β_rad r) * deriv β_rad r) r :=
      (hgi_cd.differentiable (by simp) (β_rad r)).hasDerivAt.comp r
        ((hβ_cd.contDiffAt (isOpen_Ioi.mem_nhds hr)).differentiableAt (by simp)).hasDerivAt
    have h1 : deriv g_inv (β_rad r) * deriv β_rad r = 1 :=
      (hhd.congr_of_eventuallyEq hcomp.symm).unique (hasDerivAt_id r)
    nlinarith
  have hβ_strictMono : StrictMonoOn β_rad (Set.Ioi (0 : ℝ)) :=
    strictMonoOn_of_deriv_pos (convex_Ioi 0) hβ_cd.continuousOn fun x hx => by
      rw [interior_Ioi] at hx; exact hβ_deriv_pos hx
  have hβ_rtiny : β_rad r_tiny = 1 + ε_punc := by
    dsimp only [β_rad]
    rw [hΨv_on_tiny (by rw [norm_smul, Real.norm_of_nonneg hrtiny_pos.le, he0_norm, mul_one]),
      smul_smul, div_mul_cancel₀ _ hrtiny_pos.ne', norm_smul, Real.norm_of_nonneg (by linarith), he0_norm, mul_one]
  have hΨv_ball_tiny (v : Euc 2) : ‖Ψ_v v‖ < 1 + ε_punc ↔ ‖v‖ < r_tiny := by
    by_cases hv : v = 0
    · subst hv; have h0 : Ψ_v 0 = 0 := by rw [hΨv_on_tiny (by simp [hrtiny_pos.le]), smul_zero]
      simp [h0, hrtiny_pos, show (0 : ℝ) < 1 + ε_punc by linarith]
    · have hv0 : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hray := hΨv_ray hv0 (θ := ‖v‖⁻¹ • v) (by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv0.le), inv_mul_cancel₀ hv0.ne'])
      rw [smul_smul, mul_inv_cancel₀ hv0.ne', one_smul] at hray
      have hn : ‖Ψ_v v‖ = β_rad ‖v‖ := by
        rw [hray, norm_smul, Real.norm_of_nonneg (hβ_pos hv0).le, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hv0.le), inv_mul_cancel₀ hv0.ne', mul_one]
      rw [hn, ← hβ_rtiny]; exact hβ_strictMono.lt_iff_lt hv0 hrtiny_pos
  have hΨv_ball_buf (v : Euc 2) : ‖Ψ_v v‖ < 1 + (7 / 4) * ε_punc ↔ ‖v‖ < 1 + (7 / 4) * ε_punc := by
    by_cases hge : 1 + (7 / 4) * ε_punc ≤ ‖v‖
    · rw [(hΨv_out hge).1]
    · push Not at hge
      refine ⟨fun _ => hge, fun _ => ?_⟩
      by_contra hge2; push Not at hge2
      have h1 := hΨv_left v; rw [(hΨv_out hge2).2] at h1; rw [h1] at hge2; linarith
  exact ⟨{
    Ψ_v := Ψ_v, Ψ_v_inv := Ψ_v_inv, β_rad := β_rad
    hΨv_cd := hΨv_cd, hΨvinv_cd := hΨvinv_cd, hΨv_left := hΨv_left, hΨv_right := hΨv_right
    hΨv_bij := hΨv_bij, hΨv_out := hΨv_out, hΨv_ray := hΨv_ray, hβ_pos := hβ_pos
    hβ_cd := hβ_cd, hβ_deriv_pos := hβ_deriv_pos, hβ_rtiny := hβ_rtiny
    hΨv_ball_tiny := hΨv_ball_tiny, hΨv_ball_buf := hΨv_ball_buf
  }⟩

/-- Global smooth inverse of an injective regular `q : Euc 2 → Euc 2` on an open Euclidean ball. -/
private lemma s31s_exists_open_localInv_euc2
    {q : Euc 2 → Euc 2} {R : ℝ}
    (hq_cd : ContDiffOn ℝ ∞ q (Metric.ball (0 : Euc 2) R))
    (hq_bij : ∀ v ∈ Metric.ball (0 : Euc 2) R, Function.Bijective (fderiv ℝ q v))
    (hq_inj : Set.InjOn q (Metric.ball (0 : Euc 2) R)) :
    ∃ q_inv : Euc 2 → Euc 2,
      IsOpen (q '' Metric.ball (0 : Euc 2) R) ∧
      ContDiffOn ℝ ∞ q_inv (q '' Metric.ball (0 : Euc 2) R) ∧
      ∀ v ∈ Metric.ball (0 : Euc 2) R, q_inv (q v) = v := by
  let W : Set (Euc 2) := q '' Metric.ball (0 : Euc 2) R
  let q_inv (w : Euc 2) : Euc 2 :=
    if h : ∃ v ∈ Metric.ball (0 : Euc 2) R, q v = w then Classical.choose h else 0
  have hspec {v : Euc 2} (hv : v ∈ Metric.ball (0 : Euc 2) R) : q_inv (q v) = v := by
    have hex : ∃ v' ∈ Metric.ball (0 : Euc 2) R, q v' = q v := ⟨v, hv, rfl⟩
    dsimp only [q_inv]; simp only [hex, ↓reduceDIte]
    exact hq_inj (Classical.choose_spec hex).1 hv (Classical.choose_spec hex).2
  have hpt : ∀ w ∈ W, ∃ U : Set (Euc 2), IsOpen U ∧ w ∈ U ∧ U ⊆ W ∧ ContDiffAt ℝ ∞ q_inv w := by
    rintro _ ⟨v, hv, rfl⟩
    have hq_at : ContDiffAt ℝ ∞ q v := hq_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hv)
    let L : Euc 2 ≃L[ℝ] Euc 2 := (LinearEquiv.ofBijective (fderiv ℝ q v).toLinearMap (hq_bij v hv)).toContinuousLinearEquiv
    have hfd : HasFDerivAt q (L : Euc 2 →L[ℝ] Euc 2) v := by
      have : (L : Euc 2 →L[ℝ] Euc 2) = fderiv ℝ q v := ContinuousLinearMap.ext fun _ => rfl
      rw [this]; exact (hq_at.differentiableAt (by simp)).hasFDerivAt
    let ph := hq_at.toOpenPartialHomeomorph q hfd (by simp)
    let V : Set (Euc 2) := ph.source ∩ Metric.ball (0 : Euc 2) R
    have hV_open : IsOpen V := ph.open_source.inter Metric.isOpen_ball
    have hv_V : v ∈ V := ⟨hq_at.mem_toOpenPartialHomeomorph_source hfd (by simp), hv⟩
    let U : Set (Euc 2) := ph '' V
    have hU_open : IsOpen U := ph.isOpen_image_of_subset_source hV_open inter_subset_left
    have hU_sub : U ⊆ W := by rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hx.2, rfl⟩
    have hev : q_inv =ᶠ[𝓝 (q v)] ph.symm := by
      filter_upwards [hU_open.mem_nhds ⟨v, hv_V, rfl⟩] with y hy
      rcases hy with ⟨x, hx, rfl⟩
      change q_inv (q x) = ph.symm (ph x); rw [hspec hx.2, ph.left_inv hx.1]
    exact ⟨U, hU_open, ⟨v, hv_V, rfl⟩, hU_sub, (hq_at.to_localInverse hfd (by simp)).congr_of_eventuallyEq hev⟩
  refine ⟨q_inv, isOpen_iff_mem_nhds.mpr fun w hw => ?_, fun w hw => ?_, fun v hv => hspec hv⟩
  · obtain ⟨U, hU_open, hwU, hU_sub, _⟩ := hpt w hw
    exact mem_of_superset (hU_open.mem_nhds hwU) hU_sub
  · obtain ⟨_, _, _, _, hcd⟩ := hpt w hw; exact hcd.contDiffWithinAt

/-- Complete smooth stereographic sphere-puncturing package for an embedded equatorial puncture
disc `γ_punc : ball 0 (1 + (5/2) * ε_punc) → S²` (`γ_punc 0 = swarmContractionHitPole`). -/
structure S31SStereoPunctureData (ε_punc r₀ : ℝ) (γ_punc : Euc 2 → Euc 3) where
  σ : Euc 2 → Euc 3
  δ_σ : ℝ
  δ_col : ℝ
  γ_rad : ℝ → ℝ
  hδσ_pos : 0 < δ_σ
  hδσ_le : δ_σ ≤ 1 / 16
  hδcol_pos : 0 < δ_col
  hδcol_lt : δ_col ≤ 1 / 8
  hγrad_cd : ContDiffOn ℝ ∞ γ_rad (Set.Ioo (1 - 2 * δ_col) (1 + δ_σ))
  hγrad_1 : γ_rad 1 = 1 + ε_punc
  hγrad_deriv_neg : ∀ ρ, 1 - δ_col ≤ ρ → ρ ≤ 1 + δ_σ / 2 → deriv γ_rad ρ < 0
  hγrad_strictAnti : StrictAntiOn γ_rad (Set.Icc (1 - δ_col) (1 + δ_σ / 2))
  hγrad_bounds : ∀ ρ, 1 - δ_col ≤ ρ → ρ ≤ 1 →
    1 + ε_punc ≤ γ_rad ρ ∧ γ_rad ρ < 1 + (7 / 4) * ε_punc
  hγrad_ext_bounds : ∀ ρ, 1 - δ_col ≤ ρ → ρ ≤ 1 + δ_σ / 2 →
    0 < γ_rad ρ ∧ γ_rad ρ < 1 + (7 / 4) * ε_punc
  hσ_cd : ContDiffOn ℝ ∞ σ (Metric.ball (0 : Euc 2) (1 + δ_σ))
  hσ_sphere : ∀ u, ‖u‖ < 1 + δ_σ → ‖σ u‖ = 1
  hσ_imm : ∀ u, ‖u‖ < 1 + δ_σ → Function.Injective (fderiv ℝ σ u)
  hσ_inj : Set.InjOn σ (Metric.closedBall (0 : Euc 2) (1 + δ_σ / 2))
  hσ_collar : ∀ u, 1 - δ_col ≤ ‖u‖ → ‖u‖ ≤ 1 + δ_σ / 2 →
    σ u = γ_punc (γ_rad ‖u‖ • (‖u‖⁻¹ • u))
  hσ_range : ∀ p : Euc 3, ‖p‖ = 1 →
    (p ∈ σ '' Metric.closedBall (0 : Euc 2) 1 ↔ p ∉ γ_punc '' Metric.ball (0 : Euc 2) (1 + ε_punc))
  c_s : Bool → Euc 2
  R_s : Bool → ℝ
  δ_s : Bool → ℝ
  φ_s : Bool → Euc 2 → Euc 2
  hR_pos : ∀ s, 0 < R_s s
  hδ_pos : ∀ s, 0 < δ_s s
  hBall_half : ∀ s, Metric.closedBall (c_s s) (R_s s + δ_s s) ⊆ Metric.ball (0 : Euc 2) (1 / 2)
  hBalls_disj : Disjoint (Metric.closedBall (c_s true) (R_s true)) (Metric.closedBall (c_s false) (R_s false))
  hφ_cd : ∀ s, ContDiff ℝ ∞ (φ_s s)
  hφ_bij : ∀ s z, z ∈ Metric.closedBall (c_s s) (R_s s) → Function.Bijective (fderiv ℝ (φ_s s) z)
  hφ_inj : ∀ s, Set.InjOn (φ_s s) (Metric.closedBall (c_s s) (R_s s))
  hφ_image : ∀ s, φ_s s '' Metric.closedBall (c_s s) (R_s s) = Metric.closedBall (0 : Euc 2) (1 / 2 - r₀)
  hφ_image_open : ∀ s, φ_s s '' Metric.ball (c_s s) (R_s s) = Metric.ball (0 : Euc 2) (1 / 2 - r₀)
  hφ_le1 : ∀ s z, z ∈ Metric.ball (c_s s) (R_s s + δ_s s) → ‖φ_s s z‖ ≤ 1
  hCap_eq : ∀ s z (hz : z ∈ Metric.ball (c_s s) (R_s s + δ_s s)),
    σ z = (swarmContractionCapParam s ⟨φ_s s z, mem_closedBall_zero_iff.mpr (hφ_le1 s z hz)⟩).1
  hCap_mem_iff : ∀ (s : Bool) (u : ClosedD2) (v : ClosedD2),
    σ u.1 = (swarmContractionCapParam s v).1 →
    (‖(v : Euc 2)‖ < 1 / 2 - r₀ ↔ u.1 ∈ Metric.ball (c_s s) (R_s s))

set_option maxHeartbeats 800000 in
/-- **Master Stereographic Sphere-Puncturing Theorem (`s31s_exists_sphere_stereo_puncture`)**. -/
theorem s31s_exists_sphere_stereo_puncture
    {ε_punc r₀ : ℝ} (hε_pos : 0 < ε_punc) (hε_lt : ε_punc < 1 / 4)
    (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < 1 / 4)
    {γ_punc : Euc 2 → Euc 3}
    (hγ_cd : ContDiffOn ℝ ∞ γ_punc (Metric.ball (0 : Euc 2) (1 + (5 / 2) * ε_punc)))
    (hγ_sphere : ∀ v : Euc 2, ‖v‖ < 1 + (5 / 2) * ε_punc → ‖γ_punc v‖ = 1)
    (hγ_0 : γ_punc 0 = swarmContractionHitPole.1)
    (hγ_neck : ∀ v : Euc 2, ‖v‖ < 1 + (5 / 2) * ε_punc → |(γ_punc v) 2| < 1 / 2)
    (hγ_inj : Set.InjOn γ_punc (Metric.closedBall (0 : Euc 2) (1 + 2 * ε_punc)))
    (hγ_imm : ∀ v : Euc 2, ‖v‖ < 1 + (5 / 2) * ε_punc → Function.Injective (fderiv ℝ γ_punc v)) :
    Nonempty (S31SStereoPunctureData ε_punc r₀ γ_punc) := by
  -- Step 1: Local `s31sStereoMinus` coordinate `g` around `v = 0`.
  have hval0 : (s31sRotZ (-swarmZeroAngle) (γ_punc 0)) 0 = 1 := by rw [hγ_0, s31sRotZ_hitPole]; rfl
  obtain ⟨r_dom0, hrd0_pos, hrd0_gt⟩ := Metric.isOpen_iff.mp
    (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous)
    (s31sRotZ (-swarmZeroAngle) (γ_punc 0))
    (by change (0 : ℝ) < (s31sRotZ (-swarmZeroAngle) (γ_punc 0)) 0; rw [hval0]; norm_num)
  obtain ⟨r_dom1, hrd1_pos, hrd1_sub⟩ := Metric.continuousAt_iff.mp
    ((s31sRotZ (-swarmZeroAngle)).continuous.continuousAt.comp
      (hγ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by linarith)))).continuousAt) r_dom0 hrd0_pos
  let r_dom : ℝ := min (1 / 2) r_dom1
  have hrd_pos : 0 < r_dom := lt_min (by norm_num) hrd1_pos
  have hrot_pos : ∀ v ∈ Metric.ball (0 : Euc 2) r_dom, 0 < (s31sRotZ (-swarmZeroAngle) (γ_punc v)) 0 :=
    fun v hv => hrd0_gt (hrd1_sub (Metric.ball_subset_ball (min_le_right _ _) hv))
  let g (v : Euc 2) : Euc 2 := s31sStereoMinus (s31sRotZ (-swarmZeroAngle) (γ_punc v))
  have hg_cd : ContDiffOn ℝ ∞ g (Metric.ball (0 : Euc 2) r_dom) := by
    have hsub : Metric.ball (0 : Euc 2) r_dom ⊆ Metric.ball (0 : Euc 2) (1 + (5 / 2) * ε_punc) :=
      Metric.ball_subset_ball ((min_le_left _ _).trans (by linarith))
    refine contDiffOn_s31sStereoMinus.comp ((s31sRotZ (-swarmZeroAngle)).contDiff.comp_contDiffOn (hγ_cd.mono hsub)) ?_
    intro v hv; change -1 < (s31sRotZ (-swarmZeroAngle) (γ_punc v)) 0; linarith [hrot_pos v hv]
  have hg_0 : g 0 = 0 := by
    dsimp only [g]; rw [hγ_0, s31sRotZ_hitPole]; ext i; fin_cases i <;> simp [s31sStereoMinus]
  have hg_inv (v : Euc 2) (hv : v ∈ Metric.ball (0 : Euc 2) r_dom) :
      s31sRotZ swarmZeroAngle (s31sInvStereoMinus (g v)) = γ_punc v := by
    have hv_lt : ‖v‖ < 1 + (5 / 2) * ε_punc := by
      have h1 := mem_ball_zero_iff.mp hv; linarith [min_le_left (1 / 2 : ℝ) r_dom1]
    dsimp only [g]
    rw [s31sInvStereoMinus_stereo (by rw [s31sRotZ_norm, hγ_sphere v hv_lt]) (by linarith [hrot_pos v hv]), s31sRotZ_inv_right]
  have hg_bij : Function.Bijective (fderiv ℝ g 0) := by
    have hev : γ_punc =ᶠ[𝓝 0] fun v => s31sRotZ swarmZeroAngle (s31sInvStereoMinus (g v)) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrd_pos)] with v hv using (hg_inv v hv).symm
    have hg_d : DifferentiableAt ℝ g 0 :=
      (hg_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrd_pos))).differentiableAt (by simp)
    have hcomp := ((s31sRotZ swarmZeroAngle).hasFDerivAt.comp 0
      ((contDiff_s31sInvStereoMinus.differentiable (by simp) (g 0)).hasFDerivAt.comp 0 hg_d.hasFDerivAt)).fderiv
    have hfd_eq : fderiv ℝ γ_punc 0 = (s31sRotZ swarmZeroAngle).comp ((fderiv ℝ s31sInvStereoMinus (g 0)).comp (fderiv ℝ g 0)) := by
      rw [hev.fderiv_eq]; exact hcomp
    have hinj : Function.Injective (fderiv ℝ g 0) := fun w₁ w₂ hw =>
      hγ_imm 0 (by rw [norm_zero]; linarith) (by rw [hfd_eq]; simp [hw])
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  -- Step 2: Tiny puncture (`00E2`) + Cap balls (`00E1B`) + Radial stretch (`S31SRadialStretch2D`).
  obtain ⟨flipY, r_tiny, δ_σ, r_rad, σ_tiny, hrtiny_pos, h4rtiny_lt, hδσ_pos, hδσ_le,
    hrrad_cd, hrrad_strictAnti, hrrad_pos, hrrad_1, hrrad_small, hrrad_deriv_neg,
    hσtiny_cd, hσtiny_norm, hσtiny_imm, hσtiny_inj, hσtiny_in, hσtiny_out, hσtiny_range⟩ :=
    s31s_exists_tiny_stereo_puncture hrd_pos hg_cd hg_0 hg_bij
  obtain ⟨Cap⟩ := s31s_exists_stereoPlus_cap_balls hr₀_pos hr₀_lt flipY
  have hrtiny_lt1 : r_tiny < 1 + ε_punc := by have : r_dom ≤ 1 / 2 := min_le_left _ _; linarith
  obtain ⟨RS⟩ := s31s_exists_radialStretch2D hε_pos hrtiny_pos hrtiny_lt1
  -- Step 3: South-pole chart `q_S := s31sStereoSouth ∘ γ_punc` and smooth inverse `q_S_inv` on `W_2`.
  let q_S (v : Euc 2) : Euc 2 := s31sStereoSouth (γ_punc v)
  have hqS_cd : ContDiffOn ℝ ∞ q_S (Metric.ball (0 : Euc 2) (1 + (5 / 2) * ε_punc)) :=
    contDiffOn_s31sStereoSouth.comp hγ_cd fun v hv => by
      change -1 < (γ_punc v) 2; linarith [(abs_lt.mp (hγ_neck v (mem_ball_zero_iff.mp hv))).1]
  have hqS_inv (v : Euc 2) (hv : ‖v‖ < 1 + (5 / 2) * ε_punc) : s31sInvStereoSouth (q_S v) = γ_punc v :=
    s31sInvStereoSouth_stereo (hγ_sphere v hv) (by linarith [(abs_lt.mp (hγ_neck v hv)).1])
  have hqS_inj : Set.InjOn q_S (Metric.ball (0 : Euc 2) (1 + 2 * ε_punc)) := fun v₁ hv₁ v₂ hv₂ hEq =>
    hγ_inj (Metric.ball_subset_closedBall hv₁) (Metric.ball_subset_closedBall hv₂)
      (by rw [← hqS_inv v₁ (by linarith [mem_ball_zero_iff.mp hv₁]),
              ← hqS_inv v₂ (by linarith [mem_ball_zero_iff.mp hv₂]), hEq])
  have hqS_bij (v : Euc 2) (hv : v ∈ Metric.ball (0 : Euc 2) (1 + 2 * ε_punc)) : Function.Bijective (fderiv ℝ q_S v) := by
    have hv_lt : ‖v‖ < 1 + (5 / 2) * ε_punc := by linarith [mem_ball_zero_iff.mp hv]
    have hev : γ_punc =ᶠ[𝓝 v] s31sInvStereoSouth ∘ q_S := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hv_lt)] with x hx using
        (hqS_inv x (mem_ball_zero_iff.mp hx)).symm
    have hq_d : DifferentiableAt ℝ q_S v :=
      (hqS_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hv_lt))).differentiableAt (by simp)
    have hfd_eq : fderiv ℝ γ_punc v = (fderiv ℝ s31sInvStereoSouth (q_S v)).comp (fderiv ℝ q_S v) := by
      rw [hev.fderiv_eq, fderiv_comp v (contDiff_s31sInvStereoSouth.differentiable (by simp) _) hq_d]
    have hinj : Function.Injective (fderiv ℝ q_S v) := fun x₁ x₂ hx => hγ_imm v hv_lt (by rw [hfd_eq]; simp [hx])
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  obtain ⟨q_S_inv, hW2_open, hqSinv_cd, hqSinv_spec⟩ :=
    s31s_exists_open_localInv_euc2 (hqS_cd.mono (Metric.ball_subset_ball (by linarith))) hqS_bij hqS_inj
  let W_2 : Set (Euc 2) := q_S '' Metric.ball (0 : Euc 2) (1 + 2 * ε_punc)
  -- Step 4: Global `S²` diffeomorphism `Ψ_rad` supported in `γ_punc (closedBall 0 (1 + (7/4)*ε_punc))`.
  let Ψ_rad (y : Euc 3) : Euc 3 :=
    if |y 2| < 1 / 2 ∧ s31sStereoSouth y ∈ W_2 then γ_punc (RS.Ψ_v (q_S_inv (s31sStereoSouth y))) else y
  have hΨrad_on_γ {v : Euc 2} (hv : ‖v‖ < 1 + 2 * ε_punc) : Ψ_rad (γ_punc v) = γ_punc (RS.Ψ_v v) := by
    have hv_ball : v ∈ Metric.ball (0 : Euc 2) (1 + 2 * ε_punc) := mem_ball_zero_iff.mpr hv
    have hcond : |(γ_punc v) 2| < 1 / 2 ∧ s31sStereoSouth (γ_punc v) ∈ W_2 := ⟨hγ_neck v (by linarith), ⟨v, hv_ball, rfl⟩⟩
    dsimp only [Ψ_rad]; rw [ite_eq_left hcond]; change γ_punc (RS.Ψ_v (q_S_inv (q_S v))) = _; rw [hqSinv_spec v hv_ball]
  have hΨrad_fix_out {y : Euc 3} (hy_norm : ‖y‖ = 1)
      (hy_out : y ∉ γ_punc '' Metric.closedBall (0 : Euc 2) (1 + (7 / 4) * ε_punc)) : Ψ_rad y = y := by
    dsimp only [Ψ_rad]; split_ifs with h
    · rcases h.2 with ⟨v, hv, hvEq⟩
      rw [← hvEq, hqSinv_spec v hv]
      have hy_eq : y = γ_punc v := by
        rw [← s31sInvStereoSouth_stereo hy_norm (by linarith [(abs_lt.mp h.1).1]), ← hvEq,
          hqS_inv v (by linarith [mem_ball_zero_iff.mp hv])]
      have hv_ge : 1 + (7 / 4) * ε_punc ≤ ‖v‖ := by
        by_contra hlt; push Not at hlt; exact hy_out ⟨v, mem_closedBall_zero_iff.mpr hlt.le, hy_eq.symm⟩
      rw [(RS.hΨv_out hv_ge).1, ← hy_eq]
    · rfl
  have hΨrad_norm {y : Euc 3} (hy : ‖y‖ = 1) : ‖Ψ_rad y‖ = 1 := by
    by_cases hin : y ∈ γ_punc '' Metric.ball (0 : Euc 2) (1 + 2 * ε_punc)
    · rcases hin with ⟨v, hv, rfl⟩; have hv' := mem_ball_zero_iff.mp hv; rw [hΨrad_on_γ hv']
      have hlt : ‖RS.Ψ_v v‖ < 1 + (5 / 2) * ε_punc := by
        by_cases hge : 1 + (7 / 4) * ε_punc ≤ ‖v‖
        · rw [(RS.hΨv_out hge).1]; linarith
        · push Not at hge; linarith [(RS.hΨv_ball_buf v).mpr hge]
      exact hγ_sphere _ hlt
    · rw [hΨrad_fix_out hy fun h => hin (Set.image_mono (Metric.closedBall_subset_ball (by linarith)) h)]; exact hy
  have hΨrad_inj : Set.InjOn Ψ_rad {y : Euc 3 | ‖y‖ = 1} := by
    intro y₁ hy₁ y₂ hy₂ hEq
    by_cases h1 : y₁ ∈ γ_punc '' Metric.closedBall (0 : Euc 2) (1 + (7 / 4) * ε_punc) <;>
    by_cases h2 : y₂ ∈ γ_punc '' Metric.closedBall (0 : Euc 2) (1 + (7 / 4) * ε_punc)
    · rcases h1 with ⟨v₁, hv₁, rfl⟩; rcases h2 with ⟨v₂, hv₂, rfl⟩
      rw [mem_closedBall_zero_iff] at hv₁ hv₂
      rw [hΨrad_on_γ (by linarith), hΨrad_on_γ (by linarith)] at hEq
      have hle (v : Euc 2) (hv : ‖v‖ ≤ 1 + (7 / 4) * ε_punc) : ‖RS.Ψ_v v‖ ≤ 1 + 2 * ε_punc := by
        rcases lt_or_eq_of_le hv with hlt | heq
        · linarith [(RS.hΨv_ball_buf v).mpr hlt]
        · rw [(RS.hΨv_out heq.ge).1]; linarith
      have hvEq := hγ_inj (mem_closedBall_zero_iff.mpr (hle v₁ hv₁)) (mem_closedBall_zero_iff.mpr (hle v₂ hv₂)) hEq
      have := congrArg RS.Ψ_v_inv hvEq; rw [RS.hΨv_left, RS.hΨv_left] at this; rw [this]
    · rcases h1 with ⟨v₁, hv₁, rfl⟩; rw [mem_closedBall_zero_iff] at hv₁
      rw [hΨrad_on_γ (by linarith), hΨrad_fix_out hy₂ h2] at hEq
      have hle1 : ‖RS.Ψ_v v₁‖ ≤ 1 + (7 / 4) * ε_punc := by
        rcases lt_or_eq_of_le hv₁ with hlt | heq
        · exact ((RS.hΨv_ball_buf v₁).mpr hlt).le
        · rw [(RS.hΨv_out heq.ge).1]; exact heq.le
      exact False.elim (h2 ⟨RS.Ψ_v v₁, mem_closedBall_zero_iff.mpr hle1, hEq⟩)
    · rcases h2 with ⟨v₂, hv₂, rfl⟩; rw [mem_closedBall_zero_iff] at hv₂
      rw [hΨrad_fix_out hy₁ h1, hΨrad_on_γ (by linarith)] at hEq
      have hle2 : ‖RS.Ψ_v v₂‖ ≤ 1 + (7 / 4) * ε_punc := by
        rcases lt_or_eq_of_le hv₂ with hlt | heq
        · exact ((RS.hΨv_ball_buf v₂).mpr hlt).le
        · rw [(RS.hΨv_out heq.ge).1]; exact heq.le
      exact False.elim (h1 ⟨RS.Ψ_v v₂, mem_closedBall_zero_iff.mpr hle2, hEq.symm⟩)
    · rw [hΨrad_fix_out hy₁ h1, hΨrad_fix_out hy₂ h2] at hEq; exact hEq
  -- Step 5: Compose `σ := Ψ_rad ∘ σ_tiny`.
  let σ (u : Euc 2) : Euc 3 := Ψ_rad (σ_tiny u)
  have hK_buf_cl : IsClosed (γ_punc '' Metric.closedBall (0 : Euc 2) (1 + (7 / 4) * ε_punc)) :=
    ((isCompact_closedBall (0 : Euc 2) (1 + (7 / 4) * ε_punc)).image_of_continuousOn
      (hγ_cd.continuousOn.mono (Metric.closedBall_subset_ball (by linarith)))).isClosed
  have hσ_cd_and_imm : ∀ u, ‖u‖ < 1 + δ_σ → ContDiffAt ℝ ∞ σ u ∧ Function.Injective (fderiv ℝ σ u) := by
    intro u hu
    have hσt_at : ContDiffAt ℝ ∞ σ_tiny u := hσtiny_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hu))
    by_cases hin : σ_tiny u ∈ γ_punc '' Metric.closedBall (0 : Euc 2) (1 + (7 / 4) * ε_punc)
    · rcases hin with ⟨v, hv, hvEq⟩; rw [mem_closedBall_zero_iff] at hv
      have hopen_U2 : IsOpen {y : Euc 3 | |y 2| < 1 / 2 ∧ s31sStereoSouth y ∈ W_2} :=
        (contDiffOn_s31sStereoSouth.continuousOn.mono fun y hy => by
          have hy' : |y 2| < 1 / 2 := hy; change -1 < y 2; linarith [(abs_lt.mp hy').1]).isOpen_inter_preimage
          (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.abs) continuous_const) hW2_open
      have hmem_U2 : σ_tiny u ∈ {y : Euc 3 | |y 2| < 1 / 2 ∧ s31sStereoSouth y ∈ W_2} := by
        rw [← hvEq]; exact ⟨hγ_neck v (by linarith), ⟨v, mem_ball_zero_iff.mpr (by linarith), rfl⟩⟩
      have hev : σ =ᶠ[𝓝 u] fun x => γ_punc (RS.Ψ_v (q_S_inv (s31sStereoSouth (σ_tiny x)))) := by
        filter_upwards [hσt_at.continuousAt.preimage_mem_nhds (hopen_U2.mem_nhds hmem_U2)] with x hx
        dsimp only [σ, Ψ_rad]; exact ite_eq_left hx
      have hst_cdAt : ContDiffAt ℝ ∞ s31sStereoSouth (σ_tiny u) :=
        contDiffOn_s31sStereoSouth.contDiffAt ((isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous).mem_nhds
          (by change -1 < (σ_tiny u) 2; linarith [(abs_lt.mp hmem_U2.1).1]))
      have hqinv_cdAt : ContDiffAt ℝ ∞ q_S_inv (s31sStereoSouth (σ_tiny u)) :=
        hqSinv_cd.contDiffAt (hW2_open.mem_nhds hmem_U2.2)
      have hqinv_val : q_S_inv (s31sStereoSouth (σ_tiny u)) = v := by
        rw [← hvEq]; exact hqSinv_spec v (mem_ball_zero_iff.mpr (by linarith))
      have hΨv_lt : ‖RS.Ψ_v v‖ < 1 + (5 / 2) * ε_punc := by
        rcases lt_or_eq_of_le hv with hlt | heq
        · linarith [(RS.hΨv_ball_buf v).mpr hlt]
        · rw [(RS.hΨv_out heq.ge).1]; linarith
      have hγ_cdAt : ContDiffAt ℝ ∞ γ_punc (RS.Ψ_v (q_S_inv (s31sStereoSouth (σ_tiny u)))) := by
        rw [hqinv_val]; exact hγ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hΨv_lt))
      have hmid_cd : ContDiffAt ℝ ∞ (fun x => q_S_inv (s31sStereoSouth (σ_tiny x))) u :=
        hqinv_cdAt.comp u (hst_cdAt.comp u hσt_at)
      refine ⟨(hγ_cdAt.comp u (RS.hΨv_cd.contDiffAt.comp u hmid_cd)).congr_of_eventuallyEq hev, ?_⟩
      rw [hev.fderiv_eq]
      have hleft_eq : (fun x => q_S (q_S_inv (s31sStereoSouth (σ_tiny x)))) =ᶠ[𝓝 u] fun x => s31sStereoSouth (σ_tiny x) := by
        filter_upwards [hσt_at.continuousAt.preimage_mem_nhds (hopen_U2.mem_nhds hmem_U2)] with x hx
        rcases hx.2 with ⟨vx, hvx, hvxEq⟩; rw [← hvxEq, hqSinv_spec vx hvx]
      have hright_eq : (fun x => s31sInvStereoSouth (s31sStereoSouth (σ_tiny x))) =ᶠ[𝓝 u] σ_tiny := by
        filter_upwards [Filter.inter_mem (hσt_at.continuousAt.preimage_mem_nhds (hopen_U2.mem_nhds hmem_U2))
          (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hu))] with x hx
        exact s31sInvStereoSouth_stereo (hσtiny_norm x (mem_ball_zero_iff.mp hx.2)) (by linarith [(abs_lt.mp hx.1.1).1])
      have hmid_inj : Function.Injective (fderiv ℝ (fun x => q_S_inv (s31sStereoSouth (σ_tiny x))) u) := by
        have hq_cdAt_v : ContDiffAt ℝ ∞ q_S (q_S_inv (s31sStereoSouth (σ_tiny u))) := by
          rw [hqinv_val]; exact hqS_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (by linarith)))
        have h1 : fderiv ℝ (fun x => s31sStereoSouth (σ_tiny x)) u =
            (fderiv ℝ q_S (q_S_inv (s31sStereoSouth (σ_tiny u)))).comp
              (fderiv ℝ (fun x => q_S_inv (s31sStereoSouth (σ_tiny x))) u) := by
          rw [← hleft_eq.fderiv_eq]
          exact ((hq_cdAt_v.differentiableAt (by simp)).hasFDerivAt.comp u (hmid_cd.differentiableAt (by simp)).hasFDerivAt).fderiv
        have h2 : fderiv ℝ σ_tiny u =
            (fderiv ℝ s31sInvStereoSouth (s31sStereoSouth (σ_tiny u))).comp
              (fderiv ℝ (fun x => s31sStereoSouth (σ_tiny x)) u) := by
          rw [← hright_eq.fderiv_eq]
          exact ((contDiff_s31sInvStereoSouth.differentiable (by simp) _).hasFDerivAt.comp u
            ((hst_cdAt.comp u hσt_at).differentiableAt (by simp)).hasFDerivAt).fderiv
        intro w₁ w₂ hw; apply hσtiny_imm u hu; rw [h2, h1]; simp [hw]
      have hfd_tot : HasFDerivAt (fun x => γ_punc (RS.Ψ_v (q_S_inv (s31sStereoSouth (σ_tiny x)))))
          ((fderiv ℝ γ_punc (RS.Ψ_v (q_S_inv (s31sStereoSouth (σ_tiny u))))).comp
            ((fderiv ℝ RS.Ψ_v (q_S_inv (s31sStereoSouth (σ_tiny u)))).comp
              (fderiv ℝ (fun x => q_S_inv (s31sStereoSouth (σ_tiny x))) u))) u :=
        (hγ_cdAt.differentiableAt (by simp)).hasFDerivAt.comp u
          ((RS.hΨv_cd.differentiable (by simp) _).hasFDerivAt.comp u (hmid_cd.differentiableAt (by simp)).hasFDerivAt)
      rw [hfd_tot.fderiv]
      have hγi : Function.Injective (fderiv ℝ γ_punc (RS.Ψ_v (q_S_inv (s31sStereoSouth (σ_tiny u))))) := by
        rw [hqinv_val]; exact hγ_imm (RS.Ψ_v v) hΨv_lt
      exact hγi.comp ((RS.hΨv_bij _).1.comp hmid_inj)
    · have hev : σ =ᶠ[𝓝 u] σ_tiny := by
        filter_upwards [Filter.inter_mem (hσt_at.continuousAt.preimage_mem_nhds (hK_buf_cl.isOpen_compl.mem_nhds hin))
          (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hu))] with x hx
        exact hΨrad_fix_out (hσtiny_norm x (mem_ball_zero_iff.mp hx.2)) hx.1
      exact ⟨hσt_at.congr_of_eventuallyEq hev, by rw [hev.fderiv_eq]; exact hσtiny_imm u hu⟩
  -- Step 6: Collar radius function `γ_rad(ρ) := RS.β_rad (r_rad ρ)` and `δ_col ∈ (0, 1/8]`.
  let γ_rad (ρ : ℝ) : ℝ := RS.β_rad (r_rad ρ)
  have hγrad_1 : γ_rad 1 = 1 + ε_punc := by dsimp only [γ_rad]; rw [hrrad_1, RS.hβ_rtiny]
  have hγrad_cont1 : ContinuousAt γ_rad 1 :=
    (RS.hβ_cd.contDiffAt (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr (hrrad_pos 1 zero_lt_one (by norm_num))))).continuousAt.comp
      (hrrad_cd.contDiffAt (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr zero_lt_one))).continuousAt
  obtain ⟨δ_col0, hδc0_pos, hδc0_lt⟩ := Metric.continuousAt_iff.mp hγrad_cont1 ((3 / 4) * ε_punc) (by positivity)
  let δ_col : ℝ := min (1 / 8) (δ_col0 / 2)
  have hδcol_pos : 0 < δ_col := lt_min (by norm_num) (half_pos hδc0_pos)
  have hδcol_le : δ_col ≤ 1 / 8 := min_le_left _ _
  have hγrad_cd : ContDiffOn ℝ ∞ γ_rad (Set.Ioo (1 - 2 * δ_col) (1 + δ_σ)) :=
    RS.hβ_cd.comp (hrrad_cd.mono (by exact fun ρ hρ => by change 0 < ρ; linarith [hρ.1, hδcol_le]))
      fun ρ hρ => hrrad_pos ρ (by linarith [hρ.1, hδcol_le]) (by linarith [hρ.2, hδσ_le])
  have hγrad_deriv_neg : ∀ ρ, 1 - δ_col ≤ ρ → ρ ≤ 1 + δ_σ / 2 → deriv γ_rad ρ < 0 := fun ρ hlo hhi => by
    have hρ0 : 0 < ρ := by linarith
    have hρhi : ρ < 1 + 1 / 8 := by linarith
    have hhd : HasDerivAt γ_rad (deriv RS.β_rad (r_rad ρ) * deriv r_rad ρ) ρ :=
      ((RS.hβ_cd.contDiffAt (isOpen_Ioi.mem_nhds (hrrad_pos ρ hρ0 hρhi))).differentiableAt (by simp)).hasDerivAt.comp ρ
        ((hrrad_cd.contDiffAt (isOpen_Ioi.mem_nhds hρ0)).differentiableAt (by simp)).hasDerivAt
    rw [hhd.deriv]
    exact mul_neg_of_pos_of_neg (RS.hβ_deriv_pos (hrrad_pos ρ hρ0 hρhi)) (hrrad_deriv_neg ρ (by linarith) (by linarith))
  have hγrad_strictAnti : StrictAntiOn γ_rad (Set.Icc (1 - δ_col) (1 + δ_σ / 2)) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (hγrad_cd.continuousOn.mono (by exact fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩))
      fun x hx => by rw [interior_Icc] at hx; exact hγrad_deriv_neg x hx.1.le hx.2.le
  have hγrad_lt_buf : ∀ ρ, 1 - δ_col ≤ ρ → ρ ≤ 1 + δ_σ / 2 → γ_rad ρ < 1 + (7 / 4) * ε_punc := fun ρ hlo hhi => by
    by_cases h1 : ρ ≤ 1
    · have hd : dist ρ 1 < δ_col0 := by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [min_le_right (1 / 8 : ℝ) (δ_col0 / 2)]
      have h := hδc0_lt hd; rw [Real.dist_eq, hγrad_1, abs_lt] at h; linarith
    · push Not at h1
      have hlt := hγrad_strictAnti ⟨by linarith, by linarith⟩ ⟨hlo, hhi⟩ h1
      rw [hγrad_1] at hlt; linarith
  have hσ_collar : ∀ u, 1 - δ_col ≤ ‖u‖ → ‖u‖ ≤ 1 + δ_σ / 2 → σ u = γ_punc (γ_rad ‖u‖ • (‖u‖⁻¹ • u)) := by
    intro u hlo hhi
    have hu0 : 0 < ‖u‖ := by linarith
    have huhi : ‖u‖ < 1 + 1 / 8 := by linarith
    have hrm : r_rad ‖u‖ < r_dom / 2 := hrrad_small ‖u‖ (by linarith) (by linarith)
    have hv_dom : r_rad ‖u‖ • (‖u‖⁻¹ • u) ∈ Metric.ball (0 : Euc 2) r_dom := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (hrrad_pos _ hu0 huhi).le, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hu0.le), inv_mul_cancel₀ hu0.ne', mul_one]; linarith
    have hv_lt2 : ‖r_rad ‖u‖ • (‖u‖⁻¹ • u)‖ < 1 + 2 * ε_punc := by
      have : r_dom ≤ 1 / 2 := min_le_left _ _; linarith [mem_ball_zero_iff.mp hv_dom]
    dsimp only [σ]
    rw [hσtiny_out u (by linarith) (by linarith), hg_inv _ hv_dom, hΨrad_on_γ hv_lt2,
      RS.hΨv_ray (hrrad_pos _ hu0 huhi) (by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu0.le), inv_mul_cancel₀ hu0.ne'])]
  -- Step 7: Exact range on `closedBall 0 1` and two-ball cap agreement.
  have hσ_range : ∀ p : Euc 3, ‖p‖ = 1 →
      (p ∈ σ '' Metric.closedBall (0 : Euc 2) 1 ↔ p ∉ γ_punc '' Metric.ball (0 : Euc 2) (1 + ε_punc)) := by
    intro p hp
    have hΨ_surj : ∀ y : Euc 3, ‖y‖ = 1 → ∃ x : Euc 3, ‖x‖ = 1 ∧ Ψ_rad x = y := fun y hy => by
      by_cases hin : y ∈ γ_punc '' Metric.closedBall (0 : Euc 2) (1 + (7 / 4) * ε_punc)
      · rcases hin with ⟨w, hw, rfl⟩; rw [mem_closedBall_zero_iff] at hw
        have hlt : ‖RS.Ψ_v_inv w‖ < 1 + 2 * ε_punc := by
          rcases lt_or_eq_of_le hw with hlt' | heq
          · linarith [(RS.hΨv_ball_buf (RS.Ψ_v_inv w)).mp (by rwa [RS.hΨv_right])]
          · rw [(RS.hΨv_out heq.ge).2]; linarith
        exact ⟨γ_punc (RS.Ψ_v_inv w), hγ_sphere _ (by linarith), by rw [hΨrad_on_γ hlt, RS.hΨv_right]⟩
      · exact ⟨y, hy, hΨrad_fix_out hy hin⟩
    obtain ⟨p0, hp0_norm, hp0_eq⟩ := hΨ_surj p hp
    have htiny_eq : (fun v => s31sRotZ swarmZeroAngle (s31sInvStereoMinus (g v))) '' Metric.ball (0 : Euc 2) r_tiny =
        γ_punc '' Metric.ball (0 : Euc 2) r_tiny := by
      ext y; constructor <;> rintro ⟨v, hv, rfl⟩
      · exact ⟨v, hv, (hg_inv v (Metric.ball_subset_ball (by linarith) hv)).symm⟩
      · exact ⟨v, hv, hg_inv v (Metric.ball_subset_ball (by linarith) hv)⟩
    have hmem_iff_p0 : p ∈ γ_punc '' Metric.ball (0 : Euc 2) (1 + ε_punc) ↔ p0 ∈ γ_punc '' Metric.ball (0 : Euc 2) r_tiny := by
      constructor
      · rintro ⟨w, hw, hwEq⟩; rw [mem_ball_zero_iff] at hw
        have hv_lt : ‖RS.Ψ_v_inv w‖ < r_tiny := (RS.hΨv_ball_tiny (RS.Ψ_v_inv w)).mp (by rwa [RS.hΨv_right])
        have h1 : Ψ_rad (γ_punc (RS.Ψ_v_inv w)) = p := by
          rw [hΨrad_on_γ (by linarith), RS.hΨv_right, hwEq]
        exact ⟨RS.Ψ_v_inv w, mem_ball_zero_iff.mpr hv_lt,
          (hΨrad_inj hp0_norm (hγ_sphere _ (by linarith)) (hp0_eq.trans h1.symm)).symm⟩
      · rintro ⟨v, hv, hvEq⟩; rw [mem_ball_zero_iff] at hv
        exact ⟨RS.Ψ_v v, mem_ball_zero_iff.mpr ((RS.hΨv_ball_tiny v).mpr hv),
          by rw [← hp0_eq, ← hvEq, hΨrad_on_γ (by linarith)]⟩
    have hmem_σ : p ∈ σ '' Metric.closedBall (0 : Euc 2) 1 ↔ p0 ∈ σ_tiny '' Metric.closedBall (0 : Euc 2) 1 := by
      constructor
      · rintro ⟨u, hu, huEq⟩
        exact ⟨u, hu, hΨrad_inj (hσtiny_norm u (by linarith [mem_closedBall_zero_iff.mp hu])) hp0_norm (huEq.trans hp0_eq.symm)⟩
      · rintro ⟨u, hu, huEq⟩; exact ⟨u, hu, by change Ψ_rad (σ_tiny u) = p; rw [huEq, hp0_eq]⟩
    rw [hmem_σ, hmem_iff_p0, ← htiny_eq]; exact hσtiny_range p0 hp0_norm
  have hCap_eq : ∀ s z (hz : z ∈ Metric.ball (Cap.c_s s) (Cap.R_s s + Cap.δ_s s)),
      σ z = (swarmContractionCapParam s ⟨Cap.φ_s s z, mem_closedBall_zero_iff.mpr (Cap.hφ_le1 s z hz)⟩).1 := fun s z hz => by
    have hz_half : ‖z‖ < 1 / 2 := mem_ball_zero_iff.mp (Cap.hBall_half s (Metric.ball_subset_closedBall hz))
    have hσt := hσtiny_in z hz_half.le
    have hnot : σ_tiny z ∉ γ_punc '' Metric.closedBall (0 : Euc 2) (1 + (7 / 4) * ε_punc) := by
      rintro ⟨v, hv, hvEq⟩
      have hlt := hγ_neck v (by linarith [mem_closedBall_zero_iff.mp hv])
      have hgt := Cap.hZ_gt_half s z hz; rw [← hσt, ← hvEq] at hgt; linarith
    dsimp only [σ]; rw [hΨrad_fix_out (hσtiny_norm z (by linarith)) hnot, hσt]; exact Cap.hCap_eq s z hz
  have hCap_mem_iff : ∀ (s : Bool) (u : ClosedD2) (v : ClosedD2),
      σ u.1 = (swarmContractionCapParam s v).1 →
      (‖(v : Euc 2)‖ < 1 / 2 - r₀ ↔ u.1 ∈ Metric.ball (Cap.c_s s) (Cap.R_s s)) := by
    intro s u v hEq
    have hv_z : (1 / 2 : ℝ) ≤ |(swarmContractionCapParam s v).1 2| := by
      have hv1 : ‖(v : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
      have hrt : 1 / 2 ≤ Real.sqrt (1 - (3 / 4 : ℝ) * ‖(v : Euc 2)‖ ^ 2) := by
        rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by nlinarith [norm_nonneg (v : Euc 2)])
      cases s <;> simp [swarmContractionCapParam, abs_of_nonneg (Real.sqrt_nonneg _)] <;> linarith
    have hσt_eq : σ_tiny u.1 = (swarmContractionCapParam s v).1 := by
      have hnot : (swarmContractionCapParam s v).1 ∉ γ_punc '' Metric.closedBall (0 : Euc 2) (1 + (7 / 4) * ε_punc) := by
        rintro ⟨w, hw, hwEq⟩; have hlt := hγ_neck w (by linarith [mem_closedBall_zero_iff.mp hw]); rw [hwEq] at hlt; linarith
      have hfix := hΨrad_fix_out (mem_sphere_zero_iff_norm.mp (swarmContractionCapParam s v).2) hnot
      exact hΨrad_inj (hσtiny_norm u.1 (by linarith [mem_closedBall_zero_iff.mp u.2]))
        (mem_sphere_zero_iff_norm.mp (swarmContractionCapParam s v).2) (hEq.trans hfix.symm)
    constructor
    · intro hv_lt
      have hv_mem : v.1 ∈ Cap.φ_s s '' Metric.ball (Cap.c_s s) (Cap.R_s s) := by
        rw [Cap.hφ_image_open]; exact mem_ball_zero_iff.mpr hv_lt
      rcases hv_mem with ⟨z, hz, hzEq⟩
      have hz_o : z ∈ Metric.ball (Cap.c_s s) (Cap.R_s s + Cap.δ_s s) :=
        Metric.ball_subset_ball (by linarith [Cap.hδ_pos s]) hz
      have hsub_eq : (⟨Cap.φ_s s z, mem_closedBall_zero_iff.mpr (Cap.hφ_le1 s z hz_o)⟩ : ClosedD2) = v := Subtype.ext hzEq
      have hz_half : ‖z‖ < 1 / 2 := mem_ball_zero_iff.mp (Cap.hBall_half s (Metric.ball_subset_closedBall hz_o))
      have h1 : σ_tiny z = σ_tiny u.1 := by rw [hσt_eq, ← hsub_eq, ← Cap.hCap_eq s z hz_o]; exact hσtiny_in z hz_half.le
      have huz : u.1 = z := (hσtiny_inj (mem_closedBall_zero_iff.mpr (by linarith))
        (mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp u.2])) h1).symm
      rwa [huz]
    · intro hu_ball
      have hu_half : ‖u.1‖ < 1 / 2 := mem_ball_zero_iff.mp
        (Cap.hBall_half s (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith [Cap.hδ_pos s]) hu_ball)))
      rw [hσtiny_in u.1 hu_half.le] at hσt_eq
      exact (Cap.hMem_iff s u.1 v hσt_eq).2.mpr hu_ball
  exact ⟨{
    σ := σ, δ_σ := δ_σ, δ_col := δ_col, γ_rad := γ_rad
    hδσ_pos := hδσ_pos, hδσ_le := hδσ_le, hδcol_pos := hδcol_pos, hδcol_lt := hδcol_le
    hγrad_cd := hγrad_cd, hγrad_1 := hγrad_1, hγrad_deriv_neg := hγrad_deriv_neg
    hγrad_strictAnti := hγrad_strictAnti
    hγrad_bounds := fun ρ hlo hhi =>
      ⟨by rcases eq_or_lt_of_le hhi with rfl | hlt
          · rw [hγrad_1]
          · rw [← hγrad_1]; exact (hγrad_strictAnti ⟨hlo, by linarith⟩ ⟨by linarith, by linarith⟩ hlt).le,
       hγrad_lt_buf ρ hlo (by linarith)⟩
    hγrad_ext_bounds := fun ρ hlo hhi =>
      ⟨RS.hβ_pos (hrrad_pos ρ (by linarith) (by linarith)), hγrad_lt_buf ρ hlo hhi⟩
    hσ_cd := fun u hu => (hσ_cd_and_imm u (mem_ball_zero_iff.mp hu)).1.contDiffWithinAt
    hσ_sphere := fun u hu => hΨrad_norm (hσtiny_norm u hu)
    hσ_imm := fun u hu => (hσ_cd_and_imm u hu).2
    hσ_inj := fun u₁ hu₁ u₂ hu₂ hEq =>
      hσtiny_inj hu₁ hu₂ (hΨrad_inj (hσtiny_norm u₁ (by linarith [mem_closedBall_zero_iff.mp hu₁]))
        (hσtiny_norm u₂ (by linarith [mem_closedBall_zero_iff.mp hu₂])) hEq)
    hσ_collar := hσ_collar, hσ_range := hσ_range
    c_s := Cap.c_s, R_s := Cap.R_s, δ_s := Cap.δ_s, φ_s := Cap.φ_s
    hR_pos := Cap.hR_pos, hδ_pos := Cap.hδ_pos, hBall_half := Cap.hBall_half, hBalls_disj := Cap.hBalls_disj
    hφ_cd := Cap.hφ_cd, hφ_bij := Cap.hφ_bij, hφ_inj := Cap.hφ_inj
    hφ_image := Cap.hφ_image, hφ_image_open := Cap.hφ_image_open, hφ_le1 := Cap.hφ_le1
    hCap_eq := hCap_eq, hCap_mem_iff := hCap_mem_iff
  }⟩

end S31SMasterStereoPuncture

#print axioms s31s_exists_sphere_stereo_puncture

end Poincare4DModern.Core
