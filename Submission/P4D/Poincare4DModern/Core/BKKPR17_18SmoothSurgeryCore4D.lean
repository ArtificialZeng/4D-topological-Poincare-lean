import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.SmoothGropeSurgeryAndKirby13_2
import Submission.P4D.Poincare4DModern.Core.BKKPR18_28SingleNhdSkyscraper4D
import Submission.P4D.Poincare4DModern.Core.BKKPR13_28UnconditionalSkyscraper4D
import Submission.P4D.Poincare4DModern.DiffTop.ManifoldNormalFramingAndGeneric4D
import Submission.P4D.Poincare4DModern.DiffTop.GuidingArcChart4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Smooth 4D Seam-Gluing, Linking Annuli, Diffeomorphism Push-Forwards & Multi-Puncture Stages
(`BKKPR17_18SmoothSurgeryCore4D`)

Core smooth 4-manifold surgery infrastructure for Pillar 1B (BKKPR Ch. 17–18):
- Section 1.1: `outerCollarProfile`, `outerCollarMap4D`, `glueSmooth4DAlongSeamWithInner`, `glueSmooth4DAlongSeam`
- Section 1.2–1.3: `modelLinkingAnnulus4D`, `elemShift4D`, `SmoothDiffeo4D.ofChartDiffeo`, functorial `SmoothModelGrope4D.mapDiffeoWithCarriers`
- Section 1.4.1–1.4.3: `SmoothCap4D.replaceDiscAlongSeam`, `banachContractionDiffeoEuc`, `exists_2d_disc_moving_diffeo`, `mobiusPants2D`, `SmoothModelSurfaceStage4D.ofMultiPuncturedBase`
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer Poincare4DModern.Decomposition
open scoped Topology unitInterval Manifold ContDiff BigOperators

/-! ## Part 1 — Smooth 4D Seam-Gluing, Thickened Linking Annulus `T_minus`, Tubing & Contraction -/

section Smooth4DSeamGluing

/-- Smooth 1D outer radial reparametrization `ψ(r) = 1 + (r - 1) * (Λ + (1 - Λ) * φ(r))` blending
linear `1 + Λ * (r - 1)` (for `r ≤ 1 + ε₀ / 4`) smoothly into `r` (for `r ≥ 1 + ε₀ / 2`), with
strictly positive derivative `≥ Λ` on ALL of `ℝ` whenever `0 < Λ ≤ 1` and `0 < ε₀`! -/
def outerCollarProfile (Λ ε₀ r : ℝ) : ℝ :=
  1 + (r - 1) * (Λ + (1 - Λ) * Real.smoothTransition (4 * (r - 1) / ε₀ - 1))

lemma contDiff_outerCollarProfile (Λ ε₀ : ℝ) : ContDiff ℝ ∞ (outerCollarProfile Λ ε₀) := by
  unfold outerCollarProfile
  have harg : ContDiff ℝ ∞ (fun r : ℝ => 4 * (r - 1) / ε₀ - 1) :=
    ((contDiff_const.mul (contDiff_id.sub contDiff_const)).div_const ε₀).sub contDiff_const
  exact contDiff_const.add ((contDiff_id.sub contDiff_const).mul
    (contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp harg))))

lemma outerCollarProfile_eq_lin {Λ ε₀ r : ℝ} (hε : 0 < ε₀) (hr : r ≤ 1 + ε₀ / 4) :
    outerCollarProfile Λ ε₀ r = 1 + Λ * (r - 1) := by
  unfold outerCollarProfile
  have h0 : 4 * (r - 1) / ε₀ - 1 ≤ 0 := by
    have : 4 * (r - 1) / ε₀ ≤ 1 := (div_le_one hε).mpr (by linarith)
    linarith
  rw [Real.smoothTransition.zero_of_nonpos h0]; ring

lemma outerCollarProfile_eq_id {Λ ε₀ r : ℝ} (hε : 0 < ε₀) (hr : 1 + ε₀ / 2 ≤ r) :
    outerCollarProfile Λ ε₀ r = r := by
  unfold outerCollarProfile
  have h1 : 1 ≤ 4 * (r - 1) / ε₀ - 1 := by
    have : 2 ≤ 4 * (r - 1) / ε₀ := (le_div_iff₀ hε).mpr (by linarith)
    linarith
  rw [Real.smoothTransition.one_of_one_le h1]; ring

lemma hasDerivAt_outerCollarProfile_ge {Λ ε₀ : ℝ} (_hΛ0 : 0 < Λ) (hΛ1 : Λ ≤ 1)
    (hε : 0 < ε₀) (r : ℝ) :
    ∃ d : ℝ, HasDerivAt (outerCollarProfile Λ ε₀) d r ∧ Λ ≤ d := by
  let g : ℝ → ℝ := fun t => 4 * (t - 1) / ε₀ - 1
  have hg : HasDerivAt g (4 / ε₀) r := by
    have h1 : HasDerivAt (fun t : ℝ => t - 1) 1 r := (hasDerivAt_id r).sub_const 1
    have h2 : HasDerivAt (fun t : ℝ => 4 * (t - 1) / ε₀) (4 * 1 / ε₀) r := (h1.const_mul 4).div_const ε₀
    exact (h2.sub_const 1).congr_deriv (by ring)
  have hst : HasDerivAt (fun t => Real.smoothTransition (g t))
      (deriv Real.smoothTransition (g r) * (4 / ε₀)) r :=
    (Real.smoothTransition.contDiff.differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0) (g r)).hasDerivAt.comp r hg
  have hfac : HasDerivAt (fun t => Λ + (1 - Λ) * Real.smoothTransition (g t))
      ((1 - Λ) * (deriv Real.smoothTransition (g r) * (4 / ε₀))) r := by
    have h := (hasDerivAt_const r Λ).add (hst.const_mul (1 - Λ))
    rwa [zero_add] at h
  have hmul : HasDerivAt (fun t => (t - 1) * (Λ + (1 - Λ) * Real.smoothTransition (g t)))
      (1 * (Λ + (1 - Λ) * Real.smoothTransition (g r)) +
        (r - 1) * ((1 - Λ) * (deriv Real.smoothTransition (g r) * (4 / ε₀)))) r :=
    ((hasDerivAt_id r).sub_const 1).mul hfac
  have htot : HasDerivAt (outerCollarProfile Λ ε₀)
      (Λ + (1 - Λ) * Real.smoothTransition (g r) +
        (r - 1) * (1 - Λ) * deriv Real.smoothTransition (g r) * (4 / ε₀)) r := by
    have hadd := (hasDerivAt_const r (1 : ℝ)).add hmul
    exact hadd.congr_deriv (by ring)
  refine ⟨_, htot, ?_⟩
  have hst0 : 0 ≤ Real.smoothTransition (g r) := Real.smoothTransition.nonneg _
  have hterm1 : 0 ≤ (1 - Λ) * Real.smoothTransition (g r) := mul_nonneg (by linarith) hst0
  have hterm2 : 0 ≤ (r - 1) * (1 - Λ) * deriv Real.smoothTransition (g r) * (4 / ε₀) := by
    by_cases hr1 : 1 ≤ r
    · have hd0 : 0 ≤ deriv Real.smoothTransition (g r) := Real.smoothTransition.monotone.deriv_nonneg
      have h4ε : 0 ≤ 4 / ε₀ := div_nonneg (by norm_num) hε.le
      exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hd0) h4ε
    · push Not at hr1
      have hg_neg : g r < 0 := by
        dsimp only [g]
        have : 4 * (r - 1) / ε₀ < 0 := div_neg_of_neg_of_pos (by linarith) hε
        linarith
      have hev : Real.smoothTransition =ᶠ[𝓝 (g r)] fun _ : ℝ => (0 : ℝ) :=
        Filter.eventually_of_mem (Iio_mem_nhds hg_neg) fun s hs => Real.smoothTransition.zero_of_nonpos hs.le
      rw [hev.deriv_eq, deriv_const]; simp
  linarith

lemma outerCollarProfile_strictMono {Λ ε₀ : ℝ} (hΛ0 : 0 < Λ) (hΛ1 : Λ ≤ 1) (hε : 0 < ε₀) :
    StrictMono (outerCollarProfile Λ ε₀) := by
  refine strictMono_of_deriv_pos fun r => ?_
  obtain ⟨d, hd, hge⟩ := hasDerivAt_outerCollarProfile_ge hΛ0 hΛ1 hε r
  rw [hd.deriv]; linarith

lemma outerCollarProfile_bounds {Λ ε₀ r : ℝ} (hΛ0 : 0 < Λ) (hΛ1 : Λ ≤ 1) (hε : 0 < ε₀)
    (hr1 : 1 ≤ r) (hr2 : r ≤ 1 + ε₀) :
    1 ≤ outerCollarProfile Λ ε₀ r ∧ outerCollarProfile Λ ε₀ r ≤ 1 + ε₀ := by
  have hsm := outerCollarProfile_strictMono hΛ0 hΛ1 hε
  have h1 : outerCollarProfile Λ ε₀ 1 = 1 := by
    rw [outerCollarProfile_eq_lin hε (by linarith)]; ring
  have h2 : outerCollarProfile Λ ε₀ (1 + ε₀) = 1 + ε₀ :=
    outerCollarProfile_eq_id hε (by linarith)
  exact ⟨h1 ▸ hsm.monotone hr1, h2 ▸ hsm.monotone hr2⟩

lemma outerCollarProfile_pos {Λ ε₀ r : ℝ} (hΛ0 : 0 < Λ) (hΛ1 : Λ ≤ 1) (hε : 0 < ε₀)
    (hr : 1 / 2 ≤ r) : 0 < outerCollarProfile Λ ε₀ r := by
  have hsm := outerCollarProfile_strictMono hΛ0 hΛ1 hε
  have hhalf : outerCollarProfile Λ ε₀ (1 / 2) = 1 - Λ / 2 := by
    rw [outerCollarProfile_eq_lin hε (by linarith)]; ring
  have hle := hsm.monotone hr
  linarith

/-- Smooth 4D outer radial collar map `(u, v) ↦ ((outerCollarProfile Λ ε₀ ‖u‖ / ‖u‖) • u, v)`. -/
def outerCollarMap4D (Λ ε₀ : ℝ) (z : Euc4) : Euc4 :=
  let u := (euc4ToEuc2Prod z).1
  euc2ProdToEuc4 ((outerCollarProfile Λ ε₀ ‖u‖ * ‖u‖⁻¹) • u, (euc4ToEuc2Prod z).2)

lemma outerCollarMap4D_eq_collarLinMap {Λ ε₀ : ℝ} (hε : 0 < ε₀) {z : Euc4}
    (hz : ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + ε₀ / 4) :
    outerCollarMap4D Λ ε₀ z = collarLinMap Λ z := by
  dsimp only [outerCollarMap4D, collarLinMap]
  rw [outerCollarProfile_eq_lin hε hz]
  congr 1; congr 1; congr 1; ring

lemma outerCollarMap4D_eq_id {Λ ε₀ : ℝ} (hε : 0 < ε₀) {z : Euc4}
    (hz : 1 + ε₀ / 2 ≤ ‖(euc4ToEuc2Prod z).1‖) :
    outerCollarMap4D Λ ε₀ z = z := by
  dsimp only [outerCollarMap4D]
  have hpos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith
  rw [outerCollarProfile_eq_id hε hz, mul_inv_cancel₀ hpos.ne', one_smul,
    euc2ProdToEuc4_euc4ToEuc2Prod]

lemma norm_fst_outerCollarMap4D {Λ ε₀ : ℝ} (hΛ0 : 0 < Λ) (hΛ1 : Λ ≤ 1) (hε : 0 < ε₀)
    {z : Euc4} (hz : 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖) :
    ‖(euc4ToEuc2Prod (outerCollarMap4D Λ ε₀ z)).1‖ = outerCollarProfile Λ ε₀ ‖(euc4ToEuc2Prod z).1‖ := by
  unfold outerCollarMap4D
  rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_mul, abs_inv]
  have hpos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith
  have hψ : 0 < outerCollarProfile Λ ε₀ ‖(euc4ToEuc2Prod z).1‖ :=
    outerCollarProfile_pos hΛ0 hΛ1 hε hz
  rw [abs_of_pos hψ, abs_of_pos hpos, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]

lemma snd_outerCollarMap4D (Λ ε₀ : ℝ) (z : Euc4) :
    (euc4ToEuc2Prod (outerCollarMap4D Λ ε₀ z)).2 = (euc4ToEuc2Prod z).2 := by
  unfold outerCollarMap4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4]

lemma outerCollarMap4D_injOn {Λ ε₀ : ℝ} (hΛ0 : 0 < Λ) (hΛ1 : Λ ≤ 1) (hε : 0 < ε₀) :
    Set.InjOn (outerCollarMap4D Λ ε₀) {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖} := by
  intro z₁ hz₁ z₂ hz₂ hEq
  have hnorm : outerCollarProfile Λ ε₀ ‖(euc4ToEuc2Prod z₁).1‖ =
      outerCollarProfile Λ ε₀ ‖(euc4ToEuc2Prod z₂).1‖ := by
    rw [← norm_fst_outerCollarMap4D hΛ0 hΛ1 hε hz₁, ← norm_fst_outerCollarMap4D hΛ0 hΛ1 hε hz₂, hEq]
  have hr : ‖(euc4ToEuc2Prod z₁).1‖ = ‖(euc4ToEuc2Prod z₂).1‖ :=
    (outerCollarProfile_strictMono hΛ0 hΛ1 hε).injective hnorm
  have h1 := congrArg (fun w => (euc4ToEuc2Prod w).1) hEq
  have h2 := congrArg (fun w => (euc4ToEuc2Prod w).2) hEq
  rw [snd_outerCollarMap4D, snd_outerCollarMap4D] at h2
  dsimp only [outerCollarMap4D] at h1
  rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hr] at h1
  have hc_ne : outerCollarProfile Λ ε₀ ‖(euc4ToEuc2Prod z₂).1‖ * ‖(euc4ToEuc2Prod z₂).1‖⁻¹ ≠ 0 :=
    mul_ne_zero (outerCollarProfile_pos hΛ0 hΛ1 hε hz₂).ne'
      (inv_ne_zero (by linarith [show (1 / 2 : ℝ) ≤ ‖(euc4ToEuc2Prod z₂).1‖ from hz₂]))
  have hu : (euc4ToEuc2Prod z₁).1 = (euc4ToEuc2Prod z₂).1 := smul_right_injective Euc2 hc_ne h1
  rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂, Prod.ext hu h2]

lemma contDiffOn_outerCollarMap4D (Λ ε₀ : ℝ) :
    ContDiffOn ℝ ∞ (outerCollarMap4D Λ ε₀) {z : Euc4 | (1 / 2 : ℝ) < ‖(euc4ToEuc2Prod z).1‖} := by
  have hnorm : ContDiffOn ℝ ∞ (fun z : Euc4 => ‖(euc4ToEuc2Prod z).1‖)
      {z : Euc4 | (1 / 2 : ℝ) < ‖(euc4ToEuc2Prod z).1‖} := fun z hz =>
    ((contDiffAt_norm ℝ (norm_ne_zero_iff.mp
      (by
        change ‖(euc4ToEuc2Prod z).1‖ ≠ 0
        linarith [show (1 / 2 : ℝ) < ‖(euc4ToEuc2Prod z).1‖ from hz]))).comp z
      euc4FstCLM.contDiff.contDiffAt).contDiffWithinAt
  exact euc2ProdToEuc4CLM.contDiff.comp_contDiffOn
    ((((((contDiff_outerCollarProfile Λ ε₀).comp_contDiffOn hnorm).mul
      (hnorm.inv fun z hz => by linarith [show (1 / 2 : ℝ) < ‖(euc4ToEuc2Prod z).1‖ from hz])).smul
        euc4FstCLM.contDiff.contDiffOn)).prodMk
      euc4SndCLM.contDiff.contDiffOn)

lemma outerCollarMap4D_bijective_fderiv {Λ ε₀ : ℝ} (hΛ0 : 0 < Λ) (hΛ1 : Λ ≤ 1) (hε : 0 < ε₀)
    {z : Euc4} (hz : (1 / 2 : ℝ) < ‖(euc4ToEuc2Prod z).1‖) :
    Function.Bijective (fderiv ℝ (outerCollarMap4D Λ ε₀) z) := by
  suffices hinj : Function.Injective (fderiv ℝ (outerCollarMap4D Λ ε₀) z) from
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hrz_pos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith
  have hu_ne : (euc4ToEuc2Prod z).1 ≠ 0 := norm_ne_zero_iff.mp hrz_pos.ne'
  obtain ⟨dψ, hdψ, hdψ_ge⟩ := hasDerivAt_outerCollarProfile_ge hΛ0 hΛ1 hε ‖(euc4ToEuc2Prod z).1‖
  have hψ_pos : 0 < outerCollarProfile Λ ε₀ ‖(euc4ToEuc2Prod z).1‖ :=
    outerCollarProfile_pos hΛ0 hΛ1 hε hz.le
  -- Compute `HasFDerivAt` of `outerCollarMap4D Λ ε₀` at `z`:
  have hnorm_fd : HasFDerivAt (fun x : Euc4 => ‖(euc4ToEuc2Prod x).1‖) (innerSL ℝ (collarRadUnit z)) z := by
    have hsq_fd : HasFDerivAt (fun u : Euc2 => ‖u‖ ^ 2) ((2 : ℝ) • innerSL ℝ (euc4ToEuc2Prod z).1) (euc4ToEuc2Prod z).1 := by
      have h := (hasFDerivAt_id (euc4ToEuc2Prod z).1).inner ℝ (hasFDerivAt_id (euc4ToEuc2Prod z).1)
      simp only [id_eq] at h
      have hEqf : (fun u : Euc2 => ‖u‖ ^ 2) = fun u => inner ℝ u u := funext fun u => (real_inner_self_eq_norm_sq u).symm
      rw [hEqf]
      have hEqL : fderivInnerCLM ℝ ((euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).1) ∘SL
          ((ContinuousLinearMap.id ℝ Euc2).prod (ContinuousLinearMap.id ℝ Euc2)) =
          (2 : ℝ) • innerSL ℝ (euc4ToEuc2Prod z).1 := by
        ext w
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          ContinuousLinearMap.id_apply, fderivInnerCLM_apply, smul_apply,
          innerSL_apply_apply, smul_eq_mul]
        rw [real_inner_comm w (euc4ToEuc2Prod z).1]; ring
      rwa [hEqL] at h
    have hsqrt_fd : HasDerivAt Real.sqrt (1 / (2 * ‖(euc4ToEuc2Prod z).1‖)) (‖(euc4ToEuc2Prod z).1‖ ^ 2) := by
      have h := Real.hasDerivAt_sqrt (pow_ne_zero 2 hrz_pos.ne')
      rwa [Real.sqrt_sq hrz_pos.le] at h
    have h1 : HasFDerivAt (fun u : Euc2 => ‖u‖)
        (innerSL ℝ (‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1)) (euc4ToEuc2Prod z).1 := by
      have h := hsqrt_fd.comp_hasFDerivAt (euc4ToEuc2Prod z).1 hsq_fd
      have hEqf : Real.sqrt ∘ (fun u : Euc2 => ‖u‖ ^ 2) = fun u : Euc2 => ‖u‖ :=
        funext fun u => Real.sqrt_sq (norm_nonneg u)
      rw [hEqf] at h
      have hEqL : (1 / (2 * ‖(euc4ToEuc2Prod z).1‖)) • ((2 : ℝ) • innerSL ℝ (euc4ToEuc2Prod z).1) =
          innerSL ℝ (‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1) := by
        ext w
        simp only [smul_apply, innerSL_apply_apply, inner_smul_left, RCLike.conj_to_real, smul_eq_mul]
        field_simp [hrz_pos.ne']
      rwa [hEqL] at h
    have hcomp := h1.comp z euc4FstCLM.hasFDerivAt
    have hEqCLM : (innerSL ℝ (‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1)).comp euc4FstCLM =
        innerSL ℝ (collarRadUnit z) := by
      ext w
      change inner ℝ (‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1) (euc4ToEuc2Prod w).1 =
        inner ℝ (collarRadUnit z) w
      rw [real_inner_comm (euc4ToEuc2Prod w).1 _, real_inner_comm w _]
      exact (inner_collarRadUnit z w).symm
    rwa [hEqCLM] at hcomp
  let qFun : ℝ → ℝ := fun r => outerCollarProfile Λ ε₀ r * r⁻¹
  have hq_d : HasDerivAt qFun (dψ * ‖(euc4ToEuc2Prod z).1‖⁻¹ +
      outerCollarProfile Λ ε₀ ‖(euc4ToEuc2Prod z).1‖ * (-(‖(euc4ToEuc2Prod z).1‖ ^ 2)⁻¹))
      ‖(euc4ToEuc2Prod z).1‖ :=
    hdψ.mul (hasDerivAt_inv hrz_pos.ne')
  have hq_fd := hq_d.comp_hasFDerivAt z hnorm_fd
  have hfst_fd := hq_fd.smul euc4FstCLM.hasFDerivAt
  have htot_fd := euc2ProdToEuc4CLM.hasFDerivAt.comp z (hfst_fd.prodMk euc4SndCLM.hasFDerivAt)
  have htot_fd' : HasFDerivAt (outerCollarMap4D Λ ε₀) _ z := htot_fd
  rw [htot_fd'.fderiv]
  rw [injective_iff_map_eq_zero]
  intro w hLw
  -- Project `hLw` onto `euc4SndCLM`, `collarRadUnit z`, and tangential `wT`:
  have hLw1 : ((dψ * ‖(euc4ToEuc2Prod z).1‖⁻¹ +
      outerCollarProfile Λ ε₀ ‖(euc4ToEuc2Prod z).1‖ * (-(‖(euc4ToEuc2Prod z).1‖ ^ 2)⁻¹)) *
      inner ℝ (collarRadUnit z) w) • (euc4ToEuc2Prod z).1 +
      (outerCollarProfile Λ ε₀ ‖(euc4ToEuc2Prod z).1‖ * ‖(euc4ToEuc2Prod z).1‖⁻¹) • (euc4ToEuc2Prod w).1 = 0 := by
    have h1 := congrArg euc4FstCLM hLw
    rw [map_zero] at h1
    rw [add_comm]
    simpa [euc4FstCLM, euc2ProdToEuc4CLM, euc4ToEuc2Prod_euc2ProdToEuc4, qFun, smul_eq_mul,
      innerSL_apply_apply] using h1
  have hLw2 : (euc4ToEuc2Prod w).2 = 0 := by
    have h2 := congrArg euc4SndCLM hLw
    rw [map_zero] at h2
    simpa [euc4SndCLM, euc2ProdToEuc4CLM, euc4ToEuc2Prod_euc2ProdToEuc4] using h2
  let u₀ : Euc2 := ‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1
  have hu₀_norm : ‖u₀‖ = 1 := by
    dsimp [u₀]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hrz_pos, inv_mul_cancel₀ hrz_pos.ne']
  have hrad_zero : inner ℝ (collarRadUnit z) w = 0 := by
    have hin := congrArg (fun x => inner ℝ x u₀) hLw1
    rw [inner_add_left, inner_smul_left, inner_smul_left, inner_zero_left] at hin
    have hzu₀ : inner ℝ (euc4ToEuc2Prod z).1 u₀ = ‖(euc4ToEuc2Prod z).1‖ := by
      dsimp [u₀]; rw [inner_smul_right, real_inner_self_eq_norm_sq, sq]
      field_simp [hrz_pos.ne']
    have hwu₀ : inner ℝ (euc4ToEuc2Prod w).1 u₀ = inner ℝ (collarRadUnit z) w := by
      rw [real_inner_comm w (collarRadUnit z)]; exact (inner_collarRadUnit z w).symm
    rw [hzu₀, hwu₀] at hin
    simp only [RCLike.conj_to_real] at hin
    have hsimp : (dψ * ‖(euc4ToEuc2Prod z).1‖⁻¹ +
        outerCollarProfile Λ ε₀ ‖(euc4ToEuc2Prod z).1‖ * (-(‖(euc4ToEuc2Prod z).1‖ ^ 2)⁻¹)) *
        inner ℝ (collarRadUnit z) w * ‖(euc4ToEuc2Prod z).1‖ +
        outerCollarProfile Λ ε₀ ‖(euc4ToEuc2Prod z).1‖ * ‖(euc4ToEuc2Prod z).1‖⁻¹ *
        inner ℝ (collarRadUnit z) w = dψ * inner ℝ (collarRadUnit z) w := by
      field_simp [hrz_pos.ne']; ring
    rw [hsimp] at hin
    exact (mul_eq_zero.mp hin).resolve_left (by linarith)
  rw [hrad_zero, mul_zero, zero_smul, zero_add] at hLw1
  have hu_zero : (euc4ToEuc2Prod w).1 = 0 := by
    have hcoef : outerCollarProfile Λ ε₀ ‖(euc4ToEuc2Prod z).1‖ * ‖(euc4ToEuc2Prod z).1‖⁻¹ ≠ 0 :=
      mul_ne_zero hψ_pos.ne' (inv_ne_zero hrz_pos.ne')
    exact (smul_eq_zero.mp hLw1).resolve_left hcoef
  have hp : euc4ToEuc2Prod w = (0, 0) := Prod.ext hu_zero hLw2
  rw [← euc2ProdToEuc4_euc4ToEuc2Prod w, hp]
  exact map_zero euc2ProdToEuc4CLM

/-- **Universal 4D Smooth Seam-Gluing Theorem (Annular Inner Collar Form)**:
Glues ANY inner `C^∞` immersion `F_in` defined on an open set `Uin` containing the inner collar
`{r_in ≤ ‖u‖ ≤ 1 ∧ ‖v‖ ≤ ρ}` (`r_in ≤ 1 / 2` — handling BOTH full caps `r_in = 0` AND punctured
surface stage bases `r_in = 1 / 4`!) with an outer `C^∞` immersion `F_out` along the seam
`{‖u‖ = 1 ∧ ‖v‖ ≤ ρ}` into a single `C^∞` immersion `F_glue` with bijective `fderiv` on an open
set `W` containing EVERY `z ∈ Uin` with `‖u‖ ≤ 1 - δ` as well as `{r_in ≤ ‖u‖ ≤ 1 + ε₀ ∧ ‖v‖ ≤ ρ}`! -/
theorem glueSmooth4DAlongSeamWithInner
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {Uout Uin : Set Euc4} {Vseam : Set M} {F_out F_in : Euc4 → M} {r_in ε₀ ρ : ℝ}
    (hrin_le : r_in ≤ 1 / 2)
    (hε₀ : 0 < ε₀) (hε₀_le : ε₀ ≤ 1 / 2) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hUout_open : IsOpen Uout) (hUin_open : IsOpen Uin) (hVseam_open : IsOpen Vseam)
    (hOut_sub : {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + ε₀ ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ ρ} ⊆ Uout)
    (hIn_sub : {z : Euc4 | r_in ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ ρ} ⊆ Uin)
    (hFout_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_out Uout)
    (hFout_bij : ∀ z ∈ Uout, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_out z) ∘ F_out) z))
    (hFout_inj : Set.InjOn F_out {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + ε₀ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ})
    (hFin_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_in Uin)
    (hFin_bij : ∀ z ∈ Uin, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_in z) ∘ F_in) z))
    (hAgree : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ ρ →
      F_in z = F_out z)
    (hDisj : Disjoint
      (F_in '' {z : Euc4 | r_in ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 1 ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ ρ})
      (F_out '' {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + ε₀ ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ ρ}))
    (hSeam_in_V : F_out '' {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ = 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ} ⊆ Vseam) :
    ∃ (δ : ℝ) (W : Set Euc4) (F_glue : Euc4 → M),
      0 < δ ∧ δ ≤ 1 / 8 ∧ IsOpen W ∧
      (∀ z ∈ Uin, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - δ → z ∈ W) ∧
      {z : Euc4 | r_in ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + ε₀ ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ ρ} ⊆ W ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_glue W ∧
      (∀ z ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_glue z) ∘ F_glue) z)) ∧
      (∀ z ∈ W, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - δ → F_glue z = F_in z) ∧
      (∀ z ∈ W, 1 + ε₀ / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ → F_glue z = F_out z) ∧
      (∀ z, 1 - δ ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 1 →
        ‖(euc4ToEuc2Prod z).2‖ ≤ ρ → F_glue z ∈ Vseam) ∧
      (∀ z, 1 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + ε₀ →
        ‖(euc4ToEuc2Prod z).2‖ ≤ ρ →
        F_glue z ∈ F_out '' {w : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod w).1‖ ∧
          ‖(euc4ToEuc2Prod w).1‖ ≤ 1 + ε₀ ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ ρ}) ∧
      Set.InjOn F_glue {z : Euc4 | 1 - δ ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
        ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + ε₀ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ} := by
  classical
  let K_seam : Set Euc4 := {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ = 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ}
  let K_out : Set Euc4 := {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
    ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + ε₀ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ}
  have hKout_cpt : IsCompact K_out := by
    have hcl : IsClosed K_out :=
      (isClosed_le continuous_const (continuous_norm.comp euc4FstCLM.continuous)).inter
        ((isClosed_le (continuous_norm.comp euc4FstCLM.continuous) continuous_const).inter
          (isClosed_le (continuous_norm.comp euc4SndCLM.continuous) continuous_const))
    have hbd : Bornology.IsBounded K_out :=
      (Metric.isBounded_closedBall (x := (0 : Euc4)) (r := 2 + ε₀ + ρ)).subset fun z hz => by
        rw [mem_closedBall_zero_iff]
        have hsq : ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
            EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp [euc4ToEuc2Prod, mkEuc2_apply_0, mkEuc2_apply_1, Real.norm_eq_abs, sq_abs]; ring
        nlinarith [norm_nonneg z, norm_nonneg (euc4ToEuc2Prod z).1, norm_nonneg (euc4ToEuc2Prod z).2, hz.2.1, hz.2.2]
    exact Metric.isCompact_of_isClosed_isBounded hcl hbd
  -- Promote `F_out` to a `C^∞` diffeomorphism on an open neighborhood `W_out ⊇ K_out`:
  obtain ⟨W_out, inv_out, hWout_open, hKout_Wout, hWout_Uout, hFout_inj_W, hFWout_open,
    hinv_cd, hinv_left, hinv_right⟩ :=
    exists_open_diffeo_of_compact_injOn hUout_open hKout_cpt hOut_sub hFout_cd hFout_bij hFout_inj
  -- Open transition domain `U_T ⊆ Uin` where `F_in z ∈ F_out '' (W_out ∩ F_out ⁻¹' Vseam)`:
  let W_seam : Set Euc4 := W_out ∩ F_out ⁻¹' Vseam
  have hWseam_open : IsOpen W_seam :=
    (hFout_cd.continuousOn.mono hWout_Uout).isOpen_inter_preimage hWout_open hVseam_open
  have hKseam_Wseam : K_seam ⊆ W_seam := fun z hz =>
    ⟨hKout_Wout ⟨hz.1.ge, by linarith [hz.1, hε₀], hz.2⟩, hSeam_in_V ⟨z, hz, rfl⟩⟩
  have hFWseam_open : IsOpen (F_out '' W_seam) :=
    isOpen_image_of_contMDiffOn_bijective_fderiv hUout_open hFout_cd hFout_bij hWseam_open
      (Set.inter_subset_left.trans hWout_Uout)
  let U_T : Set Euc4 := (Uin ∩ W_seam) ∩ F_in ⁻¹' (F_out '' W_seam)
  have hUT_open : IsOpen U_T :=
    (hFin_cd.continuousOn.mono Set.inter_subset_left).isOpen_inter_preimage
      (hUin_open.inter hWseam_open) hFWseam_open
  have hKseam_UT : K_seam ⊆ U_T := fun z hz =>
    ⟨⟨hIn_sub ⟨by linarith [hz.1, hrin_le], hz.1.le, hz.2⟩, hKseam_Wseam hz⟩,
      by rw [mem_preimage, hAgree z hz.1 hz.2]; exact ⟨z, hKseam_Wseam hz, rfl⟩⟩
  let T : Euc4 → Euc4 := inv_out ∘ F_in
  have hT_cd : ContDiffOn ℝ ∞ T U_T := by
    refine contMDiffOn_iff_contDiffOn.mp ?_
    exact hinv_cd.comp (hFin_cd.mono (Set.inter_subset_left.trans Set.inter_subset_left))
      (fun z hz => Set.image_mono Set.inter_subset_left hz.2)
  have hT_id : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ ρ → T z = z := fun z h1 h2 => by
    change inv_out (F_in z) = z
    rw [hAgree z h1 h2]
    exact hinv_left z (hKout_Wout ⟨h1.ge, by linarith, h2⟩)
  -- Check positive outward radial derivative of `T` on `K_seam`:
  have hT_rad_pos : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ ρ →
      0 < inner ℝ (fderiv ℝ T z (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0)))
        (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0)) := by
    intro z h1 h2
    have hzK : z ∈ K_seam := ⟨h1, h2⟩
    have hzUT : z ∈ U_T := hKseam_UT hzK
    have her_eq : collarRadUnit z = euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0) := by
      simp [collarRadUnit, h1]
    have her_norm : ‖collarRadUnit z‖ = 1 := norm_collarRadUnit (norm_ne_zero_iff.mp (by rw [h1]; norm_num))
    -- First show `fderiv ℝ T z` is bijective (hence radial component `≠ 0`):
    have hT_bij : Function.Bijective (fderiv ℝ T z) := by
      let e := chartAt Euc4 (F_in z)
      have hFin_src : F_in z ∈ e.source := mem_chart_source Euc4 (F_in z)
      have hinv_e_cd : ContDiffAt ℝ ∞ (inv_out ∘ e.symm) (e (F_in z)) := by
        have hinv_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv_out (e.symm (e (F_in z))) := by
          rw [e.left_inv hFin_src]
          exact hinv_cd.contMDiffAt (hFWout_open.mem_nhds (Set.image_mono Set.inter_subset_left hzUT.2))
        have hmd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (inv_out ∘ e.symm) (e (F_in z)) :=
          hinv_at.comp (e (F_in z))
            ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
              (e.open_target.mem_nhds (e.map_source hFin_src)))
        exact contMDiffAt_iff_contDiffAt.mp hmd
      have hFin_e_cd : ContDiffAt ℝ ∞ (e ∘ F_in) z := by
        have hmd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (e ∘ F_in) z :=
          ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            (e.open_source.mem_nhds hFin_src)).comp z (hFin_cd.contMDiffAt (hUin_open.mem_nhds hzUT.1.1))
        exact contMDiffAt_iff_contDiffAt.mp hmd
      have hT_ev : T =ᶠ[𝓝 z] (inv_out ∘ e.symm) ∘ (e ∘ F_in) := by
        filter_upwards [(hFin_cd.continuousOn.continuousAt (hUin_open.mem_nhds hzUT.1.1)).preimage_mem_nhds
          (e.open_source.mem_nhds hFin_src)] with w hw
        change inv_out (F_in w) = inv_out (e.symm (e (F_in w)))
        rw [e.left_inv hw]
      -- Also `F_out ∘ inv_out = id` near `F_in z = F_out z`, so `fderiv (inv_out ∘ e.symm)` is bijective!
      have hFout_e_cd : ContDiffAt ℝ ∞ (e ∘ F_out) z := by
        have hmd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (e ∘ F_out) z :=
          ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            (e.open_source.mem_nhds (by rwa [← hAgree z h1 h2]))).comp z
            (hFout_cd.contMDiffAt (hUout_open.mem_nhds (hOut_sub ⟨h1.ge, by linarith, h2⟩)))
        exact contMDiffAt_iff_contDiffAt.mp hmd
      have hcomp_id : (inv_out ∘ e.symm) ∘ (e ∘ F_out) =ᶠ[𝓝 z] id := by
        have hopen1 : IsOpen (W_out ∩ F_out ⁻¹' e.source) :=
          (hFout_cd.continuousOn.mono hWout_Uout).isOpen_inter_preimage hWout_open e.open_source
        have hz1 : z ∈ W_out ∩ F_out ⁻¹' e.source :=
          ⟨hKout_Wout ⟨h1.ge, by linarith, h2⟩, by rw [mem_preimage, ← hAgree z h1 h2]; exact hFin_src⟩
        filter_upwards [hopen1.mem_nhds hz1] with w hw
        change inv_out (e.symm (e (F_out w))) = w
        rw [e.left_inv hw.2, hinv_left w hw.1]
      have hfd_inv_bij : Function.Bijective (fderiv ℝ (inv_out ∘ e.symm) (e (F_in z))) := by
        have hinv_out_cd : ContDiffAt ℝ ∞ (inv_out ∘ e.symm) ((e ∘ F_out) z) := by
          change ContDiffAt ℝ ∞ (inv_out ∘ e.symm) (e (F_out z))
          rwa [← hAgree z h1 h2]
        have hfd_comp : (fderiv ℝ (inv_out ∘ e.symm) ((e ∘ F_out) z)).comp (fderiv ℝ (e ∘ F_out) z) =
            ContinuousLinearMap.id ℝ Euc4 := by
          rw [← fderiv_comp z (hinv_out_cd.differentiableAt (by simp))
            (hFout_e_cd.differentiableAt (by simp)), hcomp_id.fderiv_eq, fderiv_id]
        change (fderiv ℝ (inv_out ∘ e.symm) (e (F_out z))).comp (fderiv ℝ (e ∘ F_out) z) =
            ContinuousLinearMap.id ℝ Euc4 at hfd_comp
        rw [← hAgree z h1 h2] at hfd_comp
        have hsurj : Function.Surjective (fderiv ℝ (inv_out ∘ e.symm) (e (F_in z))) := fun y =>
          ⟨fderiv ℝ (e ∘ F_out) z y, by simpa using congrArg (fun L : Euc4 →L[ℝ] Euc4 => L y) hfd_comp⟩
        exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hsurj, hsurj⟩
      rw [hT_ev.fderiv_eq, fderiv_comp z (hinv_e_cd.differentiableAt (by simp))
        (hFin_e_cd.differentiableAt (by simp))]
      exact hfd_inv_bij.comp (hFin_bij z hzUT.1.1)
    let r_val : ℝ := inner ℝ (fderiv ℝ T z (collarRadUnit z)) (collarRadUnit z)
    rw [← her_eq]
    have hr_ne : r_val ≠ 0 := by
      intro hr0
      let v_rad : Euc4 := fderiv ℝ T z (collarRadUnit z)
      have hv_perp : inner ℝ v_rad (collarRadUnit z) = 0 := hr0
      have hfv : fderiv ℝ T z v_rad = v_rad :=
        fderiv_eq_id_on_tangent_of_eq_id_on_S1xD2 hUT_open hρ0 hKseam_UT hT_cd hT_id hzK hv_perp
      have hEq := hT_bij.1 (hfv.trans rfl)
      have hv_eq : v_rad = collarRadUnit z := hEq
      have h1_eq : (1 : ℝ) = 0 := by
        calc (1 : ℝ) = ‖collarRadUnit z‖ ^ 2 := by rw [her_norm]; ring
          _ = inner ℝ (collarRadUnit z) (collarRadUnit z) := (real_inner_self_eq_norm_sq _).symm
          _ = inner ℝ v_rad (collarRadUnit z) := by rw [hv_eq]
          _ = 0 := hr0
      exact one_ne_zero h1_eq
    by_contra hle
    have hr_neg : r_val < 0 := lt_of_le_of_ne (le_of_not_gt hle) hr_ne
    -- Along `z_t = z - t • collarRadUnit z` (`t > 0` small), `‖u(z_t)‖ = 1 - t < 1`, while
    -- `‖u(T z_t)‖ > 1` and `T z_t ∈ K_out` (for scaled `v` or exact `z_t`), contradicting `hDisj`!
    -- Wait: if `‖z.2‖ = ρ`, shift slightly inward in `v`: first reduce `‖z.2‖ < ρ` by density!
    have hlt_rad : ∀ z' : Euc4, ‖(euc4ToEuc2Prod z').1‖ = 1 → ‖(euc4ToEuc2Prod z').2‖ < ρ →
        0 ≤ inner ℝ (fderiv ℝ T z' (collarRadUnit z')) (collarRadUnit z') := by
      intro z' h1' h2'
      by_contra hneg'
      push Not at hneg'
      have hz'K : z' ∈ K_seam := ⟨h1', h2'.le⟩
      have hz'UT : z' ∈ U_T := hKseam_UT hz'K
      have hγ_d : HasDerivAt (fun t : ℝ => z' - t • collarRadUnit z') (-collarRadUnit z') 0 := by
        have h := (hasDerivAt_const (0 : ℝ) z').sub ((hasDerivAt_id (0 : ℝ)).smul_const (collarRadUnit z'))
        have h1 : (0 : Euc4) - (1 : ℝ) • collarRadUnit z' = -collarRadUnit z' := by simp
        exact h1 ▸ h
      have hT_at : HasFDerivAt T (fderiv ℝ T z') (z' - (0 : ℝ) • collarRadUnit z') := by
        rw [zero_smul, sub_zero]
        exact ((hT_cd.contDiffAt (hUT_open.mem_nhds hz'UT)).differentiableAt (by simp)).hasFDerivAt
      have hTγ_d : HasDerivAt (fun t : ℝ => T (z' - t • collarRadUnit z'))
          (-(fderiv ℝ T z' (collarRadUnit z'))) 0 := by
        have h := hT_at.comp_hasDerivAt 0 hγ_d
        exact (map_neg (fderiv ℝ T z') (collarRadUnit z')) ▸ h
      -- Compute derivative of `t ↦ ‖(euc4ToEuc2Prod (T (z' - t • er))).1‖ ^ 2` at `0`:
      let f_sq : ℝ → ℝ := fun t => ‖(euc4ToEuc2Prod (T (z' - t • collarRadUnit z'))).1‖ ^ 2
      have hf_sq_d : HasDerivAt f_sq (-2 * inner ℝ (fderiv ℝ T z' (collarRadUnit z')) (collarRadUnit z')) 0 := by
        have h1d := euc4FstCLM.hasFDerivAt.comp_hasDerivAt 0 hTγ_d
        have h2d := h1d.inner ℝ h1d
        have hEqf : (fun t => inner ℝ ((euc4FstCLM ∘ fun s => T (z' - s • collarRadUnit z')) t)
            ((euc4FstCLM ∘ fun s => T (z' - s • collarRadUnit z')) t)) = f_sq :=
          funext fun t => real_inner_self_eq_norm_sq _
        rw [hEqf] at h2d
        refine h2d.congr_deriv ?_
        have hTz' : T z' = z' := hT_id z' h1' h2'.le
        simp only [Function.comp_apply, zero_smul, sub_zero, hTz', ContinuousLinearMap.map_neg, euc4FstCLM,
          ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, inner_neg_left, inner_neg_right]
        have hin := inner_collarRadUnit z' (fderiv ℝ T z' (collarRadUnit z'))
        simp only [h1', inv_one, one_smul] at hin
        rw [real_inner_comm (euc4ToEuc2Prod ((fderiv ℝ T z') (collarRadUnit z'))).1 _, ← hin]; ring
      -- Hence for small `t > 0`, `f_sq t > f_sq 0 = 1`, `‖u(z' - t • er)‖ = 1 - t < 1`,
      -- `T (z' - t • er) ∈ K_out`, and `F_in (z' - t • er) = F_out (T (z' - t • er))`, contradicting `hDisj`!
      have hpos_d : 0 < -2 * inner ℝ (fderiv ℝ T z' (collarRadUnit z')) (collarRadUnit z') := by linarith
      have hslope_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 1 < f_sq t := by
        have htend := hf_sq_d.tendsto_slope_zero_right
        have hmem := htend.eventually (Ioi_mem_nhds hpos_d)
        filter_upwards [hmem, self_mem_nhdsWithin] with t ht ht0
        have hf0 : f_sq 0 = 1 := by simp [f_sq, hT_id z' h1' h2'.le, h1']
        have hgt : 0 < t⁻¹ * (f_sq t - 1) := by simpa [smul_eq_mul, hf0] using ht
        have hpos_diff : 0 < f_sq t - 1 := by
          have := mul_pos (show 0 < t from ht0) hgt
          rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt ht0), one_mul] at this
        linarith
      have hcont_Tγ : ContinuousAt (fun t : ℝ => T (z' - t • collarRadUnit z')) 0 :=
        hTγ_d.continuousAt
      have hmem_UT_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), z' - t • collarRadUnit z' ∈ U_T :=
        nhdsWithin_le_nhds (hγ_d.continuousAt.preimage_mem_nhds (by simpa using hUT_open.mem_nhds hz'UT))
      have hmem_v_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖(euc4ToEuc2Prod (T (z' - t • collarRadUnit z'))).2‖ < ρ := by
        have hv_c : ContinuousAt (fun t : ℝ => ‖(euc4ToEuc2Prod (T (z' - t • collarRadUnit z'))).2‖) 0 :=
          (continuous_norm.comp euc4SndCLM.continuous).continuousAt.comp hcont_Tγ
        exact nhdsWithin_le_nhds (hv_c.preimage_mem_nhds (t := Iio ρ) (by
          rw [zero_smul, sub_zero, hT_id z' h1' h2'.le]
          exact Iio_mem_nhds h2'))
      have hmem_u_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖(euc4ToEuc2Prod (T (z' - t • collarRadUnit z'))).1‖ < 1 + ε₀ := by
        have hu_c : ContinuousAt (fun t : ℝ => ‖(euc4ToEuc2Prod (T (z' - t • collarRadUnit z'))).1‖) 0 :=
          (continuous_norm.comp euc4FstCLM.continuous).continuousAt.comp hcont_Tγ
        exact nhdsWithin_le_nhds (hu_c.preimage_mem_nhds (t := Iio (1 + ε₀)) (by
          rw [zero_smul, sub_zero, hT_id z' h1' h2'.le, h1']
          exact Iio_mem_nhds (by linarith)))
      have ht_small : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 / 2 :=
        nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
      have hall_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ 1 < f_sq t ∧
          z' - t • collarRadUnit z' ∈ U_T ∧
          ‖(euc4ToEuc2Prod (T (z' - t • collarRadUnit z'))).2‖ < ρ ∧
          ‖(euc4ToEuc2Prod (T (z' - t • collarRadUnit z'))).1‖ < 1 + ε₀ ∧ t < 1 / 2 := by
        filter_upwards [self_mem_nhdsWithin, hslope_ev, hmem_UT_ev, hmem_v_ev, hmem_u_ev, ht_small] with
          t ht0 hgt1 htUT htv htu ht1
        exact ⟨ht0, hgt1, htUT, htv, htu, ht1⟩
      obtain ⟨t, ht0, hgt1, htUT, htv, htu, ht1⟩ := hall_ev.exists
      have hzt_u_eq : ‖(euc4ToEuc2Prod (z' - t • collarRadUnit z')).1‖ = 1 - t := by
        have hEq : (euc4ToEuc2Prod (z' - t • collarRadUnit z')).1 = (1 - t) • (euc4ToEuc2Prod z').1 := by
          have her' : collarRadUnit z' = euc2ProdToEuc4 ((euc4ToEuc2Prod z').1, 0) := by
            simp [collarRadUnit, h1']
          rw [her']
          ext i; fin_cases i <;>
            simp [euc4ToEuc2Prod, euc2ProdToEuc4, sub_mul]
        rw [hEq, norm_smul, Real.norm_eq_abs, h1', mul_one, abs_of_pos (by linarith [ht1])]
      have hzt_u : ‖(euc4ToEuc2Prod (z' - t • collarRadUnit z')).1‖ < 1 := by
        rw [hzt_u_eq]; linarith [show 0 < t from ht0]
      have hzt_u_ge : r_in ≤ ‖(euc4ToEuc2Prod (z' - t • collarRadUnit z')).1‖ := by
        rw [hzt_u_eq]; linarith [ht1, hrin_le]
      have hzt_v : ‖(euc4ToEuc2Prod (z' - t • collarRadUnit z')).2‖ ≤ ρ := by
        have hEq : (euc4ToEuc2Prod (z' - t • collarRadUnit z')).2 = (euc4ToEuc2Prod z').2 := by
          ext i; fin_cases i <;> simp [euc4ToEuc2Prod, collarRadUnit, euc2ProdToEuc4]
        rw [hEq]; exact h2'.le
      have hTzt_u_ge : 1 ≤ ‖(euc4ToEuc2Prod (T (z' - t • collarRadUnit z'))).1‖ := by
        nlinarith [hgt1, norm_nonneg (euc4ToEuc2Prod (T (z' - t • collarRadUnit z'))).1]
      have hFin_eq_Fout : F_in (z' - t • collarRadUnit z') = F_out (T (z' - t • collarRadUnit z')) :=
        (hinv_right _ (Set.image_mono Set.inter_subset_left htUT.2)).symm
      exact Set.disjoint_left.mp hDisj
        ⟨z' - t • collarRadUnit z', ⟨hzt_u_ge, hzt_u, hzt_v⟩, rfl⟩
        ⟨T (z' - t • collarRadUnit z'), ⟨hTzt_u_ge, htu.le, htv.le⟩, hFin_eq_Fout.symm⟩
    -- Pass to the limit `s ↗ 1` on `z_s = (z.1, s • z.2)` (`‖z_s.2‖ < ρ` for `s ∈ (0, 1)`):
    let z_s : ℝ → Euc4 := fun s => euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, s • (euc4ToEuc2Prod z).2)
    have hzs_tend : Tendsto z_s (𝓝[<] (1 : ℝ)) (𝓝 z) := by
      have hcont : Continuous z_s :=
        euc2ProdToEuc4CLM.continuous.comp (continuous_const.prodMk (continuous_id.smul continuous_const))
      have hz1 : z_s 1 = z := by dsimp [z_s]; rw [one_smul, euc2ProdToEuc4_euc4ToEuc2Prod]
      exact (hz1 ▸ hcont.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    have hrad_cont : ContinuousAt (fun x => inner ℝ (fderiv ℝ T x (collarRadUnit x)) (collarRadUnit x)) z := by
      have her_cont : ContinuousAt collarRadUnit z := by
        refine (euc2ProdToEuc4CLM.continuous.continuousAt).comp ?_
        have hnz : ‖(euc4ToEuc2Prod z).1‖ ≠ 0 := by rw [h1]; norm_num
        exact (((continuous_norm.comp euc4FstCLM.continuous).continuousAt.inv₀ hnz).smul
          euc4FstCLM.continuous.continuousAt).prodMk continuousAt_const
      have hfd_cont : ContinuousAt (fderiv ℝ T) z :=
        (hT_cd.continuousOn_fderiv_of_isOpen hUT_open (by simp)).continuousAt (hUT_open.mem_nhds hzUT)
      exact (hfd_cont.clm_apply her_cont).inner her_cont
    have hlim_nn : 0 ≤ r_val := by
      refine ge_of_tendsto (hrad_cont.tendsto.comp hzs_tend) ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)] with s hs1 hs0
      refine hlt_rad (z_s s) (by simp [z_s, euc4ToEuc2Prod_euc2ProdToEuc4, h1]) ?_
      have hs0' : 0 < s := hs0
      have hs1' : s < 1 := hs1
      simp only [z_s, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_of_pos hs0']
      nlinarith [norm_nonneg (euc4ToEuc2Prod z).2, h2, hρ0]
    linarith [hr_neg, hlim_nn]
  -- Invoke `exists_smooth_collar_blend_4d`!
  obtain ⟨δ, Λ, hδ_pos, hδ_le8, hΛ_pos, hΛ_le, hTb_in, hTb_out,
    ⟨V_b, hVb_open, hA_Vb, hVb_UT, hTb_cd, hTb_bij⟩, hTb_inj, hTb_maps, hTb_lt1⟩ :=
    exists_smooth_collar_blend_4d hUT_open hρ0 hρ1 hKseam_UT hT_cd hT_id hT_rad_pos
  have hΛ_le1 : Λ ≤ 1 := hΛ_le.trans (by norm_num)
  -- Construct the glued open domain `W` and glued map `F_glue`:
  let W_in : Set Euc4 := Uin ∩ {z | ‖(euc4ToEuc2Prod z).1‖ < 1 - 3 * δ / 4}
  let W_mid0 : Set Euc4 := V_b ∩ {z | 1 - δ < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 1}
  let W_mid : Set Euc4 := W_mid0 ∩ collarBlendMap Λ δ T ⁻¹' W_seam
  let W_out' : Set Euc4 := {z | 1 - δ / 4 < ‖(euc4ToEuc2Prod z).1‖ ∧
    outerCollarMap4D Λ ε₀ z ∈ W_out}
  have hWin_open : IsOpen W_in :=
    hUin_open.inter (isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const)
  have hWmid0_open : IsOpen W_mid0 :=
    hVb_open.inter ((isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)).inter
      (isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const))
  have hWmid_open : IsOpen W_mid :=
    (hTb_cd.continuousOn.mono Set.inter_subset_left).isOpen_inter_preimage hWmid0_open hWseam_open
  have hWout'_open : IsOpen W_out' := by
    have hsub : {z : Euc4 | 1 - δ / 4 < ‖(euc4ToEuc2Prod z).1‖} ⊆ {z : Euc4 | (1 / 2 : ℝ) < ‖(euc4ToEuc2Prod z).1‖} :=
      fun z hz => by
        change (1 / 2 : ℝ) < ‖(euc4ToEuc2Prod z).1‖
        linarith [hδ_le8, show 1 - δ / 4 < ‖(euc4ToEuc2Prod z).1‖ from hz]
    have hcont := (contDiffOn_outerCollarMap4D Λ ε₀).continuousOn.mono hsub
    exact hcont.isOpen_inter_preimage (isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)) hWout_open
  let W : Set Euc4 := W_in ∪ W_mid ∪ W_out'
  have hW_open : IsOpen W := (hWin_open.union hWmid_open).union hWout'_open
  -- Piecewise definition of `F_glue` agreeing on ALL overlaps!
  let F_glue : Euc4 → M := fun z =>
    if ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - 3 * δ / 4 then F_in z
    else if ‖(euc4ToEuc2Prod z).1‖ < 1 then F_out (collarBlendMap Λ δ T z)
    else F_out (outerCollarMap4D Λ ε₀ z)
  have hFglue_Win : ∀ z ∈ W_in, F_glue z = F_in z := fun z hz => by
    dsimp only [F_glue]; exact ite_eq_left hz.2.le
  have hFglue_Wmid : ∀ z ∈ W_mid, F_glue z = F_out (collarBlendMap Λ δ T z) := fun z hz => by
    dsimp only [F_glue]
    split_ifs with h1 h2
    · rw [hTb_in z (by linarith [hz.1.2.1]) h1]
      exact (hinv_right _ (Set.image_mono Set.inter_subset_left (hVb_UT hz.1.1).2)).symm
    · rfl
    · exact False.elim (h2 hz.1.2.2)
  have hFglue_Wout' : ∀ z ∈ W_out', F_glue z = F_out (outerCollarMap4D Λ ε₀ z) := fun z hz => by
    dsimp only [F_glue]
    have hnot1 : ¬ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - 3 * δ / 4 := by
      linarith [show 1 - δ / 4 < ‖(euc4ToEuc2Prod z).1‖ from hz.1, hδ_pos]
    rw [ite_eq_right hnot1]
    split_ifs with hlt
    · rw [hTb_out z (by linarith [show 1 - δ / 4 < ‖(euc4ToEuc2Prod z).1‖ from hz.1]) (by linarith [hlt, hδ_pos]),
        outerCollarMap4D_eq_collarLinMap hε₀ (by linarith [hlt, hε₀])]
    · rfl
  -- Cover `Uin ∩ {‖u‖ ≤ 1 - δ}` and `{r_in ≤ ‖u‖ ≤ 1 + ε₀ ∧ ‖v‖ ≤ ρ}` inside `W`:
  have hUin_W : ∀ z ∈ Uin, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - δ → z ∈ W := fun z hz hu =>
    Or.inl (Or.inl ⟨hz, show ‖(euc4ToEuc2Prod z).1‖ < 1 - 3 * δ / 4 by linarith⟩)
  have hdom_W : {z : Euc4 | r_in ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + ε₀ ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ ρ} ⊆ W := by
    intro z ⟨hrlo, hu, hv⟩
    by_cases h1 : ‖(euc4ToEuc2Prod z).1‖ < 1 - 3 * δ / 4
    · exact Or.inl (Or.inl ⟨hIn_sub ⟨hrlo, by linarith, hv⟩, h1⟩)
    · by_cases h2 : ‖(euc4ToEuc2Prod z).1‖ < 1
      · have hzA : 1 - δ ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ :=
          ⟨by linarith, h2.le, hv⟩
        exact Or.inl (Or.inr ⟨⟨hA_Vb hzA, by linarith, h2⟩, (hTb_maps z hzA).1.2⟩)
      · push Not at h2
        refine Or.inr ⟨by linarith, hKout_Wout ⟨?_, ?_, ?_⟩⟩
        · rw [norm_fst_outerCollarMap4D hΛ_pos hΛ_le1 hε₀ (by linarith)]
          exact (outerCollarProfile_bounds hΛ_pos hΛ_le1 hε₀ h2 hu).1
        · rw [norm_fst_outerCollarMap4D hΛ_pos hΛ_le1 hε₀ (by linarith)]
          exact (outerCollarProfile_bounds hΛ_pos hΛ_le1 hε₀ h2 hu).2
        · rw [snd_outerCollarMap4D]; exact hv
  -- Verify `ContMDiffOn ∞ F_glue W` and bijective `fderiv` on all three open patches:
  have hFglue_cd_bij : ∀ z ∈ W,
      ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_glue z ∧
      Function.Bijective (fderiv ℝ (chartAt Euc4 (F_glue z) ∘ F_glue) z) := by
    intro z hz
    rcases hz with (hz_in | hz_mid) | hz_out
    · have hev : F_glue =ᶠ[𝓝 z] F_in :=
        Filter.eventually_of_mem (hWin_open.mem_nhds hz_in) hFglue_Win
      have hcd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_glue z :=
        (hFin_cd.contMDiffAt (hUin_open.mem_nhds hz_in.1)).congr_of_eventuallyEq hev
      have hfd_eq : fderiv ℝ (chartAt Euc4 (F_glue z) ∘ F_glue) z =
          fderiv ℝ (chartAt Euc4 (F_in z) ∘ F_in) z := by
        rw [hFglue_Win z hz_in]
        exact (hev.fun_comp (chartAt Euc4 (F_in z))).fderiv_eq
      exact ⟨hcd, hfd_eq ▸ hFin_bij z hz_in.1⟩
    · have hev : F_glue =ᶠ[𝓝 z] F_out ∘ collarBlendMap Λ δ T :=
        Filter.eventually_of_mem (hWmid_open.mem_nhds hz_mid) hFglue_Wmid
      have hy_Wout : collarBlendMap Λ δ T z ∈ W_out := hz_mid.2.1
      have hy_Uout : collarBlendMap Λ δ T z ∈ Uout := hWout_Uout hy_Wout
      have hTb_at : ContDiffAt ℝ ∞ (collarBlendMap Λ δ T) z :=
        hTb_cd.contDiffAt (hVb_open.mem_nhds hz_mid.1.1)
      have hFout_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_out (collarBlendMap Λ δ T z) :=
        hFout_cd.contMDiffAt (hUout_open.mem_nhds hy_Uout)
      have hcomp_cd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (F_out ∘ collarBlendMap Λ δ T) z :=
        hFout_at.comp z (contMDiffAt_iff_contDiffAt.mpr hTb_at)
      have hcd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_glue z :=
        hcomp_cd.congr_of_eventuallyEq hev
      let e := chartAt Euc4 (F_out (collarBlendMap Λ δ T z))
      have heFout_cd : ContDiffAt ℝ ∞ (e ∘ F_out) (collarBlendMap Λ δ T z) := by
        have hmd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (e ∘ F_out) (collarBlendMap Λ δ T z) :=
          ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp _ hFout_at
        exact contMDiffAt_iff_contDiffAt.mp hmd
      have hfd_eq : fderiv ℝ (chartAt Euc4 (F_glue z) ∘ F_glue) z =
          (fderiv ℝ (e ∘ F_out) (collarBlendMap Λ δ T z)).comp (fderiv ℝ (collarBlendMap Λ δ T) z) := by
        rw [hFglue_Wmid z hz_mid]
        change fderiv ℝ (e ∘ F_glue) z = _
        rw [(hev.fun_comp e).fderiv_eq]
        exact fderiv_comp z (heFout_cd.differentiableAt (by simp)) (hTb_at.differentiableAt (by simp))
      exact ⟨hcd, hfd_eq ▸ (hFout_bij _ hy_Uout).comp (hTb_bij z hz_mid.1.1)⟩
    · have hev : F_glue =ᶠ[𝓝 z] F_out ∘ outerCollarMap4D Λ ε₀ :=
        Filter.eventually_of_mem (hWout'_open.mem_nhds hz_out) hFglue_Wout'
      have hz_gt : (1 / 2 : ℝ) < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz_out.1, hδ_le8]
      have hy_Uout : outerCollarMap4D Λ ε₀ z ∈ Uout := hWout_Uout hz_out.2
      have ho_at : ContDiffAt ℝ ∞ (outerCollarMap4D Λ ε₀) z :=
        (contDiffOn_outerCollarMap4D Λ ε₀).contDiffAt
          ((isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)).mem_nhds hz_gt)
      have hFout_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_out (outerCollarMap4D Λ ε₀ z) :=
        hFout_cd.contMDiffAt (hUout_open.mem_nhds hy_Uout)
      have hcomp_cd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (F_out ∘ outerCollarMap4D Λ ε₀) z :=
        hFout_at.comp z (contMDiffAt_iff_contDiffAt.mpr ho_at)
      have hcd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_glue z :=
        hcomp_cd.congr_of_eventuallyEq hev
      let e := chartAt Euc4 (F_out (outerCollarMap4D Λ ε₀ z))
      have heFout_cd : ContDiffAt ℝ ∞ (e ∘ F_out) (outerCollarMap4D Λ ε₀ z) := by
        have hmd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (e ∘ F_out) (outerCollarMap4D Λ ε₀ z) :=
          ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp _ hFout_at
        exact contMDiffAt_iff_contDiffAt.mp hmd
      have hfd_eq : fderiv ℝ (chartAt Euc4 (F_glue z) ∘ F_glue) z =
          (fderiv ℝ (e ∘ F_out) (outerCollarMap4D Λ ε₀ z)).comp (fderiv ℝ (outerCollarMap4D Λ ε₀) z) := by
        rw [hFglue_Wout' z hz_out]
        change fderiv ℝ (e ∘ F_glue) z = _
        rw [(hev.fun_comp e).fderiv_eq]
        exact fderiv_comp z (heFout_cd.differentiableAt (by simp)) (ho_at.differentiableAt (by simp))
      exact ⟨hcd, hfd_eq ▸ (hFout_bij _ hy_Uout).comp (outerCollarMap4D_bijective_fderiv hΛ_pos hΛ_le1 hε₀ hz_gt)⟩
  -- Factor `F_glue` through `F_out ∘ G` on the collar `{1 - δ ≤ ‖u‖ ≤ 1 + ε₀, ‖v‖ ≤ ρ}`:
  let G : Euc4 → Euc4 := fun z =>
    if ‖(euc4ToEuc2Prod z).1‖ < 1 then collarBlendMap Λ δ T z else outerCollarMap4D Λ ε₀ z
  have hFG_eq : ∀ z : Euc4, 1 - δ ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + ε₀ →
      ‖(euc4ToEuc2Prod z).2‖ ≤ ρ → G z ∈ W_out ∧ F_glue z = F_out (G z) := by
    intro z h1 h2 h3
    by_cases hlt : ‖(euc4ToEuc2Prod z).1‖ < 1
    · have hzA : 1 - δ ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ :=
        ⟨h1, hlt.le, h3⟩
      have hG : G z = collarBlendMap Λ δ T z := ite_eq_left hlt
      rw [hG]
      refine ⟨(hTb_maps z hzA).1.2.1, ?_⟩
      dsimp only [F_glue]
      split_ifs with hle
      · rw [hTb_in z (by linarith) hle]
        exact (hinv_right _ (Set.image_mono Set.inter_subset_left (hVb_UT (hA_Vb hzA)).2)).symm
      · rfl
    · push Not at hlt
      have hG : G z = outerCollarMap4D Λ ε₀ z := ite_eq_right (not_lt.mpr hlt)
      rw [hG]
      have ho_Kout : outerCollarMap4D Λ ε₀ z ∈ K_out := by
        refine ⟨?_, ?_, ?_⟩
        · rw [norm_fst_outerCollarMap4D hΛ_pos hΛ_le1 hε₀ (by linarith)]
          exact (outerCollarProfile_bounds hΛ_pos hΛ_le1 hε₀ hlt h2).1
        · rw [norm_fst_outerCollarMap4D hΛ_pos hΛ_le1 hε₀ (by linarith)]
          exact (outerCollarProfile_bounds hΛ_pos hΛ_le1 hε₀ hlt h2).2
        · rw [snd_outerCollarMap4D]; exact h3
      refine ⟨hKout_Wout ho_Kout, ?_⟩
      dsimp only [F_glue]
      rw [ite_eq_right (by linarith), ite_eq_right (not_lt.mpr hlt)]
  refine ⟨δ, W, F_glue, hδ_pos, hδ_le8, hW_open, hUin_W, hdom_W,
    fun z hz => (hFglue_cd_bij z hz).1.contMDiffWithinAt,
    fun z hz => (hFglue_cd_bij z hz).2,
    fun z _ hz => by dsimp only [F_glue]; exact ite_eq_left (by linarith),
    fun z _ hz => by
      dsimp only [F_glue]
      rw [ite_eq_right (by linarith), ite_eq_right (by linarith), outerCollarMap4D_eq_id hε₀ hz],
    ?_, ?_, ?_⟩
  · -- `1 - δ ≤ ‖u‖ ≤ 1, ‖v‖ ≤ ρ → F_glue z ∈ Vseam`
    intro z h1 h2 h3
    by_cases hlt : ‖(euc4ToEuc2Prod z).1‖ < 1
    · have hzA : 1 - δ ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ :=
        ⟨h1, h2, h3⟩
      have hEq := (hFG_eq z h1 (by linarith) h3).2
      rw [hEq]
      dsimp only [G]
      rw [ite_eq_left hlt]
      exact (hTb_maps z hzA).1.2.2
    · have hu1 : ‖(euc4ToEuc2Prod z).1‖ = 1 := le_antisymm h2 (le_of_not_gt hlt)
      have hEq := (hFG_eq z h1 (by linarith) h3).2
      rw [hEq]
      dsimp only [G]
      rw [ite_eq_right hlt, outerCollarMap4D_eq_collarLinMap hε₀ (by linarith)]
      have hlin1 : collarLinMap Λ z = z := by
        simp [collarLinMap, hu1, euc2ProdToEuc4_euc4ToEuc2Prod]
      rw [hlin1]
      exact hSeam_in_V ⟨z, ⟨hu1, h3⟩, rfl⟩
  · -- `1 ≤ ‖u‖ ≤ 1 + ε₀, ‖v‖ ≤ ρ → F_glue z ∈ F_out '' K_out`
    intro z h1 h2 h3
    have hEq := (hFG_eq z (by linarith) h2 h3).2
    rw [hEq]
    dsimp only [G]
    rw [ite_eq_right (not_lt.mpr h1)]
    refine ⟨outerCollarMap4D Λ ε₀ z, ⟨?_, ?_, ?_⟩, rfl⟩
    · rw [norm_fst_outerCollarMap4D hΛ_pos hΛ_le1 hε₀ (by linarith)]
      exact (outerCollarProfile_bounds hΛ_pos hΛ_le1 hε₀ h1 h2).1
    · rw [norm_fst_outerCollarMap4D hΛ_pos hΛ_le1 hε₀ (by linarith)]
      exact (outerCollarProfile_bounds hΛ_pos hΛ_le1 hε₀ h1 h2).2
    · rw [snd_outerCollarMap4D]; exact h3
  · -- `Set.InjOn F_glue {1 - δ ≤ ‖u‖ ≤ 1 + ε₀ ∧ ‖v‖ ≤ ρ}`
    intro z₁ hz₁ z₂ hz₂ hEq
    have hG1 := hFG_eq z₁ hz₁.1 hz₁.2.1 hz₁.2.2
    have hG2 := hFG_eq z₂ hz₂.1 hz₂.2.1 hz₂.2.2
    have hGeq : G z₁ = G z₂ := hFout_inj_W hG1.1 hG2.1 (by rw [← hG1.2, ← hG2.2, hEq])
    dsimp only [G] at hGeq
    by_cases h1 : ‖(euc4ToEuc2Prod z₁).1‖ < 1 <;> by_cases h2 : ‖(euc4ToEuc2Prod z₂).1‖ < 1
    · rw [ite_eq_left h1, ite_eq_left h2] at hGeq
      exact hTb_inj ⟨hz₁.1, h1.le, hz₁.2.2⟩ ⟨hz₂.1, h2.le, hz₂.2.2⟩ hGeq
    · push Not at h2
      rw [ite_eq_left h1, ite_eq_right (not_lt.mpr h2)] at hGeq
      have hlt1 := hTb_lt1 z₁ ⟨hz₁.1, h1.le, hz₁.2.2⟩ h1
      have hge1 : 1 ≤ ‖(euc4ToEuc2Prod (outerCollarMap4D Λ ε₀ z₂)).1‖ := by
        rw [norm_fst_outerCollarMap4D hΛ_pos hΛ_le1 hε₀ (by linarith)]
        exact (outerCollarProfile_bounds hΛ_pos hΛ_le1 hε₀ h2 hz₂.2.1).1
      linarith [congrArg (fun w => ‖(euc4ToEuc2Prod w).1‖) hGeq]
    · push Not at h1
      rw [ite_eq_right (not_lt.mpr h1), ite_eq_left h2] at hGeq
      have hlt1 := hTb_lt1 z₂ ⟨hz₂.1, h2.le, hz₂.2.2⟩ h2
      have hge1 : 1 ≤ ‖(euc4ToEuc2Prod (outerCollarMap4D Λ ε₀ z₁)).1‖ := by
        rw [norm_fst_outerCollarMap4D hΛ_pos hΛ_le1 hε₀ (by linarith)]
        exact (outerCollarProfile_bounds hΛ_pos hΛ_le1 hε₀ h1 hz₁.2.1).1
      linarith [congrArg (fun w => ‖(euc4ToEuc2Prod w).1‖) hGeq]
    · push Not at h1 h2
      rw [ite_eq_right (not_lt.mpr h1), ite_eq_right (not_lt.mpr h2)] at hGeq
      exact outerCollarMap4D_injOn hΛ_pos hΛ_le1 hε₀
        (show (1 / 2 : ℝ) ≤ ‖(euc4ToEuc2Prod z₁).1‖ by linarith)
        (show (1 / 2 : ℝ) ≤ ‖(euc4ToEuc2Prod z₂).1‖ by linarith) hGeq

/-- Specialization of `glueSmooth4DAlongSeamWithInner` to a full disc inner cap (`r_in = 0`). -/
theorem glueSmooth4DAlongSeam
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {Uout Uin : Set Euc4} {Vseam : Set M} {F_out F_in : Euc4 → M} {ε₀ ρ : ℝ}
    (hε₀ : 0 < ε₀) (hε₀_le : ε₀ ≤ 1 / 2) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hUout_open : IsOpen Uout) (hUin_open : IsOpen Uin) (hVseam_open : IsOpen Vseam)
    (hOut_sub : {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + ε₀ ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ ρ} ⊆ Uout)
    (hIn_sub : {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ} ⊆ Uin)
    (hFout_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_out Uout)
    (hFout_bij : ∀ z ∈ Uout, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_out z) ∘ F_out) z))
    (hFout_inj : Set.InjOn F_out {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + ε₀ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ})
    (hFin_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_in Uin)
    (hFin_bij : ∀ z ∈ Uin, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_in z) ∘ F_in) z))
    (hAgree : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ ρ →
      F_in z = F_out z)
    (hDisj : Disjoint
      (F_in '' {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ})
      (F_out '' {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + ε₀ ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ ρ}))
    (hSeam_in_V : F_out '' {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ = 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ} ⊆ Vseam) :
    ∃ (δ : ℝ) (W : Set Euc4) (F_glue : Euc4 → M),
      0 < δ ∧ δ ≤ 1 / 8 ∧ IsOpen W ∧
      {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + ε₀ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ} ⊆ W ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_glue W ∧
      (∀ z ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_glue z) ∘ F_glue) z)) ∧
      (∀ z ∈ W, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - δ → F_glue z = F_in z) ∧
      (∀ z ∈ W, 1 + ε₀ / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ → F_glue z = F_out z) ∧
      (∀ z, 1 - δ ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 1 →
        ‖(euc4ToEuc2Prod z).2‖ ≤ ρ → F_glue z ∈ Vseam) ∧
      (∀ z, 1 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + ε₀ →
        ‖(euc4ToEuc2Prod z).2‖ ≤ ρ →
        F_glue z ∈ F_out '' {w : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod w).1‖ ∧
          ‖(euc4ToEuc2Prod w).1‖ ≤ 1 + ε₀ ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ ρ}) ∧
      Set.InjOn F_glue {z : Euc4 | 1 - δ ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
        ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + ε₀ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ} := by
  have hIn_sub' : {z : Euc4 | (0 : ℝ) ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ ρ} ⊆ Uin := fun z hz => hIn_sub ⟨hz.2.1, hz.2.2⟩
  have hDisj' : Disjoint
      (F_in '' {z : Euc4 | (0 : ℝ) ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 1 ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ ρ})
      (F_out '' {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + ε₀ ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ ρ}) :=
    hDisj.mono_left (Set.image_mono fun z hz =>
      show ‖(euc4ToEuc2Prod z).1‖ < 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ from ⟨hz.2.1, hz.2.2⟩)
  obtain ⟨δ, W, F_glue, h1, h2, h3, _, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
    glueSmooth4DAlongSeamWithInner (r_in := 0) (by norm_num) hε₀ hε₀_le hρ0 hρ1
      hUout_open hUin_open hVseam_open hOut_sub hIn_sub' hFout_cd hFout_bij hFout_inj
      hFin_cd hFin_bij hAgree hDisj' hSeam_in_V
  exact ⟨δ, W, F_glue, h1, h2, h3, fun z hz => h5 ⟨norm_nonneg _, hz.1, hz.2⟩,
    h6, h7, h8, h9, h10, h11, h12⟩

end Smooth4DSeamGluing

/-! ### 1.2 Thickened 4D Linking Annulus (`modelLinkingAnnulus4D`) & Elementary Smooth Finger-Push Diffeos -/

section LinkingAnnulusAndFingerPush

/-- **Thickened 4D BKKPR Fig. 17.2 Linking Annulus (`modelLinkingAnnulus4D α ρ`)**:
Explicit `C^∞` embedding of the 4D annulus `{z : Euc4 | 1/2 ≤ ‖u‖ ≤ 3/2 ∧ ‖v‖ ≤ 1}` into
`modelPuncturedTorus4D`, with `s := 2 * (‖u‖ - 1) ∈ [-1, 1]`, connecting:
- outer boundary `‖u‖ = 3/2` (`s = +1`) to `torusBasisAMap ∘ subDiscRotAttachingCoord (+α) ρ`,
- inner boundary `‖u‖ = 1/2` (`s = -1`) to `torusBasisAMap ∘ subDiscRotAttachingCoord (-α) ρ`
  (with orientation-reversing `(v₀, -v₁)`),
- interior `{1/2 < ‖u‖ < 3/2}` strictly into `modelPuncturedTorus4DInt`,
- meeting the inward radial collar of `basisB` transversely at the single point `u = -e₀, v = 0`! -/
def modelLinkingAnnulus4D (α ρ : ℝ) (z : Euc4) : Euc4 :=
  let u := (euc4ToEuc2Prod z).1
  let v := (euc4ToEuc2Prod z).2
  let r_u := ‖u‖
  let θ := r_u⁻¹ • u
  let s := 2 * (r_u - 1)
  let φ_ang := (1 / 8 : ℝ) * s * (Real.sin α + ρ * v 1)
  let ψ_ang := Real.pi * (1 - s) - (1 / 8 : ℝ) * ρ * v 0
  let rad := 1 - (1 / 4 : ℝ) * (1 - s ^ 2) * (1 + (1 / 2 : ℝ) * ρ * v 1)
  torusThickMap θ (rotAngle2D φ_ang torusAntiE0) (rad • rotAngle2D ψ_ang torusBaseE0)

private lemma linkAnn_rad_bounds {ρ s v1 : ℝ} (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32)
    (hs : s ∈ Set.Icc (-1 : ℝ) 1) (hv1 : |v1| ≤ 1) :
    5 / 8 ≤ 1 - (1 / 4 : ℝ) * (1 - s ^ 2) * (1 + (1 / 2 : ℝ) * ρ * v1) ∧
    1 - (1 / 4 : ℝ) * (1 - s ^ 2) * (1 + (1 / 2 : ℝ) * ρ * v1) ≤ 1 := by
  have hs_sq : 0 ≤ 1 - s ^ 2 ∧ 1 - s ^ 2 ≤ 1 := by
    have h1 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
    exact ⟨by linarith, by nlinarith [sq_nonneg s]⟩
  have hrv : |ρ * v1| ≤ 1 / 32 := by
    rw [abs_mul, abs_of_pos hρ0]
    nlinarith [abs_nonneg v1]
  have hfac : 1 / 2 ≤ 1 + (1 / 2 : ℝ) * ρ * v1 ∧ 1 + (1 / 2 : ℝ) * ρ * v1 ≤ 3 / 2 := by
    rcases abs_le.mp hrv with ⟨hlo, hhi⟩; constructor <;> linarith
  constructor <;> nlinarith [hs_sq.1, hs_sq.2, hfac.1, hfac.2]

private lemma linkAnn_rad_lt_one {ρ s v1 : ℝ} (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32)
    (hs : s ∈ Set.Ioo (-1 : ℝ) 1) (hv1 : |v1| ≤ 1) :
    1 - (1 / 4 : ℝ) * (1 - s ^ 2) * (1 + (1 / 2 : ℝ) * ρ * v1) < 1 := by
  have hs_pos : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  have hrv : |ρ * v1| ≤ 1 / 32 := by
    rw [abs_mul, abs_of_pos hρ0]; nlinarith [abs_nonneg v1]
  have hfac : 1 / 2 ≤ 1 + (1 / 2 : ℝ) * ρ * v1 := by linarith [(abs_le.mp hrv).1]
  nlinarith

lemma modelLinkingAnnulus4D_mem_torus {α ρ : ℝ} (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32)
    {z : Euc4} (hu1 : 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖) (hu2 : ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2)
    (hv : ‖(euc4ToEuc2Prod z).2‖ ≤ 1) :
    modelLinkingAnnulus4D α ρ z ∈ modelPuncturedTorus4D := by
  have hru_pos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith
  let s : ℝ := 2 * (‖(euc4ToEuc2Prod z).1‖ - 1)
  have hs : s ∈ Set.Icc (-1 : ℝ) 1 := ⟨by dsimp [s]; linarith, by dsimp [s]; linarith⟩
  have hv1 : |(euc4ToEuc2Prod z).2 1| ≤ 1 := by
    have := PiLp.norm_apply_le (euc4ToEuc2Prod z).2 (1 : Fin 2)
    simpa [Real.norm_eq_abs] using this.trans hv
  have hrad := linkAnn_rad_bounds hρ0 hρ hs hv1
  have hsin : |Real.sin α| ≤ 1 / 16 := Real.abs_sin_le_abs.trans hα
  have hφ_abs : |(1 / 8 : ℝ) * s * (Real.sin α + ρ * (euc4ToEuc2Prod z).2 1)| ≤ 1 / 8 := by
    have h1 : |Real.sin α + ρ * (euc4ToEuc2Prod z).2 1| ≤ 1 := by
      have hrv : |ρ * (euc4ToEuc2Prod z).2 1| ≤ 1 / 32 := by
        rw [abs_mul, abs_of_pos hρ0]; nlinarith [abs_nonneg ((euc4ToEuc2Prod z).2 1)]
      exact (abs_add_le _ _).trans (by linarith)
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
    have hs1 : |s| ≤ 1 := abs_le.mpr hs
    nlinarith [abs_nonneg s, abs_nonneg (Real.sin α + ρ * (euc4ToEuc2Prod z).2 1)]
  have hφ0 : (rotAngle2D ((1 / 8 : ℝ) * s * (Real.sin α + ρ * (euc4ToEuc2Prod z).2 1)) torusAntiE0) 0 ≤ -(1 / 2) := by
    rw [rotAngle2D_torusAntiE0]; simp only [Matrix.cons_val_zero]
    have hcos := Real.one_sub_sq_div_two_le_cos (x := (1 / 8 : ℝ) * s * (Real.sin α + ρ * (euc4ToEuc2Prod z).2 1))
    nlinarith [sq_abs ((1 / 8 : ℝ) * s * (Real.sin α + ρ * (euc4ToEuc2Prod z).2 1)),
      (abs_le.mp hφ_abs).1, (abs_le.mp hφ_abs).2]
  have hφ_dist : (1 : ℝ) ≤ ‖rotAngle2D ((1 / 8 : ℝ) * s * (Real.sin α + ρ * (euc4ToEuc2Prod z).2 1))
      torusAntiE0 - torusBaseE0‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, torusBaseE0, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, sub_zero, Real.norm_eq_abs, sq_abs]; nlinarith
  let θ : BoundaryS1 := ⟨‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hru_pos,
      inv_mul_cancel₀ hru_pos.ne']⟩
  let φ : BoundaryS1 := ⟨rotAngle2D ((1 / 8 : ℝ) * s * (Real.sin α + ρ * (euc4ToEuc2Prod z).2 1)) torusAntiE0,
    mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
  let rad : ℝ := 1 - (1 / 4 : ℝ) * (1 - s ^ 2) * (1 + (1 / 2 : ℝ) * ρ * (euc4ToEuc2Prod z).2 1)
  have hrad_pos : 0 < rad := by dsimp [rad]; linarith [hrad.1]
  have hrad_le1 : rad ≤ 1 := by dsimp [rad]; exact hrad.2
  let v_out : ClosedD2 := ⟨rad • rotAngle2D (Real.pi * (1 - s) - (1 / 8 : ℝ) * ρ * (euc4ToEuc2Prod z).2 0) torusBaseE0, by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hrad_pos,
      norm_rotAngle2D, norm_torusBaseE0, mul_one]; exact hrad_le1⟩
  exact ⟨((θ, φ), v_out), ⟨show (1 / 16 : ℝ) ≤ ‖(θ : Euc2) - torusBaseE0‖ ^ 2 +
    ‖(φ : Euc2) - torusBaseE0‖ ^ 2 by nlinarith [sq_nonneg ‖(θ : Euc2) - torusBaseE0‖], trivial⟩, rfl⟩

lemma modelLinkingAnnulus4D_mem_torusInt {α ρ : ℝ} (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32)
    {z : Euc4} (hu1 : 1 / 2 < ‖(euc4ToEuc2Prod z).1‖) (hu2 : ‖(euc4ToEuc2Prod z).1‖ < 3 / 2)
    (hv : ‖(euc4ToEuc2Prod z).2‖ ≤ 1) :
    modelLinkingAnnulus4D α ρ z ∈ modelPuncturedTorus4DInt := by
  have hru_pos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith
  let s : ℝ := 2 * (‖(euc4ToEuc2Prod z).1‖ - 1)
  have hs : s ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by dsimp [s]; linarith, by dsimp [s]; linarith⟩
  have hv1 : |(euc4ToEuc2Prod z).2 1| ≤ 1 := by
    have := PiLp.norm_apply_le (euc4ToEuc2Prod z).2 (1 : Fin 2)
    simpa [Real.norm_eq_abs] using this.trans hv
  have hrad := linkAnn_rad_bounds hρ0 hρ ⟨hs.1.le, hs.2.le⟩ hv1
  have hrad_lt := linkAnn_rad_lt_one hρ0 hρ hs hv1
  have hsin : |Real.sin α| ≤ 1 / 16 := Real.abs_sin_le_abs.trans hα
  have hφ_abs : |(1 / 8 : ℝ) * s * (Real.sin α + ρ * (euc4ToEuc2Prod z).2 1)| ≤ 1 / 8 := by
    have h1 : |Real.sin α + ρ * (euc4ToEuc2Prod z).2 1| ≤ 1 := by
      have hrv : |ρ * (euc4ToEuc2Prod z).2 1| ≤ 1 / 32 := by
        rw [abs_mul, abs_of_pos hρ0]; nlinarith [abs_nonneg ((euc4ToEuc2Prod z).2 1)]
      exact (abs_add_le _ _).trans (by linarith)
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
    have hs1 : |s| ≤ 1 := abs_le.mpr ⟨hs.1.le, hs.2.le⟩
    nlinarith [abs_nonneg s, abs_nonneg (Real.sin α + ρ * (euc4ToEuc2Prod z).2 1)]
  have hφ0 : (rotAngle2D ((1 / 8 : ℝ) * s * (Real.sin α + ρ * (euc4ToEuc2Prod z).2 1)) torusAntiE0) 0 ≤ -(1 / 2) := by
    rw [rotAngle2D_torusAntiE0]; simp only [Matrix.cons_val_zero]
    have hcos := Real.one_sub_sq_div_two_le_cos (x := (1 / 8 : ℝ) * s * (Real.sin α + ρ * (euc4ToEuc2Prod z).2 1))
    nlinarith [sq_abs ((1 / 8 : ℝ) * s * (Real.sin α + ρ * (euc4ToEuc2Prod z).2 1)),
      (abs_le.mp hφ_abs).1, (abs_le.mp hφ_abs).2]
  have hφ_dist : (1 : ℝ) ≤ ‖rotAngle2D ((1 / 8 : ℝ) * s * (Real.sin α + ρ * (euc4ToEuc2Prod z).2 1))
      torusAntiE0 - torusBaseE0‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, torusBaseE0, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, sub_zero, Real.norm_eq_abs, sq_abs]; nlinarith
  let θ : BoundaryS1 := ⟨‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hru_pos,
      inv_mul_cancel₀ hru_pos.ne']⟩
  let φ : BoundaryS1 := ⟨rotAngle2D ((1 / 8 : ℝ) * s * (Real.sin α + ρ * (euc4ToEuc2Prod z).2 1)) torusAntiE0,
    mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
  let rad : ℝ := 1 - (1 / 4 : ℝ) * (1 - s ^ 2) * (1 + (1 / 2 : ℝ) * ρ * (euc4ToEuc2Prod z).2 1)
  have hrad_pos : 0 < rad := by dsimp [rad]; linarith [hrad.1]
  have hrad_le1 : rad ≤ 1 := by dsimp [rad]; exact hrad.2
  have hrad_norm : ‖rad • rotAngle2D (Real.pi * (1 - s) - (1 / 8 : ℝ) * ρ * (euc4ToEuc2Prod z).2 0) torusBaseE0‖ = rad := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrad_pos, norm_rotAngle2D, norm_torusBaseE0, mul_one]
  let v_out : ClosedD2 := ⟨rad • rotAngle2D (Real.pi * (1 - s) - (1 / 8 : ℝ) * ρ * (euc4ToEuc2Prod z).2 0) torusBaseE0,
    mem_closedBall_zero_iff.mpr (by rw [hrad_norm]; exact hrad_le1)⟩
  refine ⟨((θ, φ), v_out), ⟨show (1 / 16 : ℝ) < ‖(θ : Euc2) - torusBaseE0‖ ^ 2 +
    ‖(φ : Euc2) - torusBaseE0‖ ^ 2 by nlinarith [sq_nonneg ‖(θ : Euc2) - torusBaseE0‖], ?_⟩, rfl⟩
  change (v_out : Euc2) ∈ OpenD2
  rw [OpenD2, Metric.mem_ball, dist_zero_right, hrad_norm]; exact hrad_lt

lemma modelLinkingAnnulus4D_pos_end {α ρ : ℝ} (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32)
    (p : attachingRegion) :
    modelLinkingAnnulus4D α ρ (euc2ProdToEuc4 ((3 / 2 : ℝ) • p.1.1.1, p.1.2.1)) =
      torusBasisAMap (subDiscRotAttachingCoord hα hρ0 hρ p) := by
  have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  have hnorm : ‖((3 / 2 : ℝ) • (p.1.1 : Euc2))‖ = 3 / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2), hp1, mul_one]
  unfold modelLinkingAnnulus4D torusBasisAMap subDiscRotAttachingCoord
  simp only [euc4ToEuc2Prod_euc2ProdToEuc4, hnorm]
  have hs1 : (2 : ℝ) * (3 / 2 - 1) = 1 := by norm_num
  have hθ : ((3 / 2 : ℝ)⁻¹ • ((3 / 2 : ℝ) • (p.1.1 : Euc2))) = p.1.1.1 := by
    rw [smul_smul]; norm_num
  rw [hs1, hθ]
  congr 1
  · congr 1; simp [Matrix.cons_val_zero]
  · have hrad1 : (1 : ℝ) - (1 / 4 : ℝ) * (1 - 1 ^ 2) * (1 + (1 / 2 : ℝ) * ρ * (p.1.2 : Euc2) 1) = 1 := by ring
    rw [hrad1, one_smul]
    congr 1; simp [Matrix.cons_val_one]; ring

lemma modelLinkingAnnulus4D_neg_end {α ρ : ℝ} (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32)
    (p : attachingRegion) :
    let p_flip : attachingRegion :=
      ⟨(p.1.1, ⟨WithLp.toLp 2 ![(p.1.2 : Euc2) 0, -((p.1.2 : Euc2) 1)], by
        rw [mem_closedBall_zero_iff]
        have hsq : ‖(WithLp.toLp 2 ![(p.1.2 : Euc2) 0, -((p.1.2 : Euc2) 1)] : Euc2)‖ ^ 2 = ‖(p.1.2 : Euc2)‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
          simp [Real.norm_eq_abs, sq_abs]
        have h1 : ‖(p.1.2 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2.2
        nlinarith [norm_nonneg (WithLp.toLp 2 ![(p.1.2 : Euc2) 0, -((p.1.2 : Euc2) 1)] : Euc2), norm_nonneg (p.1.2 : Euc2)]⟩), p.2⟩
    modelLinkingAnnulus4D α ρ (euc2ProdToEuc4 ((1 / 2 : ℝ) • p.1.1.1, p.1.2.1)) =
      torusBasisAMap (subDiscRotAttachingCoord (by rwa [abs_neg] : |-α| ≤ 1 / 16) hρ0 hρ p_flip) := by
  intro p_flip
  have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  have hnorm : ‖((1 / 2 : ℝ) • (p.1.1 : Euc2))‖ = 1 / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), hp1, mul_one]
  unfold modelLinkingAnnulus4D torusBasisAMap subDiscRotAttachingCoord
  simp only [euc4ToEuc2Prod_euc2ProdToEuc4, hnorm]
  have hs1 : (2 : ℝ) * (1 / 2 - 1) = -1 := by norm_num
  have hθ : ((1 / 2 : ℝ)⁻¹ • ((1 / 2 : ℝ) • (p.1.1 : Euc2))) = p.1.1.1 := by
    rw [smul_smul]; norm_num
  rw [hs1, hθ]
  congr 1
  · congr 1; simp [p_flip, Matrix.cons_val_zero, Matrix.cons_val_one, Real.sin_neg]; ring
  · have hrad1 : (1 : ℝ) - (1 / 4 : ℝ) * (1 - (-1 : ℝ) ^ 2) * (1 + (1 / 2 : ℝ) * ρ * (p.1.2 : Euc2) 1) = 1 := by ring
    rw [hrad1, one_smul]
    have hrot : rotAngle2D (Real.pi * (1 - -1) - (1 / 8 : ℝ) * ρ * (p.1.2 : Euc2) 0) torusBaseE0 =
        rotAngle2D (-(1 / 8 : ℝ) * ρ * (p.1.2 : Euc2) 0) torusBaseE0 := by
      rw [show Real.pi * (1 - -1) - (1 / 8 : ℝ) * ρ * (p.1.2 : Euc2) 0 =
        (-(1 / 8 : ℝ) * ρ * (p.1.2 : Euc2) 0) + 2 * Real.pi by ring]
      rw [rotAngle2D_torusBaseE0, rotAngle2D_torusBaseE0]
      ext i; fin_cases i <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]
    rw [hrot]
    congr 1; simp [p_flip, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

private lemma contDiff_torusThickMap :
    ContDiff ℝ ∞ (fun p : Euc2 × Euc2 × Euc2 => torusThickMap p.1 p.2.1 p.2.2) := by
  have h1 : ContDiff ℝ ∞ (fun p : Euc2 × Euc2 × Euc2 => p.1) := contDiff_fst
  have h2 : ContDiff ℝ ∞ (fun p : Euc2 × Euc2 × Euc2 => p.2.1) := contDiff_fst.comp contDiff_snd
  have h3 : ContDiff ℝ ∞ (fun p : Euc2 × Euc2 × Euc2 => p.2.2) := contDiff_snd.comp contDiff_snd
  have hv0 : ContDiff ℝ ∞ (fun p : Euc2 × Euc2 × Euc2 => p.2.2 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp h3
  have hv1 : ContDiff ℝ ∞ (fun p : Euc2 × Euc2 × Euc2 => p.2.2 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp h3
  exact euc2ProdToEuc4CLM.contDiff.comp
    (((contDiff_const.add (contDiff_const.mul hv0)).smul h1).prodMk
      ((contDiff_const.add (contDiff_const.mul hv1)).smul h2))

private lemma contDiff_rotAngle2D_anti : ContDiff ℝ ∞ (fun t : ℝ => rotAngle2D t torusAntiE0) := by
  have hEq : (fun t : ℝ => rotAngle2D t torusAntiE0) = fun t => WithLp.toLp 2 ![-Real.cos t, -Real.sin t] :=
    funext rotAngle2D_torusAntiE0
  rw [hEq]
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => by
    fin_cases i
    · exact Real.contDiff_cos.neg
    · exact Real.contDiff_sin.neg)

private lemma contDiff_rotAngle2D_base : ContDiff ℝ ∞ (fun t : ℝ => rotAngle2D t torusBaseE0) := by
  have hEq : (fun t : ℝ => rotAngle2D t torusBaseE0) = fun t => WithLp.toLp 2 ![Real.cos t, Real.sin t] :=
    funext rotAngle2D_torusBaseE0
  rw [hEq]
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => by
    fin_cases i
    · exact Real.contDiff_cos
    · exact Real.contDiff_sin)

private lemma contDiffOn_modelLinkingAnnulus_aux {U : Set Euc4}
    {θ_f : Euc4 → Euc2} {s_f v0_f v1_f : Euc4 → ℝ} (α ρ : ℝ)
    (hθ : ContDiffOn ℝ ∞ θ_f U) (hs : ContDiffOn ℝ ∞ s_f U)
    (hv0 : ContDiffOn ℝ ∞ v0_f U) (hv1 : ContDiffOn ℝ ∞ v1_f U) :
    ContDiffOn ℝ ∞ (fun z => torusThickMap (θ_f z)
      (rotAngle2D ((1 / 8 : ℝ) * s_f z * (Real.sin α + ρ * v1_f z)) torusAntiE0)
      ((1 - (1 / 4 : ℝ) * (1 - s_f z ^ 2) * (1 + (1 / 2 : ℝ) * ρ * v1_f z)) •
        rotAngle2D (Real.pi * (1 - s_f z) - (1 / 8 : ℝ) * ρ * v0_f z) torusBaseE0)) U := by
  have hφ_arg : ContDiffOn ℝ ∞ (fun z => (1 / 8 : ℝ) * s_f z * (Real.sin α + ρ * v1_f z)) U :=
    (contDiffOn_const.mul hs).mul (contDiffOn_const.add (contDiffOn_const.mul hv1))
  have hψ_arg : ContDiffOn ℝ ∞ (fun z => Real.pi * (1 - s_f z) - (1 / 8 : ℝ) * ρ * v0_f z) U :=
    (contDiffOn_const.mul (contDiffOn_const.sub hs)).sub (contDiffOn_const.mul hv0)
  have hφ : ContDiffOn ℝ ∞ (fun z => rotAngle2D ((1 / 8 : ℝ) * s_f z * (Real.sin α + ρ * v1_f z)) torusAntiE0) U :=
    contDiff_rotAngle2D_anti.comp_contDiffOn hφ_arg
  have hψ : ContDiffOn ℝ ∞ (fun z => rotAngle2D (Real.pi * (1 - s_f z) - (1 / 8 : ℝ) * ρ * v0_f z) torusBaseE0) U :=
    contDiff_rotAngle2D_base.comp_contDiffOn hψ_arg
  have hrad : ContDiffOn ℝ ∞ (fun z => 1 - (1 / 4 : ℝ) * (1 - s_f z ^ 2) * (1 + (1 / 2 : ℝ) * ρ * v1_f z)) U :=
    contDiffOn_const.sub ((contDiffOn_const.mul (contDiffOn_const.sub (hs.pow 2))).mul
      (contDiffOn_const.add (contDiffOn_const.mul hv1)))
  exact contDiff_torusThickMap.comp_contDiffOn (hθ.prodMk (hφ.prodMk (hrad.smul hψ)))

lemma modelLinkingAnnulus4D_contDiffOn (α ρ : ℝ) :
    ContDiffOn ℝ ∞ (modelLinkingAnnulus4D α ρ) {z : Euc4 | (1 / 4 : ℝ) < ‖(euc4ToEuc2Prod z).1‖} := by
  let U : Set Euc4 := {z : Euc4 | (1 / 4 : ℝ) < ‖(euc4ToEuc2Prod z).1‖}
  have hnorm : ContDiffOn ℝ ∞ (fun z : Euc4 => ‖(euc4ToEuc2Prod z).1‖) U := fun z hz =>
    ((contDiffAt_norm ℝ (norm_ne_zero_iff.mp (by
      change ‖(euc4ToEuc2Prod z).1‖ ≠ 0
      linarith [show (1 / 4 : ℝ) < ‖(euc4ToEuc2Prod z).1‖ from hz]))).comp z
      euc4FstCLM.contDiff.contDiffAt).contDiffWithinAt
  have hθ : ContDiffOn ℝ ∞ (fun z : Euc4 => ‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1) U :=
    (hnorm.inv fun z hz => by linarith [show (1 / 4 : ℝ) < ‖(euc4ToEuc2Prod z).1‖ from hz]).smul
      euc4FstCLM.contDiff.contDiffOn
  have hs : ContDiffOn ℝ ∞ (fun z : Euc4 => 2 * (‖(euc4ToEuc2Prod z).1‖ - 1)) U :=
    contDiffOn_const.mul (hnorm.sub contDiffOn_const)
  have hv0 : ContDiffOn ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).2 0) U :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp euc4SndCLM.contDiff).contDiffOn
  have hv1 : ContDiffOn ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).2 1) U :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp euc4SndCLM.contDiff).contDiffOn
  exact contDiffOn_modelLinkingAnnulus_aux α ρ hθ hs hv0 hv1

private lemma torusThickInv_leftInverse_lt2 {θ φ v : Euc2}
    (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hv : ‖v‖ < 2) :
    torusThickInvTheta (torusThickMap θ φ v) = θ ∧
    torusThickInvPhi (torusThickMap θ φ v) = φ ∧
    torusThickInvV (torusThickMap θ φ v) = v := by
  have hv0 : |v 0| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans_lt hv
  have hv1 : |v 1| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans_lt hv
  have hc0 : 0 < 1 + (1 / 4 : ℝ) * v 0 := by linarith [(abs_lt.mp hv0).1]
  have hc1 : 0 < 1 + (1 / 4 : ℝ) * v 1 := by linarith [(abs_lt.mp hv1).1]
  have hn1 : ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).1‖ = 1 + (1 / 4 : ℝ) * v 0 := by
    simp only [torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
      abs_of_pos hc0, hθ, mul_one]
  have hn2 : ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).2‖ = 1 + (1 / 4 : ℝ) * v 1 := by
    simp only [torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
      abs_of_pos hc1, hφ, mul_one]
  refine ⟨?_, ?_, ?_⟩
  · unfold torusThickInvTheta; rw [hn1]
    simp only [torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul]
    rw [inv_mul_cancel₀ hc0.ne', one_smul]
  · unfold torusThickInvPhi; rw [hn2]
    simp only [torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul]
    rw [inv_mul_cancel₀ hc1.ne', one_smul]
  · unfold torusThickInvV; rw [hn1, hn2]
    ext i; fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one]

lemma modelLinkingAnnulus4D_injOn {α ρ : ℝ} (hα0 : 0 < α) (hα : α ≤ 1 / 16)
    (hρ0 : 0 < ρ) (hρ : ρ ≤ Real.sin α / 4) :
    Set.InjOn (modelLinkingAnnulus4D α ρ)
      {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1} := by
  have hpi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hsin_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith)
  have hsin_le : Real.sin α ≤ 1 / 16 := (Real.sin_le hα0.le).trans hα
  have hρ32 : ρ ≤ 1 / 32 := by linarith
  intro z₁ hz₁ z₂ hz₂ hEq
  have hr₁_pos : 0 < ‖(euc4ToEuc2Prod z₁).1‖ := by linarith [hz₁.1]
  have hr₂_pos : 0 < ‖(euc4ToEuc2Prod z₂).1‖ := by linarith [hz₂.1]
  let s₁ : ℝ := 2 * (‖(euc4ToEuc2Prod z₁).1‖ - 1)
  let s₂ : ℝ := 2 * (‖(euc4ToEuc2Prod z₂).1‖ - 1)
  have hs₁ : s₁ ∈ Set.Icc (-1 : ℝ) 1 := ⟨by dsimp [s₁]; linarith [hz₁.1], by dsimp [s₁]; linarith [hz₁.2.1]⟩
  have hs₂ : s₂ ∈ Set.Icc (-1 : ℝ) 1 := ⟨by dsimp [s₂]; linarith [hz₂.1], by dsimp [s₂]; linarith [hz₂.2.1]⟩
  have hv₁0 : |(euc4ToEuc2Prod z₁).2 0| ≤ 1 := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (euc4ToEuc2Prod z₁).2 (0 : Fin 2)).trans hz₁.2.2
  have hv₁1 : |(euc4ToEuc2Prod z₁).2 1| ≤ 1 := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (euc4ToEuc2Prod z₁).2 (1 : Fin 2)).trans hz₁.2.2
  have hv₂0 : |(euc4ToEuc2Prod z₂).2 0| ≤ 1 := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (euc4ToEuc2Prod z₂).2 (0 : Fin 2)).trans hz₂.2.2
  have hv₂1 : |(euc4ToEuc2Prod z₂).2 1| ≤ 1 := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (euc4ToEuc2Prod z₂).2 (1 : Fin 2)).trans hz₂.2.2
  have hrad₁ := linkAnn_rad_bounds hρ0 hρ32 hs₁ hv₁1
  have hrad₂ := linkAnn_rad_bounds hρ0 hρ32 hs₂ hv₂1
  have hθ₁_norm : ‖‖(euc4ToEuc2Prod z₁).1‖⁻¹ • (euc4ToEuc2Prod z₁).1‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr₁_pos, inv_mul_cancel₀ hr₁_pos.ne']
  have hθ₂_norm : ‖‖(euc4ToEuc2Prod z₂).1‖⁻¹ • (euc4ToEuc2Prod z₂).1‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr₂_pos, inv_mul_cancel₀ hr₂_pos.ne']
  have hinv₁ := torusThickInv_leftInverse
    (θ := ‖(euc4ToEuc2Prod z₁).1‖⁻¹ • (euc4ToEuc2Prod z₁).1)
    (φ := rotAngle2D ((1 / 8 : ℝ) * s₁ * (Real.sin α + ρ * (euc4ToEuc2Prod z₁).2 1)) torusAntiE0)
    (v := (1 - (1 / 4 : ℝ) * (1 - s₁ ^ 2) * (1 + (1 / 2 : ℝ) * ρ * (euc4ToEuc2Prod z₁).2 1)) •
      rotAngle2D (Real.pi * (1 - s₁) - (1 / 8 : ℝ) * ρ * (euc4ToEuc2Prod z₁).2 0) torusBaseE0)
    hθ₁_norm (by rw [norm_rotAngle2D, norm_torusAntiE0])
    (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [hrad₁.1]), norm_rotAngle2D,
        norm_torusBaseE0, mul_one]; exact hrad₁.2)
  have hinv₂ := torusThickInv_leftInverse
    (θ := ‖(euc4ToEuc2Prod z₂).1‖⁻¹ • (euc4ToEuc2Prod z₂).1)
    (φ := rotAngle2D ((1 / 8 : ℝ) * s₂ * (Real.sin α + ρ * (euc4ToEuc2Prod z₂).2 1)) torusAntiE0)
    (v := (1 - (1 / 4 : ℝ) * (1 - s₂ ^ 2) * (1 + (1 / 2 : ℝ) * ρ * (euc4ToEuc2Prod z₂).2 1)) •
      rotAngle2D (Real.pi * (1 - s₂) - (1 / 8 : ℝ) * ρ * (euc4ToEuc2Prod z₂).2 0) torusBaseE0)
    hθ₂_norm (by rw [norm_rotAngle2D, norm_torusAntiE0])
    (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [hrad₂.1]), norm_rotAngle2D,
        norm_torusBaseE0, mul_one]; exact hrad₂.2)
  have hθ_eq : ‖(euc4ToEuc2Prod z₁).1‖⁻¹ • (euc4ToEuc2Prod z₁).1 =
      ‖(euc4ToEuc2Prod z₂).1‖⁻¹ • (euc4ToEuc2Prod z₂).1 := by
    have h := congrArg torusThickInvTheta hEq
    change torusThickInvTheta (torusThickMap _ _ _) = torusThickInvTheta (torusThickMap _ _ _) at h
    rw [hinv₁.1, hinv₂.1] at h; exact h
  have hφ_eq : rotAngle2D ((1 / 8 : ℝ) * s₁ * (Real.sin α + ρ * (euc4ToEuc2Prod z₁).2 1)) torusAntiE0 =
      rotAngle2D ((1 / 8 : ℝ) * s₂ * (Real.sin α + ρ * (euc4ToEuc2Prod z₂).2 1)) torusAntiE0 := by
    have h := congrArg torusThickInvPhi hEq
    change torusThickInvPhi (torusThickMap _ _ _) = torusThickInvPhi (torusThickMap _ _ _) at h
    rw [hinv₁.2.1, hinv₂.2.1] at h; exact h
  have hv_eq : (1 - (1 / 4 : ℝ) * (1 - s₁ ^ 2) * (1 + (1 / 2 : ℝ) * ρ * (euc4ToEuc2Prod z₁).2 1)) •
        rotAngle2D (Real.pi * (1 - s₁) - (1 / 8 : ℝ) * ρ * (euc4ToEuc2Prod z₁).2 0) torusBaseE0 =
      (1 - (1 / 4 : ℝ) * (1 - s₂ ^ 2) * (1 + (1 / 2 : ℝ) * ρ * (euc4ToEuc2Prod z₂).2 1)) •
        rotAngle2D (Real.pi * (1 - s₂) - (1 / 8 : ℝ) * ρ * (euc4ToEuc2Prod z₂).2 0) torusBaseE0 := by
    have h := congrArg torusThickInvV hEq
    change torusThickInvV (torusThickMap _ _ _) = torusThickInvV (torusThickMap _ _ _) at h
    rw [hinv₁.2.2, hinv₂.2.2] at h; exact h
  have hφ_ang_eq : s₁ * (Real.sin α + ρ * (euc4ToEuc2Prod z₁).2 1) =
      s₂ * (Real.sin α + ρ * (euc4ToEuc2Prod z₂).2 1) := by
    have h1 := congrArg (fun w : Euc2 => w 1) hφ_eq
    rw [rotAngle2D_torusAntiE0, rotAngle2D_torusAntiE0] at h1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, neg_inj] at h1
    have hbd : ∀ (s v : ℝ), s ∈ Set.Icc (-1 : ℝ) 1 → |v| ≤ 1 →
        |(1 / 8 : ℝ) * s * (Real.sin α + ρ * v)| ≤ 1 / 8 := fun s v hs hv => by
      have ha : |Real.sin α + ρ * v| ≤ 1 := (abs_add_le _ _).trans (by
        rw [abs_of_pos hsin_pos, abs_mul, abs_of_pos hρ0]; nlinarith [abs_nonneg v])
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
      nlinarith [abs_le.mpr hs, abs_nonneg s, abs_nonneg (Real.sin α + ρ * v)]
    have hlt1 := abs_le.mp (hbd s₁ _ hs₁ hv₁1)
    have hlt2 := abs_le.mp (hbd s₂ _ hs₂ hv₂1)
    have heq := Real.injOn_sin
      (show (1 / 8 : ℝ) * s₁ * (Real.sin α + ρ * (euc4ToEuc2Prod z₁).2 1) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) by
        constructor <;> linarith only [hpi2, hlt1.1, hlt1.2])
      (show (1 / 8 : ℝ) * s₂ * (Real.sin α + ρ * (euc4ToEuc2Prod z₂).2 1) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) by
        constructor <;> linarith only [hpi2, hlt2.1, hlt2.2]) h1
    linarith only [heq]
  have hrad_eq : (1 - s₁ ^ 2) * (1 + (1 / 2 : ℝ) * ρ * (euc4ToEuc2Prod z₁).2 1) =
      (1 - s₂ ^ 2) * (1 + (1 / 2 : ℝ) * ρ * (euc4ToEuc2Prod z₂).2 1) := by
    have hn := congrArg norm hv_eq
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (by linarith only [hrad₁.1]), abs_of_pos (by linarith only [hrad₂.1]),
      norm_rotAngle2D, norm_rotAngle2D, norm_torusBaseE0, mul_one, mul_one] at hn
    linarith only [hn]
  let a₁ := Real.sin α + ρ * (euc4ToEuc2Prod z₁).2 1
  let a₂ := Real.sin α + ρ * (euc4ToEuc2Prod z₂).2 1
  let f₁ := 1 + (1 / 2 : ℝ) * ρ * (euc4ToEuc2Prod z₁).2 1
  let f₂ := 1 + (1 / 2 : ℝ) * ρ * (euc4ToEuc2Prod z₂).2 1
  have ha₁_pos : 0 < a₁ := by
    have : |ρ * (euc4ToEuc2Prod z₁).2 1| ≤ Real.sin α / 4 := by
      rw [abs_mul, abs_of_pos hρ0]; nlinarith only [hρ0, hρ, hv₁1, abs_nonneg ((euc4ToEuc2Prod z₁).2 1)]
    have hlo := (abs_le.mp this).1
    change 0 < Real.sin α + ρ * (euc4ToEuc2Prod z₁).2 1
    linarith only [hsin_pos, hlo]
  have ha₂_pos : 0 < a₂ := by
    have : |ρ * (euc4ToEuc2Prod z₂).2 1| ≤ Real.sin α / 4 := by
      rw [abs_mul, abs_of_pos hρ0]; nlinarith only [hρ0, hρ, hv₂1, abs_nonneg ((euc4ToEuc2Prod z₂).2 1)]
    have hlo := (abs_le.mp this).1
    change 0 < Real.sin α + ρ * (euc4ToEuc2Prod z₂).2 1
    linarith only [hsin_pos, hlo]
  have hf₁_pos : 0 < f₁ := by
    have : |ρ * (euc4ToEuc2Prod z₁).2 1| ≤ 1 / 32 := by
      rw [abs_mul, abs_of_pos hρ0]; nlinarith only [hρ32, hv₁1, abs_nonneg ((euc4ToEuc2Prod z₁).2 1)]
    have hlo := (abs_le.mp this).1
    change 0 < 1 + (1 / 2 : ℝ) * ρ * (euc4ToEuc2Prod z₁).2 1
    linarith only [hlo]
  have hf₂_pos : 0 < f₂ := by
    have : |ρ * (euc4ToEuc2Prod z₂).2 1| ≤ 1 / 32 := by
      rw [abs_mul, abs_of_pos hρ0]; nlinarith only [hρ32, hv₂1, abs_nonneg ((euc4ToEuc2Prod z₂).2 1)]
    have hlo := (abs_le.mp this).1
    change 0 < 1 + (1 / 2 : ℝ) * ρ * (euc4ToEuc2Prod z₂).2 1
    linarith only [hlo]
  have h1ms₁ : 0 ≤ 1 - s₁ ^ 2 := by nlinarith only [hs₁.1, hs₁.2]
  have h1ms₂ : 0 ≤ 1 - s₂ ^ 2 := by nlinarith only [hs₂.1, hs₂.2]
  have hsq_eq : s₁ ^ 2 * a₁ ^ 2 = s₂ ^ 2 * a₂ ^ 2 := by
    have := congrArg (· ^ 2) hφ_ang_eq; simpa [a₁, a₂, mul_pow] using this
  have hrad_eq' : (1 - s₁ ^ 2) * f₁ = (1 - s₂ ^ 2) * f₂ := hrad_eq
  have hv1_eq : (euc4ToEuc2Prod z₁).2 1 = (euc4ToEuc2Prod z₂).2 1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have ha_lt : a₁ < a₂ := by dsimp [a₁, a₂]; nlinarith only [hρ0, hlt]
      have hf_lt : f₁ < f₂ := by dsimp [f₁, f₂]; nlinarith only [hρ0, hlt]
      have ha_sq_lt : a₁ ^ 2 < a₂ ^ 2 := by nlinarith only [ha₁_pos, ha₂_pos, ha_lt]
      have hs2_le : s₂ ^ 2 ≤ s₁ ^ 2 := by nlinarith only [sq_nonneg s₁, sq_nonneg s₂, hsq_eq, ha_sq_lt]
      by_cases h1eq : 1 - s₁ ^ 2 = 0
      · have h2eq : 1 - s₂ ^ 2 = 0 := by
          have h0 : (1 - s₂ ^ 2) * f₂ = 0 := by rw [← hrad_eq', h1eq, zero_mul]
          exact (mul_eq_zero.mp h0).resolve_right hf₂_pos.ne'
        have hs1_sq : s₁ ^ 2 = 1 := by linarith only [h1eq]
        have hs2_sq : s₂ ^ 2 = 1 := by linarith only [h2eq]
        rw [hs1_sq, hs2_sq] at hsq_eq; linarith only [hsq_eq, ha_sq_lt]
      · have h1pos : 0 < 1 - s₁ ^ 2 := lt_of_le_of_ne h1ms₁ (Ne.symm h1eq)
        nlinarith only [h1pos, hs2_le, hf_lt, hf₂_pos, hrad_eq']
    · have ha_lt : a₂ < a₁ := by dsimp [a₁, a₂]; nlinarith only [hρ0, hgt]
      have hf_lt : f₂ < f₁ := by dsimp [f₁, f₂]; nlinarith only [hρ0, hgt]
      have ha_sq_lt : a₂ ^ 2 < a₁ ^ 2 := by nlinarith only [ha₁_pos, ha₂_pos, ha_lt]
      have hs1_le : s₁ ^ 2 ≤ s₂ ^ 2 := by nlinarith only [sq_nonneg s₁, sq_nonneg s₂, hsq_eq, ha_sq_lt]
      by_cases h2eq : 1 - s₂ ^ 2 = 0
      · have h1eq : 1 - s₁ ^ 2 = 0 := by
          have h0 : (1 - s₁ ^ 2) * f₁ = 0 := by rw [hrad_eq', h2eq, zero_mul]
          exact (mul_eq_zero.mp h0).resolve_right hf₁_pos.ne'
        have hs1_sq : s₁ ^ 2 = 1 := by linarith only [h1eq]
        have hs2_sq : s₂ ^ 2 = 1 := by linarith only [h2eq]
        rw [hs1_sq, hs2_sq] at hsq_eq; linarith only [hsq_eq, ha_sq_lt]
      · have h2pos : 0 < 1 - s₂ ^ 2 := lt_of_le_of_ne h1ms₂ (Ne.symm h2eq)
        nlinarith only [h2pos, hs1_le, hf_lt, hf₁_pos, hrad_eq']
  have hs_eq : s₁ = s₂ := by
    rw [hv1_eq] at hφ_ang_eq
    exact mul_right_cancel₀ ha₂_pos.ne' hφ_ang_eq
  have hru_eq : ‖(euc4ToEuc2Prod z₁).1‖ = ‖(euc4ToEuc2Prod z₂).1‖ := by dsimp only [s₁, s₂] at hs_eq; linarith only [hs_eq]
  have hu_eq : (euc4ToEuc2Prod z₁).1 = (euc4ToEuc2Prod z₂).1 := by
    rw [hru_eq] at hθ_eq
    exact smul_right_injective Euc2 (inv_ne_zero hr₂_pos.ne') hθ_eq
  rw [hs_eq, hv1_eq] at hv_eq
  have hrad_ne : (1 : ℝ) - (1 / 4 : ℝ) * (1 - s₂ ^ 2) * (1 + (1 / 2 : ℝ) * ρ * (euc4ToEuc2Prod z₂).2 1) ≠ 0 := by
    linarith only [hrad₂.1]
  have hψ_rot : rotAngle2D (Real.pi * (1 - s₂) - (1 / 8 : ℝ) * ρ * (euc4ToEuc2Prod z₁).2 0) torusBaseE0 =
      rotAngle2D (Real.pi * (1 - s₂) - (1 / 8 : ℝ) * ρ * (euc4ToEuc2Prod z₂).2 0) torusBaseE0 :=
    smul_right_injective Euc2 hrad_ne hv_eq
  have hdiff_rot : rotAngle2D (-(1 / 8 : ℝ) * ρ * ((euc4ToEuc2Prod z₁).2 0 - (euc4ToEuc2Prod z₂).2 0)) torusBaseE0 =
      torusBaseE0 := by
    have h1 := congrArg (rotAngle2D (-(Real.pi * (1 - s₂) - (1 / 8 : ℝ) * ρ * (euc4ToEuc2Prod z₂).2 0))) hψ_rot
    rw [← rotAngle2D_add, ← rotAngle2D_add] at h1
    rw [show -(Real.pi * (1 - s₂) - (1 / 8 : ℝ) * ρ * (euc4ToEuc2Prod z₂).2 0) +
      (Real.pi * (1 - s₂) - (1 / 8 : ℝ) * ρ * (euc4ToEuc2Prod z₂).2 0) = 0 by ring, rotAngle2D_zero] at h1
    rw [show -(Real.pi * (1 - s₂) - (1 / 8 : ℝ) * ρ * (euc4ToEuc2Prod z₂).2 0) +
      (Real.pi * (1 - s₂) - (1 / 8 : ℝ) * ρ * (euc4ToEuc2Prod z₁).2 0) =
      -(1 / 8 : ℝ) * ρ * ((euc4ToEuc2Prod z₁).2 0 - (euc4ToEuc2Prod z₂).2 0) by ring] at h1
    exact h1
  have hv0_eq : (euc4ToEuc2Prod z₁).2 0 = (euc4ToEuc2Prod z₂).2 0 := by
    have hsin0 : Real.sin (-(1 / 8 : ℝ) * ρ * ((euc4ToEuc2Prod z₁).2 0 - (euc4ToEuc2Prod z₂).2 0)) = Real.sin 0 := by
      have h := congrArg (fun w : Euc2 => w 1) hdiff_rot
      rw [rotAngle2D_torusBaseE0] at h
      simp only [torusBaseE0, WithLp.ofLp_toLp, Matrix.cons_val_one] at h
      rwa [Real.sin_zero]
    have habs : |-(1 / 8 : ℝ) * ρ * ((euc4ToEuc2Prod z₁).2 0 - (euc4ToEuc2Prod z₂).2 0)| ≤ 1 / 4 := by
      have hd : |(euc4ToEuc2Prod z₁).2 0 - (euc4ToEuc2Prod z₂).2 0| ≤ 2 :=
        (abs_sub _ _).trans (by linarith only [hv₁0, hv₂0])
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8), abs_of_pos hρ0]
      nlinarith only [hρ32, hd, abs_nonneg ((euc4ToEuc2Prod z₁).2 0 - (euc4ToEuc2Prod z₂).2 0)]
    have heq := Real.injOn_sin
      (show -(1 / 8 : ℝ) * ρ * ((euc4ToEuc2Prod z₁).2 0 - (euc4ToEuc2Prod z₂).2 0) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) by
        rcases abs_le.mp habs with ⟨a, b⟩; constructor <;> linarith only [hpi2, a, b])
      (show (0 : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) by constructor <;> linarith only [hpi2]) hsin0
    have hne : -(1 / 8 : ℝ) * ρ ≠ 0 := by linarith only [hρ0]
    have hsub0 : (euc4ToEuc2Prod z₁).2 0 - (euc4ToEuc2Prod z₂).2 0 = 0 := (mul_eq_zero.mp heq).resolve_left hne
    linarith only [hsub0]
  have hv_all : (euc4ToEuc2Prod z₁).2 = (euc4ToEuc2Prod z₂).2 := by
    ext i; fin_cases i; exact hv0_eq; exact hv1_eq
  rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂, Prod.ext hu_eq hv_all]

lemma modelLinkingAnnulus4D_bijective_fderiv {α ρ : ℝ} (hα0 : 0 < α) (hα : α ≤ 1 / 16)
    (hρ0 : 0 < ρ) (hρ : ρ ≤ Real.sin α / 4)
    {z : Euc4} (hu1 : 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖) (hu2 : ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2)
    (hv : ‖(euc4ToEuc2Prod z).2‖ ≤ 1) :
    Function.Bijective (fderiv ℝ (modelLinkingAnnulus4D α ρ) z) := by
  suffices hinj : Function.Injective (fderiv ℝ (modelLinkingAnnulus4D α ρ) z) from
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hsin_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith [Real.two_le_pi])
  have hsin_le : Real.sin α ≤ 1 / 16 := (Real.sin_le hα0.le).trans hα
  have hρ32 : ρ ≤ 1 / 32 := by linarith
  have hru_pos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith
  have hz_dom : z ∈ {x : Euc4 | (1 / 4 : ℝ) < ‖(euc4ToEuc2Prod x).1‖} := by
    change (1 / 4 : ℝ) < ‖(euc4ToEuc2Prod z).1‖; linarith
  have hU_open : IsOpen {x : Euc4 | (1 / 4 : ℝ) < ‖(euc4ToEuc2Prod x).1‖} :=
    isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)
  have hF_cd : ContDiffAt ℝ ∞ (modelLinkingAnnulus4D α ρ) z :=
    (modelLinkingAnnulus4D_contDiffOn α ρ).contDiffAt (hU_open.mem_nhds hz_dom)
  have hFz_open : modelLinkingAnnulus4D α ρ z ∈ torusThickOpenDom :=
    modelPuncturedTorus4D_subset_openDom
      (modelLinkingAnnulus4D_mem_torus (by rw [abs_of_pos hα0]; exact hα) hρ0 hρ32 hu1 hu2 hv)
  have hinv_cd := contDiffOn_torusThickInv
  have hinv1_cd : ContDiffOn ℝ ∞ torusThickInvTheta torusThickOpenDom := contDiff_fst.comp_contDiffOn hinv_cd
  have hinv2_cd : ContDiffOn ℝ ∞ torusThickInvPhi torusThickOpenDom := (contDiff_fst.comp contDiff_snd).comp_contDiffOn hinv_cd
  have hinv3_cd : ContDiffOn ℝ ∞ torusThickInvV torusThickOpenDom := (contDiff_snd.comp contDiff_snd).comp_contDiffOn hinv_cd
  -- Composing `modelLinkingAnnulus4D` with `torusThickInv{Theta,Phi,V}` recovers `(θ, φ, v_out)`!
  let θ_fn : Euc4 → Euc2 := fun x => ‖(euc4ToEuc2Prod x).1‖⁻¹ • (euc4ToEuc2Prod x).1
  let s_fn : Euc4 → ℝ := fun x => 2 * (‖(euc4ToEuc2Prod x).1‖ - 1)
  let φ_ang : Euc4 → ℝ := fun x => (1 / 8 : ℝ) * s_fn x * (Real.sin α + ρ * (euc4ToEuc2Prod x).2 1)
  let ψ_ang : Euc4 → ℝ := fun x => Real.pi * (1 - s_fn x) - (1 / 8 : ℝ) * ρ * (euc4ToEuc2Prod x).2 0
  let rad_fn : Euc4 → ℝ := fun x => 1 - (1 / 4 : ℝ) * (1 - s_fn x ^ 2) * (1 + (1 / 2 : ℝ) * ρ * (euc4ToEuc2Prod x).2 1)
  have hEv_inv : ∀ᶠ x in 𝓝 z,
      torusThickInvTheta (modelLinkingAnnulus4D α ρ x) = θ_fn x ∧
      torusThickInvPhi (modelLinkingAnnulus4D α ρ x) = rotAngle2D (φ_ang x) torusAntiE0 ∧
      torusThickInvV (modelLinkingAnnulus4D α ρ x) = rad_fn x • rotAngle2D (ψ_ang x) torusBaseE0 := by
    have hnear : ∀ᶠ x in 𝓝 z, (1 / 4 : ℝ) < ‖(euc4ToEuc2Prod x).1‖ ∧
        |rad_fn x| < 2 := by
      have hrad_c : ContinuousAt rad_fn z := by
        have hnc : ContinuousAt (fun x : Euc4 => ‖(euc4ToEuc2Prod x).1‖) z :=
          (continuous_norm.comp euc4FstCLM.continuous).continuousAt
        have hsc : ContinuousAt s_fn z := continuousAt_const.mul (hnc.sub continuousAt_const)
        have hv1c : ContinuousAt (fun x : Euc4 => (euc4ToEuc2Prod x).2 1) z :=
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp euc4SndCLM.continuous).continuousAt
        exact continuousAt_const.sub ((continuousAt_const.mul (continuousAt_const.sub (hsc.pow 2))).mul
          (continuousAt_const.add (continuousAt_const.mul hv1c)))
      have hradz : |rad_fn z| < 2 := by
        have hv1z : |(euc4ToEuc2Prod z).2 1| ≤ 1 := by
          simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (euc4ToEuc2Prod z).2 (1 : Fin 2)).trans hv
        have hsz : s_fn z ∈ Set.Icc (-1 : ℝ) 1 := ⟨by dsimp [s_fn]; linarith, by dsimp [s_fn]; linarith⟩
        have hb := linkAnn_rad_bounds hρ0 hρ32 hsz hv1z
        have hpos : 0 < rad_fn z := by dsimp [rad_fn]; linarith [hb.1]
        have hle1 : rad_fn z ≤ 1 := by dsimp [rad_fn]; exact hb.2
        rw [abs_of_pos hpos]; linarith
      exact Filter.inter_mem (hU_open.mem_nhds hz_dom) ((continuous_abs.continuousAt.comp hrad_c).preimage_mem_nhds
        (t := Iio 2) (Iio_mem_nhds hradz))
    filter_upwards [hnear] with x ⟨hx1, hx2⟩
    have hrx : 0 < ‖(euc4ToEuc2Prod x).1‖ := by linarith
    have hθx : ‖θ_fn x‖ = 1 := by
      dsimp [θ_fn]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hrx, inv_mul_cancel₀ hrx.ne']
    have hφx : ‖rotAngle2D (φ_ang x) torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
    have hvx : ‖rad_fn x • rotAngle2D (ψ_ang x) torusBaseE0‖ < 2 := by
      rw [norm_smul, Real.norm_eq_abs, norm_rotAngle2D, norm_torusBaseE0, mul_one]; exact hx2
    exact torusThickInv_leftInverse_lt2 hθx hφx hvx
  -- Now assume `fderiv (modelLinkingAnnulus4D α ρ) z w = 0`, prove `w = 0`!
  rw [injective_iff_map_eq_zero]
  intro w hLw
  have hθ_d0 : fderiv ℝ θ_fn z w = 0 := by
    have hev : θ_fn =ᶠ[𝓝 z] torusThickInvTheta ∘ modelLinkingAnnulus4D α ρ :=
      hEv_inv.mono fun x hx => hx.1.symm
    rw [hev.fderiv_eq, fderiv_comp z
      ((hinv1_cd.contDiffAt (isOpen_torusThickOpenDom.mem_nhds hFz_open)).differentiableAt (by simp))
      (hF_cd.differentiableAt (by simp)), ContinuousLinearMap.comp_apply, hLw, map_zero]
  have hφ_d0 : fderiv ℝ (fun x => rotAngle2D (φ_ang x) torusAntiE0) z w = 0 := by
    have hev : (fun x => rotAngle2D (φ_ang x) torusAntiE0) =ᶠ[𝓝 z] torusThickInvPhi ∘ modelLinkingAnnulus4D α ρ :=
      hEv_inv.mono fun x hx => hx.2.1.symm
    rw [hev.fderiv_eq, fderiv_comp z
      ((hinv2_cd.contDiffAt (isOpen_torusThickOpenDom.mem_nhds hFz_open)).differentiableAt (by simp))
      (hF_cd.differentiableAt (by simp)), ContinuousLinearMap.comp_apply, hLw, map_zero]
  have hv_d0 : fderiv ℝ (fun x => rad_fn x • rotAngle2D (ψ_ang x) torusBaseE0) z w = 0 := by
    have hev : (fun x => rad_fn x • rotAngle2D (ψ_ang x) torusBaseE0) =ᶠ[𝓝 z] torusThickInvV ∘ modelLinkingAnnulus4D α ρ :=
      hEv_inv.mono fun x hx => hx.2.2.symm
    rw [hev.fderiv_eq, fderiv_comp z
      ((hinv3_cd.contDiffAt (isOpen_torusThickOpenDom.mem_nhds hFz_open)).differentiableAt (by simp))
      (hF_cd.differentiableAt (by simp)), ContinuousLinearMap.comp_apply, hLw, map_zero]
  -- Compute directional derivatives via `HasFDerivAt`:
  have hnorm_fd : HasFDerivAt (fun x : Euc4 => ‖(euc4ToEuc2Prod x).1‖) (innerSL ℝ (collarRadUnit z)) z := by
    have hsq_fd : HasFDerivAt (fun u : Euc2 => ‖u‖ ^ 2) ((2 : ℝ) • innerSL ℝ (euc4ToEuc2Prod z).1) (euc4ToEuc2Prod z).1 := by
      have h := (hasFDerivAt_id (euc4ToEuc2Prod z).1).inner ℝ (hasFDerivAt_id (euc4ToEuc2Prod z).1)
      simp only [id_eq] at h
      have hEqf : (fun u : Euc2 => ‖u‖ ^ 2) = fun u => inner ℝ u u := funext fun u => (real_inner_self_eq_norm_sq u).symm
      rw [hEqf]
      have hEqL : fderivInnerCLM ℝ ((euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).1) ∘SL
          ((ContinuousLinearMap.id ℝ Euc2).prod (ContinuousLinearMap.id ℝ Euc2)) =
          (2 : ℝ) • innerSL ℝ (euc4ToEuc2Prod z).1 := by
        ext q
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          ContinuousLinearMap.id_apply, fderivInnerCLM_apply, smul_apply,
          innerSL_apply_apply, smul_eq_mul]
        rw [real_inner_comm q (euc4ToEuc2Prod z).1]; ring
      rwa [hEqL] at h
    have hsqrt_fd : HasDerivAt Real.sqrt (1 / (2 * ‖(euc4ToEuc2Prod z).1‖)) (‖(euc4ToEuc2Prod z).1‖ ^ 2) := by
      have h := Real.hasDerivAt_sqrt (pow_ne_zero 2 hru_pos.ne')
      rwa [Real.sqrt_sq hru_pos.le] at h
    have h1 : HasFDerivAt (fun u : Euc2 => ‖u‖)
        (innerSL ℝ (‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1)) (euc4ToEuc2Prod z).1 := by
      have h := hsqrt_fd.comp_hasFDerivAt (euc4ToEuc2Prod z).1 hsq_fd
      have hEqf : Real.sqrt ∘ (fun u : Euc2 => ‖u‖ ^ 2) = fun u : Euc2 => ‖u‖ :=
        funext fun u => Real.sqrt_sq (norm_nonneg u)
      rw [hEqf] at h
      have hEqL : (1 / (2 * ‖(euc4ToEuc2Prod z).1‖)) • ((2 : ℝ) • innerSL ℝ (euc4ToEuc2Prod z).1) =
          innerSL ℝ (‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1) := by
        ext q
        simp only [smul_apply, innerSL_apply_apply, inner_smul_left, RCLike.conj_to_real, smul_eq_mul]
        field_simp [hru_pos.ne']
      rwa [hEqL] at h
    have hcomp := h1.comp z euc4FstCLM.hasFDerivAt
    have hEqCLM : (innerSL ℝ (‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1)).comp euc4FstCLM =
        innerSL ℝ (collarRadUnit z) := by
      ext q
      change inner ℝ (‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1) (euc4ToEuc2Prod q).1 =
        inner ℝ (collarRadUnit z) q
      rw [real_inner_comm (euc4ToEuc2Prod q).1 _, real_inner_comm q _]
      exact (inner_collarRadUnit z q).symm
    rwa [hEqCLM] at hcomp
  let wr : ℝ := inner ℝ (collarRadUnit z) w
  let wv0 : ℝ := (euc4ToEuc2Prod w).2 0
  let wv1 : ℝ := (euc4ToEuc2Prod w).2 1
  have hs_fd : HasFDerivAt s_fn ((2 : ℝ) • innerSL ℝ (collarRadUnit z)) z := by
    have h := (hnorm_fd.sub_const 1).const_mul 2
    exact h
  have hv0_fd : HasFDerivAt (fun x : Euc4 => (euc4ToEuc2Prod x).2 0)
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp euc4SndCLM) z :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp euc4SndCLM).hasFDerivAt
  have hv1_fd : HasFDerivAt (fun x : Euc4 => (euc4ToEuc2Prod x).2 1)
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp euc4SndCLM) z :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp euc4SndCLM).hasFDerivAt
  -- 1. From `hφ_d0`, get `fderiv φ_ang z w = 0`:
  let a_val : ℝ := Real.sin α + ρ * (euc4ToEuc2Prod z).2 1
  let f_val : ℝ := 1 + (1 / 2 : ℝ) * ρ * (euc4ToEuc2Prod z).2 1
  have hv1z : |(euc4ToEuc2Prod z).2 1| ≤ 1 := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (euc4ToEuc2Prod z).2 (1 : Fin 2)).trans hv
  have ha_pos : 0 < a_val := by
    have : |ρ * (euc4ToEuc2Prod z).2 1| ≤ Real.sin α / 4 := by
      rw [abs_mul, abs_of_pos hρ0]; nlinarith [abs_nonneg ((euc4ToEuc2Prod z).2 1)]
    dsimp [a_val]; linarith [(abs_le.mp this).1]
  have hf_pos : 0 < f_val := by
    have : |ρ * (euc4ToEuc2Prod z).2 1| ≤ 1 / 32 := by
      rw [abs_mul, abs_of_pos hρ0]; nlinarith [abs_nonneg ((euc4ToEuc2Prod z).2 1)]
    dsimp [f_val]; linarith [(abs_le.mp this).1]
  have hs_bd : s_fn z ∈ Set.Icc (-1 : ℝ) 1 := ⟨by dsimp [s_fn]; linarith, by dsimp [s_fn]; linarith⟩
  have h1ms : 0 ≤ 1 - s_fn z ^ 2 := by nlinarith [hs_bd.1, hs_bd.2]
  have hrad_pos : 0 < rad_fn z := by
    have hb := linkAnn_rad_bounds hρ0 hρ32 hs_bd hv1z
    dsimp [rad_fn]; linarith [hb.1]
  have hφ_ang_fd : HasFDerivAt φ_ang
      ((1 / 8 : ℝ) • (s_fn z • (ρ • ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp euc4SndCLM)) +
        a_val • ((2 : ℝ) • innerSL ℝ (collarRadUnit z)))) z := by
    have h1 := hs_fd.mul ((hasFDerivAt_const (Real.sin α) z).add (hv1_fd.const_mul ρ))
    have h2 := h1.const_mul (1 / 8 : ℝ)
    convert h2 using 1
    · ext x; simp [φ_ang, mul_assoc]
    · simp [a_val]
  have hrotAnti_d : ∀ t : ℝ, HasDerivAt (fun r => rotAngle2D r torusAntiE0)
      (WithLp.toLp 2 ![Real.sin t, -Real.cos t]) t := fun t => by
    have hEq : (fun r => rotAngle2D r torusAntiE0) = fun r => WithLp.toLp 2 ![-Real.cos r, -Real.sin r] :=
      funext fun r => rotAngle2D_torusAntiE0 r
    rw [hEq]
    have hpi : HasDerivAt (fun r => ![-Real.cos r, -Real.sin r]) ![Real.sin t, -Real.cos t] t := by
      rw [hasDerivAt_pi]; intro i; fin_cases i
      · have h := (Real.hasDerivAt_cos t).neg
        rw [neg_neg] at h; exact h
      · exact (Real.hasDerivAt_sin t).neg
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hpi
  have hrotBase_d : ∀ t : ℝ, HasDerivAt (fun r => rotAngle2D r torusBaseE0)
      (WithLp.toLp 2 ![-Real.sin t, Real.cos t]) t := fun t => by
    have hEq : (fun r => rotAngle2D r torusBaseE0) = fun r => WithLp.toLp 2 ![Real.cos r, Real.sin r] :=
      funext fun r => rotAngle2D_torusBaseE0 r
    rw [hEq]
    have hpi : HasDerivAt (fun r => ![Real.cos r, Real.sin r]) ![-Real.sin t, Real.cos t] t := by
      rw [hasDerivAt_pi]; intro i; fin_cases i
      · exact Real.hasDerivAt_cos t
      · exact Real.hasDerivAt_sin t
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hpi
  have hφ_rot_fd := (hrotAnti_d (φ_ang z)).hasFDerivAt.comp z hφ_ang_fd
  have hEq1 : ρ * s_fn z * wv1 + 2 * a_val * wr = 0 := by
    have h0 : ((1 / 8 : ℝ) * (s_fn z * (ρ * wv1) + a_val * (2 * wr))) •
        (WithLp.toLp 2 ![Real.sin (φ_ang z), -Real.cos (φ_ang z)] : Euc2) = 0 := by
      have hf := hφ_rot_fd.fderiv
      change fderiv ℝ (fun x => rotAngle2D (φ_ang x) torusAntiE0) z = _ at hf
      rw [hf] at hφ_d0
      rw [← hφ_d0]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
        smul_apply, add_apply, innerSL_apply_apply, euc4SndCLM, ContinuousLinearMap.coe_mk',
        LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
      change _ = ((1 / 8 : ℝ) * (s_fn z * (ρ * wv1) + a_val * (2 * wr))) • _
      rfl
    have hvec_ne : (WithLp.toLp 2 ![Real.sin (φ_ang z), -Real.cos (φ_ang z)] : Euc2) ≠ 0 := by
      intro hzero
      have hn : ‖(WithLp.toLp 2 ![Real.sin (φ_ang z), -Real.cos (φ_ang z)] : Euc2)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [Real.norm_eq_abs, sq_abs, Real.sin_sq_add_cos_sq]
      rw [hzero, norm_zero] at hn; norm_num at hn
    have hsc := (smul_eq_zero.mp h0).resolve_right hvec_ne
    linarith
  -- 2. From `hv_d0`, get `fderiv rad_fn z w = 0` and `fderiv ψ_ang z w = 0`:
  have hrad_fd : HasFDerivAt rad_fn
      (-(1 / 4 : ℝ) • ((1 - s_fn z ^ 2) • (((1 / 2 : ℝ) * ρ) • ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp euc4SndCLM)) +
        f_val • (-(2 * s_fn z) • ((2 : ℝ) • innerSL ℝ (collarRadUnit z))))) z := by
    have h1ms_fd : HasFDerivAt (fun x => 1 - s_fn x ^ 2) (-(2 * s_fn z) • ((2 : ℝ) • innerSL ℝ (collarRadUnit z))) z := by
      have hsq := hs_fd.pow 2
      have hsub := (hasFDerivAt_const (1 : ℝ) z).sub hsq
      convert hsub using 1
      ext q; simp [smul_eq_mul]
    have hf_fd : HasFDerivAt (fun x => 1 + (1 / 2 : ℝ) * ρ * (euc4ToEuc2Prod x).2 1)
        (((1 / 2 : ℝ) * ρ) • ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp euc4SndCLM)) z := by
      have h := (hasFDerivAt_const (1 : ℝ) z).add (hv1_fd.const_mul ((1 / 2 : ℝ) * ρ))
      convert h using 1; simp [zero_add]
    have htot := (hasFDerivAt_const (1 : ℝ) z).sub ((h1ms_fd.mul hf_fd).const_mul (1 / 4 : ℝ))
    convert htot using 1
    · ext x; simp [rad_fn, mul_assoc]
    · ext q; simp [f_val, smul_eq_mul]; ring
  have hψ_ang_fd : HasFDerivAt ψ_ang
      ((-Real.pi) • ((2 : ℝ) • innerSL ℝ (collarRadUnit z)) -
        ((1 / 8 : ℝ) * ρ) • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp euc4SndCLM)) z := by
    have h1 := ((hasFDerivAt_const (1 : ℝ) z).sub hs_fd).const_mul Real.pi
    have h2 := hv0_fd.const_mul ((1 / 8 : ℝ) * ρ)
    convert h1.sub h2 using 1
    ext q; simp [smul_eq_mul]
  have hv_tot_fd := hrad_fd.smul ((hrotBase_d (ψ_ang z)).hasFDerivAt.comp z hψ_ang_fd)
  have hv_eval0 :
      (rad_fn z * ((-Real.pi) * (2 * wr) - (1 / 8 : ℝ) * ρ * wv0)) •
        (WithLp.toLp 2 ![-Real.sin (ψ_ang z), Real.cos (ψ_ang z)] : Euc2) +
      (-(1 / 4 : ℝ) * ((1 - s_fn z ^ 2) * ((1 / 2 : ℝ) * ρ * wv1) - f_val * (4 * s_fn z * wr))) •
        rotAngle2D (ψ_ang z) torusBaseE0 = 0 := by
    have hf := hv_tot_fd.fderiv
    change fderiv ℝ (fun x => rad_fn x • rotAngle2D (ψ_ang x) torusBaseE0) z = _ at hf
    rw [hf] at hv_d0
    rw [← hv_d0]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      innerSL_apply_apply, smul_smul, smul_eq_mul]
    congr 1
    · congr 1
      change rad_fn z * ((-Real.pi) * (2 * wr) - (1 / 8 : ℝ) * ρ * wv0) =
        rad_fn z * ((-Real.pi) * 2 * wr - (1 / 8 : ℝ) * ρ * wv0)
      ring
    · congr 1
      change -(1 / 4 : ℝ) * ((1 - s_fn z ^ 2) * ((1 / 2 : ℝ) * ρ * wv1) - f_val * (4 * s_fn z * wr)) =
        -(1 / 4 : ℝ) * ((1 - s_fn z ^ 2) * ((1 / 2 : ℝ) * ρ) * wv1 + f_val * (-(2 * s_fn z) * 2) * wr)
      ring
  have h_er_et : inner ℝ (WithLp.toLp 2 ![-Real.sin (ψ_ang z), Real.cos (ψ_ang z)] : Euc2)
      (rotAngle2D (ψ_ang z) torusBaseE0) = 0 := by
    rw [rotAngle2D_torusBaseE0, EuclideanSpace.inner_eq_star_dotProduct]
    simp [Fin.sum_univ_two, dotProduct]; ring
  have h_er_er : inner ℝ (rotAngle2D (ψ_ang z) torusBaseE0) (rotAngle2D (ψ_ang z) torusBaseE0) = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_rotAngle2D, norm_torusBaseE0]; norm_num
  have h_et_et : inner ℝ (WithLp.toLp 2 ![-Real.sin (ψ_ang z), Real.cos (ψ_ang z)] : Euc2)
      (WithLp.toLp 2 ![-Real.sin (ψ_ang z), Real.cos (ψ_ang z)] : Euc2) = 1 := by
    rw [real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs, Real.sin_sq_add_cos_sq]
  have hEq2 : (1 / 2 : ℝ) * ρ * (1 - s_fn z ^ 2) * wv1 - 4 * f_val * s_fn z * wr = 0 := by
    have hin := congrArg (fun q => inner ℝ q (rotAngle2D (ψ_ang z) torusBaseE0)) hv_eval0
    rw [inner_add_left, inner_smul_left, inner_smul_left, h_er_et, h_er_er, inner_zero_left] at hin
    simp only [RCLike.conj_to_real, mul_zero, zero_add, mul_one] at hin
    linarith
  have hEq3 : (-Real.pi) * (2 * wr) - (1 / 8 : ℝ) * ρ * wv0 = 0 := by
    have hin := congrArg (fun q => inner ℝ q (WithLp.toLp 2 ![-Real.sin (ψ_ang z), Real.cos (ψ_ang z)] : Euc2)) hv_eval0
    rw [inner_add_left, inner_smul_left, inner_smul_left, h_et_et,
      real_inner_comm (WithLp.toLp 2 ![-Real.sin (ψ_ang z), Real.cos (ψ_ang z)] : Euc2) _, h_er_et,
      inner_zero_left] at hin
    simp only [RCLike.conj_to_real, mul_zero, add_zero, mul_one] at hin
    exact (mul_eq_zero.mp hin).resolve_left hrad_pos.ne'
  -- Solve linear system `hEq1, hEq2, hEq3` for `wv1 = 0, wr = 0, wv0 = 0`:
  have hwv1 : wv1 = 0 := by
    have hcomb : ρ * (a_val * (1 - s_fn z ^ 2) + 4 * f_val * s_fn z ^ 2) * wv1 = 0 := by
      have h1 := congrArg (fun x => 2 * a_val * x) hEq2
      have h2 := congrArg (fun x => 4 * f_val * s_fn z * x) hEq1
      linarith
    have hpos_det : 0 < a_val * (1 - s_fn z ^ 2) + 4 * f_val * s_fn z ^ 2 := by
      have h1 : 0 ≤ a_val * (1 - s_fn z ^ 2) := mul_nonneg ha_pos.le h1ms
      have h2 : 0 ≤ 4 * f_val * s_fn z ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
      by_cases hs0 : s_fn z = 0
      · rw [hs0]; simp; linarith
      · have hsq_pos : 0 < s_fn z ^ 2 := sq_pos_of_ne_zero hs0
        have : 0 < 4 * f_val * s_fn z ^ 2 := mul_pos (by linarith) hsq_pos
        linarith
    exact (mul_eq_zero.mp hcomb).resolve_left (mul_pos hρ0 hpos_det).ne'
  have hwr : wr = 0 := by
    rw [hwv1, mul_zero, zero_add] at hEq1
    exact (mul_eq_zero.mp hEq1).resolve_left (by linarith)
  have hwv0 : wv0 = 0 := by
    rw [hwr, mul_zero, mul_zero, zero_sub] at hEq3
    have hne : (1 / 8 : ℝ) * ρ ≠ 0 := by linarith
    have : (1 / 8 : ℝ) * ρ * wv0 = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hne
  -- 3. From `hθ_d0` and `wr = 0`, conclude `(euc4ToEuc2Prod w).1 = 0`, hence `w = 0`:
  have hθ_fd : HasFDerivAt θ_fn
      (‖(euc4ToEuc2Prod z).1‖⁻¹ • euc4FstCLM +
        ((-(‖(euc4ToEuc2Prod z).1‖ ^ 2)⁻¹) • innerSL ℝ (collarRadUnit z)).smulRight (euc4ToEuc2Prod z).1) z := by
    have hinv_d : HasFDerivAt (fun x : Euc4 => ‖(euc4ToEuc2Prod x).1‖⁻¹)
        ((-(‖(euc4ToEuc2Prod z).1‖ ^ 2)⁻¹) • innerSL ℝ (collarRadUnit z)) z :=
      (hasDerivAt_inv hru_pos.ne').comp_hasFDerivAt z hnorm_fd
    exact hinv_d.smul euc4FstCLM.hasFDerivAt
  have hu_zero : (euc4ToEuc2Prod w).1 = 0 := by
    rw [hθ_fd.fderiv] at hθ_d0
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      euc4FstCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, innerSL_apply_apply] at hθ_d0
    have hwr' : inner ℝ (collarRadUnit z) w = 0 := hwr
    rw [hwr', smul_eq_mul, mul_zero, zero_smul, add_zero] at hθ_d0
    exact (smul_eq_zero.mp hθ_d0).resolve_left (inv_ne_zero hru_pos.ne')
  have hv_zero : (euc4ToEuc2Prod w).2 = 0 := by
    ext i; fin_cases i; exact hwv0; exact hwv1
  have hp : euc4ToEuc2Prod w = (0, 0) := Prod.ext hu_zero hv_zero
  rw [← euc2ProdToEuc4_euc4ToEuc2Prod w, hp]
  exact map_zero euc2ProdToEuc4CLM

/-! #### Elementary Smooth Compactly-Supported 4D Finger-Push Diffeomorphism (`elemShift4D`) -/

/-- Smooth 1D bump function supported in `[a, b]` (`a < b`) equal to `1` on `[a + (b-a)/3, b - (b-a)/3]`. -/
def smoothBoxBump1D (a b t : ℝ) : ℝ :=
  Real.smoothTransition (3 * (t - a) / (b - a)) * Real.smoothTransition (3 * (b - t) / (b - a))

lemma contDiff_smoothBoxBump1D (a b : ℝ) : ContDiff ℝ ∞ (smoothBoxBump1D a b) := by
  unfold smoothBoxBump1D
  have h1 : ContDiff ℝ ∞ (fun t : ℝ => 3 * (t - a) / (b - a)) :=
    (contDiff_const.mul (contDiff_id.sub contDiff_const)).div_const _
  have h2 : ContDiff ℝ ∞ (fun t : ℝ => 3 * (b - t) / (b - a)) :=
    (contDiff_const.mul (contDiff_const.sub contDiff_id)).div_const _
  exact (Real.smoothTransition.contDiff.comp h1).mul (Real.smoothTransition.contDiff.comp h2)

lemma smoothBoxBump1D_bounds (a b t : ℝ) : 0 ≤ smoothBoxBump1D a b t ∧ smoothBoxBump1D a b t ≤ 1 := by
  unfold smoothBoxBump1D
  refine ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _), ?_⟩
  exact (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
    (Real.smoothTransition.nonneg _) zero_le_one).trans (by norm_num)

lemma smoothBoxBump1D_eq_zero_of_not_mem {a b t : ℝ} (hab : a < b) (ht : t ∉ Set.Ioo a b) :
    smoothBoxBump1D a b t = 0 := by
  unfold smoothBoxBump1D
  have hba : 0 < b - a := sub_pos.mpr hab
  rcases le_or_gt t a with hle | hgt
  · have : 3 * (t - a) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hba.le
    rw [Real.smoothTransition.zero_of_nonpos this, zero_mul]
  · have hge : b ≤ t := le_of_not_gt fun hlt => ht ⟨hgt, hlt⟩
    have : 3 * (b - t) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hba.le
    rw [Real.smoothTransition.zero_of_nonpos this, mul_zero]

lemma smoothBoxBump1D_eq_one_of_mem {a b t : ℝ} (hab : a < b)
    (h1 : a + (b - a) / 3 ≤ t) (h2 : t ≤ b - (b - a) / 3) :
    smoothBoxBump1D a b t = 1 := by
  unfold smoothBoxBump1D
  have hba : 0 < b - a := sub_pos.mpr hab
  have ha1 : 1 ≤ 3 * (t - a) / (b - a) := (one_le_div hba).mpr (by linarith)
  have hb1 : 1 ≤ 3 * (b - t) / (b - a) := (one_le_div hba).mpr (by linarith)
  rw [Real.smoothTransition.one_of_one_le ha1, Real.smoothTransition.one_of_one_le hb1, mul_one]

lemma smoothBoxBump1D_deriv_bound {a b : ℝ} (hab : a < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |deriv (smoothBoxBump1D a b) t| ≤ C := by
  have hcd : ContDiff ℝ ∞ (smoothBoxBump1D a b) := contDiff_smoothBoxBump1D a b
  have hcont : Continuous (deriv (smoothBoxBump1D a b)) := hcd.continuous_deriv (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max 1 B, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun t => ?_⟩
  by_cases ht : t ∈ Set.Icc a b
  · exact le_trans (by simpa [Real.norm_eq_abs] using hB t ht) (le_max_right _ _)
  · have hopen : IsOpen (Set.Icc a b)ᶜ := isClosed_Icc.isOpen_compl
    have hev : smoothBoxBump1D a b =ᶠ[𝓝 t] fun _ : ℝ => (0 : ℝ) :=
      Filter.eventually_of_mem (hopen.mem_nhds ht) fun s hs =>
        smoothBoxBump1D_eq_zero_of_not_mem hab (fun h => hs ⟨h.1.le, h.2.le⟩)
    rw [hev.deriv_eq, deriv_const, abs_zero]
    exact le_trans zero_le_one (le_max_left _ _)

/-- Elementary smooth 4D coordinate-shift diffeomorphism supported in `(a, b) × (-r, r)^3`. -/
def elemShift4D (a b r c : ℝ) (z : Euc4) : Euc4 :=
  let η := smoothBoxBump1D (-r) r (z 1) * smoothBoxBump1D (-r) r (z 2) * smoothBoxBump1D (-r) r (z 3)
  WithLp.toLp 2 ![z 0 + c * η * smoothBoxBump1D a b (z 0), z 1, z 2, z 3]

lemma elemShift4D_contDiff (a b r c : ℝ) : ContDiff ℝ ∞ (elemShift4D a b r c) := by
  unfold elemShift4D
  have hc : ∀ i : Fin 4, ContDiff ℝ ∞ (fun z : Euc4 => z i) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hη : ContDiff ℝ ∞ (fun z : Euc4 =>
      smoothBoxBump1D (-r) r (z 1) * smoothBoxBump1D (-r) r (z 2) * smoothBoxBump1D (-r) r (z 3)) :=
    (((contDiff_smoothBoxBump1D (-r) r).comp (hc 1)).mul
      ((contDiff_smoothBoxBump1D (-r) r).comp (hc 2))).mul
      ((contDiff_smoothBoxBump1D (-r) r).comp (hc 3))
  have hpi : ContDiff ℝ ∞ (fun z : Euc4 => fun i : Fin 4 =>
      ![z 0 + c * (smoothBoxBump1D (-r) r (z 1) * smoothBoxBump1D (-r) r (z 2) *
        smoothBoxBump1D (-r) r (z 3)) * smoothBoxBump1D a b (z 0), z 1, z 2, z 3] i) := by
    refine contDiff_pi.mpr fun i => ?_; fin_cases i
    · exact (hc 0).add ((contDiff_const.mul hη).mul ((contDiff_smoothBoxBump1D a b).comp (hc 0)))
    · exact hc 1
    · exact hc 2
    · exact hc 3
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp hpi

lemma elemShift4D_eq_id_outside {a b r c : ℝ} (hab : a < b) (hr : 0 < r) {z : Euc4}
    (hz : ¬ (z 0 ∈ Set.Ioo a b ∧ z 1 ∈ Set.Ioo (-r) r ∧ z 2 ∈ Set.Ioo (-r) r ∧ z 3 ∈ Set.Ioo (-r) r)) :
    elemShift4D a b r c z = z := by
  unfold elemShift4D
  have hzero : smoothBoxBump1D (-r) r (z 1) * smoothBoxBump1D (-r) r (z 2) *
      smoothBoxBump1D (-r) r (z 3) * smoothBoxBump1D a b (z 0) = 0 := by
    by_cases h0 : z 0 ∈ Set.Ioo a b
    · by_cases h1 : z 1 ∈ Set.Ioo (-r) r
      · by_cases h2 : z 2 ∈ Set.Ioo (-r) r
        · have h3 : z 3 ∉ Set.Ioo (-r) r := fun h3 => hz ⟨h0, h1, h2, h3⟩
          rw [smoothBoxBump1D_eq_zero_of_not_mem (by linarith) h3]; ring
        · rw [smoothBoxBump1D_eq_zero_of_not_mem (by linarith) h2]; ring
      · rw [smoothBoxBump1D_eq_zero_of_not_mem (by linarith) h1]; ring
    · rw [smoothBoxBump1D_eq_zero_of_not_mem hab h0]; ring
  ext i; fin_cases i
  · change z 0 + c * (smoothBoxBump1D (-r) r (z 1) * smoothBoxBump1D (-r) r (z 2) *
      smoothBoxBump1D (-r) r (z 3)) * smoothBoxBump1D a b (z 0) = z 0
    have : c * (smoothBoxBump1D (-r) r (z 1) * smoothBoxBump1D (-r) r (z 2) *
        smoothBoxBump1D (-r) r (z 3)) * smoothBoxBump1D a b (z 0) = 0 := by
      rw [mul_assoc, hzero, mul_zero]
    linarith
  · rfl
  · rfl
  · rfl

lemma elemShift4D_is_diffeo {a b r c C : ℝ} (hab : a < b) (_hr : 0 < r)
    (hC : ∀ t : ℝ, |deriv (smoothBoxBump1D a b) t| ≤ C) (hcC : |c| * C ≤ 1 / 2) :
    Function.Bijective (elemShift4D a b r c) ∧
    (∀ z : Euc4, Function.Bijective (fderiv ℝ (elemShift4D a b r c) z)) := by
  have hη_bd : ∀ y1 y2 y3 : ℝ, 0 ≤ smoothBoxBump1D (-r) r y1 * smoothBoxBump1D (-r) r y2 *
      smoothBoxBump1D (-r) r y3 ∧
      smoothBoxBump1D (-r) r y1 * smoothBoxBump1D (-r) r y2 * smoothBoxBump1D (-r) r y3 ≤ 1 := fun y1 y2 y3 => by
    have b1 := smoothBoxBump1D_bounds (-r) r y1
    have b2 := smoothBoxBump1D_bounds (-r) r y2
    have b3 := smoothBoxBump1D_bounds (-r) r y3
    exact ⟨mul_nonneg (mul_nonneg b1.1 b2.1) b3.1,
      (mul_le_mul ((mul_le_mul b1.2 b2.2 b2.1 zero_le_one).trans (by norm_num)) b3.2 b3.1 zero_le_one).trans (by norm_num)⟩
  have h1d_d : ∀ (η : ℝ), 0 ≤ η → η ≤ 1 → ∀ t : ℝ,
      1 / 2 ≤ deriv (fun s => s + c * η * smoothBoxBump1D a b s) t := fun η hη0 hη1 t => by
    have hd : HasDerivAt (fun s => s + c * η * smoothBoxBump1D a b s)
        (1 + c * η * deriv (smoothBoxBump1D a b) t) t :=
      (hasDerivAt_id t).add (((contDiff_smoothBoxBump1D a b).differentiable (by simp) t).hasDerivAt.const_mul (c * η))
    rw [hd.deriv]
    have habs : |c * η * deriv (smoothBoxBump1D a b) t| ≤ 1 / 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg hη0]
      have h1 : |c| * η ≤ |c| := mul_le_of_le_one_right (abs_nonneg c) hη1
      have h2 : |c| * η * |deriv (smoothBoxBump1D a b) t| ≤ |c| * C :=
        mul_le_mul h1 (hC t) (abs_nonneg _) (abs_nonneg c)
      linarith
    linarith [(abs_le.mp habs).1]
  have h1d_sm : ∀ (η : ℝ), 0 ≤ η → η ≤ 1 →
      StrictMono (fun s => s + c * η * smoothBoxBump1D a b s) := fun η hη0 hη1 =>
    strictMono_of_deriv_pos fun t => by linarith [h1d_d η hη0 hη1 t]
  have h1d_bij : ∀ (η : ℝ), 0 ≤ η → η ≤ 1 →
      Function.Bijective (fun s => s + c * η * smoothBoxBump1D a b s) := fun η hη0 hη1 => by
    refine ⟨(h1d_sm η hη0 hη1).injective, fun y => ?_⟩
    let f : ℝ → ℝ := fun s => s + c * η * smoothBoxBump1D a b s
    have hf_cont : Continuous f :=
      continuous_id.add (continuous_const.mul (contDiff_smoothBoxBump1D a b).continuous)
    let lo : ℝ := min a y - 1
    let hi : ℝ := max b y + 1
    have hflo : f lo = lo := by
      dsimp [f]; rw [smoothBoxBump1D_eq_zero_of_not_mem hab (fun h => by linarith [min_le_left a y, h.1])]; ring
    have hfhi : f hi = hi := by
      dsimp [f]; rw [smoothBoxBump1D_eq_zero_of_not_mem hab (fun h => by linarith [le_max_left b y, h.2])]; ring
    have hmem : y ∈ Set.Icc (f lo) (f hi) := by
      rw [hflo, hfhi]; exact ⟨by linarith [min_le_right a y], by linarith [le_max_right b y]⟩
    have hle : lo ≤ hi := by linarith [min_le_left a y, le_max_left b y]
    obtain ⟨s, -, hs⟩ := intermediate_value_Icc hle hf_cont.continuousOn hmem
    exact ⟨s, hs⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro z₁ z₂ hEq
    have h1 : z₁ 1 = z₂ 1 := by simpa [elemShift4D] using congrArg (fun q : Euc4 => q 1) hEq
    have h2 : z₁ 2 = z₂ 2 := by simpa [elemShift4D] using congrArg (fun q : Euc4 => q 2) hEq
    have h3 : z₁ 3 = z₂ 3 := by simpa [elemShift4D] using congrArg (fun q : Euc4 => q 3) hEq
    have h0 := congrArg (fun q : Euc4 => q 0) hEq
    dsimp only [elemShift4D] at h0
    simp only [Matrix.cons_val_zero] at h0
    rw [h1, h2, h3] at h0
    have hbd := hη_bd (z₂ 1) (z₂ 2) (z₂ 3)
    have hz0 : z₁ 0 = z₂ 0 := (h1d_sm _ hbd.1 hbd.2).injective h0
    ext i; fin_cases i; exact hz0; exact h1; exact h2; exact h3
  · intro y
    have hbd := hη_bd (y 1) (y 2) (y 3)
    obtain ⟨s, hs⟩ := (h1d_bij _ hbd.1 hbd.2).2 (y 0)
    refine ⟨WithLp.toLp 2 ![s, y 1, y 2, y 3], ?_⟩
    ext i; fin_cases i
    · simpa [elemShift4D] using hs
    · rfl
    · rfl
    · rfl
  · intro z
    suffices hinj : Function.Injective (fderiv ℝ (elemShift4D a b r c) z) from
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    rw [injective_iff_map_eq_zero]
    intro w hLw
    have hcd := elemShift4D_contDiff a b r c
    have hdiff := (hcd.differentiable (by simp)) z
    have hcoord : ∀ i : Fin 4, (fderiv ℝ (elemShift4D a b r c) z w) i =
        fderiv ℝ (fun x : Euc4 => elemShift4D a b r c x i) z w := fun i => by
      have hcomp := fderiv_comp z (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt hdiff
      rw [ContinuousLinearMap.fderiv] at hcomp
      have := congrArg (fun L : Euc4 →L[ℝ] ℝ => L w) hcomp
      simpa [Function.comp_def] using this.symm
    have hw1 : w 1 = 0 := by
      have h1 := hcoord 1; rw [hLw] at h1
      have hEq : (fun x : Euc4 => elemShift4D a b r c x 1) = (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)) := rfl
      rw [hEq, ContinuousLinearMap.fderiv] at h1; simpa using h1.symm
    have hw2 : w 2 = 0 := by
      have h2 := hcoord 2; rw [hLw] at h2
      have hEq : (fun x : Euc4 => elemShift4D a b r c x 2) = (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)) := rfl
      rw [hEq, ContinuousLinearMap.fderiv] at h2; simpa using h2.symm
    have hw3 : w 3 = 0 := by
      have h3 := hcoord 3; rw [hLw] at h3
      have hEq : (fun x : Euc4 => elemShift4D a b r c x 3) = (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)) := rfl
      rw [hEq, ContinuousLinearMap.fderiv] at h3; simpa using h3.symm
    have hw_eq : w = (w 0) • (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) := by
      ext i; fin_cases i
      · simp [EuclideanSpace.single]
      · simp [EuclideanSpace.single, hw1]
      · simp [EuclideanSpace.single, hw2]
      · simp [EuclideanSpace.single, hw3]
    let γ : ℝ → Euc4 := fun t => z + t • EuclideanSpace.single (0 : Fin 4) (1 : ℝ)
    have hγ_d : HasDerivAt γ (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) 0 := by
      have h := (hasDerivAt_const (0 : ℝ) z).add ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)))
      have h1 : (0 : Euc4) + (1 : ℝ) • EuclideanSpace.single (0 : Fin 4) (1 : ℝ) = EuclideanSpace.single (0 : Fin 4) (1 : ℝ) := by simp
      exact h1 ▸ h
    have hcomp_d : HasDerivAt (fun t => elemShift4D a b r c (γ t) 0)
        (fderiv ℝ (fun x : Euc4 => elemShift4D a b r c x 0) z (EuclideanSpace.single (0 : Fin 4) (1 : ℝ))) 0 := by
      have h0d := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt.comp z hdiff.hasFDerivAt)
      have h0d' : HasFDerivAt (fun x : Euc4 => elemShift4D a b r c x 0)
          (fderiv ℝ (fun x : Euc4 => elemShift4D a b r c x 0) z) (γ 0) := by
        simpa [γ] using h0d.fderiv ▸ h0d
      exact h0d'.comp_hasDerivAt 0 hγ_d
    let η := smoothBoxBump1D (-r) r (z 1) * smoothBoxBump1D (-r) r (z 2) * smoothBoxBump1D (-r) r (z 3)
    have hEqγ : (fun t => elemShift4D a b r c (γ t) 0) =
        fun t => (z 0 + t) + c * η * smoothBoxBump1D a b (z 0 + t) := by
      funext t; simp [elemShift4D, γ, η, EuclideanSpace.single]
    have hbd := hη_bd (z 1) (z 2) (z 3)
    have hd_pos : 1 / 2 ≤ deriv (fun t => elemShift4D a b r c (γ t) 0) 0 := by
      rw [hEqγ]
      have htr : HasDerivAt (fun t => (z 0 + t) + c * η * smoothBoxBump1D a b (z 0 + t))
          (1 + c * η * deriv (smoothBoxBump1D a b) (z 0)) 0 := by
        have h1 : HasDerivAt (fun t : ℝ => z 0 + t) 1 0 := by
          have := (hasDerivAt_const (0 : ℝ) (z 0)).add (hasDerivAt_id (0 : ℝ))
          rwa [zero_add] at this
        have h2 : HasDerivAt (smoothBoxBump1D a b) (deriv (smoothBoxBump1D a b) (z 0)) (z 0 + 0) := by
          rw [add_zero]
          exact ((contDiff_smoothBoxBump1D a b).differentiable (by simp) (z 0)).hasDerivAt
        have h3 : HasDerivAt (fun t : ℝ => smoothBoxBump1D a b (z 0 + t))
            (deriv (smoothBoxBump1D a b) (z 0)) 0 := by
          simpa [Function.comp_def, mul_one] using h2.comp (0 : ℝ) h1
        exact h1.add (h3.const_mul (c * η))
      rw [htr.deriv]
      have hd_eq : deriv (fun s => s + c * η * smoothBoxBump1D a b s) (z 0) =
          1 + c * η * deriv (smoothBoxBump1D a b) (z 0) :=
        ((hasDerivAt_id (z 0)).add
          (((contDiff_smoothBoxBump1D a b).differentiable (by simp) (z 0)).hasDerivAt.const_mul (c * η))).deriv
      rw [← hd_eq]; exact h1d_d η hbd.1 hbd.2 (z 0)
    have h0_zero : fderiv ℝ (fun x : Euc4 => elemShift4D a b r c x 0) z w = 0 := by
      have := hcoord 0; rw [hLw] at this; simpa using this.symm
    rw [hw_eq, map_smul, smul_eq_mul, ← hcomp_d.deriv] at h0_zero
    have hw0 : w 0 = 0 := (mul_eq_zero.mp h0_zero).resolve_right (by linarith)
    rw [hw_eq, hw0, zero_smul]

end LinkingAnnulusAndFingerPush

/-! ### Section 1.3 — Linking Annulus Intersections, Chart-Lifted `SmoothDiffeo4D`, & Functorial Grope Push-Forward -/

section LinkingAnnulusIntersectionsAndDiffeoPushforward

/-- **Disjointness of the Thickened Linking Annulus from the Central `basisA` Parallel Copy**:
When `0 < ρ₀ ≤ sin α / 16`, the thickened linking annulus `modelLinkingAnnulus4D α ρ` (joining the
`+α` and `-α` parallel copies of `basisA`) is completely disjoint from the central `0`-offset copy
`torusBasisAMap ∘ subDiscRotAttachingCoord 0 ρ₀`. -/
lemma modelLinkingAnnulus4D_disj_basisA0 {α ρ ρ₀ : ℝ}
    (hα0 : 0 < α) (hα : α ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ Real.sin α / 4)
    (hρ₀0 : 0 < ρ₀) (hρ₀ : ρ₀ ≤ Real.sin α / 16) :
    Disjoint
      (modelLinkingAnnulus4D α ρ ''
        {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
          ‖(euc4ToEuc2Prod z).2‖ ≤ 1})
      (Set.range (fun p : attachingRegion =>
        torusBasisAMap (subDiscRotAttachingCoord (by norm_num : |(0 : ℝ)| ≤ 1 / 16) hρ₀0
          (by
            have hsin : Real.sin α ≤ 1 / 16 := (Real.sin_le hα0.le).trans hα
            linarith) p))) := by
  have hpi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hsin_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith)
  have hsin_le : Real.sin α ≤ 1 / 16 := (Real.sin_le hα0.le).trans hα
  have hρ32 : ρ ≤ 1 / 32 := by linarith
  have hρ₀32 : ρ₀ ≤ 1 / 32 := by linarith
  rw [Set.disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ ⟨p, hEq⟩
  have hr_pos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1]
  let s : ℝ := 2 * (‖(euc4ToEuc2Prod z).1‖ - 1)
  have hs : s ∈ Set.Icc (-1 : ℝ) 1 := ⟨by dsimp [s]; linarith [hz.1], by dsimp [s]; linarith [hz.2.1]⟩
  have hv1 : |(euc4ToEuc2Prod z).2 1| ≤ 1 := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (euc4ToEuc2Prod z).2 (1 : Fin 2)).trans hz.2.2
  have hrad := linkAnn_rad_bounds hρ0 hρ32 hs hv1
  have hθ_norm : ‖‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr_pos, inv_mul_cancel₀ hr_pos.ne']
  have hinvL := torusThickInv_leftInverse
    (θ := ‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1)
    (φ := rotAngle2D ((1 / 8 : ℝ) * s * (Real.sin α + ρ * (euc4ToEuc2Prod z).2 1)) torusAntiE0)
    (v := (1 - (1 / 4 : ℝ) * (1 - s ^ 2) * (1 + (1 / 2 : ℝ) * ρ * (euc4ToEuc2Prod z).2 1)) •
      rotAngle2D (Real.pi * (1 - s) - (1 / 8 : ℝ) * ρ * (euc4ToEuc2Prod z).2 0) torusBaseE0)
    hθ_norm (by rw [norm_rotAngle2D, norm_torusAntiE0])
    (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [hrad.1]), norm_rotAngle2D,
        norm_torusBaseE0, mul_one]; exact hrad.2)
  let q := subDiscRotAttachingCoord (by norm_num : |(0 : ℝ)| ≤ 1 / 16) hρ₀0 hρ₀32 p
  have hinvR := torusThickInv_leftInverse
    (θ := (q.1.1 : Euc2))
    (φ := rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc2) 0) torusAntiE0)
    (v := rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc2) 1) torusBaseE0)
    (mem_sphere_zero_iff_norm.mp q.2)
    (by rw [norm_rotAngle2D, norm_torusAntiE0])
    (by rw [norm_rotAngle2D, norm_torusBaseE0])
  have hv_eq : (1 - (1 / 4 : ℝ) * (1 - s ^ 2) * (1 + (1 / 2 : ℝ) * ρ * (euc4ToEuc2Prod z).2 1)) •
      rotAngle2D (Real.pi * (1 - s) - (1 / 8 : ℝ) * ρ * (euc4ToEuc2Prod z).2 0) torusBaseE0 =
      rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc2) 1) torusBaseE0 := by
    have h := congrArg torusThickInvV hEq.symm
    change torusThickInvV (torusThickMap _ _ _) = torusThickInvV (torusThickMap _ _ _) at h
    rw [hinvL.2.2, hinvR.2.2] at h; exact h
  have hnorm_v : 1 - (1 / 4 : ℝ) * (1 - s ^ 2) * (1 + (1 / 2 : ℝ) * ρ * (euc4ToEuc2Prod z).2 1) = 1 := by
    have hn := congrArg norm hv_eq
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [hrad.1]), norm_rotAngle2D,
      norm_rotAngle2D, norm_torusBaseE0, mul_one] at hn
    exact hn
  have hf_pos : 0 < 1 + (1 / 2 : ℝ) * ρ * (euc4ToEuc2Prod z).2 1 := by
    have : |ρ * (euc4ToEuc2Prod z).2 1| ≤ 1 / 32 := by
      rw [abs_mul, abs_of_pos hρ0]; nlinarith only [hρ0, hρ32, hv1, abs_nonneg ((euc4ToEuc2Prod z).2 1)]
    linarith only [(abs_le.mp this).1]
  have hs_sq : s ^ 2 = 1 := by
    have h0 : (1 - s ^ 2) * (1 + (1 / 2 : ℝ) * ρ * (euc4ToEuc2Prod z).2 1) = 0 := by linarith
    have h1 := (mul_eq_zero.mp h0).resolve_right hf_pos.ne'
    linarith
  have hs_abs : |s| = 1 := by
    have : |s| ^ 2 = 1 := by rw [sq_abs, hs_sq]
    nlinarith [abs_nonneg s]
  have hφ_eq : rotAngle2D ((1 / 8 : ℝ) * s * (Real.sin α + ρ * (euc4ToEuc2Prod z).2 1)) torusAntiE0 =
      rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc2) 0) torusAntiE0 := by
    have h := congrArg torusThickInvPhi hEq.symm
    change torusThickInvPhi (torusThickMap _ _ _) = torusThickInvPhi (torusThickMap _ _ _) at h
    rw [hinvL.2.1, hinvR.2.1] at h; exact h
  have hsin_eq : Real.sin ((1 / 8 : ℝ) * s * (Real.sin α + ρ * (euc4ToEuc2Prod z).2 1)) =
      Real.sin ((1 / 8 : ℝ) * (q.1.2 : Euc2) 0) := by
    have h := congrArg (fun w : Euc2 => w 1) hφ_eq
    rw [rotAngle2D_torusAntiE0, rotAngle2D_torusAntiE0] at h
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, neg_inj] at h
    exact h
  have hq2_abs : |(q.1.2 : Euc2) 0| ≤ ρ₀ := by
    have hp1 : |(p.1.2 : Euc2) 1| ≤ 1 := by
      simpa [Real.norm_eq_abs] using
        (PiLp.norm_apply_le (p.1.2 : Euc2) (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp p.1.2.2)
    have hq0 : (q.1.2 : Euc2) 0 = ρ₀ * (p.1.2 : Euc2) 1 := by
      simp [q, subDiscRotAttachingCoord, Real.sin_zero]
    rw [hq0, abs_mul, abs_of_pos hρ₀0]
    nlinarith only [hρ₀0, hp1, abs_nonneg ((p.1.2 : Euc2) 1)]
  have hL_abs_le : |(1 / 8 : ℝ) * s * (Real.sin α + ρ * (euc4ToEuc2Prod z).2 1)| ≤ 1 / 8 := by
    have ha : |Real.sin α + ρ * (euc4ToEuc2Prod z).2 1| ≤ 1 := (abs_add_le _ _).trans (by
      rw [abs_of_pos hsin_pos, abs_mul, abs_of_pos hρ0]
      nlinarith only [hsin_le, hρ0, hρ32, hv1, abs_nonneg ((euc4ToEuc2Prod z).2 1)])
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8), hs_abs, mul_one]
    linarith
  have hR_abs_le : |(1 / 8 : ℝ) * (q.1.2 : Euc2) 0| ≤ 1 / 8 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
    linarith
  have hang_eq : (1 / 8 : ℝ) * s * (Real.sin α + ρ * (euc4ToEuc2Prod z).2 1) =
      (1 / 8 : ℝ) * (q.1.2 : Euc2) 0 :=
    Real.injOn_sin
      (by rcases abs_le.mp hL_abs_le with ⟨a, b⟩; constructor <;> linarith only [hpi2, a, b])
      (by rcases abs_le.mp hR_abs_le with ⟨a, b⟩; constructor <;> linarith only [hpi2, a, b])
      hsin_eq
  have ha_ge : (3 / 4 : ℝ) * Real.sin α ≤ Real.sin α + ρ * (euc4ToEuc2Prod z).2 1 := by
    have : |ρ * (euc4ToEuc2Prod z).2 1| ≤ Real.sin α / 4 := by
      rw [abs_mul, abs_of_pos hρ0]; nlinarith only [hρ0, hρ, hv1, abs_nonneg ((euc4ToEuc2Prod z).2 1)]
    linarith only [(abs_le.mp this).1]
  have hL_ge : (3 / 32 : ℝ) * Real.sin α ≤ |(1 / 8 : ℝ) * s * (Real.sin α + ρ * (euc4ToEuc2Prod z).2 1)| := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8), hs_abs, mul_one,
      abs_of_pos (by linarith)]
    linarith
  have hR_le : |(1 / 8 : ℝ) * (q.1.2 : Euc2) 0| ≤ (1 / 128 : ℝ) * Real.sin α := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
    linarith
  rw [hang_eq] at hL_ge
  linarith

/-- **Unique Core Transverse Hit of `modelLinkingAnnulus4D` with the Inward Radial Collar of `basisB`**:
The core `{‖v‖ = 0}` of `modelLinkingAnnulus4D α ρ` meets the inward radial collar of the `basisB`
core `{torusThickMap torusAntiE0 φ (r • torusAntiE0) | φ ∈ S¹, r ∈ [1/2, 1]}` in the **UNIQUE**
point `(u, v) = (torusAntiE0, 0)`, `φ = torusAntiE0`, `r = 3 / 4`! -/
lemma modelLinkingAnnulus4D_core_unique_hit_basisB_collar {α ρ : ℝ}
    (hα0 : 0 < α) (hα : α ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ Real.sin α / 4)
    {z : Euc4} (hu1 : 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖) (hu2 : ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2)
    (hv0 : (euc4ToEuc2Prod z).2 = 0)
    {φ : BoundaryS1} {r : ℝ} (hr1 : 1 / 2 ≤ r) (hr2 : r ≤ 1)
    (hEq : modelLinkingAnnulus4D α ρ z = torusThickMap torusAntiE0 φ.1 (r • torusAntiE0)) :
    (euc4ToEuc2Prod z).1 = torusAntiE0 ∧ φ.1 = torusAntiE0 ∧ r = 3 / 4 := by
  have hpi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hsin_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith)
  have hsin_le : Real.sin α ≤ 1 / 16 := (Real.sin_le hα0.le).trans hα
  have hρ32 : ρ ≤ 1 / 32 := by linarith
  have hru_pos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith
  let s : ℝ := 2 * (‖(euc4ToEuc2Prod z).1‖ - 1)
  have hs : s ∈ Set.Icc (-1 : ℝ) 1 := ⟨by dsimp [s]; linarith, by dsimp [s]; linarith⟩
  have hv_z0 : (euc4ToEuc2Prod z).2 0 = 0 := by rw [hv0]; rfl
  have hv_z1 : (euc4ToEuc2Prod z).2 1 = 0 := by rw [hv0]; rfl
  have hv_abs1 : |(euc4ToEuc2Prod z).2 1| ≤ 1 := by rw [hv_z1, abs_zero]; norm_num
  have hrad := linkAnn_rad_bounds hρ0 hρ32 hs hv_abs1
  have hθ_norm : ‖‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hru_pos, inv_mul_cancel₀ hru_pos.ne']
  have hinvL := torusThickInv_leftInverse
    (θ := ‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1)
    (φ := rotAngle2D ((1 / 8 : ℝ) * s * (Real.sin α + ρ * (euc4ToEuc2Prod z).2 1)) torusAntiE0)
    (v := (1 - (1 / 4 : ℝ) * (1 - s ^ 2) * (1 + (1 / 2 : ℝ) * ρ * (euc4ToEuc2Prod z).2 1)) •
      rotAngle2D (Real.pi * (1 - s) - (1 / 8 : ℝ) * ρ * (euc4ToEuc2Prod z).2 0) torusBaseE0)
    hθ_norm (by rw [norm_rotAngle2D, norm_torusAntiE0])
    (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [hrad.1]), norm_rotAngle2D,
        norm_torusBaseE0, mul_one]; exact hrad.2)
  have hinvR := torusThickInv_leftInverse
    (θ := torusAntiE0) (φ := φ.1) (v := r • torusAntiE0)
    norm_torusAntiE0 (mem_sphere_zero_iff_norm.mp φ.2)
    (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), norm_torusAntiE0, mul_one]; exact hr2)
  have hθ_eq : ‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1 = torusAntiE0 := by
    have h := congrArg torusThickInvTheta hEq
    change torusThickInvTheta (torusThickMap _ _ _) = torusThickInvTheta (torusThickMap _ _ _) at h
    rw [hinvL.1, hinvR.1] at h; exact h
  have hφ_eq : rotAngle2D ((1 / 8 : ℝ) * s * (Real.sin α + ρ * (euc4ToEuc2Prod z).2 1)) torusAntiE0 = φ.1 := by
    have h := congrArg torusThickInvPhi hEq
    change torusThickInvPhi (torusThickMap _ _ _) = torusThickInvPhi (torusThickMap _ _ _) at h
    rw [hinvL.2.1, hinvR.2.1] at h; exact h
  have hv_eq : (1 - (1 / 4 : ℝ) * (1 - s ^ 2) * (1 + (1 / 2 : ℝ) * ρ * (euc4ToEuc2Prod z).2 1)) •
      rotAngle2D (Real.pi * (1 - s) - (1 / 8 : ℝ) * ρ * (euc4ToEuc2Prod z).2 0) torusBaseE0 =
      r • torusAntiE0 := by
    have h := congrArg torusThickInvV hEq
    change torusThickInvV (torusThickMap _ _ _) = torusThickInvV (torusThickMap _ _ _) at h
    rw [hinvL.2.2, hinvR.2.2] at h; exact h
  rw [hv_z0, hv_z1] at hv_eq
  rw [hv_z1] at hφ_eq
  have hr_eq : 1 - (1 / 4 : ℝ) * (1 - s ^ 2) = r := by
    have hn := congrArg norm hv_eq
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      norm_rotAngle2D, norm_torusBaseE0, norm_torusAntiE0, mul_one, mul_one] at hn
    have hpos : 0 < 1 - (1 / 4 : ℝ) * (1 - s ^ 2) * (1 + (1 / 2 : ℝ) * ρ * 0) := by
      have h1 := hrad.1; rw [hv_z1] at h1; linarith
    rw [abs_of_pos hpos, abs_of_pos (by linarith : 0 < r)] at hn
    linarith
  have hrot_eq : rotAngle2D (Real.pi * (1 - s)) torusBaseE0 = torusAntiE0 := by
    have h1 : r • rotAngle2D (Real.pi * (1 - s)) torusBaseE0 = r • torusAntiE0 :=
      calc r • rotAngle2D (Real.pi * (1 - s)) torusBaseE0
          = (1 - (1 / 4 : ℝ) * (1 - s ^ 2) * (1 + (1 / 2 : ℝ) * ρ * 0)) •
              rotAngle2D (Real.pi * (1 - s) - (1 / 8 : ℝ) * ρ * 0) torusBaseE0 := by
              congr 1
              · linarith
              · congr 1; ring
        _ = r • torusAntiE0 := hv_eq
    exact smul_right_injective Euc2 (by linarith : r ≠ 0) h1
  have hcos_eq : Real.cos (Real.pi * (1 - s)) = -1 := by
    have h := congrArg (fun w : Euc2 => w 0) hrot_eq
    rw [rotAngle2D_torusBaseE0] at h
    simpa [torusAntiE0, Matrix.cons_val_zero] using h
  have hs0 : s = 0 := by
    by_cases hle : Real.pi * (1 - s) ≤ Real.pi
    · have heq := Real.injOn_cos
        (show Real.pi * (1 - s) ∈ Set.Icc (0 : ℝ) Real.pi by
          exact ⟨mul_nonneg Real.pi_pos.le (by linarith [hs.2]), hle⟩)
        (show Real.pi ∈ Set.Icc (0 : ℝ) Real.pi by exact ⟨Real.pi_pos.le, le_rfl⟩)
        (by rw [hcos_eq, Real.cos_pi])
      nlinarith only [Real.pi_pos, heq]
    · push Not at hle
      have hcos' : Real.cos (2 * Real.pi - Real.pi * (1 - s)) = Real.cos Real.pi := by
        rw [Real.cos_two_pi_sub, hcos_eq, Real.cos_pi]
      have heq := Real.injOn_cos
        (show 2 * Real.pi - Real.pi * (1 - s) ∈ Set.Icc (0 : ℝ) Real.pi by
          exact ⟨by nlinarith only [Real.pi_pos, hs.1], by linarith⟩)
        (show Real.pi ∈ Set.Icc (0 : ℝ) Real.pi by exact ⟨Real.pi_pos.le, le_rfl⟩)
        hcos'
      nlinarith only [Real.pi_pos, heq]
  have hnorm1 : ‖(euc4ToEuc2Prod z).1‖ = 1 := by dsimp [s] at hs0; linarith
  refine ⟨?_, ?_, ?_⟩
  · simpa [hnorm1] using hθ_eq
  · rw [← hφ_eq, hs0]; simp [rotAngle2D_zero]
  · rw [← hr_eq, hs0]; ring

/-- **Lift Compactly-Supported Euclidean `C^∞` Diffeomorphism Inside Any `SmoothChart4D M K` to a
Global `SmoothDiffeo4D M`**:
Given any smooth chart `C : SmoothChart4D M K`, radius `0 < R < C.radius`, and global `C^∞`
diffeomorphism `g : Euc4 → Euc4` equal to `id` outside `Metric.ball C.center R`, constructs a
genuine global `SmoothDiffeo4D M` agreeing with `C.e.symm ∘ g ∘ C.e` on `C.imgOpenBall` and with
`id` outside `C.e.symm '' Metric.ball C.center R`! -/
def SmoothDiffeo4D.ofChartDiffeo
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (C : SmoothChart4D M K) {R : ℝ} (_hR0 : 0 < R) (hR : R < C.radius)
    (g : Euc4 → Euc4) (hg_cd : ContDiff ℝ ∞ g) (hg_bij : Function.Bijective g)
    (hg_fd : ∀ z : Euc4, Function.Bijective (fderiv ℝ g z))
    (hg_id : ∀ z : Euc4, z ∉ Metric.ball C.center R → g z = z) :
    { φ : SmoothDiffeo4D M //
      (∀ x ∈ C.imgOpenBall, φ x = C.e.symm (g (C.e x))) ∧
      (∀ x ∉ C.e.symm '' Metric.ball C.center R, φ x = x) } := by
  classical
  let eG : Euc4 ≃ Euc4 := Equiv.ofBijective g hg_bij
  have hg_maps_ball : ∀ z : Euc4, g z ∈ Metric.ball C.center R ↔ z ∈ Metric.ball C.center R := by
    intro z; constructor
    · intro hgz; by_contra hz
      rw [hg_id z hz] at hgz; exact hz hgz
    · intro hz; by_contra hgz
      have h1 : g (g z) = g z := hg_id (g z) hgz
      have h2 : g z = z := hg_bij.1 h1
      exact hgz (h2.symm ▸ hz)
  have hg_inv_id : ∀ z : Euc4, z ∉ Metric.ball C.center R → eG.symm z = z := fun z hz => by
    have h := hg_id z hz
    exact eG.injective (by simpa [eG] using h.symm)
  have hg_inv_maps_ball : ∀ z : Euc4, eG.symm z ∈ Metric.ball C.center R ↔ z ∈ Metric.ball C.center R :=
    fun z => by
      have h1 := (hg_maps_ball (eG.symm z)).symm
      have h2 : g (eG.symm z) = z := eG.apply_symm_apply z
      rwa [h2] at h1
  have hg_inv_cd : ContDiff ℝ ∞ eG.symm := by
    obtain ⟨W, inv, hW_open, hK_sub_W, _, _, hImg_open, hinv_md, hinv_left, _⟩ :=
      exists_open_diffeo_of_compact_injOn (M := Euc4) isOpen_univ (isCompact_closedBall C.center R)
        (Set.subset_univ _) hg_cd.contMDiff.contMDiffOn
        (fun z _ => by simpa using hg_fd z) (hg_bij.1.injOn)
    have hinv_cd : ContDiffOn ℝ ∞ inv (g '' W) := contMDiffOn_iff_contDiffOn.mp hinv_md
    have hK_sub_gW : Metric.closedBall C.center R ⊆ g '' W := by
      intro y hy
      refine ⟨eG.symm y, hK_sub_W ?_, eG.apply_symm_apply y⟩
      by_cases hyb : y ∈ Metric.ball C.center R
      · exact Metric.ball_subset_closedBall ((hg_inv_maps_ball y).mpr hyb)
      · rw [hg_inv_id y hyb]; exact hy
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ Metric.closedBall C.center R
    · have hEq_on : Set.EqOn eG.symm inv (g '' W) := by
        rintro _ ⟨z, hzW, rfl⟩
        rw [hinv_left z hzW]; exact eG.symm_apply_apply z
      exact (hinv_cd.contDiffAt (hImg_open.mem_nhds (hK_sub_gW hy))).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hImg_open.mem_nhds (hK_sub_gW hy)) hEq_on)
    · have hopen_c : IsOpen (Metric.closedBall C.center R)ᶜ := Metric.isClosed_closedBall.isOpen_compl
      have hev : (eG.symm : Euc4 → Euc4) =ᶠ[𝓝 y] id :=
        Filter.eventually_of_mem (hopen_c.mem_nhds hy) fun z hz =>
          hg_inv_id z (fun hb => hz (Metric.ball_subset_closedBall hb))
      exact contDiffAt_id.congr_of_eventuallyEq hev
  let K_M : Set M := C.e.symm '' Metric.closedBall C.center R
  have hKM_sub_open : K_M ⊆ C.imgOpenBall := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨z, Metric.closedBall_subset_ball hR hz, rfl⟩
  have hKM_cpt : IsCompact K_M :=
    (isCompact_closedBall C.center R).image_of_continuousOn
      (C.e.continuousOn_symm.mono ((Metric.closedBall_subset_closedBall hR.le).trans C.closedBall_subset_target))
  have hKM_closed : IsClosed K_M := hKM_cpt.isClosed
  let fwd : M → M := fun x => if x ∈ C.imgOpenBall then C.e.symm (g (C.e x)) else x
  let bwd : M → M := fun x => if x ∈ C.imgOpenBall then C.e.symm (eG.symm (C.e x)) else x
  have himgOpen_eq : ∀ x : M, x ∈ C.imgOpenBall ↔ x ∈ C.e.source ∧ C.e x ∈ Metric.ball C.center C.radius := by
    intro x; constructor
    · rintro ⟨z, hz, rfl⟩
      have hzt := C.closedBall_subset_target (Metric.ball_subset_closedBall hz)
      exact ⟨C.e.map_target hzt, by simpa [C.e.right_inv hzt] using hz⟩
    · rintro ⟨hx, hxb⟩; exact ⟨C.e x, hxb, C.e.left_inv hx⟩
  have hg_in_rad : ∀ z ∈ Metric.ball C.center C.radius, g z ∈ Metric.ball C.center C.radius := fun z hz => by
    by_cases hb : z ∈ Metric.ball C.center R
    · exact Metric.ball_subset_ball hR.le ((hg_maps_ball z).mpr hb)
    · rw [hg_id z hb]; exact hz
  have hginv_in_rad : ∀ z ∈ Metric.ball C.center C.radius, eG.symm z ∈ Metric.ball C.center C.radius := fun z hz => by
    by_cases hb : z ∈ Metric.ball C.center R
    · exact Metric.ball_subset_ball hR.le ((hg_inv_maps_ball z).mpr hb)
    · rw [hg_inv_id z hb]; exact hz
  have hfwd_out_KM : ∀ x ∉ K_M, fwd x = x := fun x hx => by
    dsimp only [fwd]
    by_cases ho : x ∈ C.imgOpenBall
    · rw [ite_eq_left ho]
      obtain ⟨hx_src, hx_rad⟩ := (himgOpen_eq x).mp ho
      have hnotR : C.e x ∉ Metric.ball C.center R := fun hb =>
        hx ⟨C.e x, Metric.ball_subset_closedBall hb, C.e.left_inv hx_src⟩
      rw [hg_id (C.e x) hnotR, C.e.left_inv hx_src]
    · exact ite_eq_right ho
  have hbwd_out_KM : ∀ x ∉ K_M, bwd x = x := fun x hx => by
    dsimp only [bwd]
    by_cases ho : x ∈ C.imgOpenBall
    · rw [ite_eq_left ho]
      obtain ⟨hx_src, hx_rad⟩ := (himgOpen_eq x).mp ho
      have hnotR : C.e x ∉ Metric.ball C.center R := fun hb =>
        hx ⟨C.e x, Metric.ball_subset_closedBall hb, C.e.left_inv hx_src⟩
      rw [hg_inv_id (C.e x) hnotR, C.e.left_inv hx_src]
    · exact ite_eq_right ho
  have hfwd_out_ball : ∀ x ∉ C.e.symm '' Metric.ball C.center R, fwd x = x := fun x hx => by
    dsimp only [fwd]
    by_cases ho : x ∈ C.imgOpenBall
    · rw [ite_eq_left ho]
      obtain ⟨hx_src, _⟩ := (himgOpen_eq x).mp ho
      have hnotR : C.e x ∉ Metric.ball C.center R := fun hb =>
        hx ⟨C.e x, hb, C.e.left_inv hx_src⟩
      rw [hg_id (C.e x) hnotR, C.e.left_inv hx_src]
    · exact ite_eq_right ho
  have hfwd_maps_open : ∀ x ∈ C.imgOpenBall, fwd x ∈ C.imgOpenBall := fun x hx => by
    obtain ⟨hx_src, hx_rad⟩ := (himgOpen_eq x).mp hx
    dsimp only [fwd]; rw [ite_eq_left hx]
    exact ⟨g (C.e x), hg_in_rad (C.e x) hx_rad, rfl⟩
  have hbwd_maps_open : ∀ x ∈ C.imgOpenBall, bwd x ∈ C.imgOpenBall := fun x hx => by
    obtain ⟨hx_src, hx_rad⟩ := (himgOpen_eq x).mp hx
    dsimp only [bwd]; rw [ite_eq_left hx]
    exact ⟨eG.symm (C.e x), hginv_in_rad (C.e x) hx_rad, rfl⟩
  have hleft : Function.LeftInverse bwd fwd := fun x => by
    by_cases hx : x ∈ C.imgOpenBall
    · have hfx := hfwd_maps_open x hx
      obtain ⟨hx_src, hx_rad⟩ := (himgOpen_eq x).mp hx
      have hgt : g (C.e x) ∈ C.e.target :=
        C.closedBall_subset_target (Metric.ball_subset_closedBall (hg_in_rad (C.e x) hx_rad))
      dsimp only [bwd, fwd]
      rw [ite_eq_left hx, ite_eq_left (by simpa [fwd, hx] using hfx), C.e.right_inv hgt]
      change C.e.symm (eG.symm (eG (C.e x))) = x
      rw [eG.symm_apply_apply, C.e.left_inv hx_src]
    · have hfx : fwd x = x := by dsimp only [fwd]; exact ite_eq_right hx
      rw [hfx]; dsimp only [bwd]; exact ite_eq_right hx
  have hright : Function.RightInverse bwd fwd := fun x => by
    by_cases hx : x ∈ C.imgOpenBall
    · have hbx := hbwd_maps_open x hx
      obtain ⟨hx_src, hx_rad⟩ := (himgOpen_eq x).mp hx
      have hgt : eG.symm (C.e x) ∈ C.e.target :=
        C.closedBall_subset_target (Metric.ball_subset_closedBall (hginv_in_rad (C.e x) hx_rad))
      dsimp only [fwd, bwd]
      rw [ite_eq_left hx, ite_eq_left (by simpa [bwd, hx] using hbx), C.e.right_inv hgt]
      change C.e.symm (eG (eG.symm (C.e x))) = x
      rw [eG.apply_symm_apply, C.e.left_inv hx_src]
    · have hbx : bwd x = x := by dsimp only [bwd]; exact ite_eq_right hx
      rw [hbx]; dsimp only [fwd]; exact ite_eq_right hx
  have hfwd_md : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ fwd := by
    intro x
    by_cases hx : x ∈ C.imgOpenBall
    · obtain ⟨hx_src, hx_rad⟩ := (himgOpen_eq x).mp hx
      have hgt : g (C.e x) ∈ C.e.target :=
        C.closedBall_subset_target (Metric.ball_subset_closedBall (hg_in_rad (C.e x) hx_rad))
      have hev : fwd =ᶠ[𝓝 x] (fun y => C.e.symm (g (C.e y))) :=
        Filter.eventually_of_mem (C.isOpen_imgOpenBall.mem_nhds hx) fun y hy => by
          dsimp only [fwd]; exact ite_eq_left hy
      have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ C.e x :=
        (contMDiffOn_of_mem_maximalAtlas C.e_mem_atlas).contMDiffAt (C.e.open_source.mem_nhds hx_src)
      have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ g (C.e x) := hg_cd.contMDiff.contMDiffAt
      have h3 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ C.e.symm (g (C.e x)) :=
        (contMDiffOn_symm_of_mem_maximalAtlas C.e_mem_atlas).contMDiffAt (C.e.open_target.mem_nhds hgt)
      exact (h3.comp x (h2.comp x h1)).congr_of_eventuallyEq hev
    · have hxNotKM : x ∉ K_M := fun h => hx (hKM_sub_open h)
      have hev : fwd =ᶠ[𝓝 x] id :=
        Filter.eventually_of_mem (hKM_closed.isOpen_compl.mem_nhds hxNotKM) hfwd_out_KM
      exact contMDiffAt_id.congr_of_eventuallyEq hev
  have hbwd_md : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ bwd := by
    intro x
    by_cases hx : x ∈ C.imgOpenBall
    · obtain ⟨hx_src, hx_rad⟩ := (himgOpen_eq x).mp hx
      have hgt : eG.symm (C.e x) ∈ C.e.target :=
        C.closedBall_subset_target (Metric.ball_subset_closedBall (hginv_in_rad (C.e x) hx_rad))
      have hev : bwd =ᶠ[𝓝 x] (fun y => C.e.symm (eG.symm (C.e y))) :=
        Filter.eventually_of_mem (C.isOpen_imgOpenBall.mem_nhds hx) fun y hy => by
          dsimp only [bwd]; exact ite_eq_left hy
      have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ C.e x :=
        (contMDiffOn_of_mem_maximalAtlas C.e_mem_atlas).contMDiffAt (C.e.open_source.mem_nhds hx_src)
      have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ eG.symm (C.e x) := hg_inv_cd.contMDiff.contMDiffAt
      have h3 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ C.e.symm (eG.symm (C.e x)) :=
        (contMDiffOn_symm_of_mem_maximalAtlas C.e_mem_atlas).contMDiffAt (C.e.open_target.mem_nhds hgt)
      exact (h3.comp x (h2.comp x h1)).congr_of_eventuallyEq hev
    · have hxNotKM : x ∉ K_M := fun h => hx (hKM_sub_open h)
      have hev : bwd =ᶠ[𝓝 x] id :=
        Filter.eventually_of_mem (hKM_closed.isOpen_compl.mem_nhds hxNotKM) hbwd_out_KM
      exact contMDiffAt_id.congr_of_eventuallyEq hev
  let φ : SmoothDiffeo4D M :=
    { toHomeomorph :=
        { toFun := fwd
          invFun := bwd
          left_inv := hleft
          right_inv := hright
          continuous_toFun := hfwd_md.continuous
          continuous_invFun := hbwd_md.continuous }
      contMDiff_fwd := hfwd_md
      contMDiff_bwd := hbwd_md }
  exact ⟨φ, fun x hx => by change fwd x = _; dsimp only [fwd]; exact ite_eq_left hx, hfwd_out_ball⟩

/-- **Global `SmoothDiffeo4D` Preserves Bijective Chart Differentials**:
Composing any `C^∞` map `F : Euc4 → M` with a global `SmoothDiffeo4D M` preserves `Bijective fderiv`. -/
lemma SmoothDiffeo4D.bijective_fderiv_comp
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (φ : SmoothDiffeo4D M) {F : Euc4 → M} {x : Euc4}
    (hF_md : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F x)
    (hF_bij : Function.Bijective (fderiv ℝ (chartAt Euc4 (F x) ∘ F) x)) :
    Function.Bijective (fderiv ℝ (chartAt Euc4 (φ (F x)) ∘ (φ ∘ F)) x) := by
  let e₁ := chartAt Euc4 (F x)
  let e₂ := chartAt Euc4 (φ (F x))
  let ψ : Euc4 → Euc4 := e₂ ∘ φ ∘ e₁.symm
  let ψ_inv : Euc4 → Euc4 := e₁ ∘ φ.toHomeomorph.symm ∘ e₂.symm
  have h1 : F x ∈ e₁.source := mem_chart_source Euc4 (F x)
  have h2 : φ (F x) ∈ e₂.source := mem_chart_source Euc4 (φ (F x))
  have hψ_cd : ContDiffAt ℝ ∞ ψ (e₁ (F x)) := by
    have hmd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ψ (e₁ (F x)) := by
      have ha : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₁.symm (e₁ (F x)) :=
        (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (F x))).contMDiffAt
          (e₁.open_target.mem_nhds (e₁.map_source h1))
      have hb : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ φ (e₁.symm (e₁ (F x))) :=
        φ.contMDiff_fwd.contMDiffAt
      have hc : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₂ (φ (e₁.symm (e₁ (F x)))) :=
        (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (φ (F x)))).contMDiffAt
          (e₂.open_source.mem_nhds (by rw [e₁.left_inv h1]; exact h2))
      exact hc.comp (e₁ (F x)) (hb.comp (e₁ (F x)) ha)
    exact contMDiffAt_iff_contDiffAt.mp hmd
  have hψinv_cd : ContDiffAt ℝ ∞ ψ_inv (e₂ (φ (F x))) := by
    have hmd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ψ_inv (e₂ (φ (F x))) := by
      have ha : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₂.symm (e₂ (φ (F x))) :=
        (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (φ (F x)))).contMDiffAt
          (e₂.open_target.mem_nhds (e₂.map_source h2))
      have hb : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ φ.toHomeomorph.symm (e₂.symm (e₂ (φ (F x)))) :=
        φ.contMDiff_bwd.contMDiffAt
      have hc : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₁ (φ.toHomeomorph.symm (e₂.symm (e₂ (φ (F x))))) :=
        (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (F x))).contMDiffAt
          (e₁.open_source.mem_nhds (by rw [e₂.left_inv h2]; simpa using h1))
      exact hc.comp (e₂ (φ (F x))) (hb.comp (e₂ (φ (F x))) ha)
    exact contMDiffAt_iff_contDiffAt.mp hmd
  have hψ_val : ψ (e₁ (F x)) = e₂ (φ (F x)) := by dsimp [ψ]; rw [e₁.left_inv h1]
  have hψ_bij : Function.Bijective (fderiv ℝ ψ (e₁ (F x))) := by
    have hev : ψ_inv ∘ ψ =ᶠ[𝓝 (e₁ (F x))] id := by
      have hU : IsOpen (e₁.target ∩ (φ ∘ e₁.symm) ⁻¹' e₂.source) :=
        (φ.continuous.comp_continuousOn e₁.continuousOn_symm).isOpen_inter_preimage e₁.open_target e₂.open_source
      filter_upwards [hU.mem_nhds ⟨e₁.map_source h1, by change φ (e₁.symm (e₁ (F x))) ∈ e₂.source; rwa [e₁.left_inv h1]⟩] with u hu
      dsimp only [Function.comp_def, ψ_inv, ψ, id]
      have h2u : φ (e₁.symm u) ∈ e₂.source := hu.2
      rw [e₂.left_inv h2u]
      change e₁ (φ.toHomeomorph.symm (φ (e₁.symm u))) = u
      rw [φ.toHomeomorph.symm_apply_apply, e₁.right_inv hu.1]
    have hcomp := fderiv_comp (e₁ (F x))
      (hψ_val ▸ hψinv_cd.differentiableAt (by simp)) (hψ_cd.differentiableAt (by simp))
    rw [hev.fderiv_eq, fderiv_id] at hcomp
    have hinj : Function.Injective (fderiv ℝ ψ (e₁ (F x))) := fun a b hab => by
      have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hcomp
      have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hcomp
      calc a = (fderiv ℝ ψ_inv (ψ (e₁ (F x)))) ((fderiv ℝ ψ (e₁ (F x))) a) := by simpa using ha
        _ = (fderiv ℝ ψ_inv (ψ (e₁ (F x)))) ((fderiv ℝ ψ (e₁ (F x))) b) := by rw [hab]
        _ = b := by simpa using hb.symm
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hF_cd : ContDiffAt ℝ ∞ (e₁ ∘ F) x :=
    contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (F x))).contMDiffAt
        (e₁.open_source.mem_nhds h1)).comp x hF_md)
  have hev_F : (e₂ ∘ (φ ∘ F)) =ᶠ[𝓝 x] (ψ ∘ (e₁ ∘ F)) := by
    filter_upwards [hF_md.continuousAt.preimage_mem_nhds (e₁.open_source.mem_nhds h1)] with y hy
    dsimp only [Function.comp_def, ψ]; rw [e₁.left_inv hy]
  rw [hev_F.fderiv_eq,
    fderiv_comp x (hψ_cd.differentiableAt (by simp)) (hF_cd.differentiableAt (by simp))]
  exact hψ_bij.comp hF_bij

/-- Retag a `SmoothCap4D` along pointwise equality of `b.map`. -/
def SmoothCap4D.retagBoundary
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b₁ b₂ : FramedDiskBoundary M K}
    (hb : ∀ p, b₁.map p = b₂.map p) (C : SmoothCap4D b₁) :
    SmoothCap4D b₂ where
  disc := C.disc.retagBoundary hb
  bij_fderiv := C.bij_fderiv
  open_disj_bdy := by
    have hr : Set.range b₂.map = Set.range b₁.map := by
      ext y; simp only [Set.mem_range]; constructor
      · rintro ⟨p, rfl⟩; exact ⟨p, hb p⟩
      · rintro ⟨p, rfl⟩; exact ⟨p, (hb p).symm⟩
    rw [hr]; exact C.open_disj_bdy

/-- Push forward a `SmoothCap4D b` by a global `SmoothDiffeo4D M`. -/
def SmoothCap4D.mapDiffeo
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (φ : SmoothDiffeo4D M) {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) (hK : Disjoint (φ '' Set.range C.disc.framing) K) :
    SmoothCap4D (b.mapDiffeo φ (hK.mono_left (Set.image_mono (by
      rintro _ ⟨p, rfl⟩; exact ⟨p.1, C.disc.agrees_boundary p⟩)))) where
  disc := C.disc.mapDiffeo φ hK
  bij_fderiv := fun p =>
    φ.bijective_fderiv_comp C.disc.contMDiff_extMap.contMDiffAt (C.bij_fderiv p)
  open_disj_bdy := by
    change Disjoint ((φ ∘ C.disc.framing) '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (Set.range (φ ∘ b.map))
    rw [Set.image_comp, Set.range_comp]
    exact Set.disjoint_image_of_injective φ.injective C.open_disj_bdy

/-- Push forward a `SmoothCap4D b` by a `SmoothDiffeo4D M` fixing `Set.range b.map` pointwise. -/
def SmoothCap4D.mapDiffeoRel
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (φ : SmoothDiffeo4D M) {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) (hK : Disjoint (φ '' Set.range C.disc.framing) K)
    (hfix : ∀ p : attachingRegion, φ (b.map p) = b.map p) :
    SmoothCap4D b :=
  (C.mapDiffeo φ hK).retagBoundary hfix

/-- Retag a `SmoothModelSurfaceStage4D` along pointwise equality of `b.map`. -/
def SmoothModelSurfaceStage4D.retagBoundary
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b₁ b₂ : FramedDiskBoundary M K}
    (hb : ∀ p, b₁.map p = b₂.map p) (S : SmoothModelSurfaceStage4D b₁) :
    SmoothModelSurfaceStage4D b₂ where
  toThickened := S.toThickened.retagBoundary hb
  genus_pos := S.genus_pos
  baseMap := S.baseMap
  baseOpenDom := S.baseOpenDom
  isOpen_baseOpenDom := S.isOpen_baseOpenDom
  contMDiffOn_baseMap := S.contMDiffOn_baseMap
  bij_fderiv_baseMap := S.bij_fderiv_baseMap
  base_subset_dom := S.base_subset_dom
  injOn_base := S.injOn_base
  agrees_b := fun p => (S.agrees_b p).trans (hb p)
  torusMap := S.torusMap
  torusOpenDom := S.torusOpenDom
  isOpen_torusOpenDom := S.isOpen_torusOpenDom
  contMDiffOn_torusMap := S.contMDiffOn_torusMap
  bij_fderiv_torusMap := S.bij_fderiv_torusMap
  torus_subset_dom := S.torus_subset_dom
  injOn_torus := S.injOn_torus
  torus_pw_disjoint := S.torus_pw_disjoint
  seamParam := S.seamParam
  seam_glue := S.seam_glue
  base_inter_torus := S.base_inter_torus
  thickening_eq := S.thickening_eq
  intSet_eq := S.intSet_eq
  coreSurface_eq := S.coreSurface_eq
  basisA_subset_bdry := S.basisA_subset_bdry
  basisB_subset_bdry := S.basisB_subset_bdry
  basisA_eq := S.basisA_eq
  basisB_eq := S.basisB_eq

/-- Push forward a `SmoothModelSurfaceStage4D b` by a global `SmoothDiffeo4D M`. -/
def SmoothModelSurfaceStage4D.mapDiffeo
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (φ : SmoothDiffeo4D M) {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b)
    (hK : Disjoint (φ '' S.toThickened.thickening) K) :
    SmoothModelSurfaceStage4D
      (b.mapDiffeo φ (hK.mono_left (Set.image_mono S.toThickened.bdry_subset))) where
  toThickened := S.toThickened.mapDiffeo φ hK
  genus_pos := S.genus_pos
  baseMap := φ ∘ S.baseMap
  baseOpenDom := S.baseOpenDom
  isOpen_baseOpenDom := S.isOpen_baseOpenDom
  contMDiffOn_baseMap := φ.contMDiff_fwd.comp_contMDiffOn S.contMDiffOn_baseMap
  bij_fderiv_baseMap := fun x hx =>
    φ.bijective_fderiv_comp (S.contMDiffOn_baseMap.contMDiffAt (S.isOpen_baseOpenDom.mem_nhds hx))
      (S.bij_fderiv_baseMap x hx)
  base_subset_dom := S.base_subset_dom
  injOn_base := fun x hx y hy hxy => S.injOn_base hx hy (φ.injective hxy)
  agrees_b := fun p => congrArg φ (S.agrees_b p)
  torusMap := fun j => φ ∘ S.torusMap j
  torusOpenDom := S.torusOpenDom
  isOpen_torusOpenDom := S.isOpen_torusOpenDom
  contMDiffOn_torusMap := fun j => φ.contMDiff_fwd.comp_contMDiffOn (S.contMDiffOn_torusMap j)
  bij_fderiv_torusMap := fun j x hx =>
    φ.bijective_fderiv_comp ((S.contMDiffOn_torusMap j).contMDiffAt ((S.isOpen_torusOpenDom j).mem_nhds hx))
      (S.bij_fderiv_torusMap j x hx)
  torus_subset_dom := S.torus_subset_dom
  injOn_torus := fun j x hx y hy hxy => S.injOn_torus j hx hy (φ.injective hxy)
  torus_pw_disjoint := fun j₁ j₂ hne => by
    simp only [Set.image_comp]
    exact Set.disjoint_image_of_injective φ.injective (S.torus_pw_disjoint hne)
  seamParam := S.seamParam
  seam_glue := fun j p => congrArg φ (S.seam_glue j p)
  base_inter_torus := fun j => by
    dsimp only [ThickenedSurface4D.mapDiffeo]
    simp only [Set.image_comp]
    rw [← Set.image_inter φ.injective, S.base_inter_torus j]
  thickening_eq := by
    dsimp only [ThickenedSurface4D.mapDiffeo]
    rw [S.thickening_eq, Set.image_union, Set.image_iUnion]
    simp only [Set.image_comp]
  intSet_eq := by
    dsimp only [ThickenedSurface4D.mapDiffeo]
    rw [S.intSet_eq, Set.image_union, Set.image_union, Set.image_iUnion, Set.image_iUnion]
    simp only [Set.image_comp]
  coreSurface_eq := by
    dsimp only [ThickenedSurface4D.mapDiffeo]
    rw [S.coreSurface_eq, Set.image_union, Set.image_iUnion]
    simp only [Set.image_comp]
  basisA_subset_bdry := fun j => by
    dsimp only [ThickenedSurface4D.mapDiffeo, FramedDiskBoundary.mapDiffeo]
    rw [Set.range_comp, Set.image_comp, ← Set.image_sdiff φ.injective]
    exact Set.image_mono (S.basisA_subset_bdry j)
  basisB_subset_bdry := fun j => by
    dsimp only [ThickenedSurface4D.mapDiffeo, FramedDiskBoundary.mapDiffeo]
    rw [Set.range_comp, Set.image_comp, ← Set.image_sdiff φ.injective]
    exact Set.image_mono (S.basisB_subset_bdry j)
  basisA_eq := fun j p => congrArg φ (S.basisA_eq j p)
  basisB_eq := fun j p => congrArg φ (S.basisB_eq j p)

/-- Retag a `SmoothModelGrope4D b h` along pointwise equality of `b.map`. -/
def SmoothModelGrope4D.retagBoundary
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {h : ℕ} {b₁ b₂ : FramedDiskBoundary M K}
    (hb : ∀ p, b₁.map p = b₂.map p) (G : SmoothModelGrope4D b₁ h) : SmoothModelGrope4D b₂ h :=
  match h, G with
  | 0, C => SmoothCap4D.retagBoundary hb C
  | _ + 1, G =>
    { stage := G.stage.retagBoundary hb
      childA := G.childA
      childB := G.childB
      childA_inter_stage := G.childA_inter_stage
      childB_inter_stage := G.childB_inter_stage
      child_body_pw := G.child_body_pw
      child_openCaps_disj_body := G.child_openCaps_disj_body }

lemma SmoothModelGrope4D.retagBoundary_carriers
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {h : ℕ} {b₁ b₂ : FramedDiskBoundary M K}
    (hb : ∀ p, b₁.map p = b₂.map p) (G : SmoothModelGrope4D b₁ h) :
    SmoothModelGrope4D.bodyCarrier (G.retagBoundary hb) = SmoothModelGrope4D.bodyCarrier G ∧
    SmoothModelGrope4D.capsCarrier (G.retagBoundary hb) = SmoothModelGrope4D.capsCarrier G ∧
    SmoothModelGrope4D.openCapsCarrier (G.retagBoundary hb) = SmoothModelGrope4D.openCapsCarrier G := by
  cases h with
  | zero =>
    refine ⟨?_, rfl, rfl⟩
    change Set.range b₂.map = Set.range b₁.map
    ext y; simp only [Set.mem_range]; constructor
    · rintro ⟨p, rfl⟩; exact ⟨p, hb p⟩
    · rintro ⟨p, rfl⟩; exact ⟨p, (hb p).symm⟩
  | succ h' =>
    exact ⟨rfl, rfl, rfl⟩

/-- Push forward an arbitrary-height `SmoothModelGrope4D b h` by a global `SmoothDiffeo4D M`,
preserving all carrier sets functorially! -/
def SmoothModelGrope4D.mapDiffeoWithCarriers
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (φ : SmoothDiffeo4D M) :
    ∀ {h : ℕ} {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b h)
      (hK : Disjoint (φ '' SmoothModelGrope4D.carrier G) K),
      { G' : SmoothModelGrope4D
          (b.mapDiffeo φ (hK.mono_left (Set.image_mono
            ((SmoothModelGrope4D.bdry_subset_bodyCarrier G).trans subset_union_left)))) h //
        SmoothModelGrope4D.bodyCarrier G' = φ '' SmoothModelGrope4D.bodyCarrier G ∧
        SmoothModelGrope4D.capsCarrier G' = φ '' SmoothModelGrope4D.capsCarrier G ∧
        SmoothModelGrope4D.openCapsCarrier G' = φ '' SmoothModelGrope4D.openCapsCarrier G }
  | 0, b, C, hK =>
    let hK_cap : Disjoint (φ '' Set.range C.disc.framing) K :=
      hK.mono_left (Set.image_mono subset_union_right)
    let C' := (C.mapDiffeo φ hK_cap).retagBoundary (fun _ => rfl)
    ⟨C', by
      refine ⟨?_, ?_, ?_⟩
      · change Set.range (φ ∘ b.map) = φ '' Set.range b.map; rw [Set.range_comp]
      · change Set.range (φ ∘ C.disc.framing) = φ '' Set.range C.disc.framing; rw [Set.range_comp]
      · change (φ ∘ C.disc.framing) '' _ = φ '' (C.disc.framing '' _); rw [Set.image_comp]⟩
  | h + 1, b, G, hK =>
    let hK_st : Disjoint (φ '' G.stage.toThickened.thickening) K :=
      hK.mono_left (Set.image_mono ((subset_union_left.trans subset_union_left).trans subset_union_left))
    let st' := (G.stage.mapDiffeo φ hK_st).retagBoundary (fun _ => rfl)
    let subA : ∀ j : Fin G.stage.toThickened.genus,
        { G' : SmoothModelGrope4D (st'.toThickened.basisA j) h //
          SmoothModelGrope4D.bodyCarrier G' = φ '' SmoothModelGrope4D.bodyCarrier (G.childA j) ∧
          SmoothModelGrope4D.capsCarrier G' = φ '' SmoothModelGrope4D.capsCarrier (G.childA j) ∧
          SmoothModelGrope4D.openCapsCarrier G' = φ '' SmoothModelGrope4D.openCapsCarrier (G.childA j) } := fun j =>
      let hKj : Disjoint (φ '' SmoothModelGrope4D.carrier (G.childA j)) K :=
        hK.mono_left (Set.image_mono (union_subset
          ((subset_iUnion (fun j' => SmoothModelGrope4D.bodyCarrier (G.childA j')) j).trans
            ((subset_union_right.trans subset_union_left).trans subset_union_left))
          ((subset_iUnion (fun j' => SmoothModelGrope4D.capsCarrier (G.childA j')) j).trans
            (subset_union_left.trans subset_union_right))))
      let res := SmoothModelGrope4D.mapDiffeoWithCarriers φ (G.childA j) hKj
      ⟨res.1.retagBoundary (fun _ => rfl),
        by
          have hr := SmoothModelGrope4D.retagBoundary_carriers (fun _ => rfl) res.1
          exact ⟨hr.1.trans res.2.1, hr.2.1.trans res.2.2.1, hr.2.2.trans res.2.2.2⟩⟩
    let subB : ∀ j : Fin G.stage.toThickened.genus,
        { G' : SmoothModelGrope4D (st'.toThickened.basisB j) h //
          SmoothModelGrope4D.bodyCarrier G' = φ '' SmoothModelGrope4D.bodyCarrier (G.childB j) ∧
          SmoothModelGrope4D.capsCarrier G' = φ '' SmoothModelGrope4D.capsCarrier (G.childB j) ∧
          SmoothModelGrope4D.openCapsCarrier G' = φ '' SmoothModelGrope4D.openCapsCarrier (G.childB j) } := fun j =>
      let hKj : Disjoint (φ '' SmoothModelGrope4D.carrier (G.childB j)) K :=
        hK.mono_left (Set.image_mono (union_subset
          ((subset_iUnion (fun j' => SmoothModelGrope4D.bodyCarrier (G.childB j')) j).trans
            (subset_union_right.trans subset_union_left))
          ((subset_iUnion (fun j' => SmoothModelGrope4D.capsCarrier (G.childB j')) j).trans
            (subset_union_right.trans subset_union_right))))
      let res := SmoothModelGrope4D.mapDiffeoWithCarriers φ (G.childB j) hKj
      ⟨res.1.retagBoundary (fun _ => rfl),
        by
          have hr := SmoothModelGrope4D.retagBoundary_carriers (fun _ => rfl) res.1
          exact ⟨hr.1.trans res.2.1, hr.2.1.trans res.2.2.1, hr.2.2.trans res.2.2.2⟩⟩
    let G' : SmoothModelGrope4D
        (b.mapDiffeo φ (hK.mono_left (Set.image_mono
          ((SmoothModelGrope4D.bdry_subset_bodyCarrier G).trans subset_union_left)))) (h + 1) :=
      { stage := st'
        childA := fun j => (subA j).1
        childB := fun j => (subB j).1
        childA_inter_stage := fun j => by
          change SmoothModelGrope4D.bodyCarrier (subA j).1 ∩ (φ '' G.stage.toThickened.thickening) =
            Set.range (φ ∘ (G.stage.toThickened.basisA j).map)
          rw [(subA j).2.1, ← Set.image_inter φ.injective, G.childA_inter_stage j, Set.range_comp]
        childB_inter_stage := fun j => by
          change SmoothModelGrope4D.bodyCarrier (subB j).1 ∩ (φ '' G.stage.toThickened.thickening) =
            Set.range (φ ∘ (G.stage.toThickened.basisB j).map)
          rw [(subB j).2.1, ← Set.image_inter φ.injective, G.childB_inter_stage j, Set.range_comp]
        child_body_pw := fun x y hxy => by
          have hdisj := G.child_body_pw hxy
          rcases x with j₁ | j₁ <;> rcases y with j₂ | j₂ <;>
            simp only [Sum.elim_inl, Sum.elim_inr] at hdisj ⊢
          · change Disjoint (SmoothModelGrope4D.bodyCarrier (subA j₁).1) (SmoothModelGrope4D.bodyCarrier (subA j₂).1)
            rw [(subA j₁).2.1, (subA j₂).2.1]; exact Set.disjoint_image_of_injective φ.injective hdisj
          · change Disjoint (SmoothModelGrope4D.bodyCarrier (subA j₁).1) (SmoothModelGrope4D.bodyCarrier (subB j₂).1)
            rw [(subA j₁).2.1, (subB j₂).2.1]; exact Set.disjoint_image_of_injective φ.injective hdisj
          · change Disjoint (SmoothModelGrope4D.bodyCarrier (subB j₁).1) (SmoothModelGrope4D.bodyCarrier (subA j₂).1)
            rw [(subB j₁).2.1, (subA j₂).2.1]; exact Set.disjoint_image_of_injective φ.injective hdisj
          · change Disjoint (SmoothModelGrope4D.bodyCarrier (subB j₁).1) (SmoothModelGrope4D.bodyCarrier (subB j₂).1)
            rw [(subB j₁).2.1, (subB j₂).2.1]; exact Set.disjoint_image_of_injective φ.injective hdisj
        child_openCaps_disj_body := fun x => by
          have hdisj := G.child_openCaps_disj_body x
          have hbody : st'.toThickened.thickening ∪ (⋃ j, SmoothModelGrope4D.bodyCarrier (subA j).1) ∪
              (⋃ j, SmoothModelGrope4D.bodyCarrier (subB j).1) =
              φ '' (G.stage.toThickened.thickening ∪ (⋃ j, SmoothModelGrope4D.bodyCarrier (G.childA j)) ∪
                (⋃ j, SmoothModelGrope4D.bodyCarrier (G.childB j))) := by
            change (φ '' G.stage.toThickened.thickening) ∪ (⋃ j, SmoothModelGrope4D.bodyCarrier (subA j).1) ∪
                (⋃ j, SmoothModelGrope4D.bodyCarrier (subB j).1) = _
            simp only [fun j => (subA j).2.1, fun j => (subB j).2.1, Set.image_union, Set.image_iUnion]
          cases x with
          | inl j =>
            simp only [Sum.elim_inl] at hdisj ⊢
            change Disjoint (SmoothModelGrope4D.openCapsCarrier (subA j).1)
              (st'.toThickened.thickening ∪ (⋃ j, SmoothModelGrope4D.bodyCarrier (subA j).1) ∪
                (⋃ j, SmoothModelGrope4D.bodyCarrier (subB j).1))
            rw [hbody, (subA j).2.2.2]; exact Set.disjoint_image_of_injective φ.injective hdisj
          | inr j =>
            simp only [Sum.elim_inr] at hdisj ⊢
            change Disjoint (SmoothModelGrope4D.openCapsCarrier (subB j).1)
              (st'.toThickened.thickening ∪ (⋃ j, SmoothModelGrope4D.bodyCarrier (subA j).1) ∪
                (⋃ j, SmoothModelGrope4D.bodyCarrier (subB j).1))
            rw [hbody, (subB j).2.2.2]; exact Set.disjoint_image_of_injective φ.injective hdisj }
    ⟨G', by
      refine ⟨?_, ?_, ?_⟩
      · change (φ '' G.stage.toThickened.thickening) ∪ (⋃ j, SmoothModelGrope4D.bodyCarrier (subA j).1) ∪
          (⋃ j, SmoothModelGrope4D.bodyCarrier (subB j).1) =
          φ '' (G.stage.toThickened.thickening ∪ (⋃ j, SmoothModelGrope4D.bodyCarrier (G.childA j)) ∪
            (⋃ j, SmoothModelGrope4D.bodyCarrier (G.childB j)))
        simp only [fun j => (subA j).2.1, fun j => (subB j).2.1, Set.image_union, Set.image_iUnion]
      · change (⋃ j, SmoothModelGrope4D.capsCarrier (subA j).1) ∪ (⋃ j, SmoothModelGrope4D.capsCarrier (subB j).1) =
          φ '' ((⋃ j, SmoothModelGrope4D.capsCarrier (G.childA j)) ∪ (⋃ j, SmoothModelGrope4D.capsCarrier (G.childB j)))
        simp only [fun j => (subA j).2.2.1, fun j => (subB j).2.2.1, Set.image_union, Set.image_iUnion]
      · change (⋃ j, SmoothModelGrope4D.openCapsCarrier (subA j).1) ∪ (⋃ j, SmoothModelGrope4D.openCapsCarrier (subB j).1) =
          φ '' ((⋃ j, SmoothModelGrope4D.openCapsCarrier (G.childA j)) ∪ (⋃ j, SmoothModelGrope4D.openCapsCarrier (G.childB j)))
        simp only [fun j => (subA j).2.2.2, fun j => (subB j).2.2.2, Set.image_union, Set.image_iUnion]⟩

end LinkingAnnulusIntersectionsAndDiffeoPushforward

/-! ### Section 1.4 — Smooth Cap Seam Replacement (`replaceDiscAlongSeam`) & 2D Disc-Moving Diffeomorphisms -/

section CapSeamReplacementAndDiscMoving2D

/-- Affine 4D disc-rescaling map `(u, v) ↦ (u₀ + δ₀ • u, v)` embedding `StandardHandle` onto
`closedBall u₀ δ₀ × D²`. -/
def affDisc4D (u₀ : Euc2) (δ₀ : ℝ) (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 (u₀ + δ₀ • (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)

/-- Inverse of `affDisc4D u₀ δ₀` when `δ₀ ≠ 0`. -/
def affDisc4DInv (u₀ : Euc2) (δ₀ : ℝ) (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 (δ₀⁻¹ • ((euc4ToEuc2Prod z).1 - u₀), (euc4ToEuc2Prod z).2)

lemma contDiff_affDisc4D (u₀ : Euc2) (δ₀ : ℝ) : ContDiff ℝ ∞ (affDisc4D u₀ δ₀) := by
  have h1 : ContDiff ℝ ∞ (fun z : Euc4 => u₀ + δ₀ • euc4FstCLM z) :=
    contDiff_const.add (euc4FstCLM.contDiff.const_smul δ₀)
  exact euc2ProdToEuc4CLM.contDiff.comp (h1.prodMk euc4SndCLM.contDiff)

lemma contDiff_affDisc4DInv (u₀ : Euc2) (δ₀ : ℝ) : ContDiff ℝ ∞ (affDisc4DInv u₀ δ₀) := by
  have h1 : ContDiff ℝ ∞ (fun z : Euc4 => δ₀⁻¹ • (euc4FstCLM z - u₀)) :=
    (euc4FstCLM.contDiff.sub contDiff_const).const_smul δ₀⁻¹
  exact euc2ProdToEuc4CLM.contDiff.comp (h1.prodMk euc4SndCLM.contDiff)

lemma affDisc4D_leftInv (u₀ : Euc2) {δ₀ : ℝ} (hδ₀ : δ₀ ≠ 0) (z : Euc4) :
    affDisc4DInv u₀ δ₀ (affDisc4D u₀ δ₀ z) = z := by
  unfold affDisc4DInv affDisc4D
  rw [euc4ToEuc2Prod_euc2ProdToEuc4, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hδ₀, one_smul]
  exact euc2ProdToEuc4_euc4ToEuc2Prod z

lemma affDisc4D_rightInv (u₀ : Euc2) {δ₀ : ℝ} (hδ₀ : δ₀ ≠ 0) (z : Euc4) :
    affDisc4D u₀ δ₀ (affDisc4DInv u₀ δ₀ z) = z := by
  unfold affDisc4D affDisc4DInv
  rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, mul_inv_cancel₀ hδ₀, one_smul, add_sub_cancel]
  exact euc2ProdToEuc4_euc4ToEuc2Prod z

lemma affDisc4D_bijective_fderiv (u₀ : Euc2) {δ₀ : ℝ} (hδ₀ : δ₀ ≠ 0) (z : Euc4) :
    Function.Bijective (fderiv ℝ (affDisc4D u₀ δ₀) z) := by
  have hcomp : affDisc4DInv u₀ δ₀ ∘ affDisc4D u₀ δ₀ = id := funext (affDisc4D_leftInv u₀ hδ₀)
  have hfd : (fderiv ℝ (affDisc4DInv u₀ δ₀) (affDisc4D u₀ δ₀ z)).comp (fderiv ℝ (affDisc4D u₀ δ₀) z) =
      ContinuousLinearMap.id ℝ Euc4 := by
    rw [← fderiv_comp z ((contDiff_affDisc4DInv u₀ δ₀).differentiable (by simp) _)
      ((contDiff_affDisc4D u₀ δ₀).differentiable (by simp) _), hcomp, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ (affDisc4D u₀ δ₀) z) := fun a b hab => by
    have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hfd
    have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hfd
    calc a = (fderiv ℝ (affDisc4DInv u₀ δ₀) (affDisc4D u₀ δ₀ z)) ((fderiv ℝ (affDisc4D u₀ δ₀) z) a) := by simpa using ha.symm
      _ = (fderiv ℝ (affDisc4DInv u₀ δ₀) (affDisc4D u₀ δ₀ z)) ((fderiv ℝ (affDisc4D u₀ δ₀) z) b) := by rw [hab]
      _ = b := by simpa using hb
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

lemma affDisc4DInv_bijective_fderiv (u₀ : Euc2) {δ₀ : ℝ} (hδ₀ : δ₀ ≠ 0) (z : Euc4) :
    Function.Bijective (fderiv ℝ (affDisc4DInv u₀ δ₀) z) := by
  have hcomp : affDisc4D u₀ δ₀ ∘ affDisc4DInv u₀ δ₀ = id := funext (affDisc4D_rightInv u₀ hδ₀)
  have hfd : (fderiv ℝ (affDisc4D u₀ δ₀) (affDisc4DInv u₀ δ₀ z)).comp (fderiv ℝ (affDisc4DInv u₀ δ₀) z) =
      ContinuousLinearMap.id ℝ Euc4 := by
    rw [← fderiv_comp z ((contDiff_affDisc4D u₀ δ₀).differentiable (by simp) _)
      ((contDiff_affDisc4DInv u₀ δ₀).differentiable (by simp) _), hcomp, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ (affDisc4DInv u₀ δ₀) z) := fun a b hab => by
    have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hfd
    have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hfd
    calc a = (fderiv ℝ (affDisc4D u₀ δ₀) (affDisc4DInv u₀ δ₀ z)) ((fderiv ℝ (affDisc4DInv u₀ δ₀) z) a) := by simpa using ha.symm
      _ = (fderiv ℝ (affDisc4D u₀ δ₀) (affDisc4DInv u₀ δ₀ z)) ((fderiv ℝ (affDisc4DInv u₀ δ₀) z) b) := by rw [hab]
      _ = b := by simpa using hb
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- **Smooth Interior Disc Replacement Along a Framed Seam (`SmoothCap4D.replaceDiscAlongSeam`)**:
Given a `SmoothCap4D b`, an interior sub-disc `closedBall u₀ δ₀ × D² ⊂ OpenD2 × D²` (`‖u₀‖ + 2 * δ₀ < 1`),
and ANY smooth immersion `F_in` on an open `Uin ⊇ handleToEuc4 '' StandardHandle` matching
`C.disc.extMap ∘ affDisc4D u₀ δ₀` along `∂D² × D²` whose open interior is disjoint from the outer
seam collar of `C` and from `Set.range b.map`, glues `F_in` smoothly into `C` via
`glueSmooth4DAlongSeam` to produce a new `C' : SmoothCap4D b` agreeing with `C` outside
`ball u₀ ((3 / 2) * δ₀)` and with `F_in ∘ affDisc4DInv u₀ δ₀` inside `closedBall u₀ ((1 - δ) * δ₀)`! -/
theorem SmoothCap4D.replaceDiscAlongSeam
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    {u₀ : Euc2} {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hu₀ : ‖u₀‖ + 2 * δ₀ < 1)
    {Uin : Set Euc4} {Vseam : Set M} {F_in : Euc4 → M}
    (hUin_open : IsOpen Uin) (hVseam_open : IsOpen Vseam)
    (hIn_sub : {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ Uin)
    (hC_inj_collar : Set.InjOn C.disc.extMap
      {z : Euc4 | δ₀ ≤ ‖(euc4ToEuc2Prod z).1 - u₀‖ ∧ ‖(euc4ToEuc2Prod z).1 - u₀‖ ≤ (3 / 2 : ℝ) * δ₀ ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1})
    (hFin_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_in Uin)
    (hFin_bij : ∀ z ∈ Uin, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_in z) ∘ F_in) z))
    (hAgree : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      F_in z = C.disc.extMap (affDisc4D u₀ δ₀ z))
    (hDisj_collar : Disjoint
      (F_in '' {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1})
      (C.disc.extMap '' {z : Euc4 | δ₀ ≤ ‖(euc4ToEuc2Prod z).1 - u₀‖ ∧
        ‖(euc4ToEuc2Prod z).1 - u₀‖ ≤ (3 / 2 : ℝ) * δ₀ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}))
    (hFin_K : Disjoint (F_in '' {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) K)
    (hFin_bdy : Disjoint (F_in '' {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1})
      (Set.range b.map))
    (hSeam_V : C.disc.extMap '' {z : Euc4 | ‖(euc4ToEuc2Prod z).1 - u₀‖ = δ₀ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ Vseam)
    (hV_K : Disjoint Vseam K) (hV_bdy : Disjoint Vseam (Set.range b.map)) :
    ∃ (δ : ℝ) (C' : SmoothCap4D b),
      0 < δ ∧ δ ≤ 1 / 8 ∧
      (∀ p : StandardHandle, (5 / 4 : ℝ) * δ₀ ≤ ‖(p.1 : Euc2) - u₀‖ →
        C'.disc.framing p = C.disc.framing p) ∧
      (∀ p : StandardHandle, ‖(p.1 : Euc2) - u₀‖ ≤ (1 - δ) * δ₀ →
        C'.disc.framing p = F_in (affDisc4DInv u₀ δ₀ (handleToEuc4 p))) ∧
      Set.range C'.disc.framing ⊆
        (C.disc.framing '' {p : StandardHandle | δ₀ ≤ ‖(p.1 : Euc2) - u₀‖}) ∪
        Vseam ∪
        (F_in '' {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) := by
  classical
  let F_out : Euc4 → M := C.disc.extMap ∘ affDisc4D u₀ δ₀
  let K_out : Set Euc4 := {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
    ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
  have haff_mem_handle : ∀ z ∈ K_out, ∃ p : StandardHandle, affDisc4D u₀ δ₀ z = handleToEuc4 p := by
    intro z hz
    have hnorm_u : ‖u₀ + δ₀ • (euc4ToEuc2Prod z).1‖ ≤ 1 := by
      calc ‖u₀ + δ₀ • (euc4ToEuc2Prod z).1‖
          ≤ ‖u₀‖ + ‖δ₀ • (euc4ToEuc2Prod z).1‖ := norm_add_le _ _
        _ = ‖u₀‖ + δ₀ * ‖(euc4ToEuc2Prod z).1‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ₀]
        _ ≤ ‖u₀‖ + δ₀ * (3 / 2) := by nlinarith [hz.2.1]
        _ ≤ 1 := by linarith
    refine ⟨(⟨u₀ + δ₀ • (euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hnorm_u⟩,
      ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hz.2.2⟩), rfl⟩
  -- Open neighborhood of `K_out` where `C.disc.extMap` has bijective `fderiv`!
  let U_C_bij : Set Euc4 := {z : Euc4 | Function.Bijective
    (fderiv ℝ (chartAt Euc4 (C.disc.extMap z) ∘ C.disc.extMap) z)}
  have hUC_open : ∃ U₀ : Set Euc4, IsOpen U₀ ∧
      handleToEuc4 '' (Set.univ : Set StandardHandle) ⊆ U₀ ∧
      ∀ z ∈ U₀, Function.Bijective (fderiv ℝ (chartAt Euc4 (C.disc.extMap z) ∘ C.disc.extMap) z) := by
    have hpt : ∀ p : StandardHandle, ∃ V : Set Euc4, IsOpen V ∧ handleToEuc4 p ∈ V ∧
        ∀ z ∈ V, Function.Bijective (fderiv ℝ (chartAt Euc4 (C.disc.extMap z) ∘ C.disc.extMap) z) := by
      intro p
      let z₀ := handleToEuc4 p
      let e := chartAt Euc4 (C.disc.extMap z₀)
      have hz₀_src : C.disc.extMap z₀ ∈ e.source := mem_chart_source Euc4 _
      let V₀ : Set Euc4 := C.disc.extMap ⁻¹' e.source
      have hV₀_open : IsOpen V₀ := e.open_source.preimage C.disc.contMDiff_extMap.continuous
      have hcd : ContDiffOn ℝ ∞ (e ∘ C.disc.extMap) V₀ :=
        contMDiffOn_iff_contDiffOn.mp
          ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).comp
            C.disc.contMDiff_extMap.contMDiffOn (fun _ hx => hx))
      have hdet_cont : ContinuousOn (fun z => LinearMap.det (fderiv ℝ (e ∘ C.disc.extMap) z).toLinearMap) V₀ := by
        have hfd_cont : ContinuousOn (fderiv ℝ (e ∘ C.disc.extMap)) V₀ :=
          hcd.continuousOn_fderiv_of_isOpen hV₀_open (by simp)
        have hmat : Continuous (fun L : Euc4 →L[ℝ] Euc4 =>
            Matrix.det (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
              (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis L.toLinearMap)) := by
          refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
          have heval : Continuous (fun L : Euc4 →L[ℝ] Euc4 =>
              (L ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis j)) i) :=
            (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (ContinuousLinearMap.apply ℝ Euc4 _).continuous
          simpa [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_repr] using heval
        have hEq : (fun z => LinearMap.det (fderiv ℝ (e ∘ C.disc.extMap) z).toLinearMap) =
            (fun L : Euc4 →L[ℝ] Euc4 =>
              Matrix.det (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
                (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis L.toLinearMap)) ∘ (fderiv ℝ (e ∘ C.disc.extMap)) := by
          funext z; exact (LinearMap.det_toMatrix _ _).symm
        rw [hEq]; exact hmat.comp_continuousOn hfd_cont
      let V : Set Euc4 := V₀ ∩ {z | LinearMap.det (fderiv ℝ (e ∘ C.disc.extMap) z).toLinearMap ≠ 0}
      refine ⟨V, hdet_cont.isOpen_inter_preimage hV₀_open isOpen_ne, ⟨hz₀_src, ?_⟩, fun z hz => ?_⟩
      · let eqv := LinearEquiv.ofBijective (fderiv ℝ (e ∘ C.disc.extMap) z₀).toLinearMap (C.bij_fderiv p)
        have hunit : IsUnit (fderiv ℝ (e ∘ C.disc.extMap) z₀).toLinearMap :=
          ⟨⟨eqv.toLinearMap, eqv.symm.toLinearMap,
            LinearMap.ext fun x => eqv.apply_symm_apply x,
            LinearMap.ext fun x => eqv.symm_apply_apply x⟩, rfl⟩
        exact ((LinearMap.isUnit_iff_isUnit_det _).mp hunit).ne_zero
      · obtain ⟨u, hu⟩ := (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hz.2)
        have hinj_e : Function.Injective (fderiv ℝ (e ∘ C.disc.extMap) z) := fun a b hab => by
          have h1 := congrArg (fun v => (↑u⁻¹ : Module.End ℝ Euc4) v) hab
          change ((↑u⁻¹ : Module.End ℝ Euc4) * (fderiv ℝ (e ∘ C.disc.extMap) z).toLinearMap) a =
              ((↑u⁻¹ : Module.End ℝ Euc4) * (fderiv ℝ (e ∘ C.disc.extMap) z).toLinearMap) b at h1
          have hinv : (↑u⁻¹ : Module.End ℝ Euc4) * (fderiv ℝ (e ∘ C.disc.extMap) z).toLinearMap = 1 := by
            rw [← hu]; exact Units.inv_mul u
          simpa [hinv] using h1
        have hbij_e : Function.Bijective (fderiv ℝ (e ∘ C.disc.extMap) z) :=
          ⟨hinj_e, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj_e⟩
        -- Transfer bijectivity from `e` to `chartAt Euc4 (C.disc.extMap z)`!
        let e' := chartAt Euc4 (C.disc.extMap z)
        have hsrc' : C.disc.extMap z ∈ e'.source := mem_chart_source Euc4 _
        have htr_cd : ContDiffAt ℝ ∞ (e' ∘ e.symm) (e (C.disc.extMap z)) :=
          contMDiffAt_iff_contDiffAt.mp
            (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
              (e'.open_source.mem_nhds (by rwa [e.left_inv hz.1]))).comp _
              ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
                (e.open_target.mem_nhds (e.map_source hz.1))))
        have htr_inv_cd : ContDiffAt ℝ ∞ (e ∘ e'.symm) (e' (C.disc.extMap z)) :=
          contMDiffAt_iff_contDiffAt.mp
            (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
              (e.open_source.mem_nhds (by rw [e'.left_inv hsrc']; exact hz.1))).comp _
              ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
                (e'.open_target.mem_nhds (e'.map_source hsrc'))))
        have htr_bij : Function.Bijective (fderiv ℝ (e' ∘ e.symm) (e (C.disc.extMap z))) := by
          have hev : (e ∘ e'.symm) ∘ (e' ∘ e.symm) =ᶠ[𝓝 (e (C.disc.extMap z))] id := by
            have hO : IsOpen (e.target ∩ e.symm ⁻¹' e'.source) :=
              e.continuousOn_symm.isOpen_inter_preimage e.open_target e'.open_source
            filter_upwards [hO.mem_nhds ⟨e.map_source hz.1, by rwa [mem_preimage, e.left_inv hz.1]⟩] with w hw
            dsimp only [Function.comp_def, id]; rw [e'.left_inv hw.2, e.right_inv hw.1]
          have hval : (e' ∘ e.symm) (e (C.disc.extMap z)) = e' (C.disc.extMap z) := by
            dsimp only [Function.comp_def]; rw [e.left_inv hz.1]
          have hcomp := fderiv_comp (e (C.disc.extMap z))
            (hval ▸ htr_inv_cd.differentiableAt (by simp)) (htr_cd.differentiableAt (by simp))
          rw [hev.fderiv_eq, fderiv_id] at hcomp
          have hinj : Function.Injective (fderiv ℝ (e' ∘ e.symm) (e (C.disc.extMap z))) := fun a b hab => by
            have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hcomp
            have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hcomp
            calc a = (fderiv ℝ (e ∘ e'.symm) _) ((fderiv ℝ (e' ∘ e.symm) _) a) := by simpa using ha
              _ = (fderiv ℝ (e ∘ e'.symm) _) ((fderiv ℝ (e' ∘ e.symm) _) b) := by rw [hab]
              _ = b := by simpa using hb.symm
          exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
        have hev' : (e' ∘ C.disc.extMap) =ᶠ[𝓝 z] ((e' ∘ e.symm) ∘ (e ∘ C.disc.extMap)) := by
          filter_upwards [hV₀_open.mem_nhds hz.1] with w hw
          dsimp only [Function.comp_def]; rw [e.left_inv hw]
        rw [hev'.fderiv_eq, fderiv_comp z (htr_cd.differentiableAt (by simp))
          ((hcd.contDiffAt (hV₀_open.mem_nhds hz.1)).differentiableAt (by simp))]
        exact htr_bij.comp hbij_e
    choose V hV_open hV_mem hV_bij using hpt
    refine ⟨⋃ p : StandardHandle, V p, isOpen_iUnion hV_open, ?_, fun z hz => ?_⟩
    · rintro _ ⟨p, -, rfl⟩; exact mem_iUnion.mpr ⟨p, hV_mem p⟩
    · rcases mem_iUnion.mp hz with ⟨p, hzp⟩; exact hV_bij p z hzp
  obtain ⟨U₀, hU₀_open, hHandle_sub_U₀, hU₀_bij⟩ := hUC_open
  let Uout : Set Euc4 := affDisc4D u₀ δ₀ ⁻¹' U₀
  have hUout_open : IsOpen Uout := hU₀_open.preimage (contDiff_affDisc4D u₀ δ₀).continuous
  have hOut_sub : K_out ⊆ Uout := fun z hz => by
    obtain ⟨p, hp⟩ := haff_mem_handle z hz
    change affDisc4D u₀ δ₀ z ∈ U₀
    rw [hp]; exact hHandle_sub_U₀ ⟨p, mem_univ _, rfl⟩
  have hFout_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_out Uout :=
    (C.disc.contMDiff_extMap.comp (contDiff_affDisc4D u₀ δ₀).contMDiff).contMDiffOn
  have hFout_bij : ∀ z ∈ Uout, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_out z) ∘ F_out) z) := fun z hz => by
    have h1 := hU₀_bij (affDisc4D u₀ δ₀ z) hz
    have h2 := affDisc4D_bijective_fderiv u₀ hδ₀.ne' z
    let e := chartAt Euc4 (F_out z)
    have hcd_C : ContDiffAt ℝ ∞ (e ∘ C.disc.extMap) (affDisc4D u₀ δ₀ z) :=
      contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp (affDisc4D u₀ δ₀ z)
          C.disc.contMDiff_extMap.contMDiffAt)
    have hcomp := fderiv_comp z (hcd_C.differentiableAt (by simp))
      ((contDiff_affDisc4D u₀ δ₀).differentiable (by simp) z)
    change Function.Bijective (fderiv ℝ ((e ∘ C.disc.extMap) ∘ affDisc4D u₀ δ₀) z)
    rw [hcomp]
    exact h1.comp h2
  have haff_collar_img : affDisc4D u₀ δ₀ '' K_out =
      {z : Euc4 | δ₀ ≤ ‖(euc4ToEuc2Prod z).1 - u₀‖ ∧ ‖(euc4ToEuc2Prod z).1 - u₀‖ ≤ (3 / 2 : ℝ) * δ₀ ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1} := by
    ext w; constructor
    · rintro ⟨z, hz, rfl⟩
      change δ₀ ≤ ‖(euc4ToEuc2Prod (affDisc4D u₀ δ₀ z)).1 - u₀‖ ∧
        ‖(euc4ToEuc2Prod (affDisc4D u₀ δ₀ z)).1 - u₀‖ ≤ (3 / 2 : ℝ) * δ₀ ∧
        ‖(euc4ToEuc2Prod (affDisc4D u₀ δ₀ z)).2‖ ≤ 1
      simp only [affDisc4D, euc4ToEuc2Prod_euc2ProdToEuc4, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, abs_of_pos hδ₀]
      exact ⟨by nlinarith [hz.1], by nlinarith [hz.2.1], hz.2.2⟩
    · intro hw
      refine ⟨affDisc4DInv u₀ δ₀ w, ?_, affDisc4D_rightInv u₀ hδ₀.ne' w⟩
      change 1 ≤ ‖(euc4ToEuc2Prod (affDisc4DInv u₀ δ₀ w)).1‖ ∧
        ‖(euc4ToEuc2Prod (affDisc4DInv u₀ δ₀ w)).1‖ ≤ 3 / 2 ∧
        ‖(euc4ToEuc2Prod (affDisc4DInv u₀ δ₀ w)).2‖ ≤ 1
      simp only [affDisc4DInv, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
        abs_inv, abs_of_pos hδ₀]
      exact ⟨by rw [inv_mul_eq_div, one_le_div hδ₀]; exact hw.1,
        by rw [inv_mul_eq_div, div_le_iff₀ hδ₀]; linarith [hw.2.1], hw.2.2⟩
  have hFout_inj : Set.InjOn F_out K_out := fun z₁ hz₁ z₂ hz₂ hEq => by
    have h1 := hC_inj_collar (haff_collar_img ▸ Set.mem_image_of_mem _ hz₁)
      (haff_collar_img ▸ Set.mem_image_of_mem _ hz₂) hEq
    have h2 := congrArg (affDisc4DInv u₀ δ₀) h1
    rwa [affDisc4D_leftInv u₀ hδ₀.ne', affDisc4D_leftInv u₀ hδ₀.ne'] at h2
  have hDisj_glue : Disjoint
      (F_in '' {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1})
      (F_out '' K_out) := by
    change Disjoint _ ((C.disc.extMap ∘ affDisc4D u₀ δ₀) '' K_out)
    rw [Set.image_comp, haff_collar_img]
    exact hDisj_collar
  have hSeam_glue : F_out '' {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ = 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ Vseam := by
    refine Subset.trans ?_ hSeam_V
    rintro _ ⟨z, ⟨hz1, hz2⟩, rfl⟩
    refine ⟨affDisc4D u₀ δ₀ z, ?_, rfl⟩
    change ‖(euc4ToEuc2Prod (affDisc4D u₀ δ₀ z)).1 - u₀‖ = δ₀ ∧ ‖(euc4ToEuc2Prod (affDisc4D u₀ δ₀ z)).2‖ ≤ 1
    simp only [affDisc4D, euc4ToEuc2Prod_euc2ProdToEuc4, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_pos hδ₀]
    rw [hz1, mul_one]
    exact ⟨rfl, hz2⟩
  have hKout_eq : {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + (1 / 2 : ℝ) ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1} = K_out := by
    ext z; simp only [K_out, show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num]
  obtain ⟨δ, W, F_glue, hδ_pos, hδ_le8, hW_open, hW_sub, hFglue_cd, hFglue_bij,
    hFglue_in, hFglue_out, hFglue_V, hFglue_out_img, _⟩ :=
    glueSmooth4DAlongSeam (ε₀ := 1 / 2) (ρ := 1) (by norm_num) le_rfl zero_lt_one le_rfl
      hUout_open hUin_open hVseam_open
      (hKout_eq.symm ▸ hOut_sub) hIn_sub hFout_cd hFout_bij
      (hKout_eq.symm ▸ hFout_inj) hFin_cd hFin_bij hAgree
      (hKout_eq.symm ▸ hDisj_glue) hSeam_glue
  let F_patch : Euc4 → M := fun z =>
    if ‖(euc4ToEuc2Prod z).1 - u₀‖ < (3 / 2 : ℝ) * δ₀ then F_glue (affDisc4DInv u₀ δ₀ z)
    else C.disc.extMap z
  let V₁ : Set Euc4 := (affDisc4DInv u₀ δ₀ ⁻¹' W) ∩ {z : Euc4 | ‖(euc4ToEuc2Prod z).1 - u₀‖ < (3 / 2 : ℝ) * δ₀}
  let V₂ : Set Euc4 := U₀ ∩ {z : Euc4 | (5 / 4 : ℝ) * δ₀ < ‖(euc4ToEuc2Prod z).1 - u₀‖} ∩
    ((affDisc4DInv u₀ δ₀ ⁻¹' W) ∪ {z : Euc4 | (3 / 2 : ℝ) * δ₀ < ‖(euc4ToEuc2Prod z).1 - u₀‖})
  have hnorm_cont : Continuous (fun z : Euc4 => ‖(euc4ToEuc2Prod z).1 - u₀‖) :=
    (euc4FstCLM.continuous.sub continuous_const).norm
  have hV₁_open : IsOpen V₁ :=
    (hW_open.preimage (contDiff_affDisc4DInv u₀ δ₀).continuous).inter (isOpen_lt hnorm_cont continuous_const)
  have hV₂_open : IsOpen V₂ :=
    (hU₀_open.inter (isOpen_lt continuous_const hnorm_cont)).inter
      ((hW_open.preimage (contDiff_affDisc4DInv u₀ δ₀).continuous).union (isOpen_lt continuous_const hnorm_cont))
  have hFpatch_V₁ : ∀ z ∈ V₁, F_patch z = F_glue (affDisc4DInv u₀ δ₀ z) := fun z hz => by
    dsimp only [F_patch]; exact ite_eq_left hz.2
  have hFpatch_V₂ : ∀ z ∈ V₂, F_patch z = C.disc.extMap z := fun z hz => by
    dsimp only [F_patch]
    by_cases hlt : ‖(euc4ToEuc2Prod z).1 - u₀‖ < (3 / 2 : ℝ) * δ₀
    · rw [ite_eq_left hlt]
      have hzW : affDisc4DInv u₀ δ₀ z ∈ W := hz.2.resolve_right (fun h => by
        have h' : (3 / 2 : ℝ) * δ₀ < ‖(euc4ToEuc2Prod z).1 - u₀‖ := h; linarith)
      have hz54 : (5 / 4 : ℝ) * δ₀ < ‖(euc4ToEuc2Prod z).1 - u₀‖ := hz.1.2
      have hge : 1 + (1 / 2 : ℝ) / 2 ≤ ‖(euc4ToEuc2Prod (affDisc4DInv u₀ δ₀ z)).1‖ := by
        simp only [affDisc4DInv, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
          abs_inv, abs_of_pos hδ₀]
        rw [inv_mul_eq_div, le_div_iff₀ hδ₀]
        linarith
      rw [hFglue_out _ hzW hge]
      change C.disc.extMap (affDisc4D u₀ δ₀ (affDisc4DInv u₀ δ₀ z)) = C.disc.extMap z
      rw [affDisc4D_rightInv u₀ hδ₀.ne' z]
    · exact ite_eq_right hlt
  let V_tot : Set Euc4 := V₁ ∪ V₂
  have hVtot_open : IsOpen V_tot := hV₁_open.union hV₂_open
  have hHandle_sub_Vtot : handleToEuc4 '' (Set.univ : Set StandardHandle) ⊆ V_tot := by
    rintro _ ⟨p, -, rfl⟩
    let z := handleToEuc4 p
    have hz_v : ‖(euc4ToEuc2Prod z).2‖ ≤ 1 := by
      simpa [z, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2
    by_cases hlt : ‖(euc4ToEuc2Prod z).1 - u₀‖ < (3 / 2 : ℝ) * δ₀
    · left
      refine ⟨hW_sub ⟨?_, ?_⟩, hlt⟩
      · simp only [affDisc4DInv, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
          abs_inv, abs_of_pos hδ₀]
        rw [inv_mul_eq_div, div_le_iff₀ hδ₀]; linarith
      · simpa [affDisc4DInv, euc4ToEuc2Prod_euc2ProdToEuc4] using hz_v
    · right
      have hge32 : (3 / 2 : ℝ) * δ₀ ≤ ‖(euc4ToEuc2Prod z).1 - u₀‖ := not_lt.mp hlt
      refine ⟨⟨hHandle_sub_U₀ ⟨p, mem_univ _, rfl⟩, by change (5 / 4 : ℝ) * δ₀ < _; linarith⟩, ?_⟩
      by_cases hgt : (3 / 2 : ℝ) * δ₀ < ‖(euc4ToEuc2Prod z).1 - u₀‖
      · exact Or.inr hgt
      · left
        refine hW_sub ⟨?_, ?_⟩
        · simp only [affDisc4DInv, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
            abs_inv, abs_of_pos hδ₀]
          rw [inv_mul_eq_div, div_le_iff₀ hδ₀]; linarith
        · simpa [affDisc4DInv, euc4ToEuc2Prod_euc2ProdToEuc4] using hz_v
  have hFpatch_md : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_patch V_tot := by
    intro z hz
    rcases hz with hz1 | hz2
    · have hmd1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (F_glue ∘ affDisc4DInv u₀ δ₀) z :=
        (hFglue_cd.contMDiffAt (hW_open.mem_nhds hz1.1)).comp z (contDiff_affDisc4DInv u₀ δ₀).contMDiff.contMDiffAt
      exact (hmd1.congr_of_eventuallyEq (Filter.eventually_of_mem (hV₁_open.mem_nhds hz1) hFpatch_V₁)).contMDiffWithinAt
    · exact (C.disc.contMDiff_extMap.contMDiffAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hV₂_open.mem_nhds hz2) hFpatch_V₂)).contMDiffWithinAt
  have hFpatch_bij : ∀ z ∈ V_tot, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_patch z) ∘ F_patch) z) := by
    intro z hz
    rcases hz with hz1 | hz2
    · have hev : (chartAt Euc4 (F_patch z) ∘ F_patch) =ᶠ[𝓝 z]
          ((chartAt Euc4 (F_glue (affDisc4DInv u₀ δ₀ z)) ∘ F_glue) ∘ affDisc4DInv u₀ δ₀) := by
        filter_upwards [hV₁_open.mem_nhds hz1] with w hw
        simp only [Function.comp_def, hFpatch_V₁ w hw, hFpatch_V₁ z hz1]
      have hcd_g : ContDiffAt ℝ ∞ (chartAt Euc4 (F_glue (affDisc4DInv u₀ δ₀ z)) ∘ F_glue) (affDisc4DInv u₀ δ₀ z) :=
        contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
            (hFglue_cd.contMDiffAt (hW_open.mem_nhds hz1.1)))
      rw [hev.fderiv_eq, fderiv_comp z (hcd_g.differentiableAt (by simp))
        ((contDiff_affDisc4DInv u₀ δ₀).differentiable (by simp) z)]
      exact (hFglue_bij _ hz1.1).comp (affDisc4DInv_bijective_fderiv u₀ hδ₀.ne' z)
    · have hev : (chartAt Euc4 (F_patch z) ∘ F_patch) =ᶠ[𝓝 z] (chartAt Euc4 (C.disc.extMap z) ∘ C.disc.extMap) := by
        filter_upwards [hV₂_open.mem_nhds hz2] with w hw
        simp only [Function.comp_def, hFpatch_V₂ w hw, hFpatch_V₂ z hz2]
      rw [hev.fderiv_eq]
      exact hU₀_bij z hz2.1.1
  obtain ⟨E_glob, hE_md, hE_ev, hE_eq_handle⟩ :=
    extend_contMDiffOn_standardHandle_to_euc4 hVtot_open hHandle_sub_Vtot hFpatch_md
  have hE_bij : ∀ p : StandardHandle,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (E_glob (handleToEuc4 p)) ∘ E_glob) (handleToEuc4 p)) := by
    intro p
    have hmem_nhds : E_glob =ᶠ[𝓝 (handleToEuc4 p)] F_patch := hE_ev (handleToEuc4 p) ⟨p, mem_univ _, rfl⟩
    have hev : (chartAt Euc4 (E_glob (handleToEuc4 p)) ∘ E_glob) =ᶠ[𝓝 (handleToEuc4 p)]
        (chartAt Euc4 (F_patch (handleToEuc4 p)) ∘ F_patch) := by
      filter_upwards [hmem_nhds] with w hw
      simp only [Function.comp_def, hw, hE_eq_handle p]
    rw [hev.fderiv_eq]
    exact hFpatch_bij (handleToEuc4 p) (hHandle_sub_Vtot ⟨p, mem_univ _, rfl⟩)
  -- Local injectivity of `E_glob` on `StandardHandle` from `hE_bij` via `toOpenPartialHomeomorph`!
  have hE_loc_inj : ∀ p : StandardHandle, ∃ U ∈ 𝓝 p, Set.InjOn (fun q : StandardHandle => E_glob (handleToEuc4 q)) U := by
    intro p
    let z₀ := handleToEuc4 p
    let e := chartAt Euc4 (E_glob z₀)
    have hcd : ContDiffAt ℝ ∞ (e ∘ E_glob) z₀ :=
      contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp z₀ hE_md.contMDiffAt)
    let L : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective (fderiv ℝ (e ∘ E_glob) z₀)
      (LinearMap.ker_eq_bot.mpr (hE_bij p).1) (LinearMap.range_eq_top.mpr (hE_bij p).2)
    have hstrict : HasStrictFDerivAt (e ∘ E_glob) (L : Euc4 →L[ℝ] Euc4) z₀ :=
      (hcd.hasStrictFDerivAt_fderiv (by simp))
    let ph := hstrict.toOpenPartialHomeomorph (e ∘ E_glob)
    have hmem : z₀ ∈ ph.source := hstrict.mem_toOpenPartialHomeomorph_source
    refine ⟨handleToEuc4 ⁻¹' ph.source, isEmbedding_handleToEuc4.continuous.continuousAt.preimage_mem_nhds
      (ph.open_source.mem_nhds hmem), fun q₁ hq₁ q₂ hq₂ hEq => ?_⟩
    have heq2 : (e ∘ E_glob) (handleToEuc4 q₁) = (e ∘ E_glob) (handleToEuc4 q₂) := congrArg e hEq
    exact isEmbedding_handleToEuc4.injective (ph.injOn hq₁ hq₂ heq2)
  have hPatch_ge : ∀ p : StandardHandle, (5 / 4 : ℝ) * δ₀ ≤ ‖(p.1 : Euc2) - u₀‖ →
      F_patch (handleToEuc4 p) = C.disc.framing p := by
    intro p hp
    rw [← C.disc.extMap_eq p]
    dsimp only [F_patch]
    by_cases hlt : ‖(euc4ToEuc2Prod (handleToEuc4 p)).1 - u₀‖ < (3 / 2 : ℝ) * δ₀
    · rw [ite_eq_left hlt]
      have hzW : affDisc4DInv u₀ δ₀ (handleToEuc4 p) ∈ W := hW_sub ⟨by
        simp only [affDisc4DInv, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
          abs_inv, abs_of_pos hδ₀]
        rw [inv_mul_eq_div, div_le_iff₀ hδ₀]; linarith,
        by simpa [affDisc4DInv, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2⟩
      have hge : 1 + (1 / 2 : ℝ) / 2 ≤ ‖(euc4ToEuc2Prod (affDisc4DInv u₀ δ₀ (handleToEuc4 p))).1‖ := by
        simp only [affDisc4DInv, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
          Real.norm_eq_abs, abs_inv, abs_of_pos hδ₀]
        rw [inv_mul_eq_div, le_div_iff₀ hδ₀]; linarith
      rw [hFglue_out _ hzW hge]
      change C.disc.extMap (affDisc4D u₀ δ₀ (affDisc4DInv u₀ δ₀ (handleToEuc4 p))) = C.disc.extMap (handleToEuc4 p)
      rw [affDisc4D_rightInv u₀ hδ₀.ne']
    · exact ite_eq_right hlt
  have hPatch_le : ∀ p : StandardHandle, ‖(p.1 : Euc2) - u₀‖ ≤ (1 - δ) * δ₀ →
      F_patch (handleToEuc4 p) = F_in (affDisc4DInv u₀ δ₀ (handleToEuc4 p)) := by
    intro p hp
    have hlt : ‖(euc4ToEuc2Prod (handleToEuc4 p)).1 - u₀‖ < (3 / 2 : ℝ) * δ₀ := by
      simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; nlinarith
    dsimp only [F_patch]; rw [ite_eq_left hlt]
    have hzW : affDisc4DInv u₀ δ₀ (handleToEuc4 p) ∈ W := hW_sub ⟨by
      simp only [affDisc4DInv, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
        abs_inv, abs_of_pos hδ₀]
      rw [inv_mul_eq_div, div_le_iff₀ hδ₀]; nlinarith,
      by simpa [affDisc4DInv, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2⟩
    have hle : ‖(euc4ToEuc2Prod (affDisc4DInv u₀ δ₀ (handleToEuc4 p))).1‖ ≤ 1 - δ := by
      simp only [affDisc4DInv, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
        Real.norm_eq_abs, abs_inv, abs_of_pos hδ₀]
      rw [inv_mul_eq_div, div_le_iff₀ hδ₀]; exact hp
    exact hFglue_in _ hzW hle
  have hPatch_range : ∀ p : StandardHandle,
      F_patch (handleToEuc4 p) ∈
        (C.disc.framing '' {q : StandardHandle | δ₀ ≤ ‖(q.1 : Euc2) - u₀‖}) ∪
        Vseam ∪
        (F_in '' {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) := by
    intro p
    have hv1 : ‖(p.2 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.2.2
    by_cases h1 : ‖(p.1 : Euc2) - u₀‖ ≤ (1 - δ) * δ₀
    · right
      rw [hPatch_le p h1]
      refine ⟨affDisc4DInv u₀ δ₀ (handleToEuc4 p), ⟨?_, ?_⟩, rfl⟩
      · simp only [affDisc4DInv, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
          Real.norm_eq_abs, abs_inv, abs_of_pos hδ₀]
        rw [inv_mul_eq_div, div_le_iff₀ hδ₀]; nlinarith
      · simpa [affDisc4DInv, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hv1
    · push Not at h1
      by_cases h2 : ‖(p.1 : Euc2) - u₀‖ ≤ δ₀
      · left; right
        have hlt : ‖(euc4ToEuc2Prod (handleToEuc4 p)).1 - u₀‖ < (3 / 2 : ℝ) * δ₀ := by
          simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith
        dsimp only [F_patch]; rw [ite_eq_left hlt]
        refine hFglue_V (affDisc4DInv u₀ δ₀ (handleToEuc4 p)) ?_ ?_ ?_
        · simp only [affDisc4DInv, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
            Real.norm_eq_abs, abs_inv, abs_of_pos hδ₀]
          rw [inv_mul_eq_div, le_div_iff₀ hδ₀]; linarith
        · simp only [affDisc4DInv, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
            Real.norm_eq_abs, abs_inv, abs_of_pos hδ₀]
          rw [inv_mul_eq_div, div_le_iff₀ hδ₀]; linarith
        · simpa [affDisc4DInv, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hv1
      · push Not at h2
        left; left
        by_cases h3 : ‖(p.1 : Euc2) - u₀‖ < (3 / 2 : ℝ) * δ₀
        · have hlt : ‖(euc4ToEuc2Prod (handleToEuc4 p)).1 - u₀‖ < (3 / 2 : ℝ) * δ₀ := by
            simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using h3
          dsimp only [F_patch]; rw [ite_eq_left hlt]
          have hmem_out := hFglue_out_img (affDisc4DInv u₀ δ₀ (handleToEuc4 p))
            (by
              simp only [affDisc4DInv, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
                Real.norm_eq_abs, abs_inv, abs_of_pos hδ₀]
              rw [inv_mul_eq_div, one_le_div hδ₀]; exact h2.le)
            (by
              simp only [affDisc4DInv, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
                Real.norm_eq_abs, abs_inv, abs_of_pos hδ₀]
              rw [inv_mul_eq_div, div_le_iff₀ hδ₀]; linarith)
            (by simpa [affDisc4DInv, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hv1)
          rcases hmem_out with ⟨w, ⟨hw1, hw2, hwv⟩, hwEq⟩
          obtain ⟨q, hq⟩ := haff_mem_handle w ⟨hw1, by linarith, hwv⟩
          refine ⟨q, ?_, ?_⟩
          · change δ₀ ≤ ‖(q.1 : Euc2) - u₀‖
            have hq1 : (q.1 : Euc2) = u₀ + δ₀ • (euc4ToEuc2Prod w).1 := by
              have := congrArg (fun z => (euc4ToEuc2Prod z).1) hq.symm
              simpa [handleToEuc4, affDisc4D, euc4ToEuc2Prod_euc2ProdToEuc4] using this
            rw [hq1, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hδ₀]
            nlinarith
          · rw [← C.disc.extMap_eq q, ← hq]; exact hwEq
        · have hge : (5 / 4 : ℝ) * δ₀ ≤ ‖(p.1 : Euc2) - u₀‖ := by linarith
          rw [hPatch_ge p hge]
          exact ⟨p, h2.le, rfl⟩
  have hBdy_dist : ∀ p : attachingRegion, (5 / 4 : ℝ) * δ₀ ≤ ‖(p.1.1 : Euc2) - u₀‖ := fun p => by
    have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have htri := norm_sub_norm_le (p.1.1 : Euc2) u₀
    rw [hp1] at htri; linarith
  let disc' : CInfFramedDisc b :=
    { framing := ⟨fun p => E_glob (handleToEuc4 p),
        hE_md.continuous.comp isEmbedding_handleToEuc4.continuous⟩
      agrees_boundary := fun p => by
        change E_glob (handleToEuc4 p.1) = b.map p
        rw [hE_eq_handle p.1, hPatch_ge p.1 (hBdy_dist p), C.disc.agrees_boundary p]
      disjoint_K := by
        rw [Set.disjoint_left]
        rintro _ ⟨p, rfl⟩ hyK
        change E_glob (handleToEuc4 p) ∈ K at hyK
        rw [hE_eq_handle p] at hyK
        rcases hPatch_range p with (⟨q, _, hqEq⟩ | hV) | hIn
        · exact Set.disjoint_left.mp C.disc.disjoint_K ⟨q, hqEq⟩ hyK
        · exact Set.disjoint_left.mp hV_K hV hyK
        · exact Set.disjoint_left.mp hFin_K hIn hyK
      locally_injective := hE_loc_inj
      extMap := E_glob
      contMDiff_extMap := hE_md
      extMap_eq := fun _ => rfl }
  let C' : SmoothCap4D b :=
    { disc := disc'
      bij_fderiv := hE_bij
      open_disj_bdy := by
        rw [Set.disjoint_left]
        rintro _ ⟨p, hp_open, rfl⟩ hyb
        change E_glob (handleToEuc4 p) ∈ Set.range b.map at hyb
        rw [hE_eq_handle p] at hyb
        have hv1 : ‖(p.2 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.2.2
        by_cases h1 : ‖(p.1 : Euc2) - u₀‖ ≤ (1 - δ) * δ₀
        · rw [hPatch_le p h1] at hyb
          refine Set.disjoint_left.mp hFin_bdy ⟨affDisc4DInv u₀ δ₀ (handleToEuc4 p), ⟨?_, ?_⟩, rfl⟩ hyb
          · simp only [affDisc4DInv, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
              Real.norm_eq_abs, abs_inv, abs_of_pos hδ₀]
            rw [inv_mul_eq_div, div_lt_one hδ₀]; nlinarith
          · simpa [affDisc4DInv, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hv1
        · push Not at h1
          by_cases h2 : ‖(p.1 : Euc2) - u₀‖ ≤ δ₀
          · have hlt : ‖(euc4ToEuc2Prod (handleToEuc4 p)).1 - u₀‖ < (3 / 2 : ℝ) * δ₀ := by
              simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith
            dsimp only [F_patch] at hyb; rw [ite_eq_left hlt] at hyb
            have hV := hFglue_V (affDisc4DInv u₀ δ₀ (handleToEuc4 p))
              (by
                simp only [affDisc4DInv, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
                  Real.norm_eq_abs, abs_inv, abs_of_pos hδ₀]
                rw [inv_mul_eq_div, le_div_iff₀ hδ₀]; linarith)
              (by
                simp only [affDisc4DInv, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
                  Real.norm_eq_abs, abs_inv, abs_of_pos hδ₀]
                rw [inv_mul_eq_div, div_le_iff₀ hδ₀]; linarith)
              (by simpa [affDisc4DInv, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hv1)
            exact Set.disjoint_left.mp hV_bdy hV hyb
          · push Not at h2
            by_cases h3 : ‖(p.1 : Euc2) - u₀‖ < (3 / 2 : ℝ) * δ₀
            · have hlt : ‖(euc4ToEuc2Prod (handleToEuc4 p)).1 - u₀‖ < (3 / 2 : ℝ) * δ₀ := by
                simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using h3
              dsimp only [F_patch] at hyb; rw [ite_eq_left hlt] at hyb
              have hmem_out := hFglue_out_img (affDisc4DInv u₀ δ₀ (handleToEuc4 p))
                (by
                  simp only [affDisc4DInv, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
                    Real.norm_eq_abs, abs_inv, abs_of_pos hδ₀]
                  rw [inv_mul_eq_div, one_le_div hδ₀]; exact h2.le)
                (by
                  simp only [affDisc4DInv, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
                    Real.norm_eq_abs, abs_inv, abs_of_pos hδ₀]
                  rw [inv_mul_eq_div, div_le_iff₀ hδ₀]; linarith)
                (by simpa [affDisc4DInv, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hv1)
              rcases hmem_out with ⟨w, ⟨hw1, hw2, hwv⟩, hwEq⟩
              obtain ⟨q, hq⟩ := haff_mem_handle w ⟨hw1, by linarith, hwv⟩
              have hq_open : (q.1 : Euc2) ∈ OpenD2 := by
                have hq1 : (q.1 : Euc2) = u₀ + δ₀ • (euc4ToEuc2Prod w).1 := by
                  have := congrArg (fun z => (euc4ToEuc2Prod z).1) hq.symm
                  simpa [handleToEuc4, affDisc4D, euc4ToEuc2Prod_euc2ProdToEuc4] using this
                rw [OpenD2, Metric.mem_ball, dist_zero_right, hq1]
                calc ‖u₀ + δ₀ • (euc4ToEuc2Prod w).1‖
                    ≤ ‖u₀‖ + ‖δ₀ • (euc4ToEuc2Prod w).1‖ := norm_add_le _ _
                  _ = ‖u₀‖ + δ₀ * ‖(euc4ToEuc2Prod w).1‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ₀]
                  _ ≤ ‖u₀‖ + δ₀ * (3 / 2) := by nlinarith
                  _ < 1 := by linarith
              have hq_val : C.disc.framing q = F_glue (affDisc4DInv u₀ δ₀ (handleToEuc4 p)) := by
                rw [← C.disc.extMap_eq q, ← hq]; exact hwEq
              exact Set.disjoint_left.mp C.open_disj_bdy ⟨q, hq_open, hq_val⟩ hyb
            · rw [hPatch_ge p (by linarith)] at hyb
              exact Set.disjoint_left.mp C.open_disj_bdy ⟨p, hp_open, rfl⟩ hyb }
  refine ⟨δ, C', hδ_pos, hδ_le8,
    fun p hp => (hE_eq_handle p).trans (hPatch_ge p hp),
    fun p hp => (hE_eq_handle p).trans (hPatch_le p hp), ?_⟩
  rintro _ ⟨p, rfl⟩
  change E_glob (handleToEuc4 p) ∈ _
  rw [hE_eq_handle p]
  exact hPatch_range p

/-! #### Section 1.4.2 — Global Banach-Contraction Diffeomorphisms, 2D Disc-Moving & Möbius Pants -/

/-- Global `C^∞` diffeomorphism of `DiffTop.Euc n` packaged with both directions' `ContDiff ℝ ∞`. -/
structure SmoothEucDiffeo (n : ℕ) where
  toEquiv : DiffTop.Euc n ≃ DiffTop.Euc n
  contDiff_toFun : ContDiff ℝ ∞ toEquiv
  contDiff_invFun : ContDiff ℝ ∞ toEquiv.symm

def SmoothEucDiffeo.refl (n : ℕ) : SmoothEucDiffeo n where
  toEquiv := Equiv.refl _
  contDiff_toFun := contDiff_id
  contDiff_invFun := contDiff_id

def SmoothEucDiffeo.symm {n : ℕ} (φ : SmoothEucDiffeo n) : SmoothEucDiffeo n where
  toEquiv := φ.toEquiv.symm
  contDiff_toFun := φ.contDiff_invFun
  contDiff_invFun := φ.contDiff_toFun

def SmoothEucDiffeo.trans {n : ℕ} (φ ψ : SmoothEucDiffeo n) : SmoothEucDiffeo n where
  toEquiv := φ.toEquiv.trans ψ.toEquiv
  contDiff_toFun := ψ.contDiff_toFun.comp φ.contDiff_toFun
  contDiff_invFun := φ.contDiff_invFun.comp ψ.contDiff_invFun

lemma SmoothEucDiffeo.bijective_fderiv {n : ℕ} (φ : SmoothEucDiffeo n) (x : DiffTop.Euc n) :
    Function.Bijective (fderiv ℝ φ.toEquiv x) := by
  have h1 : DifferentiableAt ℝ φ.toEquiv x := (φ.contDiff_toFun.differentiable (by simp)) x
  have h2 : DifferentiableAt ℝ φ.toEquiv.symm (φ.toEquiv x) :=
    (φ.contDiff_invFun.differentiable (by simp)) (φ.toEquiv x)
  have hcomp : fderiv ℝ φ.toEquiv.symm (φ.toEquiv x) ∘L fderiv ℝ φ.toEquiv x =
      ContinuousLinearMap.id ℝ (DiffTop.Euc n) := by
    rw [← fderiv_comp x h2 h1]
    have hId : (φ.toEquiv.symm ∘ φ.toEquiv) = id := funext φ.toEquiv.symm_apply_apply
    rw [hId, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ φ.toEquiv x) := fun u v huv => by
    have hu := congrArg (fun L : DiffTop.Euc n →L[ℝ] DiffTop.Euc n => L u) hcomp
    have hv := congrArg (fun L : DiffTop.Euc n →L[ℝ] DiffTop.Euc n => L v) hcomp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hu hv
    rw [← hu, huv, hv]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- **Banach-Contraction `C^∞` Diffeomorphism on `DiffTop.Euc n`**:
Any `C^∞` map `g : DiffTop.Euc n → DiffTop.Euc n` with global derivative bound
`∀ x, ‖fderiv ℝ g x‖ ≤ 1 / 2` induces a global `C^∞` diffeomorphism `x ↦ x + g x`! -/
def banachContractionDiffeoEuc {n : ℕ} (g : DiffTop.Euc n → DiffTop.Euc n) (hg : ContDiff ℝ ∞ g)
    (hL : ∀ x, ‖fderiv ℝ g x‖ ≤ 1 / 2) : SmoothEucDiffeo n := by
  classical
  let f : DiffTop.Euc n → DiffTop.Euc n := fun x => x + g x
  have hf_cd : ContDiff ℝ ∞ f := contDiff_id.add hg
  have hg_lip : LipschitzWith (⟨(1 / 2 : ℝ), by norm_num⟩ : NNReal) g := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    change dist (g x) (g y) ≤ (1 / 2 : ℝ) * dist x y
    rw [dist_eq_norm, dist_eq_norm]
    exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hg.differentiable (by simp) z) (fun z _ => hL z) trivial trivial
  have hf_dist : ∀ x y : DiffTop.Euc n, (1 / 2 : ℝ) * ‖x - y‖ ≤ ‖f x - f y‖ := fun x y => by
    have hgl : ‖g x - g y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
      have h := hg_lip.dist_le_mul x y
      rwa [dist_eq_norm, dist_eq_norm] at h
    have hsplit : (x - y) = (f x - f y) - (g x - g y) := by dsimp only [f]; abel
    have htri : ‖x - y‖ ≤ ‖f x - f y‖ + ‖g x - g y‖ := by
      rw [hsplit]; exact norm_sub_le _ _
    linarith
  have hf_inj : Function.Injective f := fun x y hxy => by
    have h0 : ‖f x - f y‖ = 0 := by rw [hxy, sub_self, norm_zero]
    have hle : (1 / 2 : ℝ) * ‖x - y‖ ≤ 0 := h0 ▸ hf_dist x y
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith))
  have hf_surj : Function.Surjective f := fun y => by
    let T : DiffTop.Euc n → DiffTop.Euc n := fun x => y - g x
    have hT : ContractingWith (⟨(1 / 2 : ℝ), by norm_num⟩ : NNReal) T :=
      ⟨by exact_mod_cast (by norm_num : (1 / 2 : ℝ) < 1),
        LipschitzWith.of_dist_le_mul fun x₁ x₂ => by
          change dist (y - g x₁) (y - g x₂) ≤ (1 / 2 : ℝ) * dist x₁ x₂
          rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev]
          have h := hg_lip.dist_le_mul x₁ x₂
          rwa [dist_eq_norm, dist_eq_norm] at h⟩
    refine ⟨hT.fixedPoint T, ?_⟩
    have hfix : y - g (hT.fixedPoint T) = hT.fixedPoint T := hT.fixedPoint_isFixedPt
    exact (sub_eq_iff_eq_add.mp hfix).symm
  let e : DiffTop.Euc n ≃ DiffTop.Euc n := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  have hf_bij_fd : ∀ x : DiffTop.Euc n, Function.Bijective (fderiv ℝ f x) := fun x => by
    have hfd : fderiv ℝ f x = ContinuousLinearMap.id ℝ (DiffTop.Euc n) + fderiv ℝ g x := by
      have h1 : HasFDerivAt (fun z : DiffTop.Euc n => z) (ContinuousLinearMap.id ℝ (DiffTop.Euc n)) x :=
        hasFDerivAt_id x
      have h2 := (hg.differentiable (by simp) x).hasFDerivAt
      exact (h1.add h2).fderiv
    have hinj : Function.Injective (fderiv ℝ f x) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      rw [hfd, add_apply, ContinuousLinearMap.id_apply] at hv
      have hv_eq : v = -fderiv ℝ g x v := eq_neg_of_add_eq_zero_left hv
      have hnorm : ‖v‖ ≤ (1 / 2 : ℝ) * ‖v‖ := by
        calc ‖v‖ = ‖-fderiv ℝ g x v‖ := congrArg norm hv_eq
          _ = ‖fderiv ℝ g x v‖ := norm_neg _
          _ ≤ ‖fderiv ℝ g x‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (1 / 2 : ℝ) * ‖v‖ := mul_le_mul_of_nonneg_right (hL x) (norm_nonneg v)
      exact norm_le_zero_iff.mp (by linarith)
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hinv_cd : ContDiff ℝ ∞ e.symm := by
    rw [contDiff_iff_contDiffAt]
    intro y
    let x : DiffTop.Euc n := e.symm y
    have hfx : f x = y := e.apply_symm_apply y
    let L : DiffTop.Euc n ≃L[ℝ] DiffTop.Euc n := ContinuousLinearEquiv.ofBijective (fderiv ℝ f x)
      (LinearMap.ker_eq_bot.mpr (hf_bij_fd x).1) (LinearMap.range_eq_top.mpr (hf_bij_fd x).2)
    have hsfd : HasStrictFDerivAt f (L : DiffTop.Euc n →L[ℝ] DiffTop.Euc n) x :=
      (hf_cd.contDiffAt.hasStrictFDerivAt_fderiv (by simp))
    let ph := hsfd.toOpenPartialHomeomorph f
    have hx_src : x ∈ ph.source := hsfd.mem_toOpenPartialHomeomorph_source
    have hy_tgt : y ∈ ph.target := hfx ▸ ph.mapsTo hx_src
    have hloc_cd : ContDiffAt ℝ ∞ ph.symm y :=
      hfx ▸ hf_cd.contDiffAt.to_localInverse hsfd.hasFDerivAt (by simp)
    have hloc_ev : e.symm =ᶠ[𝓝 y] ph.symm := by
      filter_upwards [ph.open_target.mem_nhds hy_tgt] with z hz
      have hfz : f (ph.symm z) = z := ph.right_inv hz
      exact hf_inj ((e.apply_symm_apply z).trans hfz.symm)
    exact hloc_cd.congr_of_eventuallyEq hloc_ev
  exact ⟨e, hf_cd, hinv_cd⟩

lemma banachContractionDiffeoEuc_apply {n : ℕ} (g : DiffTop.Euc n → DiffTop.Euc n)
    (hg : ContDiff ℝ ∞ g) (hL : ∀ x, ‖fderiv ℝ g x‖ ≤ 1 / 2) (x : DiffTop.Euc n) :
    (banachContractionDiffeoEuc g hg hL).toEquiv x = x + g x := rfl

private lemma opNorm_smulRight_le_aux {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] ℝ) (w : F) :
    ‖L.smulRight w‖ ≤ ‖L‖ * ‖w‖ := by
  rw [ContinuousLinearMap.opNorm_le_iff (mul_nonneg (norm_nonneg L) (norm_nonneg w))]
  intro v
  rw [ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs]
  calc |L v| * ‖w‖ ≤ (‖L‖ * ‖v‖) * ‖w‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm L v) (norm_nonneg w)
    _ = ‖L‖ * ‖w‖ * ‖v‖ := by ring

/-- Smooth 2D radial bump equal to `1` on `‖u - u₀‖ ≤ R / 2` and `0` on `‖u - u₀‖ ≥ R`. -/
def smoothRadialBump2D (u₀ : Euc2) (R : ℝ) (u : Euc2) : ℝ :=
  Real.smoothTransition (2 - 2 * ‖u - u₀‖ ^ 2 / R ^ 2)

lemma contDiff_smoothRadialBump2D (u₀ : Euc2) (R : ℝ) :
    ContDiff ℝ ∞ (smoothRadialBump2D u₀ R) := by
  unfold smoothRadialBump2D
  have hsq : ContDiff ℝ ∞ (fun u : Euc2 => ‖u - u₀‖ ^ 2) := by
    have hEq : (fun u : Euc2 => ‖u - u₀‖ ^ 2) = fun u => inner ℝ (u - u₀) (u - u₀) :=
      funext fun u => (real_inner_self_eq_norm_sq _).symm
    rw [hEq]
    exact (contDiff_id.sub contDiff_const).inner ℝ (contDiff_id.sub contDiff_const)
  exact Real.smoothTransition.contDiff.comp
    (contDiff_const.sub ((contDiff_const.mul hsq).div_const (R ^ 2)))

lemma smoothRadialBump2D_eq_one {u₀ u : Euc2} {R : ℝ} (hR : 0 < R) (hu : ‖u - u₀‖ ≤ R / 2) :
    smoothRadialBump2D u₀ R u = 1 := by
  unfold smoothRadialBump2D
  apply Real.smoothTransition.one_of_one_le
  have hsq : ‖u - u₀‖ ^ 2 ≤ R ^ 2 / 4 := by nlinarith [norm_nonneg (u - u₀)]
  have hdiv : 2 * ‖u - u₀‖ ^ 2 / R ^ 2 ≤ 1 / 2 := by
    rw [div_le_iff₀ (sq_pos_of_pos hR)]; linarith
  linarith

lemma smoothRadialBump2D_eq_zero {u₀ u : Euc2} {R : ℝ} (hR : 0 < R) (hu : R ≤ ‖u - u₀‖) :
    smoothRadialBump2D u₀ R u = 0 := by
  unfold smoothRadialBump2D
  apply Real.smoothTransition.zero_of_nonpos
  have hsq : R ^ 2 ≤ ‖u - u₀‖ ^ 2 := by nlinarith [norm_nonneg (u - u₀)]
  have hdiv : 2 ≤ 2 * ‖u - u₀‖ ^ 2 / R ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hR)]; linarith
  linarith

lemma smoothRadialBump2D_mem_Icc (u₀ : Euc2) (R : ℝ) (u : Euc2) :
    0 ≤ smoothRadialBump2D u₀ R u ∧ smoothRadialBump2D u₀ R u ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- Universal derivative bound for `Real.smoothTransition`: `∃ M > 0, ∀ t, |deriv Real.smoothTransition t| ≤ M`. -/
lemma exists_smoothTransition_deriv_bound :
    ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M := by
  have hcd : ContDiff ℝ 1 Real.smoothTransition :=
    Real.smoothTransition.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)
  have hcont : Continuous (fun t => |deriv Real.smoothTransition t|) :=
    (hcd.continuous_deriv (by simp)).abs
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun t => ?_⟩
  by_cases h0 : t < 0
  · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds h0) fun s hs => Real.smoothTransition.zero_of_nonpos hs.le
    rw [hev.deriv_eq, deriv_const, abs_zero]
    exact le_trans zero_le_one (le_max_right _ _)
  · by_cases h1 : 1 < t
    · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) :=
        Filter.eventually_of_mem (Ioi_mem_nhds h1) fun s hs => Real.smoothTransition.one_of_one_le hs.le
      rw [hev.deriv_eq, deriv_const, abs_zero]
      exact le_trans zero_le_one (le_max_right _ _)
    · push Not at h0 h1
      have hmt := hM t ⟨h0, h1⟩
      rw [Real.norm_eq_abs, abs_abs] at hmt
      exact hmt.trans (le_max_left _ _)

lemma smoothRadialBump2D_fderiv_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (u₀ : Euc2) {R : ℝ}, 0 < R → ∀ u : Euc2,
      ‖fderiv ℝ (smoothRadialBump2D u₀ R) u‖ ≤ C / R := by
  obtain ⟨M, hM_pos, hM⟩ := exists_smoothTransition_deriv_bound
  refine ⟨4 * M, by positivity, fun u₀ R hR u => ?_⟩
  by_cases hu : R < ‖u - u₀‖
  · have hev : smoothRadialBump2D u₀ R =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
      have hopen : IsOpen {z : Euc2 | R < ‖z - u₀‖} :=
        isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
      exact Filter.eventually_of_mem (hopen.mem_nhds hu) fun z hz =>
        smoothRadialBump2D_eq_zero hR (le_of_lt hz)
    rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]
    positivity
  · push Not at hu
    let φ : Euc2 → ℝ := fun z => 2 - 2 * ‖z - u₀‖ ^ 2 / R ^ 2
    have hsq : HasFDerivAt (fun z : Euc2 => ‖z - u₀‖ ^ 2)
        ((2 : ℝ) • innerSL ℝ (u - u₀)) u := by
      have h1 : HasFDerivAt (fun z : Euc2 => z - u₀) (ContinuousLinearMap.id ℝ Euc2) u :=
        (hasFDerivAt_id u).sub_const u₀
      have h2 := h1.norm_sq
      have hEq_clm : (2 : ℕ) • (innerSL ℝ (u - u₀)).comp (ContinuousLinearMap.id ℝ Euc2) =
          (2 : ℝ) • innerSL ℝ (u - u₀) := by
        ext v; simp [two_smul]
      rwa [hEq_clm] at h2
    have hφ : HasFDerivAt φ ((-(4 / R ^ 2 : ℝ)) • innerSL ℝ (u - u₀)) u := by
      have h1 := ((hsq.const_mul (2 : ℝ)).mul_const ((R ^ 2)⁻¹)).const_sub (2 : ℝ)
      have hEq : (fun z : Euc2 => 2 - 2 * ‖z - u₀‖ ^ 2 * (R ^ 2)⁻¹) = φ := by
        funext z; dsimp only [φ]; rw [div_eq_mul_inv]
      rw [hEq] at h1
      convert h1 using 1
      ext v
      simp only [neg_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
      ring
    have hst : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (φ u)) (φ u) :=
      ((Real.smoothTransition.contDiff.differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)) (φ u)).hasDerivAt
    have htot : HasFDerivAt (smoothRadialBump2D u₀ R)
        ((deriv Real.smoothTransition (φ u)) • ((-(4 / R ^ 2 : ℝ)) • innerSL ℝ (u - u₀))) u :=
      hst.comp_hasFDerivAt u hφ
    rw [htot.fderiv]
    calc ‖deriv Real.smoothTransition (φ u) • ((-(4 / R ^ 2 : ℝ)) • innerSL ℝ (u - u₀))‖
        = |deriv Real.smoothTransition (φ u)| * ((4 / R ^ 2) * ‖innerSL ℝ (u - u₀)‖) := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg,
            abs_of_pos (by positivity : (0 : ℝ) < 4 / R ^ 2)]
      _ ≤ M * ((4 / R ^ 2) * ‖u - u₀‖) := by
          have hni : ‖innerSL ℝ (u - u₀)‖ ≤ ‖u - u₀‖ := by
            rw [ContinuousLinearMap.opNorm_le_iff (norm_nonneg _)]
            intro v; exact abs_real_inner_le_norm (u - u₀) v
          exact mul_le_mul (hM (φ u))
            (mul_le_mul_of_nonneg_left hni (by positivity))
            (by positivity) hM_pos.le
      _ ≤ M * ((4 / R ^ 2) * R) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu (by positivity)) hM_pos.le
      _ = (4 * M) / R := by field_simp [hR.ne']

/-- Small compactly-supported 2D disc translation: shifts `closedBall u₀ (R / 2)` by `+ w`
and fixes `(ball u₀ R)ᶜ` pointwise whenever `‖w‖` is small relative to `R`. -/
lemma exists_small_radialShift2D :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (u₀ w : Euc2) {R : ℝ}, 0 < R → ‖w‖ ≤ c₀ * R →
      ∃ φ : SmoothEucDiffeo 2,
        (∀ u, R ≤ ‖u - u₀‖ → φ.toEquiv u = u) ∧
        (∀ u, ‖u - u₀‖ ≤ R / 2 → φ.toEquiv u = u + w) := by
  obtain ⟨C, hC_pos, hC⟩ := smoothRadialBump2D_fderiv_bound
  refine ⟨1 / (2 * C), by positivity, fun u₀ w R hR hw => ?_⟩
  let g : Euc2 → Euc2 := fun u => smoothRadialBump2D u₀ R u • w
  have hg_cd : ContDiff ℝ ∞ g := (contDiff_smoothRadialBump2D u₀ R).smul contDiff_const
  have hg_fd : ∀ u : Euc2, ‖fderiv ℝ g u‖ ≤ 1 / 2 := fun u => by
    have hdiff : HasFDerivAt g
        ((fderiv ℝ (smoothRadialBump2D u₀ R) u).smulRight w) u :=
      (((contDiff_smoothRadialBump2D u₀ R).differentiable (by simp) u).hasFDerivAt).smul_const w
    rw [hdiff.fderiv]
    calc ‖(fderiv ℝ (smoothRadialBump2D u₀ R) u).smulRight w‖
        ≤ ‖fderiv ℝ (smoothRadialBump2D u₀ R) u‖ * ‖w‖ := opNorm_smulRight_le_aux _ _
      _ ≤ (C / R) * (1 / (2 * C) * R) :=
          mul_le_mul (hC u₀ hR u) hw (norm_nonneg w) (by positivity)
      _ = 1 / 2 := by field_simp [hC_pos.ne', hR.ne']
  refine ⟨banachContractionDiffeoEuc g hg_cd hg_fd, fun u hu => ?_, fun u hu => ?_⟩
  · rw [banachContractionDiffeoEuc_apply]; dsimp only [g]
    rw [smoothRadialBump2D_eq_zero hR hu, zero_smul, add_zero]
  · rw [banachContractionDiffeoEuc_apply]; dsimp only [g]
    rw [smoothRadialBump2D_eq_one hR hu, one_smul]

/-- **2D Straight-Segment Disc Slide**: moves `closedBall u₀ ρ` rigidly along the straight segment
`[u₀, u₁]` to `closedBall u₁ ρ` via a `SmoothEucDiffeo 2` supported inside the `R`-tubular
neighborhood `{u | ∃ t ∈ Icc 0 1, ‖u - ((1 - t) • u₀ + t • u₁)‖ < R}` (whenever `0 < ρ ≤ R / 2`)! -/
lemma exists_segment_disc_slide_2d (u₀ u₁ : Euc2) {ρ R : ℝ} (hρ0 : 0 < ρ) (hρR : ρ ≤ R / 2) :
    ∃ φ : SmoothEucDiffeo 2,
      (∀ u, (∀ t ∈ Set.Icc (0 : ℝ) 1, R ≤ ‖u - ((1 - t) • u₀ + t • u₁)‖) → φ.toEquiv u = u) ∧
      (∀ x : Euc2, ‖x‖ ≤ ρ → φ.toEquiv (u₀ + x) = u₁ + x) := by
  obtain ⟨c₀, hc₀_pos, hshift⟩ := exists_small_radialShift2D
  have hR_pos : 0 < R := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (‖u₁ - u₀‖ / (c₀ * R))
  let m : ℕ := max N 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1))
  have hm_ge : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_left N 1
  let w : Euc2 := ((m : ℝ)⁻¹) • (u₁ - u₀)
  have hw_le : ‖w‖ ≤ c₀ * R := by
    dsimp only [w]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hm_pos, inv_mul_eq_div,
      div_le_iff₀ hm_pos]
    have hlt : ‖u₁ - u₀‖ < (N : ℝ) * (c₀ * R) := (div_lt_iff₀ (mul_pos hc₀_pos hR_pos)).mp hN
    have hle : (N : ℝ) * (c₀ * R) ≤ (m : ℝ) * (c₀ * R) :=
      mul_le_mul_of_nonneg_right hm_ge (mul_pos hc₀_pos hR_pos).le
    linarith
  have hstep : ∀ k : ℕ, k ≤ m → ∃ φ : SmoothEucDiffeo 2,
      (∀ u, (∀ t ∈ Set.Icc (0 : ℝ) 1, R ≤ ‖u - ((1 - t) • u₀ + t • u₁)‖) → φ.toEquiv u = u) ∧
      (∀ x : Euc2, ‖x‖ ≤ ρ → φ.toEquiv (u₀ + x) = (u₀ + (k : ℝ) • w) + x) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨SmoothEucDiffeo.refl 2, fun _ _ => rfl, fun x _ => ?_⟩
      change u₀ + x = (u₀ + ((0 : ℕ) : ℝ) • w) + x; simp
    | succ k ih =>
      intro hk
      obtain ⟨φk, hφk_fix, hφk_mv⟩ := ih (Nat.le_of_succ_le hk)
      let ck : Euc2 := u₀ + (k : ℝ) • w
      have hck_seg : ck = (1 - (k : ℝ) / (m : ℝ)) • u₀ + ((k : ℝ) / (m : ℝ)) • u₁ := by
        dsimp only [ck, w]
        rw [smul_smul, sub_smul, one_smul, smul_sub, ← div_eq_mul_inv]
        abel
      have htk_mem : (k : ℝ) / (m : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (Nat.cast_nonneg k) hm_pos.le,
          (div_le_one hm_pos).mpr (by exact_mod_cast Nat.le_of_succ_le hk)⟩
      obtain ⟨ψ, hψ_fix, hψ_mv⟩ := hshift ck w hR_pos hw_le
      refine ⟨φk.trans ψ, fun u hu => ?_, fun x hx => ?_⟩
      · change ψ.toEquiv (φk.toEquiv u) = u
        rw [hφk_fix u hu]
        exact hψ_fix u (hck_seg ▸ hu ((k : ℝ) / (m : ℝ)) htk_mem)
      · change ψ.toEquiv (φk.toEquiv (u₀ + x)) = _
        rw [hφk_mv x hx]
        have hnorm : ‖(ck + x) - ck‖ ≤ R / 2 := by
          rw [add_sub_cancel_left]; exact hx.trans hρR
        rw [hψ_mv (ck + x) hnorm]
        dsimp only [ck]
        rw [Nat.cast_succ, add_smul, one_smul]; abel
  obtain ⟨φ, hφ_fix, hφ_mv⟩ := hstep m le_rfl
  refine ⟨φ, hφ_fix, fun x hx => ?_⟩
  rw [hφ_mv x hx]
  have hmw : u₀ + (m : ℝ) • w = u₁ := by
    dsimp only [w]
    rw [smul_smul, mul_inv_cancel₀ hm_pos.ne', one_smul, add_sub_cancel]
  rw [hmw]

/-- Smooth 2D radial bump equal to `1` on `‖u - u₀‖ ≤ r₁` and `0` on `‖u - u₀‖ ≥ r₂` (`0 < r₁ < r₂`). -/
def smoothAnnularBump2D (u₀ : Euc2) (r₁ r₂ : ℝ) (u : Euc2) : ℝ :=
  Real.smoothTransition ((r₂ ^ 2 - ‖u - u₀‖ ^ 2) / (r₂ ^ 2 - r₁ ^ 2))

lemma contDiff_smoothAnnularBump2D (u₀ : Euc2) (r₁ r₂ : ℝ) :
    ContDiff ℝ ∞ (smoothAnnularBump2D u₀ r₁ r₂) := by
  unfold smoothAnnularBump2D
  have hsq : ContDiff ℝ ∞ (fun u : Euc2 => ‖u - u₀‖ ^ 2) := by
    have hEq : (fun u : Euc2 => ‖u - u₀‖ ^ 2) = fun u => inner ℝ (u - u₀) (u - u₀) :=
      funext fun u => (real_inner_self_eq_norm_sq _).symm
    rw [hEq]
    exact (contDiff_id.sub contDiff_const).inner ℝ (contDiff_id.sub contDiff_const)
  exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub hsq).div_const (r₂ ^ 2 - r₁ ^ 2))

lemma smoothAnnularBump2D_eq_one {u₀ u : Euc2} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h12 : r₁ < r₂)
    (hu : ‖u - u₀‖ ≤ r₁) : smoothAnnularBump2D u₀ r₁ r₂ u = 1 := by
  unfold smoothAnnularBump2D
  apply Real.smoothTransition.one_of_one_le
  have hden : 0 < r₂ ^ 2 - r₁ ^ 2 := by nlinarith
  rw [one_le_div hden]; nlinarith [norm_nonneg (u - u₀)]

lemma smoothAnnularBump2D_eq_zero {u₀ u : Euc2} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h12 : r₁ < r₂)
    (hu : r₂ ≤ ‖u - u₀‖) : smoothAnnularBump2D u₀ r₁ r₂ u = 0 := by
  unfold smoothAnnularBump2D
  apply Real.smoothTransition.zero_of_nonpos
  have hden : 0 < r₂ ^ 2 - r₁ ^ 2 := by nlinarith
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg (u - u₀)]) hden.le

lemma smoothAnnularBump2D_fderiv_bound (u₀ : Euc2) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h12 : r₁ < r₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : Euc2, ‖fderiv ℝ (smoothAnnularBump2D u₀ r₁ r₂) u‖ ≤ C := by
  obtain ⟨M, hM_pos, hM⟩ := exists_smoothTransition_deriv_bound
  have hden : 0 < r₂ ^ 2 - r₁ ^ 2 := by nlinarith
  have hr₂ : 0 < r₂ := lt_trans hr₁ h12
  refine ⟨M * (2 * r₂ / (r₂ ^ 2 - r₁ ^ 2)), by positivity, fun u => ?_⟩
  by_cases hu : r₂ < ‖u - u₀‖
  · have hev : smoothAnnularBump2D u₀ r₁ r₂ =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
      have hopen : IsOpen {z : Euc2 | r₂ < ‖z - u₀‖} :=
        isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
      exact Filter.eventually_of_mem (hopen.mem_nhds hu) fun z hz =>
        smoothAnnularBump2D_eq_zero hr₁ h12 (le_of_lt hz)
    rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]; positivity
  · push Not at hu
    let φ : Euc2 → ℝ := fun z => (r₂ ^ 2 - ‖z - u₀‖ ^ 2) / (r₂ ^ 2 - r₁ ^ 2)
    have hsq : HasFDerivAt (fun z : Euc2 => ‖z - u₀‖ ^ 2) ((2 : ℝ) • innerSL ℝ (u - u₀)) u := by
      have h1 : HasFDerivAt (fun z : Euc2 => z - u₀) (ContinuousLinearMap.id ℝ Euc2) u :=
        (hasFDerivAt_id u).sub_const u₀
      have h2 := h1.norm_sq
      have hEq_clm : (2 : ℕ) • (innerSL ℝ (u - u₀)).comp (ContinuousLinearMap.id ℝ Euc2) =
          (2 : ℝ) • innerSL ℝ (u - u₀) := by
        ext v; simp [two_smul]
      rwa [hEq_clm] at h2
    have hφ : HasFDerivAt φ ((-(2 / (r₂ ^ 2 - r₁ ^ 2) : ℝ)) • innerSL ℝ (u - u₀)) u := by
      have h1 := (hsq.const_sub (r₂ ^ 2)).mul_const ((r₂ ^ 2 - r₁ ^ 2)⁻¹)
      have hEq : (fun z : Euc2 => (r₂ ^ 2 - ‖z - u₀‖ ^ 2) * (r₂ ^ 2 - r₁ ^ 2)⁻¹) = φ := by
        funext z; dsimp only [φ]; rw [div_eq_mul_inv]
      rw [hEq] at h1
      convert h1 using 1
      ext v
      simp only [neg_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
      ring
    have hst : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (φ u)) (φ u) :=
      ((Real.smoothTransition.contDiff.differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)) (φ u)).hasDerivAt
    have htot : HasFDerivAt (smoothAnnularBump2D u₀ r₁ r₂)
        ((deriv Real.smoothTransition (φ u)) • ((-(2 / (r₂ ^ 2 - r₁ ^ 2) : ℝ)) • innerSL ℝ (u - u₀))) u :=
      hst.comp_hasFDerivAt u hφ
    rw [htot.fderiv]
    calc ‖deriv Real.smoothTransition (φ u) • ((-(2 / (r₂ ^ 2 - r₁ ^ 2))) • innerSL ℝ (u - u₀))‖
        = |deriv Real.smoothTransition (φ u)| * ((2 / (r₂ ^ 2 - r₁ ^ 2)) * ‖innerSL ℝ (u - u₀)‖) := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg,
            abs_of_pos (by positivity : (0 : ℝ) < 2 / (r₂ ^ 2 - r₁ ^ 2))]
      _ ≤ M * ((2 / (r₂ ^ 2 - r₁ ^ 2)) * r₂) := by
          have hni : ‖innerSL ℝ (u - u₀)‖ ≤ ‖u - u₀‖ := by
            rw [ContinuousLinearMap.opNorm_le_iff (norm_nonneg _)]
            intro v; exact abs_real_inner_le_norm (u - u₀) v
          exact mul_le_mul (hM (φ u))
            (mul_le_mul_of_nonneg_left (hni.trans hu) (by positivity)) (by positivity) hM_pos.le
      _ = M * (2 * r₂ / (r₂ ^ 2 - r₁ ^ 2)) := by ring

/-- **2D Local Radial Dilation**: scales `closedBall u₀ ρ₀` linearly onto `closedBall u₀ ρ₁`
(`u₀ + x ↦ u₀ + (ρ₁ / ρ₀) • x` for `‖x‖ ≤ ρ₀`) while fixing `(ball u₀ R)ᶜ` pointwise,
for ANY `0 < ρ₀`, `0 < ρ₁`, and `max ρ₀ ρ₁ < R`! -/
lemma exists_local_radial_scale_2d (u₀ : Euc2) {ρ₀ ρ₁ R : ℝ}
    (hρ₀ : 0 < ρ₀) (hρ₁ : 0 < ρ₁) (hmax : max ρ₀ ρ₁ < R) :
    ∃ φ : SmoothEucDiffeo 2,
      (∀ u, R ≤ ‖u - u₀‖ → φ.toEquiv u = u) ∧
      (∀ x : Euc2, ‖x‖ ≤ ρ₀ → φ.toEquiv (u₀ + x) = u₀ + (ρ₁ / ρ₀) • x) := by
  let r₁ : ℝ := max ρ₀ ρ₁
  have hr₁_pos : 0 < r₁ := lt_of_lt_of_le hρ₀ (le_max_left _ _)
  have hR_pos : 0 < R := lt_trans hr₁_pos hmax
  obtain ⟨C, hC_pos, hC⟩ := smoothAnnularBump2D_fderiv_bound u₀ hr₁_pos hmax
  let B : ℝ := 1 + C * R
  have hB_pos : 0 < B := by positivity
  have hsmall : ∀ η : ℝ, |η| ≤ 1 / (2 * B) →
      ∃ φ : SmoothEucDiffeo 2,
        (∀ u, R ≤ ‖u - u₀‖ → φ.toEquiv u = u) ∧
        (∀ x : Euc2, ‖x‖ ≤ r₁ → φ.toEquiv (u₀ + x) = u₀ + (1 + η) • x) := fun η hη => by
    let g : Euc2 → Euc2 := fun u => (η * smoothAnnularBump2D u₀ r₁ R u) • (u - u₀)
    have hg_cd : ContDiff ℝ ∞ g :=
      (contDiff_const.mul (contDiff_smoothAnnularBump2D u₀ r₁ R)).smul (contDiff_id.sub contDiff_const)
    have hg_fd : ∀ u : Euc2, ‖fderiv ℝ g u‖ ≤ 1 / 2 := fun u => by
      by_cases hu : R < ‖u - u₀‖
      · have hev : g =ᶠ[𝓝 u] fun _ => (0 : Euc2) := by
          have hopen : IsOpen {z : Euc2 | R < ‖z - u₀‖} :=
            isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
          exact Filter.eventually_of_mem (hopen.mem_nhds hu) fun z hz => by
            dsimp only [g]; rw [smoothAnnularBump2D_eq_zero hr₁_pos hmax (le_of_lt hz), mul_zero, zero_smul]
        rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]; norm_num
      · push Not at hu
        have hβ : HasFDerivAt (fun z => η * smoothAnnularBump2D u₀ r₁ R z)
            (η • fderiv ℝ (smoothAnnularBump2D u₀ r₁ R) u) u :=
          (((contDiff_smoothAnnularBump2D u₀ r₁ R).differentiable (by simp) u).hasFDerivAt).const_mul η
        have hid : HasFDerivAt (fun z : Euc2 => z - u₀) (ContinuousLinearMap.id ℝ Euc2) u :=
          (hasFDerivAt_id u).sub_const u₀
        have htot : HasFDerivAt g
            ((η * smoothAnnularBump2D u₀ r₁ R u) • ContinuousLinearMap.id ℝ Euc2 +
              (η • fderiv ℝ (smoothAnnularBump2D u₀ r₁ R) u).smulRight (u - u₀)) u :=
          hβ.smul hid
        rw [htot.fderiv]
        have hβ1 : |smoothAnnularBump2D u₀ r₁ R u| ≤ 1 := by
          unfold smoothAnnularBump2D
          rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
          exact Real.smoothTransition.le_one _
        have hterm1 : ‖(η * smoothAnnularBump2D u₀ r₁ R u) • ContinuousLinearMap.id ℝ Euc2‖ ≤ |η| := by
          rw [norm_smul, Real.norm_eq_abs, abs_mul]
          have hidn : ‖ContinuousLinearMap.id ℝ Euc2‖ ≤ 1 := ContinuousLinearMap.norm_id_le
          calc |η| * |smoothAnnularBump2D u₀ r₁ R u| * ‖ContinuousLinearMap.id ℝ Euc2‖
              ≤ |η| * 1 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left hβ1 (abs_nonneg η))
                hidn (norm_nonneg _) (by positivity)
            _ = |η| := by ring
        have hterm2 : ‖(η • fderiv ℝ (smoothAnnularBump2D u₀ r₁ R) u).smulRight (u - u₀)‖ ≤ |η| * (C * R) := by
          calc ‖(η • fderiv ℝ (smoothAnnularBump2D u₀ r₁ R) u).smulRight (u - u₀)‖
              ≤ ‖η • fderiv ℝ (smoothAnnularBump2D u₀ r₁ R) u‖ * ‖u - u₀‖ := opNorm_smulRight_le_aux _ _
            _ = |η| * ‖fderiv ℝ (smoothAnnularBump2D u₀ r₁ R) u‖ * ‖u - u₀‖ := by
                rw [norm_smul, Real.norm_eq_abs]
            _ ≤ |η| * C * R :=
                mul_le_mul (mul_le_mul_of_nonneg_left (hC u) (abs_nonneg η)) hu
                  (norm_nonneg _) (by positivity)
            _ = |η| * (C * R) := by ring
        calc _ ≤ _ + _ := norm_add_le _ _
          _ ≤ |η| + |η| * (C * R) := add_le_add hterm1 hterm2
          _ = |η| * B := by dsimp only [B]; ring
          _ ≤ (1 / (2 * B)) * B := mul_le_mul_of_nonneg_right hη hB_pos.le
          _ = 1 / 2 := by field_simp [hB_pos.ne']
    refine ⟨banachContractionDiffeoEuc g hg_cd hg_fd, fun u hu => ?_, fun x hx => ?_⟩
    · rw [banachContractionDiffeoEuc_apply]; dsimp only [g]
      rw [smoothAnnularBump2D_eq_zero hr₁_pos hmax hu, mul_zero, zero_smul, add_zero]
    · rw [banachContractionDiffeoEuc_apply]; dsimp only [g]
      have hnorm : ‖(u₀ + x) - u₀‖ ≤ r₁ := by rwa [add_sub_cancel_left]
      rw [smoothAnnularBump2D_eq_one hr₁_pos hmax hnorm, mul_one, add_sub_cancel_left, add_smul, one_smul]
      abel
  let lam : ℝ := ρ₁ / ρ₀
  have hlam_pos : 0 < lam := div_pos hρ₁ hρ₀
  have hlim : Filter.Tendsto (fun m : ℕ => lam ^ ((1 : ℝ) / ((m : ℝ) + 1)) - 1) Filter.atTop (𝓝 0) := by
    have hinv : Filter.Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hpow : Filter.Tendsto (fun m : ℕ => lam ^ ((1 : ℝ) / ((m : ℝ) + 1))) Filter.atTop (𝓝 (lam ^ (0 : ℝ))) :=
      (Real.continuousAt_const_rpow hlam_pos.ne').tendsto.comp hinv
    simpa [Real.rpow_zero] using hpow.sub (tendsto_const_nhds (x := (1 : ℝ)))
  obtain ⟨m₀, hm₀⟩ := (Metric.tendsto_atTop.mp hlim) (1 / (2 * B)) (by positivity)
  let m : ℕ := m₀ + 1
  let η : ℝ := lam ^ ((1 : ℝ) / (m : ℝ)) - 1
  have hη_bd : |η| ≤ 1 / (2 * B) := by
    have h := hm₀ m₀ le_rfl
    simpa [Real.dist_eq, η, m] using h.le
  obtain ⟨ψ, hψ_fix, hψ_sc⟩ := hsmall η hη_bd
  have h1η_eq : 1 + η = lam ^ ((1 : ℝ) / (m : ℝ)) := by dsimp only [η]; ring
  have h1η_pos : 0 < 1 + η := by rw [h1η_eq]; exact Real.rpow_pos_of_pos hlam_pos _
  have hiter : ∀ k : ℕ, k ≤ m → ∃ φ : SmoothEucDiffeo 2,
      (∀ u, R ≤ ‖u - u₀‖ → φ.toEquiv u = u) ∧
      (∀ x : Euc2, ‖x‖ ≤ ρ₀ → φ.toEquiv (u₀ + x) = u₀ + ((1 + η) ^ k) • x) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨SmoothEucDiffeo.refl 2, fun _ _ => rfl, fun x _ => ?_⟩
      change u₀ + x = u₀ + ((1 + η) ^ 0) • x; simp
    | succ k ih =>
      intro hk
      obtain ⟨φk, hφk_fix, hφk_sc⟩ := ih (Nat.le_of_succ_le hk)
      refine ⟨φk.trans ψ, fun u hu => ?_, fun x hx => ?_⟩
      · change ψ.toEquiv (φk.toEquiv u) = u
        rw [hφk_fix u hu, hψ_fix u hu]
      · change ψ.toEquiv (φk.toEquiv (u₀ + x)) = _
        rw [hφk_sc x hx]
        have hpow_le : (1 + η) ^ k * ρ₀ ≤ r₁ := by
          have hk_le : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_of_succ_le hk
          have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.succ_pos m₀
          have hpow_eq : (1 + η) ^ k = lam ^ ((k : ℝ) / (m : ℝ)) := by
            rw [h1η_eq, ← Real.rpow_natCast, ← Real.rpow_mul hlam_pos.le]
            congr 1; ring
          rw [hpow_eq]
          by_cases hlam1 : 1 ≤ lam
          · have h1 : lam ^ ((k : ℝ) / (m : ℝ)) ≤ lam ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hlam1 ((div_le_one hm_pos).mpr hk_le)
            rw [Real.rpow_one] at h1
            have h2 : lam * ρ₀ = ρ₁ := div_mul_cancel₀ ρ₁ hρ₀.ne'
            calc lam ^ ((k : ℝ) / (m : ℝ)) * ρ₀ ≤ lam * ρ₀ := mul_le_mul_of_nonneg_right h1 hρ₀.le
              _ = ρ₁ := h2
              _ ≤ r₁ := le_max_right _ _
          · push Not at hlam1
            have h1 : lam ^ ((k : ℝ) / (m : ℝ)) ≤ 1 :=
              Real.rpow_le_one hlam_pos.le hlam1.le (div_nonneg (Nat.cast_nonneg k) hm_pos.le)
            calc lam ^ ((k : ℝ) / (m : ℝ)) * ρ₀ ≤ 1 * ρ₀ := mul_le_mul_of_nonneg_right h1 hρ₀.le
              _ = ρ₀ := one_mul _
              _ ≤ r₁ := le_max_left _ _
        have hnorm : ‖((1 + η) ^ k) • x‖ ≤ r₁ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos h1η_pos k)]
          calc (1 + η) ^ k * ‖x‖ ≤ (1 + η) ^ k * ρ₀ :=
                mul_le_mul_of_nonneg_left hx (pow_pos h1η_pos k).le
            _ ≤ r₁ := hpow_le
        rw [hψ_sc (((1 + η) ^ k) • x) hnorm, smul_smul, pow_succ']
  obtain ⟨φ, hφ_fix, hφ_sc⟩ := hiter m le_rfl
  refine ⟨φ, hφ_fix, fun x hx => ?_⟩
  rw [hφ_sc x hx]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.succ_pos m₀
  have hpowm : (1 + η) ^ m = lam := by
    rw [h1η_eq, ← Real.rpow_natCast, ← Real.rpow_mul hlam_pos.le,
      one_div_mul_cancel hm_pos.ne', Real.rpow_one]
  rw [hpowm]

/-- Helper: in `ball (0 : Euc2) R`, any two points `a, b` outside a finite set `S : Finset Euc2`
can be joined by a 2-segment polygonal path `[a, c] ∪ [c, b]` inside `ball 0 R` that avoids `S`! -/
lemma exists_two_segment_path_avoiding_finset_2d {R : ℝ} (hR : 0 < R)
    (S : Finset Euc2) {a b : Euc2} (_ha : ‖a‖ < R) (_hb : ‖b‖ < R) (haS : a ∉ S) (hbS : b ∉ S) :
    ∃ c : Euc2, ‖c‖ < R ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • a + t • c ∉ (S : Set Euc2)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • c + t • b ∉ (S : Set Euc2)) := by
  -- For each `s ∈ S`, the rays from `a` through `s` and from `b` through `s` determine at most
  -- 2 lines in `ℝ²`; any point `c` on the circle `‖c‖ = r` (with `0 < r < R`) misses all
  -- finitely many lines (each line hits the circle in at most 2 points)!
  let r : ℝ := R / 2
  have hr_pos : 0 < r := half_pos hR
  -- Count bad angles `θ ∈ (0, 1)` where `c(θ) = (r cos θ, r sin θ)` is collinear with `{a, s}` or `{b, s}`
  let pt : ℝ → Euc2 := fun θ => WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ]
  have hpt_norm : ∀ θ : ℝ, ‖pt θ‖ = r := fun θ => by
    have hsq : ‖pt θ‖ ^ 2 = r ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, pt,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have hcs := Real.cos_sq_add_sin_sq θ
      nlinarith
    nlinarith [norm_nonneg (pt θ)]
  -- For a fixed `p, s : Euc2` with `p ≠ s`, `{θ ∈ Ioo 0 1 | det(s - p, pt θ - p) = 0}` is finite!
  have hbad_fin : ∀ (p s : Euc2), p ≠ s →
      Set.Finite {θ ∈ Set.Ioo (0 : ℝ) 1 |
        (s 0 - p 0) * (pt θ 1 - p 1) - (s 1 - p 1) * (pt θ 0 - p 0) = 0} := by
    intro p s hps
    let A : ℝ := -(s 1 - p 1) * r
    let B : ℝ := (s 0 - p 0) * r
    let D : ℝ := (s 1 - p 1) * p 0 - (s 0 - p 0) * p 1
    have hAB_nz : A ^ 2 + B ^ 2 ≠ 0 := by
      intro h0
      have hA : A = 0 := by nlinarith [sq_nonneg A, sq_nonneg B]
      have hB : B = 0 := by nlinarith [sq_nonneg A, sq_nonneg B]
      have h1 : s 1 = p 1 := by
        have := (mul_eq_zero.mp hA).resolve_right hr_pos.ne'
        linarith
      have h0' : s 0 = p 0 := by
        have := (mul_eq_zero.mp hB).resolve_right hr_pos.ne'
        linarith
      exact hps (by ext i; fin_cases i; exact h0'.symm; exact h1.symm)
    let f : ℝ → ℝ := fun θ => A * Real.cos θ + B * Real.sin θ + D
    have hsub : {θ ∈ Set.Ioo (0 : ℝ) 1 |
        (s 0 - p 0) * (pt θ 1 - p 1) - (s 1 - p 1) * (pt θ 0 - p 0) = 0} ⊆
        {θ ∈ Set.Ioo (0 : ℝ) 1 | f θ = 0} := by
      rintro θ ⟨hθ, heq⟩
      refine ⟨hθ, ?_⟩
      dsimp only [f, A, B, D, pt] at heq ⊢
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at heq
      linarith
    refine Set.Finite.subset ?_ hsub
    let P : Polynomial ℝ :=
      Polynomial.C (D - A) * Polynomial.X ^ 2 + Polynomial.C (2 * B) * Polynomial.X + Polynomial.C (D + A)
    have hP_ne : P ≠ 0 := by
      intro hP0
      have hc0 := congrArg (fun q : Polynomial ℝ => q.coeff 0) hP0
      have hc1 := congrArg (fun q : Polynomial ℝ => q.coeff 1) hP0
      have hc2 := congrArg (fun q : Polynomial ℝ => q.coeff 2) hP0
      simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_zero] at hc0 hc1 hc2
      norm_num at hc0 hc1 hc2
      have hA0 : A = 0 := by linarith
      have hB0 : B = 0 := by linarith
      exact hAB_nz (by rw [hA0, hB0]; norm_num)
    have hmaps : Set.MapsTo (fun θ => Real.tan (θ / 2)) {θ ∈ Set.Ioo (0 : ℝ) 1 | f θ = 0}
        (P.roots.toFinset : Set ℝ) := by
      rintro θ ⟨hθ, hf0⟩
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot]
      have hpi : (1 : ℝ) < Real.pi := by linarith [Real.two_le_pi]
      have hcos_pos : 0 < Real.cos (θ / 2) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      let t := Real.tan (θ / 2)
      have hcos_eq : Real.cos θ = (1 - t ^ 2) / (1 + t ^ 2) := by
        have h1 : Real.cos θ = Real.cos (2 * (θ / 2)) := by ring_nf
        rw [h1, Real.cos_two_mul']
        have htan : Real.sin (θ / 2) = t * Real.cos (θ / 2) := by
          dsimp only [t]; rw [Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hcos_pos.ne']
        have hcs : Real.cos (θ / 2) ^ 2 * (1 + t ^ 2) = 1 := by
          have := Real.cos_sq_add_sin_sq (θ / 2)
          rw [htan] at this; nlinarith
        have h1t : 1 + t ^ 2 ≠ 0 := by positivity
        field_simp [h1t]
        rw [htan]; nlinarith
      have hsin_eq : Real.sin θ = (2 * t) / (1 + t ^ 2) := by
        have h1 : Real.sin θ = Real.sin (2 * (θ / 2)) := by ring_nf
        rw [h1, Real.sin_two_mul]
        have htan : Real.sin (θ / 2) = t * Real.cos (θ / 2) := by
          dsimp only [t]; rw [Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hcos_pos.ne']
        have hcs : Real.cos (θ / 2) ^ 2 * (1 + t ^ 2) = 1 := by
          have := Real.cos_sq_add_sin_sq (θ / 2)
          rw [htan] at this; nlinarith
        have h1t : 1 + t ^ 2 ≠ 0 := by positivity
        field_simp [h1t]
        rw [htan]
        calc t * Real.cos (θ / 2) * Real.cos (θ / 2) * (1 + t ^ 2)
            = t * (Real.cos (θ / 2) ^ 2 * (1 + t ^ 2)) := by ring
          _ = t * 1 := by rw [hcs]
          _ = t := by ring
      have h1t : 1 + t ^ 2 ≠ 0 := by positivity
      dsimp only [P, f] at hf0 ⊢
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      rw [hcos_eq, hsin_eq] at hf0
      have hm := congrArg (fun x => x * (1 + t ^ 2)) hf0
      field_simp [h1t] at hm
      linarith
    have hinj : Set.InjOn (fun θ => Real.tan (θ / 2)) {θ ∈ Set.Ioo (0 : ℝ) 1 | f θ = 0} := by
      intro θ₁ h₁ θ₂ h₂ hEq
      have hpi : (1 : ℝ) < Real.pi := by linarith [Real.two_le_pi]
      have h1_mem : θ₁ / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith [h₁.1.1], by linarith [h₁.1.2]⟩
      have h2_mem : θ₂ / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith [h₂.1.1], by linarith [h₂.1.2]⟩
      have := Real.injOn_tan h1_mem h2_mem hEq
      linarith
    exact Set.Finite.of_finite_image ((P.roots.toFinset.finite_toSet).subset
      (by rintro _ ⟨θ, hθ, rfl⟩; exact hmaps hθ)) hinj
  let Bad : Set ℝ :=
    ⋃ s ∈ (S : Set Euc2),
      ({θ ∈ Set.Ioo (0 : ℝ) 1 | (s 0 - a 0) * (pt θ 1 - a 1) - (s 1 - a 1) * (pt θ 0 - a 0) = 0} ∪
       {θ ∈ Set.Ioo (0 : ℝ) 1 | (s 0 - b 0) * (pt θ 1 - b 1) - (s 1 - b 1) * (pt θ 0 - b 0) = 0})
  have hBad_fin : Bad.Finite := S.finite_toSet.biUnion fun s hs =>
    (hbad_fin a s (fun h => haS (h ▸ hs))).union (hbad_fin b s (fun h => hbS (h ▸ hs)))
  have hInf : (Set.Ioo (0 : ℝ) 1).Infinite := Set.Ioo_infinite zero_lt_one
  obtain ⟨θ, hθ_Ioo, hθ_not⟩ := (hInf.sdiff hBad_fin).nonempty
  refine ⟨pt θ, by rw [hpt_norm θ]; dsimp only [r]; linarith, fun t ht hs => ?_, fun t ht hs => ?_⟩
  · have hcol : ((((1 - t) • a + t • pt θ) 0 - a 0) * (pt θ 1 - a 1) -
        (((1 - t) • a + t • pt θ) 1 - a 1) * (pt θ 0 - a 0)) = 0 := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    exact hθ_not (Set.mem_iUnion₂.mpr ⟨_, hs, Or.inl ⟨hθ_Ioo, hcol⟩⟩)
  · have hcol : ((((1 - t) • pt θ + t • b) 0 - b 0) * (pt θ 1 - b 1) -
        (((1 - t) • pt θ + t • b) 1 - b 1) * (pt θ 0 - b 0)) = 0 := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    exact hθ_not (Set.mem_iUnion₂.mpr ⟨_, hs, Or.inr ⟨hθ_Ioo, hcol⟩⟩)

/-- Helper: moves `m` tiny discs rigidly from injective centers `a` to disjoint injective centers `b`
inside `ball 0 (1 - η)` while fixing `{1 - η / 4 ≤ ‖z‖}` pointwise. -/
private lemma exists_2d_disj_center_move_diffeo {m : ℕ} {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (a b : Fin m → Euc2)
    (ha_inj : Function.Injective a) (hb_inj : Function.Injective b)
    (ha_in : ∀ j, ‖a j‖ < 1 - η) (hb_in : ∀ j, ‖b j‖ < 1 - η)
    (hab_disj : ∀ j l, a j ≠ b l) :
    ∃ (r₀ : ℝ) (φ : SmoothEucDiffeo 2), 0 < r₀ ∧
      (∀ z : Euc2, 1 - η / 4 ≤ ‖z‖ → φ.toEquiv z = z) ∧
      (∀ (j : Fin m) (x : Euc2), ‖x‖ ≤ r₀ → φ.toEquiv (a j + x) = b j + x) := by
  classical
  have hstep : ∀ k : ℕ, k ≤ m →
      ∃ (rk : ℝ) (φk : SmoothEucDiffeo 2), 0 < rk ∧
        (∀ z : Euc2, 1 - η / 4 ≤ ‖z‖ → φk.toEquiv z = z) ∧
        (∀ (j : Fin m) (x : Euc2), ‖x‖ ≤ rk →
          φk.toEquiv (a j + x) = (if (j : ℕ) < k then b j else a j) + x) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨1 / 2, SmoothEucDiffeo.refl 2, by norm_num, fun _ _ => rfl, fun j x _ => ?_⟩
      change a j + x = (if (j : ℕ) < 0 then b j else a j) + x; simp
    | succ k ih =>
      intro hk
      obtain ⟨rk, φk, hrk_pos, hφk_fix, hφk_mv⟩ := ih (Nat.le_of_succ_le hk)
      let jk : Fin m := ⟨k, hk⟩
      let curPos : Fin m → Euc2 := fun j => if (j : ℕ) < k then b j else a j
      let S : Finset Euc2 := (Finset.univ.erase jk).image curPos
      have hak_notS : a jk ∉ S := by
        simp only [S, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, not_exists]
        rintro j ⟨hj_ne, hEq⟩
        dsimp only [curPos] at hEq
        split_ifs at hEq with hlt
        · exact hab_disj jk j hEq.symm
        · exact hj_ne (ha_inj hEq)
      have hbk_notS : b jk ∉ S := by
        simp only [S, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, not_exists]
        rintro j ⟨hj_ne, hEq⟩
        dsimp only [curPos] at hEq
        split_ifs at hEq with hlt
        · exact hj_ne (hb_inj hEq)
        · exact hab_disj j jk hEq
      obtain ⟨c, hc_in, hseg1, hseg2⟩ :=
        exists_two_segment_path_avoiding_finset_2d (R := 1 - η / 2) (by linarith) S
          (by linarith [ha_in jk]) (by linarith [hb_in jk]) hak_notS hbk_notS
      let P1 : Set Euc2 := (fun t : ℝ => (1 - t) • a jk + t • c) '' Set.Icc 0 1
      let P2 : Set Euc2 := (fun t : ℝ => (1 - t) • c + t • b jk) '' Set.Icc 0 1
      have hP_cpt : IsCompact (P1 ∪ P2) :=
        (isCompact_Icc.image (by fun_prop)).union (isCompact_Icc.image (by fun_prop))
      have hP_sub : P1 ∪ P2 ⊆ Metric.ball (0 : Euc2) (1 - η / 2) := by
        rintro _ (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
        · rw [Metric.mem_ball, dist_zero_right]
          have htri : ‖(1 - t) • a jk + t • c‖ ≤ (1 - t) * ‖a jk‖ + t * ‖c‖ := by
            have h1 := norm_add_le ((1 - t) • a jk) (t • c)
            rwa [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [ht.2]),
              Real.norm_of_nonneg ht.1] at h1
          have ha1 : ‖a jk‖ < 1 - η / 2 := by linarith [ha_in jk]
          have hlt : (1 - t) * ‖a jk‖ + t * ‖c‖ < 1 - η / 2 := by
            by_cases ht0 : t = 0
            · subst ht0; simpa using ha1
            · by_cases ht1 : t = 1
              · subst ht1; simpa using hc_in
              · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
                have h1mt_pos : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht.2 ht1)
                nlinarith
          exact lt_of_le_of_lt htri hlt
        · rw [Metric.mem_ball, dist_zero_right]
          have htri : ‖(1 - t) • c + t • b jk‖ ≤ (1 - t) * ‖c‖ + t * ‖b jk‖ := by
            have h1 := norm_add_le ((1 - t) • c) (t • b jk)
            rwa [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [ht.2]),
              Real.norm_of_nonneg ht.1] at h1
          have hb1 : ‖b jk‖ < 1 - η / 2 := by linarith [hb_in jk]
          have hlt : (1 - t) * ‖c‖ + t * ‖b jk‖ < 1 - η / 2 := by
            by_cases ht0 : t = 0
            · subst ht0; simpa using hc_in
            · by_cases ht1 : t = 1
              · subst ht1; simpa using hb1
              · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
                have h1mt_pos : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht.2 ht1)
                nlinarith
          exact lt_of_le_of_lt htri hlt
      have hP_disjS : Disjoint (P1 ∪ P2) (S : Set Euc2) := by
        rw [Set.disjoint_left]
        rintro z (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) hzS
        · exact hseg1 t ht hzS
        · exact hseg2 t ht hzS
      have hR_ex : ∃ R_tube : ℝ, 0 < R_tube ∧ R_tube < η / 4 ∧
          ∀ z ∈ (S : Set Euc2), ∀ p ∈ P1 ∪ P2, 2 * R_tube ≤ ‖z - p‖ := by
        have hP_ne : (P1 ∪ P2).Nonempty := ⟨a jk, Or.inl ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩⟩
        let dS : Finset ℝ := insert (η / 2) (S.image fun z => Metric.infDist z (P1 ∪ P2))
        have hdS_ne : dS.Nonempty := Finset.insert_nonempty _ _
        let d_min : ℝ := dS.min' hdS_ne
        have hd_pos : 0 < d_min := by
          rw [Finset.lt_min'_iff]
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · linarith
          · rcases Finset.mem_image.mp hx' with ⟨z, hzS, rfl⟩
            have hz_not : z ∉ P1 ∪ P2 := fun hzP => Set.disjoint_left.mp hP_disjS hzP hzS
            exact (hP_cpt.isClosed.notMem_iff_infDist_pos hP_ne).mp hz_not
        refine ⟨d_min / 4, by linarith, ?_, fun z hzS p hp => ?_⟩
        · have hle : d_min ≤ η / 2 := Finset.min'_le dS _ (Finset.mem_insert_self _ _)
          linarith
        · have hle1 : d_min ≤ Metric.infDist z (P1 ∪ P2) :=
            Finset.min'_le dS _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨z, hzS, rfl⟩))
          have hle2 : Metric.infDist z (P1 ∪ P2) ≤ dist z p := Metric.infDist_le_dist_of_mem hp
          rw [dist_eq_norm] at hle2
          linarith
      obtain ⟨R_tube, hR_pos, hR_lt, hR_sep⟩ := hR_ex
      let r_next : ℝ := min rk (R_tube / 2)
      have hr_next_pos : 0 < r_next := lt_min hrk_pos (half_pos hR_pos)
      obtain ⟨ψ₁, hψ₁_fix, hψ₁_mv⟩ := exists_segment_disc_slide_2d (a jk) c hr_next_pos (min_le_right _ _)
      obtain ⟨ψ₂, hψ₂_fix, hψ₂_mv⟩ := exists_segment_disc_slide_2d c (b jk) hr_next_pos (min_le_right _ _)
      let ψ := ψ₁.trans ψ₂
      have hψ_fix_bdry : ∀ z : Euc2, 1 - η / 4 ≤ ‖z‖ → ψ.toEquiv z = z := fun z hz => by
        have h1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, R_tube ≤ ‖z - ((1 - t) • a jk + t • c)‖ := fun t ht => by
          have hp : ‖(1 - t) • a jk + t • c‖ < 1 - η / 2 := by
            simpa [Metric.mem_ball, dist_zero_right] using hP_sub (Or.inl ⟨t, ht, rfl⟩)
          have := norm_sub_norm_le z ((1 - t) • a jk + t • c); linarith
        have h2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, R_tube ≤ ‖z - ((1 - t) • c + t • b jk)‖ := fun t ht => by
          have hp : ‖(1 - t) • c + t • b jk‖ < 1 - η / 2 := by
            simpa [Metric.mem_ball, dist_zero_right] using hP_sub (Or.inr ⟨t, ht, rfl⟩)
          have := norm_sub_norm_le z ((1 - t) • c + t • b jk); linarith
        change ψ₂.toEquiv (ψ₁.toEquiv z) = z
        rw [hψ₁_fix z h1, hψ₂_fix z h2]
      refine ⟨r_next, φk.trans ψ, hr_next_pos, fun z hz => ?_, fun j x hx => ?_⟩
      · change ψ.toEquiv (φk.toEquiv z) = z
        rw [hφk_fix z hz, hψ_fix_bdry z hz]
      · change ψ.toEquiv (φk.toEquiv (a j + x)) = _
        rw [hφk_mv j x (hx.trans (min_le_left _ _))]
        by_cases hjk : j = jk
        · subst hjk
          have hnotlt : ¬ ((jk : ℕ) < k) := lt_irrefl k
          have hlt : (jk : ℕ) < k + 1 := Nat.lt_succ_self k
          simp only [hnotlt, hlt, ↓reduceIte]
          change ψ₂.toEquiv (ψ₁.toEquiv (a jk + x)) = b jk + x
          rw [hψ₁_mv x hx, hψ₂_mv x hx]
        · have hiff : ((j : ℕ) < k + 1) ↔ ((j : ℕ) < k) := by
            have hne : (j : ℕ) ≠ k := fun h => hjk (Fin.ext h); omega
          simp only [hiff]
          have hmemS : curPos j ∈ S := Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩, rfl⟩
          have h1 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
              R_tube ≤ ‖(curPos j + x) - ((1 - t) • a jk + t • c)‖ := fun t ht => by
            have hsep := hR_sep (curPos j) hmemS _ (Or.inl ⟨t, ht, rfl⟩)
            have htri : ‖curPos j - ((1 - t) • a jk + t • c)‖ ≤
                ‖(curPos j + x) - ((1 - t) • a jk + t • c)‖ + ‖x‖ := by
              have hEq : curPos j - ((1 - t) • a jk + t • c) =
                  ((curPos j + x) - ((1 - t) • a jk + t • c)) - x := by abel
              rw [hEq]; exact norm_sub_le _ _
            have hx_le : ‖x‖ ≤ R_tube / 2 := hx.trans (min_le_right _ _)
            linarith
          have h2 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
              R_tube ≤ ‖(curPos j + x) - ((1 - t) • c + t • b jk)‖ := fun t ht => by
            have hsep := hR_sep (curPos j) hmemS _ (Or.inr ⟨t, ht, rfl⟩)
            have htri : ‖curPos j - ((1 - t) • c + t • b jk)‖ ≤
                ‖(curPos j + x) - ((1 - t) • c + t • b jk)‖ + ‖x‖ := by
              have hEq : curPos j - ((1 - t) • c + t • b jk) =
                  ((curPos j + x) - ((1 - t) • c + t • b jk)) - x := by abel
              rw [hEq]; exact norm_sub_le _ _
            have hx_le : ‖x‖ ≤ R_tube / 2 := hx.trans (min_le_right _ _)
            linarith
          change ψ₂.toEquiv (ψ₁.toEquiv (curPos j + x)) = curPos j + x
          rw [hψ₁_fix _ h1, hψ₂_fix _ h2]
  obtain ⟨rm, φm, hrm_pos, hφm_fix, hφm_mv⟩ := hstep m le_rfl
  refine ⟨rm, φm, hrm_pos, hφm_fix, fun j x hx => ?_⟩
  simpa [j.isLt] using hφm_mv j x hx

/-- Helper: simultaneously scales `m` pairwise disjoint discs `closedBall (c j) (rad j)` down to
radius `r_s` inside `ball 0 (1 - η)` while fixing `{1 - η / 4 ≤ ‖z‖}` pointwise. -/
private lemma exists_2d_disj_disc_scale_diffeo {m : ℕ} {η : ℝ} (hη0 : 0 < η)
    (c : Fin m → Euc2) (rad : Fin m → ℝ) (r_s : ℝ)
    (hrs0 : 0 < r_s) (hrs_le : ∀ j, r_s ≤ rad j) (hc_in : ∀ j, ‖c j‖ + rad j < 1 - η)
    (hc_disj : Pairwise fun j₁ j₂ => rad j₁ + rad j₂ < ‖c j₁ - c j₂‖) :
    ∃ ψ : SmoothEucDiffeo 2,
      (∀ z : Euc2, 1 - η / 4 ≤ ‖z‖ → ψ.toEquiv z = z) ∧
      (∀ (j : Fin m) (w : Euc2), ‖w‖ ≤ 1 →
        ψ.toEquiv (c j + rad j • w) = c j + r_s • w) := by
  classical
  have hε_ex : ∃ ε_b : ℝ, 0 < ε_b ∧
      (∀ j, ‖c j‖ + (rad j + ε_b) < 1 - η / 2) ∧
      (Pairwise fun j₁ j₂ => (rad j₁ + ε_b) + (rad j₂ + ε_b) < ‖c j₁ - c j₂‖) := by
    let gaps1 : Finset ℝ := Finset.univ.image fun j : Fin m => (1 - η / 2) - (‖c j‖ + rad j)
    let pairs : Finset (Fin m × Fin m) := Finset.univ.filter fun p => p.1 ≠ p.2
    let gaps2 : Finset ℝ := pairs.image fun p => (‖c p.1 - c p.2‖ - (rad p.1 + rad p.2)) / 2
    let S_g : Finset ℝ := insert (η / 2) (gaps1 ∪ gaps2)
    have hSne : S_g.Nonempty := Finset.insert_nonempty _ _
    let g_min : ℝ := S_g.min' hSne
    have hg_pos : 0 < g_min := by
      rw [Finset.lt_min'_iff]
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · linarith
      · rcases Finset.mem_union.mp hx' with hx1 | hx2
        · rcases Finset.mem_image.mp hx1 with ⟨j, -, rfl⟩; linarith [hc_in j]
        · rcases Finset.mem_image.mp hx2 with ⟨p, hp, rfl⟩
          have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
          linarith [hc_disj hne]
    refine ⟨g_min / 2, half_pos hg_pos, fun j => ?_, fun j₁ j₂ hne => ?_⟩
    · have hle : g_min ≤ (1 - η / 2) - (‖c j‖ + rad j) :=
        Finset.min'_le S_g _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)))
      linarith
    · have hle : g_min ≤ (‖c j₁ - c j₂‖ - (rad j₁ + rad j₂)) / 2 :=
        Finset.min'_le S_g _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨(j₁, j₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, rfl⟩)))
      linarith
  obtain ⟨ε_b, hεb_pos, hεb_in, hεb_disj⟩ := hε_ex
  have hstep : ∀ k : ℕ, k ≤ m → ∃ ψ : SmoothEucDiffeo 2,
      (∀ z : Euc2, 1 - η / 4 ≤ ‖z‖ → ψ.toEquiv z = z) ∧
      (∀ (j : Fin m) (w : Euc2), ‖w‖ ≤ 1 →
        ψ.toEquiv (c j + rad j • w) = c j + (if (j : ℕ) < k then r_s else rad j) • w) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨SmoothEucDiffeo.refl 2, fun _ _ => rfl, fun j w _ => ?_⟩
      change c j + rad j • w = c j + (if (j : ℕ) < 0 then r_s else rad j) • w; simp
    | succ k ih =>
      intro hk
      obtain ⟨ψk, hψk_fix, hψk_sc⟩ := ih (Nat.le_of_succ_le hk)
      let jk : Fin m := ⟨k, hk⟩
      have hrad_jk : 0 < rad jk := lt_of_lt_of_le hrs0 (hrs_le jk)
      have hmax_lt : max (rad jk) r_s < rad jk + ε_b := by
        rw [max_lt_iff]; exact ⟨by linarith, by linarith [hrs_le jk]⟩
      obtain ⟨φ, hφ_fix, hφ_sc⟩ := exists_local_radial_scale_2d (c jk) hrad_jk hrs0 hmax_lt
      refine ⟨ψk.trans φ, fun z hz => ?_, fun j w hw => ?_⟩
      · change φ.toEquiv (ψk.toEquiv z) = z
        rw [hψk_fix z hz]
        apply hφ_fix
        have htri := norm_sub_norm_le z (c jk)
        linarith [hεb_in jk]
      · change φ.toEquiv (ψk.toEquiv (c j + rad j • w)) = _
        rw [hψk_sc j w hw]
        by_cases hjk : j = jk
        · subst hjk
          have hnotlt : ¬ ((jk : ℕ) < k) := lt_irrefl k
          have hlt : (jk : ℕ) < k + 1 := Nat.lt_succ_self k
          simp only [hnotlt, hlt, ↓reduceIte]
          have hnorm : ‖rad jk • w‖ ≤ rad jk := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrad_jk]
            exact mul_le_of_le_one_right hrad_jk.le hw
          rw [hφ_sc (rad jk • w) hnorm, smul_smul, div_mul_cancel₀ _ hrad_jk.ne']
        · have hiff : ((j : ℕ) < k + 1) ↔ ((j : ℕ) < k) := by
            have hne : (j : ℕ) ≠ k := fun h => hjk (Fin.ext h); omega
          simp only [hiff]
          apply hφ_fix
          let s : ℝ := if (j : ℕ) < k then r_s else rad j
          have hs_le : s ≤ rad j := by dsimp only [s]; split_ifs; exact hrs_le j; exact le_rfl
          have hs_nn : 0 ≤ s := by
            dsimp only [s]; split_ifs; exact hrs0.le; exact (lt_of_lt_of_le hrs0 (hrs_le j)).le
          have hsep := hεb_disj hjk
          have htri : ‖c j - c jk‖ ≤ ‖(c j + s • w) - c jk‖ + ‖s • w‖ := by
            have hEq : c j - c jk = ((c j + s • w) - c jk) - s • w := by abel
            rw [hEq]; exact norm_sub_le _ _
          have hsw : ‖s • w‖ ≤ rad j := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs_nn]
            calc s * ‖w‖ ≤ s * 1 := mul_le_mul_of_nonneg_left hw hs_nn
              _ = s := mul_one _
              _ ≤ rad j := hs_le
          linarith
  obtain ⟨ψ, hψ_fix, hψ_sc⟩ := hstep m le_rfl
  exact ⟨ψ, hψ_fix, fun j w hw => by simpa [j.isLt] using hψ_sc j w hw⟩

/-- **2D Multi-Disc Moving Diffeomorphism (`exists_2d_disc_moving_diffeo`)**:
Given `m` pairwise disjoint closed source discs `closedBall (u j) (δ j) ⊆ ball 0 (1 - η)` and
`m` pairwise disjoint closed target discs `closedBall (v j) (ρ j) ⊆ ball 0 (1 - η)` (`0 < η < 1`),
constructs a global `SmoothEucDiffeo 2` fixing `{u | 1 - η / 4 ≤ ‖u‖}` pointwise and mapping each
target disc affinely onto the corresponding source disc:
`∀ j w, ‖w‖ ≤ 1 → ψ.toEquiv (v j + ρ j • w) = u j + δ j • w`! -/
theorem exists_2d_disc_moving_diffeo {m : ℕ} {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (u v : Fin m → Euc2) (δ ρ : Fin m → ℝ)
    (hδ0 : ∀ j, 0 < δ j) (hρ0 : ∀ j, 0 < ρ j)
    (hu_in : ∀ j, ‖u j‖ + δ j < 1 - η) (hv_in : ∀ j, ‖v j‖ + ρ j < 1 - η)
    (hu_disj : Pairwise fun j₁ j₂ => δ j₁ + δ j₂ < ‖u j₁ - u j₂‖)
    (hv_disj : Pairwise fun j₁ j₂ => ρ j₁ + ρ j₂ < ‖v j₁ - v j₂‖) :
    ∃ ψ : SmoothEucDiffeo 2,
      (∀ z : Euc2, 1 - η / 4 ≤ ‖z‖ → ψ.toEquiv z = z) ∧
      (∀ (j : Fin m) (w : Euc2), ‖w‖ ≤ 1 →
        ψ.toEquiv (v j + ρ j • w) = u j + δ j • w) := by
  classical
  let UV : Finset Euc2 := Finset.univ.image u ∪ Finset.univ.image v
  have hq_ex : ∃ q : Fin m → Euc2, Function.Injective q ∧
      (∀ j, ‖q j‖ < 1 - η) ∧ (∀ j, q j ∉ UV) := by
    have hinf : (Metric.ball (0 : Euc2) (1 - η) \ (UV : Set Euc2)).Infinite := by
      refine Set.Infinite.sdiff ?_ UV.finite_toSet
      have hmap : Set.InjOn (fun t : ℝ => WithLp.toLp 2 ![t, (0 : ℝ)]) (Set.Ioo (0 : ℝ) (1 - η)) := by
        intro t₁ _ t₂ _ hEq
        have := congrArg (fun z : Euc2 => z 0) hEq; simpa using this
      refine ((Set.Ioo_infinite (by linarith : (0 : ℝ) < 1 - η)).image hmap).mono ?_
      rintro _ ⟨t, ht, rfl⟩
      rw [Metric.mem_ball, dist_zero_right]
      have hsq : ‖WithLp.toLp 2 ![t, (0 : ℝ)]‖ ^ 2 = t ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
      have hnorm : ‖WithLp.toLp 2 ![t, (0 : ℝ)]‖ = t := by
        nlinarith [norm_nonneg (WithLp.toLp 2 ![t, (0 : ℝ)]), ht.1]
      rw [hnorm]; exact ht.2
    obtain ⟨S, hS_sub, hS_card⟩ := hinf.exists_subset_card_eq m
    let eS : Fin m ≃ S := (Fintype.equivOfCardEq (by simp [hS_card])).symm
    refine ⟨fun j => (eS j).1, fun j₁ j₂ h => eS.injective (Subtype.ext h),
      fun j => by simpa [Metric.mem_ball, dist_zero_right] using (hS_sub (eS j).2).1,
      fun j => (hS_sub (eS j).2).2⟩
  obtain ⟨q, hq_inj, hq_in, hq_UV⟩ := hq_ex
  have hv_inj : Function.Injective v := fun j₁ j₂ h => by
    by_contra hne
    have hlt : ρ j₁ + ρ j₂ < ‖v j₁ - v j₂‖ := hv_disj hne
    rw [h, sub_self, norm_zero] at hlt
    linarith [hρ0 j₁, hρ0 j₂]
  have hu_inj : Function.Injective u := fun j₁ j₂ h => by
    by_contra hne
    have hlt : δ j₁ + δ j₂ < ‖u j₁ - u j₂‖ := hu_disj hne
    rw [h, sub_self, norm_zero] at hlt
    linarith [hδ0 j₁, hδ0 j₂]
  obtain ⟨r₁, φ₁, hr₁_pos, hφ₁_fix, hφ₁_mv⟩ := exists_2d_disj_center_move_diffeo hη0 hη1 v q hv_inj hq_inj
    (fun j => by linarith [hv_in j, hρ0 j]) hq_in
    (fun j l h => hq_UV l (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, h⟩)))
  obtain ⟨r₂, φ₂, hr₂_pos, hφ₂_fix, hφ₂_mv⟩ := exists_2d_disj_center_move_diffeo hη0 hη1 q u hq_inj hu_inj
    hq_in (fun j => by linarith [hu_in j, hδ0 j])
    (fun j l h => hq_UV j (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨l, Finset.mem_univ l, h.symm⟩)))
  let Rset : Finset ℝ :=
    insert r₁ (insert r₂ (Finset.univ.image ρ ∪ Finset.univ.image δ))
  have hRne : Rset.Nonempty := Finset.insert_nonempty _ _
  let r_s : ℝ := Rset.min' hRne
  have hrs_pos : 0 < r_s := by
    rw [Finset.lt_min'_iff]
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · exact hr₁_pos
    · rcases Finset.mem_insert.mp hx1 with rfl | hx2
      · exact hr₂_pos
      · rcases Finset.mem_union.mp hx2 with hxρ | hxδ
        · rcases Finset.mem_image.mp hxρ with ⟨j, -, rfl⟩; exact hρ0 j
        · rcases Finset.mem_image.mp hxδ with ⟨j, -, rfl⟩; exact hδ0 j
  have hrs_le_r1 : r_s ≤ r₁ := Finset.min'_le Rset _ (Finset.mem_insert_self _ _)
  have hrs_le_r2 : r_s ≤ r₂ := Finset.min'_le Rset _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hrs_le_ρ : ∀ j, r_s ≤ ρ j := fun j =>
    Finset.min'_le Rset _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩))))
  have hrs_le_δ : ∀ j, r_s ≤ δ j := fun j =>
    Finset.min'_le Rset _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩))))
  obtain ⟨ψ_v, hψv_fix, hψv_sc⟩ := exists_2d_disj_disc_scale_diffeo hη0 v ρ r_s hrs_pos hrs_le_ρ hv_in hv_disj
  obtain ⟨ψ_u, hψu_fix, hψu_sc⟩ := exists_2d_disj_disc_scale_diffeo hη0 u δ r_s hrs_pos hrs_le_δ hu_in hu_disj
  let ψ : SmoothEucDiffeo 2 := ((ψ_v.trans φ₁).trans φ₂).trans ψ_u.symm
  refine ⟨ψ, fun z hz => ?_, fun j w hw => ?_⟩
  · change ψ_u.toEquiv.symm (φ₂.toEquiv (φ₁.toEquiv (ψ_v.toEquiv z))) = z
    rw [hψv_fix z hz, hφ₁_fix z hz, hφ₂_fix z hz]
    exact ψ_u.toEquiv.symm_apply_eq.mpr (hψu_fix z hz).symm
  · change ψ_u.toEquiv.symm (φ₂.toEquiv (φ₁.toEquiv (ψ_v.toEquiv (v j + ρ j • w)))) = u j + δ j • w
    rw [hψv_sc j w hw]
    have hrw1 : ‖r_s • w‖ ≤ r₁ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrs_pos]
      calc r_s * ‖w‖ ≤ r_s * 1 := mul_le_mul_of_nonneg_left hw hrs_pos.le
        _ = r_s := mul_one _
        _ ≤ r₁ := hrs_le_r1
    have hrw2 : ‖r_s • w‖ ≤ r₂ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrs_pos]
      calc r_s * ‖w‖ ≤ r_s * 1 := mul_le_mul_of_nonneg_left hw hrs_pos.le
        _ = r_s := mul_one _
        _ ≤ r₂ := hrs_le_r2
    rw [hφ₁_mv j (r_s • w) hrw1, hφ₂_mv j (r_s • w) hrw2]
    exact ψ_u.toEquiv.symm_apply_eq.mpr (hψu_sc j w hw).symm

/-- Explicit Möbius pair-of-pants map `w ↦ -1 + 1 / (4w)` in real coordinates on `Euc2 \ {0}`:
maps `D² \ (B°((1/3, 0), 1/6) ∪ B°((-1/12, 0), 1/6))` conformally and bijectively onto the
punctured annulus `{z | 1/2 ≤ ‖z‖ ≤ 2 ∧ 1/4 ≤ ‖z + (1, 0)‖}`! -/
def mobiusPants2D (w : Euc2) : Euc2 :=
  let d : ℝ := 4 * (w 0 ^ 2 + w 1 ^ 2)
  WithLp.toLp 2 ![-1 + w 0 / d, -(w 1) / d]

/-- Explicit inverse `z ↦ 1 / (4(z + 1))` of `mobiusPants2D` on `Euc2 \ {(-1, 0)}`. -/
def mobiusPants2DInv (z : Euc2) : Euc2 :=
  let d : ℝ := 4 * ((z 0 + 1) ^ 2 + z 1 ^ 2)
  WithLp.toLp 2 ![(z 0 + 1) / d, -(z 1) / d]

/-- Inner `-`-hole center `(1/3, 0)` of `mobiusPants2D` (radius `1/6`, maps onto `‖z‖ = 1/2`). -/
def pantsHoleNeg : Euc2 := WithLp.toLp 2 ![(1 / 3 : ℝ), 0]

/-- Inner `+`-hole center `(-1/12, 0)` of `mobiusPants2D` (radius `1/6`, maps onto `‖z‖ = 2`). -/
def pantsHolePos : Euc2 := WithLp.toLp 2 ![-(1 / 12 : ℝ), 0]

lemma euc2_norm_sq_expand (w : Euc2) : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]

lemma mobiusPants2D_leftInv {w : Euc2} (hw : w ≠ 0) :
    mobiusPants2DInv (mobiusPants2D w) = w := by
  have hsq_pos : 0 < w 0 ^ 2 + w 1 ^ 2 := by
    rw [← euc2_norm_sq_expand]; exact sq_pos_of_pos (norm_pos_iff.mpr hw)
  have hd_ne : 4 * (w 0 ^ 2 + w 1 ^ 2) ≠ 0 := by positivity
  ext i; fin_cases i
  · change (-1 + w 0 / (4 * (w 0 ^ 2 + w 1 ^ 2)) + 1) /
        (4 * ((-1 + w 0 / (4 * (w 0 ^ 2 + w 1 ^ 2)) + 1) ^ 2 +
          (-(w 1) / (4 * (w 0 ^ 2 + w 1 ^ 2))) ^ 2)) = w 0
    field_simp [hd_ne, hsq_pos.ne']; ring
  · change -(-(w 1) / (4 * (w 0 ^ 2 + w 1 ^ 2))) /
        (4 * ((-1 + w 0 / (4 * (w 0 ^ 2 + w 1 ^ 2)) + 1) ^ 2 +
          (-(w 1) / (4 * (w 0 ^ 2 + w 1 ^ 2))) ^ 2)) = w 1
    field_simp [hd_ne, hsq_pos.ne']; ring

lemma mobiusPants2D_rightInv {z : Euc2} (hz : z ≠ torusAntiE0) :
    mobiusPants2D (mobiusPants2DInv z) = z := by
  have hsq_pos : 0 < (z 0 + 1) ^ 2 + z 1 ^ 2 := by
    have hne : z - torusAntiE0 ≠ 0 := sub_ne_zero.mpr hz
    have hp : 0 < ‖z - torusAntiE0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    rw [euc2_norm_sq_expand] at hp
    simpa [torusAntiE0, sub_neg_eq_add] using hp
  have hd_ne : 4 * ((z 0 + 1) ^ 2 + z 1 ^ 2) ≠ 0 := by positivity
  ext i; fin_cases i
  · change -1 + ((z 0 + 1) / (4 * ((z 0 + 1) ^ 2 + z 1 ^ 2))) /
        (4 * (((z 0 + 1) / (4 * ((z 0 + 1) ^ 2 + z 1 ^ 2))) ^ 2 +
          (-(z 1) / (4 * ((z 0 + 1) ^ 2 + z 1 ^ 2))) ^ 2)) = z 0
    field_simp [hd_ne, hsq_pos.ne']; ring
  · change -(-(z 1) / (4 * ((z 0 + 1) ^ 2 + z 1 ^ 2))) /
        (4 * (((z 0 + 1) / (4 * ((z 0 + 1) ^ 2 + z 1 ^ 2))) ^ 2 +
          (-(z 1) / (4 * ((z 0 + 1) ^ 2 + z 1 ^ 2))) ^ 2)) = z 1
    field_simp [hd_ne, hsq_pos.ne']

lemma contDiffOn_mobiusPants2D : ContDiffOn ℝ ∞ mobiusPants2D {w : Euc2 | w ≠ 0} := by
  let p0 : Euc2 → ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1 : Euc2 → ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hp0 : ContDiffOn ℝ ∞ p0 {w : Euc2 | w ≠ 0} := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffOn
  have hp1 : ContDiffOn ℝ ∞ p1 {w : Euc2 | w ≠ 0} := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffOn
  have hd : ContDiffOn ℝ ∞ (fun w : Euc2 => 4 * (p0 w ^ 2 + p1 w ^ 2)) {w : Euc2 | w ≠ 0} :=
    contDiffOn_const.mul ((hp0.pow 2).add (hp1.pow 2))
  have hdnz : ∀ w ∈ {w : Euc2 | w ≠ 0}, 4 * (p0 w ^ 2 + p1 w ^ 2) ≠ 0 := fun w hw => by
    have hpos : 0 < w 0 ^ 2 + w 1 ^ 2 := by
      rw [← euc2_norm_sq_expand]; exact sq_pos_of_pos (norm_pos_iff.mpr hw)
    change 4 * (w 0 ^ 2 + w 1 ^ 2) ≠ 0; positivity
  have hpi : ContDiffOn ℝ ∞
      (fun w : Euc2 => fun i : Fin 2 => ![-1 + p0 w / (4 * (p0 w ^ 2 + p1 w ^ 2)),
        -(p1 w) / (4 * (p0 w ^ 2 + p1 w ^ 2))] i) {w : Euc2 | w ≠ 0} := by
    refine contDiffOn_pi.mpr fun i => ?_
    fin_cases i
    · exact contDiffOn_const.add (hp0.div hd hdnz)
    · exact hp1.neg.div hd hdnz
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn hpi

lemma contDiffOn_mobiusPants2DInv : ContDiffOn ℝ ∞ mobiusPants2DInv {z : Euc2 | z ≠ torusAntiE0} := by
  let p0 : Euc2 → ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1 : Euc2 → ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hp0 : ContDiffOn ℝ ∞ p0 {z : Euc2 | z ≠ torusAntiE0} :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffOn
  have hp1 : ContDiffOn ℝ ∞ p1 {z : Euc2 | z ≠ torusAntiE0} :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffOn
  have hd : ContDiffOn ℝ ∞ (fun z : Euc2 => 4 * ((p0 z + 1) ^ 2 + p1 z ^ 2)) {z : Euc2 | z ≠ torusAntiE0} :=
    contDiffOn_const.mul (((hp0.add contDiffOn_const).pow 2).add (hp1.pow 2))
  have hdnz : ∀ z ∈ {z : Euc2 | z ≠ torusAntiE0}, 4 * ((p0 z + 1) ^ 2 + p1 z ^ 2) ≠ 0 := fun z hz => by
    have hne : z - torusAntiE0 ≠ 0 := sub_ne_zero.mpr hz
    have hp : 0 < ‖z - torusAntiE0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    rw [euc2_norm_sq_expand] at hp
    have hpos : 0 < (z 0 + 1) ^ 2 + z 1 ^ 2 := by simpa [torusAntiE0, sub_neg_eq_add] using hp
    change 4 * ((z 0 + 1) ^ 2 + z 1 ^ 2) ≠ 0; positivity
  have hpi : ContDiffOn ℝ ∞
      (fun z : Euc2 => fun i : Fin 2 => ![(p0 z + 1) / (4 * ((p0 z + 1) ^ 2 + p1 z ^ 2)),
        -(p1 z) / (4 * ((p0 z + 1) ^ 2 + p1 z ^ 2))] i) {z : Euc2 | z ≠ torusAntiE0} := by
    refine contDiffOn_pi.mpr fun i => ?_
    fin_cases i
    · exact (hp0.add contDiffOn_const).div hd hdnz
    · exact hp1.neg.div hd hdnz
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn hpi

lemma mobiusPants2D_ne_anti {w : Euc2} (hw : w ≠ 0) : mobiusPants2D w ≠ torusAntiE0 := by
  intro hEq
  have h := mobiusPants2D_leftInv hw
  have hsq : (w 0) ^ 2 + (w 1) ^ 2 > 0 := by
    rw [← euc2_norm_sq_expand]; exact sq_pos_of_pos (norm_pos_iff.mpr hw)
  have h0 := congrArg (fun z : Euc2 => z 0) hEq
  have h1 := congrArg (fun z : Euc2 => z 1) hEq
  simp only [mobiusPants2D, torusAntiE0, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have hw0 : w 0 = 0 := by
    have : w 0 / (4 * (w 0 ^ 2 + w 1 ^ 2)) = 0 := by linarith
    exact (div_eq_zero_iff.mp this).resolve_right (by positivity)
  have hw1 : w 1 = 0 := by
    have : -(w 1) / (4 * (w 0 ^ 2 + w 1 ^ 2)) = 0 := h1
    have := (div_eq_zero_iff.mp this).resolve_right (by positivity)
    linarith
  rw [hw0, hw1] at hsq; norm_num at hsq

lemma mobiusPants2D_bijective_fderiv {w : Euc2} (hw : w ≠ 0) :
    Function.Bijective (fderiv ℝ mobiusPants2D w) := by
  have hopen1 : IsOpen {z : Euc2 | z ≠ 0} := isOpen_ne
  have hopen2 : IsOpen {z : Euc2 | z ≠ torusAntiE0} := isOpen_ne
  have h1 : DifferentiableAt ℝ mobiusPants2D w :=
    (contDiffOn_mobiusPants2D.contDiffAt (hopen1.mem_nhds hw)).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ mobiusPants2DInv (mobiusPants2D w) :=
    (contDiffOn_mobiusPants2DInv.contDiffAt (hopen2.mem_nhds (mobiusPants2D_ne_anti hw))).differentiableAt (by simp)
  have hcomp : fderiv ℝ mobiusPants2DInv (mobiusPants2D w) ∘L fderiv ℝ mobiusPants2D w =
      ContinuousLinearMap.id ℝ Euc2 := by
    rw [← fderiv_comp w h2 h1]
    have hev : (mobiusPants2DInv ∘ mobiusPants2D) =ᶠ[𝓝 w] id :=
      Filter.eventually_of_mem (hopen1.mem_nhds hw) fun z hz => mobiusPants2D_leftInv hz
    rw [hev.fderiv_eq, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ mobiusPants2D w) := fun u v huv => by
    have hu := congrArg (fun L : Euc2 →L[ℝ] Euc2 => L u) hcomp
    have hv := congrArg (fun L : Euc2 →L[ℝ] Euc2 => L v) hcomp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hu hv
    rw [← hu, huv, hv]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

lemma mobiusPants2D_dist_anti {w : Euc2} (hw : w ≠ 0) :
    ‖mobiusPants2D w - torusAntiE0‖ = 1 / (4 * ‖w‖) := by
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hsq : ‖mobiusPants2D w - torusAntiE0‖ ^ 2 = (1 / (4 * ‖w‖)) ^ 2 := by
    rw [euc2_norm_sq_expand]
    have hwsq : w 0 ^ 2 + w 1 ^ 2 = ‖w‖ ^ 2 := (euc2_norm_sq_expand w).symm
    have hsub0 : (mobiusPants2D w - torusAntiE0) 0 = w 0 / (4 * ‖w‖ ^ 2) := by
      simp [mobiusPants2D, torusAntiE0, hwsq]
    have hsub1 : (mobiusPants2D w - torusAntiE0) 1 = -(w 1) / (4 * ‖w‖ ^ 2) := by
      simp [mobiusPants2D, torusAntiE0, hwsq]
    rw [hsub0, hsub1]
    have hne : ‖w‖ ≠ 0 := hwn.ne'
    field_simp [hne]
    nlinarith [hwsq]
  nlinarith [norm_nonneg (mobiusPants2D w - torusAntiE0), div_pos one_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hwn)]

lemma mobiusPants2D_norm_ge_half_iff {w : Euc2} (hw : w ≠ 0) :
    (1 / 2 : ℝ) ≤ ‖mobiusPants2D w‖ ↔ (1 / 6 : ℝ) ≤ ‖w - pantsHoleNeg‖ := by
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have h1 : (1 / 2 : ℝ) ≤ ‖mobiusPants2D w‖ ↔ (1 / 4 : ℝ) ≤ ‖mobiusPants2D w‖ ^ 2 :=
    ⟨fun h => by nlinarith, fun h => by nlinarith [norm_nonneg (mobiusPants2D w)]⟩
  have h2 : (1 / 6 : ℝ) ≤ ‖w - pantsHoleNeg‖ ↔ (1 / 36 : ℝ) ≤ ‖w - pantsHoleNeg‖ ^ 2 :=
    ⟨fun h => by nlinarith, fun h => by nlinarith [norm_nonneg (w - pantsHoleNeg)]⟩
  rw [h1, h2, euc2_norm_sq_expand, euc2_norm_sq_expand]
  have hwsq : w 0 ^ 2 + w 1 ^ 2 = ‖w‖ ^ 2 := (euc2_norm_sq_expand w).symm
  have hL : (mobiusPants2D w 0) ^ 2 + (mobiusPants2D w 1) ^ 2 =
      1 - w 0 / (2 * ‖w‖ ^ 2) + 1 / (16 * ‖w‖ ^ 2) := by
    simp only [mobiusPants2D, Matrix.cons_val_zero, Matrix.cons_val_one, hwsq]
    have hne : ‖w‖ ≠ 0 := hwn.ne'
    field_simp [hne]
    nlinarith [hwsq]
  have hR : ((w - pantsHoleNeg) 0) ^ 2 + ((w - pantsHoleNeg) 1) ^ 2 =
      ‖w‖ ^ 2 - (2 / 3 : ℝ) * w 0 + 1 / 9 := by
    simp only [PiLp.sub_apply, pantsHoleNeg, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [hwsq]
  rw [hL, hR]
  have hmul : 0 < 16 * ‖w‖ ^ 2 := by positivity
  constructor <;> intro h
  · have h' : (1 / 4 : ℝ) * (16 * ‖w‖ ^ 2) ≤ (1 - w 0 / (2 * ‖w‖ ^ 2) + 1 / (16 * ‖w‖ ^ 2)) * (16 * ‖w‖ ^ 2) :=
      mul_le_mul_of_nonneg_right h hmul.le
    have hne : ‖w‖ ≠ 0 := hwn.ne'
    field_simp [hne] at h'
    linarith
  · rw [← mul_le_mul_iff_right₀ hmul]
    have hne : ‖w‖ ≠ 0 := hwn.ne'
    field_simp [hne]
    linarith

lemma mobiusPants2D_norm_le_two_iff {w : Euc2} (hw : w ≠ 0) :
    ‖mobiusPants2D w‖ ≤ 2 ↔ (1 / 6 : ℝ) ≤ ‖w - pantsHolePos‖ := by
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have h1 : ‖mobiusPants2D w‖ ≤ 2 ↔ ‖mobiusPants2D w‖ ^ 2 ≤ 4 :=
    ⟨fun h => by nlinarith [norm_nonneg (mobiusPants2D w)], fun h => by nlinarith [norm_nonneg (mobiusPants2D w)]⟩
  have h2 : (1 / 6 : ℝ) ≤ ‖w - pantsHolePos‖ ↔ (1 / 36 : ℝ) ≤ ‖w - pantsHolePos‖ ^ 2 :=
    ⟨fun h => by nlinarith, fun h => by nlinarith [norm_nonneg (w - pantsHolePos)]⟩
  rw [h1, h2, euc2_norm_sq_expand, euc2_norm_sq_expand]
  have hwsq : w 0 ^ 2 + w 1 ^ 2 = ‖w‖ ^ 2 := (euc2_norm_sq_expand w).symm
  have hL : (mobiusPants2D w 0) ^ 2 + (mobiusPants2D w 1) ^ 2 =
      1 - w 0 / (2 * ‖w‖ ^ 2) + 1 / (16 * ‖w‖ ^ 2) := by
    simp only [mobiusPants2D, Matrix.cons_val_zero, Matrix.cons_val_one, hwsq]
    have hne : ‖w‖ ≠ 0 := hwn.ne'
    field_simp [hne]
    nlinarith [hwsq]
  have hR : ((w - pantsHolePos) 0) ^ 2 + ((w - pantsHolePos) 1) ^ 2 =
      ‖w‖ ^ 2 + (1 / 6 : ℝ) * w 0 + 1 / 144 := by
    simp only [PiLp.sub_apply, pantsHolePos, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [hwsq]
  rw [hL, hR]
  have hmul : 0 < 16 * ‖w‖ ^ 2 := by positivity
  constructor <;> intro h
  · have h' : (1 - w 0 / (2 * ‖w‖ ^ 2) + 1 / (16 * ‖w‖ ^ 2)) * (16 * ‖w‖ ^ 2) ≤ 4 * (16 * ‖w‖ ^ 2) :=
      mul_le_mul_of_nonneg_right h hmul.le
    have hne : ‖w‖ ≠ 0 := hwn.ne'
    field_simp [hne] at h'
    linarith
  · rw [← mul_le_mul_iff_right₀ hmul]
    have hne : ‖w‖ ≠ 0 := hwn.ne'
    field_simp [hne]
    linarith

lemma mobiusPants2D_ne_zero_of_outside_pos {w : Euc2} (hw : (1 / 12 : ℝ) < ‖w - pantsHolePos‖) :
    w ≠ 0 := by
  intro h0; subst h0
  have hn : ‖(0 : Euc2) - pantsHolePos‖ = 1 / 12 := by
    have hsq : ‖(0 : Euc2) - pantsHolePos‖ ^ 2 = (1 / 12 : ℝ) ^ 2 := by
      rw [euc2_norm_sq_expand]; simp [pantsHolePos]
    nlinarith [norm_nonneg ((0 : Euc2) - pantsHolePos)]
  linarith

/-! #### Section 1.4.3 — Multi-Puncture Stage Re-Indexing (`ofMultiPuncturedBase`) & Multi-Puncture Grope Attachment -/

/-- Helper: `‖punctureCenter g j‖ + punctureRadius g < 1 / 4` for all `1 ≤ g` and `j : Fin g`. -/
lemma punctureCenter_norm_add_radius_lt_quarter {g : ℕ} (hg : 1 ≤ g) (j : Fin g) :
    ‖punctureCenter g j‖ + punctureRadius g < 1 / 4 := by
  by_cases h0 : punctureCenter g j = 0
  · rw [h0, norm_zero, zero_add]
    have hrad : punctureRadius g = 1 / (16 * (g : ℝ)) := rfl
    have hg1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
    rw [hrad]; rw [div_lt_iff₀ (by positivity)]; linarith
  · have hpos : 0 < ‖punctureCenter g j‖ := norm_pos_iff.mpr h0
    let e : Euc2 := ‖punctureCenter g j‖⁻¹ • punctureCenter g j
    have he1 : ‖e‖ = 1 := by
      dsimp only [e]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
    let x : Euc2 := punctureCenter g j + punctureRadius g • e
    have hx_sub : ‖x - punctureCenter g j‖ ≤ punctureRadius g := by
      dsimp only [x]; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (punctureRadius_pos hg), he1, mul_one]
    have hx_lt : ‖x‖ < 1 / 4 := punctureBall_norm_lt_quarter hg j hx_sub
    have hx_eq : x = (1 + punctureRadius g / ‖punctureCenter g j‖) • punctureCenter g j := by
      dsimp only [x, e]
      rw [add_smul, one_smul, smul_smul, div_eq_mul_inv]
    have hx_norm : ‖x‖ = ‖punctureCenter g j‖ + punctureRadius g := by
      have hpr_pos : 0 < punctureRadius g := punctureRadius_pos hg
      rw [hx_eq, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity : (0 : ℝ) < 1 + punctureRadius g / ‖punctureCenter g j‖),
        add_mul, one_mul, div_mul_cancel₀ _ hpos.ne']
    linarith

/-- Helper: `torusBasisAMap p` and `torusBasisBMap p` lie in `modelPuncturedTorus4D \ modelPuncturedTorus4DInt`
and are mutually disjoint! -/
private lemma torusBasis_mem_and_disjoint :
    (∀ p : attachingRegion,
      torusBasisAMap p ∈ modelPuncturedTorus4D ∧
      torusBasisAMap p ∉ modelPuncturedTorus4DInt ∧
      torusBasisAMap p ∉ (fun q : BoundaryS1 × BoundaryS1 × ClosedD2 =>
        torusThickMap q.1.1 q.2.1.1 q.2.2.1) '' {q | (q.1, q.2.1) ∈ torusPuncturedBdry}) ∧
    (∀ p : attachingRegion,
      torusBasisBMap p ∈ modelPuncturedTorus4D ∧
      torusBasisBMap p ∉ modelPuncturedTorus4DInt ∧
      torusBasisBMap p ∉ (fun q : BoundaryS1 × BoundaryS1 × ClosedD2 =>
        torusThickMap q.1.1 q.2.1.1 q.2.2.1) '' {q | (q.1, q.2.1) ∈ torusPuncturedBdry}) ∧
    Disjoint (Set.range torusBasisAMap) (Set.range torusBasisBMap) := by
  have hnorm_anti_sub_base : ∀ (a : ℝ), |a| ≤ 1 / 8 →
      (1 / 16 : ℝ) < ‖rotAngle2D a torusAntiE0 - torusBaseE0‖ ^ 2 := fun a ha => by
    have hcos : (1 / 2 : ℝ) ≤ Real.cos a := by
      have h1 := Real.one_sub_sq_div_two_le_cos (x := a)
      have ha2 : a ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by nlinarith [abs_le.mp ha]
      linarith
    have hx0 : (rotAngle2D a torusAntiE0 - torusBaseE0) 0 = -(Real.cos a + 1) := by
      simp [rotAngle2D, torusAntiE0, torusBaseE0]; ring
    have hge : ‖rotAngle2D a torusAntiE0 - torusBaseE0‖ ^ 2 ≥ (-(Real.cos a + 1)) ^ 2 := by
      rw [euc2_norm_sq_expand, hx0]; nlinarith [sq_nonneg ((rotAngle2D a torusAntiE0 - torusBaseE0) 1)]
    nlinarith
  have hv_norm1 : ∀ (a : ℝ) (e : Euc2), ‖e‖ = 1 → ‖rotAngle2D a e‖ = 1 := fun a e he => by
    rw [norm_rotAngle2D, he]
  have hcoord_abs : ∀ (v : Euc2) (i : Fin 2), ‖v‖ ≤ 1 → |v i| ≤ 1 := fun v i hv => by
    have hsq := euc2_norm_sq_expand v
    have hci : v i ^ 2 ≤ 1 := by
      fin_cases i
      · change v 0 ^ 2 ≤ 1; nlinarith [sq_nonneg (v 1), norm_nonneg v]
      · change v 1 ^ 2 ≤ 1; nlinarith [sq_nonneg (v 0), norm_nonneg v]
    rw [abs_le]; constructor <;> nlinarith
  have htor_inj : ∀ {θ₁ φ₁ v₁ θ₂ φ₂ v₂ : Euc2},
      ‖θ₁‖ = 1 → ‖φ₁‖ = 1 → ‖v₁‖ ≤ 1 →
      ‖θ₂‖ = 1 → ‖φ₂‖ = 1 → ‖v₂‖ ≤ 1 →
      torusThickMap θ₁ φ₁ v₁ = torusThickMap θ₂ φ₂ v₂ →
      θ₁ = θ₂ ∧ φ₁ = φ₂ ∧ v₁ = v₂ := by
    intro θ₁ φ₁ v₁ θ₂ φ₂ v₂ hθ₁ hφ₁ hv₁ hθ₂ hφ₂ hv₂ hEq
    have h1 := congrArg (fun z => (euc4ToEuc2Prod z).1) hEq
    have h2 := congrArg (fun z => (euc4ToEuc2Prod z).2) hEq
    simp only [torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4] at h1 h2
    have hpos1 : 0 < 1 + (1 / 4 : ℝ) * v₁ 0 := by linarith [(abs_le.mp (hcoord_abs v₁ 0 hv₁)).1]
    have hpos2 : 0 < 1 + (1 / 4 : ℝ) * v₂ 0 := by linarith [(abs_le.mp (hcoord_abs v₂ 0 hv₂)).1]
    have hpos1' : 0 < 1 + (1 / 4 : ℝ) * v₁ 1 := by linarith [(abs_le.mp (hcoord_abs v₁ 1 hv₁)).1]
    have hpos2' : 0 < 1 + (1 / 4 : ℝ) * v₂ 1 := by linarith [(abs_le.mp (hcoord_abs v₂ 1 hv₂)).1]
    have hn1 := congrArg norm h1
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hpos1.le, Real.norm_of_nonneg hpos2.le,
      hθ₁, hθ₂, mul_one, mul_one] at hn1
    have hn2 := congrArg norm h2
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hpos1'.le, Real.norm_of_nonneg hpos2'.le,
      hφ₁, hφ₂, mul_one, mul_one] at hn2
    have hv0 : v₁ 0 = v₂ 0 := by linarith
    have hv1' : v₁ 1 = v₂ 1 := by linarith
    have hv_eq : v₁ = v₂ := by ext i; fin_cases i; exact hv0; exact hv1'
    rw [hv0] at h1; rw [hv1'] at h2
    exact ⟨smul_right_injective Euc2 hpos2.ne' h1, smul_right_injective Euc2 hpos2'.ne' h2, hv_eq⟩
  have hnorm_e0 : ‖torusBaseE0‖ = 1 := by
    have hsq : ‖torusBaseE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusBaseE0]
    nlinarith [norm_nonneg torusBaseE0]
  have hnorm_anti : ‖torusAntiE0‖ = 1 := by
    have hsq : ‖torusAntiE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusAntiE0]
    nlinarith [norm_nonneg torusAntiE0]
  have hw_abs : ∀ (p : attachingRegion) (i : Fin 2), |(1 / 8 : ℝ) * (p.1.2 : Euc2) i| ≤ 1 / 8 := fun p i => by
    have hci := hcoord_abs (p.1.2 : Euc2) i (mem_closedBall_zero_iff.mp p.1.2.2)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; linarith
  refine ⟨fun p => ?_, fun p => ?_, ?_⟩
  · let θ : BoundaryS1 := ⟨p.1.1.1, p.2⟩
    let φ : BoundaryS1 := ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0,
      mem_sphere_zero_iff_norm.mpr (hv_norm1 _ _ hnorm_anti)⟩
    let v : ClosedD2 := ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1) torusBaseE0,
      mem_closedBall_zero_iff.mpr (hv_norm1 _ _ hnorm_e0).le⟩
    have hgt : (1 / 16 : ℝ) < ‖(θ : Euc2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc2) - torusBaseE0‖ ^ 2 := by
      have h1 := hnorm_anti_sub_base _ (hw_abs p 0)
      nlinarith [sq_nonneg ‖(θ : Euc2) - torusBaseE0‖]
    refine ⟨⟨((θ, φ), v), ⟨hgt.le, trivial⟩, rfl⟩, ?_, ?_⟩
    · rintro ⟨⟨⟨θ', φ'⟩, v'⟩, ⟨-, hv'_open⟩, hEq⟩
      obtain ⟨-, -, hv_eq⟩ := htor_inj (mem_sphere_zero_iff_norm.mp θ'.2) (mem_sphere_zero_iff_norm.mp φ'.2)
        (mem_closedBall_zero_iff.mp v'.2) (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2)
        (mem_closedBall_zero_iff.mp v.2) hEq
      have hlt : ‖(v' : Euc2)‖ < 1 := mem_ball_zero_iff.mp hv'_open
      have h1 : ‖(v : Euc2)‖ = 1 := hv_norm1 _ _ hnorm_e0
      rw [hv_eq] at hlt; linarith
    · rintro ⟨⟨θ', φ', v'⟩, hbd, hEq⟩
      obtain ⟨hθe, hφe, -⟩ := htor_inj (mem_sphere_zero_iff_norm.mp θ'.2) (mem_sphere_zero_iff_norm.mp φ'.2)
        (mem_closedBall_zero_iff.mp v'.2) (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2)
        (mem_closedBall_zero_iff.mp v.2) hEq
      have hbd' : ‖(θ' : Euc2) - torusBaseE0‖ ^ 2 + ‖(φ' : Euc2) - torusBaseE0‖ ^ 2 = 1 / 16 := hbd
      rw [hθe, hφe] at hbd'; linarith
  · let θ : BoundaryS1 := ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0,
      mem_sphere_zero_iff_norm.mpr (hv_norm1 _ _ hnorm_anti)⟩
    let φ : BoundaryS1 := ⟨p.1.1.1, p.2⟩
    let v : ClosedD2 := ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1) torusAntiE0,
      mem_closedBall_zero_iff.mpr (hv_norm1 _ _ hnorm_anti).le⟩
    have hgt : (1 / 16 : ℝ) < ‖(θ : Euc2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc2) - torusBaseE0‖ ^ 2 := by
      have h1 := hnorm_anti_sub_base _ (hw_abs p 0)
      nlinarith [sq_nonneg ‖(φ : Euc2) - torusBaseE0‖]
    refine ⟨⟨((θ, φ), v), ⟨hgt.le, trivial⟩, rfl⟩, ?_, ?_⟩
    · rintro ⟨⟨⟨θ', φ'⟩, v'⟩, ⟨-, hv'_open⟩, hEq⟩
      obtain ⟨-, -, hv_eq⟩ := htor_inj (mem_sphere_zero_iff_norm.mp θ'.2) (mem_sphere_zero_iff_norm.mp φ'.2)
        (mem_closedBall_zero_iff.mp v'.2) (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2)
        (mem_closedBall_zero_iff.mp v.2) hEq
      have hlt : ‖(v' : Euc2)‖ < 1 := mem_ball_zero_iff.mp hv'_open
      have h1 : ‖(v : Euc2)‖ = 1 := hv_norm1 _ _ hnorm_anti
      rw [hv_eq] at hlt; linarith
    · rintro ⟨⟨θ', φ', v'⟩, hbd, hEq⟩
      obtain ⟨hθe, hφe, -⟩ := htor_inj (mem_sphere_zero_iff_norm.mp θ'.2) (mem_sphere_zero_iff_norm.mp φ'.2)
        (mem_closedBall_zero_iff.mp v'.2) (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2)
        (mem_closedBall_zero_iff.mp v.2) hEq
      have hbd' : ‖(θ' : Euc2) - torusBaseE0‖ ^ 2 + ‖(φ' : Euc2) - torusBaseE0‖ ^ 2 = 1 / 16 := hbd
      rw [hθe, hφe] at hbd'; linarith
  · rw [Set.disjoint_left]
    rintro _ ⟨pA, rfl⟩ ⟨pB, hEq⟩
    obtain ⟨-, -, hv_eq⟩ := htor_inj
      (hv_norm1 _ _ hnorm_anti) (mem_sphere_zero_iff_norm.mp pB.2) (hv_norm1 _ _ hnorm_anti).le
      (mem_sphere_zero_iff_norm.mp pA.2) (hv_norm1 _ _ hnorm_anti) (hv_norm1 _ _ hnorm_e0).le hEq
    have h0 := congrArg (fun z : Euc2 => z 0) hv_eq
    simp only [rotAngle2D, torusAntiE0, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one] at h0
    have hcA : (1 / 2 : ℝ) ≤ Real.cos ((1 / 8 : ℝ) * (pA.1.2 : Euc2) 1) := by
      have h1 := Real.one_sub_sq_div_two_le_cos (x := (1 / 8 : ℝ) * (pA.1.2 : Euc2) 1)
      have ha2 : ((1 / 8 : ℝ) * (pA.1.2 : Euc2) 1) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by nlinarith [abs_le.mp (hw_abs pA 1)]
      linarith
    have hcB : (1 / 2 : ℝ) ≤ Real.cos ((1 / 8 : ℝ) * (pB.1.2 : Euc2) 1) := by
      have h1 := Real.one_sub_sq_div_two_le_cos (x := (1 / 8 : ℝ) * (pB.1.2 : Euc2) 1)
      have ha2 : ((1 / 8 : ℝ) * (pB.1.2 : Euc2) 1) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by nlinarith [abs_le.mp (hw_abs pB 1)]
      linarith
    linarith

/-- Helper: `torusBasisAMap` and `torusBasisBMap` are continuous and injective (hence topological embeddings
on compact `attachingRegion`). -/
private lemma isEmbedding_torusBasisMap :
    Topology.IsEmbedding torusBasisAMap ∧ Topology.IsEmbedding torusBasisBMap := by
  have : CompactSpace attachingRegion := by
    have hcl : IsClosed {p : StandardHandle | (p.1 : Euc2) ∈ Metric.sphere (0 : Euc2) 1} :=
      isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)
    have : CompactSpace StandardHandle := by
      have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
      infer_instance
    exact isCompact_iff_compactSpace.mp hcl.isCompact
  have hrot_cont : ∀ (e : Euc2), Continuous (fun t : ℝ => rotAngle2D t e) := fun e => by
    unfold rotAngle2D
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (Real.continuous_cos.mul continuous_const).sub (Real.continuous_sin.mul continuous_const)
    · exact (Real.continuous_sin.mul continuous_const).add (Real.continuous_cos.mul continuous_const)
  have hthick_cont : Continuous (fun q : Euc2 × Euc2 × Euc2 => torusThickMap q.1 q.2.1 q.2.2) := by
    unfold torusThickMap
    have h1 : Continuous (fun q : Euc2 × Euc2 × Euc2 => (1 + (1 / 4 : ℝ) * q.2.2 0) • q.1) :=
      (continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
        (continuous_snd.comp continuous_snd)))).smul continuous_fst
    have h2 : Continuous (fun q : Euc2 × Euc2 × Euc2 => (1 + (1 / 4 : ℝ) * q.2.2 1) • q.2.1) :=
      (continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
        (continuous_snd.comp continuous_snd)))).smul (continuous_fst.comp continuous_snd)
    exact contDiff_euc2ProdToEuc4.continuous.comp (h1.prodMk h2)
  have hrot_inj : ∀ {e : Euc2}, ‖e‖ = 1 → ∀ {a b : ℝ}, |a| ≤ 1 / 8 → |b| ≤ 1 / 8 →
      rotAngle2D a e = rotAngle2D b e → a = b := by
    intro e he a b ha hb hEq
    have h0 := congrArg (fun z : Euc2 => z 0) hEq
    have h1 := congrArg (fun z : Euc2 => z 1) hEq
    simp only [rotAngle2D, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have hsin : Real.sin (a - b) * (e 0 ^ 2 + e 1 ^ 2) = 0 := by
      rw [Real.sin_sub]
      have : (Real.sin a * Real.cos b - Real.cos a * Real.sin b) * (e 0 ^ 2 + e 1 ^ 2) =
          (Real.cos a * e 0 - Real.sin a * e 1 - (Real.cos b * e 0 - Real.sin b * e 1)) *
            (-(Real.sin b * e 0 + Real.cos b * e 1)) +
          (Real.sin a * e 0 + Real.cos a * e 1 - (Real.sin b * e 0 + Real.cos b * e 1)) *
            (Real.cos b * e 0 - Real.sin b * e 1) := by ring
      rw [this, h0, h1]; ring
    have hesq : e 0 ^ 2 + e 1 ^ 2 = 1 := by rw [← euc2_norm_sq_expand, he]; norm_num
    rw [hesq, mul_one] at hsin
    have hab : a - b ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      have hpi := Real.two_le_pi
      exact ⟨by linarith [(abs_le.mp ha).1, (abs_le.mp hb).2], by linarith [(abs_le.mp ha).2, (abs_le.mp hb).1]⟩
    have h0' : a - b = 0 := Real.injOn_sin hab ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      (by simpa [Real.sin_zero] using hsin)
    linarith
  have hnorm_e0 : ‖torusBaseE0‖ = 1 := by
    have hsq : ‖torusBaseE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusBaseE0]
    nlinarith [norm_nonneg torusBaseE0]
  have hnorm_anti : ‖torusAntiE0‖ = 1 := by
    have hsq : ‖torusAntiE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusAntiE0]
    nlinarith [norm_nonneg torusAntiE0]
  have hcoord_abs : ∀ (v : Euc2) (i : Fin 2), ‖v‖ ≤ 1 → |v i| ≤ 1 := fun v i hv => by
    have hsq := euc2_norm_sq_expand v
    have hci : v i ^ 2 ≤ 1 := by
      fin_cases i
      · change v 0 ^ 2 ≤ 1; nlinarith [sq_nonneg (v 1), norm_nonneg v]
      · change v 1 ^ 2 ≤ 1; nlinarith [sq_nonneg (v 0), norm_nonneg v]
    rw [abs_le]; constructor <;> nlinarith
  have hw_abs : ∀ (p : attachingRegion) (i : Fin 2), |(1 / 8 : ℝ) * (p.1.2 : Euc2) i| ≤ 1 / 8 := fun p i => by
    have hci := hcoord_abs (p.1.2 : Euc2) i (mem_closedBall_zero_iff.mp p.1.2.2)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; linarith
  have htor_inj : ∀ {θ₁ φ₁ v₁ θ₂ φ₂ v₂ : Euc2},
      ‖θ₁‖ = 1 → ‖φ₁‖ = 1 → ‖v₁‖ ≤ 1 → ‖θ₂‖ = 1 → ‖φ₂‖ = 1 → ‖v₂‖ ≤ 1 →
      torusThickMap θ₁ φ₁ v₁ = torusThickMap θ₂ φ₂ v₂ → θ₁ = θ₂ ∧ φ₁ = φ₂ ∧ v₁ = v₂ := by
    intro θ₁ φ₁ v₁ θ₂ φ₂ v₂ hθ₁ hφ₁ hv₁ hθ₂ hφ₂ hv₂ hEq
    have h1 := congrArg (fun z => (euc4ToEuc2Prod z).1) hEq
    have h2 := congrArg (fun z => (euc4ToEuc2Prod z).2) hEq
    simp only [torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4] at h1 h2
    have hpos : ∀ (v : Euc2) (i : Fin 2), ‖v‖ ≤ 1 → 0 < 1 + (1 / 4 : ℝ) * v i := fun v i hv => by
      linarith [(abs_le.mp (hcoord_abs v i hv)).1]
    have hp10 := hpos v₁ 0 hv₁; have hp20 := hpos v₂ 0 hv₂
    have hp11 := hpos v₁ 1 hv₁; have hp21 := hpos v₂ 1 hv₂
    have hn1 := congrArg norm h1
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hp10.le, Real.norm_of_nonneg hp20.le, hθ₁, hθ₂, mul_one, mul_one] at hn1
    have hn2 := congrArg norm h2
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hp11.le, Real.norm_of_nonneg hp21.le, hφ₁, hφ₂, mul_one, mul_one] at hn2
    have hv0 : v₁ 0 = v₂ 0 := by linarith
    have hv1' : v₁ 1 = v₂ 1 := by linarith
    have hv_eq : v₁ = v₂ := by ext i; fin_cases i; exact hv0; exact hv1'
    rw [hv0] at h1; rw [hv1'] at h2
    exact ⟨smul_right_injective Euc2 hp20.ne' h1, smul_right_injective Euc2 hp21.ne' h2, hv_eq⟩
  have hcontA : Continuous torusBasisAMap := by
    refine hthick_cont.comp ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (((hrot_cont torusAntiE0).comp (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
        (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))))).prodMk
       ((hrot_cont torusBaseE0).comp (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
        (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))))))
  have hcontB : Continuous torusBasisBMap := by
    refine hthick_cont.comp (((hrot_cont torusAntiE0).comp (continuous_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
        (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))))).prodMk
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).prodMk
       ((hrot_cont torusAntiE0).comp (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
        (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))))))
  refine ⟨(hcontA.isClosedEmbedding fun p₁ p₂ hEq => ?_).isEmbedding,
    (hcontB.isClosedEmbedding fun p₁ p₂ hEq => ?_).isEmbedding⟩
  · obtain ⟨hθ, hφ, hv⟩ := htor_inj
      (mem_sphere_zero_iff_norm.mp p₁.2) (by rw [norm_rotAngle2D, hnorm_anti]) (by rw [norm_rotAngle2D, hnorm_e0])
      (mem_sphere_zero_iff_norm.mp p₂.2) (by rw [norm_rotAngle2D, hnorm_anti]) (by rw [norm_rotAngle2D, hnorm_e0]) hEq
    have hw0 := hrot_inj hnorm_anti (hw_abs p₁ 0) (hw_abs p₂ 0) hφ
    have hw1 := hrot_inj hnorm_e0 (hw_abs p₁ 1) (hw_abs p₂ 1) hv
    apply Subtype.ext; apply Prod.ext
    · exact Subtype.ext hθ
    · apply Subtype.ext; ext i; fin_cases i
      · change (p₁.1.2 : Euc2) 0 = (p₂.1.2 : Euc2) 0; linarith
      · change (p₁.1.2 : Euc2) 1 = (p₂.1.2 : Euc2) 1; linarith
  · obtain ⟨hθ, hφ, hv⟩ := htor_inj
      (by rw [norm_rotAngle2D, hnorm_anti]) (mem_sphere_zero_iff_norm.mp p₁.2) (by rw [norm_rotAngle2D, hnorm_anti])
      (by rw [norm_rotAngle2D, hnorm_anti]) (mem_sphere_zero_iff_norm.mp p₂.2) (by rw [norm_rotAngle2D, hnorm_anti]) hEq
    have hw0 := hrot_inj hnorm_anti (hw_abs p₁ 0) (hw_abs p₂ 0) hθ
    have hw1 := hrot_inj hnorm_anti (hw_abs p₁ 1) (hw_abs p₂ 1) hv
    apply Subtype.ext; apply Prod.ext
    · exact Subtype.ext hφ
    · apply Subtype.ext; ext i; fin_cases i
      · change (p₁.1.2 : Euc2) 0 = (p₂.1.2 : Euc2) 0; linarith
      · change (p₁.1.2 : Euc2) 1 = (p₂.1.2 : Euc2) 1; linarith

/-- **Universal Multi-Puncture Stage Constructor (`SmoothModelSurfaceStage4D.ofMultiPuncturedBase`)**:
Given ANY smooth embedded `g`-punctured base map `F` on `StandardHandle \ ⋃ j, B°(u j, δ j) × D²`
(`1 ≤ g`, arbitrary pairwise disjoint holes inside `OpenD2`) glued smoothly along each hole seam
`S¹(u j, δ j) × D²` to `g` pairwise disjoint punctured tori `torusMap j` (with open interior at each
seam), applies `exists_2d_disc_moving_diffeo` to move the `g` holes onto the canonical
`(punctureCenter g j, punctureRadius g)` and produces a **LITERAL `SmoothModelSurfaceStage4D b`**
preserving the exact thickening, interior, core surface, and all `torusMap j`s! -/
def SmoothModelSurfaceStage4D.ofMultiPuncturedBase
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    {g : ℕ} (hg : 1 ≤ g)
    (u : Fin g → Euc2) (δ : Fin g → ℝ)
    (hδ0 : ∀ j, 0 < δ j)
    (hu_in : ∀ j, ‖u j‖ + δ j < 1)
    (hu_disj : Pairwise fun j₁ j₂ => δ j₁ + δ j₂ < ‖u j₁ - u j₂‖)
    (F : Euc4 → M) (UF : Set Euc4)
    (hUF_open : IsOpen UF)
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F UF)
    (hF_bij : ∀ x ∈ UF, Function.Bijective (fderiv ℝ (chartAt Euc4 (F x) ∘ F) x))
    (hF_dom : handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc2) - u j‖} ⊆ UF)
    (hF_inj : Set.InjOn F (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc2) - u j‖}))
    (hF_K : Disjoint (F '' (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc2) - u j‖})) K)
    (hF_b : ∀ p : attachingRegion, F (handleToEuc4 p.1) = b.map p)
    (torusMap : Fin g → Euc4 → M) (torusOpenDom : Fin g → Set Euc4)
    (htor_open : ∀ j, IsOpen (torusOpenDom j))
    (htor_cd : ∀ j, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (torusMap j) (torusOpenDom j))
    (htor_bij : ∀ j, ∀ x ∈ torusOpenDom j,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (torusMap j x) ∘ torusMap j) x))
    (htor_dom : ∀ j, modelPuncturedTorus4D ⊆ torusOpenDom j)
    (htor_inj : ∀ j, Set.InjOn (torusMap j) modelPuncturedTorus4D)
    (htor_pw : Pairwise fun j₁ j₂ : Fin g =>
      Disjoint (torusMap j₁ '' modelPuncturedTorus4D) (torusMap j₂ '' modelPuncturedTorus4D))
    (htor_K : ∀ j, Disjoint (torusMap j '' modelPuncturedTorus4D) K)
    (seamParam : Fin g → (BoundaryS1 ≃ₜ torusPuncturedBdry))
    (hseam_glue : ∀ (j : Fin g) (p : attachingRegion),
      F (handleToEuc4 (⟨u j + δ j • (p.1.1 : Euc2), by
        rw [mem_closedBall_zero_iff]
        calc ‖u j + δ j • (p.1.1 : Euc2)‖ ≤ ‖u j‖ + ‖δ j • (p.1.1 : Euc2)‖ := norm_add_le _ _
          _ = ‖u j‖ + δ j := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hδ0 j),
              mem_sphere_zero_iff_norm.mp p.2, mul_one]
          _ ≤ 1 := (hu_in j).le⟩, p.1.2)) =
      torusMap j (torusThickMap
        (seamParam j ⟨p.1.1.1, p.2⟩).1.1.1
        (seamParam j ⟨p.1.1.1, p.2⟩).1.2.1
        p.1.2.1))
    (hbase_inter_torus : ∀ j : Fin g,
      (F '' (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin g, δ l ≤ ‖(p.1 : Euc2) - u l‖})) ∩
        (torusMap j '' modelPuncturedTorus4D) =
      F '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc2) - u j‖ = δ j}))
    (hseam_open : ∀ (j : Fin g) (p : StandardHandle),
      ‖(p.1 : Euc2) - u j‖ = δ j → (p.2 : Euc2) ∈ OpenD2 →
      ∃ W : Set M, IsOpen W ∧ F (handleToEuc4 p) ∈ W ∧
        W ⊆ F '' (handleToEuc4 '' (handleInterior ∩ {q : StandardHandle | ∀ l : Fin g, δ l < ‖(q.1 : Euc2) - u l‖})) ∪
          (torusMap j '' modelPuncturedTorus4DInt) ∪
          F '' (handleToEuc4 '' ({q : StandardHandle | ‖(q.1 : Euc2) - u j‖ = δ j} ∩ {q : StandardHandle | (q.2 : Euc2) ∈ OpenD2}))) :
    { S : SmoothModelSurfaceStage4D b //
      ∃ hG : S.toThickened.genus = g,
        S.toThickened.thickening =
          F '' (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc2) - u j‖}) ∪
          ⋃ j : Fin g, torusMap j '' modelPuncturedTorus4D ∧
        (∀ (j : Fin g) (p : attachingRegion),
          (S.toThickened.basisA (j.cast hG.symm)).map p = torusMap j (torusBasisAMap p)) ∧
        (∀ (j : Fin g) (p : attachingRegion),
          (S.toThickened.basisB (j.cast hG.symm)).map p = torusMap j (torusBasisBMap p)) } := by
  classical
  -- Step 1: Pick `η ∈ (0, 1/2]` so every `closedBall (u j) (δ j)` and `closedBall (punctureCenter g j) (punctureRadius g)`
  -- lies strictly inside `ball 0 (1 - η)`!
  let gaps : Finset ℝ := insert (1 / 2 : ℝ) (Finset.univ.image fun j : Fin g => 1 - (‖u j‖ + δ j))
  have hgne : gaps.Nonempty := Finset.insert_nonempty _ _
  let η : ℝ := (gaps.min' hgne) / 2
  have hη_pos : 0 < η := by
    dsimp only [η]; apply half_pos; rw [Finset.lt_min'_iff]
    intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
    · norm_num
    · rcases Finset.mem_image.mp hx' with ⟨j, -, rfl⟩; linarith [hu_in j]
  have hη_le_quarter : η ≤ 1 / 4 := by
    have hle : gaps.min' hgne ≤ 1 / 2 := Finset.min'_le gaps _ (Finset.mem_insert_self _ _)
    dsimp only [η]; linarith
  have hu_in_η : ∀ j, ‖u j‖ + δ j < 1 - η := fun j => by
    have hle : gaps.min' hgne ≤ 1 - (‖u j‖ + δ j) :=
      Finset.min'_le gaps _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩))
    have hpos_m : 0 < gaps.min' hgne := by dsimp only [η] at hη_pos; linarith
    dsimp only [η]; linarith
  have hv_in_η : ∀ j : Fin g, ‖punctureCenter g j‖ + punctureRadius g < 1 - η := fun j => by
    linarith [punctureCenter_norm_add_radius_lt_quarter hg j, hη_le_quarter]
  have hv_disj : Pairwise fun j₁ j₂ : Fin g =>
      punctureRadius g + punctureRadius g < ‖punctureCenter g j₁ - punctureCenter g j₂‖ := fun j₁ j₂ hne => by
    have hsep := punctureCenter_sep hg hne
    have hrad : punctureRadius g = 1 / (16 * (g : ℝ)) := rfl
    have hpos : (0 : ℝ) < 1 / (16 * (g : ℝ)) := by positivity
    rw [hrad] at hsep ⊢; linarith
  have hψ_ex := exists_2d_disc_moving_diffeo hη_pos (by linarith)
    u (punctureCenter g) δ (fun _ => punctureRadius g) hδ0 (fun _ => punctureRadius_pos hg)
    hu_in_η hv_in_η hu_disj hv_disj
  let ψ : SmoothEucDiffeo 2 := hψ_ex.choose
  have hψ_fix := hψ_ex.choose_spec.1
  have hψ_map := hψ_ex.choose_spec.2
  -- 4D lift `Ψ4 (u, v) = (ψ u, v)`
  let Ψ4 : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (ψ.toEquiv (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  let Ψ4Inv : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (ψ.toEquiv.symm (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  have hΨ4_cd : ContDiff ℝ ∞ Ψ4 :=
    euc2ProdToEuc4CLM.contDiff.comp ((ψ.contDiff_toFun.comp euc4FstCLM.contDiff).prodMk euc4SndCLM.contDiff)
  have hΨ4Inv_cd : ContDiff ℝ ∞ Ψ4Inv :=
    euc2ProdToEuc4CLM.contDiff.comp ((ψ.contDiff_invFun.comp euc4FstCLM.contDiff).prodMk euc4SndCLM.contDiff)
  have hΨ4_left : ∀ z, Ψ4Inv (Ψ4 z) = z := fun z => by
    dsimp only [Ψ4Inv, Ψ4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, ψ.toEquiv.symm_apply_apply]
    exact euc2ProdToEuc4_euc4ToEuc2Prod z
  have hΨ4_right : ∀ z, Ψ4 (Ψ4Inv z) = z := fun z => by
    dsimp only [Ψ4Inv, Ψ4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, ψ.toEquiv.apply_symm_apply]
    exact euc2ProdToEuc4_euc4ToEuc2Prod z
  have hΨ4_bij_fd : ∀ z : Euc4, Function.Bijective (fderiv ℝ Ψ4 z) := fun z => by
    have h1 := (hΨ4_cd.differentiable (by simp)) z
    have h2 := (hΨ4Inv_cd.differentiable (by simp)) (Ψ4 z)
    have hcomp : fderiv ℝ Ψ4Inv (Ψ4 z) ∘L fderiv ℝ Ψ4 z = ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp z h2 h1]
      have hId : (Ψ4Inv ∘ Ψ4) = id := funext hΨ4_left
      rw [hId, fderiv_id]
    have hinj : Function.Injective (fderiv ℝ Ψ4 z) := fun w₁ w₂ hw => by
      have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L w₁) hcomp
      have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L w₂) hcomp
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
      rw [← ha, hw, hb]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  -- Key set bijections of `ψ`:
  have hψ_norm_le1 : ∀ z : Euc2, ‖ψ.toEquiv z‖ ≤ 1 ↔ ‖z‖ ≤ 1 := fun z => by
    constructor <;> intro h
    · by_contra hgt; push Not at hgt
      have hfix := hψ_fix z (by linarith)
      rw [hfix] at h; linarith
    · by_contra hgt; push Not at hgt
      have hfix := hψ_fix (ψ.toEquiv z) (by linarith)
      have hzEq : ψ.toEquiv z = z := ψ.toEquiv.injective hfix
      rw [hzEq] at hgt; linarith
  have hψ_norm_lt1 : ∀ z : Euc2, ‖ψ.toEquiv z‖ < 1 ↔ ‖z‖ < 1 := fun z => by
    constructor <;> intro h
    · by_contra hge; push Not at hge
      have hfix := hψ_fix z (by linarith)
      rw [hfix] at h; linarith
    · by_contra hge; push Not at hge
      have hfix := hψ_fix (ψ.toEquiv z) (by linarith)
      have hzEq : ψ.toEquiv z = z := ψ.toEquiv.injective hfix
      rw [hzEq] at hge; linarith
  have hψ_ball_iff : ∀ (j : Fin g) (z : Euc2),
      ‖ψ.toEquiv z - u j‖ < δ j ↔ ‖z - punctureCenter g j‖ < punctureRadius g := fun j z => by
    constructor
    · intro hlt
      let w : Euc2 := (δ j)⁻¹ • (ψ.toEquiv z - u j)
      have hw1 : ‖w‖ < 1 := by
        dsimp only [w]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hδ0 j),
          inv_mul_eq_div, div_lt_one (hδ0 j)]; exact hlt
      have hmap := hψ_map j w hw1.le
      have hEq : u j + δ j • w = ψ.toEquiv z := by
        dsimp only [w]; rw [smul_smul, mul_inv_cancel₀ (hδ0 j).ne', one_smul, add_sub_cancel]
      rw [hEq] at hmap
      have hzEq : punctureCenter g j + punctureRadius g • w = z := ψ.toEquiv.injective hmap
      rw [← hzEq, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (punctureRadius_pos hg)]
      nlinarith [punctureRadius_pos hg]
    · intro hlt
      let w : Euc2 := (punctureRadius g)⁻¹ • (z - punctureCenter g j)
      have hw1 : ‖w‖ < 1 := by
        dsimp only [w]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (punctureRadius_pos hg),
          inv_mul_eq_div, div_lt_one (punctureRadius_pos hg)]; exact hlt
      have hzEq : punctureCenter g j + punctureRadius g • w = z := by
        dsimp only [w]; rw [smul_smul, mul_inv_cancel₀ (punctureRadius_pos hg).ne', one_smul, add_sub_cancel]
      rw [← hzEq, hψ_map j w hw1.le, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (hδ0 j)]
      nlinarith [hδ0 j]
  have hψ_sphere_iff : ∀ (j : Fin g) (z : Euc2),
      ‖ψ.toEquiv z - u j‖ = δ j ↔ ‖z - punctureCenter g j‖ = punctureRadius g := fun j z => by
    constructor
    · intro heq
      let w : Euc2 := (δ j)⁻¹ • (ψ.toEquiv z - u j)
      have hw1 : ‖w‖ = 1 := by
        dsimp only [w]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hδ0 j), heq, inv_mul_cancel₀ (hδ0 j).ne']
      have hmap := hψ_map j w hw1.le
      have hEq : u j + δ j • w = ψ.toEquiv z := by
        dsimp only [w]; rw [smul_smul, mul_inv_cancel₀ (hδ0 j).ne', one_smul, add_sub_cancel]
      rw [hEq] at hmap
      have hzEq : punctureCenter g j + punctureRadius g • w = z := ψ.toEquiv.injective hmap
      rw [← hzEq, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (punctureRadius_pos hg), hw1, mul_one]
    · intro heq
      let w : Euc2 := (punctureRadius g)⁻¹ • (z - punctureCenter g j)
      have hw1 : ‖w‖ = 1 := by
        dsimp only [w]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (punctureRadius_pos hg),
          heq, inv_mul_cancel₀ (punctureRadius_pos hg).ne']
      have hzEq : punctureCenter g j + punctureRadius g • w = z := by
        dsimp only [w]; rw [smul_smul, mul_inv_cancel₀ (punctureRadius_pos hg).ne', one_smul, add_sub_cancel]
      rw [← hzEq, hψ_map j w hw1.le, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (hδ0 j), hw1, mul_one]
  -- Induced `baseMap := F ∘ Ψ4` on `baseDom := Ψ4 ⁻¹' UF`!
  let baseM : Euc4 → M := F ∘ Ψ4
  let baseDom : Set Euc4 := Ψ4 ⁻¹' UF
  have hbaseDom_open : IsOpen baseDom := hUF_open.preimage hΨ4_cd.continuous
  have hbaseM_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ baseM baseDom :=
    hF_cd.comp hΨ4_cd.contMDiff.contMDiffOn fun _ hz => hz
  have hbaseM_bij : ∀ x ∈ baseDom,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (baseM x) ∘ baseM) x) := fun x hx => by
    have h1 : DifferentiableAt ℝ (chartAt Euc4 (F (Ψ4 x)) ∘ F) (Ψ4 x) := by
      have hcd := hF_cd.contMDiffAt (hUF_open.mem_nhds hx)
      have hch := (contMDiffAt_iff.mp hcd).2
      simpa [modelWithCornersSelf_coe, Function.comp_def] using
        (hch.differentiableWithinAt (by simp)).differentiableAt (by simp [modelWithCornersSelf_coe])
    have h2 : DifferentiableAt ℝ Ψ4 x := (hΨ4_cd.differentiable (by simp)) x
    have hcomp : fderiv ℝ (chartAt Euc4 (baseM x) ∘ baseM) x =
        fderiv ℝ (chartAt Euc4 (F (Ψ4 x)) ∘ F) (Ψ4 x) ∘L fderiv ℝ Ψ4 x :=
      fderiv_comp x h1 h2
    rw [hcomp]
    exact (hF_bij (Ψ4 x) hx).comp (hΨ4_bij_fd x)
  let puncSrc : Set StandardHandle := {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc2) - u j‖}
  have hΨ4_punc_img : Ψ4 '' (handleToEuc4 '' puncturedDiscBase g hg) = handleToEuc4 '' puncSrc := by
    ext y; constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      let q : StandardHandle := (⟨ψ.toEquiv (p.1 : Euc2),
        mem_closedBall_zero_iff.mpr ((hψ_norm_le1 _).mpr (mem_closedBall_zero_iff.mp p.1.2))⟩, p.2)
      refine ⟨q, fun j => ?_, by simp [Ψ4, handleToEuc4, q]⟩
      exact not_lt.mp fun hlt => not_lt.mpr (hp j) ((hψ_ball_iff j p.1.1).mp hlt)
    · rintro ⟨q, hq, rfl⟩
      let p : StandardHandle := (⟨ψ.toEquiv.symm (q.1 : Euc2),
        mem_closedBall_zero_iff.mpr ((hψ_norm_le1 _).mp (by rw [ψ.toEquiv.apply_symm_apply]; exact mem_closedBall_zero_iff.mp q.1.2))⟩, q.2)
      refine ⟨handleToEuc4 p, ⟨p, fun j => ?_, rfl⟩, ?_⟩
      · exact not_lt.mp fun hlt => not_lt.mpr (hq j) (by
          have h1 := (hψ_ball_iff j (ψ.toEquiv.symm (q.1 : Euc2))).mpr hlt
          rwa [ψ.toEquiv.apply_symm_apply] at h1)
      · simp [Ψ4, handleToEuc4, p]
  have hbase_sub_dom : handleToEuc4 '' puncturedDiscBase g hg ⊆ baseDom := fun z hz =>
    hF_dom (hΨ4_punc_img ▸ ⟨z, hz, rfl⟩)
  have hbase_inj : Set.InjOn baseM (handleToEuc4 '' puncturedDiscBase g hg) := fun x₁ hx₁ x₂ hx₂ hEq => by
    have h1 := hF_inj (hΨ4_punc_img ▸ ⟨x₁, hx₁, rfl⟩) (hΨ4_punc_img ▸ ⟨x₂, hx₂, rfl⟩) hEq
    have := congrArg Ψ4Inv h1; rwa [hΨ4_left, hΨ4_left] at this
  have hbase_img_eq : baseM '' (handleToEuc4 '' puncturedDiscBase g hg) = F '' (handleToEuc4 '' puncSrc) := by
    rw [Set.image_comp, hΨ4_punc_img]
  have hagrees_b : ∀ p : attachingRegion, baseM (handleToEuc4 p.1) = b.map p := fun p => by
    have hfix : ψ.toEquiv (p.1.1 : Euc2) = (p.1.1 : Euc2) :=
      hψ_fix _ (by rw [mem_sphere_zero_iff_norm.mp p.2]; linarith)
    have hΨp : Ψ4 (handleToEuc4 p.1) = handleToEuc4 p.1 := by
      simp [Ψ4, handleToEuc4, hfix]
    change F (Ψ4 (handleToEuc4 p.1)) = b.map p
    rw [hΨp, hF_b p]
  have hΨ4_seam_img : ∀ j : Fin g,
      Ψ4 '' (handleToEuc4 '' punctureSeam g j) =
        handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc2) - u j‖ = δ j} := fun j => by
    ext y; constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      let q : StandardHandle := (⟨ψ.toEquiv (p.1 : Euc2),
        mem_closedBall_zero_iff.mpr ((hψ_norm_le1 _).mpr (mem_closedBall_zero_iff.mp p.1.2))⟩, p.2)
      exact ⟨q, (hψ_sphere_iff j p.1.1).mpr hp, by simp [Ψ4, handleToEuc4, q]⟩
    · rintro ⟨q, hq, rfl⟩
      let p : StandardHandle := (⟨ψ.toEquiv.symm (q.1 : Euc2),
        mem_closedBall_zero_iff.mpr ((hψ_norm_le1 _).mp (by rw [ψ.toEquiv.apply_symm_apply]; exact mem_closedBall_zero_iff.mp q.1.2))⟩, q.2)
      refine ⟨handleToEuc4 p, ⟨p, (hψ_sphere_iff j (ψ.toEquiv.symm q.1.1)).mp (by rwa [ψ.toEquiv.apply_symm_apply]), rfl⟩,
        by simp [Ψ4, handleToEuc4, p]⟩
  have hseam_glue' : ∀ (j : Fin g) (p : attachingRegion),
      baseM (handleToEuc4 (punctureSeamMap g hg j p)) =
        torusMap j (torusThickMap
          (seamParam j ⟨p.1.1.1, p.2⟩).1.1.1
          (seamParam j ⟨p.1.1.1, p.2⟩).1.2.1
          p.1.2.1) := fun j p => by
    change F (Ψ4 (handleToEuc4 (punctureSeamMap g hg j p))) = _
    have hmap : ψ.toEquiv (punctureCenter g j + punctureRadius g • (p.1.1 : Euc2)) = u j + δ j • (p.1.1 : Euc2) :=
      hψ_map j (p.1.1 : Euc2) (mem_sphere_zero_iff_norm.mp p.2).le
    have hΨeq : Ψ4 (handleToEuc4 (punctureSeamMap g hg j p)) =
        handleToEuc4 (⟨u j + δ j • (p.1.1 : Euc2), by
          rw [mem_closedBall_zero_iff]
          calc ‖u j + δ j • (p.1.1 : Euc2)‖ ≤ ‖u j‖ + ‖δ j • (p.1.1 : Euc2)‖ := norm_add_le _ _
            _ = ‖u j‖ + δ j := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hδ0 j),
                mem_sphere_zero_iff_norm.mp p.2, mul_one]
            _ ≤ 1 := (hu_in j).le⟩, p.1.2) := by
      simp [Ψ4, handleToEuc4, punctureSeamMap, hmap]
    rw [hΨeq]; exact hseam_glue j p
  have hbase_inter_torus' : ∀ j : Fin g,
      (baseM '' (handleToEuc4 '' puncturedDiscBase g hg)) ∩ (torusMap j '' modelPuncturedTorus4D) =
        baseM '' (handleToEuc4 '' punctureSeam g j) := fun j => by
    rw [hbase_img_eq, hbase_inter_torus j, Set.image_comp, hΨ4_seam_img j]
  -- Thickening, interior, core, basisA, basisB
  let thickSet : Set M :=
    baseM '' (handleToEuc4 '' puncturedDiscBase g hg) ∪ ⋃ j : Fin g, torusMap j '' modelPuncturedTorus4D
  have hthick_cpt : IsCompact thickSet := by
    have hcpt_t : IsCompact modelPuncturedTorus4D := by
      have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc2) 1)
      have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
      have hcl : IsClosed torusPunctured2D :=
        isClosed_le continuous_const
          ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
           (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
      have hcont : Continuous (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 =>
          torusThickMap p.1.1.1 p.1.2.1 p.2.1) := by
        unfold torusThickMap
        have h1 : Continuous (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 =>
            (1 + (1 / 4 : ℝ) * (p.2 : Euc2) 0) • (p.1.1 : Euc2)) :=
          (continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
            (continuous_subtype_val.comp continuous_snd)))).smul
              (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))
        have h2 : Continuous (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 =>
            (1 + (1 / 4 : ℝ) * (p.2 : Euc2) 1) • (p.1.2 : Euc2)) :=
          (continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
            (continuous_subtype_val.comp continuous_snd)))).smul
              (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))
        exact contDiff_euc2ProdToEuc4.continuous.comp (h1.prodMk h2)
      exact (hcl.isCompact.prod isCompact_univ).image hcont
    exact (((isCompact_puncturedDiscBase g hg).image isEmbedding_handleToEuc4.continuous).image_of_continuousOn
        (hbaseM_cd.continuousOn.mono hbase_sub_dom)).union
      (isCompact_iUnion fun j => hcpt_t.image_of_continuousOn ((htor_cd j).continuousOn.mono (htor_dom j)))
  have hthick_K : Disjoint thickSet K :=
    Disjoint.union_left (hbase_img_eq ▸ hF_K) (disjoint_iUnion_left.mpr htor_K)
  -- Open interior set `intSet'`
  let intSet' : Set M :=
    baseM '' (handleToEuc4 '' (handleInterior ∩
      {p : StandardHandle | ∀ j : Fin g, punctureRadius g < ‖(p.1 : Euc2) - punctureCenter g j‖})) ∪
    (⋃ j : Fin g, torusMap j '' modelPuncturedTorus4DInt) ∪
    (⋃ j : Fin g, baseM '' (handleToEuc4 ''
      (punctureSeam g j ∩ {p : StandardHandle | (p.2 : Euc2) ∈ OpenD2})))
  have hΨ4_baseInt_img :
      Ψ4 '' (handleToEuc4 '' (handleInterior ∩
        {p : StandardHandle | ∀ j : Fin g, punctureRadius g < ‖(p.1 : Euc2) - punctureCenter g j‖})) =
      handleToEuc4 '' (handleInterior ∩ {q : StandardHandle | ∀ l : Fin g, δ l < ‖(q.1 : Euc2) - u l‖}) := by
    ext y; constructor
    · rintro ⟨_, ⟨p, ⟨⟨hp1, hp2⟩, hpr⟩, rfl⟩, rfl⟩
      let q : StandardHandle := (⟨ψ.toEquiv p.1.1,
        mem_closedBall_zero_iff.mpr ((hψ_norm_le1 _).mpr (mem_closedBall_zero_iff.mp p.1.2))⟩, p.2)
      refine ⟨q, ⟨⟨mem_ball_zero_iff.mpr ((hψ_norm_lt1 _).mpr (mem_ball_zero_iff.mp hp1)), hp2⟩, fun l => ?_⟩,
        by simp [Ψ4, handleToEuc4, q]⟩
      have hge : δ l ≤ ‖ψ.toEquiv p.1.1 - u l‖ :=
        not_lt.mp fun hlt => not_lt.mpr (hpr l).le ((hψ_ball_iff l p.1.1).mp hlt)
      have hne : ‖ψ.toEquiv p.1.1 - u l‖ ≠ δ l := fun heq =>
        (hpr l).ne' ((hψ_sphere_iff l p.1.1).mp heq)
      exact lt_of_le_of_ne hge hne.symm
    · rintro ⟨q, ⟨⟨hq1, hq2⟩, hqr⟩, rfl⟩
      let p : StandardHandle := (⟨ψ.toEquiv.symm q.1.1,
        mem_closedBall_zero_iff.mpr ((hψ_norm_le1 _).mp (by rw [ψ.toEquiv.apply_symm_apply]; exact mem_closedBall_zero_iff.mp q.1.2))⟩, q.2)
      refine ⟨handleToEuc4 p, ⟨p, ⟨⟨mem_ball_zero_iff.mpr ((hψ_norm_lt1 _).mp (by rw [ψ.toEquiv.apply_symm_apply]; exact mem_ball_zero_iff.mp hq1)), hq2⟩, fun l => ?_⟩, rfl⟩,
        by simp [Ψ4, handleToEuc4, p]⟩
      have hge : punctureRadius g ≤ ‖ψ.toEquiv.symm q.1.1 - punctureCenter g l‖ :=
        not_lt.mp fun hlt => not_lt.mpr (hqr l).le (by
          have := (hψ_ball_iff l (ψ.toEquiv.symm q.1.1)).mpr hlt; rwa [ψ.toEquiv.apply_symm_apply] at this)
      have hne : ‖ψ.toEquiv.symm q.1.1 - punctureCenter g l‖ ≠ punctureRadius g := fun heq =>
        (hqr l).ne' (by have := (hψ_sphere_iff l (ψ.toEquiv.symm q.1.1)).mpr heq; rwa [ψ.toEquiv.apply_symm_apply] at this)
      exact lt_of_le_of_ne hge hne.symm
  have hΨ4_seamOpen_img : ∀ j : Fin g,
      Ψ4 '' (handleToEuc4 '' (punctureSeam g j ∩ {p : StandardHandle | (p.2 : Euc2) ∈ OpenD2})) =
      handleToEuc4 '' ({q : StandardHandle | ‖(q.1 : Euc2) - u j‖ = δ j} ∩ {q : StandardHandle | (q.2 : Euc2) ∈ OpenD2}) := fun j => by
    ext y; constructor
    · rintro ⟨_, ⟨p, ⟨hps, hpv⟩, rfl⟩, rfl⟩
      let q : StandardHandle := (⟨ψ.toEquiv p.1.1,
        mem_closedBall_zero_iff.mpr ((hψ_norm_le1 _).mpr (mem_closedBall_zero_iff.mp p.1.2))⟩, p.2)
      exact ⟨q, ⟨(hψ_sphere_iff j p.1.1).mpr hps, hpv⟩, by simp [Ψ4, handleToEuc4, q]⟩
    · rintro ⟨q, ⟨hqs, hqv⟩, rfl⟩
      let p : StandardHandle := (⟨ψ.toEquiv.symm q.1.1,
        mem_closedBall_zero_iff.mpr ((hψ_norm_le1 _).mp (by rw [ψ.toEquiv.apply_symm_apply]; exact mem_closedBall_zero_iff.mp q.1.2))⟩, q.2)
      exact ⟨handleToEuc4 p, ⟨p, ⟨(hψ_sphere_iff j (ψ.toEquiv.symm q.1.1)).mp (by rwa [ψ.toEquiv.apply_symm_apply]), hqv⟩, rfl⟩,
        by simp [Ψ4, handleToEuc4, p]⟩
  have hint_open : IsOpen intSet' := by
    have hopen_baseInt : IsOpen (baseM '' (handleToEuc4 '' (handleInterior ∩
        {p : StandardHandle | ∀ j : Fin g, punctureRadius g < ‖(p.1 : Euc2) - punctureCenter g j‖}))) := by
      let W0 : Set Euc4 := {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1 ∧ ‖(euc4ToEuc2Prod z).2‖ < 1 ∧
        ∀ j : Fin g, punctureRadius g < ‖(euc4ToEuc2Prod z).1 - punctureCenter g j‖}
      have hW0_open : IsOpen W0 := by
        have hEq : W0 = {z : Euc4 | ‖euc4FstCLM z‖ < 1} ∩ ({z : Euc4 | ‖euc4SndCLM z‖ < 1} ∩
            ⋂ j : Fin g, {z : Euc4 | punctureRadius g < ‖euc4FstCLM z - punctureCenter g j‖}) := by
          ext z; simp [W0, euc4FstCLM, euc4SndCLM]
        rw [hEq]
        exact (isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
          ((isOpen_lt euc4SndCLM.continuous.norm continuous_const).inter
            (isOpen_iInter_of_finite fun j => isOpen_lt continuous_const
              (euc4FstCLM.continuous.sub continuous_const).norm))
      have hW0_eq : handleToEuc4 '' (handleInterior ∩
          {p : StandardHandle | ∀ j : Fin g, punctureRadius g < ‖(p.1 : Euc2) - punctureCenter g j‖}) = W0 := by
        ext z; constructor
        · rintro ⟨p, ⟨⟨hp1, hp2⟩, hpr⟩, rfl⟩
          exact ⟨by simpa [handleToEuc4] using mem_ball_zero_iff.mp hp1,
            by simpa [handleToEuc4] using mem_ball_zero_iff.mp hp2,
            fun j => by simpa [handleToEuc4] using hpr j⟩
        · rintro ⟨hz1, hz2, hzr⟩
          let p : StandardHandle := (⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hz1.le⟩,
            ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hz2.le⟩)
          exact ⟨p, ⟨⟨mem_ball_zero_iff.mpr hz1, mem_ball_zero_iff.mpr hz2⟩, hzr⟩,
            euc2ProdToEuc4_euc4ToEuc2Prod z⟩
      have hW0_sub : W0 ⊆ baseDom := by
        rw [← hW0_eq]
        exact (Set.image_mono (show handleInterior ∩
          {p : StandardHandle | ∀ j : Fin g, punctureRadius g < ‖(p.1 : Euc2) - punctureCenter g j‖} ⊆
          puncturedDiscBase g hg from fun p hp j => (hp.2 j).le)).trans hbase_sub_dom
      rw [hW0_eq]
      exact isOpen_image_of_contMDiffOn_bijective_fderiv hbaseDom_open hbaseM_cd hbaseM_bij hW0_open hW0_sub
    have hopen_torInt : ∀ j : Fin g, IsOpen (torusMap j '' modelPuncturedTorus4DInt) := fun j => by
      let Wt : Set Euc4 := {z : Euc4 |
        (3 / 4 : ℝ) < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 5 / 4 ∧
        (3 / 4 : ℝ) < ‖(euc4ToEuc2Prod z).2‖ ∧ ‖(euc4ToEuc2Prod z).2‖ < 5 / 4 ∧
        (4 * (‖(euc4ToEuc2Prod z).1‖ - 1)) ^ 2 + (4 * (‖(euc4ToEuc2Prod z).2‖ - 1)) ^ 2 < 1 ∧
        (1 / 16 : ℝ) < ‖‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1 - torusBaseE0‖ ^ 2 +
          ‖‖(euc4ToEuc2Prod z).2‖⁻¹ • (euc4ToEuc2Prod z).2 - torusBaseE0‖ ^ 2}
      have hWt_eq : modelPuncturedTorus4DInt = Wt := by
        ext z; constructor
        · rintro ⟨⟨⟨θ, φ⟩, v⟩, ⟨hq, hv_open⟩, rfl⟩
          have hvlt : ‖(v : Euc2)‖ < 1 := mem_ball_zero_iff.mp hv_open
          have hvsq : (v : Euc2) 0 ^ 2 + (v : Euc2) 1 ^ 2 < 1 := by
            rw [← euc2_norm_sq_expand]; nlinarith [norm_nonneg (v : Euc2)]
          have hv0_abs : |(v : Euc2) 0| < 1 := by
            rw [abs_lt]; constructor <;> nlinarith [sq_nonneg ((v : Euc2) 1)]
          have hv1_abs : |(v : Euc2) 1| < 1 := by
            rw [abs_lt]; constructor <;> nlinarith [sq_nonneg ((v : Euc2) 0)]
          have hr0 : 0 < 1 + (1 / 4 : ℝ) * (v : Euc2) 0 := by linarith [(abs_lt.mp hv0_abs).1]
          have hr1 : 0 < 1 + (1 / 4 : ℝ) * (v : Euc2) 1 := by linarith [(abs_lt.mp hv1_abs).1]
          have hn1 : ‖(1 + (1 / 4 : ℝ) * (v : Euc2) 0) • (θ : Euc2)‖ = 1 + (1 / 4 : ℝ) * (v : Euc2) 0 := by
            rw [norm_smul, Real.norm_of_nonneg hr0.le, mem_sphere_zero_iff_norm.mp θ.2, mul_one]
          have hn2 : ‖(1 + (1 / 4 : ℝ) * (v : Euc2) 1) • (φ : Euc2)‖ = 1 + (1 / 4 : ℝ) * (v : Euc2) 1 := by
            rw [norm_smul, Real.norm_of_nonneg hr1.le, mem_sphere_zero_iff_norm.mp φ.2, mul_one]
          have hu1 : (1 + (1 / 4 : ℝ) * (v : Euc2) 0)⁻¹ • ((1 + (1 / 4 : ℝ) * (v : Euc2) 0) • (θ : Euc2)) = θ.1 := by
            rw [smul_smul, inv_mul_cancel₀ hr0.ne', one_smul]
          have hu2 : (1 + (1 / 4 : ℝ) * (v : Euc2) 1)⁻¹ • ((1 + (1 / 4 : ℝ) * (v : Euc2) 1) • (φ : Euc2)) = φ.1 := by
            rw [smul_smul, inv_mul_cancel₀ hr1.ne', one_smul]
          simp only [Wt, Set.mem_ofPred_eq, torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4, hn1, hn2, hu1, hu2]
          refine ⟨by linarith [(abs_lt.mp hv0_abs).1], by linarith [(abs_lt.mp hv0_abs).2],
            by linarith [(abs_lt.mp hv1_abs).1], by linarith [(abs_lt.mp hv1_abs).2], ?_, hq⟩
          have hcalc : (4 * (1 + 1 / 4 * (v : Euc2) 0 - 1)) ^ 2 + (4 * (1 + 1 / 4 * (v : Euc2) 1 - 1)) ^ 2 =
              (v : Euc2) 0 ^ 2 + (v : Euc2) 1 ^ 2 := by ring
          linarith
        · rintro ⟨h1lo, h1hi, h2lo, h2hi, hvsq, hq⟩
          have h1pos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith
          have h2pos : 0 < ‖(euc4ToEuc2Prod z).2‖ := by linarith
          let θ : BoundaryS1 := ⟨‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1,
            mem_sphere_zero_iff_norm.mpr (by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h1pos, inv_mul_cancel₀ h1pos.ne'])⟩
          let φ : BoundaryS1 := ⟨‖(euc4ToEuc2Prod z).2‖⁻¹ • (euc4ToEuc2Prod z).2,
            mem_sphere_zero_iff_norm.mpr (by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h2pos, inv_mul_cancel₀ h2pos.ne'])⟩
          let v0 : Euc2 := WithLp.toLp 2 ![4 * (‖(euc4ToEuc2Prod z).1‖ - 1), 4 * (‖(euc4ToEuc2Prod z).2‖ - 1)]
          have hv0_lt : ‖v0‖ < 1 := by
            have hsq : ‖v0‖ ^ 2 < 1 := by rw [euc2_norm_sq_expand]; simpa [v0] using hvsq
            nlinarith [norm_nonneg v0]
          let v : ClosedD2 := ⟨v0, mem_closedBall_zero_iff.mpr hv0_lt.le⟩
          refine ⟨((θ, φ), v), ⟨hq, mem_ball_zero_iff.mpr hv0_lt⟩, ?_⟩
          unfold torusThickMap
          have hc1 : 1 + (1 / 4 : ℝ) * (v : Euc2) 0 = ‖(euc4ToEuc2Prod z).1‖ := by
            change 1 + (1 / 4 : ℝ) * (4 * (‖(euc4ToEuc2Prod z).1‖ - 1)) = ‖(euc4ToEuc2Prod z).1‖; ring
          have hc2 : 1 + (1 / 4 : ℝ) * (v : Euc2) 1 = ‖(euc4ToEuc2Prod z).2‖ := by
            change 1 + (1 / 4 : ℝ) * (4 * (‖(euc4ToEuc2Prod z).2‖ - 1)) = ‖(euc4ToEuc2Prod z).2‖; ring
          dsimp only; rw [hc1, hc2]
          simp only [θ, φ, smul_smul, mul_inv_cancel₀ h1pos.ne', mul_inv_cancel₀ h2pos.ne', one_smul]
          exact euc2ProdToEuc4_euc4ToEuc2Prod z
      have hWt_open : IsOpen Wt := by
        let A : Set Euc4 := {z : Euc4 | (3 / 4 : ℝ) < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 5 / 4 ∧
          (3 / 4 : ℝ) < ‖(euc4ToEuc2Prod z).2‖ ∧ ‖(euc4ToEuc2Prod z).2‖ < 5 / 4}
        have hA_open : IsOpen A :=
          (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
            ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
              ((isOpen_lt continuous_const euc4SndCLM.continuous.norm).inter
                (isOpen_lt euc4SndCLM.continuous.norm continuous_const)))
        have hA_cont1 : ContinuousOn (fun z : Euc4 => ‖euc4FstCLM z‖⁻¹ • euc4FstCLM z) A :=
          (euc4FstCLM.continuous.norm.continuousOn.inv₀ fun z hz => by
            change ‖(euc4ToEuc2Prod z).1‖ ≠ 0; linarith [hz.1]).smul euc4FstCLM.continuous.continuousOn
        have hA_cont2 : ContinuousOn (fun z : Euc4 => ‖euc4SndCLM z‖⁻¹ • euc4SndCLM z) A :=
          (euc4SndCLM.continuous.norm.continuousOn.inv₀ fun z hz => by
            change ‖(euc4ToEuc2Prod z).2‖ ≠ 0; linarith [hz.2.2.1]).smul euc4SndCLM.continuous.continuousOn
        have hV1 : IsOpen {z : Euc4 | (4 * (‖euc4FstCLM z‖ - 1)) ^ 2 + (4 * (‖euc4SndCLM z‖ - 1)) ^ 2 < 1} :=
          isOpen_lt (((continuous_const.mul (euc4FstCLM.continuous.norm.sub continuous_const)).pow 2).add
            ((continuous_const.mul (euc4SndCLM.continuous.norm.sub continuous_const)).pow 2)) continuous_const
        have hA_q : ContinuousOn (fun z : Euc4 =>
            ‖‖euc4FstCLM z‖⁻¹ • euc4FstCLM z - torusBaseE0‖ ^ 2 +
            ‖‖euc4SndCLM z‖⁻¹ • euc4SndCLM z - torusBaseE0‖ ^ 2) A :=
          ((hA_cont1.sub continuousOn_const).norm.pow 2).add ((hA_cont2.sub continuousOn_const).norm.pow 2)
        have hEq : Wt = (A ∩ {z : Euc4 | (1 / 16 : ℝ) <
            ‖‖euc4FstCLM z‖⁻¹ • euc4FstCLM z - torusBaseE0‖ ^ 2 +
            ‖‖euc4SndCLM z‖⁻¹ • euc4SndCLM z - torusBaseE0‖ ^ 2}) ∩
            {z : Euc4 | (4 * (‖euc4FstCLM z‖ - 1)) ^ 2 + (4 * (‖euc4SndCLM z‖ - 1)) ^ 2 < 1} := by
          ext z; simp only [Wt, A, Set.mem_inter_iff, Set.mem_ofPred_eq, euc4FstCLM, euc4SndCLM,
            ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
          tauto
        rw [hEq]
        exact (hA_q.isOpen_inter_preimage hA_open isOpen_Ioi).inter hV1
      have hWt_sub : Wt ⊆ torusOpenDom j := by
        rw [← hWt_eq]
        exact (Set.image_mono (show torusPuncturedInt2D ×ˢ {v : ClosedD2 | (v : Euc2) ∈ OpenD2} ⊆
          torusPunctured2D ×ˢ Set.univ from fun p hp => ⟨torusPuncturedInt2D_subset hp.1, trivial⟩)).trans (htor_dom j)
      rw [hWt_eq]
      exact isOpen_image_of_contMDiffOn_bijective_fderiv (htor_open j) (htor_cd j) (htor_bij j) hWt_open hWt_sub
    rw [isOpen_iff_mem_nhds]
    rintro y ((hy | hy) | hy)
    · exact Filter.mem_of_superset (hopen_baseInt.mem_nhds hy) (subset_union_of_subset_left subset_union_left _)
    · rcases mem_iUnion.mp hy with ⟨j, hyj⟩
      exact Filter.mem_of_superset ((hopen_torInt j).mem_nhds hyj)
        (subset_union_of_subset_left (subset_union_of_subset_right
          (subset_iUnion (fun l : Fin g => torusMap l '' modelPuncturedTorus4DInt) j) _) _)
    · rcases mem_iUnion.mp hy with ⟨j, _, ⟨p, ⟨hps, hpv⟩, rfl⟩, rfl⟩
      let q : StandardHandle := (⟨ψ.toEquiv p.1.1,
        mem_closedBall_zero_iff.mpr ((hψ_norm_le1 _).mpr (mem_closedBall_zero_iff.mp p.1.2))⟩, p.2)
      have hqs : ‖(q.1 : Euc2) - u j‖ = δ j := (hψ_sphere_iff j p.1.1).mpr hps
      obtain ⟨W, hW_open, hFqW, hW_sub⟩ := hseam_open j q hqs hpv
      have hFq_eq : F (handleToEuc4 q) = baseM (handleToEuc4 p) := by
        change F (handleToEuc4 q) = F (Ψ4 (handleToEuc4 p))
        congr 1; simp [Ψ4, handleToEuc4, q]
      refine Filter.mem_of_superset (hW_open.mem_nhds (hFq_eq ▸ hFqW)) (hW_sub.trans ?_)
      rintro z ((hz | hz) | hz)
      · exact Or.inl (Or.inl (by rwa [Set.image_comp, hΨ4_baseInt_img]))
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hz⟩))
      · exact Or.inr (mem_iUnion.mpr ⟨j, by rwa [Set.image_comp, hΨ4_seamOpen_img j]⟩)
  have hint_sub_thick : intSet' ⊆ thickSet := by
    rintro y ((⟨z, ⟨p, hp, rfl⟩, rfl⟩ | hy) | hy)
    · exact Or.inl ⟨handleToEuc4 p, ⟨p, fun j => (hp.2 j).le, rfl⟩, rfl⟩
    · rcases mem_iUnion.mp hy with ⟨j, z, ⟨q, ⟨hq, -⟩, rfl⟩, rfl⟩
      exact Or.inr (mem_iUnion.mpr ⟨j, _, ⟨q, ⟨torusPuncturedInt2D_subset hq, trivial⟩, rfl⟩, rfl⟩)
    · rcases mem_iUnion.mp hy with ⟨j, z, ⟨p, ⟨hps, -⟩, rfl⟩, rfl⟩
      exact Or.inl ⟨handleToEuc4 p, ⟨p, punctureSeam_subset_puncturedDiscBase hg j hps, rfl⟩, rfl⟩
  -- Core surface `coreSet`
  let coreSet : Set M :=
    baseM '' (handleToEuc4 '' (puncturedDiscBase g hg ∩ {q : StandardHandle | (q.2 : Euc2) = 0})) ∪
    ⋃ j : Fin g, torusMap j '' modelPuncturedTorusCore
  have hcore_sub_thick : coreSet ⊆ thickSet :=
    union_subset (subset_union_of_subset_left (Set.image_mono (Set.image_mono inter_subset_left)) _)
      (subset_union_of_subset_right (iUnion_mono fun j => Set.image_mono (by
        rintro _ ⟨q, hq, rfl⟩; exact ⟨(q, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hq, trivial⟩, rfl⟩)) _)
  have hcore_cpt : IsCompact coreSet := by
    have hcpt_b : IsCompact (handleToEuc4 '' (puncturedDiscBase g hg ∩ {q : StandardHandle | (q.2 : Euc2) = 0})) :=
      ((isCompact_puncturedDiscBase g hg).inter_right
        (isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const)).image
        isEmbedding_handleToEuc4.continuous
    have hcpt_t : IsCompact modelPuncturedTorusCore := by
      have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc2) 1)
      have hcl : IsClosed torusPunctured2D :=
        isClosed_le continuous_const
          ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
           (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
      have hcont : Continuous (fun q : BoundaryS1 × BoundaryS1 => torusThickMap q.1.1 q.2.1 0) := by
        unfold torusThickMap; simp only [PiLp.zero_apply, mul_zero, add_zero, one_smul]
        exact contDiff_euc2ProdToEuc4.continuous.comp
          ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
      exact hcl.isCompact.image hcont
    exact (hcpt_b.image_of_continuousOn (hbaseM_cd.continuousOn.mono
        ((Set.image_mono inter_subset_left).trans hbase_sub_dom))).union
      (isCompact_iUnion fun j => hcpt_t.image_of_continuousOn ((htor_cd j).continuousOn.mono
        ((show modelPuncturedTorusCore ⊆ modelPuncturedTorus4D from by
          rintro _ ⟨q, hq, rfl⟩; exact ⟨(q, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hq, trivial⟩, rfl⟩).trans
          (htor_dom j))))
  have hcore_trace : IsSmooth2DTrace coreSet := by
    have hbase_trace : IsSmooth2DTrace (baseM '' (handleToEuc4 '' (puncturedDiscBase g hg ∩
        {q : StandardHandle | (q.2 : Euc2) = 0}))) := by
      let emb0 : Euc2 → Euc4 := fun x => euc2ProdToEuc4 (x, 0)
      have hemb0_cd : ContDiff ℝ ∞ emb0 := contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)
      let Ab : Set (Euc2) := {x : Euc2 | ‖x‖ ≤ 1 ∧ ∀ j : Fin g, punctureRadius g ≤ ‖x - punctureCenter g j‖}
      have hAb_eq : baseM '' (handleToEuc4 '' (puncturedDiscBase g hg ∩ {q : StandardHandle | (q.2 : Euc2) = 0})) =
          (baseM ∘ emb0) '' Ab := by
        ext y; constructor
        · rintro ⟨_, ⟨q, ⟨hqp, hqv⟩, rfl⟩, rfl⟩
          refine ⟨q.1.1, ⟨mem_closedBall_zero_iff.mp q.1.2, hqp⟩, ?_⟩
          change baseM (euc2ProdToEuc4 (q.1.1, 0)) = baseM (handleToEuc4 q)
          unfold handleToEuc4; rw [show (q.2 : Euc2) = 0 from hqv]
        · rintro ⟨x, ⟨hx1, hxp⟩, rfl⟩
          let q : StandardHandle := (⟨x, mem_closedBall_zero_iff.mpr hx1⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
          exact ⟨handleToEuc4 q, ⟨q, ⟨hxp, rfl⟩, rfl⟩, rfl⟩
      have hAb_sub : Ab ⊆ emb0 ⁻¹' baseDom := fun x hx =>
        hbase_sub_dom ⟨(⟨x, mem_closedBall_zero_iff.mpr hx.1⟩, ⟨0, mem_closedBall_self zero_le_one⟩), hx.2, rfl⟩
      rw [hAb_eq]
      exact isSmooth2DTrace_of_contMDiffOn_euc2 (hbaseDom_open.preimage hemb0_cd.continuous) hAb_sub
        (hbaseM_cd.comp hemb0_cd.contMDiff.contMDiffOn fun _ hz => hz)
    have htor_trace : ∀ j : Fin g, IsSmooth2DTrace (torusMap j '' modelPuncturedTorusCore) := fun j => by
      let paramT : Euc2 → Euc4 := fun t =>
        torusThickMap (rotAngle2D (t 0) torusBaseE0) (rotAngle2D (t 1) torusBaseE0) 0
      have hparamT_cd : ContDiff ℝ ∞ paramT := by
        unfold paramT torusThickMap; simp only [PiLp.zero_apply, mul_zero, add_zero, one_smul]
        exact contDiff_euc2ProdToEuc4.comp
          ((contDiff_rotAngle2D_base.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).prodMk
           (contDiff_rotAngle2D_base.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff))
      let At : Set (Euc2) := paramT ⁻¹' modelPuncturedTorusCore
      have hAt_sub : At ⊆ paramT ⁻¹' torusOpenDom j := fun t ht => htor_dom j (by
        rcases ht with ⟨q, hq, hEq⟩
        exact ⟨(q, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hq, trivial⟩, hEq⟩)
      have hAt_eq : torusMap j '' modelPuncturedTorusCore = (torusMap j ∘ paramT) '' At := by
        ext y; constructor
        · rintro ⟨_, ⟨⟨θ, φ⟩, hq, rfl⟩, rfl⟩
          have hex : ∀ x : BoundaryS1, ∃ a : ℝ, rotAngle2D a torusBaseE0 = (x : Euc2) := fun x => by
            let z : ℂ := ⟨(x : Euc2) 0, (x : Euc2) 1⟩
            have hzn : ‖z‖ = 1 := by
              have h1 := EuclideanSpace.norm_sq_eq (x : Euc2)
              rw [Fin.sum_univ_two, mem_sphere_zero_iff_norm.mp x.2] at h1
              simp only [Real.norm_eq_abs, sq_abs] at h1
              have h2 : ‖z‖ ^ 2 = ((x : Euc2) 0) ^ 2 + ((x : Euc2) 1) ^ 2 := by
                rw [Complex.sq_norm, Complex.normSq_apply]; simp [z, sq]
              nlinarith [norm_nonneg z]
            refine ⟨z.arg, ?_⟩
            ext i; fin_cases i
            · simpa [rotAngle2D, torusBaseE0, z, hzn] using
                Complex.cos_arg (show z ≠ 0 by intro h; rw [h, norm_zero] at hzn; norm_num at hzn)
            · simpa [rotAngle2D, torusBaseE0, z, hzn] using Complex.sin_arg z
          obtain ⟨a, ha⟩ := hex θ; obtain ⟨c, hc⟩ := hex φ
          let t : Euc2 := WithLp.toLp 2 ![a, c]
          have htEq : paramT t = torusThickMap θ.1 φ.1 0 := by
            simp only [paramT, t, Matrix.cons_val_zero, Matrix.cons_val_one, ha, hc]
          exact ⟨t, ⟨(θ, φ), hq, htEq.symm⟩, by simp [htEq]⟩
        · rintro ⟨t, ht, rfl⟩; exact ⟨paramT t, ht, rfl⟩
      rw [hAt_eq]
      exact isSmooth2DTrace_of_contMDiffOn_euc2 ((htor_open j).preimage hparamT_cd.continuous) hAt_sub
        ((htor_cd j).comp hparamT_cd.contMDiff.contMDiffOn fun _ hz => hz)
    have hUnion_eq : (⋃ j : Fin g, torusMap j '' modelPuncturedTorusCore) =
        ⋃ j ∈ (Finset.univ : Finset (Fin g)), torusMap j '' modelPuncturedTorusCore := by ext y; simp
    exact hbase_trace.union (hUnion_eq ▸ isSmooth2DTrace_biUnion_finset Finset.univ fun j _ => htor_trace j)
  -- Basis attaching regions `basisA, basisB`
  have hTB := torusBasis_mem_and_disjoint
  have hTE := isEmbedding_torusBasisMap
  have htor_emb : ∀ j : Fin g, Topology.IsEmbedding (modelPuncturedTorus4D.domRestrict (torusMap j)) := fun j => by
    have hcpt_t : IsCompact modelPuncturedTorus4D := by
      have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc2) 1)
      have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
      have hcl : IsClosed torusPunctured2D :=
        isClosed_le continuous_const
          ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
           (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
      have hcont : Continuous (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 =>
          torusThickMap p.1.1.1 p.1.2.1 p.2.1) := by
        unfold torusThickMap
        exact contDiff_euc2ProdToEuc4.continuous.comp
          (((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
            (continuous_subtype_val.comp continuous_snd)))).smul
              (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).prodMk
           ((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
            (continuous_subtype_val.comp continuous_snd)))).smul
              (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))))
      exact (hcl.isCompact.prod isCompact_univ).image hcont
    have : CompactSpace modelPuncturedTorus4D := isCompact_iff_compactSpace.mp hcpt_t
    exact ((((htor_cd j).continuousOn.mono (htor_dom j)).domRestrict).isClosedEmbedding
      (Set.injOn_iff_injective.mp (htor_inj j))).isEmbedding
  let basisA' : Fin g → FramedDiskBoundary M K := fun j =>
    { map := fun p => torusMap j (torusBasisAMap p)
      isEmbedding := by
        let gA : attachingRegion → modelPuncturedTorus4D := fun p => ⟨torusBasisAMap p, (hTB.1 p).1⟩
        have hgA_emb : Topology.IsEmbedding gA := (Topology.IsEmbedding.subtypeVal.of_comp_iff).mp hTE.1
        exact (htor_emb j).comp hgA_emb
      disjoint_obstacle := (htor_K j).mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨torusBasisAMap p, (hTB.1 p).1, rfl⟩) }
  let basisB' : Fin g → FramedDiskBoundary M K := fun j =>
    { map := fun p => torusMap j (torusBasisBMap p)
      isEmbedding := by
        let gB : attachingRegion → modelPuncturedTorus4D := fun p => ⟨torusBasisBMap p, (hTB.2.1 p).1⟩
        have hgB_emb : Topology.IsEmbedding gB := (Topology.IsEmbedding.subtypeVal.of_comp_iff).mp hTE.2
        exact (htor_emb j).comp hgB_emb
      disjoint_obstacle := (htor_K j).mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨torusBasisBMap p, (hTB.2.1 p).1, rfl⟩) }
  have htor_not_int : ∀ (j : Fin g) {z : Euc4}, z ∈ modelPuncturedTorus4D →
      z ∉ modelPuncturedTorus4DInt →
      z ∉ (fun q : BoundaryS1 × BoundaryS1 × ClosedD2 =>
        torusThickMap q.1.1 q.2.1.1 q.2.2.1) '' {q | (q.1, q.2.1) ∈ torusPuncturedBdry} →
      torusMap j z ∉ intSet' := by
    intro j z hz_tor hz_nint hz_nbd
    rintro ((⟨x, ⟨p, ⟨⟨hp1, hp2⟩, hpr⟩, rfl⟩, hEq⟩ | hy) | hy)
    · have hmem : torusMap j z ∈ (baseM '' (handleToEuc4 '' puncturedDiscBase g hg)) ∩
          (torusMap j '' modelPuncturedTorus4D) :=
        ⟨⟨handleToEuc4 p, ⟨p, fun l => (hpr l).le, rfl⟩, hEq⟩, ⟨z, hz_tor, rfl⟩⟩
      rw [hbase_inter_torus' j] at hmem
      rcases hmem with ⟨_, ⟨p', hp's, rfl⟩, hEq'⟩
      have hp_eq := hbase_inj ⟨p, fun l => (hpr l).le, rfl⟩
        ⟨p', punctureSeam_subset_puncturedDiscBase hg j hp's, rfl⟩ (hEq.trans hEq'.symm)
      have hpp := isEmbedding_handleToEuc4.injective hp_eq
      subst hpp; exact (hpr j).ne' hp's
    · rcases mem_iUnion.mp hy with ⟨j', z', hz'int, hEq⟩
      by_cases hjj : j' = j
      · subst hjj
        have hz'tor : z' ∈ modelPuncturedTorus4D := by
          rcases hz'int with ⟨q, ⟨hq, -⟩, rfl⟩; exact ⟨q, ⟨torusPuncturedInt2D_subset hq, trivial⟩, rfl⟩
        exact hz_nint (htor_inj j' hz'tor hz_tor hEq ▸ hz'int)
      · exact Set.disjoint_left.mp (htor_pw hjj)
          ⟨z', (by rcases hz'int with ⟨q, ⟨hq, -⟩, rfl⟩; exact ⟨q, ⟨torusPuncturedInt2D_subset hq, trivial⟩, rfl⟩), hEq⟩
          ⟨z, hz_tor, rfl⟩
    · rcases mem_iUnion.mp hy with ⟨j', _, ⟨p', ⟨hp's, -⟩, rfl⟩, hEq⟩
      let θ' : BoundaryS1 := ⟨(punctureRadius g)⁻¹ • ((p'.1 : Euc2) - punctureCenter g j'),
        mem_sphere_zero_iff_norm.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (punctureRadius_pos hg),
            hp's, inv_mul_cancel₀ (punctureRadius_pos hg).ne'])⟩
      let q_att : attachingRegion := ⟨(⟨θ'.1, mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp θ'.2).le⟩, p'.2), θ'.2⟩
      have hp'_eq : punctureSeamMap g hg j' q_att = p' := by
        apply Prod.ext
        · apply Subtype.ext; change punctureCenter g j' + punctureRadius g • θ'.1 = p'.1.1
          dsimp only [θ']; rw [smul_smul, mul_inv_cancel₀ (punctureRadius_pos hg).ne', one_smul, add_sub_cancel]
        · rfl
      rw [← hp'_eq, hseam_glue' j' q_att] at hEq
      have hz'_tor : torusThickMap (seamParam j' ⟨q_att.1.1.1, q_att.2⟩).1.1.1
          (seamParam j' ⟨q_att.1.1.1, q_att.2⟩).1.2.1 q_att.1.2.1 ∈ modelPuncturedTorus4D :=
        ⟨((seamParam j' ⟨q_att.1.1.1, q_att.2⟩).1, q_att.1.2),
          ⟨(seamParam j' ⟨q_att.1.1.1, q_att.2⟩).2.ge, trivial⟩, rfl⟩
      by_cases hjj : j' = j
      · subst hjj
        have hz_eq := htor_inj j' hz'_tor hz_tor hEq
        exact hz_nbd ⟨((seamParam j' ⟨q_att.1.1.1, q_att.2⟩).1.1,
          (seamParam j' ⟨q_att.1.1.1, q_att.2⟩).1.2, q_att.1.2),
          (seamParam j' ⟨q_att.1.1.1, q_att.2⟩).2, hz_eq⟩
      · exact Set.disjoint_left.mp (htor_pw hjj) ⟨_, hz'_tor, hEq⟩ ⟨z, hz_tor, rfl⟩
  have hbasisA_bdry : ∀ j : Fin g, Set.range (basisA' j).map ⊆ torusMap j '' modelPuncturedTorus4D \ intSet' := fun j => by
    rintro _ ⟨p, rfl⟩
    exact ⟨⟨torusBasisAMap p, (hTB.1 p).1, rfl⟩, htor_not_int j (hTB.1 p).1 (hTB.1 p).2.1 (hTB.1 p).2.2⟩
  have hbasisB_bdry : ∀ j : Fin g, Set.range (basisB' j).map ⊆ torusMap j '' modelPuncturedTorus4D \ intSet' := fun j => by
    rintro _ ⟨p, rfl⟩
    exact ⟨⟨torusBasisBMap p, (hTB.2.1 p).1, rfl⟩, htor_not_int j (hTB.2.1 p).1 (hTB.2.1 p).2.1 (hTB.2.1 p).2.2⟩
  let T' : ThickenedSurface4D b :=
    { genus := g
      thickening := thickSet
      isCompact_thickening := hthick_cpt
      disjoint_K := hthick_K
      bdry_subset := by
        rintro _ ⟨p, rfl⟩
        rw [← hagrees_b p]
        refine Or.inl ⟨handleToEuc4 p.1, ⟨p.1, fun j => ?_, rfl⟩, rfl⟩
        by_contra hlt; push Not at hlt
        have h1 := punctureBall_norm_lt_quarter hg j hlt.le
        have h2 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
        linarith
      intSet := intSet'
      isOpen_intSet := hint_open
      intSet_subset := hint_sub_thick
      coreSurface := coreSet
      isCompact_coreSurface := hcore_cpt
      coreSurface_subset := hcore_sub_thick
      isSmooth2DTrace_core := hcore_trace
      core_bdry_subset := by
        rintro _ ⟨x, -, rfl⟩
        let p : attachingRegion := ⟨(boundaryS1ToD2 x, ⟨0, mem_closedBall_self zero_le_one⟩), x.2⟩
        change b.map p ∈ coreSet
        rw [← hagrees_b p]
        refine Or.inl ⟨handleToEuc4 p.1, ⟨p.1, ⟨fun j => ?_, rfl⟩, rfl⟩, rfl⟩
        by_contra hlt; push Not at hlt
        have h1 := punctureBall_norm_lt_quarter hg j hlt.le
        have h2 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
        linarith
      basisA := basisA'
      basisB := basisB'
      basisA_subset := fun j => (hbasisA_bdry j).trans (sdiff_subset.trans
        (subset_union_of_subset_right (subset_iUnion (fun j' => torusMap j' '' modelPuncturedTorus4D) j) _))
      basisB_subset := fun j => (hbasisB_bdry j).trans (sdiff_subset.trans
        (subset_union_of_subset_right (subset_iUnion (fun j' => torusMap j' '' modelPuncturedTorus4D) j) _))
      basis_pairwiseDisjoint := by
        intro x y hxy
        rcases x with j₁ | j₁ <;> rcases y with j₂ | j₂
        · have hne : j₁ ≠ j₂ := fun h => hxy (congrArg Sum.inl h)
          exact (htor_pw hne).mono ((hbasisA_bdry j₁).trans sdiff_subset) ((hbasisA_bdry j₂).trans sdiff_subset)
        · by_cases hEqj : j₁ = j₂
          · subst hEqj
            rw [Set.disjoint_left]; rintro _ ⟨pA, rfl⟩ ⟨pB, hEq⟩
            have h := htor_inj j₁ (hTB.2.1 pB).1 (hTB.1 pA).1 hEq
            exact Set.disjoint_left.mp hTB.2.2 ⟨pA, rfl⟩ ⟨pB, h⟩
          · exact (htor_pw hEqj).mono ((hbasisA_bdry j₁).trans sdiff_subset) ((hbasisB_bdry j₂).trans sdiff_subset)
        · by_cases hEqj : j₁ = j₂
          · subst hEqj
            rw [Set.disjoint_left]; rintro _ ⟨pB, rfl⟩ ⟨pA, hEq⟩
            have h := htor_inj j₁ (hTB.1 pA).1 (hTB.2.1 pB).1 hEq
            exact Set.disjoint_left.mp hTB.2.2 ⟨pA, h⟩ ⟨pB, rfl⟩
          · exact (htor_pw hEqj).mono ((hbasisB_bdry j₁).trans sdiff_subset) ((hbasisA_bdry j₂).trans sdiff_subset)
        · have hne : j₁ ≠ j₂ := fun h => hxy (congrArg Sum.inr h)
          exact (htor_pw hne).mono ((hbasisB_bdry j₁).trans sdiff_subset) ((hbasisB_bdry j₂).trans sdiff_subset) }
  let S : SmoothModelSurfaceStage4D b :=
    { toThickened := T'
      genus_pos := hg
      baseMap := baseM
      baseOpenDom := baseDom
      isOpen_baseOpenDom := hbaseDom_open
      contMDiffOn_baseMap := hbaseM_cd
      bij_fderiv_baseMap := hbaseM_bij
      base_subset_dom := hbase_sub_dom
      injOn_base := hbase_inj
      agrees_b := hagrees_b
      torusMap := torusMap
      torusOpenDom := torusOpenDom
      isOpen_torusOpenDom := htor_open
      contMDiffOn_torusMap := htor_cd
      bij_fderiv_torusMap := htor_bij
      torus_subset_dom := htor_dom
      injOn_torus := htor_inj
      torus_pw_disjoint := htor_pw
      seamParam := seamParam
      seam_glue := hseam_glue'
      base_inter_torus := hbase_inter_torus'
      thickening_eq := rfl
      intSet_eq := rfl
      coreSurface_eq := rfl
      basisA_subset_bdry := hbasisA_bdry
      basisB_subset_bdry := hbasisB_bdry
      basisA_eq := fun _ _ => rfl
      basisB_eq := fun _ _ => rfl }
  exact ⟨S, rfl, by change thickSet = _; dsimp only [thickSet]; rw [hbase_img_eq],
    fun _ _ => rfl, fun _ _ => rfl⟩

end CapSeamReplacementAndDiscMoving2D

end Poincare4DModern.Core
