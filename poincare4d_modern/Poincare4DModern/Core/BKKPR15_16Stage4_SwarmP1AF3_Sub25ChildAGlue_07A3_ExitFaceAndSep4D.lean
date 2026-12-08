import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_07A1_TorusArcAndSlide4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_39_MeridianExitAnnulus4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_60A_RadialDescentCorridor4D

/-!
# Sub2.5 Concrete Case-A Joint Closure — Module 07A3: Exit Face Match & Pythagorean Separation
(`BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_07A3_ExitFaceAndSep4D`)

Provides:
1. `sub25ChildAGlue_exitModel_pythag_sep`: Pythagorean separation of `T9 '' openAnnulus` from `E_exit`.
2. `sub25ChildAGlue_widePinchedA_on_exitFace`: exact outer-face match of `T9` with `E_exit.F (handleToEuc4 q.1)`.
3. `sub25ChildAGlue_exitModel_rad_sep`: radial-level separation of `T1..T8` from `E_exit`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section ExitPythagoreanSeparation

private lemma sub25ExitModel_apply {d : ℝ} (hd0 : 0 < d) (hd_le : d ≤ 1 / 16)
    {z : Euc4} (hz : z ∈ cdx25B_annulus) :
    let u := (euc4ToEuc2Prod z).1
    let w := (euc4ToEuc2Prod z).2
    let e' := d * (3 - 2 * ‖u‖)
    cdxUltra25_meridianExitAnnulusModel d z =
      torusThickMap (rotAngle2D ((1 / 8 : ℝ) * w 0) torusAntiE0) (‖u‖⁻¹ • u)
        ((1 + e') • rotAngle2D ((1 / 8 : ℝ) * w 1) torusAntiE0) := by
  intro u w e'
  have he'd : e' ≤ d := by dsimp only [e']; nlinarith [hz.1, hd0]
  have hu_pos : 0 < ‖u‖ := by linarith [hz.1]
  have huhat : ‖‖u‖⁻¹ • u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
  have hpre : (collarLinMap (3 * d) ∘ mer39Scale (2 / 3)) z = euc2ProdToEuc4 ((1 - e') • (‖u‖⁻¹ • u), w) := by
    simp only [Function.comp_apply]
    rw [show z = euc2ProdToEuc4 (u, w) from (euc2ProdToEuc4_euc4ToEuc2Prod z).symm,
      mer39Scale_eq, euc4ToEuc2Prod_euc2ProdToEuc4]; unfold collarLinMap
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]; dsimp only [Prod.fst, Prod.snd]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3), smul_smul, smul_smul]
    congr 1; dsimp only [e']; rw [smul_smul]; congr 1; field_simp [hu_pos.ne']; ring
  have hcol_norm : ‖(1 - e') • (‖u‖⁻¹ • u)‖ = 1 - e' := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith [he'd, hd_le]), huhat, mul_one]
  change extBasisModel4D true ((collarLinMap (3 * d) ∘ mer39Scale (2 / 3)) z) = _
  rw [hpre]; unfold extBasisModel4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; dsimp only [Prod.fst, Prod.snd]
  rw [hcol_norm]; simp only [↓reduceIte]
  congr 1
  · congr 1; ring
  · rw [smul_smul, inv_mul_cancel₀ (by linarith [he'd, hd_le]), one_smul]
  · congr 1
    · ring
    · congr 1; ring

/-- Explicit old-torus image of `cdxUltra25_meridianExitAnnulusModel d` on `cdx25B_annulus` and
Pythagorean exclusion of any point with matching `α` and strictly smaller normal radius! -/
theorem sub25ChildAGlue_exitModel_pythag_sep
    {τ φ s ε_s ε_t0 ε_t1 μ d σ : ℝ}
    (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1) (sgn : Bool)
    (hμ0 : 0 < μ) (hμ_le : μ ≤ ε_s - ε_t0)
    (hd0 : 0 < d) (hd_le : d ≤ 1 / 16) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    {w_t : ℝ} (hwt : |w_t| ≤ 1) {ψ_t r_t : ℝ} {v_t : Euc 2}
    (hvt_norm : ‖v_t‖ = r_t) (hrt_lo : 1 + μ / 2 < r_t)
    (hrt_lt : r_t < 1 + ε_s - (1 + d) * ε_t0 * Real.cos ((σ / 8) * w_t))
    (hα_eq_form :
      let σ_a : ℝ := if !sgn then -1 else 1;
      let α_t := τ + σ_a * ε_t1 * (1 + d) * Real.sin ((σ / 8) * w_t);
      |α_t| ≤ 1 / 4) :
    let σ_a : ℝ := if !sgn then -1 else 1;
    let α_t := τ + σ_a * ε_t1 * (1 + d) * Real.sin ((σ / 8) * w_t);
    let z_t := torusThickMap (rotAngle2D α_t torusAntiE0) (rotAngle2D ψ_t torusBaseE0) v_t;
    cdxUltra25_radialTaperTwist (Real.pi / 2 + 1 / 8) (1 + μ / 4) (1 + μ / 2) z_t ∉
      (cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn ∘ cdxUltra25_meridianExitAnnulusModel d) ''
        cdx25B_annulus := by
  intro σ_a α_t z_t
  rintro ⟨z, hz, hEq⟩
  let u := (euc4ToEuc2Prod z).1
  let w := (euc4ToEuc2Prod z).2
  let e' := d * (3 - 2 * ‖u‖)
  have he'0 : 0 ≤ e' := mul_nonneg hd0.le (by linarith [hz.2.1])
  have he'd : e' ≤ d := by dsimp only [e']; nlinarith [hz.1, hd0]
  have hu_pos : 0 < ‖u‖ := by linarith [hz.1]
  let uhat : Euc 2 := ‖u‖⁻¹ • u
  have huhat : ‖uhat‖ = 1 := by
    dsimp only [uhat]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
  have hMod := sub25ExitModel_apply hd0 hd_le hz
  let ev_e : Euc 2 := (1 + e') • rotAngle2D ((1 / 8 : ℝ) * w 1) torusAntiE0
  have hev_norm : ‖ev_e‖ = 1 + e' := by
    dsimp only [ev_e]; rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_rotAngle2D, norm_torusAntiE0, mul_one]
  have hev2 (i : Fin 2) : |ev_e i| < 2 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le ev_e i).trans_lt (by rw [hev_norm]; linarith [he'd, hd_le])
  have hθ_e : ‖rotAngle2D ((1 / 8 : ℝ) * w 0) torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
  have hφ_e : ‖s2bPinch2D uhat‖ = 1 := by rw [norm_s2bPinch2D, huhat]
  have hFlip (x : ℝ) : -rotAngle2D x torusAntiE0 = rotAngle2D x torusBaseE0 := by
    ext i; fin_cases i <;> simp [rotAngle2D_torusAntiE0, rotAngle2D_torusBaseE0]
  have hOld : s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn (cdxUltra25_meridianExitAnnulusModel d z) =
      torusThickMap
        (rotAngle2D (τ + σ_a * ε_t1 * (1 + e') * Real.sin ((1 / 8 : ℝ) * w 1)) torusAntiE0)
        (rotAngle2D (φ + (1 / 8 : ℝ) * w 0) torusBaseE0)
        ((1 + ε_s - (1 + e') * ε_t0 * Real.cos ((1 / 8 : ℝ) * w 1)) • rotAngle2D s (s2bPinch2D uhat)) := by
    rw [hMod]; unfold s2bShellPinched
    rw [s2bPinchTorus_on_thick (hev2 1)]
    change s2bShellMidA τ φ s ε_s ε_t0 ε_t1 sgn (torusThickMap _ (s2bPinch2D uhat) ev_e) = _
    rw [s2bShellMidA_on_thick _ _ _ _ _ _ _ hθ_e hφ_e (hev2 0) (hev2 1), hFlip, ← rotAngle2D_add]
    have h0_eq : (tgReflY2D (!sgn) ev_e) 0 = -((1 + e') * Real.cos ((1 / 8 : ℝ) * w 1)) := by
      dsimp only [ev_e]; cases sgn <;> simp [tgReflY2D, rotAngle2D_torusAntiE0]
    have h1_eq : (tgReflY2D (!sgn) ev_e) 1 = σ_a * ((1 + e') * Real.sin ((1 / 8 : ℝ) * w 1)) := by
      dsimp only [ev_e, σ_a]; cases sgn <;> simp [tgReflY2D, rotAngle2D_torusAntiE0]
    congr 1
    · congr 1; rw [h1_eq]; ring
    · congr 1; rw [h0_eq]; ring
  set r_e := 1 + ε_s - (1 + e') * ε_t0 * Real.cos ((1 / 8 : ℝ) * w 1)
  set α_e := τ + σ_a * ε_t1 * (1 + e') * Real.sin ((1 / 8 : ℝ) * w 1)
  have hr_e_gt : 1 + μ / 2 < r_e := by
    have h1 : (1 + e') * ε_t0 * Real.cos ((1 / 8 : ℝ) * w 1) ≤ (1 + d) * ε_t0 :=
      (mul_le_of_le_one_right (mul_nonneg (by linarith) hp.hεt0_pos.le) (Real.cos_le_one _)).trans
        (by nlinarith [he'd, hp.hεt0_pos])
    have hebd := hp.hεt0_le.trans hp.hεt1_le
    dsimp only [r_e]; nlinarith [hμ_le, hp.hεs0, hp.hεt0_pos, hebd, hd_le, h1]
  have hr_e_lt : r_e < 2 := by
    have h1 : 0 ≤ (1 + e') * ε_t0 * Real.cos ((1 / 8 : ℝ) * w 1) := by
      have hw1 : |w 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 1).trans hz.2.2
      have hc : 0 < Real.cos ((1 / 8 : ℝ) * w 1) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.mp hw1).1, Real.pi_gt_three],
          by linarith [(abs_le.mp hw1).2, Real.pi_gt_three]⟩
      exact mul_nonneg (mul_nonneg (by linarith) hp.hεt0_pos.le) hc.le
    dsimp only [r_e]; linarith [hp.hεs_le, h1]
  have hvt2 (i : Fin 2) : |v_t i| < 2 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_t i).trans_lt (by
      rw [hvt_norm]; have hc : 0 ≤ (1 + d) * ε_t0 * Real.cos ((σ / 8) * w_t) := by
        have hcp : 0 < Real.cos ((σ / 8) * w_t) := Real.cos_pos_of_mem_Ioo
          ⟨by nlinarith [(abs_le.mp hwt).1, hσ0, hσ1, Real.pi_gt_three],
           by nlinarith [(abs_le.mp hwt).2, hσ0, hσ1, Real.pi_gt_three]⟩
        exact mul_nonneg (mul_nonneg (by linarith) hp.hεt0_pos.le) hcp.le
      linarith [hp.hεs_le, hc])
  have hIz := torusThickInv_leftInverse_open
    (θ := rotAngle2D α_t torusAntiE0) (φ := rotAngle2D ψ_t torusBaseE0)
    (by rw [norm_rotAngle2D, norm_torusAntiE0]) (by rw [norm_rotAngle2D, norm_torusBaseE0]) (hvt2 0) (hvt2 1)
  have hve2 (i : Fin 2) : |(r_e • rotAngle2D s (s2bPinch2D uhat)) i| < 2 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (r_e • rotAngle2D s (s2bPinch2D uhat)) i).trans_lt (by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_rotAngle2D, hφ_e, mul_one]; exact hr_e_lt)
  have hIe := torusThickInv_leftInverse_open
    (θ := rotAngle2D α_e torusAntiE0) (φ := rotAngle2D (φ + (1 / 8 : ℝ) * w 0) torusBaseE0)
    (by rw [norm_rotAngle2D, norm_torusAntiE0]) (by rw [norm_rotAngle2D, norm_torusBaseE0]) (hve2 0) (hve2 1)
  have hTW_eq : cdxUltra25_radialTaperTwist (Real.pi / 2 + 1 / 8) (1 + μ / 4) (1 + μ / 2)
      (s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn (cdxUltra25_meridianExitAnnulusModel d z)) =
      cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn (cdxUltra25_meridianExitAnnulusModel d z) := by
    refine cdxUltra25_radialTaperTwist_eq_wide _ (by linarith) (by linarith) ?_
    rw [hOld, hIe.2.2.1, norm_smul, Real.norm_of_nonneg (by linarith), norm_rotAngle2D, hφ_e, mul_one]
    exact hr_e_gt.le
  have hz_eq : z_t = s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn (cdxUltra25_meridianExitAnnulusModel d z) :=
    (cdxUltra25_radialTaperTwist_leftInverse (Real.pi / 2 + 1 / 8) (1 + μ / 4) (1 + μ / 2)).injective
      (hEq.symm.trans hTW_eq.symm)
  have hθ_eq : rotAngle2D α_t torusAntiE0 = rotAngle2D α_e torusAntiE0 := by
    have h := congrArg torusThickInvTheta hz_eq
    rw [hOld] at h; rw [hIz.1, hIe.1] at h; exact h
  have hαe_abs : |α_e| ≤ 1 / 4 := by
    have hsin1 : |Real.sin ((1 / 8 : ℝ) * w 1)| ≤ 1 := Real.abs_sin_le_one _
    have hσ1' : |σ_a| = 1 := by dsimp only [σ_a]; cases sgn <;> norm_num
    have hterm : |σ_a * ε_t1 * (1 + e') * Real.sin ((1 / 8 : ℝ) * w 1)| ≤ 2 * ε_t1 := by
      rw [abs_mul, abs_mul, abs_mul, hσ1', one_mul, abs_of_pos hp.hεt1_pos, abs_of_pos (by linarith)]
      have h1 : (1 + e') * |Real.sin ((1 / 8 : ℝ) * w 1)| ≤ 2 := by
        nlinarith [hsin1, he'd, hd_le, abs_nonneg (Real.sin ((1 / 8 : ℝ) * w 1))]
      nlinarith [h1, hp.hεt1_pos]
    have := abs_add_le τ (σ_a * ε_t1 * (1 + e') * Real.sin ((1 / 8 : ℝ) * w 1))
    linarith [hp.hτ_abs, hp.hεt1_le, hp.hεs_le]
  have hα_eq : α_t = α_e := by
    have hsin_eq : Real.sin α_t = Real.sin α_e := by
      simpa [rotAngle2D_torusAntiE0] using congrArg (fun v : Euc 2 => -v 1) hθ_eq
    have haI : α_t ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [(abs_le.mp hα_eq_form).1, Real.two_le_pi], by linarith [(abs_le.mp hα_eq_form).2, Real.two_le_pi]⟩
    have hbI : α_e ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [(abs_le.mp hαe_abs).1, Real.two_le_pi], by linarith [(abs_le.mp hαe_abs).2, Real.two_le_pi]⟩
    rw [← Real.arcsin_sin haI.1 haI.2, ← Real.arcsin_sin hbI.1 hbI.2, hsin_eq]
  have hr_eq : r_t = r_e := by
    have h := congrArg (fun q => ‖torusThickInvV q‖) hz_eq
    rw [hOld] at h
    rw [hIz.2.2.1, hvt_norm, hIe.2.2.1, norm_smul, Real.norm_of_nonneg (by linarith), norm_rotAngle2D, hφ_e, mul_one] at h
    exact h
  have hsin_rel : (1 + d) * Real.sin ((σ / 8) * w_t) = (1 + e') * Real.sin ((1 / 8 : ℝ) * w 1) := by
    have hσne : σ_a * ε_t1 ≠ 0 := by
      dsimp only [σ_a]; cases sgn <;>
        [exact mul_ne_zero (by norm_num) hp.hεt1_pos.ne'; exact mul_ne_zero one_ne_zero hp.hεt1_pos.ne']
    exact mul_left_cancel₀ hσne (by dsimp only [α_t, α_e] at hα_eq; linarith)
  have hcos_gt : (1 + d) * Real.cos ((σ / 8) * w_t) < (1 + e') * Real.cos ((1 / 8 : ℝ) * w 1) := by
    rw [hr_eq] at hrt_lt; dsimp only [r_e] at hrt_lt; nlinarith [hp.hεt0_pos]
  have hcos_t_pos : 0 < Real.cos ((σ / 8) * w_t) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [(abs_le.mp hwt).1, hσ0, hσ1, Real.pi_gt_three],
      by nlinarith [(abs_le.mp hwt).2, hσ0, hσ1, Real.pi_gt_three]⟩
  have hsq_gt : ((1 + d) * Real.cos ((σ / 8) * w_t)) ^ 2 < ((1 + e') * Real.cos ((1 / 8 : ℝ) * w 1)) ^ 2 := by
    nlinarith [hcos_gt, mul_pos (by linarith : (0 : ℝ) < 1 + d) hcos_t_pos]
  have hsin_sq : ((1 + d) * Real.sin ((σ / 8) * w_t)) ^ 2 = ((1 + e') * Real.sin ((1 / 8 : ℝ) * w 1)) ^ 2 := by
    rw [hsin_rel]
  have hpyth1 : ((1 + d) * Real.cos ((σ / 8) * w_t)) ^ 2 + ((1 + d) * Real.sin ((σ / 8) * w_t)) ^ 2 = (1 + d) ^ 2 := by
    linear_combination (1 + d) ^ 2 * Real.cos_sq_add_sin_sq ((σ / 8) * w_t)
  have hpyth2 : ((1 + e') * Real.cos ((1 / 8 : ℝ) * w 1)) ^ 2 + ((1 + e') * Real.sin ((1 / 8 : ℝ) * w 1)) ^ 2 = (1 + e') ^ 2 := by
    linear_combination (1 + e') ^ 2 * Real.cos_sq_add_sin_sq ((1 / 8 : ℝ) * w 1)
  nlinarith [hsq_gt, hpyth1, hpyth2, hsin_sq, he'd, he'0, hd0]

/-- Exact outer-face match of `T9` with `cdxUltra25_widePinchedA` on the thinned exit face. -/
theorem sub25ChildAGlue_widePinchedA_on_exitFace
    {τ φ s ε_s ε_t0 ε_t1 μ d σ : ℝ}
    (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1) (sgn : Bool)
    (hμ0 : 0 < μ) (hμ_le : μ ≤ ε_s - ε_t0) (hd0 : 0 < d) (hd_le : d ≤ 1 / 16)
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (q : attachingRegion) :
    let σ_a : ℝ := if !sgn then -1 else 1;
    cdxUltra25_radialTaperTwist (Real.pi / 2 + 1 / 8) (1 + μ / 4) (1 + μ / 2)
      (s31cMerTubeChart4D false (euc2ProdToEuc4
        (WithLp.toLp 2 ![τ + σ_a * ε_t1 * (1 + d) * Real.sin ((σ / 8) * q.1.2.1 1),
          φ + (σ / 8) * q.1.2.1 0],
         (1 + ε_s - (1 + d) * ε_t0 * Real.cos ((σ / 8) * q.1.2.1 1)) • s31cCircleIso false s 1 q.1.1.1))) =
      cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn
        (torusThickMap (rotAngle2D ((1 / 8 : ℝ) * (σ • q.1.2.1) 0) torusAntiE0) q.1.1.1
          ((1 + d) • rotAngle2D ((1 / 8 : ℝ) * (σ • q.1.2.1) 1) torusAntiE0)) := by
  intro σ_a
  have hu : ‖q.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
  have hw1 : |q.1.2.1 1| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 1).trans (mem_closedBall_zero_iff.mp q.1.2.2)
  set ev : Euc 2 := (1 + d) • rotAngle2D ((1 / 8 : ℝ) * (σ • q.1.2.1) 1) torusAntiE0
  have hev_norm : ‖ev‖ = 1 + d := by
    dsimp only [ev]; rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_rotAngle2D, norm_torusAntiE0, mul_one]
  have hev2 (i : Fin 2) : |ev i| < 2 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le ev i).trans_lt (by rw [hev_norm]; linarith)
  have hθ_e : ‖rotAngle2D ((1 / 8 : ℝ) * (σ • q.1.2.1) 0) torusAntiE0‖ = 1 := by
    rw [norm_rotAngle2D, norm_torusAntiE0]
  have hφ_e : ‖s2bPinch2D q.1.1.1‖ = 1 := by rw [norm_s2bPinch2D, hu]
  have hFlip (x : ℝ) : -rotAngle2D x torusAntiE0 = rotAngle2D x torusBaseE0 := by
    ext i; fin_cases i <;> simp [rotAngle2D_torusAntiE0, rotAngle2D_torusBaseE0]
  have hS : s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn
      (torusThickMap (rotAngle2D ((1 / 8 : ℝ) * (σ • q.1.2.1) 0) torusAntiE0) q.1.1.1 ev) =
      s31cMerTubeChart4D false (euc2ProdToEuc4
        (WithLp.toLp 2 ![τ + σ_a * ε_t1 * (1 + d) * Real.sin ((σ / 8) * q.1.2.1 1),
          φ + (σ / 8) * q.1.2.1 0],
         (1 + ε_s - (1 + d) * ε_t0 * Real.cos ((σ / 8) * q.1.2.1 1)) • s31cCircleIso false s 1 q.1.1.1)) := by
    rw [s31cMerTubeChart4D_apply, s31cCircleIso_one]; simp only [s31cMerTubeTorusPt, Bool.false_eq_true, ↓reduceIte]
    unfold s2bShellPinched; rw [s2bPinchTorus_on_thick (hev2 1)]
    change s2bShellMidA τ φ s ε_s ε_t0 ε_t1 sgn (torusThickMap _ (s2bPinch2D q.1.1.1) ev) = _
    rw [s2bShellMidA_on_thick _ _ _ _ _ _ _ hθ_e hφ_e (hev2 0) (hev2 1), hFlip, ← rotAngle2D_add]
    have h0_eq : (tgReflY2D (!sgn) ev) 0 = -((1 + d) * Real.cos ((σ / 8) * q.1.2.1 1)) := by
      dsimp only [ev]; cases sgn <;> simp [tgReflY2D, rotAngle2D_torusAntiE0] <;> ring_nf
    have h1_eq : (tgReflY2D (!sgn) ev) 1 = σ_a * ((1 + d) * Real.sin ((σ / 8) * q.1.2.1 1)) := by
      dsimp only [ev, σ_a]; cases sgn <;> simp [tgReflY2D, rotAngle2D_torusAntiE0] <;> ring_nf
    congr 1
    · congr 1; rw [h1_eq]; ring
    · congr 1; simp only [PiLp.smul_apply, smul_eq_mul]; ring
    · congr 1; rw [h0_eq]; ring
  rw [← hS]
  set r_e := 1 + ε_s - (1 + d) * ε_t0 * Real.cos ((σ / 8) * q.1.2.1 1)
  have hre_gt : 1 + μ / 2 < r_e := by
    have h1 : (1 + d) * ε_t0 * Real.cos ((σ / 8) * q.1.2.1 1) ≤ (1 + d) * ε_t0 :=
      mul_le_of_le_one_right (mul_nonneg (by linarith) hp.hεt0_pos.le) (Real.cos_le_one _)
    have hebd := hp.hεt0_le.trans hp.hεt1_le
    dsimp only [r_e]; nlinarith [hμ_le, hp.hεs0, hp.hεt0_pos, hebd, hd_le, h1]
  have hre_lt : r_e < 2 := by
    have hc : 0 < Real.cos ((σ / 8) * q.1.2.1 1) :=
      Real.cos_pos_of_mem_Ioo ⟨by nlinarith [(abs_le.mp hw1).1, hσ0, hσ1, Real.pi_gt_three],
        by nlinarith [(abs_le.mp hw1).2, hσ0, hσ1, Real.pi_gt_three]⟩
    have h1 : 0 ≤ (1 + d) * ε_t0 * Real.cos ((σ / 8) * q.1.2.1 1) :=
      mul_nonneg (mul_nonneg (by linarith) hp.hεt0_pos.le) hc.le
    dsimp only [r_e]; linarith [hp.hεs_le, h1]
  have hv_lt (i : Fin 2) : |(r_e • s31cCircleIso false s 1 q.1.1.1) i| < 2 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ i).trans_lt (by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), s31cCircleIso_norm, hu, mul_one]; exact hre_lt)
  refine cdxUltra25_radialTaperTwist_eq_wide _ (by linarith) (by linarith) ?_
  rw [hS, s31cMerTubeChart4D_apply]
  have hI := torusThickInv_leftInverse_open
    (θ := rotAngle2D (τ + σ_a * ε_t1 * (1 + d) * Real.sin ((σ / 8) * q.1.2.1 1)) torusAntiE0)
    (φ := rotAngle2D (φ + (σ / 8) * q.1.2.1 0) torusBaseE0)
    (by rw [norm_rotAngle2D, norm_torusAntiE0]) (by rw [norm_rotAngle2D, norm_torusBaseE0]) (hv_lt 0) (hv_lt 1)
  simpa [s31cMerTubeTorusPt, hI.2.2.1, norm_smul, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ r_e),
    s31cCircleIso_norm, hu, mul_one] using hre_gt.le

/-- Radial-level exclusion for `T1..T8`: any torus point with `‖v‖ < 1 + ε_s - (1 + d) * ε_t0`
avoids `(cdxUltra25_widePinchedA ∘ cdxUltra25_meridianExitAnnulusModel d) '' cdx25B_annulus` even after `radialTaperTwist`. -/
theorem sub25ChildAGlue_exitModel_rad_sep
    {τ φ s ε_s ε_t0 ε_t1 μ d : ℝ}
    (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1) (sgn : Bool)
    (hμ0 : 0 < μ) (hμ_le : μ ≤ ε_s - ε_t0) (hd0 : 0 < d) (hd_le : d ≤ 1 / 16)
    {z_t : Euc4} (hz_v : ‖torusThickInvV z_t‖ < 1 + ε_s - (1 + d) * ε_t0) :
    cdxUltra25_radialTaperTwist (Real.pi / 2 + 1 / 8) (1 + μ / 4) (1 + μ / 2) z_t ∉
      (cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn ∘ cdxUltra25_meridianExitAnnulusModel d) ''
        cdx25B_annulus := by
  rintro ⟨z, hz, hEq⟩
  let u := (euc4ToEuc2Prod z).1; let w := (euc4ToEuc2Prod z).2; let e' := d * (3 - 2 * ‖u‖)
  have he'0 : 0 ≤ e' := mul_nonneg hd0.le (by linarith [hz.2.1])
  have he'd : e' ≤ d := by dsimp only [e']; nlinarith [hz.1, hd0]
  have hu_pos : 0 < ‖u‖ := by linarith [hz.1]
  let uhat : Euc 2 := ‖u‖⁻¹ • u
  have huhat : ‖uhat‖ = 1 := by
    dsimp only [uhat]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
  have hMod := sub25ExitModel_apply hd0 hd_le hz
  let ev_e : Euc 2 := (1 + e') • rotAngle2D ((1 / 8 : ℝ) * w 1) torusAntiE0
  have hev2 (i : Fin 2) : |ev_e i| < 2 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le ev_e i).trans_lt (by
      dsimp only [ev_e]; rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_rotAngle2D, norm_torusAntiE0, mul_one]; linarith)
  have hθ_e : ‖rotAngle2D ((1 / 8 : ℝ) * w 0) torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
  have hφ_e : ‖s2bPinch2D uhat‖ = 1 := by rw [norm_s2bPinch2D, huhat]
  have hOld_v : ‖torusThickInvV (s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn
      (cdxUltra25_meridianExitAnnulusModel d z))‖ = 1 + ε_s - (1 + e') * ε_t0 * Real.cos ((1 / 8 : ℝ) * w 1) := by
    rw [hMod]; unfold s2bShellPinched; rw [s2bPinchTorus_on_thick (hev2 1)]
    change ‖torusThickInvV (s2bShellMidA τ φ s ε_s ε_t0 ε_t1 sgn (torusThickMap _ (s2bPinch2D uhat) ev_e))‖ = _
    rw [s2bShellMidA_on_thick _ _ _ _ _ _ _ hθ_e hφ_e (hev2 0) (hev2 1)]
    have h0_eq : (tgReflY2D (!sgn) ev_e) 0 = -((1 + e') * Real.cos ((1 / 8 : ℝ) * w 1)) := by
      dsimp only [ev_e]; cases sgn <;> simp [tgReflY2D, rotAngle2D_torusAntiE0]
    set r_e := 1 + ε_s - (1 + e') * ε_t0 * Real.cos ((1 / 8 : ℝ) * w 1)
    have hre_pos : 0 < r_e := by
      have h1 : (1 + e') * ε_t0 * Real.cos ((1 / 8 : ℝ) * w 1) ≤ (1 + d) * ε_t0 :=
        (mul_le_of_le_one_right (mul_nonneg (by linarith) hp.hεt0_pos.le) (Real.cos_le_one _)).trans (by nlinarith [he'd, hp.hεt0_pos])
      have hebd := hp.hεt0_le.trans hp.hεt1_le
      dsimp only [r_e]; nlinarith [hp.hεs0, hp.hεt0_pos, hebd, hd_le, h1]
    have hre_lt : r_e < 2 := by
      have hw1 : |w 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 1).trans hz.2.2
      have hc : 0 < Real.cos ((1 / 8 : ℝ) * w 1) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.mp hw1).1, Real.pi_gt_three],
          by linarith [(abs_le.mp hw1).2, Real.pi_gt_three]⟩
      dsimp only [r_e]; linarith [hp.hεs_le, mul_nonneg (mul_nonneg (by linarith) hp.hεt0_pos.le) hc.le]
    have hve2 (i : Fin 2) : |(r_e • rotAngle2D s (s2bPinch2D uhat)) i| < 2 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ i).trans_lt (by
        rw [norm_smul, Real.norm_of_nonneg hre_pos.le, norm_rotAngle2D, hφ_e, mul_one]; exact hre_lt)
    have hI := torusThickInv_leftInverse_open
      (θ := rotAngle2D (τ + ε_t1 * (tgReflY2D (!sgn) ev_e) 1) torusAntiE0)
      (φ := rotAngle2D φ (-rotAngle2D ((1 / 8 : ℝ) * w 0) torusAntiE0))
      (by rw [norm_rotAngle2D, norm_torusAntiE0]) (by rw [norm_rotAngle2D, norm_neg, hθ_e])
      (by simpa [h0_eq, r_e, mul_neg] using hve2 0) (by simpa [h0_eq, r_e, mul_neg] using hve2 1)
    rw [hI.2.2.1]; rw [show 1 + ε_s + ε_t0 * (tgReflY2D (!sgn) ev_e) 0 = r_e by rw [h0_eq]; dsimp only [r_e]; ring]
    rw [norm_smul, Real.norm_of_nonneg hre_pos.le, norm_rotAngle2D, hφ_e, mul_one]
  have hv_eq : ‖torusThickInvV z_t‖ = 1 + ε_s - (1 + e') * ε_t0 * Real.cos ((1 / 8 : ℝ) * w 1) := by
    have h := congrArg (fun q => ‖torusThickInvV q‖) hEq.symm
    rw [cdxUltra25_radialTaperTwist_radial] at h
    simpa [Function.comp_apply, cdxUltra25_widePinchedA, cdxUltra25_wideAngularTwist_radial, hOld_v] using h
  have h1 : (1 + e') * ε_t0 * Real.cos ((1 / 8 : ℝ) * w 1) ≤ (1 + d) * ε_t0 :=
    (mul_le_of_le_one_right (mul_nonneg (by linarith) hp.hεt0_pos.le) (Real.cos_le_one _)).trans (by nlinarith [he'd, hp.hεt0_pos])
  linarith

end ExitPythagoreanSeparation

#print axioms Poincare4DModern.Core.sub25ChildAGlue_exitModel_pythag_sep
#print axioms Poincare4DModern.Core.sub25ChildAGlue_widePinchedA_on_exitFace
#print axioms Poincare4DModern.Core.sub25ChildAGlue_exitModel_rad_sep

end Poincare4DModern.Core
