import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_RodriguesModel4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_Sub3aAux_02_WindingAndStep2Prep4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmL4BodyPush_Assemble4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 2B (V2) — 4D Rodrigues Splice Map, Normal Block & Transverse Hits
(`OAI_SwarmP1BDirect_Step2B_BdyTwistV2_01_RodMap4D`)

Complete, self-contained 4D lift of `OAI_SwarmP1BDirect_Step2_RodriguesModel4D` onto any
Stage-6 `.second` handle collar:
1. Smoothness (`ContMDiffOn ∞`), norm bounds, inner/outer/off-arc exact matches, and core injectivity.
2. Regularity (`Bijective fderiv`) along `v = 0` on `{r_lo < ‖u‖ < r_hi}` via a clean dot-product
   injectivity proof on the orthonormal Rodrigues frame `(u_r, f₁, f₂)`.
3. Exact `normalBlock4D_A8` at `‖u‖ = 1` equal to `(ρ_th * ρ) • R(p1bStep2_rodNullPhase w u)`,
   upgraded via compactness + `p1bStep2_angleLift_of_pos_inner` to an open two-sided collar
   `{d_t < ‖u‖ < R_t}` with `det A > 0` and globally `C^∞` null-winding angle lift `θ`.
4. Exact finite simple transverse `S.sites.regularInterior` hits with `Φ_emb '' S.image` on
   `{r_lo < ‖u‖ < 1}` with `p1bStep2_surfaceOrientedSign4D ≠ 0`.

Zero `sorry`, zero `admit`, zero custom axioms, zero unsafe/partial, zero anonymous instances.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric Real
open Poincare4DModern.DiffTop
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators Real

/-! ## Section 1 — 4D Rodrigues Splice Definitions, Bounds & Exact Matches -/

section RodDefsV2

private lemma c2e_apply (z : ℂ) : complexToEuc2CLE_A8 z = mkEuc2 z.re z.im := rfl
private lemma c2e_symm_apply (u : Euc2) : complexToEuc2CLE_A8.symm u = toComplex (u 0) (u 1) := rfl

private lemma p1bStep2V2_toComplex_eq (x y : ℝ) :
    toComplex x y = Complex.equivRealProdCLM.symm (x, y) := by
  apply Complex.ext <;> simp [toComplex]

private lemma p1bStep2V2_hasDerivAt_mkEuc2 {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun r => mkEuc2 (f r) (g r)) (mkEuc2 f' g') x := by
  have hpi : HasDerivAt (fun r (i : Fin 2) => ![f r, g r] i) ![f', g'] x :=
    hasDerivAt_pi.mpr fun i => by fin_cases i <;> assumption
  exact ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt x hpi

/-- Explicit `ℝ³` Rodrigues coordinates `(a, x, y)` in handle normal bundle coordinates. -/
def p1bStep2V2_rodCoords (w : ℤ) (s_a s_b ρ : ℝ) (z : Euc4) : R3 :=
  let u := (euc4ToEuc2Prod z).1
  let v := (euc4ToEuc2Prod z).2
  let s := 1 - ‖u‖
  let rad := radialDirection (complexToEuc2CLE_A8.symm u)
  let h := (l4BodyPush_localizedCirclePow w rad).val
  let ur := p1bStep2_rodUnit h.re h.im (p1bStep2_rodLambda s_a s_b s)
  let f1 := p1bStep2_rodF1 ur
  let f2 := p1bStep2_rodF2 ur
  let vb := p1bStep2_euc2BallDiffeo 0 ρ v
  let vp := l4Disk_complexMulCLM (OAIBridge.circlePow w rad).val vb
  (s * ur.1 + vp 0 * f1.1 + vp 1 * f2.1,
   s * ur.2.1 + vp 0 * f1.2.1 + vp 1 * f2.2.1,
   s * ur.2.2 + vp 0 * f1.2.2 + vp 1 * f2.2.2)

/-- Lift of `p1bStep2V2_rodCoords` into `C.ambientSurface × ℂ`. -/
def p1bStep2V2_rodBundleMap (C : HandleSites) (p : ScaledDisk)
    (w : ℤ) (s_a s_b ρ : ℝ) (z : Euc4) : C.ambientSurface × ℂ :=
  let c := p1bStep2V2_rodCoords w s_a s_b ρ z
  let rad := radialDirection (complexToEuc2CLE_A8.symm (euc4ToEuc2Prod z).1)
  (C.torusInclusion p (circleParam c.1, rad), toComplex c.2.1 c.2.2)

/-- Embedded 4D Rodrigues splice map `Euc4 → M`. -/
def p1bStep2V2_rodSurfaceMap {M : Type} (S : FramedSurface) (Φ_emb : complexTwoSpace → M)
    (p : ScaledDisk) (w : ℤ) (s_a s_b ρ : ℝ) (z : Euc4) : M :=
  Φ_emb (S.chart (p1bStep2V2_rodBundleMap S.sites p w s_a s_b ρ z))

/-- Smooth radial clamp `Euc2 → Euc2`: equals `id` on `{‖u‖ ≤ R_1}` and stays in `{‖u‖ ≤ R_2}`. -/
def p1bStep2V2_clampRad (R_1 R_2 : ℝ) (u : Euc2) : Euc2 :=
  let r := ‖u‖
  let t := Real.smoothTransition ((r - R_1) / (R_2 - R_1))
  let rc := (1 - t) * r + t * R_2
  (rc / r) • u

lemma p1bStep2V2_clampRad_eq_id {R_1 R_2 : ℝ} (h12 : R_1 < R_2) {u : Euc2}
    (hu0 : u ≠ 0) (hu1 : ‖u‖ ≤ R_1) : p1bStep2V2_clampRad R_1 R_2 u = u := by
  have hr : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu0
  have ht : Real.smoothTransition ((‖u‖ - R_1) / (R_2 - R_1)) = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  simp [p1bStep2V2_clampRad, ht, div_self hr]

lemma p1bStep2V2_clampRad_norm_bounds {R_1 R_2 : ℝ} (h0 : 0 < R_1) (h12 : R_1 < R_2) {u : Euc2}
    (hu0 : u ≠ 0) :
    min ‖u‖ R_1 ≤ ‖p1bStep2V2_clampRad R_1 R_2 u‖ ∧ ‖p1bStep2V2_clampRad R_1 R_2 u‖ ≤ R_2 := by
  set r := ‖u‖
  have hr_pos : 0 < r := norm_pos_iff.mpr hu0
  set t := Real.smoothTransition ((r - R_1) / (R_2 - R_1))
  have ht0 : 0 ≤ t := Real.smoothTransition.nonneg _
  have ht1 : t ≤ 1 := Real.smoothTransition.le_one _
  set rc := (1 - t) * r + t * R_2
  have hrc_pos : 0 < rc := by
    dsimp [rc]
    have hR2 : 0 < R_2 := h0.trans h12
    by_cases ht : t = 0
    · rw [ht]; linarith
    · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
      nlinarith
  have hnorm : ‖p1bStep2V2_clampRad R_1 R_2 u‖ = rc := by
    change ‖(rc / r) • u‖ = rc
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hrc_pos.le hr_pos.le)]
    exact div_mul_cancel₀ rc hr_pos.ne'
  rw [hnorm]
  constructor
  · by_cases hle : r ≤ R_1
    · have : t = 0 := Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
      simp only [rc, this, sub_zero, one_mul, zero_mul, add_zero]; exact min_le_left _ _
    · push Not at hle; exact (min_le_right _ _).trans (by dsimp [rc]; nlinarith)
  · by_cases hle : r ≤ R_2
    · dsimp [rc]; nlinarith
    · push Not at hle
      have : t = 1 := Real.smoothTransition.one_of_one_le
        ((one_le_div (by linarith)).mpr (by linarith))
      simp [rc, this]

lemma p1bStep2V2_clampRad_contDiffOn {R_1 R_2 : ℝ} :
    ContDiffOn ℝ ∞ (p1bStep2V2_clampRad R_1 R_2) {u : Euc2 | u ≠ 0} := by
  have hr : ContDiffOn ℝ ∞ (fun u : Euc2 => ‖u‖) {u : Euc2 | u ≠ 0} := fun u hu =>
    (contDiffAt_id.norm ℝ hu).contDiffWithinAt
  have ht : ContDiffOn ℝ ∞ (fun u : Euc2 => Real.smoothTransition ((‖u‖ - R_1) / (R_2 - R_1)))
      {u : Euc2 | u ≠ 0} :=
    Real.smoothTransition.contDiff.comp_contDiffOn ((hr.sub contDiffOn_const).div_const _)
  have hrc : ContDiffOn ℝ ∞
      (fun u : Euc2 => (1 - Real.smoothTransition ((‖u‖ - R_1) / (R_2 - R_1))) * ‖u‖ +
        Real.smoothTransition ((‖u‖ - R_1) / (R_2 - R_1)) * R_2) {u : Euc2 | u ≠ 0} :=
    ((contDiffOn_const.sub ht).mul hr).add (ht.mul contDiffOn_const)
  exact (hrc.div hr fun u hu => norm_ne_zero_iff.mpr hu).smul contDiffOn_id

private lemma p1bStep2V2_unitCircle_re_sq_add_im_sq (c : unitCircle) :
    c.val.re ^ 2 + c.val.im ^ 2 = 1 := by
  have h1 : ‖c.val‖ = 1 := unitSphere.unit c
  have h2 := Complex.normSq_eq_norm_sq c.val
  rw [h1, one_pow, Complex.normSq_apply] at h2; nlinarith

lemma p1bStep2V2_circlePow_contDiffOn_euc (w : ℤ) :
    ContDiffOn ℝ ∞
      (fun u : Euc2 => (OAIBridge.circlePow w (radialDirection (complexToEuc2CLE_A8.symm u))).val)
      {u : Euc2 | u ≠ 0} := by
  intro u hu
  have hz : complexToEuc2CLE_A8.symm u ≠ 0 := fun h0 =>
    hu (by simpa using congrArg complexToEuc2CLE_A8 h0)
  have hunit : ContDiffAt ℝ ∞
      (fun x : Euc2 => ‖complexToEuc2CLE_A8.symm x‖⁻¹ • complexToEuc2CLE_A8.symm x) u :=
    (((contDiffAt_id.comp u complexToEuc2CLE_A8.symm.contDiff.contDiffAt).norm ℝ hz).inv
      (norm_ne_zero_iff.mpr hz)).smul complexToEuc2CLE_A8.symm.contDiff.contDiffAt
  have hune : ‖complexToEuc2CLE_A8.symm u‖⁻¹ • complexToEuc2CLE_A8.symm u ≠ 0 :=
    smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hz)) hz
  have hpow : ∀ M : ℤ, ContDiffAt ℝ ∞
      (fun x : Euc2 => (‖complexToEuc2CLE_A8.symm x‖⁻¹ • complexToEuc2CLE_A8.symm x) ^ M) u := by
    intro M; cases M with
    | ofNat n => exact hunit.pow n
    | negSucc n => exact (hunit.pow (n + 1)).inv (pow_ne_zero (n + 1) hune)
  have hev : (fun x : Euc2 => (OAIBridge.circlePow w (radialDirection (complexToEuc2CLE_A8.symm x))).val) =ᶠ[𝓝 u]
      fun x : Euc2 => (‖complexToEuc2CLE_A8.symm x‖⁻¹ • complexToEuc2CLE_A8.symm x) ^ w :=
    Filter.eventually_of_mem ((isOpen_ne (x := (0 : Euc2))).mem_nhds hu) fun x hx => by
      have hxz : complexToEuc2CLE_A8.symm x ≠ 0 := fun h0 =>
        hx (by simpa using congrArg complexToEuc2CLE_A8 h0)
      change (radialDirection (complexToEuc2CLE_A8.symm x)).val ^ w = _
      rw [radialDirection_val hxz]
  exact ((hpow w).congr_of_eventuallyEq hev).contDiffWithinAt

lemma p1bStep2V2_torus_mem_puncturedTorus_of_abs_lt {a : ℝ} (ha : |a| < 1 / 4) (θ : unitCircle) :
    (circleParam a, θ) ∈ puncturedTorus := by
  rintro ⟨x, hx, hEq⟩
  have hxn : ‖x‖ ≤ 2 := (mem_ball_zero_iff.mp hx).le.trans one_le_two
  have hbd := (punctureDisk_coordinate_bounds hxn).1
  have hcp : circleParam (punctureDisk.parametrize x).re = circleParam a := congrArg Prod.fst hEq
  have ⟨hlo, hhi⟩ := abs_lt.mp ha
  have hdiff : |(punctureDisk.parametrize x).re - a| < 1 :=
    abs_lt.mpr ⟨by linarith [hbd.1], by linarith [hbd.2]⟩
  have heq := (circleParam_eq_of_close hdiff).mp hcp
  linarith [hbd.1]

lemma p1bStep2V2_rodCoords_contDiffOn (w : ℤ) (s_a s_b ρ : ℝ) :
    ContDiffOn ℝ ∞ (p1bStep2V2_rodCoords w s_a s_b ρ)
      {z : Euc4 | (euc4ToEuc2Prod z).1 ≠ 0} := by
  let S : Set Euc4 := {z : Euc4 | (euc4ToEuc2Prod z).1 ≠ 0}
  have hu_cd : ContDiffOn ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).1) S :=
    (contDiff_fst.comp contDiff_euc4ToEuc2Prod).contDiffOn
  have hv_cd : ContDiffOn ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).2) S :=
    (contDiff_snd.comp contDiff_euc4ToEuc2Prod).contDiffOn
  have hnorm_cd : ContDiffOn ℝ ∞ (fun z : Euc4 => ‖(euc4ToEuc2Prod z).1‖) S := fun z hz =>
    ((contDiffAt_id.norm ℝ hz).comp z (hu_cd.contDiffAt
      ((isOpen_ne.preimage (continuous_fst.comp continuous_euc4ToEuc2Prod)).mem_nhds hz))).contDiffWithinAt
  have hs_cd : ContDiffOn ℝ ∞ (fun z : Euc4 => 1 - ‖(euc4ToEuc2Prod z).1‖) S :=
    contDiffOn_const.sub hnorm_cd
  have hlam_cd : ContDiffOn ℝ ∞
      (fun z : Euc4 => p1bStep2_rodLambda s_a s_b (1 - ‖(euc4ToEuc2Prod z).1‖)) S :=
    (p1bStep2_rodLambda_contDiff s_a s_b).comp_contDiffOn hs_cd
  have hh_cd : ContDiffOn ℝ ∞
      (fun z : Euc4 => (l4BodyPush_localizedCirclePow w
        (radialDirection (complexToEuc2CLE_A8.symm (euc4ToEuc2Prod z).1))).val) S :=
    (p1bStep2_localizedCirclePow_contDiffOn_euc w).comp hu_cd fun _ hz => hz
  have hc_cd := Complex.reCLM.contDiff.comp_contDiffOn hh_cd
  have hsi_cd := Complex.imCLM.contDiff.comp_contDiffOn hh_cd
  have hur_cd := p1bStep2_rodUnit_contDiffOn hc_cd hsi_cd hlam_cd
    (fun z _ => p1bStep2V2_unitCircle_re_sq_add_im_sq _)
    (fun z _ => p1bStep2_rodLambda_bounds s_a s_b _)
  have hur_ge : ∀ z ∈ S, -1 < (p1bStep2_rodUnit _ _ _).1 := fun z _ => by
    have := p1bStep2_rodUnit_fst_nonneg (p1bStep2V2_unitCircle_re_sq_add_im_sq
      (l4BodyPush_localizedCirclePow w (radialDirection (complexToEuc2CLE_A8.symm (euc4ToEuc2Prod z).1))))
      (p1bStep2_rodLambda_bounds s_a s_b (1 - ‖(euc4ToEuc2Prod z).1‖)).1
      (p1bStep2_rodLambda_bounds s_a s_b (1 - ‖(euc4ToEuc2Prod z).1‖)).2
    linarith
  have hf1_cd := p1bStep2_rodF1_contDiffOn hur_cd hur_ge
  have hf2_cd := p1bStep2_rodF2_contDiffOn hur_cd hur_ge
  have hcw_cd : ContDiffOn ℝ ∞
      (fun z : Euc4 => (OAIBridge.circlePow w
        (radialDirection (complexToEuc2CLE_A8.symm (euc4ToEuc2Prod z).1))).val) S :=
    (p1bStep2V2_circlePow_contDiffOn_euc w).comp hu_cd fun _ hz => hz
  have hvb_cd : ContDiffOn ℝ ∞ (fun z : Euc4 => p1bStep2_euc2BallDiffeo 0 ρ (euc4ToEuc2Prod z).2) S :=
    (p1bStep2_euc2BallDiffeo_contDiff 0 ρ).comp_contDiffOn hv_cd
  have hvp_cd : ContDiffOn ℝ ∞
      (fun z : Euc4 => l4Disk_complexMulCLM
        (OAIBridge.circlePow w (radialDirection (complexToEuc2CLE_A8.symm (euc4ToEuc2Prod z).1))).val
        (p1bStep2_euc2BallDiffeo 0 ρ (euc4ToEuc2Prod z).2)) S := by
    have h := complexToEuc2CLE_A8.contDiff.comp_contDiffOn
      (hcw_cd.mul (complexToEuc2CLE_A8.symm.contDiff.comp_contDiffOn hvb_cd))
    exact h.congr fun z _ => by simp [l4Disk_complexMulCLM_apply]
  have hvp0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp_contDiffOn hvp_cd
  have hvp1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn hvp_cd
  have c1 := ((hs_cd.mul (contDiff_fst.comp_contDiffOn hur_cd)).add
    (hvp0.mul (contDiff_fst.comp_contDiffOn hf1_cd))).add
    (hvp1.mul (contDiff_fst.comp_contDiffOn hf2_cd))
  have c2 := ((hs_cd.mul ((contDiff_fst.comp contDiff_snd).comp_contDiffOn hur_cd)).add
    (hvp0.mul ((contDiff_fst.comp contDiff_snd).comp_contDiffOn hf1_cd))).add
    (hvp1.mul ((contDiff_fst.comp contDiff_snd).comp_contDiffOn hf2_cd))
  have c3 := ((hs_cd.mul ((contDiff_snd.comp contDiff_snd).comp_contDiffOn hur_cd)).add
    (hvp0.mul ((contDiff_snd.comp contDiff_snd).comp_contDiffOn hf1_cd))).add
    (hvp1.mul ((contDiff_snd.comp contDiff_snd).comp_contDiffOn hf2_cd))
  exact c1.prodMk (c2.prodMk c3)

lemma p1bStep2V2_rodCoords_sqNorm (w : ℤ) (s_a s_b ρ : ℝ) (z : Euc4) :
    p1bStep2_sqNorm3 (p1bStep2V2_rodCoords w s_a s_b ρ z) =
      (1 - ‖(euc4ToEuc2Prod z).1‖) ^ 2 + ‖p1bStep2_euc2BallDiffeo 0 ρ (euc4ToEuc2Prod z).2‖ ^ 2 := by
  set u := (euc4ToEuc2Prod z).1
  set v := (euc4ToEuc2Prod z).2
  set s := 1 - ‖u‖
  set rad := radialDirection (complexToEuc2CLE_A8.symm u)
  set h := (l4BodyPush_localizedCirclePow w rad).val
  set ur := p1bStep2_rodUnit h.re h.im (p1bStep2_rodLambda s_a s_b s)
  have hcs := p1bStep2V2_unitCircle_re_sq_add_im_sq (l4BodyPush_localizedCirclePow w rad)
  have hbl := p1bStep2_rodLambda_bounds s_a s_b s
  have hur_n := p1bStep2_rodUnit_sqNorm hcs hbl.1 hbl.2
  have hur_a : -1 < ur.1 := by linarith [p1bStep2_rodUnit_fst_nonneg hcs hbl.1 hbl.2]
  obtain ⟨hd1, hd2, hd12, hn1, hn2, _⟩ := p1bStep2_rodFrame_orthonormal hur_n hur_a
  set vb := p1bStep2_euc2BallDiffeo 0 ρ v
  set vp := l4Disk_complexMulCLM (OAIBridge.circlePow w rad).val vb
  have hvp_sq : vp 0 ^ 2 + vp 1 ^ 2 = ‖vb‖ ^ 2 := by
    have hnorm_vp : ‖vp‖ = ‖vb‖ := by
      simp only [vp, l4Disk_complexMulCLM_apply]
      rw [show ‖complexToEuc2CLE_A8 _‖ = ‖_‖ from complexToEuc2CLE_A8_norm _,
        norm_mul, unitSphere.unit, one_mul, complexToEuc2CLE_A8_symm_norm]
    rw [← hnorm_vp, EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
  simp only [p1bStep2V2_rodCoords, p1bStep2_sqNorm3, p1bStep2_dot3] at hur_n hd1 hd2 hd12 hn1 hn2 ⊢
  linear_combination s ^ 2 * hur_n + vp 0 ^ 2 * hn1 + vp 1 ^ 2 * hn2 +
    2 * s * vp 0 * hd1 + 2 * s * vp 1 * hd2 + 2 * vp 0 * vp 1 * hd12 + hvp_sq

lemma p1bStep2V2_rodCoords_bounds (w : ℤ) (s_a s_b : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (z : Euc4) :
    let c := p1bStep2V2_rodCoords w s_a s_b ρ z
    |c.1| < |1 - ‖(euc4ToEuc2Prod z).1‖| + ρ ∧
    ‖toComplex c.2.1 c.2.2‖ < |1 - ‖(euc4ToEuc2Prod z).1‖| + ρ := by
  intro c
  have hvb : ‖p1bStep2_euc2BallDiffeo 0 ρ (euc4ToEuc2Prod z).2‖ < ρ := by
    simpa [Metric.mem_ball, dist_zero_right] using
      p1bStep2_euc2BallDiffeo_mem_ball 0 hρ (euc4ToEuc2Prod z).2
  have hsq := p1bStep2V2_rodCoords_sqNorm w s_a s_b ρ z
  set a := |1 - ‖(euc4ToEuc2Prod z).1‖|
  have htot : c.1 ^ 2 + c.2.1 ^ 2 + c.2.2 ^ 2 < (a + ρ) ^ 2 := by
    change p1bStep2_sqNorm3 c < (a + ρ) ^ 2
    rw [hsq]
    have ha2 : (1 - ‖(euc4ToEuc2Prod z).1‖) ^ 2 = a ^ 2 := (sq_abs _).symm
    have hvb2 : ‖p1bStep2_euc2BallDiffeo 0 ρ (euc4ToEuc2Prod z).2‖ ^ 2 < ρ ^ 2 := by
      nlinarith [norm_nonneg (p1bStep2_euc2BallDiffeo 0 ρ (euc4ToEuc2Prod z).2)]
    nlinarith [abs_nonneg (1 - ‖(euc4ToEuc2Prod z).1‖)]
  constructor
  · have h1 : c.1 ^ 2 < (a + ρ) ^ 2 := by nlinarith [sq_nonneg c.2.1, sq_nonneg c.2.2]
    nlinarith [sq_abs c.1, abs_nonneg c.1, abs_nonneg (1 - ‖(euc4ToEuc2Prod z).1‖)]
  · have h2 : ‖toComplex c.2.1 c.2.2‖ ^ 2 = c.2.1 ^ 2 + c.2.2 ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [toComplex]; ring
    have h3 : ‖toComplex c.2.1 c.2.2‖ ^ 2 < (a + ρ) ^ 2 := by nlinarith [sq_nonneg c.1]
    nlinarith [norm_nonneg (toComplex c.2.1 c.2.2), abs_nonneg (1 - ‖(euc4ToEuc2Prod z).1‖)]

lemma p1bStep2V2_rodCoords_core_bounds (w : ℤ) (s_a s_b ρ : ℝ) (u : Euc2) :
    let c := p1bStep2V2_rodCoords w s_a s_b ρ (euc2ProdToEuc4 (u, 0))
    |c.1| ≤ |1 - ‖u‖| ∧ ‖toComplex c.2.1 c.2.2‖ ≤ |1 - ‖u‖| := by
  intro c
  have hsq := p1bStep2V2_rodCoords_sqNorm w s_a s_b ρ (euc2ProdToEuc4 (u, 0))
  simp only [euc4ToEuc2Prod_euc2ProdToEuc4, p1bStep2_euc2BallDiffeo_zero, norm_zero,
    zero_pow two_ne_zero, add_zero, p1bStep2_sqNorm3] at hsq
  have ha2 : (1 - ‖u‖) ^ 2 = |1 - ‖u‖| ^ 2 := (sq_abs _).symm
  constructor
  · have h1 : c.1 ^ 2 ≤ |1 - ‖u‖| ^ 2 := by nlinarith [sq_nonneg c.2.1, sq_nonneg c.2.2]
    nlinarith [sq_abs c.1, abs_nonneg c.1, abs_nonneg (1 - ‖u‖)]
  · have h2 : ‖toComplex c.2.1 c.2.2‖ ^ 2 = c.2.1 ^ 2 + c.2.2 ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [toComplex]; ring
    have h3 : ‖toComplex c.2.1 c.2.2‖ ^ 2 ≤ |1 - ‖u‖| ^ 2 := by nlinarith [sq_nonneg c.1]
    nlinarith [norm_nonneg (toComplex c.2.1 c.2.2), abs_nonneg (1 - ‖u‖)]

lemma p1bStep2V2_rodBundleMap_eq_untwisted_of_le (C : HandleSites) (p : ScaledDisk)
    (w : ℤ) {s_a s_b ρ : ℝ} (hab : s_a < s_b) (z : Euc4)
    (hu : ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - s_b) :
    p1bStep2V2_rodBundleMap C p w s_a s_b ρ z =
      C.outletChart p .second 1
        (complexToEuc2CLE_A8.symm (euc4ToEuc2Prod z).1,
         complexToEuc2CLE_A8.symm
           (l4Disk_complexMulCLM
             (OAIBridge.circlePow w (radialDirection (complexToEuc2CLE_A8.symm (euc4ToEuc2Prod z).1))).val
             (p1bStep2_euc2BallDiffeo 0 ρ (euc4ToEuc2Prod z).2))) := by
  have hlam : p1bStep2_rodLambda s_a s_b (1 - ‖(euc4ToEuc2Prod z).1‖) = 0 :=
    p1bStep2_rodLambda_eq_zero hab (by linarith)
  simp only [p1bStep2V2_rodBundleMap, p1bStep2V2_rodCoords, hlam, p1bStep2_rodUnit_lam_zero,
    p1bStep2_rodF1_at_std, p1bStep2_rodF2_at_std, mul_zero, mul_neg, mul_one, zero_add, add_zero,
    HandleSites.outletChart, Function.comp_apply, Prod.map_apply, id_eq,
    TorusFactor.outletCoordinates, TorusFactor.permute, TorusFactor.signedDistance,
    rotateNormal, Pi.one_apply, complexToEuc2CLE_A8_symm_norm]
  congr 2 <;> simp [c2e_symm_apply, c2e_apply, l4Disk_complexMulCLM_apply, mkEuc2, toComplex]

lemma p1bStep2V2_rodBundleMap_core_eq_twisted_of_ge (C : HandleSites) (p : ScaledDisk)
    (w : ℤ) {s_a s_b ρ : ℝ} (hab : s_a < s_b)
    (h : C.ambientSurface → unitCircle) (hh : Continuous h)
    (hgen : h ∘ C.generatingCircle p .second = l4BodyPush_localizedCirclePow w)
    (u : Euc2) (hu : 1 - s_a ≤ ‖u‖) :
    p1bStep2V2_rodBundleMap C p w s_a s_b ρ (euc2ProdToEuc4 (u, 0)) =
      swarmNormalGauge h hh (C.outletChart p .second 1 (complexToEuc2CLE_A8.symm u, 0)) := by
  rw [l4BodyPush_swarmNormalGauge_rotates_collarRadial]
  have hlam : p1bStep2_rodLambda s_a s_b (1 - ‖u‖) = 1 :=
    p1bStep2_rodLambda_eq_one hab (by linarith)
  have hcs := p1bStep2V2_unitCircle_re_sq_add_im_sq
    (l4BodyPush_localizedCirclePow w (radialDirection (complexToEuc2CLE_A8.symm u)))
  have hgen_u : h (C.torusInclusion p (circleParam 0, radialDirection (complexToEuc2CLE_A8.symm u))) =
      l4BodyPush_localizedCirclePow w (radialDirection (complexToEuc2CLE_A8.symm u)) := by
    have := congrFun hgen (radialDirection (complexToEuc2CLE_A8.symm u))
    simpa [Function.comp_apply, HandleSites.generatingCircle, TorusFactor.coordinateCircle,
      circleParam_zero] using this
  simp only [p1bStep2V2_rodBundleMap, p1bStep2V2_rodCoords, euc4ToEuc2Prod_euc2ProdToEuc4,
    p1bStep2_euc2BallDiffeo_zero, map_zero, PiLp.zero_apply, zero_mul, add_zero, hlam,
    p1bStep2_rodUnit_lam_one hcs, mul_zero, mul_neg, complexToEuc2CLE_A8_symm_norm,
    Complex.zero_re, Complex.zero_im, hgen_u]
  refine Prod.ext rfl ?_
  apply Complex.ext <;> simp [toComplex] <;> ring

lemma p1bStep2V2_rodBundleMap_core_eq_untwisted_off_arc (C : HandleSites) (p : ScaledDisk)
    (w : ℤ) (s_a s_b ρ : ℝ) (u : Euc2)
    (hoff : radialDirection (complexToEuc2CLE_A8.symm u) ∉ circleParam '' Icc (3 / 16 : ℝ) (5 / 16)) :
    p1bStep2V2_rodBundleMap C p w s_a s_b ρ (euc2ProdToEuc4 (u, 0)) =
      C.outletChart p .second 1 (complexToEuc2CLE_A8.symm u, 0) := by
  have hh1 : l4BodyPush_localizedCirclePow w (radialDirection (complexToEuc2CLE_A8.symm u)) = 1 := by
    obtain ⟨t, ht, hteq⟩ := circleParam_Ico (0 : ℝ) (radialDirection (complexToEuc2CLE_A8.symm u))
    rw [← hteq]
    by_cases h1 : t ≤ 3 / 16
    · exact l4BodyPush_localizedCirclePow_eq_one_of_le ht.1 h1
    · by_cases h2 : 5 / 16 ≤ t
      · exact l4BodyPush_localizedCirclePow_eq_one_of_ge h2 (by linarith [ht.2])
      · exfalso; exact hoff ⟨t, ⟨le_of_not_ge h1, le_of_not_ge h2⟩, hteq⟩
  have hh_re : (l4BodyPush_localizedCirclePow w (radialDirection (complexToEuc2CLE_A8.symm u))).val.re = 1 := by
    rw [hh1]; rfl
  have hh_im : (l4BodyPush_localizedCirclePow w (radialDirection (complexToEuc2CLE_A8.symm u))).val.im = 0 := by
    rw [hh1]; rfl
  simp only [p1bStep2V2_rodBundleMap, p1bStep2V2_rodCoords, euc4ToEuc2Prod_euc2ProdToEuc4,
    p1bStep2_euc2BallDiffeo_zero, map_zero, PiLp.zero_apply, zero_mul, add_zero, hh_re, hh_im,
    p1bStep2_rodUnit_id, mul_zero, mul_neg, mul_one, HandleSites.outletChart, Function.comp_apply,
    Prod.map_apply, id_eq, TorusFactor.outletCoordinates, TorusFactor.permute, Prod.swap_prod_mk,
    TorusFactor.signedDistance, rotateNormal, Pi.one_apply, complexToEuc2CLE_A8_symm_norm,
    Complex.zero_re, Complex.zero_im]

lemma p1bStep2V2_rodBundleMap_core_injOn (C : HandleSites) {p : ScaledDisk} (hp : p ∈ C.sites)
    (w : ℤ) {s_a s_b s_max ρ : ℝ} (hsa_pos : 0 < s_a) (hab : s_a < s_b) (hsa_lt : s_a < 1 / 2)
    (hsmax : s_max < 1 / 4) :
    InjOn (fun u : Euc2 => p1bStep2V2_rodBundleMap C p w s_a s_b ρ (euc2ProdToEuc4 (u, 0)))
      {u : Euc2 | 1 - s_max < ‖u‖ ∧ ‖u‖ < 1 + s_a / 2} := by
  intro u₁ hu₁ u₂ hu₂ hEq
  have ha1 : |(p1bStep2V2_rodCoords w s_a s_b ρ (euc2ProdToEuc4 (u₁, 0))).1| < 1 / 4 :=
    (p1bStep2V2_rodCoords_core_bounds w s_a s_b ρ u₁).1.trans_lt
      (abs_lt.mpr ⟨by linarith [hu₁.2], by linarith [hu₁.1]⟩)
  have ha2 : |(p1bStep2V2_rodCoords w s_a s_b ρ (euc2ProdToEuc4 (u₂, 0))).1| < 1 / 4 :=
    (p1bStep2V2_rodCoords_core_bounds w s_a s_b ρ u₂).1.trans_lt
      (abs_lt.mpr ⟨by linarith [hu₂.2], by linarith [hu₂.1]⟩)
  have htor := (C.torusInclusion_eq hp hp
    (puncturedTorus_subset_chart (p1bStep2V2_torus_mem_puncturedTorus_of_abs_lt ha1 _))
    (puncturedTorus_subset_chart (p1bStep2V2_torus_mem_puncturedTorus_of_abs_lt ha2 _))
    (congrArg Prod.fst hEq)).2
  have hrad_eq : radialDirection (complexToEuc2CLE_A8.symm u₁) =
      radialDirection (complexToEuc2CLE_A8.symm u₂) := congrArg Prod.snd htor
  have hc1_eq : (p1bStep2V2_rodCoords w s_a s_b ρ (euc2ProdToEuc4 (u₁, 0))).1 =
      (p1bStep2V2_rodCoords w s_a s_b ρ (euc2ProdToEuc4 (u₂, 0))).1 :=
    (circleParam_eq_of_close (by
      have ⟨l1, r1⟩ := abs_lt.mp ha1; have ⟨l2, r2⟩ := abs_lt.mp ha2
      exact abs_lt.mpr ⟨by linarith, by linarith⟩)).mp (congrArg Prod.fst htor)
  have hxi_eq := congrArg Prod.snd hEq
  have hc2_eq : (p1bStep2V2_rodCoords w s_a s_b ρ (euc2ProdToEuc4 (u₁, 0))).2.1 =
      (p1bStep2V2_rodCoords w s_a s_b ρ (euc2ProdToEuc4 (u₂, 0))).2.1 := by
    simpa [p1bStep2V2_rodBundleMap, toComplex] using congrArg Complex.re hxi_eq
  have hc3_eq : (p1bStep2V2_rodCoords w s_a s_b ρ (euc2ProdToEuc4 (u₁, 0))).2.2 =
      (p1bStep2V2_rodCoords w s_a s_b ρ (euc2ProdToEuc4 (u₂, 0))).2.2 := by
    simpa [p1bStep2V2_rodBundleMap, toComplex] using congrArg Complex.im hxi_eq
  have hc_eq : p1bStep2V2_rodCoords w s_a s_b ρ (euc2ProdToEuc4 (u₁, 0)) =
      p1bStep2V2_rodCoords w s_a s_b ρ (euc2ProdToEuc4 (u₂, 0)) :=
    Prod.ext hc1_eq (Prod.ext hc2_eq hc3_eq)
  have hsq_eq : (1 - ‖u₁‖) ^ 2 = (1 - ‖u₂‖) ^ 2 := by
    have h1 := p1bStep2V2_rodCoords_sqNorm w s_a s_b ρ (euc2ProdToEuc4 (u₁, 0))
    have h2 := p1bStep2V2_rodCoords_sqNorm w s_a s_b ρ (euc2ProdToEuc4 (u₂, 0))
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4, p1bStep2_euc2BallDiffeo_zero, norm_zero,
      zero_pow two_ne_zero, add_zero] at h1 h2
    rw [← h1, ← h2, hc_eq]
  have hs_eq : 1 - ‖u₁‖ = 1 - ‖u₂‖ := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with h | h
    · exact h
    · have hl1 : p1bStep2_rodLambda s_a s_b (1 - ‖u₁‖) = 1 :=
        p1bStep2_rodLambda_eq_one hab (by linarith [hu₁.2, hu₂.2])
      have hl2 : p1bStep2_rodLambda s_a s_b (1 - ‖u₂‖) = 1 :=
        p1bStep2_rodLambda_eq_one hab (by linarith [hu₁.2, hu₂.2])
      set hh := (l4BodyPush_localizedCirclePow w (radialDirection (complexToEuc2CLE_A8.symm u₁))).val
      have hcs := p1bStep2V2_unitCircle_re_sq_add_im_sq
        (l4BodyPush_localizedCirclePow w (radialDirection (complexToEuc2CLE_A8.symm u₁)))
      simp only [p1bStep2V2_rodCoords, euc4ToEuc2Prod_euc2ProdToEuc4, p1bStep2_euc2BallDiffeo_zero,
        map_zero, PiLp.zero_apply, zero_mul, add_zero, ← hrad_eq, hl1, hl2,
        p1bStep2_rodUnit_lam_one hcs] at hc2_eq hc3_eq
      have : (1 - ‖u₁‖) * (hh.re ^ 2 + hh.im ^ 2) = (1 - ‖u₂‖) * (hh.re ^ 2 + hh.im ^ 2) := by
        linear_combination -hh.re * hc2_eq - hh.im * hc3_eq
      rwa [hcs, mul_one, mul_one] at this
  have hnorm_eq : ‖u₁‖ = ‖u₂‖ := by linarith
  apply complexToEuc2CLE_A8.symm.injective
  have e1 := scale_radialDirection (complexToEuc2CLE_A8.symm u₁)
  have e2 := scale_radialDirection (complexToEuc2CLE_A8.symm u₂)
  rw [← e1, ← e2, complexToEuc2CLE_A8_symm_norm, complexToEuc2CLE_A8_symm_norm, hnorm_eq, hrad_eq]

end RodDefsV2

/-! ## Section 2 — Smoothness & Regularity (`Bijective fderiv`) Along `v = 0` -/

section SmoothAndRegV2

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma p1bStep2V2_localDiffeoAt_bij_fderiv {f : complexTwoSpace → complexTwoSpace}
    {x : complexTwoSpace} (hf : LocalDiffeoAt f x) :
    Function.Bijective (fderiv ℝ f x) := by
  obtain ⟨g, hg⟩ := hf.inverseGerms
  have hdf : DifferentiableAt ℝ f x := hf.smoothAt.contDiffAt.differentiableAt (by simp)
  have hdg : DifferentiableAt ℝ g (f x) := hg.inverseSmoothAt.contDiffAt.differentiableAt (by simp)
  have hcomp := (hdg.hasFDerivAt.comp x hdf.hasFDerivAt).congr_of_eventuallyEq hg.leftInverseNear.symm
  have hfd : (fderiv ℝ g (f x)).comp (fderiv ℝ f x) = ContinuousLinearMap.id ℝ complexTwoSpace :=
    hcomp.fderiv.symm.trans fderiv_id
  have hinj : Injective (fderiv ℝ f x) := fun a b hab => by
    have ha := congrArg (fun L : complexTwoSpace →L[ℝ] complexTwoSpace => L a) hfd
    have hb := congrArg (fun L : complexTwoSpace →L[ℝ] complexTwoSpace => L b) hfd
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
    exact ha.symm.trans ((congrArg _ hab).trans hb)
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

lemma p1bStep2V2_torusChartMap_contMDiffAt_and_bij
    (S : FramedSurface) {W_amb : Set complexTwoSpace} {Φ_emb : complexTwoSpace → M}
    (hW_open : IsOpen W_amb)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_emb W_amb)
    (hΦ_reg : ∀ y ∈ W_amb, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_emb y) ∘ Φ_emb) y))
    {O : Set (S.sites.ambientSurface × ℂ)} (hO_open : IsOpen O)
    (hO_diffeo : DiffeoOn S.chart O) (hO_W : S.chart '' O ⊆ W_amb)
    {p : ScaledDisk} (hp : p ∈ S.sites.sites) {q : Euc4}
    (htor_src : torusParam (complexToEuc2CLE_A8.symm (euc4ToEuc2Prod q).1) ∈ torusChartSource)
    (hmemO : (S.sites.torusInclusion p (torusParam (complexToEuc2CLE_A8.symm (euc4ToEuc2Prod q).1)),
      complexToEuc2CLE_A8.symm (euc4ToEuc2Prod q).2) ∈ O) :
    ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (p1bStep2_torusChartMap S Φ_emb p) q ∧
    Function.Bijective
      (fderiv ℝ (chartAt Euc4 (p1bStep2_torusChartMap S Φ_emb p q) ∘
        p1bStep2_torusChartMap S Φ_emb p) q) := by
  let ψ : complexTwoSpace → complexTwoSpace := fun x =>
    S.chart (S.sites.torusInclusion p (torusParam x.1), x.2)
  have hloc : LocalDiffeoAt ψ (complexTwoToEuc4CLE_A8.symm q) := by
    have h1 : LocalDiffeoAt (fun x : ℂ => S.sites.torusInclusion p (torusParam x))
        (complexTwoToEuc4CLE_A8.symm q).1 :=
      (localDiffeoAt_torusParam _).join ((S.sites.diffeoOn_torusInclusion hp).localDiffeoAt _ htor_src)
    have h2 : LocalDiffeoAt (fun x : complexTwoSpace => (S.sites.torusInclusion p (torusParam x.1), x.2))
        (complexTwoToEuc4CLE_A8.symm q) :=
      h1.prodMap (LocalDiffeoAt.id _)
    exact h2.join (hO_diffeo.localDiffeoAt _ hmemO)
  have hψ_W : ψ (complexTwoToEuc4CLE_A8.symm q) ∈ W_amb := hO_W ⟨_, hmemO, rfl⟩
  have hψ_cd : ContMDiffAt (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, complexTwoSpace)) ∞ ψ
      (complexTwoToEuc4CLE_A8.symm q) := hloc.smoothAt.contDiffAt.contMDiffAt
  have hF_eq : p1bStep2_torusChartMap S Φ_emb p = Φ_emb ∘ ψ ∘ complexTwoToEuc4CLE_A8.symm := by
    funext x; simp [p1bStep2_torusChartMap, ψ, complexTwoToEuc4CLE_A8_symm_apply]
  rw [hF_eq]
  constructor
  · exact ((hΦ_cd.contMDiffAt (hW_open.mem_nhds hψ_W)).comp _ hψ_cd).comp _
      complexTwoToEuc4CLE_A8.symm.contDiff.contMDiff.contMDiffAt
  · have hdΦ : DifferentiableAt ℝ (chartAt Euc4 (Φ_emb (ψ (complexTwoToEuc4CLE_A8.symm q))) ∘ Φ_emb)
        (ψ (complexTwoToEuc4CLE_A8.symm q)) :=
      (contMDiffAt_iff_contDiffAt.mp
        ((contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds
          (mem_chart_source Euc4 _))).comp _ (hΦ_cd.contMDiffAt (hW_open.mem_nhds hψ_W)))).differentiableAt (by simp)
    have hdψ : DifferentiableAt ℝ ψ (complexTwoToEuc4CLE_A8.symm q) :=
      hloc.smoothAt.contDiffAt.differentiableAt (by simp)
    have hbijψ : Function.Bijective (fderiv ℝ ψ (complexTwoToEuc4CLE_A8.symm q)) :=
      p1bStep2V2_localDiffeoAt_bij_fderiv hloc
    have hc1 := (hdΦ.hasFDerivAt.comp _ hdψ.hasFDerivAt).comp q complexTwoToEuc4CLE_A8.symm.hasFDerivAt
    change Function.Bijective (fderiv ℝ (((chartAt Euc4 (Φ_emb (ψ (complexTwoToEuc4CLE_A8.symm q))) ∘ Φ_emb) ∘ ψ) ∘
      complexTwoToEuc4CLE_A8.symm) q)
    rw [hc1.fderiv]
    exact (hΦ_reg _ hψ_W).comp (hbijψ.comp complexTwoToEuc4CLE_A8.symm.bijective)

/-- Core 4D linear algebra: the torus-chart lift `L(u, v) = (c.1, τ(u), c.2.1, c.2.2)` of
`p1bStep2V2_rodCoords` has bijective Fréchet derivative at every `(u₀, 0)` with `u₀ ≠ 0`. -/
private lemma p1bStep2V2_rodLift_bij_fderiv (w : ℤ) (s_a s_b : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    {u₀ : Euc2} (hu₀ : u₀ ≠ 0) {a₀ : ℝ}
    (ha₀ : radialDirection (complexToEuc2CLE_A8.symm u₀) ≠ circleParam a₀) :
    let τ : Euc4 → ℝ := fun z => argumentLift a₀ (radialDirection (complexToEuc2CLE_A8.symm (euc4ToEuc2Prod z).1))
    let L : Euc4 → Euc4 := fun z =>
      let c := p1bStep2V2_rodCoords w s_a s_b ρ z
      euc2ProdToEuc4 (mkEuc2 c.1 (τ z), mkEuc2 c.2.1 c.2.2)
    Function.Bijective (fderiv ℝ L (euc2ProdToEuc4 (u₀, 0))) := by
  intro τ L
  set z₀ := euc2ProdToEuc4 (u₀, 0)
  have hτ_cd : ContDiffAt ℝ ∞ τ z₀ :=
    (((SmoothAt.of_contDiff (contDiff_fst.comp contDiff_euc4ToEuc2Prod)).thenComp
      (p1bStep2_radialDirection_smoothAt_euc (by simpa [z₀] using hu₀))).thenComp
      (smoothAt_argumentLift (by simpa [z₀] using ha₀))).contDiffAt
  have hc_cd : ContDiffAt ℝ ∞ (p1bStep2V2_rodCoords w s_a s_b ρ) z₀ :=
    (p1bStep2V2_rodCoords_contDiffOn w s_a s_b ρ).contDiffAt
      ((isOpen_ne.preimage (continuous_fst.comp continuous_euc4ToEuc2Prod)).mem_nhds (by simpa [z₀] using hu₀))
  have hmk_cd : ∀ {f g : Euc4 → ℝ}, ContDiffAt ℝ ∞ f z₀ → ContDiffAt ℝ ∞ g z₀ →
      ContDiffAt ℝ ∞ (fun z => mkEuc2 (f z) (g z)) z₀ := fun hf hg =>
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp z₀
      (contDiffAt_pi.mpr fun i => by fin_cases i <;> assumption)
  have hL_diff : DifferentiableAt ℝ L z₀ :=
    (contDiff_euc2ProdToEuc4.contDiffAt.comp z₀
      ((hmk_cd (contDiff_fst.contDiffAt.comp z₀ hc_cd) hτ_cd).prodMk
        (hmk_cd ((contDiff_fst.comp contDiff_snd).contDiffAt.comp z₀ hc_cd)
          ((contDiff_snd.comp contDiff_snd).contDiffAt.comp z₀ hc_cd)))).differentiableAt (by simp)
  -- Show injectivity of `fderiv ℝ L z₀`; surjectivity follows from `finrank = finrank`.
  have hinj : Injective (fderiv ℝ L z₀) := by
    rw [injective_iff_map_eq_zero]
    intro δ hδ
    let δu := (euc4ToEuc2Prod δ).1
    let δv := (euc4ToEuc2Prod δ).2
    let γ : ℝ → Euc4 := fun r => z₀ + r • δ
    have hγ0 : γ 0 = z₀ := by simp [γ]
    have hγd : HasDerivAt γ δ 0 :=
      ((hasDerivAt_const (0 : ℝ) z₀).add ((hasDerivAt_id (0 : ℝ)).smul_const δ)).congr_deriv (by simp)
    have hLγ : HasDerivAt (L ∘ γ) 0 0 := by
      have hL0 : HasFDerivAt L (fderiv ℝ L z₀) (γ 0) := by rw [hγ0]; exact hL_diff.hasFDerivAt
      exact (hL0.comp_hasDerivAt (0 : ℝ) hγd).congr_deriv (by simp [hδ])
    -- Step 1: From coordinate 1 (`τ`), show `δu = t • u₀` is purely radial!
    have hτγ : HasDerivAt (fun r => τ (γ r)) 0 0 := by
      have hproj : HasFDerivAt (fun q : Euc4 => (euc4ToEuc2Prod q).1 1)
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp
            ((ContinuousLinearMap.fst ℝ Euc2 Euc2).comp euc2ProdToEuc4CLE_A8.symm.toContinuousLinearMap))
          (L (γ 0)) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp
          ((ContinuousLinearMap.fst ℝ Euc2 Euc2).comp euc2ProdToEuc4CLE_A8.symm.toContinuousLinearMap)).hasFDerivAt
      have h1 := hproj.comp_hasDerivAt (0 : ℝ) hLγ
      refine (h1.congr_deriv (by simp [euc4ToEuc2Prod])).congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)
      simp [L, mkEuc2, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hrad_zero : HasDerivAt
        (fun r : ℝ => (radialDirection (complexToEuc2CLE_A8.symm (u₀ + r • δu))).val) 0 0 := by
      have hexp : HasDerivAt (fun r : ℝ => Complex.exp (((2 * π * τ (γ r) : ℝ) : ℂ) * Complex.I)) 0 0 := by
        have h1 : HasDerivAt (fun r : ℝ => ((2 * π * τ (γ r) : ℝ) : ℂ) * Complex.I) 0 0 := by
          have h2 := ((hτγ.const_mul (2 * π)).ofReal_comp).mul_const Complex.I
          simpa using h2
        simpa using h1.cexp
      refine hexp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)
      dsimp only
      have hfst : (euc4ToEuc2Prod (γ r)).1 = u₀ + r • δu := by
        change (euc2ProdToEuc4CLE_A8.symm (z₀ + r • δ)).1 = u₀ + r • δu
        simp [z₀, δu, map_add, map_smul]
      rw [← hfst]
      change (radialDirection (complexToEuc2CLE_A8.symm (euc4ToEuc2Prod (γ r)).1)).val = _
      rw [← p1bStep2_circleParam_val, circleParam_argumentLift]
    have hzu₀ : complexToEuc2CLE_A8.symm u₀ ≠ 0 :=
      fun h0 => hu₀ (complexToEuc2CLE_A8.symm.map_eq_zero_iff.mp h0)
    have hline : HasDerivAt (fun r : ℝ => complexToEuc2CLE_A8.symm (u₀ + r • δu))
        (complexToEuc2CLE_A8.symm δu) 0 := by
      have h1 : (fun r : ℝ => complexToEuc2CLE_A8.symm (u₀ + r • δu)) =
          fun r => complexToEuc2CLE_A8.symm u₀ + r • complexToEuc2CLE_A8.symm δu := by
        funext r; simp [map_add, map_smul]
      rw [h1]
      exact ((hasDerivAt_const (0 : ℝ) (complexToEuc2CLE_A8.symm u₀)).add
        ((hasDerivAt_id (0 : ℝ)).smul_const (complexToEuc2CLE_A8.symm δu))).congr_deriv (by simp)
    have hinv_diff : DifferentiableAt ℝ (fun r : ℝ => ‖complexToEuc2CLE_A8.symm (u₀ + r • δu)‖⁻¹) 0 := by
      have hhz : complexToEuc2CLE_A8.symm (u₀ + (0 : ℝ) • δu) ≠ 0 := by simpa using hzu₀
      have hnorm_d : DifferentiableAt ℝ (fun r : ℝ => ‖complexToEuc2CLE_A8.symm (u₀ + r • δu)‖) 0 :=
        ((contDiffAt_norm (n := ∞) ℝ hhz).differentiableAt (by simp)).comp (0 : ℝ) hline.differentiableAt
      exact hnorm_d.inv (norm_ne_zero_iff.mpr hhz)
    set f0' : ℝ := deriv (fun r : ℝ => ‖complexToEuc2CLE_A8.symm (u₀ + r • δu)‖⁻¹) 0
    have hrad_prod : HasDerivAt
        (fun r : ℝ => (radialDirection (complexToEuc2CLE_A8.symm (u₀ + r • δu))).val)
        (f0' • complexToEuc2CLE_A8.symm u₀ + ‖u₀‖⁻¹ • complexToEuc2CLE_A8.symm δu) 0 := by
      have hmul : HasDerivAt (fun r : ℝ => ‖complexToEuc2CLE_A8.symm (u₀ + r • δu)‖⁻¹ •
          complexToEuc2CLE_A8.symm (u₀ + r • δu))
          (f0' • complexToEuc2CLE_A8.symm u₀ + ‖u₀‖⁻¹ • complexToEuc2CLE_A8.symm δu) 0 :=
        (hinv_diff.hasDerivAt.smul hline).congr_deriv (by
          rw [add_comm]
          congr 1
          · rw [zero_smul, add_zero]
          · rw [zero_smul, add_zero, complexToEuc2CLE_A8_symm_norm])
      refine hmul.congr_of_eventuallyEq ?_
      filter_upwards [hline.continuousAt.preimage_mem_nhds
        (isOpen_ne.mem_nhds (by rw [zero_smul, add_zero]; exact hzu₀))] with r hr
      exact radialDirection_val hr
    have hrad_eq0 : f0' • complexToEuc2CLE_A8.symm u₀ + ‖u₀‖⁻¹ • complexToEuc2CLE_A8.symm δu = 0 :=
      hrad_prod.unique hrad_zero
    set t : ℝ := -(‖u₀‖ * f0')
    have hδu_rad : δu = t • u₀ := by
      apply complexToEuc2CLE_A8.symm.injective
      have hn0 : ‖u₀‖ ≠ 0 := norm_ne_zero_iff.mpr hu₀
      have h1 : ‖u₀‖⁻¹ • complexToEuc2CLE_A8.symm δu = (-f0') • complexToEuc2CLE_A8.symm u₀ := by
        rw [neg_smul, eq_neg_of_add_eq_zero_right hrad_eq0]
      have h2 := congrArg (fun x : ℂ => ‖u₀‖ • x) h1
      simp only [smul_smul, mul_inv_cancel₀ hn0, one_smul] at h2
      rw [h2, map_smul]; dsimp only [t]; ring_nf
    -- Step 2: Project `L ∘ γ` onto `c = rodCoords`, and dot with `ur₀` to force `t = 0`!
    have hcγ : HasDerivAt (fun r => p1bStep2V2_rodCoords w s_a s_b ρ (γ r)) (0, 0, 0) 0 := by
      have hp1 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp
        ((ContinuousLinearMap.fst ℝ Euc2 Euc2).comp euc2ProdToEuc4CLE_A8.symm.toContinuousLinearMap)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hLγ
      have hp2 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp
        ((ContinuousLinearMap.snd ℝ Euc2 Euc2).comp euc2ProdToEuc4CLE_A8.symm.toContinuousLinearMap)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hLγ
      have hp3 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp
        ((ContinuousLinearMap.snd ℝ Euc2 Euc2).comp euc2ProdToEuc4CLE_A8.symm.toContinuousLinearMap)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hLγ
      refine ((hp1.prodMk (hp2.prodMk hp3)).congr_deriv (by simp [euc4ToEuc2Prod])).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun r => ?_)
      simp [L, mkEuc2, euc4ToEuc2Prod_euc2ProdToEuc4]
    set rad₀ := radialDirection (complexToEuc2CLE_A8.symm u₀)
    set h₀ := (l4BodyPush_localizedCirclePow w rad₀).val
    set cw₀ := (OAIBridge.circlePow w rad₀).val
    have hcs₀ := p1bStep2V2_unitCircle_re_sq_add_im_sq (l4BodyPush_localizedCirclePow w rad₀)
    let sr : ℝ → ℝ := fun r => 1 - (1 + r * t) * ‖u₀‖
    let ur_r : ℝ → R3 := fun r => p1bStep2_rodUnit h₀.re h₀.im (p1bStep2_rodLambda s_a s_b (sr r))
    let f1_r : ℝ → R3 := fun r => p1bStep2_rodF1 (ur_r r)
    let f2_r : ℝ → R3 := fun r => p1bStep2_rodF2 (ur_r r)
    let vp_r : ℝ → Euc2 := fun r => l4Disk_complexMulCLM cw₀ (p1bStep2_euc2BallDiffeo 0 ρ (r • δv))
    have hsr_d : HasDerivAt sr (-(t * ‖u₀‖)) 0 := by
      have h1 : HasDerivAt (fun r : ℝ => (1 + r * t) * ‖u₀‖) (t * ‖u₀‖) 0 := by
        exact (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add
          ((hasDerivAt_id (0 : ℝ)).mul_const t)).mul_const ‖u₀‖).congr_deriv (by ring)
      exact ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub h1).congr_deriv (by ring)
    have hur_cd : ContDiff ℝ ∞ ur_r := by
      have hsr_cd : ContDiff ℝ ∞ sr :=
        contDiff_const.sub ((contDiff_const.add (contDiff_id.mul contDiff_const)).mul contDiff_const)
      have hlam_cd : ContDiff ℝ ∞ (fun r => p1bStep2_rodLambda s_a s_b (sr r)) :=
        (p1bStep2_rodLambda_contDiff s_a s_b).comp hsr_cd
      simpa [contDiffOn_univ] using p1bStep2_rodUnit_contDiffOn (S := Set.univ)
        contDiffOn_const contDiffOn_const hlam_cd.contDiffOn
        (fun _ _ => hcs₀) (fun r _ => p1bStep2_rodLambda_bounds s_a s_b (sr r))
    have hur_a : ∀ r, -1 < (ur_r r).1 := fun r => by
      have := p1bStep2_rodUnit_fst_nonneg hcs₀
        (p1bStep2_rodLambda_bounds s_a s_b (sr r)).1 (p1bStep2_rodLambda_bounds s_a s_b (sr r)).2
      linarith
    have hf1_cd : ContDiff ℝ ∞ f1_r := by
      simpa [contDiffOn_univ] using p1bStep2_rodF1_contDiffOn (S := Set.univ) hur_cd.contDiffOn (fun r _ => hur_a r)
    have hf2_cd : ContDiff ℝ ∞ f2_r := by
      simpa [contDiffOn_univ] using p1bStep2_rodF2_contDiffOn (S := Set.univ) hur_cd.contDiffOn (fun r _ => hur_a r)
    have hvp_d : HasDerivAt vp_r (ρ • l4Disk_complexMulCLM cw₀ δv) 0 := by
      have hb_d : HasDerivAt (fun r : ℝ => p1bStep2_euc2BallDiffeo 0 ρ (r • δv)) (ρ • δv) 0 := by
        have hline_v : HasDerivAt (fun r : ℝ => r • δv) δv 0 :=
          ((hasDerivAt_id (0 : ℝ)).smul_const δv).congr_deriv (by simp)
        have hfd0 : HasFDerivAt (p1bStep2_euc2BallDiffeo 0 ρ)
            (ρ • ContinuousLinearMap.id ℝ Euc2) ((0 : ℝ) • δv) := by
          rw [zero_smul, ← p1bStep2_euc2BallDiffeo_fderiv_zero ρ]
          exact ((p1bStep2_euc2BallDiffeo_contDiff 0 ρ).differentiable (by simp) 0).hasFDerivAt
        exact hfd0.comp_hasDerivAt (0 : ℝ) hline_v
      exact ((l4Disk_complexMulCLM cw₀).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hb_d).congr_deriv (by simp [map_smul])
    have hvp0 : vp_r 0 = 0 := by simp [vp_r, p1bStep2_euc2BallDiffeo_zero]
    have hev_c : (fun r => p1bStep2V2_rodCoords w s_a s_b ρ (γ r)) =ᶠ[𝓝 0]
        fun r =>
          (sr r * (ur_r r).1 + vp_r r 0 * (f1_r r).1 + vp_r r 1 * (f2_r r).1,
           sr r * (ur_r r).2.1 + vp_r r 0 * (f1_r r).2.1 + vp_r r 1 * (f2_r r).2.1,
           sr r * (ur_r r).2.2 + vp_r r 0 * (f1_r r).2.2 + vp_r r 1 * (f2_r r).2.2) := by
      have hopen : IsOpen {r : ℝ | 0 < 1 + r * t} :=
        isOpen_lt continuous_const (continuous_const.add (continuous_id.mul continuous_const))
      filter_upwards [hopen.mem_nhds (by norm_num : (0 : ℝ) < 1 + 0 * t)] with r hr
      have hfst : (euc4ToEuc2Prod (γ r)).1 = (1 + r * t) • u₀ := by
        change (euc2ProdToEuc4CLE_A8.symm (z₀ + r • δ)).1 = _
        rw [map_add, map_smul, Prod.fst_add, Prod.smul_fst]
        have h1 : (euc2ProdToEuc4CLE_A8.symm z₀).1 = u₀ := by simp [z₀]
        rw [h1]
        change u₀ + r • δu = _
        rw [hδu_rad, smul_smul, add_smul, one_smul]
      have hsnd : (euc4ToEuc2Prod (γ r)).2 = r • δv := by
        change (euc2ProdToEuc4CLE_A8.symm (z₀ + r • δ)).2 = _
        rw [map_add, map_smul, Prod.snd_add, Prod.smul_snd]
        have h1 : (euc2ProdToEuc4CLE_A8.symm z₀).2 = 0 := by simp [z₀]
        rw [h1, zero_add]; rfl
      have hnorm : ‖(euc4ToEuc2Prod (γ r)).1‖ = (1 + r * t) * ‖u₀‖ := by
        rw [hfst, norm_smul, Real.norm_of_nonneg hr.le]
      have hrad_r : radialDirection (complexToEuc2CLE_A8.symm (euc4ToEuc2Prod (γ r)).1) = rad₀ := by
        apply Subtype.ext
        have hnz : complexToEuc2CLE_A8.symm ((1 + r * t) • u₀) ≠ 0 := by
          rw [map_smul]; exact smul_ne_zero hr.ne' hzu₀
        rw [hfst, radialDirection_val hnz, radialDirection_val hzu₀, map_smul, norm_smul,
          Real.norm_of_nonneg hr.le, mul_inv, smul_smul]
        congr 1
        rw [mul_assoc, mul_comm ‖complexToEuc2CLE_A8.symm u₀‖⁻¹, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
      simp only [p1bStep2V2_rodCoords, hnorm, hsnd, hrad_r, sr, ur_r, f1_r, f2_r, vp_r, h₀, cw₀]
    -- Compute derivative of the RHS at `r = 0` and equate to `(0, 0, 0)`:
    set ur' := deriv ur_r 0
    have hur_d : HasDerivAt ur_r ur' 0 := (hur_cd.differentiable (by simp) 0).hasDerivAt
    have hf1_d : DifferentiableAt ℝ f1_r 0 := hf1_cd.differentiable (by simp) 0
    have hf2_d : DifferentiableAt ℝ f2_r 0 := hf2_cd.differentiable (by simp) 0
    have hvp0_d : HasDerivAt (fun r => vp_r r 0) ((ρ • l4Disk_complexMulCLM cw₀ δv) 0) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hvp_d
    have hvp1_d : HasDerivAt (fun r => vp_r r 1) ((ρ • l4Disk_complexMulCLM cw₀ δv) 1) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hvp_d
    have hvp0_0 : vp_r 0 0 = 0 := by rw [hvp0]; rfl
    have hvp1_0 : vp_r 0 1 = 0 := by rw [hvp0]; rfl
    have hcomp_d : ∀ (pr : R3 →L[ℝ] ℝ),
        (-(t * ‖u₀‖)) * pr (ur_r 0) + sr 0 * pr ur' +
        (ρ • l4Disk_complexMulCLM cw₀ δv) 0 * pr (f1_r 0) +
        (ρ • l4Disk_complexMulCLM cw₀ δv) 1 * pr (f2_r 0) = 0 := by
      intro pr
      have hLHS : HasDerivAt (fun r => pr (p1bStep2V2_rodCoords w s_a s_b ρ (γ r))) 0 0 :=
        (pr.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcγ).congr_deriv pr.map_zero
      have hRHS : HasDerivAt (fun r => sr r * pr (ur_r r) + vp_r r 0 * pr (f1_r r) + vp_r r 1 * pr (f2_r r))
          ((-(t * ‖u₀‖)) * pr (ur_r 0) + sr 0 * pr ur' +
           (ρ • l4Disk_complexMulCLM cw₀ δv) 0 * pr (f1_r 0) +
           (ρ • l4Disk_complexMulCLM cw₀ δv) 1 * pr (f2_r 0)) 0 := by
        have h1 := hsr_d.mul (pr.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hur_d)
        have h2 := hvp0_d.mul (pr.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hf1_d.hasDerivAt)
        have h3 := hvp1_d.mul (pr.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hf2_d.hasDerivAt)
        exact ((h1.add h2).add h3).congr_deriv (by simp [hvp0_0, hvp1_0])
      have hevpr : (fun r => pr (p1bStep2V2_rodCoords w s_a s_b ρ (γ r))) =ᶠ[𝓝 0]
          fun r => sr r * pr (ur_r r) + vp_r r 0 * pr (f1_r r) + vp_r r 1 * pr (f2_r r) := by
        filter_upwards [hev_c] with r hr
        rw [hr]
        have hlin : ∀ (a b c : ℝ) (p q r' : R3),
            pr (a * p.1 + b * q.1 + c * r'.1, a * p.2.1 + b * q.2.1 + c * r'.2.1,
               a * p.2.2 + b * q.2.2 + c * r'.2.2) = a * pr p + b * pr q + c * pr r' := by
          intro a b c p q r'
          have hvec : (a * p.1 + b * q.1 + c * r'.1, a * p.2.1 + b * q.2.1 + c * r'.2.1,
              a * p.2.2 + b * q.2.2 + c * r'.2.2) = a • p + b • q + c • r' := by
            ext <;> rfl
          rw [hvec, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
        exact hlin _ _ _ _ _ _
      exact (hRHS.congr_of_eventuallyEq hevpr).unique hLHS
    have he1 := hcomp_d (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))
    have he2 := hcomp_d ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
    have he3 := hcomp_d ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
    simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd'] at he1 he2 he3
    -- Orthogonality of `ur'` with `ur_r 0` (since `sqNorm3 (ur_r r) = 1`):
    have hdot_ur' : p1bStep2_dot3 (ur_r 0) ur' = 0 := by
      have hsq1 : ∀ r, p1bStep2_sqNorm3 (ur_r r) = 1 := fun r =>
        p1bStep2_rodUnit_sqNorm hcs₀
          (p1bStep2_rodLambda_bounds s_a s_b (sr r)).1 (p1bStep2_rodLambda_bounds s_a s_b (sr r)).2
      have hd1 := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hur_d
      have hd2 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hur_d
      have hd3 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hur_d
      have hdsq : HasDerivAt (fun r => p1bStep2_sqNorm3 (ur_r r))
          (2 * p1bStep2_dot3 (ur_r 0) ur') 0 := by
        have h1 := ((hd1.pow 2).add (hd2.pow 2)).add (hd3.pow 2)
        refine h1.congr_deriv ?_; simp [p1bStep2_dot3]; ring
      have h0 : 2 * p1bStep2_dot3 (ur_r 0) ur' = 0 :=
        hdsq.unique ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq (Filter.Eventually.of_forall hsq1))
      linarith
    have hbl0 := p1bStep2_rodLambda_bounds s_a s_b (sr 0)
    have hur_n0 := p1bStep2_rodUnit_sqNorm hcs₀ hbl0.1 hbl0.2
    obtain ⟨hd1, hd2, hd12, hn1, hn2, _⟩ := p1bStep2_rodFrame_orthonormal hur_n0 (hur_a 0)
    -- Dot `(he1, he2, he3)` with `ur_r 0`: kills `ur'`, `f1_r 0`, `f2_r 0` and gives `-(t * ‖u₀‖) = 0`!
    have ht_zero : t = 0 := by
      have hdot : -(t * ‖u₀‖) = 0 := by
        simp only [p1bStep2_dot3, p1bStep2_sqNorm3] at hur_n0 hdot_ur' hd1 hd2
        linear_combination (ur_r 0).1 * he1 + (ur_r 0).2.1 * he2 + (ur_r 0).2.2 * he3 +
          (t * ‖u₀‖) * hur_n0 - sr 0 * hdot_ur' -
          (ρ • l4Disk_complexMulCLM cw₀ δv) 0 * hd1 -
          (ρ • l4Disk_complexMulCLM cw₀ δv) 1 * hd2
      have htn0 : t * ‖u₀‖ = 0 := by linarith
      exact (mul_eq_zero.mp htn0).resolve_right (norm_ne_zero_iff.mpr hu₀)
    have hδu0 : δu = 0 := by rw [hδu_rad, ht_zero, zero_smul]
    -- Step 3: Since `t = 0`, `sr` and `ur_r` are constant, so `ur' = 0`; dot with `f1_r 0`, `f2_r 0`!
    have hur'_zero : ur' = 0 := by
      have hconst : ur_r = fun _ => ur_r 0 := by
        funext r; simp [ur_r, sr, ht_zero]
      change deriv ur_r 0 = 0
      rw [hconst, deriv_const]
    have hvp0_eq0 : (ρ • l4Disk_complexMulCLM cw₀ δv) 0 = 0 := by
      simp only [p1bStep2_dot3, p1bStep2_sqNorm3] at hd1 hd12 hn1
      simp only [ht_zero, hur'_zero, zero_mul, neg_zero, Prod.fst_zero, Prod.snd_zero, mul_zero,
        add_zero, zero_add] at he1 he2 he3
      linear_combination (f1_r 0).1 * he1 + (f1_r 0).2.1 * he2 + (f1_r 0).2.2 * he3 -
        (ρ • l4Disk_complexMulCLM cw₀ δv) 0 * hn1 -
        (ρ • l4Disk_complexMulCLM cw₀ δv) 1 * hd12
    have hvp1_eq0 : (ρ • l4Disk_complexMulCLM cw₀ δv) 1 = 0 := by
      simp only [p1bStep2_dot3, p1bStep2_sqNorm3] at hd2 hd12 hn2
      simp only [ht_zero, hur'_zero, zero_mul, neg_zero, Prod.fst_zero, Prod.snd_zero, mul_zero,
        add_zero, zero_add] at he1 he2 he3
      linear_combination (f2_r 0).1 * he1 + (f2_r 0).2.1 * he2 + (f2_r 0).2.2 * he3 -
        (ρ • l4Disk_complexMulCLM cw₀ δv) 0 * hd12 -
        (ρ • l4Disk_complexMulCLM cw₀ δv) 1 * hn2
    have hvp_eq0 : ρ • l4Disk_complexMulCLM cw₀ δv = 0 := by
      ext i; fin_cases i <;> assumption
    have hδv0 : δv = 0 := by
      have h1 : l4Disk_complexMulCLM cw₀ δv = 0 := (smul_eq_zero.mp hvp_eq0).resolve_left hρ.ne'
      have h2 : cw₀ * complexToEuc2CLE_A8.symm δv = 0 := by
        simpa [l4Disk_complexMulCLM_apply] using congrArg complexToEuc2CLE_A8.symm h1
      have h3 : complexToEuc2CLE_A8.symm δv = 0 :=
        (mul_eq_zero.mp h2).resolve_left (unitSphere.ne (OAIBridge.circlePow w rad₀))
      exact complexToEuc2CLE_A8.symm.map_eq_zero_iff.mp h3
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod δ]
    change euc2ProdToEuc4 (δu, δv) = 0
    rw [hδu0, hδv0]; exact map_zero euc2ProdToEuc4CLE_A8
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- Smoothness (`ContMDiffOn ∞`) + bijective `fderiv` along `v = 0` for `p1bStep2V2_rodSurfaceMap`. -/
theorem p1bStep2V2_rodSurfaceMap_smooth_and_reg
    (S : FramedSurface) {W_amb : Set complexTwoSpace} {Φ_emb : complexTwoSpace → M}
    (hW_open : IsOpen W_amb)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_emb W_amb)
    (hΦ_reg : ∀ y ∈ W_amb, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_emb y) ∘ Φ_emb) y))
    {O : Set (S.sites.ambientSurface × ℂ)} (hO_open : IsOpen O)
    (hO_diffeo : DiffeoOn S.chart O) (hO_W : S.chart '' O ⊆ W_amb)
    {p : ScaledDisk} (hp : p ∈ S.sites.sites)
    (w : ℤ) {s_a s_b ρ r_lo r_hi : ℝ} (hρ : 0 < ρ) (hrlo : 0 < r_lo) (hr_lt : r_lo < r_hi)
    (hsmall : max |1 - r_lo| |1 - r_hi| + ρ ≤ 1 / 4)
    (hInO : ∀ z : Euc4, r_lo < ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ < r_hi →
      p1bStep2V2_rodBundleMap S.sites p w s_a s_b ρ z ∈ O) :
    ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (p1bStep2V2_rodSurfaceMap S Φ_emb p w s_a s_b ρ)
      {z : Euc4 | r_lo < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < r_hi} ∧
    (∀ u : Euc2, r_lo < ‖u‖ → ‖u‖ < r_hi →
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 (p1bStep2V2_rodSurfaceMap S Φ_emb p w s_a s_b ρ (euc2ProdToEuc4 (u, 0))) ∘
          p1bStep2V2_rodSurfaceMap S Φ_emb p w s_a s_b ρ) (euc2ProdToEuc4 (u, 0)))) := by
  let Ann4 : Set Euc4 := {z : Euc4 | r_lo < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < r_hi}
  have hAbs_le : ∀ {u : Euc2}, r_lo < ‖u‖ → ‖u‖ < r_hi → |1 - ‖u‖| ≤ max |1 - r_lo| |1 - r_hi| := by
    intro u h1 h2
    rw [abs_le]; constructor
    · linarith [neg_abs_le (1 - r_hi), le_max_right |1 - r_lo| |1 - r_hi|]
    · linarith [le_abs_self (1 - r_lo), le_max_left |1 - r_lo| |1 - r_hi|]
  have hloc_fact : ∀ z₀ ∈ Ann4, ∃ a₀ : ℝ,
      let τ : Euc4 → ℝ := fun z => argumentLift a₀ (radialDirection (complexToEuc2CLE_A8.symm (euc4ToEuc2Prod z).1))
      let L : Euc4 → Euc4 := fun z =>
        let c := p1bStep2V2_rodCoords w s_a s_b ρ z
        euc2ProdToEuc4 (mkEuc2 c.1 (τ z), mkEuc2 c.2.1 c.2.2)
      radialDirection (complexToEuc2CLE_A8.symm (euc4ToEuc2Prod z₀).1) ≠ circleParam a₀ ∧
      ContDiffAt ℝ ∞ L z₀ ∧
      (∀ z, p1bStep2V2_rodSurfaceMap S Φ_emb p w s_a s_b ρ z = p1bStep2_torusChartMap S Φ_emb p (L z)) ∧
      ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (p1bStep2_torusChartMap S Φ_emb p) (L z₀) ∧
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 (p1bStep2_torusChartMap S Φ_emb p (L z₀)) ∘
          p1bStep2_torusChartMap S Φ_emb p) (L z₀)) := by
    intro z₀ hz₀
    have hu0 : (euc4ToEuc2Prod z₀).1 ≠ 0 := norm_pos_iff.mp (hrlo.trans hz₀.1)
    set s₀ := radialDirection (complexToEuc2CLE_A8.symm (euc4ToEuc2Prod z₀).1)
    have ⟨a₀, ha₀⟩ : ∃ a₀ : ℝ, s₀ ≠ circleParam a₀ := by
      by_cases h0 : s₀ = circleParam 0
      · refine ⟨-(1 / 2 : ℝ), ?_⟩; rw [h0]; intro he
        have := (circleParam_eq_of_close (show |(0 : ℝ) - (-(1 / 2 : ℝ))| < 1 by norm_num)).mp he
        norm_num at this
      · exact ⟨0, h0⟩
    refine ⟨a₀, ?_⟩
    intro τ L
    have hτ_cd : ContDiffAt ℝ ∞ τ z₀ :=
      (((SmoothAt.of_contDiff (contDiff_fst.comp contDiff_euc4ToEuc2Prod)).thenComp
        (p1bStep2_radialDirection_smoothAt_euc hu0)).thenComp (smoothAt_argumentLift ha₀)).contDiffAt
    have hc_cd : ContDiffAt ℝ ∞ (p1bStep2V2_rodCoords w s_a s_b ρ) z₀ :=
      (p1bStep2V2_rodCoords_contDiffOn w s_a s_b ρ).contDiffAt
        ((isOpen_ne.preimage (continuous_fst.comp continuous_euc4ToEuc2Prod)).mem_nhds hu0)
    have hmk_cd : ∀ {f g : Euc4 → ℝ}, ContDiffAt ℝ ∞ f z₀ → ContDiffAt ℝ ∞ g z₀ →
        ContDiffAt ℝ ∞ (fun z => mkEuc2 (f z) (g z)) z₀ := fun hf hg =>
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp z₀
        (contDiffAt_pi.mpr fun i => by fin_cases i <;> assumption)
    have hL_cd : ContDiffAt ℝ ∞ L z₀ :=
      contDiff_euc2ProdToEuc4.contDiffAt.comp z₀
        ((hmk_cd (contDiff_fst.contDiffAt.comp z₀ hc_cd) hτ_cd).prodMk
          (hmk_cd ((contDiff_fst.comp contDiff_snd).contDiffAt.comp z₀ hc_cd)
            ((contDiff_snd.comp contDiff_snd).contDiffAt.comp z₀ hc_cd)))
    have hEq_all : ∀ z, p1bStep2V2_rodSurfaceMap S Φ_emb p w s_a s_b ρ z =
        p1bStep2_torusChartMap S Φ_emb p (L z) := fun z => by
      simp only [p1bStep2V2_rodSurfaceMap, p1bStep2V2_rodBundleMap, p1bStep2_torusChartMap, L, τ,
        euc4ToEuc2Prod_euc2ProdToEuc4, torusParam, c2e_symm_apply, mkEuc2,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        toComplex_re, toComplex_im, circleParam_argumentLift]
    have hc1_lt : |(p1bStep2V2_rodCoords w s_a s_b ρ z₀).1| < 1 / 4 :=
      (p1bStep2V2_rodCoords_bounds w s_a s_b hρ z₀).1.trans_le
        (by linarith [hAbs_le hz₀.1 hz₀.2])
    have htor_eq : torusParam (complexToEuc2CLE_A8.symm (euc4ToEuc2Prod (L z₀)).1) =
        (circleParam (p1bStep2V2_rodCoords w s_a s_b ρ z₀).1, s₀) := by
      simp [L, τ, torusParam, c2e_symm_apply, mkEuc2, circleParam_argumentLift, s₀]
    have htor_src : torusParam (complexToEuc2CLE_A8.symm (euc4ToEuc2Prod (L z₀)).1) ∈ torusChartSource := by
      rw [htor_eq]; exact puncturedTorus_subset_chart (p1bStep2V2_torus_mem_puncturedTorus_of_abs_lt hc1_lt _)
    have hmemO : (S.sites.torusInclusion p (torusParam (complexToEuc2CLE_A8.symm (euc4ToEuc2Prod (L z₀)).1)),
        complexToEuc2CLE_A8.symm (euc4ToEuc2Prod (L z₀)).2) ∈ O := by
      have h1 := hInO z₀ hz₀.1 hz₀.2
      rwa [htor_eq]
    obtain ⟨htcd, htbij⟩ := p1bStep2V2_torusChartMap_contMDiffAt_and_bij S hW_open hΦ_cd hΦ_reg
      hO_open hO_diffeo hO_W hp htor_src hmemO
    exact ⟨ha₀, hL_cd, hEq_all, htcd, htbij⟩
  refine ⟨fun z₀ hz₀ => ?_, fun u₀ hu₁ hu₂ => ?_⟩
  · obtain ⟨a₀, _, hL_cd, hEq_all, htcd, _⟩ := hloc_fact z₀ hz₀
    rw [show p1bStep2V2_rodSurfaceMap S Φ_emb p w s_a s_b ρ =
      p1bStep2_torusChartMap S Φ_emb p ∘ _ from funext hEq_all]
    exact (htcd.comp z₀ hL_cd.contMDiffAt).contMDiffWithinAt
  · set z₀ := euc2ProdToEuc4 (u₀, 0)
    have hz₀ : z₀ ∈ Ann4 := ⟨by simpa [z₀] using hu₁, by simpa [z₀] using hu₂⟩
    obtain ⟨a₀, ha₀, hL_cd, hEq_all, htcd, htbij⟩ := hloc_fact z₀ hz₀
    have ha₀' : radialDirection (complexToEuc2CLE_A8.symm u₀) ≠ circleParam a₀ := by
      simpa [z₀] using ha₀
    set τ : Euc4 → ℝ := fun z => argumentLift a₀ (radialDirection (complexToEuc2CLE_A8.symm (euc4ToEuc2Prod z).1))
    set L : Euc4 → Euc4 := fun z =>
      let c := p1bStep2V2_rodCoords w s_a s_b ρ z
      euc2ProdToEuc4 (mkEuc2 c.1 (τ z), mkEuc2 c.2.1 c.2.2)
    have hdt : DifferentiableAt ℝ (chartAt Euc4 (p1bStep2_torusChartMap S Φ_emb p (L z₀)) ∘
        p1bStep2_torusChartMap S Φ_emb p) (L z₀) :=
      (contMDiffAt_iff_contDiffAt.mp
        ((contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds
          (mem_chart_source Euc4 _))).comp _ htcd)).differentiableAt (by simp)
    have hdL : DifferentiableAt ℝ L z₀ := hL_cd.differentiableAt (by simp)
    have hcomp_eq : chartAt Euc4 (p1bStep2V2_rodSurfaceMap S Φ_emb p w s_a s_b ρ z₀) ∘
        p1bStep2V2_rodSurfaceMap S Φ_emb p w s_a s_b ρ =
        (chartAt Euc4 (p1bStep2_torusChartMap S Φ_emb p (L z₀)) ∘
          p1bStep2_torusChartMap S Φ_emb p) ∘ L := by
      rw [hEq_all z₀]; funext z; exact congrArg _ (hEq_all z)
    rw [hcomp_eq, (hdt.hasFDerivAt.comp z₀ hdL.hasFDerivAt).fderiv]
    exact htbij.comp (p1bStep2V2_rodLift_bij_fderiv w s_a s_b hρ (norm_pos_iff.mp (hrlo.trans hu₁)) ha₀')

end SmoothAndRegV2

/-! ## Section 3 — Exact `normalBlock4D_A8` at `‖u‖ = 1` & Null-Winding Angle Lift `θ` -/

section NormalBlockV2

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Exact normal block at `‖u₀‖ = 1`: for `C_ext` agreeing near `(u₀, 0)` with
`z ↦ rodSurfaceMap (u, ρ_th • v)` and `(U_col, V_col, Φ_inv)` an open diffeo for `Ψ_tw`
matching `Φ_emb ∘ S.chart ∘ swarmNormalGauge h hh ∘ outletChart p .second 1` near `S¹ × {0}`,
we have `normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ C_ext) (u₀, 0)) = (ρ_th * ρ) • R(rodNullPhase w u₀)`! -/
theorem p1bStep2V2_rodSurfaceMap_normalBlock_at_unit
    (S : FramedSurface) {W_amb : Set complexTwoSpace} {Φ_emb : complexTwoSpace → M}
    (hW_open : IsOpen W_amb)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_emb W_amb)
    (hΦ_reg : ∀ y ∈ W_amb, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_emb y) ∘ Φ_emb) y))
    {O : Set (S.sites.ambientSurface × ℂ)} (hO_open : IsOpen O)
    (hO_diffeo : DiffeoOn S.chart O) (hO_W : S.chart '' O ⊆ W_amb)
    {p : ScaledDisk} (hp : p ∈ S.sites.sites)
    (h : S.sites.ambientSurface → unitCircle) (h_sm : ∀ x, SmoothAt h x) (hh : Continuous h)
    (w : ℤ) (hgen : h ∘ S.sites.generatingCircle p .second = l4BodyPush_localizedCirclePow w)
    {s_a s_b ρ ρ_th : ℝ} (hsa_pos : 0 < s_a) (hab : s_a < s_b) (hρ : 0 < ρ) (hρth : 0 < ρ_th)
    {Ψ_tw : Euc4 → M} {U_col : Set Euc4} {V_col : Set M} {Φ_inv : M → Euc4}
    (hUcol_o : IsOpen U_col) (hVcol_o : IsOpen V_col)
    {d_c R_c ε_c : ℝ} (hd_c : 0 < d_c) (hd_c1 : d_c < 1) (hR_c1 : 1 < R_c) (hε_c : 0 < ε_c)
    (hAnn_U : {q : Euc4 | d_c < ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).1‖ < R_c ∧
      ‖(euc4ToEuc2Prod q).2‖ < ε_c} ⊆ U_col)
    (hΨ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ_tw U_col)
    (hΨ_bij : ∀ q ∈ U_col, Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ_tw q) ∘ Ψ_tw) q))
    (hΨ_maps : MapsTo Ψ_tw U_col V_col)
    (hΦinv_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_inv V_col)
    (hΦ_left : ∀ q ∈ U_col, Φ_inv (Ψ_tw q) = q)
    (hΦ_right : ∀ y ∈ V_col, Ψ_tw (Φ_inv y) = y)
    (hGerm_tw : Ψ_tw =ᶠ[𝓝ˢ (euc2ProdToEuc4 '' (Metric.sphere (0 : Euc2) 1 ×ˢ {(0 : Euc2)}))]
      (Φ_emb ∘ S.chart ∘ swarmNormalGauge h hh ∘ S.sites.outletChart p .second 1 ∘
        complexTwoToEuc4CLE_A8.symm))
    {C_ext : Euc4 → M} (hC_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ C_ext)
    (hC_eq_near : ∀ u₀ : Euc2, ‖u₀‖ = 1 →
      C_ext =ᶠ[𝓝 (euc2ProdToEuc4 (u₀, 0))]
        fun z => p1bStep2V2_rodSurfaceMap S Φ_emb p w s_a s_b ρ
          (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, ρ_th • (euc4ToEuc2Prod z).2)))
    (hZero_O : ∀ θ : unitCircle, (S.sites.torusInclusion p (circleParam 0, θ), (0 : ℂ)) ∈ O)
    {u₀ : Euc2} (hu₀ : ‖u₀‖ = 1) :
    normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ C_ext) (euc2ProdToEuc4 (u₀, 0))) =
      (ρ_th * ρ) • l4Disk_complexMulCLM
        (Complex.exp (((p1bStep2_rodNullPhase w u₀ : ℝ) : ℂ) * Complex.I)) := by
  set z₀ := euc2ProdToEuc4 (u₀, 0)
  have hu₀_ne : u₀ ≠ 0 := by intro h0; rw [h0, norm_zero] at hu₀; norm_num at hu₀
  have hz₀_sph : z₀ ∈ euc2ProdToEuc4 '' (Metric.sphere (0 : Euc2) 1 ×ˢ {(0 : Euc2)}) :=
    ⟨(u₀, 0), ⟨mem_sphere_zero_iff_norm.mpr hu₀, rfl⟩, rfl⟩
  have hz₀_U : z₀ ∈ U_col := hAnn_U ⟨by simpa [z₀, hu₀] using hd_c1, by simpa [z₀, hu₀] using hR_c1,
    by simpa [z₀] using hε_c⟩
  have hC_z₀ : C_ext z₀ = Ψ_tw z₀ := by
    have h1 := (hC_eq_near u₀ hu₀).self_of_nhds
    have h2 := (hGerm_tw.filter_mono (nhds_le_nhdsSet hz₀_sph)).self_of_nhds
    rw [h1, h2]
    simp only [p1bStep2V2_rodSurfaceMap, Function.comp_apply, euc4ToEuc2Prod_euc2ProdToEuc4,
      smul_zero, complexTwoToEuc4CLE_A8_symm_prod, map_zero, z₀]
    rw [p1bStep2V2_rodBundleMap_core_eq_twisted_of_ge S.sites p w hab h hh hgen u₀ (by linarith)]
  have hH_at : DifferentiableAt ℝ (Φ_inv ∘ C_ext) z₀ :=
    (contMDiffAt_iff_contDiffAt.mp
      ((hΦinv_cd.contMDiffAt (hVcol_o.mem_nhds (hC_z₀.symm ▸ hΨ_maps hz₀_U))).comp z₀
        hC_cd.contMDiffAt)).differentiableAt (by simp)
  have hH_z₀ : (Φ_inv ∘ C_ext) z₀ = z₀ := by
    change Φ_inv (C_ext z₀) = z₀; rw [hC_z₀, hΦ_left z₀ hz₀_U]
  -- Pick chart angle `a₀` avoiding `rad₀`:
  set rad₀ := radialDirection (complexToEuc2CLE_A8.symm u₀)
  have ⟨a₀, ha₀⟩ : ∃ a₀ : ℝ, rad₀ ≠ circleParam a₀ := by
    by_cases h0 : rad₀ = circleParam 0
    · refine ⟨-(1 / 2 : ℝ), ?_⟩; rw [h0]; intro he
      have := (circleParam_eq_of_close (show |(0 : ℝ) - (-(1 / 2 : ℝ))| < 1 by norm_num)).mp he
      norm_num at this
    · exact ⟨0, h0⟩
  -- Local chart `Ψ_tw = p1bStep2_torusChartMap S Φ_emb p ∘ L_tw` near `z₀`:
  let τ_u : Euc2 → ℝ := fun u => argumentLift a₀ (radialDirection (complexToEuc2CLE_A8.symm u))
  let L_tw : Euc4 → Euc4 := fun q =>
    let u := (euc4ToEuc2Prod q).1
    let w_v := (euc4ToEuc2Prod q).2
    let hval := (h (S.sites.torusInclusion p (circleParam (w_v 0),
        radialDirection (complexToEuc2CLE_A8.symm u)))).val
    let xi := hval * toComplex (-(1 - ‖u‖)) (w_v 1)
    euc2ProdToEuc4 (mkEuc2 (w_v 0) (τ_u u), mkEuc2 xi.re xi.im)
  let L_rod : Euc4 → Euc4 := fun q =>
    let c := p1bStep2V2_rodCoords w s_a s_b ρ
      (euc2ProdToEuc4 ((euc4ToEuc2Prod q).1, ρ_th • (euc4ToEuc2Prod q).2))
    euc2ProdToEuc4 (mkEuc2 c.1 (τ_u (euc4ToEuc2Prod q).1), mkEuc2 c.2.1 c.2.2)
  have hLtw_z₀ : L_tw z₀ = euc2ProdToEuc4 (mkEuc2 0 (τ_u u₀), 0) := by
    dsimp only [L_tw, z₀]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, hu₀]
    ext i; fin_cases i <;> simp [euc2ProdToEuc4, mkEuc2, toComplex]
  have hPsi_eq_tor : Ψ_tw =ᶠ[𝓝 z₀] (p1bStep2_torusChartMap S Φ_emb p ∘ L_tw) := by
    filter_upwards [hGerm_tw.filter_mono (nhds_le_nhdsSet hz₀_sph)] with q hq
    rw [hq]
    simp only [Function.comp_apply, p1bStep2_torusChartMap, L_tw, τ_u,
      euc4ToEuc2Prod_euc2ProdToEuc4, complexTwoToEuc4CLE_A8_symm_apply]
    rw [l4BodyPush_swarmNormalGauge_rotates_collarRadial]
    congr 2
    · apply Prod.ext
      · simp only [torusParam, c2e_symm_apply, mkEuc2,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          toComplex_re, toComplex_im, circleParam_argumentLift]
      · rw [complexToEuc2CLE_A8_symm_norm]
        simp only [c2e_symm_apply, mkEuc2,
          Matrix.cons_val_zero, Matrix.cons_val_one,
          toComplex_re, toComplex_im]
        apply Complex.ext <;> simp [toComplex]
  have hC_eq_tor : C_ext =ᶠ[𝓝 z₀] (p1bStep2_torusChartMap S Φ_emb p ∘ L_rod) := by
    filter_upwards [hC_eq_near u₀ hu₀] with q hq
    rw [hq]
    simp only [Function.comp_apply, p1bStep2V2_rodSurfaceMap, p1bStep2V2_rodBundleMap,
      p1bStep2_torusChartMap, L_rod, τ_u, euc4ToEuc2Prod_euc2ProdToEuc4, torusParam,
      c2e_symm_apply, mkEuc2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, toComplex_re, toComplex_im, circleParam_argumentLift]
  -- Check `p1bStep2_torusChartMap S Φ_emb p` is smooth + regular at `L_tw z₀`:
  have htor_eq : torusParam (complexToEuc2CLE_A8.symm (euc4ToEuc2Prod (L_tw z₀)).1) =
      (circleParam 0, rad₀) := by
    rw [hLtw_z₀]; simp [torusParam, τ_u, c2e_symm_apply, mkEuc2, circleParam_argumentLift, rad₀]
  have htor_src : torusParam (complexToEuc2CLE_A8.symm (euc4ToEuc2Prod (L_tw z₀)).1) ∈ torusChartSource := by
    rw [htor_eq]
    exact puncturedTorus_subset_chart (p1bStep2V2_torus_mem_puncturedTorus_of_abs_lt (by norm_num) rad₀)
  have hmemO : (S.sites.torusInclusion p (torusParam (complexToEuc2CLE_A8.symm (euc4ToEuc2Prod (L_tw z₀)).1)),
      complexToEuc2CLE_A8.symm (euc4ToEuc2Prod (L_tw z₀)).2) ∈ O := by
    rw [htor_eq, hLtw_z₀, euc4ToEuc2Prod_euc2ProdToEuc4, map_zero]
    exact hZero_O rad₀
  obtain ⟨htcd, htbij⟩ := p1bStep2V2_torusChartMap_contMDiffAt_and_bij S hW_open hΦ_cd hΦ_reg
    hO_open hO_diffeo hO_W hp htor_src hmemO
  -- Compute `D L_tw` and `D L_rod` at `z₀` in any vertical direction `(0, v)`:
  set e0 := chartAt Euc4 (Ψ_tw z₀)
  have he0_eq : e0 = chartAt Euc4 (p1bStep2_torusChartMap S Φ_emb p (L_tw z₀)) :=
    congrArg (chartAt Euc4) hPsi_eq_tor.self_of_nhds
  have hΨ_cd_e0 : DifferentiableAt ℝ (e0 ∘ Ψ_tw) z₀ :=
    (contMDiffAt_iff_contDiffAt.mp
      ((contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds
        (mem_chart_source Euc4 _))).comp z₀ (hΨ_cd.contMDiffAt (hUcol_o.mem_nhds hz₀_U)))).differentiableAt (by simp)
  have htor_cd_e0 : DifferentiableAt ℝ (e0 ∘ p1bStep2_torusChartMap S Φ_emb p) (L_tw z₀) := by
    rw [he0_eq]
    exact (contMDiffAt_iff_contDiffAt.mp
      ((contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds
        (mem_chart_source Euc4 _))).comp _ htcd)).differentiableAt (by simp)
  -- `L_tw` is differentiable at `z₀` (actually smooth in a neighborhood):
  have hLtw_diff : DifferentiableAt ℝ L_tw z₀ := by
    have hτ_cd : ContDiffAt ℝ ∞ (fun q : Euc4 => τ_u (euc4ToEuc2Prod q).1) z₀ :=
      (((SmoothAt.of_contDiff (contDiff_fst.comp contDiff_euc4ToEuc2Prod)).thenComp
        (p1bStep2_radialDirection_smoothAt_euc (by simpa [z₀] using hu₀_ne))).thenComp
        (smoothAt_argumentLift (by simpa [z₀] using ha₀))).contDiffAt
    have hw0_cd : ContDiffAt ℝ ∞ (fun q : Euc4 => (euc4ToEuc2Prod q).2 0) z₀ :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp
        ((ContinuousLinearMap.snd ℝ Euc2 Euc2).comp euc2ProdToEuc4CLE_A8.symm.toContinuousLinearMap)).contDiff.contDiffAt
    have hw1_cd : ContDiffAt ℝ ∞ (fun q : Euc4 => (euc4ToEuc2Prod q).2 1) z₀ :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp
        ((ContinuousLinearMap.snd ℝ Euc2 Euc2).comp euc2ProdToEuc4CLE_A8.symm.toContinuousLinearMap)).contDiff.contDiffAt
    have hn_cd : ContDiffAt ℝ ∞ (fun q : Euc4 => -(1 - ‖(euc4ToEuc2Prod q).1‖)) z₀ :=
      (contDiffAt_const.sub ((contDiffAt_id.norm ℝ (by simpa [z₀] using hu₀_ne)).comp z₀
        (contDiff_fst.comp contDiff_euc4ToEuc2Prod).contDiffAt)).neg
    have htor_sm : SmoothAt (fun q : Euc4 =>
        S.sites.torusInclusion p (circleParam ((euc4ToEuc2Prod q).2 0),
          radialDirection (complexToEuc2CLE_A8.symm (euc4ToEuc2Prod q).1))) z₀ := by
      have hU_arg : IsOpen {q : Euc4 | (euc4ToEuc2Prod q).1 ≠ 0 ∧
          radialDirection (complexToEuc2CLE_A8.symm (euc4ToEuc2Prod q).1) ≠ circleParam a₀} := by
        have h1 : IsOpen {q : Euc4 | (euc4ToEuc2Prod q).1 ≠ 0} :=
          isOpen_ne.preimage (continuous_fst.comp continuous_euc4ToEuc2Prod)
        refine isOpen_iff_mem_nhds.mpr fun q hq => ?_
        have hrad_c : ContinuousAt (fun x : Euc4 =>
            radialDirection (complexToEuc2CLE_A8.symm (euc4ToEuc2Prod x).1)) q :=
          ((SmoothAt.of_contDiff (contDiff_fst.comp contDiff_euc4ToEuc2Prod)).thenComp
            (p1bStep2_radialDirection_smoothAt_euc hq.1)).continuousAt
        exact Filter.inter_mem (h1.mem_nhds hq.1) (hrad_c.preimage_mem_nhds (isOpen_ne.mem_nhds hq.2))
      have harg_cd : ContDiffOn ℝ ∞ (fun q : Euc4 =>
          toComplex ((euc4ToEuc2Prod q).2 0) (τ_u (euc4ToEuc2Prod q).1))
          {q : Euc4 | (euc4ToEuc2Prod q).1 ≠ 0 ∧
            radialDirection (complexToEuc2CLE_A8.symm (euc4ToEuc2Prod q).1) ≠ circleParam a₀} := by
        intro q hq
        have hτq : ContDiffAt ℝ ∞ (fun x : Euc4 => τ_u (euc4ToEuc2Prod x).1) q :=
          (((SmoothAt.of_contDiff (contDiff_fst.comp contDiff_euc4ToEuc2Prod)).thenComp
            (p1bStep2_radialDirection_smoothAt_euc hq.1)).thenComp
            (smoothAt_argumentLift hq.2)).contDiffAt
        have hw0q : ContDiffAt ℝ ∞ (fun x : Euc4 => (euc4ToEuc2Prod x).2 0) q :=
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp
            ((ContinuousLinearMap.snd ℝ Euc2 Euc2).comp euc2ProdToEuc4CLE_A8.symm.toContinuousLinearMap)).contDiff.contDiffAt
        exact ((Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp q (hw0q.prodMk hτq)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun x => p1bStep2V2_toComplex_eq _ _)).contDiffWithinAt
      have harg_sm : SmoothAt (fun q : Euc4 =>
          toComplex ((euc4ToEuc2Prod q).2 0) (τ_u (euc4ToEuc2Prod q).1)) z₀ :=
        SmoothAt.of_contDiffOn harg_cd (hU_arg.mem_nhds ⟨by simpa [z₀] using hu₀_ne, by simpa [z₀] using ha₀⟩)
      have hsrc0 : torusParam (toComplex ((euc4ToEuc2Prod z₀).2 0) (τ_u (euc4ToEuc2Prod z₀).1)) ∈ torusChartSource := by
        simpa [z₀, torusParam, τ_u, circleParam_argumentLift, rad₀] using
          puncturedTorus_subset_chart (p1bStep2V2_torus_mem_puncturedTorus_of_abs_lt (a := 0) (by norm_num) rad₀)
      have hcomp := (harg_sm.thenComp (localDiffeoAt_torusParam _).smoothAt).thenComp
        ((S.sites.diffeoOn_torusInclusion hp).localDiffeoAt _ hsrc0).smoothAt
      refine hcomp.congrOfEqOnNhd (Filter.Eventually.of_forall fun q => ?_)
      simp [torusParam, τ_u, circleParam_argumentLift, toComplex]
    have hh_cd : ContDiffAt ℝ ∞ (fun q : Euc4 =>
        (h (S.sites.torusInclusion p (circleParam ((euc4ToEuc2Prod q).2 0),
          radialDirection (complexToEuc2CLE_A8.symm (euc4ToEuc2Prod q).1)))).val) z₀ :=
      (htor_sm.thenComp (h_sm _)).contDiffAt
    have hxi_cd : ContDiffAt ℝ ∞ (fun q : Euc4 =>
        (h (S.sites.torusInclusion p (circleParam ((euc4ToEuc2Prod q).2 0),
          radialDirection (complexToEuc2CLE_A8.symm (euc4ToEuc2Prod q).1)))).val *
        toComplex (-(1 - ‖(euc4ToEuc2Prod q).1‖)) ((euc4ToEuc2Prod q).2 1)) z₀ := by
      have htc_cd : ContDiffAt ℝ ∞ (fun q : Euc4 =>
          toComplex (-(1 - ‖(euc4ToEuc2Prod q).1‖)) ((euc4ToEuc2Prod q).2 1)) z₀ :=
        (Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp z₀ (hn_cd.prodMk hw1_cd)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun q => p1bStep2V2_toComplex_eq _ _)
      exact hh_cd.mul htc_cd
    have hmk_cd : ∀ {f g : Euc4 → ℝ}, ContDiffAt ℝ ∞ f z₀ → ContDiffAt ℝ ∞ g z₀ →
        ContDiffAt ℝ ∞ (fun z => mkEuc2 (f z) (g z)) z₀ := fun hf hg =>
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp z₀
        (contDiffAt_pi.mpr fun i => by fin_cases i <;> assumption)
    exact (contDiff_euc2ProdToEuc4.contDiffAt.comp z₀
      ((hmk_cd hw0_cd hτ_cd).prodMk
        (hmk_cd (Complex.reCLM.contDiff.contDiffAt.comp z₀ hxi_cd)
          (Complex.imCLM.contDiff.contDiffAt.comp z₀ hxi_cd)))).differentiableAt (by simp)
  -- `L_rod` is differentiable at `z₀`:
  have hLrod_diff : DifferentiableAt ℝ L_rod z₀ := by
    have hS_cd : ContDiff ℝ ∞ (fun q : Euc4 =>
        euc2ProdToEuc4 ((euc4ToEuc2Prod q).1, ρ_th • (euc4ToEuc2Prod q).2)) :=
      contDiff_euc2ProdToEuc4.comp ((contDiff_fst.comp contDiff_euc4ToEuc2Prod).prodMk
        ((contDiff_snd.comp contDiff_euc4ToEuc2Prod).const_smul ρ_th))
    have hc_cd : ContDiffAt ℝ ∞ (fun q => p1bStep2V2_rodCoords w s_a s_b ρ
        (euc2ProdToEuc4 ((euc4ToEuc2Prod q).1, ρ_th • (euc4ToEuc2Prod q).2))) z₀ :=
      ((p1bStep2V2_rodCoords_contDiffOn w s_a s_b ρ).contDiffAt
        ((isOpen_ne.preimage (continuous_fst.comp continuous_euc4ToEuc2Prod)).mem_nhds
          (by simpa [z₀] using hu₀_ne))).comp z₀ hS_cd.contDiffAt
    have hτ_cd : ContDiffAt ℝ ∞ (fun q : Euc4 => τ_u (euc4ToEuc2Prod q).1) z₀ :=
      (((SmoothAt.of_contDiff (contDiff_fst.comp contDiff_euc4ToEuc2Prod)).thenComp
        (p1bStep2_radialDirection_smoothAt_euc (by simpa [z₀] using hu₀_ne))).thenComp
        (smoothAt_argumentLift (by simpa [z₀] using ha₀))).contDiffAt
    have hmk_cd : ∀ {f g : Euc4 → ℝ}, ContDiffAt ℝ ∞ f z₀ → ContDiffAt ℝ ∞ g z₀ →
        ContDiffAt ℝ ∞ (fun z => mkEuc2 (f z) (g z)) z₀ := fun hf hg =>
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp z₀
        (contDiffAt_pi.mpr fun i => by fin_cases i <;> assumption)
    exact (contDiff_euc2ProdToEuc4.contDiffAt.comp z₀
      ((hmk_cd (contDiff_fst.contDiffAt.comp z₀ hc_cd) hτ_cd).prodMk
        (hmk_cd ((contDiff_fst.comp contDiff_snd).contDiffAt.comp z₀ hc_cd)
          ((contDiff_snd.comp contDiff_snd).contDiffAt.comp z₀ hc_cd)))).differentiableAt (by simp)
  -- Key relation: `fderiv ℝ L_tw z₀ ∘ fderiv ℝ (Φ_inv ∘ C_ext) z₀ = fderiv ℝ L_rod z₀`!
  have hKey_fd : (fderiv ℝ L_tw z₀).comp (fderiv ℝ (Φ_inv ∘ C_ext) z₀) = fderiv ℝ L_rod z₀ := by
    have hev_eq : (e0 ∘ Ψ_tw) ∘ (Φ_inv ∘ C_ext) =ᶠ[𝓝 z₀] e0 ∘ C_ext := by
      filter_upwards [hC_cd.continuous.continuousAt.preimage_mem_nhds
        (hVcol_o.mem_nhds (hC_z₀.symm ▸ hΨ_maps hz₀_U))] with q hq
      change e0 (Ψ_tw (Φ_inv (C_ext q))) = e0 (C_ext q)
      rw [hΦ_right _ hq]
    have hΨ0 : HasFDerivAt (e0 ∘ Ψ_tw) (fderiv ℝ (e0 ∘ Ψ_tw) z₀) ((Φ_inv ∘ C_ext) z₀) := by
      rw [hH_z₀]; exact hΨ_cd_e0.hasFDerivAt
    have h1 : fderiv ℝ (e0 ∘ C_ext) z₀ =
        (fderiv ℝ (e0 ∘ Ψ_tw) z₀).comp (fderiv ℝ (Φ_inv ∘ C_ext) z₀) :=
      ((hΨ0.comp z₀ hH_at.hasFDerivAt).congr_of_eventuallyEq hev_eq.symm).fderiv
    have h2 : fderiv ℝ (e0 ∘ Ψ_tw) z₀ =
        (fderiv ℝ (e0 ∘ p1bStep2_torusChartMap S Φ_emb p) (L_tw z₀)).comp (fderiv ℝ L_tw z₀) :=
      ((htor_cd_e0.hasFDerivAt.comp z₀ hLtw_diff.hasFDerivAt).congr_of_eventuallyEq
        (hPsi_eq_tor.fun_comp e0)).fderiv
    have hLrod_z₀ : L_rod z₀ = L_tw z₀ := by
      dsimp only [L_rod, L_tw, z₀]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_zero, hu₀]
      have hrc0 : p1bStep2V2_rodCoords w s_a s_b ρ (euc2ProdToEuc4 (u₀, 0)) = (0, 0, 0) := by
        dsimp only [p1bStep2V2_rodCoords]
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, p1bStep2_euc2BallDiffeo_zero, map_zero, hu₀]
        simp
      rw [hrc0]
      ext i; fin_cases i <;> simp [euc2ProdToEuc4, mkEuc2, toComplex]
    have h3 : fderiv ℝ (e0 ∘ C_ext) z₀ =
        (fderiv ℝ (e0 ∘ p1bStep2_torusChartMap S Φ_emb p) (L_tw z₀)).comp (fderiv ℝ L_rod z₀) := by
      have ht0 : HasFDerivAt (e0 ∘ p1bStep2_torusChartMap S Φ_emb p)
          (fderiv ℝ (e0 ∘ p1bStep2_torusChartMap S Φ_emb p) (L_tw z₀)) (L_rod z₀) := by
        rw [hLrod_z₀]; exact htor_cd_e0.hasFDerivAt
      exact ((ht0.comp z₀ hLrod_diff.hasFDerivAt).congr_of_eventuallyEq (hC_eq_tor.fun_comp e0)).fderiv
    have htot : (fderiv ℝ (e0 ∘ p1bStep2_torusChartMap S Φ_emb p) (L_tw z₀)).comp
        ((fderiv ℝ L_tw z₀).comp (fderiv ℝ (Φ_inv ∘ C_ext) z₀)) =
        (fderiv ℝ (e0 ∘ p1bStep2_torusChartMap S Φ_emb p) (L_tw z₀)).comp (fderiv ℝ L_rod z₀) := by
      rw [← ContinuousLinearMap.comp_assoc, ← h2, ← h1, h3]
    apply ContinuousLinearMap.ext; intro q
    have hq := congrArg (fun T : Euc4 →L[ℝ] Euc4 => T q) htot
    simp only [ContinuousLinearMap.comp_apply] at hq
    exact (he0_eq ▸ htbij).1 hq
  -- Note `fderiv ℝ L_tw z₀` is injective (since `fderiv ℝ (e0 ∘ Ψ_tw) z₀` is bijective!):
  have hLtw_inj : Injective (fderiv ℝ L_tw z₀) := by
    have h2 : fderiv ℝ (e0 ∘ Ψ_tw) z₀ =
        (fderiv ℝ (e0 ∘ p1bStep2_torusChartMap S Φ_emb p) (L_tw z₀)).comp (fderiv ℝ L_tw z₀) :=
      ((htor_cd_e0.hasFDerivAt.comp z₀ hLtw_diff.hasFDerivAt).congr_of_eventuallyEq
        (hPsi_eq_tor.fun_comp e0)).fderiv
    have hbij : Function.Bijective (fderiv ℝ (e0 ∘ Ψ_tw) z₀) := hΨ_bij z₀ hz₀_U
    rw [h2] at hbij
    exact Function.Injective.of_comp (f := fderiv ℝ (e0 ∘ p1bStep2_torusChartMap S Φ_emb p) (L_tw z₀))
      (by simpa [ContinuousLinearMap.coe_comp'] using hbij.1)
  -- Now evaluate BOTH sides on `euc2ProdToEuc4 (0, v)` for any `v : Euc2`!
  apply ContinuousLinearMap.ext; intro v
  set h₀ := (l4BodyPush_localizedCirclePow w rad₀).val
  set cw₀ := (OAIBridge.circlePow w rad₀).val
  have hcs₀ := p1bStep2V2_unitCircle_re_sq_add_im_sq (l4BodyPush_localizedCirclePow w rad₀)
  have hgen_0 : h (S.sites.torusInclusion p (circleParam 0, rad₀)) = l4BodyPush_localizedCirclePow w rad₀ := by
    have := congrFun hgen rad₀
    simpa [Function.comp_apply, HandleSites.generatingCircle, TorusFactor.coordinateCircle,
      circleParam_zero] using this
  let w_tgt : Euc2 := (ρ_th * ρ) • l4Disk_complexMulCLM
    (Complex.exp (((p1bStep2_rodNullPhase w u₀ : ℝ) : ℂ) * Complex.I)) v
  -- Compute `fderiv ℝ L_tw z₀ (euc2ProdToEuc4 (0, w_tgt))`:
  have hLtw_val : fderiv ℝ L_tw z₀ (euc2ProdToEuc4 (0, w_tgt)) =
      euc2ProdToEuc4 (mkEuc2 (w_tgt 0) 0, mkEuc2 (-h₀.im * w_tgt 1) (h₀.re * w_tgt 1)) := by
    let γw : ℝ → Euc4 := fun r => euc2ProdToEuc4 (u₀, r • w_tgt)
    have hγw_d : HasDerivAt γw (euc2ProdToEuc4 (0, w_tgt)) 0 := by
      have heq : γw = fun r => z₀ + r • euc2ProdToEuc4 (0, w_tgt) := funext fun r => by
        ext i; fin_cases i <;> simp [γw, z₀, euc2ProdToEuc4]
      rw [heq]
      exact ((hasDerivAt_const (0 : ℝ) z₀).add ((hasDerivAt_id (0 : ℝ)).smul_const _)).congr_deriv (by simp)
    have hLtw0 : HasFDerivAt L_tw (fderiv ℝ L_tw z₀) (γw 0) := by
      have h0 : γw 0 = z₀ := by simp [γw, z₀]
      rw [h0]; exact hLtw_diff.hasFDerivAt
    have hLHS := hLtw0.comp_hasDerivAt (0 : ℝ) hγw_d
    -- Compute derivative of `L_tw ∘ γw` directly:
    have hh_r_d : DifferentiableAt ℝ (fun r : ℝ =>
        (h (S.sites.torusInclusion p (circleParam (r * w_tgt 0), rad₀))).val) 0 := by
      have harg_sm : SmoothAt (fun r : ℝ => toComplex (r * w_tgt 0) (τ_u u₀)) 0 :=
        (SmoothAt.of_contDiff
          (Complex.equivRealProdCLM.symm.contDiff.comp
            ((contDiff_id.mul contDiff_const).prodMk contDiff_const))).congrOfEqOnNhd
          (Filter.Eventually.of_forall fun r => p1bStep2V2_toComplex_eq _ _)
      have hsrc0 : torusParam (toComplex (0 * w_tgt 0) (τ_u u₀)) ∈ torusChartSource := by
        simpa [torusParam, τ_u, circleParam_argumentLift, rad₀] using
          puncturedTorus_subset_chart (p1bStep2V2_torus_mem_puncturedTorus_of_abs_lt (a := 0) (by norm_num) rad₀)
      have hcomp := ((harg_sm.thenComp (localDiffeoAt_torusParam _).smoothAt).thenComp
        ((S.sites.diffeoOn_torusInclusion hp).localDiffeoAt _ hsrc0).smoothAt).thenComp (h_sm _)
      have hcomp_cd : ContDiffAt ℝ ∞ (fun r : ℝ =>
          (h (S.sites.torusInclusion p (torusParam (toComplex (r * w_tgt 0) (τ_u u₀))))).val) 0 :=
        hcomp.contDiffAt
      refine (hcomp_cd.differentiableAt (by simp)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun r => ?_)
      simp [torusParam, τ_u, circleParam_argumentLift, toComplex, rad₀]
    have hxi_d : HasDerivAt (fun r : ℝ =>
        (h (S.sites.torusInclusion p (circleParam (r * w_tgt 0), rad₀))).val *
        toComplex 0 (r * w_tgt 1)) (h₀ * toComplex 0 (w_tgt 1)) 0 := by
      have h2 : HasDerivAt (fun r : ℝ => toComplex 0 (r * w_tgt 1)) (toComplex 0 (w_tgt 1)) 0 := by
        have hlin : (fun r : ℝ => toComplex 0 (r * w_tgt 1)) =
            fun r => ((r * w_tgt 1 : ℝ) : ℂ) * Complex.I := by
          funext r; apply Complex.ext <;> simp [toComplex]
        rw [hlin]
        have h := (((hasDerivAt_id (0 : ℝ)).mul_const (w_tgt 1)).ofReal_comp).mul_const Complex.I
        refine h.congr_deriv ?_; apply Complex.ext <;> simp [toComplex]
      have hprod := hh_r_d.hasDerivAt.mul h2
      have hzero : toComplex 0 (0 * w_tgt 1) = 0 := by apply Complex.ext <;> simp [toComplex]
      exact hprod.congr_deriv (by
        rw [hzero, mul_zero, zero_add, zero_mul, hgen_0])
    have hRHS : HasDerivAt (L_tw ∘ γw)
        (euc2ProdToEuc4 (mkEuc2 (w_tgt 0) 0, mkEuc2 (-h₀.im * w_tgt 1) (h₀.re * w_tgt 1))) 0 := by
      have hw0 : HasDerivAt (fun r : ℝ => r * w_tgt 0) (w_tgt 0) 0 :=
        ((hasDerivAt_id (0 : ℝ)).mul_const (w_tgt 0)).congr_deriv (by ring)
      have hre_v : (h₀ * toComplex 0 (w_tgt 1)).re = -h₀.im * w_tgt 1 := by simp [toComplex]
      have him_v : (h₀ * toComplex 0 (w_tgt 1)).im = h₀.re * w_tgt 1 := by simp [toComplex]
      have hre : HasDerivAt (fun r : ℝ =>
          ((h (S.sites.torusInclusion p (circleParam (r * w_tgt 0), rad₀))).val *
            toComplex 0 (r * w_tgt 1)).re) (-h₀.im * w_tgt 1) 0 :=
        (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hxi_d).congr_deriv hre_v
      have him : HasDerivAt (fun r : ℝ =>
          ((h (S.sites.torusInclusion p (circleParam (r * w_tgt 0), rad₀))).val *
            toComplex 0 (r * w_tgt 1)).im) (h₀.re * w_tgt 1) 0 :=
        (Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hxi_d).congr_deriv him_v
      have hmk1 : HasDerivAt (fun r : ℝ => mkEuc2 (r * w_tgt 0) (τ_u u₀)) (mkEuc2 (w_tgt 0) 0) 0 :=
        p1bStep2V2_hasDerivAt_mkEuc2 hw0 (hasDerivAt_const (0 : ℝ) (τ_u u₀))
      have hmk2 : HasDerivAt (fun r : ℝ => mkEuc2
          ((h (S.sites.torusInclusion p (circleParam (r * w_tgt 0), rad₀))).val *
            toComplex 0 (r * w_tgt 1)).re
          ((h (S.sites.torusInclusion p (circleParam (r * w_tgt 0), rad₀))).val *
            toComplex 0 (r * w_tgt 1)).im)
          (mkEuc2 (-h₀.im * w_tgt 1) (h₀.re * w_tgt 1)) 0 :=
        p1bStep2V2_hasDerivAt_mkEuc2 hre him
      have htot := euc2ProdToEuc4CLE_A8.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hmk1.prodMk hmk2)
      refine htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)
      simp [L_tw, γw, hu₀, rad₀, euc4ToEuc2Prod_euc2ProdToEuc4]
    exact hLHS.unique hRHS
  -- Compute `fderiv ℝ L_rod z₀ (euc2ProdToEuc4 (0, v))` and verify it equals the exact same vector!
  have hLrod_val : fderiv ℝ L_rod z₀ (euc2ProdToEuc4 (0, v)) =
      euc2ProdToEuc4 (mkEuc2 (w_tgt 0) 0, mkEuc2 (-h₀.im * w_tgt 1) (h₀.re * w_tgt 1)) := by
    let γv : ℝ → Euc4 := fun r => euc2ProdToEuc4 (u₀, r • v)
    have hγv_d : HasDerivAt γv (euc2ProdToEuc4 (0, v)) 0 := by
      have heq : γv = fun r => z₀ + r • euc2ProdToEuc4 (0, v) := funext fun r => by
        ext i; fin_cases i <;> simp [γv, z₀, euc2ProdToEuc4]
      rw [heq]
      exact ((hasDerivAt_const (0 : ℝ) z₀).add ((hasDerivAt_id (0 : ℝ)).smul_const _)).congr_deriv (by simp)
    have hLrod0 : HasFDerivAt L_rod (fderiv ℝ L_rod z₀) (γv 0) := by
      have h0 : γv 0 = z₀ := by simp [γv, z₀]
      rw [h0]; exact hLrod_diff.hasFDerivAt
    have hLHS := hLrod0.comp_hasDerivAt (0 : ℝ) hγv_d
    -- Along `γv`, `u = u₀` (`s = 0`, `λ = 1`) is constant, so `c(r) = vp(r).0 • f1 + vp(r).1 • f2`!
    let vp_v : ℝ → Euc2 := fun r =>
      l4Disk_complexMulCLM cw₀ (p1bStep2_euc2BallDiffeo 0 ρ (r • (ρ_th • v)))
    set a_v := ((ρ_th * ρ) • l4Disk_complexMulCLM cw₀ v) 0
    set b_v := ((ρ_th * ρ) • l4Disk_complexMulCLM cw₀ v) 1
    have hvp_d : HasDerivAt vp_v ((ρ_th * ρ) • l4Disk_complexMulCLM cw₀ v) 0 := by
      have hline_v : HasDerivAt (fun r : ℝ => r • (ρ_th • v)) (ρ_th • v) 0 :=
        ((hasDerivAt_id (0 : ℝ)).smul_const (ρ_th • v)).congr_deriv (by simp)
      have hfd0 : HasFDerivAt (p1bStep2_euc2BallDiffeo 0 ρ)
          (ρ • ContinuousLinearMap.id ℝ Euc2) ((0 : ℝ) • (ρ_th • v)) := by
        rw [zero_smul, ← p1bStep2_euc2BallDiffeo_fderiv_zero ρ]
        exact ((p1bStep2_euc2BallDiffeo_contDiff 0 ρ).differentiable (by simp) 0).hasFDerivAt
      have hb_d : HasDerivAt (fun r : ℝ => p1bStep2_euc2BallDiffeo 0 ρ (r • (ρ_th • v)))
          (ρ • (ρ_th • v)) 0 := by
        have h := hfd0.comp_hasDerivAt (0 : ℝ) hline_v
        exact h.congr_deriv (by simp [smul_smul, mul_comm])
      exact ((l4Disk_complexMulCLM cw₀).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hb_d).congr_deriv (by
        simp [map_smul, smul_smul, mul_comm])
    have ha_d : HasDerivAt (fun r => vp_v r 0) a_v 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hvp_d
    have hb_d : HasDerivAt (fun r => vp_v r 1) b_v 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hvp_d
    have hlam1 : p1bStep2_rodLambda s_a s_b (1 - ‖u₀‖) = 1 :=
      p1bStep2_rodLambda_eq_one hab (by linarith)
    have hfun_eq : (L_rod ∘ γv) = fun r =>
        euc2ProdToEuc4
          (mkEuc2 (vp_v r 0 * h₀.re + vp_v r 1 * h₀.im) (τ_u u₀),
           mkEuc2 (vp_v r 0 * h₀.im ^ 2 + vp_v r 1 * -(h₀.re * h₀.im))
                  (vp_v r 0 * -(h₀.re * h₀.im) + vp_v r 1 * h₀.re ^ 2)) := by
      funext r
      have hsm : ρ_th • (r • v) = r • (ρ_th • v) := smul_comm ρ_th r v
      dsimp only [Function.comp_apply, L_rod, γv, p1bStep2V2_rodCoords]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hsm, hlam1]
      rw [p1bStep2_rodUnit_lam_one hcs₀, p1bStep2_rodF1_at_rot hcs₀, p1bStep2_rodF2_at_rot hcs₀, hu₀]
      simp [vp_v, rad₀, h₀, cw₀]
    -- Verify algebra matching `(a_v, b_v)` to `w_tgt`:
    have hw_alg : w_tgt 0 = a_v * h₀.re + b_v * h₀.im ∧
        w_tgt 1 = -a_v * h₀.im + b_v * h₀.re := by
      have ⟨hcos, hsin⟩ := p1bStep2_rodNullPhase_cos_sin w u₀
      have hre_exp : (Complex.exp (((p1bStep2_rodNullPhase w u₀ : ℝ) : ℂ) * Complex.I)).re =
          cw₀.re * h₀.re + cw₀.im * h₀.im := by
        rw [Complex.exp_ofReal_mul_I_re]; exact hcos
      have him_exp : (Complex.exp (((p1bStep2_rodNullPhase w u₀ : ℝ) : ℂ) * Complex.I)).im =
          cw₀.im * h₀.re - cw₀.re * h₀.im := by
        rw [Complex.exp_ofReal_mul_I_im]; exact hsin
      dsimp only [w_tgt, a_v, b_v]
      simp only [PiLp.smul_apply, smul_eq_mul, l4Disk_complexMulCLM_apply, c2e_apply,
        c2e_symm_apply, mkEuc2, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Complex.mul_re, Complex.mul_im, hre_exp, him_exp]
      constructor <;> ring
    have hRHS : HasDerivAt (L_rod ∘ γv)
        (euc2ProdToEuc4 (mkEuc2 (w_tgt 0) 0, mkEuc2 (-h₀.im * w_tgt 1) (h₀.re * w_tgt 1))) 0 := by
      rw [hfun_eq]
      have hd1 : HasDerivAt (fun r => vp_v r 0 * h₀.re + vp_v r 1 * h₀.im) (w_tgt 0) 0 :=
        ((ha_d.mul_const h₀.re).add (hb_d.mul_const h₀.im)).congr_deriv hw_alg.1.symm
      have hd2 : HasDerivAt (fun r => vp_v r 0 * h₀.im ^ 2 + vp_v r 1 * -(h₀.re * h₀.im))
          (-h₀.im * w_tgt 1) 0 :=
        ((ha_d.mul_const (h₀.im ^ 2)).add (hb_d.mul_const (-(h₀.re * h₀.im)))).congr_deriv (by
          rw [hw_alg.2]; ring)
      have hd3 : HasDerivAt (fun r => vp_v r 0 * -(h₀.re * h₀.im) + vp_v r 1 * h₀.re ^ 2)
          (h₀.re * w_tgt 1) 0 :=
        ((ha_d.mul_const (-(h₀.re * h₀.im))).add (hb_d.mul_const (h₀.re ^ 2))).congr_deriv (by
          rw [hw_alg.2]; ring)
      have hmk1 := p1bStep2V2_hasDerivAt_mkEuc2 hd1 (hasDerivAt_const (0 : ℝ) (τ_u u₀))
      have hmk2 := p1bStep2V2_hasDerivAt_mkEuc2 hd2 hd3
      exact euc2ProdToEuc4CLE_A8.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hmk1.prodMk hmk2)
    exact hLHS.unique hRHS
  -- Combine `hKey_fd`, `hLtw_val`, `hLrod_val`, and `hLtw_inj`!
  have hEq_fd : fderiv ℝ L_tw z₀ (fderiv ℝ (Φ_inv ∘ C_ext) z₀ (euc2ProdToEuc4 (0, v))) =
      fderiv ℝ L_tw z₀ (euc2ProdToEuc4 (0, w_tgt)) := by
    have h1 := congrArg (fun T : Euc4 →L[ℝ] Euc4 => T (euc2ProdToEuc4 (0, v))) hKey_fd
    simp only [ContinuousLinearMap.comp_apply] at h1
    rw [h1, hLrod_val, hLtw_val]
  have hSol := hLtw_inj hEq_fd
  change (euc4ToEuc2Prod (fderiv ℝ (Φ_inv ∘ C_ext) z₀ (euc2ProdToEuc4 (0, v)))).2 = w_tgt
  rw [hSol, euc4ToEuc2Prod_euc2ProdToEuc4]

/-- Compactness upgrade: given `normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ C_ext) (u, 0)) = c • R(rodNullPhase w u)`
on `‖u‖ = 1` (`c > 0`), produces a sub-annulus `{d_t < ‖u‖ < R_t}` (`d_min ≤ d_t < 1 < R_t ≤ R_max`)
with `A_det_pos` and explicit `C^∞` null-winding angle lift `θ` (`θ_cd`, `θ_cos`, `θ_sin`). -/
theorem p1bStep2V2_collar_angleLift_from_unit_normalBlock
    {V_col : Set M} {Φ_inv : M → Euc4} (hVcol_o : IsOpen V_col)
    (hΦinv_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_inv V_col)
    {C_ext : Euc4 → M} (hC_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ C_ext)
    {d_min R_max : ℝ} (hd_min0 : 0 < d_min) (hd_min1 : d_min < 1) (hR_max1 : 1 < R_max)
    (hMaps_V : ∀ u : Euc2, d_min < ‖u‖ → ‖u‖ < R_max → C_ext (euc2ProdToEuc4 (u, 0)) ∈ V_col)
    (w : ℤ) {c_pos : ℝ} (hc_pos : 0 < c_pos)
    (hNB_unit : ∀ u : Euc2, ‖u‖ = 1 →
      normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ C_ext) (euc2ProdToEuc4 (u, 0))) =
        c_pos • l4Disk_complexMulCLM
          (Complex.exp (((p1bStep2_rodNullPhase w u : ℝ) : ℂ) * Complex.I))) :
    ∃ (d_t R_t : ℝ) (θ : Euc2 → ℝ),
      d_min ≤ d_t ∧ d_t < 1 ∧ 1 < R_t ∧ R_t ≤ R_max ∧
      (∀ u : Euc2, d_t < ‖u‖ → ‖u‖ < R_t →
        0 < LinearMap.det
          (normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ C_ext) (euc2ProdToEuc4 (u, 0)))).toLinearMap) ∧
      ContDiffOn ℝ ∞ θ {u : Euc2 | d_t < ‖u‖ ∧ ‖u‖ < R_t} ∧
      (∀ u : Euc2, d_t < ‖u‖ → ‖u‖ < R_t →
        let A := normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ C_ext) (euc2ProdToEuc4 (u, 0)))
        Real.cos (θ u) = A (euc2BasisFun 0) 0 /
          Real.sqrt ((A (euc2BasisFun 0) 0) ^ 2 + (A (euc2BasisFun 0) 1) ^ 2) ∧
        Real.sin (θ u) = A (euc2BasisFun 0) 1 /
          Real.sqrt ((A (euc2BasisFun 0) 0) ^ 2 + (A (euc2BasisFun 0) 1) ^ 2)) := by
  let Ann0 : Set Euc2 := {u : Euc2 | d_min < ‖u‖ ∧ ‖u‖ < R_max}
  have hAnn0_o : IsOpen Ann0 :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  let W_H : Set Euc4 := C_ext ⁻¹' V_col
  have hWH_o : IsOpen W_H := hVcol_o.preimage hC_cd.continuous
  have hH_cd : ContDiffOn ℝ ∞ (Φ_inv ∘ C_ext) W_H :=
    contMDiffOn_iff_contDiffOn.mp (hΦinv_cd.comp hC_cd.contMDiffOn fun _ h => h)
  have hAnn_WH : ∀ u ∈ Ann0, euc2ProdToEuc4 (u, 0) ∈ W_H := fun u hu => hMaps_V u hu.1 hu.2
  have hNB_cd : ContDiffOn ℝ ∞
      (fun p : Euc2 × Euc2 =>
        normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ C_ext) (euc2ProdToEuc4 (p.1, 0))) p.2)
      (Ann0 ×ˢ Set.univ) :=
    l4Disk_contDiffOn_normalBlock_fderiv hWH_o hH_cd hAnn_WH
  let A_f : Euc2 → Euc2 →L[ℝ] Euc2 := fun u =>
    normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ C_ext) (euc2ProdToEuc4 (u, 0)))
  let a0 : Euc2 → ℝ := fun u => A_f u (euc2BasisFun 0) 0
  let a1 : Euc2 → ℝ := fun u => A_f u (euc2BasisFun 0) 1
  let b0 : Euc2 → ℝ := fun u => A_f u (euc2BasisFun 1) 0
  let b1 : Euc2 → ℝ := fun u => A_f u (euc2BasisFun 1) 1
  have hcol_cd (j : Fin 2) : ContDiffOn ℝ ∞ (fun u : Euc2 => A_f u (euc2BasisFun j)) Ann0 :=
    hNB_cd.comp (f := fun u : Euc2 => (u, euc2BasisFun j))
      (contDiffOn_id.prodMk contDiffOn_const) (fun u hu => ⟨hu, mem_univ _⟩)
  have ha0_cd : ContDiffOn ℝ ∞ a0 Ann0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp_contDiffOn (hcol_cd 0)
  have ha1_cd : ContDiffOn ℝ ∞ a1 Ann0 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn (hcol_cd 0)
  have hb0_cd : ContDiffOn ℝ ∞ b0 Ann0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp_contDiffOn (hcol_cd 1)
  have hb1_cd : ContDiffOn ℝ ∞ b1 Ann0 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn (hcol_cd 1)
  have hdet_eq (u : Euc2) : LinearMap.det (A_f u).toLinearMap = a0 u * b1 u - b0 u * a1 u :=
    det_euc2_clm_A8 (A_f u)
  let φ : Euc2 → ℝ := p1bStep2_rodNullPhase w
  have hφ_cd : ContDiffOn ℝ ∞ φ Ann0 :=
    (p1bStep2_rodNullPhase_contDiffOn w).mono fun u hu => norm_pos_iff.mp (hd_min0.trans hu.1)
  let detF : Euc2 → ℝ := fun u => a0 u * b1 u - b0 u * a1 u
  let innF : Euc2 → ℝ := fun u => a0 u * Real.cos (φ u) + a1 u * Real.sin (φ u)
  have hdetF_cont : ContinuousOn detF Ann0 := ((ha0_cd.mul hb1_cd).sub (hb0_cd.mul ha1_cd)).continuousOn
  have hinnF_cont : ContinuousOn innF Ann0 :=
    ((ha0_cd.mul (Real.contDiff_cos.comp_contDiffOn hφ_cd)).add
      (ha1_cd.mul (Real.contDiff_sin.comp_contDiffOn hφ_cd))).continuousOn
  let O_good : Set Euc2 := Ann0 ∩ {u | 0 < detF u} ∩ {u | 0 < innF u}
  have hOgood_o : IsOpen O_good := by
    have h1 : IsOpen (Ann0 ∩ detF ⁻¹' Ioi 0) := hdetF_cont.isOpen_inter_preimage hAnn0_o isOpen_Ioi
    have h2 : IsOpen (Ann0 ∩ innF ⁻¹' Ioi 0) := hinnF_cont.isOpen_inter_preimage hAnn0_o isOpen_Ioi
    have heq : O_good = (Ann0 ∩ detF ⁻¹' Ioi 0) ∩ (Ann0 ∩ innF ⁻¹' Ioi 0) := by
      ext u; simp only [O_good, mem_inter_iff, mem_setOf_eq, mem_preimage, mem_Ioi]; tauto
    rw [heq]; exact h1.inter h2
  have hSph_sub : Metric.sphere (0 : Euc2) 1 ⊆ O_good := by
    intro u hu
    have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
    have hA := hNB_unit u hu1
    have ha0_v : a0 u = c_pos * Real.cos (φ u) := by
      dsimp only [a0, A_f]; rw [hA]
      simp [l4Disk_complexMulCLM_apply, euc2BasisFun, c2e_apply, c2e_symm_apply, mkEuc2, φ,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Complex.exp_ofReal_mul_I_re]
    have ha1_v : a1 u = c_pos * Real.sin (φ u) := by
      dsimp only [a1, A_f]; rw [hA]
      simp [l4Disk_complexMulCLM_apply, euc2BasisFun, c2e_apply, c2e_symm_apply, mkEuc2, φ,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Complex.exp_ofReal_mul_I_im]
    have hb0_v : b0 u = -(c_pos * Real.sin (φ u)) := by
      dsimp only [b0, A_f]; rw [hA]
      simp [l4Disk_complexMulCLM_apply, euc2BasisFun, c2e_apply, c2e_symm_apply, mkEuc2, φ,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Complex.exp_ofReal_mul_I_im]
    have hb1_v : b1 u = c_pos * Real.cos (φ u) := by
      dsimp only [b1, A_f]; rw [hA]
      simp [l4Disk_complexMulCLM_apply, euc2BasisFun, c2e_apply, c2e_symm_apply, mkEuc2, φ,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Complex.exp_ofReal_mul_I_re]
    have hcs := Real.cos_sq_add_sin_sq (φ u)
    refine ⟨⟨⟨by linarith, by linarith⟩, ?_⟩, ?_⟩
    · change 0 < a0 u * b1 u - b0 u * a1 u
      rw [ha0_v, ha1_v, hb0_v, hb1_v]
      have : c_pos * Real.cos (φ u) * (c_pos * Real.cos (φ u)) -
          -(c_pos * Real.sin (φ u)) * (c_pos * Real.sin (φ u)) = c_pos ^ 2 := by
        linear_combination c_pos ^ 2 * hcs
      rw [this]; positivity
    · change 0 < a0 u * Real.cos (φ u) + a1 u * Real.sin (φ u)
      rw [ha0_v, ha1_v]
      have : c_pos * Real.cos (φ u) * Real.cos (φ u) + c_pos * Real.sin (φ u) * Real.sin (φ u) = c_pos := by
        linear_combination c_pos * hcs
      rwa [this]
  obtain ⟨η, hη_pos, hη_sub⟩ := (isCompact_sphere (0 : Euc2) 1).exists_thickening_subset_open hOgood_o hSph_sub
  let δ : ℝ := min (min (1 - d_min) (R_max - 1)) (η / 2)
  have hδ_pos : 0 < δ := lt_min (lt_min (by linarith) (by linarith)) (half_pos hη_pos)
  let d_t : ℝ := 1 - δ
  let R_t : ℝ := 1 + δ
  have hdt_ge : d_min ≤ d_t := by dsimp [d_t, δ]; linarith [min_le_left (min (1 - d_min) (R_max - 1)) (η / 2), min_le_left (1 - d_min) (R_max - 1)]
  have hRt_le : R_t ≤ R_max := by dsimp [R_t, δ]; linarith [min_le_left (min (1 - d_min) (R_max - 1)) (η / 2), min_le_right (1 - d_min) (R_max - 1)]
  have hδ_lt_eta : δ < η := (min_le_right _ _).trans_lt (half_lt_self hη_pos)
  let Ann_t : Set Euc2 := {u : Euc2 | d_t < ‖u‖ ∧ ‖u‖ < R_t}
  have hAnnt_sub : Ann_t ⊆ O_good := by
    intro u ⟨h1, h2⟩
    have hu_pos : 0 < ‖u‖ := by linarith
    let u₁ : Euc2 := ‖u‖⁻¹ • u
    have hu₁_sph : u₁ ∈ Metric.sphere (0 : Euc2) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hu_pos.ne']
    apply hη_sub
    refine Metric.mem_thickening_iff.mpr ⟨u₁, hu₁_sph, ?_⟩
    rw [dist_eq_norm]
    have hsub : u - u₁ = (‖u‖ - 1) • u₁ := by
      rw [sub_smul, one_smul]; dsimp only [u₁]; rw [smul_smul, mul_inv_cancel₀ hu_pos.ne', one_smul]
    rw [hsub, norm_smul, mem_sphere_zero_iff_norm.mp hu₁_sph, mul_one, Real.norm_eq_abs]
    exact (abs_lt.mpr ⟨by linarith, by linarith⟩).trans hδ_lt_eta
  have hAnnt_sub0 : Ann_t ⊆ Ann0 := fun _ hu => (hAnnt_sub hu).1.1
  obtain ⟨hθ_cd, hθ_cs⟩ := p1bStep2_angleLift_of_pos_inner
    (ha0_cd.mono hAnnt_sub0) (ha1_cd.mono hAnnt_sub0) (hφ_cd.mono hAnnt_sub0)
    (fun u hu => (hAnnt_sub hu).2)
  exact ⟨d_t, R_t, _, hdt_ge, by dsimp [d_t]; linarith, by dsimp [R_t]; linarith, hRt_le,
    fun u h1 h2 => by rw [hdet_eq u]; exact (hAnnt_sub ⟨h1, h2⟩).1.2,
    hθ_cd, fun u h1 h2 => hθ_cs u ⟨h1, h2⟩⟩

end NormalBlockV2

/-! ## Section 4 — Exact Finite Transverse Stage-6 Regular-Interior Hits -/

section TransverseHitsV2

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Helper: polar coordinate map `u ↦ (1 - ‖u‖, argumentLift 0 (rad u))` has bijective `fderiv`
at every `u₀ ≠ 0` with `rad u₀ ≠ circleParam 0`. -/
private lemma p1bStep2V2_polar_bij_fderiv {u₀ : Euc2} (hu₀ : u₀ ≠ 0)
    (hrad0 : radialDirection (complexToEuc2CLE_A8.symm u₀) ≠ circleParam 0) :
    let P : Euc2 → ℝ × ℝ := fun u =>
      (1 - ‖u‖, argumentLift 0 (radialDirection (complexToEuc2CLE_A8.symm u)))
    DifferentiableAt ℝ P u₀ ∧ Function.Bijective (fderiv ℝ P u₀) := by
  intro P
  have hnorm_cd : ContDiffAt ℝ ∞ (fun u : Euc2 => 1 - ‖u‖) u₀ :=
    contDiffAt_const.sub (contDiffAt_id.norm ℝ hu₀)
  have harg_cd : ContDiffAt ℝ ∞
      (fun u : Euc2 => argumentLift 0 (radialDirection (complexToEuc2CLE_A8.symm u))) u₀ :=
    ((p1bStep2_radialDirection_smoothAt_euc hu₀).thenComp (smoothAt_argumentLift hrad0)).contDiffAt
  have hP_diff : DifferentiableAt ℝ P u₀ := (hnorm_cd.prodMk harg_cd).differentiableAt (by simp)
  refine ⟨hP_diff, ?_⟩
  have hinj : Injective (fderiv ℝ P u₀) := by
    rw [injective_iff_map_eq_zero]
    intro δu hδ
    let γ : ℝ → Euc2 := fun r => u₀ + r • δu
    have hγd : HasDerivAt γ δu 0 :=
      ((hasDerivAt_const (0 : ℝ) u₀).add ((hasDerivAt_id (0 : ℝ)).smul_const δu)).congr_deriv (by simp)
    have hPγ : HasDerivAt (P ∘ γ) (0, 0) 0 := by
      have hP0 : HasFDerivAt P (fderiv ℝ P u₀) (γ 0) := by
        have h0 : γ 0 = u₀ := by simp [γ]
        rw [h0]; exact hP_diff.hasFDerivAt
      exact (hP0.comp_hasDerivAt (0 : ℝ) hγd).congr_deriv (by rw [hδ]; rfl)
    have h1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hPγ
    have h2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hPγ
    -- From `h2` (`dτ = 0`), `δu = t • u₀`:
    have hrad_zero : HasDerivAt
        (fun r : ℝ => (radialDirection (complexToEuc2CLE_A8.symm (γ r))).val) 0 0 := by
      have hexp : HasDerivAt (fun r : ℝ => Complex.exp (((2 * π * (P (γ r)).2 : ℝ) : ℂ) * Complex.I)) 0 0 := by
        have ha : HasDerivAt (fun r : ℝ => ((2 * π * (P (γ r)).2 : ℝ) : ℂ) * Complex.I) 0 0 := by
          simpa using (((h2.const_mul (2 * π)).ofReal_comp).mul_const Complex.I)
        simpa using ha.cexp
      refine hexp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)
      dsimp only
      change (radialDirection (complexToEuc2CLE_A8.symm (γ r))).val = _
      rw [← p1bStep2_circleParam_val, circleParam_argumentLift]
    have hzu₀ : complexToEuc2CLE_A8.symm u₀ ≠ 0 :=
      fun h0 => hu₀ (complexToEuc2CLE_A8.symm.map_eq_zero_iff.mp h0)
    have hline : HasDerivAt (fun r : ℝ => complexToEuc2CLE_A8.symm (γ r))
        (complexToEuc2CLE_A8.symm δu) 0 := by
      have heq : (fun r => complexToEuc2CLE_A8.symm (γ r)) =
          fun r => complexToEuc2CLE_A8.symm u₀ + r • complexToEuc2CLE_A8.symm δu := by
        funext r; simp [γ, map_add, map_smul]
      rw [heq]
      exact ((hasDerivAt_const (0 : ℝ) (complexToEuc2CLE_A8.symm u₀)).add
        ((hasDerivAt_id (0 : ℝ)).smul_const (complexToEuc2CLE_A8.symm δu))).congr_deriv (by simp)
    have hinv_diff : DifferentiableAt ℝ (fun r : ℝ => ‖complexToEuc2CLE_A8.symm (γ r)‖⁻¹) 0 := by
      have hhz : complexToEuc2CLE_A8.symm (γ 0) ≠ 0 := by simpa [γ] using hzu₀
      have hnorm_d : DifferentiableAt ℝ (fun r : ℝ => ‖complexToEuc2CLE_A8.symm (γ r)‖) 0 :=
        ((contDiffAt_norm (n := ∞) ℝ hhz).differentiableAt (by simp)).comp (0 : ℝ) hline.differentiableAt
      exact hnorm_d.inv (norm_ne_zero_iff.mpr hhz)
    set f0' := deriv (fun r : ℝ => ‖complexToEuc2CLE_A8.symm (γ r)‖⁻¹) 0
    have hrad_prod : HasDerivAt
        (fun r : ℝ => (radialDirection (complexToEuc2CLE_A8.symm (γ r))).val)
        (f0' • complexToEuc2CLE_A8.symm u₀ + ‖u₀‖⁻¹ • complexToEuc2CLE_A8.symm δu) 0 := by
      have hmul : HasDerivAt (fun r : ℝ => ‖complexToEuc2CLE_A8.symm (γ r)‖⁻¹ •
          complexToEuc2CLE_A8.symm (γ r))
          (f0' • complexToEuc2CLE_A8.symm u₀ + ‖u₀‖⁻¹ • complexToEuc2CLE_A8.symm δu) 0 :=
        (hinv_diff.hasDerivAt.smul hline).congr_deriv (by
          have hγ0 : γ 0 = u₀ := by simp [γ]
          rw [add_comm]
          congr 1
          · rw [hγ0]
          · rw [hγ0, complexToEuc2CLE_A8_symm_norm])
      refine hmul.congr_of_eventuallyEq ?_
      filter_upwards [hline.continuousAt.preimage_mem_nhds
        (isOpen_ne.mem_nhds (by rw [show γ 0 = u₀ by simp [γ]]; exact hzu₀))] with r hr
      exact radialDirection_val hr
    have hrad_eq0 := hrad_prod.unique hrad_zero
    set t : ℝ := -(‖u₀‖ * f0')
    have hδu_rad : δu = t • u₀ := by
      apply complexToEuc2CLE_A8.symm.injective
      have hn0 : ‖u₀‖ ≠ 0 := norm_ne_zero_iff.mpr hu₀
      have hsub : ‖u₀‖⁻¹ • complexToEuc2CLE_A8.symm δu = (-f0') • complexToEuc2CLE_A8.symm u₀ := by
        rw [neg_smul, eq_neg_of_add_eq_zero_right hrad_eq0]
      have hmul := congrArg (fun x : ℂ => ‖u₀‖ • x) hsub
      simp only [smul_smul, mul_inv_cancel₀ hn0, one_smul] at hmul
      rw [hmul, map_smul]; dsimp only [t]; ring_nf
    -- From `h1` (`d(1 - ‖u‖) = 0`), `-t * ‖u₀‖ = 0`, so `t = 0`, hence `δu = 0`!
    have h1_calc : HasDerivAt (fun r : ℝ => 1 - ‖γ r‖) (-(t * ‖u₀‖)) 0 := by
      have hopen : IsOpen {r : ℝ | 0 < 1 + r * t} :=
        isOpen_lt continuous_const (continuous_const.add (continuous_id.mul continuous_const))
      have hev : (fun r : ℝ => 1 - ‖γ r‖) =ᶠ[𝓝 0] fun r => 1 - (1 + r * t) * ‖u₀‖ := by
        filter_upwards [hopen.mem_nhds (by norm_num : (0 : ℝ) < 1 + 0 * t)] with r hr
        have hγr : γ r = (1 + r * t) • u₀ := by
          simp only [γ, hδu_rad]; rw [add_smul, one_smul, smul_smul]
        rw [hγr, norm_smul, Real.norm_of_nonneg hr.le]
      have hd : HasDerivAt (fun r : ℝ => 1 - (1 + r * t) * ‖u₀‖) (-(t * ‖u₀‖)) 0 := by
        have h : HasDerivAt (fun r : ℝ => (1 + r * t) * ‖u₀‖) (t * ‖u₀‖) 0 :=
          (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add
            ((hasDerivAt_id (0 : ℝ)).mul_const t)).mul_const ‖u₀‖).congr_deriv (by ring)
        exact ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub h).congr_deriv (by ring)
      exact hd.congr_of_eventuallyEq hev
    have htn : -(t * ‖u₀‖) = 0 := h1_calc.unique (h1.congr_deriv (by simp))
    have ht0 : t = 0 := (mul_eq_zero.mp (by linarith)).resolve_right (norm_ne_zero_iff.mpr hu₀)
    rw [hδu_rad, ht0, zero_smul]
  have hfr : Module.finrank ℝ Euc2 = Module.finrank ℝ (ℝ × ℝ) := by
    simp [Euc2, finrank_euclideanSpace]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).mp hinj⟩

/-- Exact characterization, finiteness, regular-interior membership, and nonzero oriented transverse
intersection sign for all Stage-6 hits of `p1bStep2V2_rodSurfaceMap (·, 0)` on `{r_lo < ‖u‖ < 1}`! -/
theorem p1bStep2V2_rodSurfaceMap_stage6_hits
    (orient : SmoothOrientation4D M)
    (S : FramedSurface) {W_amb : Set complexTwoSpace} {Φ_emb : complexTwoSpace → M}
    (hW_open : IsOpen W_amb)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_emb W_amb)
    (hΦ_inj : InjOn Φ_emb W_amb)
    (hΦ_reg : ∀ y ∈ W_amb, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_emb y) ∘ Φ_emb) y))
    (hImg_sub : S.image ⊆ W_amb)
    {O : Set (S.sites.ambientSurface × ℂ)} (hO_open : IsOpen O)
    (hZ_O : S.sites.zeroSection ⊆ O) (hO_diffeo : DiffeoOn S.chart O) (hO_W : S.chart '' O ⊆ W_amb)
    {p : ScaledDisk} (hp : p ∈ S.sites.sites)
    (w : ℤ) {s_a s_b ρ r_lo r_in : ℝ}
    (hsa_pos : 0 < s_a) (hab : s_a < s_b) (hsb_lt : s_b < 1 / 4)
    (hrlo_pos : 0 < r_lo) (hrlo_lt : r_lo < 1 - s_b)
    (hrin_gt : 1 - s_a < r_in) (hrin_lt : r_in < 1)
    (hInO_core : ∀ u : Euc2, r_lo < ‖u‖ → ‖u‖ < 1 →
      p1bStep2V2_rodBundleMap S.sites p w s_a s_b ρ (euc2ProdToEuc4 (u, 0)) ∈ O) :
    let rodCore : Euc2 → M := fun u => p1bStep2V2_rodSurfaceMap S Φ_emb p w s_a s_b ρ (euc2ProdToEuc4 (u, 0))
    let HitU : Set Euc2 := {u : Euc2 | r_lo < ‖u‖ ∧ ‖u‖ < 1 ∧ rodCore u ∈ Φ_emb '' S.image}
    HitU.Finite ∧
    ∀ u ∈ HitU,
      ‖u‖ = 1 - (s_a + s_b) / 2 ∧
      ‖u‖ < r_in ∧
      ∃ x ∈ S.sites.regularInterior,
        Φ_emb (S.parametrization x) = rodCore u ∧
        p1bStep2_surfaceOrientedSign4D orient S Φ_emb
          (fun z : Euc2 => rodCore (r_in • z)) (r_in⁻¹ • u) x ≠ 0 := by
  intro rodCore HitU
  -- Step 1: Characterize every `u ∈ HitU` in terms of `p1bStep2_rod_hit_props`!
  have hchar : ∀ u ∈ HitU,
      let τ := argumentLift 0 (radialDirection (complexToEuc2CLE_A8.symm u))
      let s := 1 - ‖u‖
      (p1bStep2_rodUnit (Real.cos (2 * π * (w : ℝ) * p1bStep2_rodBeta τ))
        (Real.sin (2 * π * (w : ℝ) * p1bStep2_rodBeta τ))
        (p1bStep2_rodLambda s_a s_b s)).2.1 = 0 ∧
      (p1bStep2_rodUnit (Real.cos (2 * π * (w : ℝ) * p1bStep2_rodBeta τ))
        (Real.sin (2 * π * (w : ℝ) * p1bStep2_rodBeta τ))
        (p1bStep2_rodLambda s_a s_b s)).2.2 = 0 := by
    intro u ⟨h1, h2, hy⟩ τ s
    obtain ⟨y, hyImg, hyEq⟩ := hy
    rw [S.image_eq] at hyImg
    obtain ⟨q₀, hq₀Z, rfl⟩ := hyImg
    have hbO : p1bStep2V2_rodBundleMap S.sites p w s_a s_b ρ (euc2ProdToEuc4 (u, 0)) ∈ O :=
      hInO_core u h1 h2
    have hchEq : S.chart (p1bStep2V2_rodBundleMap S.sites p w s_a s_b ρ (euc2ProdToEuc4 (u, 0))) =
        S.chart q₀ :=
      hΦ_inj (hO_W ⟨_, hbO, rfl⟩) (hO_W ⟨_, hZ_O hq₀Z, rfl⟩) hyEq.symm
    have hqEq := hO_diffeo.injOn hbO (hZ_O hq₀Z) hchEq
    have hxi0 : (p1bStep2V2_rodBundleMap S.sites p w s_a s_b ρ (euc2ProdToEuc4 (u, 0))).2 = 0 := by
      rw [hqEq]; exact hq₀Z.2
    have hc20 : (p1bStep2V2_rodCoords w s_a s_b ρ (euc2ProdToEuc4 (u, 0))).2.1 = 0 := by
      simpa [p1bStep2V2_rodBundleMap, toComplex] using congrArg Complex.re hxi0
    have hc30 : (p1bStep2V2_rodCoords w s_a s_b ρ (euc2ProdToEuc4 (u, 0))).2.2 = 0 := by
      simpa [p1bStep2V2_rodBundleMap, toComplex] using congrArg Complex.im hxi0
    have hs_pos : 0 < s := sub_pos.mpr h2
    have hh_re : (l4BodyPush_localizedCirclePow w (radialDirection (complexToEuc2CLE_A8.symm u))).val.re =
        Real.cos (2 * π * (w : ℝ) * p1bStep2_rodBeta τ) := by
      change (circleParam ((w : ℝ) * p1bStep2_rodBeta τ)).val.re = _
      rw [p1bStep2_circleParam_val, show ((2 * π * ((w : ℝ) * p1bStep2_rodBeta τ) : ℝ) : ℂ) =
        ((2 * π * (w : ℝ) * p1bStep2_rodBeta τ : ℝ) : ℂ) by congr 1; ring,
        Complex.exp_ofReal_mul_I_re]
    have hh_im : (l4BodyPush_localizedCirclePow w (radialDirection (complexToEuc2CLE_A8.symm u))).val.im =
        Real.sin (2 * π * (w : ℝ) * p1bStep2_rodBeta τ) := by
      change (circleParam ((w : ℝ) * p1bStep2_rodBeta τ)).val.im = _
      rw [p1bStep2_circleParam_val, show ((2 * π * ((w : ℝ) * p1bStep2_rodBeta τ) : ℝ) : ℂ) =
        ((2 * π * (w : ℝ) * p1bStep2_rodBeta τ : ℝ) : ℂ) by congr 1; ring,
        Complex.exp_ofReal_mul_I_im]
    simp only [p1bStep2V2_rodCoords, euc4ToEuc2Prod_euc2ProdToEuc4, p1bStep2_euc2BallDiffeo_zero,
      map_zero, PiLp.zero_apply, zero_mul, add_zero, hh_re, hh_im] at hc20 hc30
    exact ⟨(mul_eq_zero.mp hc20).resolve_left hs_pos.ne',
           (mul_eq_zero.mp hc30).resolve_left hs_pos.ne'⟩
  -- Step 2: Finiteness via `p1bStep2_rod_hits_finite`:
  have hfin : HitU.Finite := by
    let f : Euc2 → ℝ × ℝ := fun u =>
      (1 - ‖u‖, argumentLift 0 (radialDirection (complexToEuc2CLE_A8.symm u)))
    have hf_inj : InjOn f HitU := by
      intro u₁ hu₁ u₂ hu₂ hEq
      have hn : ‖u₁‖ = ‖u₂‖ := by have := congrArg Prod.fst hEq; dsimp [f] at this; linarith
      have ht : argumentLift 0 (radialDirection (complexToEuc2CLE_A8.symm u₁)) =
          argumentLift 0 (radialDirection (complexToEuc2CLE_A8.symm u₂)) := congrArg Prod.snd hEq
      have hrad : radialDirection (complexToEuc2CLE_A8.symm u₁) =
          radialDirection (complexToEuc2CLE_A8.symm u₂) := by
        rw [← circleParam_argumentLift 0 (radialDirection (complexToEuc2CLE_A8.symm u₁)),
            ← circleParam_argumentLift 0 (radialDirection (complexToEuc2CLE_A8.symm u₂)), ht]
      apply complexToEuc2CLE_A8.symm.injective
      have e1 := scale_radialDirection (complexToEuc2CLE_A8.symm u₁)
      have e2 := scale_radialDirection (complexToEuc2CLE_A8.symm u₂)
      rw [← e1, ← e2, complexToEuc2CLE_A8_symm_norm, complexToEuc2CLE_A8_symm_norm, hn, hrad]
    refine Set.Finite.of_finite_image ((p1bStep2_rod_hits_finite w hab).subset ?_) hf_inj
    rintro _ ⟨u, hu, rfl⟩
    exact hchar u hu
  refine ⟨hfin, fun u hu => ?_⟩
  have ⟨hx0, hy0⟩ := hchar u hu
  obtain ⟨hs_eq, hτ_mem, hw_ne, hcos_eq, hsin_eq, _⟩ := p1bStep2_rod_hit_props hab hx0 hy0
  set s_m := (s_a + s_b) / 2
  set τ₀ := argumentLift 0 (radialDirection (complexToEuc2CLE_A8.symm u))
  have hnorm_u : ‖u‖ = 1 - s_m := by linarith
  have hnorm_lt_rin : ‖u‖ < r_in := by dsimp [s_m] at hnorm_u; linarith
  have hsm_pos : 0 < s_m := by dsimp [s_m]; linarith
  have hsm_lt : s_m < 1 / 4 := by dsimp [s_m]; linarith
  -- Verify `w_hit = toComplex s_m τ₀` lies in `openUnitSquare \ punctureDisk.parametrize '' closedDisk (1/2)`:
  let w_hit : ℂ := toComplex s_m τ₀
  have hw_open : w_hit ∈ openUnitSquare := by
    simp only [w_hit, openUnitSquare, mem_ofPred_eq, toComplex_re, toComplex_im, mem_Ioo]
    exact ⟨⟨hsm_pos, by linarith⟩, ⟨by linarith [hτ_mem.1], by linarith [hτ_mem.2]⟩⟩
  have hw_not_punc : w_hit ∉ punctureDisk.parametrize '' closedDisk (1 / 2) := by
    rintro ⟨q, hq, hqEq⟩
    have hbd := (punctureDisk_coordinate_bounds ((closedDisk_mem.mp hq).trans (by norm_num))).1
    rw [hqEq] at hbd
    simp only [w_hit, toComplex_re, mem_Icc] at hbd
    linarith [hbd.1]
  have hw_not_open : w_hit ∉ punctureDisk.openDisk := by
    rintro ⟨q, hq, hqEq⟩
    have hbd := (punctureDisk_coordinate_bounds ((mem_ball_zero_iff.mp hq).le.trans (by norm_num))).1
    rw [hqEq] at hbd
    simp only [w_hit, toComplex_re, mem_Icc] at hbd
    linarith [hbd.1]
  let x : S.sites.ambientSurface := S.sites.torusInclusion p (torusParam w_hit)
  have hx_reg : x ∈ S.sites.regularInterior := by
    have hpt : torusParam w_hit ∈ puncturedTorus := by
      rw [← puncturedTorus_square]
      exact ⟨w_hit, ⟨openUnitSquare_subset hw_open, hw_not_open⟩, rfl⟩
    have hax : torusParam w_hit ∉ axes := by
      have hav := torusParam_avoids_axes hw_open
      rintro (h1 | h2) <;> [exact hav.1 h1; exact hav.2 h2]
    exact ⟨S.sites.torusInclusion_mem_interior hp (puncturedTorus_subset_chart hpt),
      (S.sites.torusInclusion_axisCircles hp (puncturedTorus_subset_chart hpt)).not.mpr hax⟩
  have hlam_eq : p1bStep2_rodLambda s_a s_b (1 - ‖u‖) = 1 / 2 :=
    (p1bStep2_rodLambda_eq_half_iff hab).mpr hs_eq
  have hh_val : (l4BodyPush_localizedCirclePow w (radialDirection (complexToEuc2CLE_A8.symm u))).val =
      toComplex (-1) 0 := by
    apply Complex.ext
    · change (circleParam ((w : ℝ) * p1bStep2_rodBeta τ₀)).val.re = -1
      rw [p1bStep2_circleParam_val, show ((2 * π * ((w : ℝ) * p1bStep2_rodBeta τ₀) : ℝ) : ℂ) =
        ((2 * π * (w : ℝ) * p1bStep2_rodBeta τ₀ : ℝ) : ℂ) by congr 1; ring,
        Complex.exp_ofReal_mul_I_re, hcos_eq]
    · change (circleParam ((w : ℝ) * p1bStep2_rodBeta τ₀)).val.im = 0
      rw [p1bStep2_circleParam_val, show ((2 * π * ((w : ℝ) * p1bStep2_rodBeta τ₀) : ℝ) : ℂ) =
        ((2 * π * (w : ℝ) * p1bStep2_rodBeta τ₀ : ℝ) : ℂ) by congr 1; ring,
        Complex.exp_ofReal_mul_I_im, hsin_eq]
  have hc_at : p1bStep2V2_rodCoords w s_a s_b ρ (euc2ProdToEuc4 (u, 0)) = (s_m, 0, 0) := by
    dsimp only [p1bStep2V2_rodCoords]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, p1bStep2_euc2BallDiffeo_zero, map_zero, hlam_eq, hh_val,
      toComplex_re, toComplex_im, p1bStep2_rodUnit_at_hit, hs_eq]
    simp [s_m]
  have hx_eq_rod : Φ_emb (S.parametrization x) = rodCore u := by
    simp only [rodCore, p1bStep2V2_rodSurfaceMap, p1bStep2V2_rodBundleMap, hc_at, x,
      FramedSurface.parametrization, torusParam, w_hit, toComplex_re, toComplex_im,
      euc4ToEuc2Prod_euc2ProdToEuc4]
    congr 1; congr 1
    apply Prod.ext
    · dsimp only [τ₀]; rw [circleParam_argumentLift]
    · apply Complex.ext <;> simp [toComplex]
  refine ⟨hnorm_u, hnorm_lt_rin, x, hx_reg, hx_eq_rod, ?_⟩
  -- Step 3: Prove nonzero oriented transverse sign at `(r_in⁻¹ • u, x)`!
  have hrin_pos : 0 < r_in := by linarith
  set z_hit : Euc2 := r_in⁻¹ • u
  have hz_sc : r_in • z_hit = u := by
    simp [z_hit, smul_smul, mul_inv_cancel₀ hrin_pos.ne']
  have hEq_hit : rodCore (r_in • z_hit) =
      p1bStep2_torusChartMap S Φ_emb p (euc2ProdToEuc4 (complexToEuc2CLE_A8 w_hit, 0)) := by
    rw [hz_sc, ← hx_eq_rod]
    simp [p1bStep2_torusChartMap, FramedSurface.parametrization, x]
  rw [p1bStep2_surfaceOrientedSign4D_torus orient S hW_open hΦ_cd hΦ_inj hΦ_reg hImg_sub
    (fun z => rodCore (r_in • z)) z_hit hp ⟨hw_open, hw_not_punc⟩ hEq_hit]
  rw [neg_ne_zero, manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq_hit]
  -- Prove `IsManifoldTransverseAt 4 (fun z => rodCore (r_in • z)) (fun q => torusChartMap (q, 0)) z_hit w_hit`:
  intro _
  set q₀ : Euc4 := euc2ProdToEuc4 (complexToEuc2CLE_A8 w_hit, 0)
  have htor_src : torusParam (complexToEuc2CLE_A8.symm (euc4ToEuc2Prod q₀).1) ∈ torusChartSource := by
    simp only [q₀, euc4ToEuc2Prod_euc2ProdToEuc4, complexToEuc2CLE_A8.symm_apply_apply]
    exact puncturedTorus_subset_chart (by rw [← puncturedTorus_square]; exact ⟨w_hit, ⟨openUnitSquare_subset hw_open, hw_not_open⟩, rfl⟩)
  have hmemO : (S.sites.torusInclusion p (torusParam (complexToEuc2CLE_A8.symm (euc4ToEuc2Prod q₀).1)),
      complexToEuc2CLE_A8.symm (euc4ToEuc2Prod q₀).2) ∈ O := by
    simp only [q₀, euc4ToEuc2Prod_euc2ProdToEuc4, complexToEuc2CLE_A8.symm_apply_apply, map_zero]
    exact hZ_O ⟨S.sites.torusInclusion_mem_surface hp (puncturedTorus_subset_chart
      (by rw [← puncturedTorus_square]; exact ⟨w_hit, ⟨openUnitSquare_subset hw_open, hw_not_open⟩, rfl⟩)), rfl⟩
  obtain ⟨htcd, htbij⟩ := p1bStep2V2_torusChartMap_contMDiffAt_and_bij S hW_open hΦ_cd hΦ_reg
    hO_open hO_diffeo hO_W hp htor_src hmemO
  -- Local factorization `rodCore (r_in • z) = torusChartMap (L_c z)` near `z_hit`:
  have hrad0 : radialDirection (complexToEuc2CLE_A8.symm u) ≠ circleParam 0 := by
    intro h0
    have := congrArg (argumentLift 0) h0
    rw [argumentLift_circleParam ⟨le_rfl, by norm_num⟩] at this
    linarith [hτ_mem.1]
  let P_pol : Euc2 → ℝ × ℝ := fun y =>
    (1 - ‖y‖, argumentLift 0 (radialDirection (complexToEuc2CLE_A8.symm y)))
  let L_c : Euc2 → Euc4 := fun z =>
    let y := r_in • z
    let c := p1bStep2V2_rodCoords w s_a s_b ρ (euc2ProdToEuc4 (y, 0))
    euc2ProdToEuc4 (mkEuc2 c.1 (P_pol y).2, mkEuc2 c.2.1 c.2.2)
  have hLc_at : L_c z_hit = q₀ := by
    dsimp only [L_c]
    rw [hz_sc, hc_at]
    ext i; fin_cases i <;>
      simp [q₀, w_hit, P_pol, τ₀, euc2ProdToEuc4, c2e_apply, mkEuc2]
  have hEq_Lc : ∀ z, rodCore (r_in • z) = p1bStep2_torusChartMap S Φ_emb p (L_c z) := fun z => by
    simp only [rodCore, p1bStep2V2_rodSurfaceMap, p1bStep2V2_rodBundleMap, p1bStep2_torusChartMap,
      L_c, P_pol, euc4ToEuc2Prod_euc2ProdToEuc4, torusParam, c2e_symm_apply,
      mkEuc2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      toComplex_re, toComplex_im, circleParam_argumentLift]
  have hu_ne : u ≠ 0 := norm_pos_iff.mp (hrlo_pos.trans hu.1)
  obtain ⟨hP_diff, hP_bij⟩ := p1bStep2V2_polar_bij_fderiv hu_ne hrad0
  have hsc_diff : HasFDerivAt (fun z : Euc2 => r_in • z) (r_in • ContinuousLinearMap.id ℝ Euc2) z_hit :=
    (r_in • ContinuousLinearMap.id ℝ Euc2).hasFDerivAt
  have hsc_bij : Function.Bijective (r_in • ContinuousLinearMap.id ℝ Euc2) :=
    ⟨fun _ _ h => smul_right_injective Euc2 hrin_pos.ne' h,
     fun y => ⟨r_in⁻¹ • y, by
       simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, smul_smul,
         mul_inv_cancel₀ hrin_pos.ne', one_smul]⟩⟩
  have hLc_diff : DifferentiableAt ℝ L_c z_hit := by
    have hc_cd : ContDiffAt ℝ ∞ (fun y : Euc2 => p1bStep2V2_rodCoords w s_a s_b ρ (euc2ProdToEuc4 (y, 0))) u :=
      ((p1bStep2V2_rodCoords_contDiffOn w s_a s_b ρ).contDiffAt
        ((isOpen_ne.preimage (continuous_fst.comp continuous_euc4ToEuc2Prod)).mem_nhds
          (by simpa using hu_ne))).comp u
        (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contDiffAt
    have hP2_cd : ContDiffAt ℝ ∞ (fun y : Euc2 => (P_pol y).2) u :=
      ((p1bStep2_radialDirection_smoothAt_euc hu_ne).thenComp (smoothAt_argumentLift hrad0)).contDiffAt
    have hmk_cd : ∀ {f g : Euc2 → ℝ}, ContDiffAt ℝ ∞ f u → ContDiffAt ℝ ∞ g u →
        ContDiffAt ℝ ∞ (fun y => mkEuc2 (f y) (g y)) u := fun hf hg =>
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp u
        (contDiffAt_pi.mpr fun i => by fin_cases i <;> assumption)
    have h1 : ContDiffAt ℝ ∞ (fun y : Euc2 =>
        let c := p1bStep2V2_rodCoords w s_a s_b ρ (euc2ProdToEuc4 (y, 0))
        euc2ProdToEuc4 (mkEuc2 c.1 (P_pol y).2, mkEuc2 c.2.1 c.2.2)) (r_in • z_hit) := by
      rw [hz_sc]
      exact contDiff_euc2ProdToEuc4.contDiffAt.comp u
        ((hmk_cd (contDiff_fst.contDiffAt.comp u hc_cd) hP2_cd).prodMk
          (hmk_cd ((contDiff_fst.comp contDiff_snd).contDiffAt.comp u hc_cd)
            ((contDiff_snd.comp contDiff_snd).contDiffAt.comp u hc_cd)))
    exact (h1.differentiableAt (by simp)).comp z_hit hsc_diff.differentiableAt
  -- Check that the 2nd `Euc2` component of `L_c` has bijective `fderiv` at `z_hit`!
  let G_rod : ℝ × ℝ → ℝ × ℝ := fun q =>
    let ur := p1bStep2_rodUnit (Real.cos (2 * π * (w : ℝ) * p1bStep2_rodBeta q.2))
      (Real.sin (2 * π * (w : ℝ) * p1bStep2_rodBeta q.2))
      (p1bStep2_rodLambda s_a s_b q.1)
    (q.1 * ur.2.1, q.1 * ur.2.2)
  obtain ⟨a_g, b_g, hag_ne, hbg_ne, hG_fd⟩ :=
    p1bStep2_rod_hit_normal_hasFDerivAt hsa_pos hab hx0 hy0
  have hG_bij : Function.Bijective
      ((a_g • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (b_g • ContinuousLinearMap.snd ℝ ℝ ℝ)) := by
    refine ⟨fun x y hxy => ?_, fun y => ⟨(a_g⁻¹ * y.1, b_g⁻¹ * y.2), ?_⟩⟩
    · have h1 := congrArg Prod.fst hxy; have h2 := congrArg Prod.snd hxy
      simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul] at h1 h2
      exact Prod.ext (mul_left_cancel₀ hag_ne h1) (mul_left_cancel₀ hbg_ne h2)
    · ext <;> simp [← mul_assoc, mul_inv_cancel₀ hag_ne, mul_inv_cancel₀ hbg_ne]
  let toE2 : (ℝ × ℝ) ≃L[ℝ] Euc2 :=
    { toFun := fun q => mkEuc2 q.1 q.2
      invFun := fun v => (v 0, v 1)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun v => by ext i; fin_cases i <;> rfl
      map_add' := fun _ _ => by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ => by ext i; fin_cases i <;> rfl
      continuous_toFun := (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
        (continuous_pi fun i => by fin_cases i <;> [exact continuous_fst; exact continuous_snd])
      continuous_invFun := (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).prodMk
        (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1) }
  have hSnd_eq : (fun z : Euc2 => (euc4ToEuc2Prod (L_c z)).2) =
      fun z => toE2 (G_rod (P_pol (r_in • z))) := by
    funext z
    ext i
    have hre : (l4BodyPush_localizedCirclePow w (radialDirection (complexToEuc2CLE_A8.symm (r_in • z)))).val.re =
        Real.cos (2 * π * (w : ℝ) * p1bStep2_rodBeta (P_pol (r_in • z)).2) := by
      change (circleParam ((w : ℝ) * p1bStep2_rodBeta (P_pol (r_in • z)).2)).val.re = _
      rw [p1bStep2_circleParam_val, show ((2 * π * ((w : ℝ) * p1bStep2_rodBeta (P_pol (r_in • z)).2) : ℝ) : ℂ) =
        ((2 * π * (w : ℝ) * p1bStep2_rodBeta (P_pol (r_in • z)).2 : ℝ) : ℂ) by congr 1; ring,
        Complex.exp_ofReal_mul_I_re]
    have him : (l4BodyPush_localizedCirclePow w (radialDirection (complexToEuc2CLE_A8.symm (r_in • z)))).val.im =
        Real.sin (2 * π * (w : ℝ) * p1bStep2_rodBeta (P_pol (r_in • z)).2) := by
      change (circleParam ((w : ℝ) * p1bStep2_rodBeta (P_pol (r_in • z)).2)).val.im = _
      rw [p1bStep2_circleParam_val, show ((2 * π * ((w : ℝ) * p1bStep2_rodBeta (P_pol (r_in • z)).2) : ℝ) : ℂ) =
        ((2 * π * (w : ℝ) * p1bStep2_rodBeta (P_pol (r_in • z)).2 : ℝ) : ℂ) by congr 1; ring,
        Complex.exp_ofReal_mul_I_im]
    dsimp only [L_c, p1bStep2V2_rodCoords, G_rod]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4,
      p1bStep2_euc2BallDiffeo_zero, map_zero, hre, him]
    change (mkEuc2 _ _) i = (mkEuc2 _ _) i
    dsimp only [P_pol]
    fin_cases i <;>
      simp only [mkEuc2, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        PiLp.zero_apply, zero_mul, add_zero]
  let snd4 : Euc4 →L[ℝ] Euc2 :=
    (ContinuousLinearMap.snd ℝ Euc2 Euc2).comp euc2ProdToEuc4CLE_A8.symm.toContinuousLinearMap
  have hSnd_fd_bij : Function.Bijective (snd4.comp (fderiv ℝ L_c z_hit)) := by
    have hcomp1 : HasFDerivAt (fun z => (euc4ToEuc2Prod (L_c z)).2)
        (snd4.comp (fderiv ℝ L_c z_hit)) z_hit :=
      snd4.hasFDerivAt.comp z_hit hLc_diff.hasFDerivAt
    have hcomp2 : HasFDerivAt (fun z => toE2 (G_rod (P_pol (r_in • z))))
        (toE2.toContinuousLinearMap.comp
          ((((a_g • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (b_g • ContinuousLinearMap.snd ℝ ℝ ℝ)).comp
            (fderiv ℝ P_pol u)).comp (r_in • ContinuousLinearMap.id ℝ Euc2))) z_hit := by
      have hP0 : HasFDerivAt P_pol (fderiv ℝ P_pol u) (r_in • z_hit) := by
        rw [hz_sc]; exact hP_diff.hasFDerivAt
      have h1 := hP0.comp z_hit hsc_diff
      have hG0 : HasFDerivAt G_rod
          ((a_g • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (b_g • ContinuousLinearMap.snd ℝ ℝ ℝ))
          (P_pol (r_in • z_hit)) := by
        rw [hz_sc]; exact hG_fd
      have h2 := hG0.comp z_hit h1
      exact toE2.hasFDerivAt.comp z_hit h2
    rw [hSnd_eq] at hcomp1
    rw [hcomp1.unique hcomp2]
    exact toE2.bijective.comp ((hG_bij.comp hP_bij).comp hsc_bij)
  -- Deduce `range (fderiv (e ∘ α)) ⊔ range (fderiv (e ∘ β)) = ⊤`!
  set e := chartAt Euc4 (rodCore (r_in • z_hit))
  have he_eq : e = chartAt Euc4 (p1bStep2_torusChartMap S Φ_emb p q₀) :=
    congrArg (chartAt Euc4) hEq_hit
  have htor_e_diff : DifferentiableAt ℝ (e ∘ p1bStep2_torusChartMap S Φ_emb p) q₀ := by
    rw [he_eq]
    exact (contMDiffAt_iff_contDiffAt.mp
      ((contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds
        (mem_chart_source Euc4 _))).comp _ htcd)).differentiableAt (by simp)
  have htor_e_bij : Function.Bijective (fderiv ℝ (e ∘ p1bStep2_torusChartMap S Φ_emb p) q₀) := by
    rw [he_eq]; exact htbij
  let inl4 : Euc2 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLE_A8.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ Euc2 Euc2)
  have hα_fd : fderiv ℝ (e ∘ fun z => rodCore (r_in • z)) z_hit =
      (fderiv ℝ (e ∘ p1bStep2_torusChartMap S Φ_emb p) q₀).comp (fderiv ℝ L_c z_hit) := by
    have heq : (e ∘ fun z => rodCore (r_in • z)) = (e ∘ p1bStep2_torusChartMap S Φ_emb p) ∘ L_c := by
      funext z; exact congrArg e (hEq_Lc z)
    rw [heq]
    have ht0 : HasFDerivAt (e ∘ p1bStep2_torusChartMap S Φ_emb p)
        (fderiv ℝ (e ∘ p1bStep2_torusChartMap S Φ_emb p) q₀) (L_c z_hit) := by
      rw [hLc_at]; exact htor_e_diff.hasFDerivAt
    exact (ht0.comp z_hit hLc_diff.hasFDerivAt).fderiv
  have hβ_fd : fderiv ℝ (e ∘ fun q => p1bStep2_torusChartMap S Φ_emb p (euc2ProdToEuc4 (q, 0)))
      (complexToEuc2CLE_A8 w_hit) =
      (fderiv ℝ (e ∘ p1bStep2_torusChartMap S Φ_emb p) q₀).comp inl4 := by
    have hshift : HasFDerivAt (fun q : Euc2 => euc2ProdToEuc4 (q, 0)) inl4 (complexToEuc2CLE_A8 w_hit) :=
      inl4.hasFDerivAt
    exact (htor_e_diff.hasFDerivAt.comp (complexToEuc2CLE_A8 w_hit) hshift).fderiv
  rw [eq_top_iff]; intro y _
  obtain ⟨v4, rfl⟩ := htor_e_bij.2 y
  obtain ⟨u_hit, hu_hit⟩ := hSnd_fd_bij.2 (euc4ToEuc2Prod v4).2
  set dL := fderiv ℝ L_c z_hit u_hit
  have h2_eq : (euc4ToEuc2Prod dL).2 = (euc4ToEuc2Prod v4).2 := hu_hit
  let w_tan : Euc2 := (euc4ToEuc2Prod v4).1 - (euc4ToEuc2Prod dL).1
  have hv4_eq : v4 = dL + inl4 w_tan := by
    apply euc2ProdToEuc4CLE_A8.symm.injective
    have hinl : euc2ProdToEuc4CLE_A8.symm (inl4 w_tan) = (w_tan, 0) :=
      euc2ProdToEuc4CLE_A8.symm_apply_apply (w_tan, 0)
    rw [map_add, hinl]
    apply Prod.ext
    · change (euc4ToEuc2Prod v4).1 = (euc4ToEuc2Prod dL).1 + w_tan
      simp [w_tan]
    · change (euc4ToEuc2Prod v4).2 = (euc4ToEuc2Prod dL).2 + 0
      rw [h2_eq, add_zero]
  rw [hv4_eq, map_add]
  refine Submodule.add_mem_sup ?_ ?_
  · exact ⟨u_hit, by rw [hα_fd]; rfl⟩
  · exact ⟨w_tan, by rw [hβ_fd]; rfl⟩

end TransverseHitsV2

#print axioms p1bStep2V2_rodSurfaceMap_smooth_and_reg
#print axioms p1bStep2V2_rodSurfaceMap_normalBlock_at_unit
#print axioms p1bStep2V2_collar_angleLift_from_unit_normalBlock
#print axioms p1bStep2V2_rodSurfaceMap_stage6_hits

end Poincare4DModern.Core
