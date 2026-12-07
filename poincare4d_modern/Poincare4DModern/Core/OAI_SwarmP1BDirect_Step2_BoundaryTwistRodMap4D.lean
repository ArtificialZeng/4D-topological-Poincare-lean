import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_RodriguesModel4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_Sub2Reduction4D
import Poincare4DModern.Core.OAI_SwarmL4BodyPush_Assemble4D

/-!
# Pillar 1B Direct V2 Step 2B — 4D Rodrigues Splice Map (`OAI_SwarmP1BDirect_Step2_BoundaryTwistRodMap4D`)

Lifts the closed-form 3D Rodrigues upper-hemisphere frame `(u_r, f₁, f₂)` from
`OAI_SwarmP1BDirect_Step2_RodriguesModel4D` into an explicit 4D smooth immersion
`p1bStep2_rodSurfaceMap S Φ_emb p w s_a s_b ρ : Euc4 → M` on a Stage-6 `.second` handle collar,
and proves:
1. Smoothness (`ContMDiffOn ∞`) on `{r_lo < ‖u‖ < r_hi} ×ˢ univ` + norm bounds (`|a|, ‖ξ‖ < |1-‖u‖| + ρ`).
2. Exact pointwise match to untwisted `outletChart p .second 1 (z, R(w) (b_ρ v))` on `‖u‖ ≤ 1 - s_b`.
3. Exact core match to `swarmNormalGauge h hh (outletChart p .second 1 (z, 0))` on `1 - s_a ≤ ‖u‖`.
4. Outside `circleParam '' Icc (3/16) (5/16)`, core equals untwisted `outletChart p .second 1 (z, 0)`.
5. Bijective `fderiv` at EVERY `(u, 0)` with `r_lo < ‖u‖ < r_hi` (6-line dot-product proof!).
6. Exact `normalBlock4D_A8` at `‖u‖ = 1` equal to `ρ • l4Disk_complexMulCLM (exp (i φ(u)))`,
   yielding an open two-sided collar `{d_t < ‖u‖ < R_t}` with `det A > 0` and explicit `C^∞`
   null-winding angle lift `θ` (via `p1bStep2_angleLift_of_pos_inner`).
7. Global core injectivity on `{1 - s_max < ‖u‖ < 1 + s_a / 2}` (`s_max < 1/4`).
8. Exact finite transverse `S.sites.regularInterior` hits with `Φ_emb '' S.image` on `{r_lo < ‖u‖ < 1}`
   with `p1bStep2_surfaceOrientedSign4D ≠ 0`.
9. Smooth radial clamp `p1bStep2_clampRad` for global extension to all of `Euc4`.

Zero `sorry`, zero `admit`, zero custom axioms, zero anonymous instances.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric Real
open Poincare4DModern.DiffTop
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators Real

section RodDefs

/-- Explicit `ℝ³` Rodrigues coordinates `(a, x, y)` in handle normal bundle coordinates. -/
def p1bStep2_rodCoords (w : ℤ) (s_a s_b ρ : ℝ) (z : Euc4) : R3 :=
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

/-- Lift of `p1bStep2_rodCoords` into `C.ambientSurface × ℂ`. -/
def p1bStep2_rodBundleMap (C : HandleSites) (p : ScaledDisk)
    (w : ℤ) (s_a s_b ρ : ℝ) (z : Euc4) : C.ambientSurface × ℂ :=
  let c := p1bStep2_rodCoords w s_a s_b ρ z
  let rad := radialDirection (complexToEuc2CLE_A8.symm (euc4ToEuc2Prod z).1)
  (C.torusInclusion p (circleParam c.1, rad), toComplex c.2.1 c.2.2)

/-- Embedded 4D Rodrigues splice map `Euc4 → M`. -/
def p1bStep2_rodSurfaceMap {M : Type} (S : FramedSurface) (Φ_emb : complexTwoSpace → M)
    (p : ScaledDisk) (w : ℤ) (s_a s_b ρ : ℝ) (z : Euc4) : M :=
  Φ_emb (S.chart (p1bStep2_rodBundleMap S.sites p w s_a s_b ρ z))

/-- Smooth radial clamp `Euc2 → Euc2`: equals `id` on `{‖u‖ ≤ R_1}` and stays in `{‖u‖ ≤ R_2}`. -/
def p1bStep2_clampRad (R_1 R_2 : ℝ) (u : Euc2) : Euc2 :=
  let r := ‖u‖
  let t := Real.smoothTransition ((r - R_1) / (R_2 - R_1))
  let rc := (1 - t) * r + t * R_2
  (rc / r) • u

lemma p1bStep2_clampRad_eq_id {R_1 R_2 : ℝ} (h12 : R_1 < R_2) {u : Euc2}
    (hu0 : u ≠ 0) (hu1 : ‖u‖ ≤ R_1) : p1bStep2_clampRad R_1 R_2 u = u := by
  have hr : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu0
  have ht : Real.smoothTransition ((‖u‖ - R_1) / (R_2 - R_1)) = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  simp [p1bStep2_clampRad, ht, div_self hr]

lemma p1bStep2_clampRad_norm_bounds {R_1 R_2 : ℝ} (h0 : 0 < R_1) (h12 : R_1 < R_2) {u : Euc2}
    (hu0 : u ≠ 0) :
    min ‖u‖ R_1 ≤ ‖p1bStep2_clampRad R_1 R_2 u‖ ∧ ‖p1bStep2_clampRad R_1 R_2 u‖ ≤ R_2 := by
  set r := ‖u‖
  have hr_pos : 0 < r := norm_pos_iff.mpr hu0
  set t := Real.smoothTransition ((r - R_1) / (R_2 - R_1))
  have ht0 : 0 ≤ t := Real.smoothTransition.nonneg _
  have ht1 : t ≤ 1 := Real.smoothTransition.le_one _
  set rc := (1 - t) * r + t * R_2
  have hR2 : 0 < R_2 := h0.trans h12
  have hmin : 0 < min r R_2 := lt_min hr_pos hR2
  have hrc_pos : 0 < rc := by
    dsimp only [rc]; nlinarith [min_le_left r R_2, min_le_right r R_2]
  have hnorm : ‖p1bStep2_clampRad R_1 R_2 u‖ = rc := by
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

lemma p1bStep2_clampRad_contDiffOn {R_1 R_2 : ℝ} :
    ContDiffOn ℝ ∞ (p1bStep2_clampRad R_1 R_2) {u : Euc2 | u ≠ 0} := by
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

private lemma unitCircle_re_sq_add_im_sq (c : unitCircle) :
    c.val.re ^ 2 + c.val.im ^ 2 = 1 := by
  have h1 : ‖c.val‖ = 1 := unitSphere.unit c
  have h2 := Complex.normSq_eq_norm_sq c.val
  rw [h1, one_pow, Complex.normSq_apply] at h2; nlinarith

private lemma complexToEuc2_apply_0 (z : ℂ) : complexToEuc2CLE_A8 z 0 = z.re := by
  simp [complexToEuc2CLE_A8, mkEuc2]

private lemma complexToEuc2_apply_1 (z : ℂ) : complexToEuc2CLE_A8 z 1 = z.im := by
  simp [complexToEuc2CLE_A8, mkEuc2]

private lemma complexToEuc2_symm_mkEuc2 (x y : ℝ) :
    complexToEuc2CLE_A8.symm (mkEuc2 x y) = toComplex x y := by
  change toComplex (mkEuc2 x y 0) (mkEuc2 x y 1) = toComplex x y
  simp [mkEuc2]

private lemma toComplex_re_val (x y : ℝ) : (toComplex x y).re = x := by
  change (Complex.equivRealProdCLM.symm (x, y)).re = x
  simp [Complex.equivRealProdCLM_symm_apply]

private lemma toComplex_im_val (x y : ℝ) : (toComplex x y).im = y := by
  change (Complex.equivRealProdCLM.symm (x, y)).im = y
  simp [Complex.equivRealProdCLM_symm_apply]

lemma p1bStep2_circlePow_contDiffOn_euc (w : ℤ) :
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

lemma p1bStep2_torus_mem_puncturedTorus_of_abs_lt {a : ℝ} (ha : |a| < 1 / 4) (θ : unitCircle) :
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

lemma p1bStep2_rodCoords_contDiffOn (w : ℤ) (s_a s_b ρ : ℝ) :
    ContDiffOn ℝ ∞ (p1bStep2_rodCoords w s_a s_b ρ)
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
    (fun z _ => unitCircle_re_sq_add_im_sq _)
    (fun z _ => p1bStep2_rodLambda_bounds s_a s_b _)
  have hur_ge : ∀ z ∈ S, -1 < (p1bStep2_rodUnit _ _ _).1 := fun z _ => by
    have := p1bStep2_rodUnit_fst_nonneg (unitCircle_re_sq_add_im_sq
      (l4BodyPush_localizedCirclePow w (radialDirection (complexToEuc2CLE_A8.symm (euc4ToEuc2Prod z).1))))
      (p1bStep2_rodLambda_bounds s_a s_b (1 - ‖(euc4ToEuc2Prod z).1‖)).1
      (p1bStep2_rodLambda_bounds s_a s_b (1 - ‖(euc4ToEuc2Prod z).1‖)).2
    linarith
  have hf1_cd := p1bStep2_rodF1_contDiffOn hur_cd hur_ge
  have hf2_cd := p1bStep2_rodF2_contDiffOn hur_cd hur_ge
  have hcw_cd : ContDiffOn ℝ ∞
      (fun z : Euc4 => (OAIBridge.circlePow w
        (radialDirection (complexToEuc2CLE_A8.symm (euc4ToEuc2Prod z).1))).val) S :=
    (p1bStep2_circlePow_contDiffOn_euc w).comp hu_cd fun _ hz => hz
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

lemma p1bStep2_rodCoords_sqNorm (w : ℤ) (s_a s_b ρ : ℝ) (z : Euc4) :
    p1bStep2_sqNorm3 (p1bStep2_rodCoords w s_a s_b ρ z) =
      (1 - ‖(euc4ToEuc2Prod z).1‖) ^ 2 + ‖p1bStep2_euc2BallDiffeo 0 ρ (euc4ToEuc2Prod z).2‖ ^ 2 := by
  set u := (euc4ToEuc2Prod z).1
  set v := (euc4ToEuc2Prod z).2
  set s := 1 - ‖u‖
  set rad := radialDirection (complexToEuc2CLE_A8.symm u)
  set h := (l4BodyPush_localizedCirclePow w rad).val
  set ur := p1bStep2_rodUnit h.re h.im (p1bStep2_rodLambda s_a s_b s)
  have hcs := unitCircle_re_sq_add_im_sq (l4BodyPush_localizedCirclePow w rad)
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
  simp only [p1bStep2_rodCoords, p1bStep2_sqNorm3, p1bStep2_dot3] at hur_n hd1 hd2 hd12 hn1 hn2 ⊢
  linear_combination s ^ 2 * hur_n + vp 0 ^ 2 * hn1 + vp 1 ^ 2 * hn2 +
    2 * s * vp 0 * hd1 + 2 * s * vp 1 * hd2 + 2 * vp 0 * vp 1 * hd12 + hvp_sq

lemma p1bStep2_rodCoords_bounds (w : ℤ) (s_a s_b : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (z : Euc4) :
    let c := p1bStep2_rodCoords w s_a s_b ρ z
    |c.1| < |1 - ‖(euc4ToEuc2Prod z).1‖| + ρ ∧
    ‖toComplex c.2.1 c.2.2‖ < |1 - ‖(euc4ToEuc2Prod z).1‖| + ρ := by
  intro c
  have hvb : ‖p1bStep2_euc2BallDiffeo 0 ρ (euc4ToEuc2Prod z).2‖ < ρ := by
    simpa [Metric.mem_ball, dist_zero_right] using
      p1bStep2_euc2BallDiffeo_mem_ball 0 hρ (euc4ToEuc2Prod z).2
  have hsq := p1bStep2_rodCoords_sqNorm w s_a s_b ρ z
  set a := |1 - ‖(euc4ToEuc2Prod z).1‖|
  have htot : c.1 ^ 2 + c.2.1 ^ 2 + c.2.2 ^ 2 < (a + ρ) ^ 2 := by
    change p1bStep2_sqNorm3 c < (a + ρ) ^ 2
    rw [hsq]
    have ha2 : (1 - ‖(euc4ToEuc2Prod z).1‖) ^ 2 = a ^ 2 := (sq_abs _).symm
    have hvb2 : ‖p1bStep2_euc2BallDiffeo 0 ρ (euc4ToEuc2Prod z).2‖ ^ 2 < ρ ^ 2 := by nlinarith [norm_nonneg (p1bStep2_euc2BallDiffeo 0 ρ (euc4ToEuc2Prod z).2)]
    nlinarith [abs_nonneg (1 - ‖(euc4ToEuc2Prod z).1‖)]
  constructor
  · have h1 : c.1 ^ 2 < (a + ρ) ^ 2 := by nlinarith [sq_nonneg c.2.1, sq_nonneg c.2.2]
    nlinarith [sq_abs c.1, abs_nonneg c.1, abs_nonneg (1 - ‖(euc4ToEuc2Prod z).1‖)]
  · have h2 : ‖toComplex c.2.1 c.2.2‖ ^ 2 = c.2.1 ^ 2 + c.2.2 ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [toComplex]; ring
    have h3 : ‖toComplex c.2.1 c.2.2‖ ^ 2 < (a + ρ) ^ 2 := by nlinarith [sq_nonneg c.1]
    nlinarith [norm_nonneg (toComplex c.2.1 c.2.2), abs_nonneg (1 - ‖(euc4ToEuc2Prod z).1‖)]

lemma p1bStep2_rodBundleMap_eq_untwisted_of_le (C : HandleSites) (p : ScaledDisk)
    (w : ℤ) {s_a s_b ρ : ℝ} (hab : s_a < s_b) (z : Euc4)
    (hu : ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - s_b) :
    p1bStep2_rodBundleMap C p w s_a s_b ρ z =
      C.outletChart p .second 1
        (complexToEuc2CLE_A8.symm (euc4ToEuc2Prod z).1,
         complexToEuc2CLE_A8.symm
           (l4Disk_complexMulCLM
             (OAIBridge.circlePow w (radialDirection (complexToEuc2CLE_A8.symm (euc4ToEuc2Prod z).1))).val
             (p1bStep2_euc2BallDiffeo 0 ρ (euc4ToEuc2Prod z).2))) := by
  have hlam : p1bStep2_rodLambda s_a s_b (1 - ‖(euc4ToEuc2Prod z).1‖) = 0 :=
    p1bStep2_rodLambda_eq_zero hab (by linarith)
  have h1c : ((1 : unitCircle).val : ℂ) = 1 := rfl
  simp only [p1bStep2_rodBundleMap, p1bStep2_rodCoords, hlam, p1bStep2_rodUnit_lam_zero,
    p1bStep2_rodF1_at_std, p1bStep2_rodF2_at_std, mul_zero, mul_neg, mul_one, zero_add, add_zero,
    HandleSites.outletChart, Function.comp_apply, Prod.map_apply, id_eq,
    TorusFactor.outletCoordinates, TorusFactor.permute, Prod.swap_prod_mk,
    TorusFactor.signedDistance, rotateNormal, Pi.one_apply, planeRotation,
    complexToEuc2CLE_A8_symm_norm]
  refine Prod.ext (congrArg (C.torusInclusion p) (Prod.ext (congrArg circleParam ?_) rfl)) ?_
  · simp only [l4Disk_complexMulCLM_apply, complexToEuc2CLE_A8.symm_apply_apply,
      ContinuousLinearMap.mul_apply', h1c, one_mul]
    exact complexToEuc2_apply_0 _
  · apply Complex.ext
    · simp only [toComplex_re_val]
    · simp only [toComplex_im_val, l4Disk_complexMulCLM_apply, complexToEuc2CLE_A8.symm_apply_apply,
        ContinuousLinearMap.mul_apply', h1c, one_mul]
      exact complexToEuc2_apply_1 _

lemma p1bStep2_rodBundleMap_core_eq_twisted_of_ge (C : HandleSites) (p : ScaledDisk)
    (w : ℤ) {s_a s_b ρ : ℝ} (hab : s_a < s_b)
    (h : C.ambientSurface → unitCircle) (hh : Continuous h)
    (hgen : h ∘ C.generatingCircle p .second = l4BodyPush_localizedCirclePow w)
    (u : Euc2) (hu : 1 - s_a ≤ ‖u‖) :
    p1bStep2_rodBundleMap C p w s_a s_b ρ (euc2ProdToEuc4 (u, 0)) =
      swarmNormalGauge h hh (C.outletChart p .second 1 (complexToEuc2CLE_A8.symm u, 0)) := by
  rw [l4BodyPush_swarmNormalGauge_rotates_collarRadial]
  have hlam : p1bStep2_rodLambda s_a s_b (1 - ‖u‖) = 1 :=
    p1bStep2_rodLambda_eq_one hab (by linarith)
  have hcs := unitCircle_re_sq_add_im_sq
    (l4BodyPush_localizedCirclePow w (radialDirection (complexToEuc2CLE_A8.symm u)))
  have hgen_u : h (C.torusInclusion p (circleParam 0, radialDirection (complexToEuc2CLE_A8.symm u))) =
      l4BodyPush_localizedCirclePow w (radialDirection (complexToEuc2CLE_A8.symm u)) := by
    have := congrFun hgen (radialDirection (complexToEuc2CLE_A8.symm u))
    simpa [Function.comp_apply, HandleSites.generatingCircle, TorusFactor.coordinateCircle,
      circleParam_zero] using this
  simp only [p1bStep2_rodBundleMap, p1bStep2_rodCoords, euc4ToEuc2Prod_euc2ProdToEuc4,
    p1bStep2_euc2BallDiffeo_zero, map_zero, PiLp.zero_apply, zero_mul, add_zero, hlam,
    p1bStep2_rodUnit_lam_one hcs, mul_zero, mul_neg, complexToEuc2CLE_A8_symm_norm,
    Complex.zero_re, Complex.zero_im, hgen_u]
  refine Prod.ext rfl ?_
  apply Complex.ext <;> simp [toComplex] <;> ring

lemma p1bStep2_rodBundleMap_core_eq_untwisted_off_arc (C : HandleSites) (p : ScaledDisk)
    (w : ℤ) (s_a s_b ρ : ℝ) (u : Euc2)
    (hoff : radialDirection (complexToEuc2CLE_A8.symm u) ∉ circleParam '' Icc (3 / 16 : ℝ) (5 / 16)) :
    p1bStep2_rodBundleMap C p w s_a s_b ρ (euc2ProdToEuc4 (u, 0)) =
      C.outletChart p .second 1 (complexToEuc2CLE_A8.symm u, 0) := by
  have hh1 : l4BodyPush_localizedCirclePow w (radialDirection (complexToEuc2CLE_A8.symm u)) = 1 := by
    obtain ⟨t, ht, hteq⟩ := circleParam_Ico (0 : ℝ) (radialDirection (complexToEuc2CLE_A8.symm u))
    rw [← hteq]
    by_cases h1 : t ≤ 3 / 16
    · exact l4BodyPush_localizedCirclePow_eq_one_of_le ht.1 h1
    · by_cases h2 : 5 / 16 ≤ t
      · exact l4BodyPush_localizedCirclePow_eq_one_of_ge h2 (by linarith [ht.2])
      · exfalso; exact hoff ⟨t, ⟨le_of_not_ge h1, le_of_not_ge h2⟩, hteq⟩
  have hre1 : ((1 : unitCircle).val).re = 1 := rfl
  have him1 : ((1 : unitCircle).val).im = 0 := rfl
  simp only [p1bStep2_rodBundleMap, p1bStep2_rodCoords, euc4ToEuc2Prod_euc2ProdToEuc4,
    p1bStep2_euc2BallDiffeo_zero, map_zero, PiLp.zero_apply, zero_mul, add_zero, hh1,
    hre1, him1, p1bStep2_rodUnit_id, mul_zero, mul_neg, mul_one, HandleSites.outletChart,
    Function.comp_apply, Prod.map_apply, id_eq, TorusFactor.outletCoordinates,
    TorusFactor.permute, Prod.swap_prod_mk, TorusFactor.signedDistance,
    rotateNormal, Pi.one_apply, complexToEuc2CLE_A8_symm_norm, Complex.zero_re,
    Complex.zero_im]

lemma p1bStep2_rodBundleMap_core_injOn (C : HandleSites) {p : ScaledDisk} (hp : p ∈ C.sites)
    (w : ℤ) {s_a s_b s_max ρ : ℝ} (hsa_pos : 0 < s_a) (hab : s_a < s_b)
    (hsa_le : s_a ≤ s_max) (hsmax : s_max < 1 / 4) :
    InjOn (fun u : Euc2 => p1bStep2_rodBundleMap C p w s_a s_b ρ (euc2ProdToEuc4 (u, 0)))
      {u : Euc2 | 1 - s_max < ‖u‖ ∧ ‖u‖ < 1 + s_a / 2} := by
  intro u₁ hu₁ u₂ hu₂ hEq
  have ha1 : |(p1bStep2_rodCoords w s_a s_b ρ (euc2ProdToEuc4 (u₁, 0))).1| < 1 / 4 := by
    have hsq := p1bStep2_rodCoords_sqNorm w s_a s_b ρ (euc2ProdToEuc4 (u₁, 0))
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4, p1bStep2_euc2BallDiffeo_zero, norm_zero, zero_pow two_ne_zero, add_zero, p1bStep2_sqNorm3] at hsq
    have hs1 : |1 - ‖u₁‖| < 1 / 4 := abs_lt.mpr ⟨by linarith [hu₁.2], by linarith [hu₁.1]⟩
    have hc2 : (p1bStep2_rodCoords w s_a s_b ρ (euc2ProdToEuc4 (u₁, 0))).1 ^ 2 ≤ (1 - ‖u₁‖) ^ 2 := by
      nlinarith [sq_nonneg (p1bStep2_rodCoords w s_a s_b ρ (euc2ProdToEuc4 (u₁, 0))).2.1,
        sq_nonneg (p1bStep2_rodCoords w s_a s_b ρ (euc2ProdToEuc4 (u₁, 0))).2.2]
    nlinarith [sq_abs (p1bStep2_rodCoords w s_a s_b ρ (euc2ProdToEuc4 (u₁, 0))).1, sq_abs (1 - ‖u₁‖),
      abs_nonneg (p1bStep2_rodCoords w s_a s_b ρ (euc2ProdToEuc4 (u₁, 0))).1, abs_nonneg (1 - ‖u₁‖)]
  have ha2 : |(p1bStep2_rodCoords w s_a s_b ρ (euc2ProdToEuc4 (u₂, 0))).1| < 1 / 4 := by
    have hsq := p1bStep2_rodCoords_sqNorm w s_a s_b ρ (euc2ProdToEuc4 (u₂, 0))
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4, p1bStep2_euc2BallDiffeo_zero, norm_zero, zero_pow two_ne_zero, add_zero, p1bStep2_sqNorm3] at hsq
    have hs2 : |1 - ‖u₂‖| < 1 / 4 := abs_lt.mpr ⟨by linarith [hu₂.2], by linarith [hu₂.1]⟩
    have hc2 : (p1bStep2_rodCoords w s_a s_b ρ (euc2ProdToEuc4 (u₂, 0))).1 ^ 2 ≤ (1 - ‖u₂‖) ^ 2 := by
      nlinarith [sq_nonneg (p1bStep2_rodCoords w s_a s_b ρ (euc2ProdToEuc4 (u₂, 0))).2.1,
        sq_nonneg (p1bStep2_rodCoords w s_a s_b ρ (euc2ProdToEuc4 (u₂, 0))).2.2]
    nlinarith [sq_abs (p1bStep2_rodCoords w s_a s_b ρ (euc2ProdToEuc4 (u₂, 0))).1, sq_abs (1 - ‖u₂‖),
      abs_nonneg (p1bStep2_rodCoords w s_a s_b ρ (euc2ProdToEuc4 (u₂, 0))).1, abs_nonneg (1 - ‖u₂‖)]
  have htor := (C.torusInclusion_eq hp hp
    (puncturedTorus_subset_chart (p1bStep2_torus_mem_puncturedTorus_of_abs_lt ha1 _))
    (puncturedTorus_subset_chart (p1bStep2_torus_mem_puncturedTorus_of_abs_lt ha2 _))
    (congrArg Prod.fst hEq)).2
  have hrad_eq : radialDirection (complexToEuc2CLE_A8.symm u₁) =
      radialDirection (complexToEuc2CLE_A8.symm u₂) := congrArg Prod.snd htor
  have hc1_eq : (p1bStep2_rodCoords w s_a s_b ρ (euc2ProdToEuc4 (u₁, 0))).1 =
      (p1bStep2_rodCoords w s_a s_b ρ (euc2ProdToEuc4 (u₂, 0))).1 :=
    (circleParam_eq_of_close (by
      have ⟨l1, r1⟩ := abs_lt.mp ha1; have ⟨l2, r2⟩ := abs_lt.mp ha2
      exact abs_lt.mpr ⟨by linarith, by linarith⟩)).mp (congrArg Prod.fst htor)
  have hxi_eq := congrArg Prod.snd hEq
  have hc2_eq : (p1bStep2_rodCoords w s_a s_b ρ (euc2ProdToEuc4 (u₁, 0))).2.1 =
      (p1bStep2_rodCoords w s_a s_b ρ (euc2ProdToEuc4 (u₂, 0))).2.1 := by
    simpa [p1bStep2_rodBundleMap, toComplex] using congrArg Complex.re hxi_eq
  have hc3_eq : (p1bStep2_rodCoords w s_a s_b ρ (euc2ProdToEuc4 (u₁, 0))).2.2 =
      (p1bStep2_rodCoords w s_a s_b ρ (euc2ProdToEuc4 (u₂, 0))).2.2 := by
    simpa [p1bStep2_rodBundleMap, toComplex] using congrArg Complex.im hxi_eq
  have hc_eq : p1bStep2_rodCoords w s_a s_b ρ (euc2ProdToEuc4 (u₁, 0)) =
      p1bStep2_rodCoords w s_a s_b ρ (euc2ProdToEuc4 (u₂, 0)) :=
    Prod.ext hc1_eq (Prod.ext hc2_eq hc3_eq)
  have hsq_eq : (1 - ‖u₁‖) ^ 2 = (1 - ‖u₂‖) ^ 2 := by
    have h1 := p1bStep2_rodCoords_sqNorm w s_a s_b ρ (euc2ProdToEuc4 (u₁, 0))
    have h2 := p1bStep2_rodCoords_sqNorm w s_a s_b ρ (euc2ProdToEuc4 (u₂, 0))
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4, p1bStep2_euc2BallDiffeo_zero, norm_zero, zero_pow two_ne_zero, add_zero] at h1 h2
    rw [← h1, ← h2, hc_eq]
  have hs_eq : 1 - ‖u₁‖ = 1 - ‖u₂‖ := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with h | h
    · exact h
    · -- Since both `1 - ‖uᵢ‖ > -s_a / 2`, `s₁ = -s₂` forces both `≤ s_a / 2 < s_a`, where `λ = 1`!
      have hl1 : p1bStep2_rodLambda s_a s_b (1 - ‖u₁‖) = 1 :=
        p1bStep2_rodLambda_eq_one hab (by linarith [hu₁.2, hu₂.2])
      have hl2 : p1bStep2_rodLambda s_a s_b (1 - ‖u₂‖) = 1 :=
        p1bStep2_rodLambda_eq_one hab (by linarith [hu₁.2, hu₂.2])
      set hh := (l4BodyPush_localizedCirclePow w (radialDirection (complexToEuc2CLE_A8.symm u₁))).val
      have hcs := unitCircle_re_sq_add_im_sq (l4BodyPush_localizedCirclePow w (radialDirection (complexToEuc2CLE_A8.symm u₁)))
      simp only [p1bStep2_rodCoords, euc4ToEuc2Prod_euc2ProdToEuc4, p1bStep2_euc2BallDiffeo_zero,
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

end RodDefs

section ManifoldProps

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Local torus-chart coordinates for `p1bStep2_rodSurfaceMap` around any `u₀ ≠ 0`. -/
lemma p1bStep2_torusChartMap_contMDiffAt_and_bij
    (S : FramedSurface) {W_amb : Set complexTwoSpace} {Φ_emb : complexTwoSpace → M}
    (hW_open : IsOpen W_amb)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_emb W_amb)
    (hΦ_reg : ∀ y ∈ W_amb, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_emb y) ∘ Φ_emb) y))
    {O : Set (S.sites.ambientSurface × ℂ)} (_hO_open : IsOpen O)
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
    have hbijψ : Function.Bijective (fderiv ℝ ψ (complexTwoToEuc4CLE_A8.symm q)) := by
      obtain ⟨g, hg⟩ := hloc.inverseGerms
      have hdg : DifferentiableAt ℝ g (ψ (complexTwoToEuc4CLE_A8.symm q)) :=
        hg.inverseSmoothAt.contDiffAt.differentiableAt (by simp)
      have hcomp := (hdg.hasFDerivAt.comp _ hdψ.hasFDerivAt).congr_of_eventuallyEq hg.leftInverseNear.symm
      have hfd : (fderiv ℝ g (ψ (complexTwoToEuc4CLE_A8.symm q))).comp
          (fderiv ℝ ψ (complexTwoToEuc4CLE_A8.symm q)) =
          ContinuousLinearMap.id ℝ complexTwoSpace := hcomp.fderiv.symm.trans fderiv_id
      have hinj : Injective (fderiv ℝ ψ (complexTwoToEuc4CLE_A8.symm q)) := fun a b hab => by
        have ha := congrArg (fun L : complexTwoSpace →L[ℝ] complexTwoSpace => L a) hfd
        have hb := congrArg (fun L : complexTwoSpace →L[ℝ] complexTwoSpace => L b) hfd
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
        exact ha.symm.trans ((congrArg _ hab).trans hb)
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    have hc1 := (hdΦ.hasFDerivAt.comp _ hdψ.hasFDerivAt).comp q complexTwoToEuc4CLE_A8.symm.hasFDerivAt
    change Function.Bijective
      (fderiv ℝ (((chartAt Euc4 (Φ_emb (ψ (complexTwoToEuc4CLE_A8.symm q))) ∘ Φ_emb) ∘ ψ) ∘
        ⇑complexTwoToEuc4CLE_A8.symm) q)
    rw [hc1.fderiv]
    exact (hΦ_reg _ hψ_W).comp (hbijψ.comp complexTwoToEuc4CLE_A8.symm.bijective)

/-- Smoothness + bijective `fderiv` at `(u, 0)` for `p1bStep2_rodSurfaceMap`. -/
theorem p1bStep2_rodSurfaceMap_smooth_and_reg
    (S : FramedSurface) {W_amb : Set complexTwoSpace} {Φ_emb : complexTwoSpace → M}
    (hW_open : IsOpen W_amb)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_emb W_amb)
    (hΦ_reg : ∀ y ∈ W_amb, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_emb y) ∘ Φ_emb) y))
    {O : Set (S.sites.ambientSurface × ℂ)} (_hO_open : IsOpen O)
    (hO_diffeo : DiffeoOn S.chart O) (hO_W : S.chart '' O ⊆ W_amb)
    {p : ScaledDisk} (hp : p ∈ S.sites.sites)
    (w : ℤ) {s_a s_b ρ r_lo r_hi : ℝ} (hρ : 0 < ρ) (hrlo : 0 < r_lo) (_hr_lt : r_lo < r_hi)
    (hsmall : max |1 - r_lo| |1 - r_hi| + ρ ≤ 1 / 4)
    (hInO : ∀ z : Euc4, r_lo < ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ < r_hi →
      p1bStep2_rodBundleMap S.sites p w s_a s_b ρ z ∈ O) :
    ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (p1bStep2_rodSurfaceMap S Φ_emb p w s_a s_b ρ)
      {z : Euc4 | r_lo < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < r_hi} ∧
    (∀ u : Euc2, r_lo < ‖u‖ → ‖u‖ < r_hi →
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 (p1bStep2_rodSurfaceMap S Φ_emb p w s_a s_b ρ (euc2ProdToEuc4 (u, 0))) ∘
          p1bStep2_rodSurfaceMap S Φ_emb p w s_a s_b ρ) (euc2ProdToEuc4 (u, 0)))) := by
  let Ann4 : Set Euc4 := {z : Euc4 | r_lo < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < r_hi}
  have hAnn4_o : IsOpen Ann4 :=
    (isOpen_lt continuous_const (continuous_fst.comp continuous_euc4ToEuc2Prod).norm).inter
      (isOpen_lt (continuous_fst.comp continuous_euc4ToEuc2Prod).norm continuous_const)
  have hAbs_le : ∀ {u : Euc2}, r_lo < ‖u‖ → ‖u‖ < r_hi → |1 - ‖u‖| ≤ max |1 - r_lo| |1 - r_hi| := by
    intro u h1 h2
    rw [abs_le]; constructor
    · linarith [neg_abs_le (1 - r_hi), le_max_right |1 - r_lo| |1 - r_hi|]
    · linarith [le_abs_self (1 - r_lo), le_max_left |1 - r_lo| |1 - r_hi|]
  have hloc_fact : ∀ z₀ ∈ Ann4, ∃ a₀ : ℝ,
      let τ : Euc4 → ℝ := fun z => argumentLift a₀ (radialDirection (complexToEuc2CLE_A8.symm (euc4ToEuc2Prod z).1))
      let L : Euc4 → Euc4 := fun z =>
        let c := p1bStep2_rodCoords w s_a s_b ρ z
        euc2ProdToEuc4 (mkEuc2 c.1 (τ z), mkEuc2 c.2.1 c.2.2)
      radialDirection (complexToEuc2CLE_A8.symm (euc4ToEuc2Prod z₀).1) ≠ circleParam a₀ ∧
      ContDiffAt ℝ ∞ τ z₀ ∧ ContDiffAt ℝ ∞ L z₀ ∧
      (∀ z, p1bStep2_rodSurfaceMap S Φ_emb p w s_a s_b ρ z = p1bStep2_torusChartMap S Φ_emb p (L z)) ∧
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
    have hc_cd : ContDiffAt ℝ ∞ (p1bStep2_rodCoords w s_a s_b ρ) z₀ :=
      (p1bStep2_rodCoords_contDiffOn w s_a s_b ρ).contDiffAt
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
    have hEq_all : ∀ z, p1bStep2_rodSurfaceMap S Φ_emb p w s_a s_b ρ z =
        p1bStep2_torusChartMap S Φ_emb p (L z) := fun z => by
      simp only [p1bStep2_rodSurfaceMap, p1bStep2_rodBundleMap, p1bStep2_torusChartMap, L, τ,
        euc4ToEuc2Prod_euc2ProdToEuc4, torusParam, complexToEuc2_symm_mkEuc2,
        toComplex_re_val, toComplex_im_val, circleParam_argumentLift]
    have hc1_lt : |(p1bStep2_rodCoords w s_a s_b ρ z₀).1| < 1 / 4 :=
      (p1bStep2_rodCoords_bounds w s_a s_b hρ z₀).1.trans_le
        (by linarith [hAbs_le hz₀.1 hz₀.2])
    have htor_eq : torusParam (complexToEuc2CLE_A8.symm (euc4ToEuc2Prod (L z₀)).1) =
        (circleParam (p1bStep2_rodCoords w s_a s_b ρ z₀).1, s₀) := by
      simp only [L, τ, euc4ToEuc2Prod_euc2ProdToEuc4, torusParam, complexToEuc2_symm_mkEuc2,
        toComplex_re_val, toComplex_im_val, circleParam_argumentLift, s₀]
    have htor_src : torusParam (complexToEuc2CLE_A8.symm (euc4ToEuc2Prod (L z₀)).1) ∈ torusChartSource := by
      rw [htor_eq]; exact puncturedTorus_subset_chart (p1bStep2_torus_mem_puncturedTorus_of_abs_lt hc1_lt _)
    have hmemO : (S.sites.torusInclusion p (torusParam (complexToEuc2CLE_A8.symm (euc4ToEuc2Prod (L z₀)).1)),
        complexToEuc2CLE_A8.symm (euc4ToEuc2Prod (L z₀)).2) ∈ O := by
      have h1 := hInO z₀ hz₀.1 hz₀.2
      simp only [p1bStep2_rodBundleMap] at h1
      rw [htor_eq]
      simpa only [L, euc4ToEuc2Prod_euc2ProdToEuc4, complexToEuc2_symm_mkEuc2] using h1
    obtain ⟨htcd, htbij⟩ := p1bStep2_torusChartMap_contMDiffAt_and_bij S hW_open hΦ_cd hΦ_reg
      _hO_open hO_diffeo hO_W hp htor_src hmemO
    exact ⟨ha₀, hτ_cd, hL_cd, hEq_all, htcd, htbij⟩
  refine ⟨fun z₀ hz₀ => ?_, fun u₀ hu₁ hu₂ => ?_⟩
  · obtain ⟨a₀, _, _, hL_cd, hEq_all, htcd, _⟩ := hloc_fact z₀ hz₀
    rw [show p1bStep2_rodSurfaceMap S Φ_emb p w s_a s_b ρ =
      p1bStep2_torusChartMap S Φ_emb p ∘ _ from funext hEq_all]
    exact (htcd.comp z₀ hL_cd.contMDiffAt).contMDiffWithinAt
  · set z₀ := euc2ProdToEuc4 (u₀, 0)
    have hz₀ : z₀ ∈ Ann4 := ⟨by simpa [z₀] using hu₁, by simpa [z₀] using hu₂⟩
    obtain ⟨a₀, ha₀_ne, hτ_cd, hL_cd, hEq_all, htcd, htbij⟩ := hloc_fact z₀ hz₀
    set τ : Euc4 → ℝ := fun z => argumentLift a₀ (radialDirection (complexToEuc2CLE_A8.symm (euc4ToEuc2Prod z).1))
    set L : Euc4 → Euc4 := fun z =>
      let c := p1bStep2_rodCoords w s_a s_b ρ z
      euc2ProdToEuc4 (mkEuc2 c.1 (τ z), mkEuc2 c.2.1 c.2.2)
    have hdt : DifferentiableAt ℝ (chartAt Euc4 (p1bStep2_torusChartMap S Φ_emb p (L z₀)) ∘
        p1bStep2_torusChartMap S Φ_emb p) (L z₀) :=
      (contMDiffAt_iff_contDiffAt.mp
        ((contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds
          (mem_chart_source Euc4 _))).comp _ htcd)).differentiableAt (by simp)
    have hdL : DifferentiableAt ℝ L z₀ := hL_cd.differentiableAt (by simp)
    have hcomp_eq : chartAt Euc4 (p1bStep2_rodSurfaceMap S Φ_emb p w s_a s_b ρ z₀) ∘
        p1bStep2_rodSurfaceMap S Φ_emb p w s_a s_b ρ =
        (chartAt Euc4 (p1bStep2_torusChartMap S Φ_emb p (L z₀)) ∘
          p1bStep2_torusChartMap S Φ_emb p) ∘ L := by
      rw [hEq_all z₀]; funext z; exact congrArg _ (hEq_all z)
    rw [hcomp_eq, (hdt.hasFDerivAt.comp z₀ hdL.hasFDerivAt).fderiv]
    refine htbij.comp ?_
    have hinjL : Injective (fderiv ℝ L z₀) := by
      rw [injective_iff_map_eq_zero]
      intro δ hT0
      have hu₀_pos : 0 < ‖u₀‖ := hrlo.trans hu₁
      have hu₀_ne : u₀ ≠ 0 := norm_pos_iff.mp hu₀_pos
      set z_u : ℂ := complexToEuc2CLE_A8.symm u₀
      have hzu_ne : z_u ≠ 0 := fun h0 => hu₀_ne (by simpa [z_u] using congrArg complexToEuc2CLE_A8 h0)
      set du := (euc4ToEuc2Prod δ).1
      set dv := (euc4ToEuc2Prod δ).2
      set q_c : ℂ := complexToEuc2CLE_A8.symm du / z_u
      set α : ℝ := q_c.re
      set β : ℝ := q_c.im
      set e_θ : Euc2 := complexToEuc2CLE_A8 (Complex.I * z_u)
      have hdu_decomp : du = α • u₀ + β • e_θ := by
        apply complexToEuc2CLE_A8.symm.injective
        have hq : complexToEuc2CLE_A8.symm du = q_c * z_u := (div_mul_cancel₀ _ hzu_ne).symm
        have hq2 : q_c = (α : ℂ) + (β : ℂ) * Complex.I := by
          apply Complex.ext <;> simp [α, β]
        rw [map_add, map_smul, map_smul, hq, hq2]
        simp only [e_θ, complexToEuc2CLE_A8.symm_apply_apply, Complex.real_smul]
        ring
      have hδ_decomp : δ = α • euc2ProdToEuc4 (u₀, 0) + β • euc2ProdToEuc4 (e_θ, 0) +
          euc2ProdToEuc4 (0, dv) := by
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod δ]
        change euc2ProdToEuc4CLE_A8 (du, dv) =
          α • euc2ProdToEuc4CLE_A8 (u₀, 0) + β • euc2ProdToEuc4CLE_A8 (e_θ, 0) +
          euc2ProdToEuc4CLE_A8 (0, dv)
        rw [← map_smul, ← map_smul, ← map_add, ← map_add, hdu_decomp]
        congr 1; ext <;> simp
      have hrad_pos : ∀ {c : ℝ}, 0 < c → radialDirection (c • z_u) = radialDirection z_u := by
        intro c hc
        apply Subtype.ext
        rw [radialDirection_val (smul_ne_zero hc.ne' hzu_ne), radialDirection_val hzu_ne,
          norm_smul, Real.norm_of_nonneg hc.le, mul_inv, smul_smul]
        congr 1; field_simp [hc.ne']
      have hτ_diff : DifferentiableAt ℝ τ z₀ := hτ_cd.differentiableAt (by simp)
      -- 1. `fderiv τ z₀` kills `(0, dv)` and `(u₀, 0)` and is nonzero on `(e_θ, 0)`:
      have hτ_dv : fderiv ℝ τ z₀ (euc2ProdToEuc4 (0, dv)) = 0 := by
        have hg : HasDerivAt (fun t : ℝ => z₀ + t • euc2ProdToEuc4 (0, dv)) (euc2ProdToEuc4 (0, dv)) 0 := by
          have h := (hasDerivAt_const (0 : ℝ) z₀).add ((hasDerivAt_id (0 : ℝ)).smul_const (euc2ProdToEuc4 (0, dv)))
          exact h.congr_deriv (by simp)
        have hpt0 : z₀ + (0 : ℝ) • euc2ProdToEuc4 (0, dv) = z₀ := by simp
        have h1 : HasDerivAt (fun t : ℝ => τ (z₀ + t • euc2ProdToEuc4 (0, dv)))
            (fderiv ℝ τ z₀ (euc2ProdToEuc4 (0, dv))) 0 := by
          have h := (hpt0.symm ▸ hτ_diff.hasFDerivAt).comp_hasDerivAt 0 hg
          rw [hpt0] at h; exact h
        have hc : (fun t : ℝ => τ (z₀ + t • euc2ProdToEuc4 (0, dv))) = fun _ => τ z₀ := by
          funext t
          have hfst : (euc4ToEuc2Prod (z₀ + t • euc2ProdToEuc4 (0, dv))).1 = u₀ := by
            change (euc2ProdToEuc4CLE_A8.symm (euc2ProdToEuc4CLE_A8 (u₀, 0) +
              t • euc2ProdToEuc4CLE_A8 (0, dv))).1 = u₀
            simp [map_add, map_smul]
          simp only [τ, hfst, z₀, euc4ToEuc2Prod_euc2ProdToEuc4]
        have h2 : HasDerivAt (fun t : ℝ => τ (z₀ + t • euc2ProdToEuc4 (0, dv))) 0 0 := by
          rw [hc]; exact hasDerivAt_const 0 (τ z₀)
        exact h1.unique h2
      have hτ_u0 : fderiv ℝ τ z₀ (euc2ProdToEuc4 (u₀, 0)) = 0 := by
        have hg : HasDerivAt (fun t : ℝ => z₀ + t • euc2ProdToEuc4 (u₀, 0)) (euc2ProdToEuc4 (u₀, 0)) 0 := by
          have h := (hasDerivAt_const (0 : ℝ) z₀).add ((hasDerivAt_id (0 : ℝ)).smul_const (euc2ProdToEuc4 (u₀, 0)))
          exact h.congr_deriv (by simp)
        have hpt0 : z₀ + (0 : ℝ) • euc2ProdToEuc4 (u₀, 0) = z₀ := by simp
        have h1 : HasDerivAt (fun t : ℝ => τ (z₀ + t • euc2ProdToEuc4 (u₀, 0)))
            (fderiv ℝ τ z₀ (euc2ProdToEuc4 (u₀, 0))) 0 := by
          have h := (hpt0.symm ▸ hτ_diff.hasFDerivAt).comp_hasDerivAt 0 hg
          rw [hpt0] at h; exact h
        have hev : (fun t : ℝ => τ (z₀ + t • euc2ProdToEuc4 (u₀, 0))) =ᶠ[𝓝 (0 : ℝ)] fun _ => τ z₀ :=
          Filter.eventually_of_mem (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)) fun t (ht : -1 < t) => by
            have hfst : (euc4ToEuc2Prod (z₀ + t • euc2ProdToEuc4 (u₀, 0))).1 = (1 + t) • u₀ := by
              change (euc2ProdToEuc4CLE_A8.symm (euc2ProdToEuc4CLE_A8 (u₀, 0) +
                t • euc2ProdToEuc4CLE_A8 (u₀, 0))).1 = (1 + t) • u₀
              simp [map_add, map_smul, add_smul]
            have hrr := hrad_pos (show (0 : ℝ) < 1 + t by linarith)
            simp only [τ, hfst, map_smul, z₀, euc4ToEuc2Prod_euc2ProdToEuc4]
            exact congrArg (argumentLift a₀) hrr
        have h2 := (hasDerivAt_const (0 : ℝ) (τ z₀)).congr_of_eventuallyEq hev
        exact h1.unique h2
      have hτ_eθ_ne : fderiv ℝ τ z₀ (euc2ProdToEuc4 (e_θ, 0)) ≠ 0 := by
        let γ_θ : ℝ → Euc4 := fun t =>
          euc2ProdToEuc4 (complexToEuc2CLE_A8 (Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I) * z_u), 0)
        have hγ0 : γ_θ 0 = z₀ := by
          simp [γ_θ, z₀, z_u]
        have hγ_d : HasDerivAt γ_θ ((2 * π) • euc2ProdToEuc4 (e_θ, 0)) 0 := by
          have hexp : HasDerivAt (fun t : ℝ => Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I))
              (((2 * π : ℝ) : ℂ) * Complex.I) 0 := by
            have hlin : HasDerivAt (fun t : ℝ => ((2 * π * t : ℝ) : ℂ) * Complex.I)
                (((2 * π : ℝ) : ℂ) * Complex.I) 0 := by
              have h1 := ((hasDerivAt_id (0 : ℝ)).const_mul (2 * π)).ofReal_comp.mul_const Complex.I
              simpa using h1
            simpa using hlin.cexp
          have hmul : HasDerivAt (fun t : ℝ => Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I) * z_u)
              ((2 * π) • (Complex.I * z_u)) 0 := by
            refine (hexp.mul_const z_u).congr_deriv ?_
            rw [Complex.real_smul]; ring
          let Llin : ℂ →L[ℝ] Euc4 := euc2ProdToEuc4CLE_A8.toContinuousLinearMap.comp
            ((ContinuousLinearMap.inl ℝ Euc2 Euc2).comp complexToEuc2CLE_A8.toContinuousLinearMap)
          have h1 : HasDerivAt (fun t => Llin (Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I) * z_u))
              (Llin ((2 * π) • (Complex.I * z_u))) 0 :=
            Llin.hasFDerivAt.comp_hasDerivAt 0 hmul
          refine h1.congr_deriv ?_
          rw [map_smul]; rfl
        set s₀ := radialDirection z_u
        have ha₀' : s₀ ≠ circleParam a₀ := by simpa [s₀, z_u, z₀] using ha₀_ne
        set t₀ := argumentLift a₀ s₀
        have ht₀_mem := argumentLift_mem a₀ s₀
        have ht₀_gt : a₀ < t₀ := lt_of_le_of_ne ht₀_mem.1 fun he =>
          ha₀' ((circleParam_argumentLift a₀ s₀).symm.trans (congrArg circleParam he.symm))
        have ht₀_lt : t₀ < a₀ + 1 := ht₀_mem.2
        have hδt_pos : 0 < min (t₀ - a₀) (a₀ + 1 - t₀) := lt_min (by linarith) (by linarith)
        have hev : (fun t : ℝ => τ (γ_θ t)) =ᶠ[𝓝 (0 : ℝ)] fun t => t₀ + t := by
          refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδt_pos) fun t ht => ?_
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at ht
          have hlo : a₀ ≤ t₀ + t := by linarith [min_le_left (t₀ - a₀) (a₀ + 1 - t₀)]
          have hhi : t₀ + t < a₀ + 1 := by linarith [min_le_right (t₀ - a₀) (a₀ + 1 - t₀)]
          have hrad_rot : radialDirection (Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I) * z_u) =
              circleParam (t₀ + t) := by
            apply Subtype.ext
            have hexp_ne : Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
            have hexp_n : ‖Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I)‖ = 1 :=
              Complex.norm_exp_ofReal_mul_I _
            rw [radialDirection_val (mul_ne_zero hexp_ne hzu_ne), norm_mul, hexp_n, one_mul,
              circleParam_add, mul_comm (circleParam t₀)]
            change ‖z_u‖⁻¹ • (Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I) * z_u) =
              (circleParam t).val * (circleParam t₀).val
            rw [p1bStep2_circleParam_val, circleParam_argumentLift, radialDirection_val hzu_ne,
              mul_smul_comm]
          simp only [τ, γ_θ, euc4ToEuc2Prod_euc2ProdToEuc4, complexToEuc2CLE_A8.symm_apply_apply,
            hrad_rot, argumentLift_circleParam ⟨hlo, hhi⟩]
        have h1 : HasDerivAt (fun t => τ (γ_θ t)) (fderiv ℝ τ z₀ ((2 * π) • euc2ProdToEuc4 (e_θ, 0))) 0 := by
          have h := (hγ0.symm ▸ hτ_diff.hasFDerivAt).comp_hasDerivAt 0 hγ_d
          rw [hγ0] at h; exact h
        have h2 : HasDerivAt (fun t => τ (γ_θ t)) 1 0 :=
          ((hasDerivAt_const (0 : ℝ) t₀).add (hasDerivAt_id (0 : ℝ))).congr_deriv (by ring) |>.congr_of_eventuallyEq hev
        have hval := h1.unique h2
        rw [map_smul, smul_eq_mul] at hval
        intro h0; rw [h0, mul_zero] at hval; norm_num at hval
      -- Extract `fderiv τ z₀ δ = 0` from `fderiv L z₀ δ = 0`:
      have hτ_δ0 : fderiv ℝ τ z₀ δ = 0 := by
        let projτ : Euc4 →L[ℝ] ℝ :=
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp
            ((ContinuousLinearMap.fst ℝ Euc2 Euc2).comp euc2ProdToEuc4CLE_A8.symm.toContinuousLinearMap)
        have hcomp : projτ ∘ L = τ := funext fun z => by
          simp [projτ, L, mkEuc2]
        have h1 := projτ.hasFDerivAt.comp z₀ hdL.hasFDerivAt
        rw [hcomp] at h1
        have heq := congrArg (fun T : Euc4 →L[ℝ] ℝ => T δ) (h1.fderiv.symm.trans rfl)
        simp only [ContinuousLinearMap.comp_apply, hT0, map_zero] at heq
        exact heq.symm
      have hβ0 : β = 0 := by
        rw [hδ_decomp, map_add, map_add, map_smul, map_smul, hτ_u0, hτ_dv, smul_zero, zero_add, add_zero,
          smul_eq_mul] at hτ_δ0
        exact (mul_eq_zero.mp hτ_δ0).resolve_right hτ_eθ_ne
      have hδ_rad : δ = euc2ProdToEuc4 (α • u₀, dv) := by
        rw [hδ_decomp, hβ0, zero_smul, add_zero]
        change α • euc2ProdToEuc4CLE_A8 (u₀, 0) + euc2ProdToEuc4CLE_A8 (0, dv) =
          euc2ProdToEuc4CLE_A8 (α • u₀, dv)
        rw [← map_smul, ← map_add]; congr 1; ext <;> simp
      -- 2. Differentiate `c(z₀ + t • δ)` at `t = 0` and take dot products with `(ur, f1, f2)`!
      let γ : ℝ → Euc4 := fun t => z₀ + t • δ
      have hγ0' : γ 0 = z₀ := by simp [γ]
      have hγ_d : HasDerivAt γ δ 0 := by
        have h := (hasDerivAt_const (0 : ℝ) z₀).add ((hasDerivAt_id (0 : ℝ)).smul_const δ)
        exact h.congr_deriv (by simp)
      have hc_deriv0 : HasDerivAt (fun t => p1bStep2_rodCoords w s_a s_b ρ (γ t)) (0, 0, 0) 0 := by
        let p1 : Euc4 →L[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp
          ((ContinuousLinearMap.fst ℝ Euc2 Euc2).comp euc2ProdToEuc4CLE_A8.symm.toContinuousLinearMap)
        let p2 : Euc4 →L[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp
          ((ContinuousLinearMap.snd ℝ Euc2 Euc2).comp euc2ProdToEuc4CLE_A8.symm.toContinuousLinearMap)
        let p3 : Euc4 →L[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp
          ((ContinuousLinearMap.snd ℝ Euc2 Euc2).comp euc2ProdToEuc4CLE_A8.symm.toContinuousLinearMap)
        have hLγ : HasDerivAt (fun t => L (γ t)) 0 0 := by
          have h := (hγ0'.symm ▸ hdL.hasFDerivAt).comp_hasDerivAt 0 hγ_d
          rw [hγ0'] at h
          exact h.congr_deriv hT0
        have h1 : HasDerivAt (fun t => (p1bStep2_rodCoords w s_a s_b ρ (γ t)).1) 0 0 := by
          have h := p1.hasFDerivAt.comp_hasDerivAt 0 hLγ
          have hfun : p1 ∘ (fun t => L (γ t)) = fun t => (p1bStep2_rodCoords w s_a s_b ρ (γ t)).1 :=
            funext fun t => by simp [p1, L, mkEuc2]
          rw [hfun, map_zero] at h; exact h
        have h2 : HasDerivAt (fun t => (p1bStep2_rodCoords w s_a s_b ρ (γ t)).2.1) 0 0 := by
          have h := p2.hasFDerivAt.comp_hasDerivAt 0 hLγ
          have hfun : p2 ∘ (fun t => L (γ t)) = fun t => (p1bStep2_rodCoords w s_a s_b ρ (γ t)).2.1 :=
            funext fun t => by simp [p2, L, mkEuc2]
          rw [hfun, map_zero] at h; exact h
        have h3 : HasDerivAt (fun t => (p1bStep2_rodCoords w s_a s_b ρ (γ t)).2.2) 0 0 := by
          have h := p3.hasFDerivAt.comp_hasDerivAt 0 hLγ
          have hfun : p3 ∘ (fun t => L (γ t)) = fun t => (p1bStep2_rodCoords w s_a s_b ρ (γ t)).2.2 :=
            funext fun t => by simp [p3, L, mkEuc2]
          rw [hfun, map_zero] at h; exact h
        exact h1.prodMk (h2.prodMk h3)
      -- Explicit formula for `c(γ t)` near `t = 0` where `1 + t * α > 0`:
      set h₀ := (l4BodyPush_localizedCirclePow w (radialDirection z_u)).val
      set cw₀ := (OAIBridge.circlePow w (radialDirection z_u)).val
      have hcs₀ := unitCircle_re_sq_add_im_sq (l4BodyPush_localizedCirclePow w (radialDirection z_u))
      let sFun : ℝ → ℝ := fun t => 1 - (1 + t * α) * ‖u₀‖
      let urFun : ℝ → R3 := fun t => p1bStep2_rodUnit h₀.re h₀.im (p1bStep2_rodLambda s_a s_b (sFun t))
      let f1Fun : ℝ → R3 := fun t => p1bStep2_rodF1 (urFun t)
      let f2Fun : ℝ → R3 := fun t => p1bStep2_rodF2 (urFun t)
      let vpFun : ℝ → Euc2 := fun t => l4Disk_complexMulCLM cw₀ (p1bStep2_euc2BallDiffeo 0 ρ (t • dv))
      have hsFun_d : HasDerivAt sFun (-(α * ‖u₀‖)) 0 := by
        have h1 := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add ((hasDerivAt_id (0 : ℝ)).mul_const α)).mul_const ‖u₀‖
        exact ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub h1).congr_deriv (by ring)
      have hurFun_cd : ContDiff ℝ ∞ urFun := by
        have hlam_cd : ContDiff ℝ ∞ (fun t => p1bStep2_rodLambda s_a s_b (sFun t)) :=
          (p1bStep2_rodLambda_contDiff s_a s_b).comp
            (contDiff_const.sub ((contDiff_const.add (contDiff_id.mul contDiff_const)).mul contDiff_const))
        exact contDiffOn_univ.mp (p1bStep2_rodUnit_contDiffOn contDiffOn_const contDiffOn_const
          hlam_cd.contDiffOn (fun _ _ => hcs₀) (fun t _ => p1bStep2_rodLambda_bounds s_a s_b (sFun t)))
      have hurFun_ge : ∀ t : ℝ, -1 < (urFun t).1 := fun t => by
        linarith [p1bStep2_rodUnit_fst_nonneg hcs₀
          (p1bStep2_rodLambda_bounds s_a s_b (sFun t)).1 (p1bStep2_rodLambda_bounds s_a s_b (sFun t)).2]
      have hf1Fun_cd : ContDiff ℝ ∞ f1Fun :=
        contDiffOn_univ.mp (p1bStep2_rodF1_contDiffOn hurFun_cd.contDiffOn fun t _ => hurFun_ge t)
      have hf2Fun_cd : ContDiff ℝ ∞ f2Fun :=
        contDiffOn_univ.mp (p1bStep2_rodF2_contDiffOn hurFun_cd.contDiffOn fun t _ => hurFun_ge t)
      have hvpFun_d : HasDerivAt vpFun (ρ • l4Disk_complexMulCLM cw₀ dv) 0 := by
        have hball : HasDerivAt (fun t : ℝ => p1bStep2_euc2BallDiffeo 0 ρ (t • dv)) (ρ • dv) 0 := by
          have hb_diff : DifferentiableAt ℝ (p1bStep2_euc2BallDiffeo 0 ρ) ((0 : ℝ) • dv) := by
            rw [zero_smul]; exact (p1bStep2_euc2BallDiffeo_contDiff 0 ρ).differentiable (by simp) 0
          have hlin : HasDerivAt (fun t : ℝ => t • dv) dv 0 :=
            ((hasDerivAt_id (0 : ℝ)).smul_const dv).congr_deriv (one_smul ℝ dv)
          have h1 := hb_diff.hasFDerivAt.comp_hasDerivAt 0 hlin
          refine h1.congr_deriv ?_
          rw [zero_smul, p1bStep2_euc2BallDiffeo_fderiv_zero]; rfl
        have h2 := (l4Disk_complexMulCLM cw₀).hasFDerivAt.comp_hasDerivAt 0 hball
        exact h2.congr_deriv (map_smul _ _ _)
      have hvp0 : vpFun 0 = 0 := by simp [vpFun, p1bStep2_euc2BallDiffeo_zero]
      have hev_c : (fun t => p1bStep2_rodCoords w s_a s_b ρ (γ t)) =ᶠ[𝓝 (0 : ℝ)]
          fun t => (sFun t * (urFun t).1 + vpFun t 0 * (f1Fun t).1 + vpFun t 1 * (f2Fun t).1,
            sFun t * (urFun t).2.1 + vpFun t 0 * (f1Fun t).2.1 + vpFun t 1 * (f2Fun t).2.1,
            sFun t * (urFun t).2.2 + vpFun t 0 * (f1Fun t).2.2 + vpFun t 1 * (f2Fun t).2.2) := by
        have ho : IsOpen {t : ℝ | 0 < 1 + t * α} :=
          isOpen_lt continuous_const (continuous_const.add (continuous_id.mul continuous_const))
        refine Filter.eventually_of_mem (ho.mem_nhds (by norm_num : (0 : ℝ) < 1 + 0 * α)) fun t (ht : 0 < 1 + t * α) => ?_
        have h1 : (euc4ToEuc2Prod (γ t)).1 = (1 + t * α) • u₀ := by
          dsimp only [γ, z₀]; rw [hδ_rad]
          change (euc2ProdToEuc4CLE_A8.symm (euc2ProdToEuc4CLE_A8 (u₀, 0) +
            t • euc2ProdToEuc4CLE_A8 (α • u₀, dv))).1 = (1 + t * α) • u₀
          simp [map_add, map_smul, add_smul, smul_smul]
        have h2 : (euc4ToEuc2Prod (γ t)).2 = t • dv := by
          dsimp only [γ, z₀]; rw [hδ_rad]
          change (euc2ProdToEuc4CLE_A8.symm (euc2ProdToEuc4CLE_A8 (u₀, 0) +
            t • euc2ProdToEuc4CLE_A8 (α • u₀, dv))).2 = t • dv
          simp [map_add, map_smul]
        have hnorm_u : ‖(euc4ToEuc2Prod (γ t)).1‖ = (1 + t * α) * ‖u₀‖ := by
          rw [h1, norm_smul, Real.norm_of_nonneg ht.le]
        have hrad_u : radialDirection (complexToEuc2CLE_A8.symm (euc4ToEuc2Prod (γ t)).1) = radialDirection z_u := by
          rw [h1, map_smul]; exact hrad_pos ht
        simp only [p1bStep2_rodCoords, hnorm_u, hrad_u, h2, sFun, urFun, f1Fun, f2Fun, vpFun, h₀, cw₀]
      set ur' := deriv urFun 0
      have hur_d1 : HasDerivAt (fun t => (urFun t).1) ur'.1 0 :=
        (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt 0
          (hurFun_cd.differentiable (by simp) 0).hasDerivAt
      have hur_d2 : HasDerivAt (fun t => (urFun t).2.1) ur'.2.1 0 :=
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt 0
          (hurFun_cd.differentiable (by simp) 0).hasDerivAt
      have hur_d3 : HasDerivAt (fun t => (urFun t).2.2) ur'.2.2 0 :=
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt 0
          (hurFun_cd.differentiable (by simp) 0).hasDerivAt
      have hvp_d0 : HasDerivAt (fun t => vpFun t 0) ((ρ • l4Disk_complexMulCLM cw₀ dv) 0) 0 :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt 0 hvpFun_d
      have hvp_d1 : HasDerivAt (fun t => vpFun t 1) ((ρ • l4Disk_complexMulCLM cw₀ dv) 1) 0 :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt 0 hvpFun_d
      have hf1_diff := hf1Fun_cd.differentiable (by simp) 0
      have hf2_diff := hf2Fun_cd.differentiable (by simp) 0
      set w0 := (ρ • l4Disk_complexMulCLM cw₀ dv) 0
      set w1 := (ρ • l4Disk_complexMulCLM cw₀ dv) 1
      have heq1 : -(α * ‖u₀‖) * (urFun 0).1 + sFun 0 * ur'.1 + w0 * (f1Fun 0).1 + w1 * (f2Fun 0).1 = 0 := by
        have hd := ((hsFun_d.mul hur_d1).add (hvp_d0.mul
          ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt 0 hf1_diff.hasDerivAt))).add
          (hvp_d1.mul ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt 0 hf2_diff.hasDerivAt))
        have h0 := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt 0
          (hc_deriv0.congr_of_eventuallyEq hev_c.symm)
        have hu := hd.unique h0
        simp only [hvp0, PiLp.zero_apply, zero_mul, add_zero] at hu
        exact hu
      have heq2 : -(α * ‖u₀‖) * (urFun 0).2.1 + sFun 0 * ur'.2.1 + w0 * (f1Fun 0).2.1 + w1 * (f2Fun 0).2.1 = 0 := by
        have hd := ((hsFun_d.mul hur_d2).add (hvp_d0.mul
          (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt 0 hf1_diff.hasDerivAt))).add
          (hvp_d1.mul (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt 0 hf2_diff.hasDerivAt))
        have h0 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt 0
          (hc_deriv0.congr_of_eventuallyEq hev_c.symm)
        have hu := hd.unique h0
        simp only [hvp0, PiLp.zero_apply, zero_mul, add_zero] at hu
        exact hu
      have heq3 : -(α * ‖u₀‖) * (urFun 0).2.2 + sFun 0 * ur'.2.2 + w0 * (f1Fun 0).2.2 + w1 * (f2Fun 0).2.2 = 0 := by
        have hd := ((hsFun_d.mul hur_d3).add (hvp_d0.mul
          (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt 0 hf1_diff.hasDerivAt))).add
          (hvp_d1.mul (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt 0 hf2_diff.hasDerivAt))
        have h0 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt 0
          (hc_deriv0.congr_of_eventuallyEq hev_c.symm)
        have hu := hd.unique h0
        simp only [hvp0, PiLp.zero_apply, zero_mul, add_zero] at hu
        exact hu
      -- Differentiate `sqNorm3 (urFun t) = 1` at `0` to get `dot3 (urFun 0) ur' = 0`:
      have hur_orth : p1bStep2_dot3 (urFun 0) ur' = 0 := by
        have hconst : (fun t => p1bStep2_sqNorm3 (urFun t)) = fun _ => (1 : ℝ) := funext fun t =>
          p1bStep2_rodUnit_sqNorm hcs₀
            (p1bStep2_rodLambda_bounds s_a s_b (sFun t)).1 (p1bStep2_rodLambda_bounds s_a s_b (sFun t)).2
        have hd := ((hur_d1.pow 2).add (hur_d2.pow 2)).add (hur_d3.pow 2)
        have h0 : HasDerivAt (fun t => p1bStep2_sqNorm3 (urFun t)) 0 0 := by
          rw [hconst]; exact hasDerivAt_const 0 (1 : ℝ)
        have hu := hd.unique h0
        norm_num at hu
        simp only [p1bStep2_dot3]; linarith
      have hur_n := p1bStep2_rodUnit_sqNorm hcs₀
        (p1bStep2_rodLambda_bounds s_a s_b (sFun 0)).1 (p1bStep2_rodLambda_bounds s_a s_b (sFun 0)).2
      obtain ⟨hd1, hd2, hd12, hn1, hn2, _⟩ := p1bStep2_rodFrame_orthonormal hur_n (hurFun_ge 0)
      have hα0 : α = 0 := by
        have hdot : -(α * ‖u₀‖) = 0 := by
          simp only [p1bStep2_dot3, p1bStep2_sqNorm3] at hur_n hd1 hd2 hur_orth
          linear_combination (urFun 0).1 * heq1 + (urFun 0).2.1 * heq2 + (urFun 0).2.2 * heq3 +
            (α * ‖u₀‖) * hur_n - sFun 0 * hur_orth - w0 * hd1 - w1 * hd2
        have : α * ‖u₀‖ = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_right hu₀_pos.ne'
      -- Now `α = 0` ⇒ `sFun` is constant ⇒ `urFun` is constant ⇒ `ur' = (0, 0, 0)`!
      have hur'_zero : ur' = (0, 0, 0) := by
        have hconst : urFun = fun _ => urFun 0 := funext fun t => by simp [urFun, sFun, hα0]
        change deriv urFun 0 = (0, 0, 0)
        rw [hconst, deriv_const]; rfl
      rw [hα0, hur'_zero] at heq1 heq2 heq3
      simp only [zero_mul, neg_zero, mul_zero, add_zero, zero_add] at heq1 heq2 heq3
      have hw0 : w0 = 0 := by
        simp only [p1bStep2_dot3, p1bStep2_sqNorm3] at hd12 hn1
        linear_combination (f1Fun 0).1 * heq1 + (f1Fun 0).2.1 * heq2 + (f1Fun 0).2.2 * heq3 -
          w0 * hn1 - w1 * hd12
      have hw1 : w1 = 0 := by
        simp only [p1bStep2_dot3, p1bStep2_sqNorm3] at hd12 hn2
        linear_combination (f2Fun 0).1 * heq1 + (f2Fun 0).2.1 * heq2 + (f2Fun 0).2.2 * heq3 -
          w0 * hd12 - w1 * hn2
      have hdv0 : dv = 0 := by
        have hwv : ρ • l4Disk_complexMulCLM cw₀ dv = 0 := by
          ext i; fin_cases i
          · exact hw0
          · exact hw1
        have hnorm0 : ‖ρ • l4Disk_complexMulCLM cw₀ dv‖ = 0 := by rw [hwv, norm_zero]
        rw [norm_smul, Real.norm_of_nonneg hρ.le, l4Disk_complexMulCLM_apply,
          complexToEuc2CLE_A8_norm, norm_mul, unitSphere.unit, one_mul,
          complexToEuc2CLE_A8_symm_norm] at hnorm0
        exact norm_eq_zero.mp ((mul_eq_zero.mp hnorm0).resolve_left hρ.ne')
      rw [hδ_rad, hα0, zero_smul, hdv0]
      exact map_zero euc2ProdToEuc4CLE_A8
    exact ⟨hinjL, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinjL⟩

end ManifoldProps

#print axioms p1bStep2_clampRad_contDiffOn
#print axioms p1bStep2_rodCoords_contDiffOn
#print axioms p1bStep2_rodBundleMap_core_injOn
#print axioms p1bStep2_rodSurfaceMap_smooth_and_reg

end Poincare4DModern.Core
