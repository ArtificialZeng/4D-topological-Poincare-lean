/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_02_AnnulusSeam4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_52A_SeamBridgePhaseA4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Path Alpha — Module `Sub24Prot_04E`: Universal 2D-Frame Linearization & Curved-Seam Collar Matcher
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24Prot_04E_Collar2DFrameLinearize4D`)

Solves the general 4D curved-frame seam-matching problem inside any product coordinate chart
`(a, v) ∈ Euc 2 × Euc 2` (`sub24Prot_torAngleChart`, `torusChordMap`, `(S1.B.base k).F (S1.ρ k)`):

1. **`sub24Prot_04E_linearize_2d_frame_annulus`**:
   For ANY `C^∞` 2D map `ψ : U₂ → Euc 2` (`0 ∈ U₂`, `Bijective (fderiv ℝ ψ 0)`), any direction bit
   `toCurved : Bool`, any small `ε ∈ (0, ε_max]`, and any `0 < R_1 < R_2`, constructs a block-triangular
   `Cdx25B2RegularAnnulus Euc4` smoothly linearizing the curved 2D normal frame `ψ (ε • n)` onto its
   tangent linear frame `ψ 0 + ε • (fderiv ℝ ψ 0) n` (or vice versa) along the vertical meridian
   cylinder `R_1 • u → R_2 • u`, staying inside `closedBall (ψ 0) (C_bd * ε) × {R_1 ≤ ‖v‖ ≤ R_2}`.

2. **`sub24Prot_04E_gl2_reframe_annulus`**:
   For ANY center `a₀ : Euc 2` and ANY two bijective linear frames `L₁, L₂ : Euc 2 →L[ℝ] Euc 2`,
   produces a reflection bit `b : Bool` and a block-triangular `Cdx25B2RegularAnnulus Euc4`
   isotoping `(a₀ + L₁ n, R_1 • u)` onto `(a₀ + L₂ (tgReflX2D b n), R_2 • u)` inside
   `closedBall a₀ (C * ‖L₁‖) × {R_1 ≤ ‖v‖ ≤ R_2}` via `cdx25B2_exists_gl2_pos_path`.

3. **`sub24Prot_04E_match_curved_2d_frames_euc4`**:
   Joins (1) + (2) + (1) via `cdx25B2_join_annuli` to match ANY two `C^∞` 2D frames `ψ₁(ε₁ • n)` and
   `ψ₂(ε₂ • tgReflX2D b n)` with `ψ₁ 0 = ψ₂ 0 = a₀` along `R_1 • u → R_2 • u`, confined inside
   `ball a₀ (max (C₁ * ε₁) (C₂ * ε₂) + δ_box) × {R_1 - δ_box < ‖v‖ < R_2 + δ_box}` for arbitrary
   `δ_box > 0`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical RealInnerProductSpace

/-! ## Section 1: Radial Meridian Component Helper -/

section RadialHelper

private lemma sub24Prot_04E_radMap_deriv_bij {R_1 R_2 : ℝ} (hR12 : R_1 < R_2) :
    let rFn : ℝ → ℝ := fun s => R_1 + (R_2 - R_1) * (2 * (s - 1))
    ∀ x : Euc 2, x ≠ 0 → 0 < rFn ‖x‖ →
      Function.Bijective (fderiv ℝ (fun y : Euc 2 => (rFn ‖y‖ * ‖y‖⁻¹) • y) x) := by
  intro rFn x hxne hr0
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hxne
  have hd_r : HasDerivAt rFn (2 * (R_2 - R_1)) ‖x‖ :=
    ((((hasDerivAt_id ‖x‖).sub_const 1).const_mul 2).const_mul (R_2 - R_1) |>.const_add R_1).congr_deriv (by ring)
  have hd_h : HasDerivAt (fun s : ℝ => rFn s * s⁻¹)
      ((2 * (R_2 - R_1) * ‖x‖ - rFn ‖x‖) / ‖x‖ ^ 2) ‖x‖ := by
    have h1 := hd_r.mul (hasDerivAt_inv hx0.ne')
    exact h1.congr_deriv (by field_simp [hx0.ne']; ring)
  have hd_norm : HasFDerivAt (fun y : Euc 2 => ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
    have hsq : HasFDerivAt (fun y : Euc 2 => ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
      convert (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x) using 1
      · funext y; exact (real_inner_self_eq_norm_sq y).symm
      · ext w; simp [fderivInnerCLM_apply, real_inner_comm]; ring
    have hsqrt := (Real.hasDerivAt_sqrt (sq_pos_of_pos hx0).ne').comp_hasFDerivAt x hsq
    have heq : (Real.sqrt ∘ fun y : Euc 2 => ‖y‖ ^ 2) = fun y : Euc 2 => ‖y‖ :=
      funext fun y => Real.sqrt_sq (norm_nonneg y)
    rw [heq, Real.sqrt_sq hx0.le] at hsqrt
    convert hsqrt using 1; ext w; simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
    field_simp [hx0.ne']
  have hd_map := (hd_h.comp_hasFDerivAt x hd_norm).smul (hasFDerivAt_id x)
  have hinj : Function.Injective (fderiv ℝ (fun y : Euc 2 => (rFn ‖y‖ * ‖y‖⁻¹) • y) x) := by
    have hd_map' : HasFDerivAt (fun y : Euc 2 => (rFn ‖y‖ * ‖y‖⁻¹) • y) _ x :=
      hd_map.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
    rw [hd_map'.fderiv, injective_iff_map_eq_zero]
    intro w hw
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
      ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_eq_mul, Function.comp_apply, id_eq] at hw
    have hinn : ⟪x, ((rFn ‖x‖ * ‖x‖⁻¹) • w +
        (((2 * (R_2 - R_1) * ‖x‖ - rFn ‖x‖) / ‖x‖ ^ 2) * (‖x‖⁻¹ * ⟪x, w⟫)) • x)⟫ = 0 := by
      rw [hw, inner_zero_right]
    rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq] at hinn
    have hsimp : rFn ‖x‖ * ‖x‖⁻¹ * ⟪x, w⟫ +
        (2 * (R_2 - R_1) * ‖x‖ - rFn ‖x‖) / ‖x‖ ^ 2 * (‖x‖⁻¹ * ⟪x, w⟫) * ‖x‖ ^ 2 =
        2 * (R_2 - R_1) * ⟪x, w⟫ := by field_simp [hx0.ne']; ring
    rw [hsimp] at hinn
    have hxw : ⟪x, w⟫ = 0 := (mul_eq_zero.mp hinn).resolve_left (by linarith)
    rw [hxw, mul_zero, mul_zero, zero_smul, add_zero] at hw
    exact (smul_eq_zero.mp hw).resolve_left (mul_ne_zero hr0.ne' (inv_ne_zero hx0.ne'))
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

private lemma sub24Prot_04E_det_tgReflX2D (b : Bool) :
    LinearMap.det (tgReflX2D b).toLinearMap = if b then 1 else -1 := by
  let B := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix B, Matrix.det_fin_two]
  have h0 : B 0 = WithLp.toLp 2 ![(1 : ℝ), 0] := by
    ext i; fin_cases i <;> simp [B, EuclideanSpace.basisFun_apply]
  have h1 : B 1 = WithLp.toLp 2 ![(0 : ℝ), 1] := by
    ext i; fin_cases i <;> simp [B, EuclideanSpace.basisFun_apply]
  have hr (v : Euc 2) (i : Fin 2) : B.repr v i = v i := by simp [B, EuclideanSpace.basisFun_repr]
  simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, h0, h1, hr]
  cases b <;> simp [tgReflX2D]

private lemma sub24Prot_04E_det_ne_zero_of_bij (L : Euc 2 →L[ℝ] Euc 2) (hL : Function.Bijective L) :
    LinearMap.det L.toLinearMap ≠ 0 := by
  let e : Euc 2 ≃ₗ[ℝ] Euc 2 := LinearEquiv.ofBijective L.toLinearMap hL
  have h1 : LinearMap.det (e.symm.toLinearMap.comp L.toLinearMap) = 1 := by
    have hcomp : e.symm.toLinearMap.comp L.toLinearMap = LinearMap.id := by
      apply LinearMap.ext; intro v; exact e.symm_apply_apply v
    rw [hcomp, LinearMap.det_id]
  rw [LinearMap.det_comp] at h1
  intro h0; rw [h0, mul_zero] at h1; norm_num at h1

end RadialHelper

/-! ## Section 2: 2D Curved-to-Linear Frame Collar (`sub24Prot_04E_linearize_2d_frame_annulus`) -/

section LinearizeFrame

/-- **2D Frame Linearization Collar (`sub24Prot_04E_linearize_2d_frame_annulus`)**:
For any `C^∞` 2D map `ψ : U₂ → Euc 2` (`0 ∈ U₂`, `Bijective (fderiv ℝ ψ 0)`), smoothly isotopies
the curved normal frame `ψ (ε • n)` onto its linear tangent frame `ψ 0 + ε • (fderiv ℝ ψ 0) n`
(or vice versa according to `toCurved`) along the vertical meridian cylinder `R_1 • u → R_2 • u`. -/
theorem sub24Prot_04E_linearize_2d_frame_annulus
    {U₂ : Set (Euc 2)} (hU₂ : IsOpen U₂) (h0 : (0 : Euc 2) ∈ U₂)
    {ψ : Euc 2 → Euc 2} (hψ_cd : ContDiffOn ℝ ∞ ψ U₂)
    (hψ_bij : Function.Bijective (fderiv ℝ ψ 0)) (toCurved : Bool) :
    let L := fderiv ℝ ψ 0
    ∃ (ε_max C_bd : ℝ), 0 < ε_max ∧ 0 < C_bd ∧
      ∀ {ε R_1 R_2 : ℝ}, 0 < ε → ε ≤ ε_max → 0 < R_1 → R_1 < R_2 →
        ∃ A : Cdx25B2RegularAnnulus Euc4,
          (∀ q : attachingRegion,
            A.F (handleToEuc4 q.1) = euc2ProdToEuc4
              (if toCurved then ψ 0 + ε • L q.1.2.1 else ψ (ε • q.1.2.1),
                R_1 • q.1.1.1)) ∧
          (∀ q : attachingRegion,
            A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = euc2ProdToEuc4
              (if toCurved then ψ (ε • q.1.2.1) else ψ 0 + ε • L q.1.2.1,
                R_2 • q.1.1.1)) ∧
          (∀ z ∈ cdx25B_annulus,
            ‖(euc4ToEuc2Prod (A.F z)).1 - ψ 0‖ ≤ C_bd * ε ∧
            R_1 ≤ ‖(euc4ToEuc2Prod (A.F z)).2‖ ∧
            ‖(euc4ToEuc2Prod (A.F z)).2‖ ≤ R_2 ∧
            (z ∈ cdx25B_openAnnulus → ‖(euc4ToEuc2Prod (A.F z)).2‖ < R_2)) := by
  intro L
  let eL : Euc 2 ≃L[ℝ] Euc 2 := (LinearEquiv.ofBijective L.toLinearMap hψ_bij).toContinuousLinearEquiv
  let c_inv : ℝ := ‖(eL.symm : Euc 2 →L[ℝ] Euc 2)‖ + 1
  have hc_pos : 0 < c_inv := by dsimp only [c_inv]; positivity
  have hL_lower : ∀ v : Euc 2, ‖v‖ ≤ c_inv * ‖L v‖ := fun v => by
    have h1 : v = eL.symm (L v) := (eL.symm_apply_apply v).symm
    have h2 : ‖v‖ ≤ ‖(eL.symm : Euc 2 →L[ℝ] Euc 2)‖ * ‖L v‖ :=
      calc ‖v‖ = ‖(eL.symm : Euc 2 →L[ℝ] Euc 2) (L v)‖ := congrArg norm h1
        _ ≤ ‖(eL.symm : Euc 2 →L[ℝ] Euc 2)‖ * ‖L v‖ := (eL.symm : Euc 2 →L[ℝ] Euc 2).le_opNorm (L v)
    nlinarith [norm_nonneg (L v)]
  have hfd_cont : ContinuousAt (fderiv ℝ ψ) 0 :=
    (hψ_cd.contDiffAt (hU₂.mem_nhds h0)).continuousAt_fderiv (by simp)
  obtain ⟨r₁, hr₁0, hr₁_sub⟩ := Metric.isOpen_iff.mp hU₂ 0 h0
  obtain ⟨r₂, hr₂0, hr₂_bd⟩ := Metric.continuousAt_iff.mp hfd_cont (1 / (4 * c_inv)) (by positivity)
  let r_lip : ℝ := min (r₁ / 2) (r₂ / 2)
  have hrlip0 : 0 < r_lip := lt_min (half_pos hr₁0) (half_pos hr₂0)
  have hBall_U₂ : Metric.closedBall (0 : Euc 2) r_lip ⊆ U₂ := fun x hx =>
    hr₁_sub (Metric.closedBall_subset_ball (by dsimp only [r_lip]; linarith [min_le_left (r₁ / 2) (r₂ / 2)]) hx)
  have hBall_fderiv : ∀ x ∈ Metric.closedBall (0 : Euc 2) r_lip,
      ‖fderiv ℝ ψ x - L‖ ≤ 1 / (4 * c_inv) := fun x hx => by
    have hdist : dist x 0 < r₂ := by
      rw [mem_closedBall] at hx
      linarith [min_le_right (r₁ / 2) (r₂ / 2)]
    have h := hr₂_bd hdist
    rw [dist_eq_norm] at h; exact h.le
  -- Remainder `g x := ψ x - (ψ 0 + L x)` is `(1 / (4 * c_inv))`-Lipschitz on `closedBall 0 r_lip`:
  let g : Euc 2 → Euc 2 := fun x => ψ x - (ψ 0 + L x)
  have hg_lip : ∀ x₁ ∈ Metric.closedBall (0 : Euc 2) r_lip, ∀ x₂ ∈ Metric.closedBall (0 : Euc 2) r_lip,
      ‖g x₁ - g x₂‖ ≤ (1 / (4 * c_inv)) * ‖x₁ - x₂‖ := fun x₁ hx₁ x₂ hx₂ => by
    have hdiff : ∀ x ∈ Metric.closedBall (0 : Euc 2) r_lip, DifferentiableAt ℝ g x := fun x hx =>
      ((hψ_cd.contDiffAt (hU₂.mem_nhds (hBall_U₂ hx))).differentiableAt (by simp)).sub
        ((differentiableAt_const (ψ 0)).add L.differentiableAt)
    have hfd_g : ∀ x ∈ Metric.closedBall (0 : Euc 2) r_lip, fderiv ℝ g x = fderiv ℝ ψ x - L := fun x hx => by
      have h1 := ((hψ_cd.contDiffAt (hU₂.mem_nhds (hBall_U₂ hx))).differentiableAt (by simp)).hasFDerivAt
      have h2 : HasFDerivAt (fun y : Euc 2 => ψ 0 + L y) L x :=
        L.hasFDerivAt.const_add (ψ 0)
      exact (h1.sub h2).fderiv
    have hbd : ∀ x ∈ Metric.closedBall (0 : Euc 2) r_lip, ‖fderiv ℝ g x‖ ≤ 1 / (4 * c_inv) := fun x hx => by
      rw [hfd_g x hx]; exact hBall_fderiv x hx
    exact (convex_closedBall (0 : Euc 2) r_lip).norm_image_sub_le_of_norm_fderiv_le hdiff hbd hx₂ hx₁
  let ε_max : ℝ := r_lip / 2
  let C_bd : ℝ := ‖L‖ + 1 / (4 * c_inv) + 1
  refine ⟨ε_max, C_bd, half_pos hrlip0, by dsimp only [C_bd]; positivity, ?_⟩
  intro ε R_1 R_2 hε0 hεle hR1 hR12
  let δ_u : ℝ := min (1 / 4 : ℝ) (R_1 / (4 * (R_2 - R_1)))
  have hδu0 : 0 < δ_u := lt_min (by norm_num) (by positivity)
  have hδu4 : δ_u ≤ 1 / 4 := min_le_left _ _
  let U : Set Euc4 :=
    {z : Euc4 | 1 - δ_u < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 3 / 2 + δ_u ∧
      ‖(euc4ToEuc2Prod z).2‖ < 2}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
      ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  have hU_sub : cdx25B_annulus ⊆ U := fun z hz =>
    ⟨by linarith [hz.1], by linarith [hz.2.1], by linarith [hz.2.2]⟩
  let rFn : ℝ → ℝ := fun s => R_1 + (R_2 - R_1) * (2 * (s - 1))
  let αFn : ℝ → ℝ := fun s =>
    if toCurved then Real.smoothTransition (2 * (s - 1))
    else 1 - Real.smoothTransition (2 * (s - 1))
  have hα_mem : ∀ s : ℝ, 0 ≤ αFn s ∧ αFn s ≤ 1 := fun s => by
    dsimp only [αFn]; split_ifs
    · exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    · exact ⟨by linarith [Real.smoothTransition.le_one (2 * (s - 1))],
        by linarith [Real.smoothTransition.nonneg (2 * (s - 1))]⟩
  have hrFn_pos : ∀ z ∈ U, 0 < rFn ‖(euc4ToEuc2Prod z).1‖ := fun z hz => by
    have h1 : δ_u ≤ R_1 / (4 * (R_2 - R_1)) := min_le_right _ _
    have h2 : 4 * (R_2 - R_1) * δ_u ≤ R_1 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (R_2 - R_1))).mp h1; linarith
    dsimp only [rFn]; nlinarith [hz.1]
  have hrFn_cd : ContDiff ℝ ∞ rFn :=
    contDiff_const.add (contDiff_const.mul (contDiff_const.mul (contDiff_id.sub contDiff_const)))
  have hαFn_cd : ContDiff ℝ ∞ αFn := by
    dsimp only [αFn]; split_ifs
    · exact Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
    · exact contDiff_const.sub
        (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))
  let F : Euc4 → Euc4 := fun z =>
    let u := (euc4ToEuc2Prod z).1
    let n := (euc4ToEuc2Prod z).2
    let a := (1 - αFn ‖u‖) • (ψ 0 + ε • L n) + αFn ‖u‖ • ψ (ε • n)
    let v := (rFn ‖u‖ * ‖u‖⁻¹) • u
    euc2ProdToEuc4 (a, v)
  have hεn_ball : ∀ z ∈ U, ε • (euc4ToEuc2Prod z).2 ∈ Metric.closedBall (0 : Euc 2) r_lip := fun z hz => by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hε0.le]
    dsimp only [ε_max] at hεle; nlinarith [hz.2.2]
  have hF_cd : ContDiffOn ℝ ∞ F U := fun z hz => by
    have hu0 : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1, hδu4]
    have hune : euc4FstCLM z ≠ 0 := norm_ne_zero_iff.mp hu0.ne'
    have hnorm : ContDiffAt ℝ ∞ (fun x : Euc4 => ‖euc4FstCLM x‖) z :=
      euc4FstCLM.contDiff.contDiffAt.norm ℝ hune
    have hα_at : ContDiffAt ℝ ∞ (fun x : Euc4 => αFn ‖euc4FstCLM x‖) z :=
      hαFn_cd.contDiffAt.comp z hnorm
    have hψ_at : ContDiffAt ℝ ∞ (fun x : Euc4 => ψ (ε • euc4SndCLM x)) z :=
      (hψ_cd.contDiffAt (hU₂.mem_nhds (hBall_U₂ (hεn_ball z hz)))).comp z
        (ε • euc4SndCLM).contDiff.contDiffAt
    have hlin_at : ContDiffAt ℝ ∞ (fun x : Euc4 => ψ 0 + ε • L (euc4SndCLM x)) z :=
      contDiffAt_const.add (ε • L.comp euc4SndCLM).contDiff.contDiffAt
    have ha_at : ContDiffAt ℝ ∞ (fun x : Euc4 =>
        (1 - αFn ‖euc4FstCLM x‖) • (ψ 0 + ε • L (euc4SndCLM x)) +
        αFn ‖euc4FstCLM x‖ • ψ (ε • euc4SndCLM x)) z :=
      ((contDiffAt_const.sub hα_at).smul hlin_at).add (hα_at.smul hψ_at)
    have hv_at : ContDiffAt ℝ ∞ (fun x : Euc4 => (rFn ‖euc4FstCLM x‖ * ‖euc4FstCLM x‖⁻¹) • euc4FstCLM x) z :=
      (((hrFn_cd.contDiffAt.comp z hnorm).mul (hnorm.inv hu0.ne')).smul euc4FstCLM.contDiff.contDiffAt)
    exact (euc2ProdToEuc4CLM.contDiff.contDiffAt.comp z (ha_at.prodMk hv_at)).contDiffWithinAt
  -- Bijectivity of `fderiv ℝ F z` on `U` (block-triangular in `(u, n)`):
  have hF_bij : ∀ z ∈ U, Function.Bijective (fderiv ℝ F z) := fun z hz => by
    set u0 := (euc4ToEuc2Prod z).1
    set n0 := (euc4ToEuc2Prod z).2
    have hu0 : 0 < ‖u0‖ := by linarith [hz.1, hδu4]
    have hune : u0 ≠ 0 := norm_ne_zero_iff.mp hu0.ne'
    have hrad := sub24Prot_04E_radMap_deriv_bij hR12 u0 hune (hrFn_pos z hz)
    have hinj : Function.Injective (fderiv ℝ F z) := by
      rw [injective_iff_map_eq_zero]; intro dw hdw
      have hfdF := (hF_cd.contDiffAt (hU_open.mem_nhds hz)).differentiableAt (by simp) |>.hasFDerivAt
      have hline : HasDerivAt (fun s : ℝ => z + s • dw) dw (0 : ℝ) :=
        (((hasDerivAt_id (0 : ℝ)).smul_const dw).const_add z).congr_deriv (one_smul _ _)
      have hfdF0 : HasFDerivAt F (fderiv ℝ F z) (z + (0 : ℝ) • dw) := by
        simpa only [zero_smul, add_zero] using hfdF
      have hγ : HasDerivAt (fun s : ℝ => F (z + s • dw)) 0 (0 : ℝ) := by
        have h1 := hfdF0.comp_hasDerivAt (0 : ℝ) hline
        rwa [show (fderiv ℝ F z) dw = 0 from hdw] at h1
      set du := euc4FstCLM dw
      set dn := euc4SndCLM dw
      have hdu : du = 0 := by
        have hrad_d : DifferentiableAt ℝ (fun y : Euc 2 => (rFn ‖y‖ * ‖y‖⁻¹) • y) u0 := by
          have hnorm : ContDiffAt ℝ ∞ (fun y : Euc 2 => ‖y‖) u0 := contDiffAt_id.norm ℝ hune
          exact (((hrFn_cd.contDiffAt.comp u0 hnorm).mul (hnorm.inv hu0.ne')).smul
            contDiffAt_id).differentiableAt (by simp)
        have hrad_d0 : HasFDerivAt (fun y : Euc 2 => (rFn ‖y‖ * ‖y‖⁻¹) • y)
            (fderiv ℝ (fun y : Euc 2 => (rFn ‖y‖ * ‖y‖⁻¹) • y) u0) (u0 + (0 : ℝ) • du) := by
          simpa only [zero_smul, add_zero] using hrad_d.hasFDerivAt
        have hl : HasDerivAt (fun s : ℝ => u0 + s • du) du (0 : ℝ) :=
          (((hasDerivAt_id (0 : ℝ)).smul_const du).const_add u0).congr_deriv (one_smul _ _)
        have h1 := hrad_d0.comp_hasDerivAt (0 : ℝ) hl
        have h2 : HasDerivAt (fun s : ℝ => (rFn ‖u0 + s • du‖ * ‖u0 + s • du‖⁻¹) • (u0 + s • du)) 0 (0 : ℝ) := by
          have h2' := (euc4SndCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ).congr_deriv (map_zero euc4SndCLM)
          refine h2'.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
          change (rFn ‖u0 + s • du‖ * ‖u0 + s • du‖⁻¹) • (u0 + s • du) = (euc4ToEuc2Prod (F (z + s • dw))).2
          have hadd : (euc4ToEuc2Prod (z + s • dw)).1 = u0 + s • du := by
            change euc4FstCLM (z + s • dw) = _; rw [map_add, map_smul]; rfl
          dsimp only [F]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hadd]
        exact hrad.1 ((h1.unique h2).trans (map_zero _).symm)
      have hdn : dn = 0 := by
        have hψ_d : HasFDerivAt ψ (fderiv ℝ ψ (ε • n0)) (ε • n0) :=
          ((hψ_cd.contDiffAt (hU₂.mem_nhds (hBall_U₂ (hεn_ball z hz)))).differentiableAt (by simp)).hasFDerivAt
        have hψ_d0 : HasFDerivAt ψ (fderiv ℝ ψ (ε • n0)) (ε • (n0 + (0 : ℝ) • dn)) := by
          simpa only [zero_smul, add_zero] using hψ_d
        have hnl : HasDerivAt (fun s : ℝ => n0 + s • dn) dn (0 : ℝ) :=
          (((hasDerivAt_id (0 : ℝ)).smul_const dn).const_add n0).congr_deriv (one_smul _ _)
        have h1_lin : HasDerivAt (fun s : ℝ => ψ 0 + ε • L (n0 + s • dn)) (ε • L dn) (0 : ℝ) :=
          ((L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hnl).const_smul ε).const_add (ψ 0)
        have h1_curv : HasDerivAt (fun s : ℝ => ψ (ε • (n0 + s • dn)))
            (fderiv ℝ ψ (ε • n0) (ε • dn)) (0 : ℝ) :=
          hψ_d0.comp_hasDerivAt (0 : ℝ) (hnl.const_smul ε)
        have h1 : HasDerivAt (fun s : ℝ =>
            (1 - αFn ‖u0‖) • (ψ 0 + ε • L (n0 + s • dn)) + αFn ‖u0‖ • ψ (ε • (n0 + s • dn)))
            ((1 - αFn ‖u0‖) • (ε • L dn) + αFn ‖u0‖ • (fderiv ℝ ψ (ε • n0) (ε • dn))) (0 : ℝ) :=
          (h1_lin.const_smul (1 - αFn ‖u0‖)).add (h1_curv.const_smul (αFn ‖u0‖))
        have h2 : HasDerivAt (fun s : ℝ =>
            (1 - αFn ‖u0‖) • (ψ 0 + ε • L (n0 + s • dn)) + αFn ‖u0‖ • ψ (ε • (n0 + s • dn))) 0 (0 : ℝ) := by
          have h2' := (euc4FstCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ).congr_deriv (map_zero euc4FstCLM)
          refine h2'.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
          change _ = (euc4ToEuc2Prod (F (z + s • dw))).1
          have hus : (euc4ToEuc2Prod (z + s • dw)).1 = u0 := by
            have hdu' : euc4FstCLM dw = 0 := hdu
            change euc4FstCLM (z + s • dw) = u0; rw [map_add, map_smul, hdu', smul_zero, add_zero]; rfl
          have hns : (euc4ToEuc2Prod (z + s • dw)).2 = n0 + s • dn := by
            change euc4SndCLM (z + s • dw) = _; rw [map_add, map_smul]; rfl
          dsimp only [F]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hus, hns]
        have heq0 := h1.unique h2
        rw [map_smul] at heq0
        have hrew : (1 - αFn ‖u0‖) • (ε • L dn) + αFn ‖u0‖ • (ε • fderiv ℝ ψ (ε • n0) dn) =
            ε • L dn + (αFn ‖u0‖ * ε) • (fderiv ℝ ψ (ε • n0) - L) dn := by
          simp only [sub_apply]; module
        rw [hrew] at heq0
        have heq_norm : ε * ‖L dn‖ = |(αFn ‖u0‖ * ε)| * ‖(fderiv ℝ ψ (ε • n0) - L) dn‖ := by
          have h1' : ε • L dn = -((αFn ‖u0‖ * ε) • (fderiv ℝ ψ (ε • n0) - L) dn) :=
            eq_neg_of_add_eq_zero_left heq0
          have h2' := congrArg norm h1'
          rw [norm_neg, norm_smul, norm_smul, Real.norm_of_nonneg hε0.le, Real.norm_eq_abs] at h2'
          exact h2'
        have hαb := hα_mem ‖u0‖
        have hαabs : |αFn ‖u0‖ * ε| ≤ ε := by
          rw [abs_of_nonneg (mul_nonneg hαb.1 hε0.le)]; nlinarith
        have hdiff_le : ‖(fderiv ℝ ψ (ε • n0) - L) dn‖ ≤ (1 / (4 * c_inv)) * ‖dn‖ :=
          ((fderiv ℝ ψ (ε • n0) - L).le_opNorm dn).trans
            (mul_le_mul_of_nonneg_right (hBall_fderiv (ε • n0) (hεn_ball z hz)) (norm_nonneg dn))
        have hlow : ε * ‖dn‖ ≤ c_inv * (ε * ‖L dn‖) := by
          have := mul_le_mul_of_nonneg_left (hL_lower dn) hε0.le; linarith
        have hup : c_inv * (|(αFn ‖u0‖ * ε)| * ‖(fderiv ℝ ψ (ε • n0) - L) dn‖) ≤ (ε / 4) * ‖dn‖ := by
          have h1' : |(αFn ‖u0‖ * ε)| * ‖(fderiv ℝ ψ (ε • n0) - L) dn‖ ≤ ε * ((1 / (4 * c_inv)) * ‖dn‖) :=
            mul_le_mul hαabs hdiff_le (norm_nonneg _) hε0.le
          have h2' := mul_le_mul_of_nonneg_left h1' hc_pos.le
          have h3' : c_inv * (ε * ((1 / (4 * c_inv)) * ‖dn‖)) = (ε / 4) * ‖dn‖ := by
            field_simp [hc_pos.ne']
          linarith
        have hdn0 : ‖dn‖ = 0 := by nlinarith [norm_nonneg dn, heq_norm]
        exact norm_eq_zero.mp hdn0
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod dw]
      have h0 : euc4ToEuc2Prod dw = (0, 0) := Prod.ext hdu hdn
      rw [h0]; ext i; fin_cases i <;> simp [euc2ProdToEuc4]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  -- Global injectivity on `cdx25B_annulus`:
  have hF_inj : Set.InjOn F cdx25B_annulus := fun z₁ hz₁ z₂ hz₂ hEq => by
    have hfst := congrArg (fun x => (euc4ToEuc2Prod x).1) hEq
    have hsnd := congrArg (fun x => (euc4ToEuc2Prod x).2) hEq
    dsimp only [F] at hfst hsnd
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at hfst hsnd
    have hu10 : 0 < ‖(euc4ToEuc2Prod z₁).1‖ := by linarith [hz₁.1]
    have hu20 : 0 < ‖(euc4ToEuc2Prod z₂).1‖ := by linarith [hz₂.1]
    have hr1p := hrFn_pos z₁ (hU_sub hz₁)
    have hr2p := hrFn_pos z₂ (hU_sub hz₂)
    have hnorm_v := congrArg norm hsnd
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (mul_nonneg hr1p.le (inv_nonneg.mpr hu10.le)),
      Real.norm_of_nonneg (mul_nonneg hr2p.le (inv_nonneg.mpr hu20.le)),
      mul_assoc, inv_mul_cancel₀ hu10.ne', mul_one,
      mul_assoc, inv_mul_cancel₀ hu20.ne', mul_one] at hnorm_v
    have hru_eq : ‖(euc4ToEuc2Prod z₁).1‖ = ‖(euc4ToEuc2Prod z₂).1‖ := by
      dsimp only [rFn] at hnorm_v; nlinarith
    rw [← hru_eq] at hsnd hfst
    have hu_eq : (euc4ToEuc2Prod z₁).1 = (euc4ToEuc2Prod z₂).1 :=
      smul_right_injective (Euc 2) (mul_ne_zero hr1p.ne' (inv_ne_zero hu10.ne')) hsnd
    set n₁ := (euc4ToEuc2Prod z₁).2
    set n₂ := (euc4ToEuc2Prod z₂).2
    have hsub0 : ε • L (n₁ - n₂) + αFn ‖(euc4ToEuc2Prod z₁).1‖ • (g (ε • n₁) - g (ε • n₂)) = 0 := by
      have h1 : ((1 - αFn ‖(euc4ToEuc2Prod z₁).1‖) • (ψ 0 + ε • L n₁) +
            αFn ‖(euc4ToEuc2Prod z₁).1‖ • ψ (ε • n₁)) -
          ((1 - αFn ‖(euc4ToEuc2Prod z₁).1‖) • (ψ 0 + ε • L n₂) +
            αFn ‖(euc4ToEuc2Prod z₁).1‖ • ψ (ε • n₂)) = 0 := sub_eq_zero.mpr hfst
      have h2 : ((1 - αFn ‖(euc4ToEuc2Prod z₁).1‖) • (ψ 0 + ε • L n₁) +
            αFn ‖(euc4ToEuc2Prod z₁).1‖ • ψ (ε • n₁)) -
          ((1 - αFn ‖(euc4ToEuc2Prod z₁).1‖) • (ψ 0 + ε • L n₂) +
            αFn ‖(euc4ToEuc2Prod z₁).1‖ • ψ (ε • n₂)) =
          ε • L (n₁ - n₂) + αFn ‖(euc4ToEuc2Prod z₁).1‖ • (g (ε • n₁) - g (ε • n₂)) := by
        dsimp only [g]; rw [map_sub, map_smul, map_smul]; module
      rwa [h2] at h1
    have hαb := hα_mem ‖(euc4ToEuc2Prod z₁).1‖
    have hnorm_eq : ε * ‖L (n₁ - n₂)‖ = αFn ‖(euc4ToEuc2Prod z₁).1‖ * ‖g (ε • n₁) - g (ε • n₂)‖ := by
      have h1 := eq_neg_of_add_eq_zero_left hsub0
      have h2 := congrArg norm h1
      rw [norm_neg, norm_smul, norm_smul, Real.norm_of_nonneg hε0.le, Real.norm_of_nonneg hαb.1] at h2
      exact h2
    have hglip := hg_lip (ε • n₁) (hεn_ball z₁ (hU_sub hz₁)) (ε • n₂) (hεn_ball z₂ (hU_sub hz₂))
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hε0.le] at hglip
    have hlow : ε * ‖n₁ - n₂‖ ≤ c_inv * (ε * ‖L (n₁ - n₂)‖) := by
      have := mul_le_mul_of_nonneg_left (hL_lower (n₁ - n₂)) hε0.le; linarith
    have hup : c_inv * (αFn ‖(euc4ToEuc2Prod z₁).1‖ * ‖g (ε • n₁) - g (ε • n₂)‖) ≤
        (ε / 4) * ‖n₁ - n₂‖ := by
      have h1' : αFn ‖(euc4ToEuc2Prod z₁).1‖ * ‖g (ε • n₁) - g (ε • n₂)‖ ≤
          1 * ((1 / (4 * c_inv)) * (ε * ‖n₁ - n₂‖)) :=
        mul_le_mul hαb.2 hglip (norm_nonneg _) zero_le_one
      have h2' := mul_le_mul_of_nonneg_left h1' hc_pos.le
      have h3' : c_inv * (1 * ((1 / (4 * c_inv)) * (ε * ‖n₁ - n₂‖))) = (ε / 4) * ‖n₁ - n₂‖ := by
        field_simp [hc_pos.ne']
      linarith
    have hn_eq : n₁ = n₂ := sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (n₁ - n₂), hnorm_eq]))
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂]
    congr 1; exact Prod.ext hu_eq hn_eq
  refine ⟨{
    U := U, F := F, hU := hU_open, hSub := hU_sub,
    hcd := contMDiffOn_iff_contDiffOn.mpr hF_cd,
    hbij := fun z hz => by simpa [chartAt, Function.comp_def] using hF_bij z hz,
    hinj := hF_inj }, ?_, ?_, ?_⟩
  · intro q
    have hu1 : ‖q.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    change F (euc2ProdToEuc4 (q.1.1.1, q.1.2.1)) = _
    dsimp only [F, rFn, αFn]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    dsimp only; rw [hu1]
    cases toCurved <;> simp [Real.smoothTransition.zero_of_nonpos]
  · intro q
    have hu1 : ‖q.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have h32 : ‖(3 / 2 : ℝ) • q.1.1.1‖ = 3 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2), hu1, mul_one]
    change F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = _
    dsimp only [F, rFn, αFn]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    dsimp only; rw [h32, smul_smul]
    have ht1 : 2 * ((3 / 2 : ℝ) - 1) = 1 := by ring
    have hr32 : (R_1 + (R_2 - R_1) * 1) * (3 / 2 : ℝ)⁻¹ * (3 / 2) = R_2 := by
      field_simp; ring
    rw [ht1, Real.smoothTransition.one_of_one_le le_rfl, hr32]
    cases toCurved <;> simp
  · intro z hz
    dsimp only [F]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hu0 : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1]
    have hrp := hrFn_pos z (hU_sub hz)
    have hvn : ‖(rFn ‖(euc4ToEuc2Prod z).1‖ * ‖(euc4ToEuc2Prod z).1‖⁻¹) • (euc4ToEuc2Prod z).1‖ =
        rFn ‖(euc4ToEuc2Prod z).1‖ := by
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hrp.le (inv_nonneg.mpr hu0.le)),
        mul_assoc, inv_mul_cancel₀ hu0.ne', mul_one]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hsub : ((1 - αFn ‖(euc4ToEuc2Prod z).1‖) • (ψ 0 + ε • L (euc4ToEuc2Prod z).2) +
            αFn ‖(euc4ToEuc2Prod z).1‖ • ψ (ε • (euc4ToEuc2Prod z).2)) - ψ 0 =
          ε • L (euc4ToEuc2Prod z).2 + αFn ‖(euc4ToEuc2Prod z).1‖ • (g (ε • (euc4ToEuc2Prod z).2) - g 0) := by
        dsimp only [g]; rw [map_zero, add_zero, sub_self, sub_zero, map_smul]; module
      rw [hsub]
      have hαb := hα_mem ‖(euc4ToEuc2Prod z).1‖
      have hg0 := hg_lip (ε • (euc4ToEuc2Prod z).2) (hεn_ball z (hU_sub hz)) 0 (mem_closedBall_self hrlip0.le)
      rw [sub_zero, norm_smul, Real.norm_of_nonneg hε0.le] at hg0
      calc ‖ε • L (euc4ToEuc2Prod z).2 + αFn ‖(euc4ToEuc2Prod z).1‖ • (g (ε • (euc4ToEuc2Prod z).2) - g 0)‖
          ≤ ‖ε • L (euc4ToEuc2Prod z).2‖ + ‖αFn ‖(euc4ToEuc2Prod z).1‖ • (g (ε • (euc4ToEuc2Prod z).2) - g 0)‖ :=
            norm_add_le _ _
        _ = ε * ‖L (euc4ToEuc2Prod z).2‖ + αFn ‖(euc4ToEuc2Prod z).1‖ * ‖g (ε • (euc4ToEuc2Prod z).2) - g 0‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hε0.le, Real.norm_of_nonneg hαb.1]
        _ ≤ ε * (‖L‖ * 1) + 1 * ((1 / (4 * c_inv)) * (ε * 1)) := by
            have h1 := (L.le_opNorm (euc4ToEuc2Prod z).2).trans (mul_le_mul_of_nonneg_left hz.2.2 (norm_nonneg L))
            have h2 := hg0.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz.2.2 hε0.le) (by positivity))
            exact add_le_add (mul_le_mul_of_nonneg_left h1 hε0.le) (mul_le_mul hαb.2 h2 (norm_nonneg _) zero_le_one)
        _ ≤ C_bd * ε := by dsimp only [C_bd]; nlinarith
    · rw [hvn]; dsimp only [rFn]; nlinarith [hz.1]
    · rw [hvn]; dsimp only [rFn]; nlinarith [hz.2.1]
    · intro hzo; rw [hvn]; dsimp only [rFn]; nlinarith [hzo.2.1]

end LinearizeFrame

/-! ## Section 3: `GL⁺(2, ℝ)` Linear Frame Isotopy Collar (`sub24Prot_04E_gl2_reframe_annulus`) -/

section GL2Reframe

/-- **2D Linear Frame Isotopy Collar (`sub24Prot_04E_gl2_reframe_annulus`)**:
For any center `a₀ : Euc 2` and any two bijective linear frames `L₁, L₂ : Euc 2 →L[ℝ] Euc 2`,
selects the orientation-matching reflection bit `b : Bool` and smoothly isotopes `(a₀ + L₁ n, R_1 • u)`
onto `(a₀ + L₂ (tgReflX2D b n), R_2 • u)` inside `closedBall a₀ (C * ‖L₁‖) × {R_1 ≤ ‖v‖ ≤ R_2}`. -/
theorem sub24Prot_04E_gl2_reframe_annulus
    (a₀ : Euc 2) (L₁ L₂ : Euc 2 →L[ℝ] Euc 2)
    (hL₁ : Function.Bijective L₁) (hL₂ : Function.Bijective L₂) :
    ∃ (b : Bool) (C : ℝ), 1 ≤ C ∧
      ∀ {ε₁ ε₂ R_1 R_2 : ℝ}, 0 < ε₁ → 0 < ε₂ → 0 < R_1 → R_1 < R_2 →
        ∃ A : Cdx25B2RegularAnnulus Euc4,
          (∀ q : attachingRegion,
            A.F (handleToEuc4 q.1) = euc2ProdToEuc4 (a₀ + ε₁ • L₁ q.1.2.1, R_1 • q.1.1.1)) ∧
          (∀ q : attachingRegion,
            A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
              euc2ProdToEuc4 (a₀ + ε₂ • L₂ (tgReflX2D b q.1.2.1), R_2 • q.1.1.1)) ∧
          (∀ z ∈ cdx25B_annulus,
            ‖(euc4ToEuc2Prod (A.F z)).1 - a₀‖ ≤ max ε₁ ε₂ * (C * ‖L₁‖) ∧
            R_1 ≤ ‖(euc4ToEuc2Prod (A.F z)).2‖ ∧
            ‖(euc4ToEuc2Prod (A.F z)).2‖ ≤ R_2 ∧
            (z ∈ cdx25B_openAnnulus → ‖(euc4ToEuc2Prod (A.F z)).2‖ < R_2)) := by
  let e₁ : Euc 2 ≃L[ℝ] Euc 2 := (LinearEquiv.ofBijective L₁.toLinearMap hL₁).toContinuousLinearEquiv
  let M₀ : Euc 2 →L[ℝ] Euc 2 := L₂.comp e₁.symm.toContinuousLinearMap
  have hM₀_bij : Function.Bijective M₀ := hL₂.comp e₁.symm.bijective
  have hM₀_det : LinearMap.det M₀.toLinearMap ≠ 0 := sub24Prot_04E_det_ne_zero_of_bij M₀ hM₀_bij
  have hb_ex : ∃ b : Bool, 0 < LinearMap.det ((L₂.comp (tgReflX2D b)).comp e₁.symm.toContinuousLinearMap).toLinearMap := by
    have hcomp : ∀ b : Bool,
        LinearMap.det ((L₂.comp (tgReflX2D b)).comp e₁.symm.toContinuousLinearMap).toLinearMap =
          LinearMap.det M₀.toLinearMap * (if b then 1 else -1) := fun b => by
      have h1 : ((L₂.comp (tgReflX2D b)).comp e₁.symm.toContinuousLinearMap).toLinearMap =
          (L₂.toLinearMap.comp (tgReflX2D b).toLinearMap).comp e₁.symm.toLinearMap := rfl
      have h2 : M₀.toLinearMap = L₂.toLinearMap.comp e₁.symm.toLinearMap := rfl
      rw [h1, LinearMap.det_comp, LinearMap.det_comp, h2, LinearMap.det_comp, sub24Prot_04E_det_tgReflX2D]
      ring
    rcases lt_or_gt_of_ne hM₀_det with hneg | hpos
    · exact ⟨false, by rw [hcomp false]; simp; linarith⟩
    · exact ⟨true, by rw [hcomp true]; simp; linarith⟩
  obtain ⟨b, hb_det⟩ := hb_ex
  let M : Euc 2 →L[ℝ] Euc 2 := (L₂.comp (tgReflX2D b)).comp e₁.symm.toContinuousLinearMap
  obtain ⟨γ, C, hC1, hγ_cd, hγ0, hγ1, hγ_bij, hγ_bd⟩ := cdx25B2_exists_gl2_pos_path M hb_det
  refine ⟨b, C, hC1, ?_⟩
  intro ε₁ ε₂ R_1 R_2 hε₁ hε₂ hR1 hR12
  let δ_u : ℝ := min (1 / 4 : ℝ) (R_1 / (4 * (R_2 - R_1)))
  have hδu0 : 0 < δ_u := lt_min (by norm_num) (by positivity)
  have hδu4 : δ_u ≤ 1 / 4 := min_le_left _ _
  let U : Set Euc4 :=
    {z : Euc4 | 1 - δ_u < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 3 / 2 + δ_u ∧
      ‖(euc4ToEuc2Prod z).2‖ < 2}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
      ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  have hU_sub : cdx25B_annulus ⊆ U := fun z hz =>
    ⟨by linarith [hz.1], by linarith [hz.2.1], by linarith [hz.2.2]⟩
  let rFn : ℝ → ℝ := fun s => R_1 + (R_2 - R_1) * (2 * (s - 1))
  let φFn : ℝ → ℝ := fun s => Real.smoothTransition (2 * (s - 1))
  let sFn : ℝ → ℝ := fun s => ε₁ + (ε₂ - ε₁) * φFn s
  have hsFn_pos : ∀ s : ℝ, 0 < sFn s := fun s => by
    have h0 := Real.smoothTransition.nonneg (2 * (s - 1))
    have h1 := Real.smoothTransition.le_one (2 * (s - 1))
    dsimp only [sFn, φFn]
    rcases le_total ε₁ ε₂ with hle | hge <;> nlinarith
  have hsFn_le : ∀ s : ℝ, sFn s ≤ max ε₁ ε₂ := fun s => by
    have h0 := Real.smoothTransition.nonneg (2 * (s - 1))
    have h1 := Real.smoothTransition.le_one (2 * (s - 1))
    dsimp only [sFn, φFn]
    rcases le_total ε₁ ε₂ with hle | hge
    · rw [max_eq_right hle]; nlinarith
    · rw [max_eq_left hge]; nlinarith
  have hrFn_pos : ∀ z ∈ U, 0 < rFn ‖(euc4ToEuc2Prod z).1‖ := fun z hz => by
    have h1 : δ_u ≤ R_1 / (4 * (R_2 - R_1)) := min_le_right _ _
    have h2 : 4 * (R_2 - R_1) * δ_u ≤ R_1 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (R_2 - R_1))).mp h1; linarith
    dsimp only [rFn]; nlinarith [hz.1]
  have hrFn_cd : ContDiff ℝ ∞ rFn :=
    contDiff_const.add (contDiff_const.mul (contDiff_const.mul (contDiff_id.sub contDiff_const)))
  have hφFn_cd : ContDiff ℝ ∞ φFn :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hsFn_cd : ContDiff ℝ ∞ sFn :=
    contDiff_const.add (contDiff_const.mul hφFn_cd)
  let F : Euc4 → Euc4 := fun z =>
    let u := (euc4ToEuc2Prod z).1
    let n := (euc4ToEuc2Prod z).2
    euc2ProdToEuc4 (a₀ + sFn ‖u‖ • γ (φFn ‖u‖) (L₁ n), (rFn ‖u‖ * ‖u‖⁻¹) • u)
  have hF_cd : ContDiffOn ℝ ∞ F U := fun z hz => by
    have hu0 : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1, hδu4]
    have hune : euc4FstCLM z ≠ 0 := norm_ne_zero_iff.mp hu0.ne'
    have hnorm : ContDiffAt ℝ ∞ (fun x : Euc4 => ‖euc4FstCLM x‖) z :=
      euc4FstCLM.contDiff.contDiffAt.norm ℝ hune
    have hs_at : ContDiffAt ℝ ∞ (fun x : Euc4 => sFn ‖euc4FstCLM x‖) z :=
      hsFn_cd.contDiffAt.comp z hnorm
    have hγ_at : ContDiffAt ℝ ∞ (fun x : Euc4 => γ (φFn ‖euc4FstCLM x‖)) z :=
      (hγ_cd.comp hφFn_cd).contDiffAt.comp z hnorm
    have ha_at : ContDiffAt ℝ ∞ (fun x : Euc4 => a₀ + sFn ‖euc4FstCLM x‖ • (γ (φFn ‖euc4FstCLM x‖)) (L₁ (euc4SndCLM x))) z :=
      contDiffAt_const.add (hs_at.smul (hγ_at.clm_apply (L₁.contDiff.contDiffAt.comp z euc4SndCLM.contDiff.contDiffAt)))
    have hv_at : ContDiffAt ℝ ∞ (fun x : Euc4 => (rFn ‖euc4FstCLM x‖ * ‖euc4FstCLM x‖⁻¹) • euc4FstCLM x) z :=
      (((hrFn_cd.contDiffAt.comp z hnorm).mul (hnorm.inv hu0.ne')).smul euc4FstCLM.contDiff.contDiffAt)
    exact (euc2ProdToEuc4CLM.contDiff.contDiffAt.comp z (ha_at.prodMk hv_at)).contDiffWithinAt
  have hF_bij : ∀ z ∈ U, Function.Bijective (fderiv ℝ F z) := fun z hz => by
    set u0 := (euc4ToEuc2Prod z).1
    set n0 := (euc4ToEuc2Prod z).2
    have hu0 : 0 < ‖u0‖ := by linarith [hz.1, hδu4]
    have hune : u0 ≠ 0 := norm_ne_zero_iff.mp hu0.ne'
    have hrad := sub24Prot_04E_radMap_deriv_bij hR12 u0 hune (hrFn_pos z hz)
    have hinj : Function.Injective (fderiv ℝ F z) := by
      rw [injective_iff_map_eq_zero]; intro dw hdw
      have hfdF := (hF_cd.contDiffAt (hU_open.mem_nhds hz)).differentiableAt (by simp) |>.hasFDerivAt
      have hline : HasDerivAt (fun s : ℝ => z + s • dw) dw (0 : ℝ) :=
        (((hasDerivAt_id (0 : ℝ)).smul_const dw).const_add z).congr_deriv (one_smul _ _)
      have hfdF0 : HasFDerivAt F (fderiv ℝ F z) (z + (0 : ℝ) • dw) := by
        simpa only [zero_smul, add_zero] using hfdF
      have hγ_line : HasDerivAt (fun s : ℝ => F (z + s • dw)) 0 (0 : ℝ) := by
        have h1 := hfdF0.comp_hasDerivAt (0 : ℝ) hline
        rwa [show (fderiv ℝ F z) dw = 0 from hdw] at h1
      set du := euc4FstCLM dw
      set dn := euc4SndCLM dw
      have hdu : du = 0 := by
        have hrad_d : DifferentiableAt ℝ (fun y : Euc 2 => (rFn ‖y‖ * ‖y‖⁻¹) • y) u0 := by
          have hnorm : ContDiffAt ℝ ∞ (fun y : Euc 2 => ‖y‖) u0 := contDiffAt_id.norm ℝ hune
          exact (((hrFn_cd.contDiffAt.comp u0 hnorm).mul (hnorm.inv hu0.ne')).smul
            contDiffAt_id).differentiableAt (by simp)
        have hrad_d0 : HasFDerivAt (fun y : Euc 2 => (rFn ‖y‖ * ‖y‖⁻¹) • y)
            (fderiv ℝ (fun y : Euc 2 => (rFn ‖y‖ * ‖y‖⁻¹) • y) u0) (u0 + (0 : ℝ) • du) := by
          simpa only [zero_smul, add_zero] using hrad_d.hasFDerivAt
        have hl : HasDerivAt (fun s : ℝ => u0 + s • du) du (0 : ℝ) :=
          (((hasDerivAt_id (0 : ℝ)).smul_const du).const_add u0).congr_deriv (one_smul _ _)
        have h1 := hrad_d0.comp_hasDerivAt (0 : ℝ) hl
        have h2 : HasDerivAt (fun s : ℝ => (rFn ‖u0 + s • du‖ * ‖u0 + s • du‖⁻¹) • (u0 + s • du)) 0 (0 : ℝ) := by
          have h2' := (euc4SndCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ_line).congr_deriv (map_zero euc4SndCLM)
          refine h2'.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
          change (rFn ‖u0 + s • du‖ * ‖u0 + s • du‖⁻¹) • (u0 + s • du) = (euc4ToEuc2Prod (F (z + s • dw))).2
          have hadd : (euc4ToEuc2Prod (z + s • dw)).1 = u0 + s • du := by
            change euc4FstCLM (z + s • dw) = _; rw [map_add, map_smul]; rfl
          dsimp only [F]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hadd]
        exact hrad.1 ((h1.unique h2).trans (map_zero _).symm)
      have hdn : dn = 0 := by
        have hnl : HasDerivAt (fun s : ℝ => n0 + s • dn) dn (0 : ℝ) :=
          (((hasDerivAt_id (0 : ℝ)).smul_const dn).const_add n0).congr_deriv (one_smul _ _)
        have h1 : HasDerivAt (fun s : ℝ => a₀ + sFn ‖u0‖ • γ (φFn ‖u0‖) (L₁ (n0 + s • dn)))
            (sFn ‖u0‖ • γ (φFn ‖u0‖) (L₁ dn)) (0 : ℝ) :=
          ((((γ (φFn ‖u0‖)).comp L₁).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hnl).const_smul (sFn ‖u0‖)).const_add a₀
        have h2 : HasDerivAt (fun s : ℝ => a₀ + sFn ‖u0‖ • γ (φFn ‖u0‖) (L₁ (n0 + s • dn))) 0 (0 : ℝ) := by
          have h2' := (euc4FstCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ_line).congr_deriv (map_zero euc4FstCLM)
          refine h2'.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
          change _ = (euc4ToEuc2Prod (F (z + s • dw))).1
          have hus : (euc4ToEuc2Prod (z + s • dw)).1 = u0 := by
            have hdu' : euc4FstCLM dw = 0 := hdu
            change euc4FstCLM (z + s • dw) = u0; rw [map_add, map_smul, hdu', smul_zero, add_zero]; rfl
          have hns : (euc4ToEuc2Prod (z + s • dw)).2 = n0 + s • dn := by
            change euc4SndCLM (z + s • dw) = _; rw [map_add, map_smul]; rfl
          dsimp only [F]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hus, hns]
        have h0 := (smul_eq_zero.mp (h1.unique h2)).resolve_left (hsFn_pos ‖u0‖).ne'
        have hgb := hγ_bij (φFn ‖u0‖) (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
        exact hL₁.1 (hgb.1 (h0.trans (map_zero _).symm) |>.trans (map_zero _).symm)
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod dw]
      have h0 : euc4ToEuc2Prod dw = (0, 0) := Prod.ext hdu hdn
      rw [h0]; ext i; fin_cases i <;> simp [euc2ProdToEuc4]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hF_inj : Set.InjOn F cdx25B_annulus := fun z₁ hz₁ z₂ hz₂ hEq => by
    have hfst := congrArg (fun x => (euc4ToEuc2Prod x).1) hEq
    have hsnd := congrArg (fun x => (euc4ToEuc2Prod x).2) hEq
    dsimp only [F] at hfst hsnd
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at hfst hsnd
    have hu10 : 0 < ‖(euc4ToEuc2Prod z₁).1‖ := by linarith [hz₁.1]
    have hu20 : 0 < ‖(euc4ToEuc2Prod z₂).1‖ := by linarith [hz₂.1]
    have hr1p := hrFn_pos z₁ (hU_sub hz₁)
    have hr2p := hrFn_pos z₂ (hU_sub hz₂)
    have hnorm_v := congrArg norm hsnd
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (mul_nonneg hr1p.le (inv_nonneg.mpr hu10.le)),
      Real.norm_of_nonneg (mul_nonneg hr2p.le (inv_nonneg.mpr hu20.le)),
      mul_assoc, inv_mul_cancel₀ hu10.ne', mul_one,
      mul_assoc, inv_mul_cancel₀ hu20.ne', mul_one] at hnorm_v
    have hru_eq : ‖(euc4ToEuc2Prod z₁).1‖ = ‖(euc4ToEuc2Prod z₂).1‖ := by
      dsimp only [rFn] at hnorm_v; nlinarith
    rw [← hru_eq] at hsnd hfst
    have hu_eq : (euc4ToEuc2Prod z₁).1 = (euc4ToEuc2Prod z₂).1 :=
      smul_right_injective (Euc 2) (mul_ne_zero hr1p.ne' (inv_ne_zero hu10.ne')) hsnd
    have hgb := hγ_bij (φFn ‖(euc4ToEuc2Prod z₁).1‖) (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
    have hn_eq : (euc4ToEuc2Prod z₁).2 = (euc4ToEuc2Prod z₂).2 :=
      hL₁.1 (hgb.1 (smul_right_injective (Euc 2) (hsFn_pos _).ne' (add_left_cancel hfst)))
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂]
    congr 1; exact Prod.ext hu_eq hn_eq
  refine ⟨{
    U := U, F := F, hU := hU_open, hSub := hU_sub,
    hcd := contMDiffOn_iff_contDiffOn.mpr hF_cd,
    hbij := fun z hz => by simpa [chartAt, Function.comp_def] using hF_bij z hz,
    hinj := hF_inj }, ?_, ?_, ?_⟩
  · intro q
    have hu1 : ‖q.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    change F (euc2ProdToEuc4 (q.1.1.1, q.1.2.1)) = _
    dsimp only [F, rFn, sFn, φFn]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    dsimp only; rw [hu1]; simp [Real.smoothTransition.zero_of_nonpos, hγ0]
  · intro q
    have hu1 : ‖q.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have h32 : ‖(3 / 2 : ℝ) • q.1.1.1‖ = 3 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2), hu1, mul_one]
    change F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = _
    dsimp only [F, rFn, sFn, φFn]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    dsimp only; rw [h32, smul_smul]
    have ht1 : 2 * ((3 / 2 : ℝ) - 1) = 1 := by ring
    have hr32 : (R_1 + (R_2 - R_1) * 1) * (3 / 2 : ℝ)⁻¹ * (3 / 2) = R_2 := by
      field_simp; ring
    have hs32 : ε₁ + (ε₂ - ε₁) * 1 = ε₂ := by ring
    have hMapp : M (L₁ q.1.2.1) = L₂ (tgReflX2D b q.1.2.1) := by
      dsimp only [M]
      change L₂ (tgReflX2D b (e₁.symm (e₁ q.1.2.1))) = _
      rw [e₁.symm_apply_apply]
    rw [ht1, Real.smoothTransition.one_of_one_le le_rfl, hs32, hγ1, hMapp, hr32]
  · intro z hz
    dsimp only [F]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hu0 : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1]
    have hrp := hrFn_pos z (hU_sub hz)
    have hvn : ‖(rFn ‖(euc4ToEuc2Prod z).1‖ * ‖(euc4ToEuc2Prod z).1‖⁻¹) • (euc4ToEuc2Prod z).1‖ =
        rFn ‖(euc4ToEuc2Prod z).1‖ := by
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hrp.le (inv_nonneg.mpr hu0.le)),
        mul_assoc, inv_mul_cancel₀ hu0.ne', mul_one]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hsFn_pos _).le]
      have hgb := hγ_bd (φFn ‖(euc4ToEuc2Prod z).1‖) (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
      have h1 : ‖γ (φFn ‖(euc4ToEuc2Prod z).1‖) (L₁ (euc4ToEuc2Prod z).2)‖ ≤ C * ‖L₁‖ := by
        calc ‖γ (φFn ‖(euc4ToEuc2Prod z).1‖) (L₁ (euc4ToEuc2Prod z).2)‖
            ≤ ‖γ (φFn ‖(euc4ToEuc2Prod z).1‖)‖ * ‖L₁ (euc4ToEuc2Prod z).2‖ :=
              (γ (φFn ‖(euc4ToEuc2Prod z).1‖)).le_opNorm _
          _ ≤ C * (‖L₁‖ * 1) :=
              mul_le_mul hgb ((L₁.le_opNorm _).trans (mul_le_mul_of_nonneg_left hz.2.2 (norm_nonneg L₁)))
                (norm_nonneg _) (by linarith)
          _ = C * ‖L₁‖ := by ring
      exact mul_le_mul (hsFn_le _) h1 (norm_nonneg _) (lt_of_lt_of_le hε₁ (le_max_left _ _)).le
    · rw [hvn]; dsimp only [rFn]; nlinarith [hz.1]
    · rw [hvn]; dsimp only [rFn]; nlinarith [hz.2.1]
    · intro hzo; rw [hvn]; dsimp only [rFn]; nlinarith [hzo.2.1]

end GL2Reframe

/-! ## Section 4: Universal Curved-to-Curved 2D Frame Matcher (`sub24Prot_04E_match_curved_2d_frames_euc4`) -/

section MatchCurvedFrames

/-- **Universal Curved-to-Curved 2D Frame Matcher (`sub24Prot_04E_match_curved_2d_frames_euc4`)**:
Matches ANY two `C^∞` 2D normal frames `ψ₁(ε₁ • n)` and `ψ₂(ε₂ • tgReflX2D b n)` sharing center
`ψ₁ 0 = ψ₂ 0 = a₀` along `R_1 • u → R_2 • u`, confined inside
`ball a₀ (max (C₁ * ε₁) (C₂ * ε₂) + δ_box) × {R_1 - δ_box < ‖v‖ < R_2 + δ_box}`! -/
theorem sub24Prot_04E_match_curved_2d_frames_euc4
    {U₁ U₂ : Set (Euc 2)} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (h0₁ : (0 : Euc 2) ∈ U₁) (h0₂ : (0 : Euc 2) ∈ U₂)
    {ψ₁ ψ₂ : Euc 2 → Euc 2}
    (hψ₁_cd : ContDiffOn ℝ ∞ ψ₁ U₁) (hψ₂_cd : ContDiffOn ℝ ∞ ψ₂ U₂)
    (hψ₁_bij : Function.Bijective (fderiv ℝ ψ₁ 0))
    (hψ₂_bij : Function.Bijective (fderiv ℝ ψ₂ 0))
    (hCenter : ψ₁ 0 = ψ₂ 0) :
    ∃ (b : Bool) (ε₁_max ε₂_max C₁ C₂ : ℝ),
      0 < ε₁_max ∧ 0 < ε₂_max ∧ 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {ε₁ ε₂ R_1 R_2 δ_box : ℝ},
        0 < ε₁ → ε₁ ≤ ε₁_max → 0 < ε₂ → ε₂ ≤ ε₂_max →
        0 < R_1 → R_1 < R_2 → 0 < δ_box →
        ∃ A : Cdx25B2RegularAnnulus Euc4,
          (∀ q : attachingRegion,
            A.F (handleToEuc4 q.1) = euc2ProdToEuc4 (ψ₁ (ε₁ • q.1.2.1), R_1 • q.1.1.1)) ∧
          (∀ q : attachingRegion,
            A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
              euc2ProdToEuc4 (ψ₂ (ε₂ • tgReflX2D b q.1.2.1), R_2 • q.1.1.1)) ∧
          (∀ z ∈ cdx25B_annulus,
            ‖(euc4ToEuc2Prod (A.F z)).1 - ψ₁ 0‖ < max (C₁ * ε₁) (C₂ * ε₂) + δ_box ∧
            R_1 - δ_box < ‖(euc4ToEuc2Prod (A.F z)).2‖ ∧
            ‖(euc4ToEuc2Prod (A.F z)).2‖ < R_2 + δ_box) := by
  set a₀ := ψ₁ 0
  obtain ⟨ε₁_max, C₁_raw, hε₁0, hC₁0, hLin₁⟩ :=
    sub24Prot_04E_linearize_2d_frame_annulus hU₁ h0₁ hψ₁_cd hψ₁_bij false
  obtain ⟨b, C_gl, hCgl1, hGL⟩ :=
    sub24Prot_04E_gl2_reframe_annulus a₀ (fderiv ℝ ψ₁ 0) (fderiv ℝ ψ₂ 0) hψ₁_bij hψ₂_bij
  let ψ₂b : Euc 2 → Euc 2 := fun x => ψ₂ (tgReflX2D b x)
  let U₂b : Set (Euc 2) := tgReflX2D b ⁻¹' U₂
  have hU₂b : IsOpen U₂b := hU₂.preimage (tgReflX2D b).continuous
  have h0₂b : (0 : Euc 2) ∈ U₂b := by simpa [U₂b] using h0₂
  have hψ₂b_cd : ContDiffOn ℝ ∞ ψ₂b U₂b :=
    hψ₂_cd.comp (tgReflX2D b).contDiff.contDiffOn (fun _ hx => hx)
  have hψ₂b_fd : fderiv ℝ ψ₂b 0 = (fderiv ℝ ψ₂ 0).comp (tgReflX2D b) := by
    have h1 := ((hψ₂_cd.contDiffAt (hU₂.mem_nhds h0₂)).differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt ψ₂ (fderiv ℝ ψ₂ 0) (tgReflX2D b 0) := by simpa using h1
    exact (h2.comp 0 (tgReflX2D b).hasFDerivAt).fderiv
  have hψ₂b_bij : Function.Bijective (fderiv ℝ ψ₂b 0) := by
    rw [hψ₂b_fd]
    exact hψ₂_bij.comp ⟨fun x y h => by
      have h' : tgReflX2D b (tgReflX2D b x) = tgReflX2D b (tgReflX2D b y) := congrArg (tgReflX2D b) h
      rwa [tgReflX2D_invol, tgReflX2D_invol] at h',
      fun y => ⟨tgReflX2D b y, tgReflX2D_invol b y⟩⟩
  obtain ⟨ε₂_max, C₂_raw, hε₂0, hC₂0, hLin₂⟩ :=
    sub24Prot_04E_linearize_2d_frame_annulus hU₂b h0₂b hψ₂b_cd hψ₂b_bij true
  let C_mid : ℝ := C_gl * ‖fderiv ℝ ψ₁ 0‖
  let C₁ : ℝ := max C₁_raw C_mid
  let C₂ : ℝ := max C₂_raw C_mid
  refine ⟨b, ε₁_max, ε₂_max, C₁, C₂, hε₁0, hε₂0,
    lt_of_lt_of_le hC₁0 (le_max_left _ _), lt_of_lt_of_le hC₂0 (le_max_left _ _), ?_⟩
  intro ε₁ ε₂ R_1 R_2 δ_box hε₁ hε₁le hε₂ hε₂le hR1 hR12 hδbox
  let R_a : ℝ := R_1 + (R_2 - R_1) / 3
  let R_b : ℝ := R_1 + 2 * (R_2 - R_1) / 3
  have hR1a : R_1 < R_a := by dsimp only [R_a]; linarith
  have hRab : R_a < R_b := by dsimp only [R_a, R_b]; linarith
  have hRb2 : R_b < R_2 := by dsimp only [R_b]; linarith
  obtain ⟨A₁, hA₁_in, hA₁_out, hA₁_bd⟩ := hLin₁ hε₁ hε₁le hR1 hR1a
  obtain ⟨A₂, hA₂_in, hA₂_out, hA₂_bd⟩ := hGL hε₁ hε₂ (by linarith) hRab
  obtain ⟨A₃, hA₃_in, hA₃_out, hA₃_bd⟩ := hLin₂ hε₂ hε₂le (by linarith) hRb2
  let M_rad : ℝ := max (C₁ * ε₁) (C₂ * ε₂)
  have hC1_le : C₁_raw * ε₁ ≤ M_rad :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hε₁.le).trans (le_max_left _ _)
  have hC2_le : C₂_raw * ε₂ ≤ M_rad :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hε₂.le).trans (le_max_right _ _)
  have hCmid_le : max ε₁ ε₂ * C_mid ≤ M_rad := by
    rcases le_total ε₁ ε₂ with hle | hge
    · rw [max_eq_right hle]
      calc ε₂ * C_mid = C_mid * ε₂ := mul_comm _ _
        _ ≤ C₂ * ε₂ := mul_le_mul_of_nonneg_right (le_max_right _ _) hε₂.le
        _ ≤ M_rad := le_max_right _ _
    · rw [max_eq_left hge]
      calc ε₁ * C_mid = C_mid * ε₁ := mul_comm _ _
        _ ≤ C₁ * ε₁ := mul_le_mul_of_nonneg_right (le_max_right _ _) hε₁.le
        _ ≤ M_rad := le_max_left _ _
  let V_box : Set Euc4 :=
    {w : Euc4 | ‖(euc4ToEuc2Prod w).1 - a₀‖ < M_rad + δ_box ∧
      R_1 - δ_box < ‖(euc4ToEuc2Prod w).2‖ ∧ ‖(euc4ToEuc2Prod w).2‖ < R_2 + δ_box}
  have hVbox_open : IsOpen V_box :=
    (isOpen_lt (euc4FstCLM.continuous.sub continuous_const).norm continuous_const).inter
      ((isOpen_lt continuous_const euc4SndCLM.continuous.norm).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  let V_seam₁ : Set Euc4 := V_box ∩ {w : Euc4 | ‖(euc4ToEuc2Prod w).2‖ < R_b}
  have hVseam1_open : IsOpen V_seam₁ :=
    hVbox_open.inter (isOpen_lt euc4SndCLM.continuous.norm continuous_const)
  have hA1_in_V : ∀ z ∈ cdx25B_annulus, A₁.F z ∈ V_box := fun z hz => by
    obtain ⟨h1, h2, h3, _⟩ := hA₁_bd z hz
    exact ⟨by linarith, by linarith, by linarith⟩
  have hA2_in_V : ∀ z ∈ cdx25B_annulus, A₂.F z ∈ V_box := fun z hz => by
    obtain ⟨h1, h2, h3, _⟩ := hA₂_bd z hz
    exact ⟨by linarith, by linarith, by linarith⟩
  have hA3_in_V : ∀ z ∈ cdx25B_annulus, A₃.F z ∈ V_box := fun z hz => by
    obtain ⟨h1, h2, h3, _⟩ := hA₃_bd z hz
    have hψ₂b0 : ψ₂b 0 = a₀ := by dsimp only [ψ₂b]; rw [map_zero, ← hCenter]
    rw [hψ₂b0] at h1
    exact ⟨by linarith, by linarith, by linarith⟩
  -- Join `A₁` and `A₂` inside `V_seam₁`:
  obtain ⟨A₁₂, hA12_in, hA12_out, hA12_sub, hA12_sub_o⟩ :=
    cdx25B2_join_annuli A₁ A₂ hVseam1_open
      (fun q => by rw [hA₁_out q, hA₂_in q]; simp [a₀])
      (by
        rw [Set.disjoint_left]
        rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
        have h1 := (hA₁_bd z₁ ⟨hz₁.1, hz₁.2.1.le, hz₁.2.2⟩).2.2.2 hz₁
        have h2 := (hA₂_bd z₂ hz₂).2.1
        rw [← hEq] at h1; linarith)
      (fun q => by
        have hmem : handleToEuc4 q.1 ∈ cdx25B_annulus :=
          ⟨by simp [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, mem_sphere_zero_iff_norm.mp q.2],
           by simp [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, mem_sphere_zero_iff_norm.mp q.2]; norm_num,
           by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp q.1.2.2⟩
        refine ⟨hA2_in_V _ hmem, ?_⟩
        change ‖(euc4ToEuc2Prod (A₂.F (handleToEuc4 q.1))).2‖ < R_b
        rw [hA₂_in q, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
          Real.norm_of_nonneg (by linarith), mem_sphere_zero_iff_norm.mp q.2, mul_one]
        exact hRab)
  -- Join `A₁₂` and `A₃` inside `V_box`:
  have hSeam2 : ∀ q : attachingRegion,
      A₁₂.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = A₃.F (handleToEuc4 q.1) := fun q => by
    rw [hA12_out q, hA₂_out q, hA₃_in q]
    simp only [↓reduceIte, hψ₂b_fd, ContinuousLinearMap.comp_apply]
    have hψ₂b0 : ψ₂b 0 = a₀ := by dsimp only [ψ₂b]; rw [map_zero, ← hCenter]
    rw [hψ₂b0]
  have hDisj2 : Disjoint (A₁₂.F '' cdx25B_openAnnulus) (A₃.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]
    rintro y hy ⟨z₃, hz₃, rfl⟩
    have hge := (hA₃_bd z₃ hz₃).2.1
    rcases hA12_sub_o hy with (⟨z₁, hz₁, hEq⟩ | hvs) | ⟨z₂, hz₂, hEq⟩
    · have hle := (hA₁_bd z₁ hz₁).2.2.1; rw [hEq] at hle; linarith
    · have hlt : ‖(euc4ToEuc2Prod (A₃.F z₃)).2‖ < R_b := hvs.2; linarith
    · have hlt := (hA₂_bd z₂ ⟨hz₂.1, hz₂.2.1.le, hz₂.2.2⟩).2.2.2 hz₂; rw [hEq] at hlt; linarith
  obtain ⟨A, hA_in, hA_out, hA_sub, _⟩ :=
    cdx25B2_join_annuli A₁₂ A₃ hVbox_open hSeam2 hDisj2
      (fun q => hA3_in_V _
        ⟨by simp [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, mem_sphere_zero_iff_norm.mp q.2],
         by simp [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, mem_sphere_zero_iff_norm.mp q.2]; norm_num,
         by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp q.1.2.2⟩)
  refine ⟨A, ?_, ?_, ?_⟩
  · intro q; rw [hA_in q, hA12_in q, hA₁_in q]; simp
  · intro q; rw [hA_out q, hA₃_out q]; simp [ψ₂b, map_smul]
  · intro z hz
    have hmem : A.F z ∈ V_box := by
      rcases hA_sub ⟨z, hz, rfl⟩ with (h12 | hv) | ⟨z₃, hz₃, hEq⟩
      · rcases hA12_sub h12 with (⟨z₁, hz₁, hEq⟩ | hvs) | ⟨z₂, hz₂, hEq⟩
        · exact hEq ▸ hA1_in_V z₁ hz₁
        · exact hvs.1
        · exact hEq ▸ hA2_in_V z₂ hz₂
      · exact hv
      · exact hEq ▸ hA3_in_V z₃ hz₃
    exact hmem

#print axioms sub24Prot_04E_linearize_2d_frame_annulus
#print axioms sub24Prot_04E_gl2_reframe_annulus
#print axioms sub24Prot_04E_match_curved_2d_frames_euc4

end MatchCurvedFrames

end Poincare4DModern.Core
