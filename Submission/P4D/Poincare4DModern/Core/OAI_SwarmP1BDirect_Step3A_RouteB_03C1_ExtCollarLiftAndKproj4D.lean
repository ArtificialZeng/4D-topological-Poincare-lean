import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3A_RouteB_03A_SwapAndExtCollarStage4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FPlus_01B_CoreAvoidStep4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1E_03B_CollarAndPatch4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_ExtRadShift4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_GropeStdCollar4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3A (Route B) — Part 3C1: `extCollar` Core-Avoiding Lift, `K_proj` Disjointness & Polar Collar Homeomorphism
(`OAI_SwarmP1BDirect_Step3A_RouteB_03C1_ExtCollarLiftAndKproj4D`)

Provides the three core building blocks for `RouteB_03C2_Stage3DualFactory4D`:
1. **`p1bStep3A_Kproj_disj_r3Dual`**: proves that for BOTH `i₂.1.2 = .second` (`S₂' = S₂`) and
   `i₂.1.2 = .first` (`S₂' = S₂.p1bStep3A_swapAB`), the projected linking annulus
   `S₂'.torusMap j' '' ((extRadUnitProj ∘ modelLinkingAnnulus4D α ρ) '' K_ann_dom)` is 100% disjoint
   from `T6.Φ '' (dec.r₃ i₁ i₂d).surface.image` (the dual Stage-3 surface!).
2. **`p1bStep3A_polarCollar_homeo_props`**: explicit continuous inverse `u_inv` of the polar-collar
   parametrization `u ↦ (1 - ρ_tor * (1 + Λ_B * (1 - ‖u‖))) • pb(u/‖u‖)` on `{1 - δ_B/4 < ‖u‖ < 1}`,
   giving openness of ball images in `ℂ` and surjectivity onto `{1 - ρ_tor * (1 + Λ_B * (δ_B/4)) < ‖z‖ < 1 - ρ_tor}`.
3. **`p1bStep3A_lift_oaiTower_step_extCollar_coreAvoid`**: `extCollar` upgrade of
   `fplus_lift_oaiTower_step_coreAvoid` using `p1bStep3A_oaiStage_to_smoothModelSurface_extCollar`
   (`RouteB_03A`), proving BOTH `shrinkOuterCollar.subGropeRot` core avoidance of
   `Φ '' fplusTowerBody (Tower.attach r h)` AND exact `extPolarCollarMap` outer-collar agreement!
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## Section 1 — `extRadUnitProj ∘ modelLinkingAnnulus4D` & `K_proj` Disjointness from Dual Stage 3 -/

section KprojDisjointDual

lemma p1bStep3A_extRadUnitProj_modelLinkingAnnulus4D
    {α ρ : ℝ} (hα0 : 0 < α) (hα16 : α ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ Real.sin α / 8)
    {z : Euc4} (hz1 : 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖) (hz2 : ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2)
    (hzv : ‖(euc4ToEuc2Prod z).2‖ ≤ 1) :
    let u := (euc4ToEuc2Prod z).1
    let v := (euc4ToEuc2Prod z).2
    let θ : Euc2 := ‖u‖⁻¹ • u
    let s : ℝ := 2 * (‖u‖ - 1)
    let φ_ang : ℝ := (1 / 8 : ℝ) * s * (Real.sin α + ρ * v 1)
    let ψ_ang : ℝ := Real.pi * (1 - s) - (1 / 8 : ℝ) * ρ * v 0
    extRadUnitProj (modelLinkingAnnulus4D α ρ z) =
      torusThickMap θ (rotAngle2D φ_ang torusAntiE0) (rotAngle2D ψ_ang torusBaseE0) := by
  intro u v θ s φ_ang ψ_ang
  have hu_pos : 0 < ‖u‖ := by linarith
  have hθ1 : ‖θ‖ = 1 := by
    dsimp only [θ]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu_pos, inv_mul_cancel₀ hu_pos.ne']
  have hφ1 : ‖rotAngle2D φ_ang torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
  have hψ1 : ‖rotAngle2D ψ_ang torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
  have hρ32 : ρ ≤ 1 / 32 := by
    have hsin : Real.sin α ≤ 1 / 16 := (Real.sin_le hα0.le).trans hα16
    linarith
  have hv1 : |v 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hzv
  have hs_lo : -1 ≤ s := by dsimp [s]; linarith
  have hs_hi : s ≤ 1 := by dsimp [s]; linarith
  have hs2 : 0 ≤ 1 - s ^ 2 ∧ 1 - s ^ 2 ≤ 1 := ⟨by nlinarith, by nlinarith [sq_nonneg s]⟩
  have hrv : |ρ * v 1| ≤ 1 / 32 := by rw [abs_mul, abs_of_pos hρ0]; nlinarith [abs_nonneg (v 1)]
  have hfac : 1 / 2 ≤ 1 + (1 / 2 : ℝ) * ρ * v 1 ∧ 1 + (1 / 2 : ℝ) * ρ * v 1 ≤ 3 / 2 := by
    rcases abs_le.mp hrv with ⟨hlo, hhi⟩; constructor <;> linarith
  let rad : ℝ := 1 - (1 / 4 : ℝ) * (1 - s ^ 2) * (1 + (1 / 2 : ℝ) * ρ * v 1)
  have hrad_lo : 5 / 8 ≤ rad := by dsimp [rad]; nlinarith
  have hrad_hi : rad ≤ 1 := by dsimp [rad]; nlinarith
  have hrad_pos : 0 < rad := by linarith
  have hv_norm : ‖rad • rotAngle2D ψ_ang torusBaseE0‖ = rad := by
    rw [norm_smul, Real.norm_of_nonneg hrad_pos.le, hψ1, mul_one]
  have hinv := torusThickInv_leftInverse hθ1 hφ1 (show ‖rad • rotAngle2D ψ_ang torusBaseE0‖ ≤ 1 by linarith)
  unfold extRadUnitProj modelLinkingAnnulus4D
  change torusThickMap (torusThickInvTheta (torusThickMap θ (rotAngle2D φ_ang torusAntiE0) (rad • rotAngle2D ψ_ang torusBaseE0)))
      (torusThickInvPhi (torusThickMap θ (rotAngle2D φ_ang torusAntiE0) (rad • rotAngle2D ψ_ang torusBaseE0)))
      (‖torusThickInvV (torusThickMap θ (rotAngle2D φ_ang torusAntiE0) (rad • rotAngle2D ψ_ang torusBaseE0))‖⁻¹ •
        torusThickInvV (torusThickMap θ (rotAngle2D φ_ang torusAntiE0) (rad • rotAngle2D ψ_ang torusBaseE0))) = _
  rw [hinv.1, hinv.2.1, hinv.2.2, hv_norm, smul_smul, inv_mul_cancel₀ hrad_pos.ne', one_smul]

private lemma p1bStep3A_rotAntiE0_eq_antiE0_of_small {a : ℝ} (ha : |a| < 1)
    (hEq : rotAngle2D a torusAntiE0 = torusAntiE0) : a = 0 := by
  have h1 := congrFun (congrArg (fun w : Euc2 => (w : Fin 2 → ℝ)) hEq) 1
  simp only [rotAngle2D, torusAntiE0, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero,
    mul_neg, mul_one, add_zero] at h1
  have hsin : Real.sin a = 0 := by linarith
  have hpi : |a| < Real.pi := lt_of_lt_of_le ha (by linarith [Real.two_le_pi])
  rcases abs_lt.mp hpi with ⟨hlo, hhi⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := Real.sin_neg_of_neg_of_neg_pi_lt hlt hlo; linarith
  · have := Real.sin_pos_of_pos_of_lt_pi hgt hhi; linarith

/-- **Exact `K_proj` Disjointness from Dual Stage 3**:
For any `r₂ : FramedSurface`, handle `p_j ∈ r₂.sites.sites`, factor `f_tgt : TorusFactor`
(`f_dual := p1bStep3_swapFactor f_tgt`), and `S₂` lifted on `r₂` with `ρ_tor ≤ 1/(16π)` small enough
that `S₂.toThickened.thickening` avoids the compact interior of `r_dual` outside its attaching
collar on `r₂`, the projected linking annulus of `S₂'` (`S₂` if `f_tgt = .second`, `S₂.p1bStep3A_swapAB`
if `f_tgt = .first`) is **100% disjoint** from `Φ '' r_dual.image`! -/
theorem p1bStep3A_Kproj_disj_r3Dual
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b₂ : FramedDiskBoundary M K}
    (r₂ r_dual : FramedSurface)
    {W : Set complexTwoSpace} {Φ : complexTwoSpace → M}
    (hΦ_inj : InjOn Φ W)
    {e_r2 : OpenPartialHomeomorph (r₂.sites.ambientSurface × ℂ) complexTwoSpace}
    {U_surf2 : Set r₂.sites.ambientSurface} {ρ_tube2 : ℝ}
    (he2_eq : ⇑e_r2 = r₂.chart)
    (hsurf2_sub : r₂.sites.surface ⊆ U_surf2)
    (htube2_sub : U_surf2 ×ˢ ball (0 : ℂ) ρ_tube2 ⊆ e_r2.source ∩ r₂.chart ⁻¹' W)
    (p_j : r₂.sites.sites) (f_tgt : TorusFactor)
    (S₂ : SmoothModelSurfaceStage4D b₂) (j : Fin S₂.toThickened.genus)
    {ρ_tor : ℝ} (hρtor0 : 0 < ρ_tor) (hρtor_le : ρ_tor ≤ 1 / (16 * Real.pi))
    (hρtor_tube : ρ_tor < ρ_tube2)
    (hS2_tor : ∀ z : Euc4, S₂.torusMap j z =
      Φ (r₂.chart (Prod.map (r₂.sites.torusInclusion p_j.1) id
        (p1bStep3_oaiTorusPinchedMapSigned (2 * Real.pi * ρ_tor) ρ_tor 1 z))))
    (hRdual_split : ∀ y ∈ Φ '' r_dual.image,
      y ∉ S₂.toThickened.thickening ∨
      ∃ z_d : ℂ, 1 - ρ_tube2 < ‖z_d‖ ∧ ‖z_d‖ ≤ 1 ∧
        y = Φ (r₂.chart (r₂.sites.outletChart p_j.1 (p1bStep3_swapFactor f_tgt) 1 (z_d, 0))))
    {α ρ : ℝ} (hα0 : 0 < α) (hα16 : α ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ Real.sin α / 8) :
    let S₂' : SmoothModelSurfaceStage4D (match f_tgt with | .second => b₂ | .first => b₂.p1bStep3A_negV) :=
      match f_tgt with | .second => S₂ | .first => S₂.p1bStep3A_swapAB
    let j' : Fin S₂'.toThickened.genus := j.cast (by cases f_tgt <;> rfl)
    Disjoint (Φ '' r_dual.image)
      (S₂'.torusMap j' '' ((extRadUnitProj ∘ modelLinkingAnnulus4D α ρ) ''
        {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
          ‖(euc4ToEuc2Prod z).2‖ ≤ 1})) := by
  intro S₂' j'
  have hlam0 : 0 < 2 * Real.pi * ρ_tor := by positivity
  have hlam1 : 2 * Real.pi * ρ_tor ≤ 1 := by
    have h1 : 2 * Real.pi * ρ_tor ≤ 2 * Real.pi * (1 / (16 * Real.pi)) :=
      mul_le_mul_of_nonneg_left hρtor_le (by positivity)
    have h2 : 2 * Real.pi * (1 / (16 * Real.pi)) = 1 / 8 := by field_simp [Real.pi_ne_zero]; ring
    linarith
  have hρ32 : ρ ≤ 1 / 32 := by
    have hsin : Real.sin α ≤ 1 / 16 := (Real.sin_le hα0.le).trans hα16
    linarith
  have hsinα_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith [Real.two_le_pi])
  rw [Set.disjoint_left]
  rintro y hyR ⟨w, ⟨z, ⟨hz1, hz2, hzv⟩, rfl⟩, hEq⟩
  set u := (euc4ToEuc2Prod z).1
  set v := (euc4ToEuc2Prod z).2
  set θ : Euc2 := ‖u‖⁻¹ • u
  set s : ℝ := 2 * (‖u‖ - 1)
  set φ_ang : ℝ := (1 / 8 : ℝ) * s * (Real.sin α + ρ * v 1)
  set ψ_ang : ℝ := Real.pi * (1 - s) - (1 / 8 : ℝ) * ρ * v 0
  have hu_pos : 0 < ‖u‖ := by linarith
  have hθ1 : ‖θ‖ = 1 := by
    dsimp only [θ]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu_pos, inv_mul_cancel₀ hu_pos.ne']
  have hφ1 : ‖rotAngle2D φ_ang torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
  have hψ1 : ‖rotAngle2D ψ_ang torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
  have hw_eq : extRadUnitProj (modelLinkingAnnulus4D α ρ z) =
      torusThickMap θ (rotAngle2D φ_ang torusAntiE0) (rotAngle2D ψ_ang torusBaseE0) :=
    p1bStep3A_extRadUnitProj_modelLinkingAnnulus4D hα0 hα16 hρ0 hρ hz1 hz2 hzv
  have hv0 : |v 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hzv
  have hv1 : |v 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hzv
  have hφ_small : |φ_ang| < 1 := by
    have hs_abs : |s| ≤ 1 := abs_le.mpr ⟨by dsimp [s]; linarith, by dsimp [s]; linarith⟩
    have hsin1 : |Real.sin α| ≤ 1 := Real.abs_sin_le_one α
    have hsum : |Real.sin α + ρ * v 1| ≤ 2 := by
      calc |Real.sin α + ρ * v 1| ≤ |Real.sin α| + |ρ * v 1| := abs_add_le _ _
        _ = |Real.sin α| + ρ * |v 1| := by rw [abs_mul, abs_of_pos hρ0]
        _ ≤ 2 := by nlinarith
    dsimp only [φ_ang]
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
    nlinarith [abs_nonneg s, abs_nonneg (Real.sin α + ρ * v 1)]
  have hfac_pos : 0 < Real.sin α + ρ * v 1 := by
    have : |ρ * v 1| ≤ Real.sin α / 8 := by rw [abs_mul, abs_of_pos hρ0]; nlinarith [abs_nonneg (v 1)]
    linarith [(abs_le.mp this).1]
  have hφ_pt_mem : (⟨θ, mem_sphere_zero_iff_norm.mpr hθ1⟩,
      ⟨rotAngle2D φ_ang torusAntiE0, mem_sphere_zero_iff_norm.mpr hφ1⟩) ∈ torusPunctured2D := by
    change (1 / 16 : ℝ) ≤ ‖θ - torusBaseE0‖ ^ 2 + ‖rotAngle2D φ_ang torusAntiE0 - torusBaseE0‖ ^ 2
    have hcos : 1 / 2 ≤ Real.cos φ_ang := by
      have h1 := Real.one_sub_sq_div_two_le_cos (x := φ_ang)
      have hsq : φ_ang ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg φ_ang, hφ_small]
      linarith
    have hx : (rotAngle2D φ_ang torusAntiE0) 0 ≤ -(1 / 2) := by
      rw [rotAngle2D_torusAntiE0]; simp only [Matrix.cons_val_zero]; linarith
    have hd : (1 : ℝ) ≤ ‖rotAngle2D φ_ang torusAntiE0 - torusBaseE0‖ ^ 2 := by
      rw [euc2_norm_sq_expand]
      simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
      nlinarith [sq_nonneg ((rotAngle2D φ_ang torusAntiE0) 1)]
    nlinarith [sq_nonneg ‖θ - torusBaseE0‖]
  have hw_mem_mpt : torusThickMap θ (rotAngle2D φ_ang torusAntiE0) (rotAngle2D ψ_ang torusBaseE0) ∈
      modelPuncturedTorus4D :=
    ⟨((⟨θ, mem_sphere_zero_iff_norm.mpr hθ1⟩,
       ⟨rotAngle2D φ_ang torusAntiE0, mem_sphere_zero_iff_norm.mpr hφ1⟩),
      ⟨rotAngle2D ψ_ang torusBaseE0, mem_closedBall_zero_iff.mpr hψ1.le⟩), ⟨hφ_pt_mem, trivial⟩, rfl⟩
  have hy_in_S2 : y ∈ S₂.toThickened.thickening := by
    rw [← hEq, S₂.thickening_eq]; right; refine mem_iUnion.mpr ⟨j, ?_⟩
    cases f_tgt
    · change S₂.torusMap j (p1bStep3A_torusSwapInv (extRadUnitProj (modelLinkingAnnulus4D α ρ z))) ∈ _
      refine ⟨p1bStep3A_torusSwapInv (extRadUnitProj (modelLinkingAnnulus4D α ρ z)), ?_, rfl⟩
      rw [← p1bStep3A_torusSwapInv_image_modelPuncturedTorus4D]
      exact ⟨_, hw_eq ▸ hw_mem_mpt, rfl⟩
    · exact ⟨_, by rw [Function.comp_apply, hw_eq]; exact hw_mem_mpt, rfl⟩
  rcases hRdual_split y hyR with hnot | ⟨z_d, hzd_lo, hzd_hi, hy_out⟩
  · exact hnot hy_in_S2
  have hzd_w_lt : ‖toComplex ((p1bStep3_swapFactor f_tgt).signedDistance (1 - ‖z_d‖)) 0‖ < ρ_tube2 := by
    rw [fplus_signedDistance_norm hzd_hi]; linarith
  have hpt_d : (p1bStep3_swapFactor f_tgt).coordinateCircle (radialDirection z_d) ∈ puncturedTorus :=
    axes_subset_puncturedTorus (coordinateCircle_axes _ _)
  have hsrc_d : (r₂.sites.torusInclusion p_j.1 ((p1bStep3_swapFactor f_tgt).coordinateCircle (radialDirection z_d)),
      toComplex ((p1bStep3_swapFactor f_tgt).signedDistance (1 - ‖z_d‖)) 0) ∈ e_r2.source ∩ r₂.chart ⁻¹' W :=
    htube2_sub ⟨hsurf2_sub (r₂.sites.torus_mem_surface p_j.2 _ hpt_d), mem_ball_zero_iff.mpr hzd_w_lt⟩
  have hcos_pos : 0 < Real.cos ((1 / 8 : ℝ) * ρ * v 0) := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := (1 / 8 : ℝ) * ρ * v 0)
    have habs : |(1 / 8 : ℝ) * ρ * v 0| ≤ 1 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8), abs_of_pos hρ0]
      nlinarith [abs_nonneg (v 0)]
    have hsq : ((1 / 8 : ℝ) * ρ * v 0) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg ((1 / 8 : ℝ) * ρ * v 0)]
    linarith
  have hanti_pb := p1bStep3_sub1E_pinchBridgeCircle_antiE0 (2 * Real.pi * ρ_tor)
  cases f_tgt
  · -- `f_tgt = .first`, `p1bStep3_swapFactor f_tgt = .second`, `S₂' = S₂.p1bStep3A_swapAB`
    change S₂.torusMap j (p1bStep3A_torusSwapInv (extRadUnitProj (modelLinkingAnnulus4D α ρ z))) = y at hEq
    rw [hw_eq, p1bStep3A_torusSwapInv_torusThickMap hθ1 hφ1 (by linarith : ‖rotAngle2D ψ_ang torusBaseE0‖ < 4),
      hS2_tor] at hEq
    have hneg_v0 : |(-(rotAngle2D ψ_ang torusBaseE0)) 0| < 2 := by
      have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (-(rotAngle2D ψ_ang torusBaseE0)) 0)
      rw [norm_neg, hψ1] at this; linarith
    have hneg_v1 : |(-(rotAngle2D ψ_ang torusBaseE0)) 1| < 2 := by
      have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (-(rotAngle2D ψ_ang torusBaseE0)) 1)
      rw [norm_neg, hψ1] at this; linarith
    have hpinch := p1bStep3_sub1E_oaiTorusPinchedSigned_wide (lam := 2 * Real.pi * ρ_tor) (ρ := ρ_tor) (sgn := 1)
      hφ1 hθ1 hneg_v0 hneg_v1
    have hpt_w : (p1bStep3_oaiTorusPinchedMapSigned (2 * Real.pi * ρ_tor) ρ_tor 1
        (torusThickMap (rotAngle2D φ_ang torusAntiE0) θ (-(rotAngle2D ψ_ang torusBaseE0)))).1 ∈ puncturedTorus := by
      have hw_sw : torusThickMap (rotAngle2D φ_ang torusAntiE0) θ (-(rotAngle2D ψ_ang torusBaseE0)) ∈
          modelPuncturedTorus4D := by
        rw [← p1bStep3A_torusSwapInv_torusThickMap hθ1 hφ1 (by linarith : ‖rotAngle2D ψ_ang torusBaseE0‖ < 4),
          ← p1bStep3A_torusSwapInv_image_modelPuncturedTorus4D]
        exact ⟨_, hw_mem_mpt, rfl⟩
      rcases hw_sw with ⟨⟨⟨a, b⟩, v'⟩, ⟨hq_m, -⟩, hEq_sw⟩
      rw [← hEq_sw]
      exact p1bStep3_oaiTorusPinchedMapSigned_mem_puncturedTorus hlam0 hlam1 hq_m v'
    have hwn_lt : ‖(p1bStep3_oaiTorusPinchedMapSigned (2 * Real.pi * ρ_tor) ρ_tor 1
        (torusThickMap (rotAngle2D φ_ang torusAntiE0) θ (-(rotAngle2D ψ_ang torusBaseE0)))).2‖ < ρ_tube2 := by
      rw [hpinch]; simp only [p1bStep3_normalSign, one_mul]
      change ‖(ρ_tor : ℝ) • euc2ToComplex_A9 (-(rotAngle2D ψ_ang torusBaseE0))‖ < ρ_tube2
      rw [norm_smul, Real.norm_of_nonneg hρtor0.le, euc2ToComplex_A9.norm_map, norm_neg, hψ1, mul_one]
      exact hρtor_tube
    have hsrc_w : Prod.map (r₂.sites.torusInclusion p_j.1) id
        (p1bStep3_oaiTorusPinchedMapSigned (2 * Real.pi * ρ_tor) ρ_tor 1
          (torusThickMap (rotAngle2D φ_ang torusAntiE0) θ (-(rotAngle2D ψ_ang torusBaseE0)))) ∈
        e_r2.source ∩ r₂.chart ⁻¹' W :=
      htube2_sub ⟨hsurf2_sub (r₂.sites.torus_mem_surface p_j.2 _ hpt_w), mem_ball_zero_iff.mpr hwn_lt⟩
    rw [hy_out, fplus_outletChart_zero_eq] at hEq
    have hch := hΦ_inj hsrc_w.2 hsrc_d.2 hEq
    have hpair := e_r2.injOn hsrc_w.1 hsrc_d.1 (by rw [congrFun he2_eq, congrFun he2_eq]; exact hch)
    have htor_eq := (r₂.sites.torusInclusion_eq p_j.2 p_j.2
      (puncturedTorus_subset_chart hpt_w) (puncturedTorus_subset_chart hpt_d) (congrArg Prod.fst hpair)).2
    have hfst_eq := congrArg Prod.fst htor_eq
    rw [hpinch] at hfst_eq
    simp only [p1bStep3_swapFactor, TorusFactor.coordinateCircle] at hfst_eq
    change p1bStep3_pinchBridgeCircle (2 * Real.pi * ρ_tor)
        (unitCircleEquivBoundaryS1_A9.symm ⟨rotAngle2D φ_ang torusAntiE0, mem_sphere_zero_iff_norm.mpr hφ1⟩) =
        (1 : unitCircle) at hfst_eq
    rw [← circleParam_zero, ← hanti_pb] at hfst_eq
    have hφ_eq_anti : rotAngle2D φ_ang torusAntiE0 = torusAntiE0 := by
      have hinj := unitCircleEquivBoundaryS1_A9.symm.injective (p1bStep3_pinchBridgeCircle_injective hlam0 hlam1 hfst_eq)
      exact congrArg Subtype.val hinj
    have hφ0 : φ_ang = 0 := p1bStep3A_rotAntiE0_eq_antiE0_of_small hφ_small hφ_eq_anti
    have hs0 : s = 0 := by
      dsimp only [φ_ang] at hφ0
      rcases mul_eq_zero.mp hφ0 with h1 | h2
      · exact (mul_eq_zero.mp h1).resolve_left (by norm_num)
      · linarith
    have hre := congrArg (fun q : r₂.sites.ambientSurface × ℂ => q.2.re) hpair
    rw [hpinch] at hre
    have hre_lhs : (p1bStep3_normalSign 1 (ρ_tor • euc2ToComplex_A9 (-(rotAngle2D ψ_ang torusBaseE0)))).re =
        ρ_tor * Real.cos ((1 / 8 : ℝ) * ρ * v 0) := by
      simp only [p1bStep3_normalSign, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        euc2ToComplex_A9, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        PiLp.neg_apply, zero_mul, sub_zero, ψ_ang, hs0, mul_one,
        rotAngle2D_torusBaseE0, Matrix.cons_val_zero, Real.cos_pi_sub]
      ring
    have hre_rhs : (toComplex (TorusFactor.second.signedDistance (1 - ‖z_d‖)) 0).re ≤ 0 := by
      simp [TorusFactor.signedDistance, toComplex]; linarith
    change (p1bStep3_normalSign 1 (ρ_tor • euc2ToComplex_A9 (-(rotAngle2D ψ_ang torusBaseE0)))).re =
        (toComplex (TorusFactor.second.signedDistance (1 - ‖z_d‖)) 0).re at hre
    rw [hre_lhs] at hre
    have hpos : 0 < ρ_tor * Real.cos ((1 / 8 : ℝ) * ρ * v 0) := mul_pos hρtor0 hcos_pos
    linarith
  · -- `f_tgt = .second`, `p1bStep3_swapFactor f_tgt = .first`, `S₂' = S₂`
    change S₂.torusMap j (extRadUnitProj (modelLinkingAnnulus4D α ρ z)) = y at hEq
    rw [hw_eq, hS2_tor] at hEq
    have hv_0 : |(rotAngle2D ψ_ang torusBaseE0) 0| < 2 := by
      have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (rotAngle2D ψ_ang torusBaseE0) 0)
      rw [hψ1] at this; linarith
    have hv_1 : |(rotAngle2D ψ_ang torusBaseE0) 1| < 2 := by
      have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (rotAngle2D ψ_ang torusBaseE0) 1)
      rw [hψ1] at this; linarith
    have hpinch := p1bStep3_sub1E_oaiTorusPinchedSigned_wide (lam := 2 * Real.pi * ρ_tor) (ρ := ρ_tor) (sgn := 1)
      hθ1 hφ1 hv_0 hv_1
    have hpt_w : (p1bStep3_oaiTorusPinchedMapSigned (2 * Real.pi * ρ_tor) ρ_tor 1
        (torusThickMap θ (rotAngle2D φ_ang torusAntiE0) (rotAngle2D ψ_ang torusBaseE0))).1 ∈ puncturedTorus :=
      p1bStep3_oaiTorusPinchedMapSigned_mem_puncturedTorus hlam0 hlam1 hφ_pt_mem
        ⟨rotAngle2D ψ_ang torusBaseE0, mem_closedBall_zero_iff.mpr hψ1.le⟩
    have hwn_lt : ‖(p1bStep3_oaiTorusPinchedMapSigned (2 * Real.pi * ρ_tor) ρ_tor 1
        (torusThickMap θ (rotAngle2D φ_ang torusAntiE0) (rotAngle2D ψ_ang torusBaseE0))).2‖ < ρ_tube2 := by
      rw [hpinch]; simp only [p1bStep3_normalSign, one_mul]
      change ‖(ρ_tor : ℝ) • euc2ToComplex_A9 (rotAngle2D ψ_ang torusBaseE0)‖ < ρ_tube2
      rw [norm_smul, Real.norm_of_nonneg hρtor0.le, euc2ToComplex_A9.norm_map, hψ1, mul_one]
      exact hρtor_tube
    have hsrc_w : Prod.map (r₂.sites.torusInclusion p_j.1) id
        (p1bStep3_oaiTorusPinchedMapSigned (2 * Real.pi * ρ_tor) ρ_tor 1
          (torusThickMap θ (rotAngle2D φ_ang torusAntiE0) (rotAngle2D ψ_ang torusBaseE0))) ∈
        e_r2.source ∩ r₂.chart ⁻¹' W :=
      htube2_sub ⟨hsurf2_sub (r₂.sites.torus_mem_surface p_j.2 _ hpt_w), mem_ball_zero_iff.mpr hwn_lt⟩
    rw [hy_out, fplus_outletChart_zero_eq] at hEq
    have hch := hΦ_inj hsrc_w.2 hsrc_d.2 hEq
    have hpair := e_r2.injOn hsrc_w.1 hsrc_d.1 (by rw [congrFun he2_eq, congrFun he2_eq]; exact hch)
    have htor_eq := (r₂.sites.torusInclusion_eq p_j.2 p_j.2
      (puncturedTorus_subset_chart hpt_w) (puncturedTorus_subset_chart hpt_d) (congrArg Prod.fst hpair)).2
    have hsnd_eq := congrArg Prod.snd htor_eq
    rw [hpinch] at hsnd_eq
    simp only [p1bStep3_swapFactor, TorusFactor.coordinateCircle] at hsnd_eq
    change p1bStep3_pinchBridgeCircle (2 * Real.pi * ρ_tor)
        (unitCircleEquivBoundaryS1_A9.symm ⟨rotAngle2D φ_ang torusAntiE0, mem_sphere_zero_iff_norm.mpr hφ1⟩) =
        (1 : unitCircle) at hsnd_eq
    rw [← circleParam_zero, ← hanti_pb] at hsnd_eq
    have hφ_eq_anti : rotAngle2D φ_ang torusAntiE0 = torusAntiE0 := by
      have hinj := unitCircleEquivBoundaryS1_A9.symm.injective (p1bStep3_pinchBridgeCircle_injective hlam0 hlam1 hsnd_eq)
      exact congrArg Subtype.val hinj
    have hφ0 : φ_ang = 0 := p1bStep3A_rotAntiE0_eq_antiE0_of_small hφ_small hφ_eq_anti
    have hs0 : s = 0 := by
      dsimp only [φ_ang] at hφ0
      rcases mul_eq_zero.mp hφ0 with h1 | h2
      · exact (mul_eq_zero.mp h1).resolve_left (by norm_num)
      · linarith
    have hre := congrArg (fun q : r₂.sites.ambientSurface × ℂ => q.2.re) hpair
    rw [hpinch] at hre
    have hre_lhs : (p1bStep3_normalSign 1 (ρ_tor • euc2ToComplex_A9 (rotAngle2D ψ_ang torusBaseE0))).re =
        -(ρ_tor * Real.cos ((1 / 8 : ℝ) * ρ * v 0)) := by
      simp only [p1bStep3_normalSign, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        euc2ToComplex_A9, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        zero_mul, sub_zero, ψ_ang, hs0, mul_one,
        rotAngle2D_torusBaseE0, Matrix.cons_val_zero, Real.cos_pi_sub]
      ring
    have hre_rhs : 0 ≤ (toComplex (TorusFactor.first.signedDistance (1 - ‖z_d‖)) 0).re := by
      simp [TorusFactor.signedDistance, toComplex]; linarith
    change (p1bStep3_normalSign 1 (ρ_tor • euc2ToComplex_A9 (rotAngle2D ψ_ang torusBaseE0))).re =
        (toComplex (TorusFactor.first.signedDistance (1 - ‖z_d‖)) 0).re at hre
    rw [hre_lhs] at hre
    have hpos : 0 < ρ_tor * Real.cos ((1 / 8 : ℝ) * ρ * v 0) := mul_pos hρtor0 hcos_pos
    linarith

end KprojDisjointDual

/-! ## Section 2 — Polar-Collar Homeomorphism (`u_inv`, Open Ball Images & Band Surjectivity) -/

section PolarCollarHomeo

private lemma p1bStep3A_pinchBridgeCircle_continuous {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    Continuous (p1bStep3_pinchBridgeCircle lam) := by
  obtain ⟨hH_cd, _, _⟩ := p1bStep3_pinchBridgeLift_props hlam0 hlam1
  let f : Icc (0 : ℝ) 1 → unitCircle := fun t => circleParam t.1
  have hf_cont : Continuous f := continuous_circleParam.comp continuous_subtype_val
  have hf_surj : Function.Surjective f := fun u => by
    obtain ⟨t, ht, hct⟩ := circleParam_Ico 0 u
    exact ⟨⟨t, ht.1, by linarith [ht.2]⟩, hct⟩
  have hf_closed : IsClosedMap f := hf_cont.isClosedMap
  rw [continuous_iff_isClosed]
  intro s hs
  have hcomp_cont : Continuous (fun t : Icc (0 : ℝ) 1 => circleParam (p1bStep3_pinchBridgeLift lam t.1)) :=
    continuous_circleParam.comp (hH_cd.continuous.comp continuous_subtype_val)
  have hpre_eq : (p1bStep3_pinchBridgeCircle lam) ⁻¹' s =
      f '' ((fun t : Icc (0 : ℝ) 1 => circleParam (p1bStep3_pinchBridgeLift lam t.1)) ⁻¹' s) := by
    ext u; constructor
    · intro hu
      obtain ⟨t, rfl⟩ := hf_surj u
      exact ⟨t, by simpa [f, p1bStep3_pinchBridgeCircle_circleParam] using hu, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      simpa [f, p1bStep3_pinchBridgeCircle_circleParam] using ht
  rw [hpre_eq]
  exact hf_closed _ (hs.preimage hcomp_cont)

private lemma p1bStep3A_continuousOn_radialDirection :
    ContinuousOn radialDirection {z : ℂ | z ≠ 0} := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine Continuous.subtype_mk ?_ _
  have hval : (fun z : {z : ℂ // z ≠ 0} => (radialDirection z.1).val) =
      fun z => (‖z.1‖⁻¹ : ℝ) • z.1 := by
    funext z
    have hsc := scale_radialDirection z.1
    have hne : ‖z.1‖ ≠ 0 := norm_ne_zero_iff.mpr z.2
    calc (radialDirection z.1).val = (‖z.1‖⁻¹ * ‖z.1‖) • (radialDirection z.1).val := by
          rw [inv_mul_cancel₀ hne, one_smul]
      _ = (‖z.1‖⁻¹ : ℝ) • z.1 := by rw [mul_smul, hsc]
  change Continuous (fun z : {z : ℂ // z ≠ 0} => (radialDirection z.1).val)
  rw [hval]
  exact ((continuous_norm.comp continuous_subtype_val).inv₀ (fun z => norm_ne_zero_iff.mpr z.2)).smul
    continuous_subtype_val

/-- The polar-collar map `u ↦ (1 - ρ_tor * (1 + Λ * (1 - ‖u‖))) • pb(u / ‖u‖)` on `{1 - δ/4 < ‖u‖ < 1}`
is a homeomorphism onto `{1 - ρ_tor * (1 + Λ * (δ/4)) < ‖z‖ < 1 - ρ_tor}`, sending open balls in
`{1 - δ/4 < ‖u‖ < 1}` to open sets in `ℂ`! -/
theorem p1bStep3A_polarCollar_homeo_props
    {ρ_tor Λ δ : ℝ} (hρ0 : 0 < ρ_tor) (hρ_le : ρ_tor ≤ 1 / (16 * Real.pi))
    (hΛ0 : 0 < Λ) (hΛ2 : Λ ≤ 1 / 2) (hδ0 : 0 < δ) (hδ8 : δ ≤ 1 / 8) :
    let lam := 2 * Real.pi * ρ_tor
    let zOf (u : Euc2) : ℂ :=
      if hu : ‖u‖ = 0 then 0 else
      let hdir : ‖‖u‖⁻¹ • u‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr (norm_ne_zero_iff.mp hu)),
          inv_mul_cancel₀ hu]
      (1 - ρ_tor * (1 + Λ * (1 - ‖u‖))) •
        (p1bStep3_pinchBridgeCircle lam (unitCircleEquivBoundaryS1_A9.symm
          ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr hdir⟩)).val
    ∃ uInv : ℂ → Euc2,
      ContinuousOn uInv {z : ℂ | z ≠ 0} ∧
      (∀ u : Euc2, 1 / 2 ≤ ‖u‖ → ‖u‖ ≤ 1 → uInv (zOf u) = u) ∧
      (∀ z : ℂ, 1 - ρ_tor * (1 + Λ * (δ / 4)) < ‖z‖ → ‖z‖ < 1 - ρ_tor →
        1 - δ / 4 < ‖uInv z‖ ∧ ‖uInv z‖ < 1 ∧ zOf (uInv z) = z) ∧
      (∀ O_u : Set Euc2, IsOpen O_u → O_u ⊆ {u : Euc2 | 1 - δ / 4 < ‖u‖ ∧ ‖u‖ < 1} →
        IsOpen (zOf '' O_u)) := by
  intro lam zOf
  have hlam0 : 0 < lam := by dsimp [lam]; positivity
  have hlam1 : lam ≤ 1 := by
    dsimp only [lam]
    have h1 : 2 * Real.pi * ρ_tor ≤ 2 * Real.pi * (1 / (16 * Real.pi)) :=
      mul_le_mul_of_nonneg_left hρ_le (by positivity)
    have h2 : 2 * Real.pi * (1 / (16 * Real.pi)) = 1 / 8 := by field_simp [Real.pi_ne_zero]; ring
    linarith
  have hρ_lt : ρ_tor < 1 / 4 := by
    have h1 : (1 : ℝ) / (16 * Real.pi) ≤ 1 / 32 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [Real.two_le_pi]
    linarith
  have _instCS_B : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc2) 1)
  have _instCS_U : CompactSpace unitCircle := unitCircleEquivBoundaryS1_A9.symm.compactSpace
  let pbEquiv : unitCircle ≃ unitCircle :=
    Equiv.ofBijective (p1bStep3_pinchBridgeCircle lam)
      ⟨p1bStep3_pinchBridgeCircle_injective hlam0 hlam1,
       p1bStep3_sub1E_pinchBridgeCircle_surjective hlam0 hlam1⟩
  let pbHomeo : unitCircle ≃ₜ unitCircle :=
    (p1bStep3A_pinchBridgeCircle_continuous hlam0 hlam1).homeoOfEquivCompactToT2 (f := pbEquiv)
  let eDir : unitCircle → Euc2 := fun w => (unitCircleEquivBoundaryS1_A9 (pbHomeo.symm w)).1
  have heDir_cont : Continuous eDir :=
    continuous_subtype_val.comp (unitCircleEquivBoundaryS1_A9.continuous.comp pbHomeo.symm.continuous)
  have heDir_norm : ∀ w : unitCircle, ‖eDir w‖ = 1 := fun w =>
    mem_sphere_zero_iff_norm.mp (unitCircleEquivBoundaryS1_A9 (pbHomeo.symm w)).2
  have heDir_pb : ∀ w : unitCircle,
      p1bStep3_pinchBridgeCircle lam (unitCircleEquivBoundaryS1_A9.symm
        ⟨eDir w, mem_sphere_zero_iff_norm.mpr (heDir_norm w)⟩) = w := fun w => by
    have hsub : (⟨eDir w, mem_sphere_zero_iff_norm.mpr (heDir_norm w)⟩ : BoundaryS1) =
        unitCircleEquivBoundaryS1_A9 (pbHomeo.symm w) := Subtype.ext rfl
    rw [hsub, Homeomorph.symm_apply_apply]; exact pbHomeo.apply_symm_apply w
  let rInv (z : ℂ) : ℝ := 1 - ((1 - ‖z‖) / ρ_tor - 1) / Λ
  let uInv (z : ℂ) : Euc2 := rInv z • eDir (radialDirection z)
  have hrInv_cont : Continuous rInv :=
    continuous_const.sub (((continuous_const.sub continuous_norm).div_const ρ_tor |>.sub continuous_const).div_const Λ)
  have huInv_cont : ContinuousOn uInv {z : ℂ | z ≠ 0} :=
    hrInv_cont.continuousOn.smul (heDir_cont.comp_continuousOn p1bStep3A_continuousOn_radialDirection)
  have hleft : ∀ u : Euc2, 1 / 2 ≤ ‖u‖ → ‖u‖ ≤ 1 → uInv (zOf u) = u := fun u hu_lo hu_hi => by
    have hu_pos : 0 < ‖u‖ := by linarith
    have hu_ne : ‖u‖ ≠ 0 := hu_pos.ne'
    have hdir1 : ‖‖u‖⁻¹ • u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu_pos, inv_mul_cancel₀ hu_ne]
    have hΛu_le : Λ * (1 - ‖u‖) ≤ 1 / 4 := by nlinarith
    have hcoef_pos : 0 < 1 - ρ_tor * (1 + Λ * (1 - ‖u‖)) := by nlinarith
    have hz_eq : zOf u = (1 - ρ_tor * (1 + Λ * (1 - ‖u‖))) •
        (p1bStep3_pinchBridgeCircle lam (unitCircleEquivBoundaryS1_A9.symm
          ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr hdir1⟩)).val := by
      dsimp only [zOf]; rw [dite_eq_right hu_ne]
    have hzn : ‖zOf u‖ = 1 - ρ_tor * (1 + Λ * (1 - ‖u‖)) := by
      rw [hz_eq, norm_smul, Real.norm_of_nonneg hcoef_pos.le, unitSphere.unit, mul_one]
    have hr : rInv (zOf u) = ‖u‖ := by
      dsimp only [rInv]; rw [hzn]; field_simp [hρ0.ne', hΛ0.ne']; ring
    have hrad : radialDirection (zOf u) =
        pbHomeo (unitCircleEquivBoundaryS1_A9.symm ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr hdir1⟩) := by
      rw [hz_eq, radialDirection_smul hcoef_pos, radialDirection_at]; rfl
    dsimp only [uInv]; rw [hr, hrad]; dsimp only [eDir]
    rw [Homeomorph.symm_apply_apply, Homeomorph.apply_symm_apply, smul_smul, mul_inv_cancel₀ hu_ne, one_smul]
  have hright : ∀ z : ℂ, 1 - ρ_tor * (1 + Λ * (δ / 4)) < ‖z‖ → ‖z‖ < 1 - ρ_tor →
      1 - δ / 4 < ‖uInv z‖ ∧ ‖uInv z‖ < 1 ∧ zOf (uInv z) = z := fun z hz_lo hz_hi => by
    have hrz_lo : 1 - δ / 4 < rInv z := by
      dsimp only [rInv]
      have h1 : (1 - ‖z‖) / ρ_tor < 1 + Λ * (δ / 4) := (div_lt_iff₀ hρ0).mpr (by linarith)
      have h2 : ((1 - ‖z‖) / ρ_tor - 1) / Λ < δ / 4 := (div_lt_iff₀ hΛ0).mpr (by linarith)
      linarith
    have hrz_hi : rInv z < 1 := by
      dsimp only [rInv]
      have h1 : 1 < (1 - ‖z‖) / ρ_tor := (lt_div_iff₀ hρ0).mpr (by linarith)
      have h2 : 0 < ((1 - ‖z‖) / ρ_tor - 1) / Λ := div_pos (by linarith) hΛ0
      linarith
    have hrz_pos : 0 < rInv z := by linarith
    have hun : ‖uInv z‖ = rInv z := by
      dsimp only [uInv]; rw [norm_smul, Real.norm_of_nonneg hrz_pos.le, heDir_norm, mul_one]
    refine ⟨by rwa [hun], by rwa [hun], ?_⟩
    have hne : ‖uInv z‖ ≠ 0 := by rw [hun]; exact hrz_pos.ne'
    dsimp only [zOf]; rw [dite_eq_right hne]
    have hdir_eq : ‖uInv z‖⁻¹ • uInv z = eDir (radialDirection z) := by
      rw [hun]; dsimp only [uInv]; rw [smul_smul, inv_mul_cancel₀ hrz_pos.ne', one_smul]
    have hpb : p1bStep3_pinchBridgeCircle lam (unitCircleEquivBoundaryS1_A9.symm
        ⟨‖uInv z‖⁻¹ • uInv z, mem_sphere_zero_iff_norm.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr (norm_ne_zero_iff.mp hne)),
            inv_mul_cancel₀ hne])⟩) = radialDirection z := by
      have hsub : (⟨‖uInv z‖⁻¹ • uInv z, mem_sphere_zero_iff_norm.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr (norm_ne_zero_iff.mp hne)),
            inv_mul_cancel₀ hne])⟩ : BoundaryS1) =
          ⟨eDir (radialDirection z), mem_sphere_zero_iff_norm.mpr (heDir_norm _)⟩ := Subtype.ext hdir_eq
      rw [hsub]; exact heDir_pb (radialDirection z)
    rw [hpb, hun]
    have hcoef : 1 - ρ_tor * (1 + Λ * (1 - rInv z)) = ‖z‖ := by
      dsimp only [rInv]; field_simp [hρ0.ne', hΛ0.ne']; ring
    rw [hcoef]; exact scale_radialDirection z
  refine ⟨uInv, huInv_cont, hleft, hright, fun O_u hOu_o hOu_sub => ?_⟩
  let G_band : Set ℂ := {z : ℂ | z ≠ 0} ∩
    {z : ℂ | 1 - ρ_tor * (1 + Λ * (δ / 4)) < ‖z‖ ∧ ‖z‖ < 1 - ρ_tor}
  have hG_open : IsOpen G_band :=
    isOpen_ne.inter ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const))
  have hEq : zOf '' O_u = G_band ∩ uInv ⁻¹' O_u := by
    ext z; constructor
    · rintro ⟨u, hu, rfl⟩
      have hbd := hOu_sub hu
      have hu_lo : 1 / 2 ≤ ‖u‖ := by linarith [hbd.1]
      have hu_pos : 0 < ‖u‖ := by linarith
      have hΛu_pos : 0 < Λ * (1 - ‖u‖) := mul_pos hΛ0 (by linarith [hbd.2])
      have hΛu_lt : Λ * (1 - ‖u‖) < Λ * (δ / 4) := mul_lt_mul_of_pos_left (by linarith [hbd.1]) hΛ0
      have hΛu_le : Λ * (1 - ‖u‖) ≤ 1 / 4 := by nlinarith [hbd.1, hbd.2]
      have hcoef_pos : 0 < 1 - ρ_tor * (1 + Λ * (1 - ‖u‖)) := by nlinarith
      have hz_eq : zOf u = (1 - ρ_tor * (1 + Λ * (1 - ‖u‖))) •
          (p1bStep3_pinchBridgeCircle lam (unitCircleEquivBoundaryS1_A9.symm
            ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr (by
              rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu_pos, inv_mul_cancel₀ hu_pos.ne'])⟩)).val := by
        dsimp only [zOf]; rw [dite_eq_right hu_pos.ne']
      have hzn : ‖zOf u‖ = 1 - ρ_tor * (1 + Λ * (1 - ‖u‖)) := by
        rw [hz_eq, norm_smul, Real.norm_of_nonneg hcoef_pos.le, unitSphere.unit, mul_one]
      have hne0 : zOf u ≠ 0 := by rw [← norm_ne_zero_iff, hzn]; exact hcoef_pos.ne'
      refine ⟨⟨hne0, by rw [hzn]; nlinarith, by rw [hzn]; nlinarith⟩, ?_⟩
      rw [mem_preimage, hleft u hu_lo hbd.2.le]; exact hu
    · rintro ⟨⟨_, hlo, hhi⟩, hu⟩
      exact ⟨uInv z, hu, (hright z hlo hhi).2.2⟩
  rw [hEq]
  exact (huInv_cont.mono inter_subset_left).isOpen_inter_preimage hG_open hOu_o

end PolarCollarHomeo

/-! ## Section 3 — `extCollar` Core-Avoiding Inductive Step (`p1bStep3A_lift_oaiTower_step_extCollar_coreAvoid`) -/

section ExtCollarCoreAvoidStep

private lemma p1bStep3A_shrinkOuterCollar_stage_props
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} {a : ℕ}
    (G : SmoothModelGrope4D b (a + 1)) {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 32) :
    let G_cut := (G.shrinkOuterCollar hc0 hc).1
    (∀ p : StandardHandle, p ∈ puncturedDiscBase G.stage.toThickened.genus G.stage.genus_pos →
      ∃ q : StandardHandle, q ∈ puncturedDiscBase G.stage.toThickened.genus G.stage.genus_pos ∧
        q.2 = p.2 ∧ G_cut.stage.baseMap (handleToEuc4 p) = G.stage.baseMap (handleToEuc4 q)) ∧
    (∀ (j : Fin G.stage.toThickened.genus) (z : Euc4), G_cut.stage.torusMap j z = G.stage.torusMap j z) ∧
    G_cut.stage.toThickened.thickening ⊆ G.stage.toThickened.thickening := by
  intro G_cut
  have hbase : ∀ p : StandardHandle, p ∈ puncturedDiscBase G.stage.toThickened.genus G.stage.genus_pos →
      ∃ q : StandardHandle, q ∈ puncturedDiscBase G.stage.toThickened.genus G.stage.genus_pos ∧
        q.2 = p.2 ∧ G_cut.stage.baseMap (handleToEuc4 p) = G.stage.baseMap (handleToEuc4 q) := by
    intro p hp
    have hcs := (G.shrinkOuterCollar hc0 hc).2.2.2.2 p hp
    have hnf : ‖(euc4ToEuc2Prod (collarShrink4D c (handleToEuc4 p))).1‖ = collarShrink1D c ‖(p.1 : Euc2)‖ := by
      rw [collarShrink4D_norm_fst hc0.le hc, euc4ToEuc2Prod_handleToEuc4]
    have hle : collarShrink1D c ‖(p.1 : Euc2)‖ ≤ 1 - c := by
      rw [← collarShrink1D_one c]
      exact (strictMono_collarShrink1D hc0.le hc).monotone (mem_closedBall_zero_iff.mp p.1.2)
    let q_h : StandardHandle :=
      (⟨(euc4ToEuc2Prod (collarShrink4D c (handleToEuc4 p))).1, mem_closedBall_zero_iff.mpr (by linarith)⟩, p.2)
    have hq_eq : handleToEuc4 q_h = collarShrink4D c (handleToEuc4 p) := by
      have hsnd : (p.2 : Euc2) = (euc4ToEuc2Prod (collarShrink4D c (handleToEuc4 p))).2 := by
        rw [collarShrink4D_snd, euc4ToEuc2Prod_handleToEuc4]
      change euc2ProdToEuc4 ((euc4ToEuc2Prod (collarShrink4D c (handleToEuc4 p))).1, (p.2 : Euc2)) = _
      rw [hsnd]; exact euc2ProdToEuc4_euc4ToEuc2Prod _
    have hq_pb : q_h ∈ puncturedDiscBase G.stage.toThickened.genus G.stage.genus_pos := by
      by_cases hle2 : ‖(p.1 : Euc2)‖ ≤ 1 / 2
      · have hEq : handleToEuc4 q_h = handleToEuc4 p :=
          hq_eq.trans (collarShrink4D_eq_self (by simpa [handleToEuc4] using hle2))
        rwa [isEmbedding_handleToEuc4.injective hEq]
      · intro j; by_contra hlt; push Not at hlt
        have hq := punctureBall_norm_lt_quarter G.stage.genus_pos j hlt.le
        change ‖(euc4ToEuc2Prod (collarShrink4D c (handleToEuc4 p))).1‖ < 1 / 4 at hq
        rw [hnf] at hq
        have hgt := strictMono_collarShrink1D hc0.le hc (not_le.mp hle2)
        rw [collarShrink1D_eq_self le_rfl] at hgt; linarith
    exact ⟨q_h, hq_pb, rfl, hcs.trans (hq_eq ▸ rfl)⟩
  refine ⟨hbase, fun _ _ => rfl, ?_⟩
  rintro y (⟨_, ⟨p, hp, rfl⟩, rfl⟩ | hyT)
  · obtain ⟨q, hq, _, hEq⟩ := hbase p hp
    rw [G.stage.thickening_eq]; left
    exact ⟨handleToEuc4 q, ⟨q, hq, rfl⟩, hEq.symm⟩
  · rw [G.stage.thickening_eq]; exact Or.inr hyT

private lemma p1bStep3A_subGropeRot_carrier_subset
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} {d : ℕ}
    (H : SmoothModelGrope4D b (d + 1))
    {β ρ_s : ℝ} (hβ : |β| ≤ gropeShiftBound (d + 1)) (hρs0 : 0 < ρ_s) (hρ32 : ρ_s ≤ 1 / 32) :
    let hβ200 : |β| ≤ 1 / 200 := hβ.trans (gropeShiftBound_le_200 (d + 1))
    let hβA : |Real.arcsin (8 * β)| ≤ gropeShiftBound d := abs_arcsin_eight_le_gropeShiftBound hβ
    let hβB : |-Real.arcsin (8 * β)| ≤ gropeShiftBound d := by rwa [abs_neg]
    SmoothModelGrope4D.carrier (H.subGropeRot hβ hρs0 hρ32).1 ⊆
      (H.stage.rotNegPiDivTwo.subStage hβ200 hρs0 hρ32).toThickened.thickening ∪
      (⋃ j : Fin H.stage.toThickened.genus,
        SmoothModelGrope4D.carrier (SmoothModelGrope4D.subGrope (H.childA j) hβA hρs0 hρ32).1) ∪
      (⋃ j : Fin H.stage.toThickened.genus,
        SmoothModelGrope4D.carrier (SmoothModelGrope4D.subGrope (H.childB j) hβB hρs0 hρ32).1) := by
  intro hβ200 hβA hβB
  have hcarrier_union : ∀ {b' : FramedDiskBoundary M K} (H' : SmoothModelGrope4D b' (d + 1)),
      SmoothModelGrope4D.carrier H' ⊆ H'.stage.toThickened.thickening ∪
        (⋃ j, SmoothModelGrope4D.carrier (H'.childA j)) ∪
        (⋃ j, SmoothModelGrope4D.carrier (H'.childB j)) := by
    intro _ H' y hy
    rcases hy with ((h1 | h2) | h3) | (h4 | h5)
    · exact Or.inl (Or.inl h1)
    · rcases mem_iUnion.mp h2 with ⟨j, hj⟩; exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, Or.inl hj⟩))
    · rcases mem_iUnion.mp h3 with ⟨j, hj⟩; exact Or.inr (mem_iUnion.mpr ⟨j, Or.inl hj⟩)
    · rcases mem_iUnion.mp h4 with ⟨j, hj⟩; exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, Or.inr hj⟩))
    · rcases mem_iUnion.mp h5 with ⟨j, hj⟩; exact Or.inr (mem_iUnion.mpr ⟨j, Or.inr hj⟩)
  unfold SmoothModelGrope4D.subGropeRot SmoothModelGrope4D.carrier
  dsimp only
  rw [eqRec_smoothModelGrope4D_bodyCarrier, eqRec_smoothModelGrope4D_capsCarrier]
  exact hcarrier_union _

private lemma p1bStep3A_shrinkOuterCollar_subGropeRot_carrier
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} {d : ℕ}
    (G : SmoothModelGrope4D b (d + 1)) {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 32)
    {β ρ_s : ℝ} (hβ : |β| ≤ gropeShiftBound (d + 1)) (hρs0 : 0 < ρ_s) (hρ32 : ρ_s ≤ 1 / 32) :
    let hβ200 : |β| ≤ 1 / 200 := hβ.trans (gropeShiftBound_le_200 (d + 1))
    let hβA : |Real.arcsin (8 * β)| ≤ gropeShiftBound d := abs_arcsin_eight_le_gropeShiftBound hβ
    let hβB : |-Real.arcsin (8 * β)| ≤ gropeShiftBound d := by rwa [abs_neg]
    SmoothModelGrope4D.carrier ((G.shrinkOuterCollar hc0 hc).1.subGropeRot hβ hρs0 hρ32).1 ⊆
      ((G.shrinkOuterCollar hc0 hc).1.stage.rotNegPiDivTwo.subStage hβ200 hρs0 hρ32).toThickened.thickening ∪
      (⋃ j : Fin G.stage.toThickened.genus,
        SmoothModelGrope4D.carrier (SmoothModelGrope4D.subGrope (G.childA j) hβA hρs0 hρ32).1) ∪
      (⋃ j : Fin G.stage.toThickened.genus,
        SmoothModelGrope4D.carrier (SmoothModelGrope4D.subGrope (G.childB j) hβB hρs0 hρ32).1) :=
  p1bStep3A_subGropeRot_carrier_subset (G.shrinkOuterCollar hc0 hc).1 hβ hρs0 hρ32

set_option maxHeartbeats 2400000 in
/-- **`extCollar` Core-Avoiding Tower Step**:
Exact `extCollar` upgrade of `fplus_lift_oaiTower_step_coreAvoid` using compiled
`p1bStep3A_oaiStage_to_smoothModelSurface_extCollar` (`RouteB_03A`). Given any `.uncapped` stage `r`
with core-avoiding child lifts `hChild` (`FPlusPolarLiftCoreSpec d`), produces a `SmoothModelGrope4D`
of height `d + 1` whose base stage matches `p1bStep3A_extPolarCollarMap η δ ρ_base Λ sgn ∘ TW` on
`1 - η_col ≤ ‖u‖ ≤ 1`, whose `openCapsCarrier` stays inside `Φ '' K_body` (where `K_body ⊆ U_box`),
and whose `((G.shrinkOuterCollar hc0 hc).1.subGropeRot hβ hρs0 hρ32).1.carrier` is **100% disjoint**
from `Φ '' fplusTowerBody (Tower.attach r h)` for EVERY `c ∈ (0, 1/32]`, `β ≠ 0`, `|β| ≤ gropeShiftBound (d+1)`,
and `0 < ρ ≤ |sin β| / 8`! -/
theorem p1bStep3A_lift_oaiTower_step_extCollar_coreAvoid
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {d : ℕ}
    (r : TowerStage .uncapped) (h : r.Outlet → Tower)
    (hne : r.surface.sites.sites.Nonempty)
    (hadm : (Tower.attach r h).Admissible)
    {W U_box : Set complexTwoSpace} {Φ : complexTwoSpace → M}
    (hWo : IsOpen W)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W)
    (hΦ_bij : ∀ y ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ y) ∘ Φ) y))
    (hΦ_inj : InjOn Φ W)
    (hT_W : (Tower.attach r h).support ⊆ W)
    (hW_K : Disjoint (Φ '' W) K)
    (hUbox_o : IsOpen U_box) (hUbox_W : U_box ⊆ W)
    (hUbox_sub : (Tower.attach r h).interiorSupport ⊆ U_box)
    (hChild : ∀ (o : r.Outlet) (U_c : Set complexTwoSpace),
      IsOpen U_c → U_c ⊆ U_box → (h o).interiorSupport ⊆ U_c →
      Disjoint U_c (h o).attachingBoundary.support →
      FPlusPolarLiftCoreSpec (K := K) d (h o) W U_c Φ)
    {η δ Λ : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2)
    (hη_sites : ∀ p ∈ r.surface.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η)
    (hδ0 : 0 < δ) (hδ_η : δ ≤ η / 8) (hΛ0 : 0 < Λ) (hΛ2 : Λ ≤ 1 / 2) :
    ∃ (ρ_max : ℝ) (K_body : Set complexTwoSpace),
      0 < ρ_max ∧ IsCompact K_body ∧ K_body ⊆ U_box ∧
      ∀ (ρ_base : ℝ), 0 < ρ_base → ρ_base < ρ_max →
        ∀ {b : FramedDiskBoundary M K} {TW : Euc4 → Euc4}
          (_hTW_cd : ContDiff ℝ ∞ TW)
          (_hTW_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ TW z))
          (_hTW_inj : Function.Injective TW)
          (_hTW_norm : ∀ z : Euc4, ‖(euc4ToEuc2Prod (TW z)).1‖ = ‖(euc4ToEuc2Prod z).1‖)
          (_hTW_snd : ∀ z : Euc4, (euc4ToEuc2Prod (TW z)).2 = (euc4ToEuc2Prod z).2)
          (_hTW_id : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - η / 2 → TW z = z)
          {sgn : ℝ} (_hsgn : |sgn| = 1),
          (∀ p : attachingRegion,
            b.map p = Φ (r.surface.attachingBoundary.chart
              (p1bStep3A_extPolarCollarMap η δ ρ_base Λ sgn (TW (handleToEuc4 p.1))))) →
          ∃ (G : SmoothModelGrope4D b (d + 1)) (η_col : ℝ),
            0 < η_col ∧ η_col ≤ δ / 4 ∧
            (∀ p : StandardHandle, 1 - η_col ≤ ‖(p.1 : Euc2)‖ →
              G.stage.baseMap (handleToEuc4 p) =
                Φ (r.surface.attachingBoundary.chart
                  (p1bStep3A_extPolarCollarMap η δ ρ_base Λ sgn (TW (handleToEuc4 p))))) ∧
            SmoothModelGrope4D.bodyCarrier G ⊆ Φ '' W ∧
            (∀ y ∈ SmoothModelGrope4D.bodyCarrier G,
              y ∈ Φ '' K_body ∨
              ∃ p : StandardHandle, 1 - η / 8 ≤ ‖(p.1 : Euc2)‖ ∧
                y = Φ (r.surface.attachingBoundary.chart
                  (p1bStep3A_extPolarCollarMap η δ ρ_base Λ sgn (TW (handleToEuc4 p))))) ∧
            SmoothModelGrope4D.capsCarrier G ⊆ Φ '' K_body ∧
            SmoothModelGrope4D.openCapsCarrier G ⊆ Φ '' K_body ∧
            (∀ {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 32)
              {β ρ_s : ℝ} (hβ0 : β ≠ 0) (hβ : |β| ≤ gropeShiftBound (d + 1))
              (hρs0 : 0 < ρ_s) (hρs : ρ_s ≤ |Real.sin β| / 8),
              have hρ32 : ρ_s ≤ 1 / 32 := by
                have h1 : |Real.sin β| ≤ 1 / 200 :=
                  Real.abs_sin_le_abs.trans (hβ.trans (gropeShiftBound_le_200 (d + 1)))
                linarith
              Disjoint ((G.shrinkOuterCollar hc0 hc).1.subGropeRot hβ hρs0 hρ32).1.carrier
                (Φ '' fplusTowerBody (Tower.attach r h))) := by
  classical
  let _instO : Fintype r.Outlet := Fintype.ofFinite r.Outlet
  let _instS : Fintype r.surface.sites.sites := r.surface.sites.finite.fintype
  have hr_W : r.surface.image ⊆ W := (subset_union_left.trans (Tower.stage h)).trans hT_W
  have hr_supp_eq : r.support = r.surface.image := by
    ext x; constructor
    · rintro (h1 | ⟨hEq, _⟩); exact h1; cases hEq
    · exact Or.inl
  obtain ⟨U_c, ρ_side, hρside_pos, hUc_o, hUc_sub, hUc_int, hUc_disj, hUc_pw, hUc_side⟩ :=
    p1bStep3_oai_child_sideSeparatedBoxes hadm hWo hT_W hUbox_o hUbox_sub
  have hUc_disj_bdy : ∀ o', Disjoint (U_c o') (h o').attachingBoundary.support := fun o' =>
    (hUc_disj o').mono_right ((hadm.entry o').framedCircle_image_eq ▸
      ((r.tips o').trans r.nostrict))
  have hUc_disj_sib : ∀ o₁ o₂ : r.Outlet, o₁ ≠ o₂ → Disjoint (U_c o₁) (h o₂).support := by
    intro o₁ o₂ hne'; rw [Set.disjoint_left]; intro x hx1 hx2
    by_cases hb : x ∈ (h o₂).attachingBoundary.support
    · exact Set.disjoint_left.mp (hUc_disj o₁) hx1
        (((hadm.entry o₂).framedCircle_image_eq ▸ (r.tips o₂).trans r.nostrict) hb)
    · exact Set.disjoint_left.mp (hUc_pw hne') hx1 (hUc_int o₂ ⟨hx2, hb⟩)
  choose η_max_c hηc_pos _ hLift_c using fun o : r.Outlet =>
    hChild o (U_c o) (hUc_o o) (hUc_sub o) (hUc_int o) (hUc_disj_bdy o)
  choose δ_germ hδg_pos hδg_eq using fun o : r.Outlet => p1bStep3_sameBoundaryGerm_polar_eq (hadm.entry o)
  choose δ_z hδz_pos _ hδz_eq using fun o : r.Outlet => fplus_sameBoundaryGerm_zero_eq (hadm.entry o)
  obtain ⟨e_r, U_surf, ρ_surf, ρ_tube, he_eq, hsurf_sub, htube_sub, hρsurf_pos, hρtube_pos, h2ρ_le, hSurf⟩ :=
    p1bStep3A_oaiStage_to_smoothModelSurface_extCollar r.surface hne hWo hΦ_cd hΦ_bij hΦ_inj
      hr_W hW_K hη0 hη1 hη_sites hδ0 hδ_η hΛ0 hΛ2
  obtain ⟨δ_pt, hδpt_pos, hδpt⟩ := p1bStep3_exists_puncturedTorus_axis_width
  choose K_ho hKho_cpt hKho_int hKho_split using fun o : r.Outlet =>
    fplus_towerBody_split (hadm.sub o) (lt_min (hδz_pos o) (by positivity : 0 < ρ_tube / 2))
  choose ρ_sep_ho hρsho_pos hSep_ho using fun o : r.Outlet =>
    p1bStep3_oai_compact_disj_surfaceTube r.surface hWo hr_W (hKho_cpt o)
      ((hUc_disj o).mono ((hKho_int o).trans (hUc_int o)) subset_union_left)
  obtain ⟨hKs_cpt, hKs_sub, hKs_disj⟩ :=
    p1bStep3_oai_surface_innerCore_compact r.surface hη0 hη1 hη_sites
  let K_s0 : Set complexTwoSpace := r.surface.chart ''
    ((r.surface.sites.planeInclusion '' (r.surface.sites.puncturedDisk ∩ closedBall (0 : ℂ) (1 - η / 8)) ∪
      ⋃ p ∈ r.surface.sites.sites, r.surface.sites.torusInclusion p '' puncturedTorus) ×ˢ ({(0 : ℂ)} : Set ℂ))
  have hKs0_cpt : IsCompact K_s0 :=
    (hKs_cpt.prod isCompact_singleton).image_of_continuousOn
      (r.surface.diffeoOn.cont.mono fun _ h => ⟨hKs_sub h.1, h.2⟩)
  have hKs0_sub_U : K_s0 ⊆ U_box := by
    rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    exact hUbox_sub (Tower.stageInterior_subset h (Or.inl ⟨⟨s, hKs_sub hs, rfl⟩,
      Set.disjoint_left.mp hKs_disj ⟨(s, 0), ⟨hs, rfl⟩, rfl⟩⟩))
  obtain ⟨O_surf, hOsurf_o, hKs0_Osurf, hOsurf_cl_cpt, hOsurf_cl_sub⟩ :=
    p1bStep3_compact_sub_open_closure hKs0_cpt hUbox_o hKs0_sub_U
  obtain ⟨ρ_Os, hρOs_pos, hρOs_sub⟩ :=
    p1bStep3_oai_open_contains_surfaceSliceTube r.surface hWo hr_W hKs_cpt hKs_sub hOsurf_o hKs0_Osurf
  let S_η : Finset ℝ :=
    insert (1 / 4 : ℝ) (insert (ρ_tube / 2) (insert (4 * ρ_Os)
      (insert (4 * ρ_side)
        ((Finset.univ.image fun o : r.Outlet => η_max_c o / 2) ∪
         (Finset.univ.image fun o : r.Outlet => δ_germ o / 2)))))
  let η_c : ℝ := S_η.min' (Finset.insert_nonempty _ _)
  have hηc0 : 0 < η_c := by
    dsimp only [η_c]; rw [Finset.lt_min'_iff]; intro x hx
    simp only [S_η, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with rfl | rfl | rfl | rfl | ⟨o, rfl⟩ | ⟨o, rfl⟩
    · norm_num
    · positivity
    · positivity
    · positivity
    · linarith [hηc_pos o]
    · linarith [hδg_pos o]
  have hηc_4 : η_c ≤ 1 / 4 := Finset.min'_le S_η _ (by simp [S_η])
  have hηc_tube : η_c ≤ ρ_tube / 2 := Finset.min'_le S_η _ (by simp [S_η])
  have hηc_Os : η_c ≤ 4 * ρ_Os := Finset.min'_le S_η _ (by simp [S_η])
  have hηc_side : η_c ≤ 4 * ρ_side := Finset.min'_le S_η _ (by simp [S_η])
  have hηc_max : ∀ o : r.Outlet, η_c < η_max_c o := fun o => by
    have h1 : η_c ≤ η_max_c o / 2 := Finset.min'_le S_η _ (by
      simp only [S_η, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨o, rfl⟩)))))
    linarith [hηc_pos o]
  have hηc_germ : ∀ o : r.Outlet, η_c < δ_germ o := fun o => by
    have h1 : η_c ≤ δ_germ o / 2 := Finset.min'_le S_η _ (by
      simp only [S_η, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨o, rfl⟩)))))
    linarith [hδg_pos o]
  choose ρ_c K_c hρc_pos hKc_cpt hKc_sub hGc using fun o : r.Outlet => hLift_c o hηc0 (hηc_max o)
  choose ρ_sep_b hρsb_pos hSep_b using fun o : r.Outlet =>
    p1bStep3_oai_compact_disj_surfaceTube r.surface hWo hr_W (hKc_cpt o)
      ((hUc_disj o).mono (hKc_sub o) subset_union_left)
  let K_body : Set complexTwoSpace := closure O_surf ∪ ⋃ o : r.Outlet, K_c o
  let R_all : Finset ℝ :=
    insert ρ_surf (insert (η / 2) (insert (1 / (2 * Real.pi)) (insert δ_pt (insert (ρ_tube / 2)
      (insert ρ_Os (insert ρ_side (insert (4 * (1 - η_c / 8))
        ((Finset.univ.image fun o : r.Outlet => 8 * ρ_c o) ∪
         (Finset.univ.image fun o : r.Outlet => 8 * δ_germ o) ∪
         (Finset.univ.image ρ_sep_b) ∪
         (Finset.univ.image ρ_sep_ho)))))))))
  let ρ_max : ℝ := R_all.min' (Finset.insert_nonempty _ _)
  have hρmax_pos : 0 < ρ_max := by
    dsimp only [ρ_max]; rw [Finset.lt_min'_iff]; intro x hx
    simp only [R_all, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        ((⟨o, rfl⟩ | ⟨o, rfl⟩) | ⟨o, rfl⟩) | ⟨o, rfl⟩
    · exact hρsurf_pos
    · positivity
    · positivity
    · exact hδpt_pos
    · positivity
    · exact hρOs_pos
    · exact hρside_pos
    · linarith
    · linarith [hρc_pos o]
    · linarith [hδg_pos o]
    · exact hρsb_pos o
    · exact hρsho_pos o
  refine ⟨ρ_max, K_body, hρmax_pos,
    hOsurf_cl_cpt.union (isCompact_iUnion hKc_cpt),
    union_subset hOsurf_cl_sub (iUnion_subset fun o => (hKc_sub o).trans (hUc_sub o)),
    fun ρ_base hρ0 hρ_lt {b TW} hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id {sgn} hsgn hb_eq => ?_⟩
  have hρ_surf : ρ_base < ρ_surf := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_pi : ρ_base < 1 / (2 * Real.pi) := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_pt : ρ_base < δ_pt := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_tube : ρ_base < ρ_tube / 2 := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_Os : ρ_base < ρ_Os := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_side : ρ_base < ρ_side := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_rad_c : ρ_base < 4 * (1 - η_c / 8) := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_c_lt : ∀ o, ρ_base < 8 * ρ_c o := fun o => lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by
    simp only [R_all, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl (Or.inl (Or.inl ⟨o, rfl⟩))))))))))))
  have hρ_g_lt : ∀ o, ρ_base < 8 * δ_germ o := fun o => lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by
    simp only [R_all, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl (Or.inl (Or.inr ⟨o, rfl⟩))))))))))))
  have hρ_sb_lt : ∀ o, ρ_base < ρ_sep_b o := fun o => lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by
    simp only [R_all, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl (Or.inr ⟨o, rfl⟩)))))))))))
  have hρ_sho_lt : ∀ o, ρ_base < ρ_sep_ho o := fun o => lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by
    simp only [R_all, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr ⟨o, rfl⟩))))))))))
  obtain ⟨g, e, S, hG, hS_W, hS_tube, hS_twoZone, hS_torNorm, hS_basis, _,
      ⟨η_col, hηcol0, hηcol_le, hS_col⟩, hS_base, hS_tor⟩ :=
    hSurf ρ_base hρ0 hρ_surf hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id hsgn hb_eq
  let ρ_tor : ℝ := ρ_base / 8
  let lam_tor : ℝ := 2 * Real.pi * ρ_tor
  have hρtor_pos : 0 < ρ_tor := by positivity
  have hlam0 : 0 < lam_tor := by positivity
  have hlam1 : lam_tor ≤ 1 := by
    dsimp only [lam_tor, ρ_tor]
    have h1 : 2 * Real.pi * (ρ_base / 8) < 2 * Real.pi * ((1 / (2 * Real.pi)) / 8) :=
      mul_lt_mul_of_pos_left (by linarith) (by positivity)
    have h2 : 2 * Real.pi * ((1 / (2 * Real.pi)) / 8) = 1 / 8 := by field_simp [Real.pi_ne_zero]
    linarith
  obtain ⟨hH_cd, hH_pos, hH_per⟩ := p1bStep3_pinchBridgeLift_props hlam0 hlam1
  let TW_n : Euc4 → Euc4 := p1bStep3_collarTwistEuc4 η_c (p1bStep3_pinchBridgeLift lam_tor)
  obtain ⟨hTWn_cd, hTWn_bij, hTWn_inj, hTWn_norm, hTWn_snd, hTWn_id⟩ :=
    p1bStep3_collarTwistEuc4_props hηc0 (by linarith) hH_cd hH_pos hH_per
  let outOf : Fin S.toThickened.genus ⊕ Fin S.toThickened.genus → r.Outlet :=
    Sum.elim (fun j => ⟨(e (j.cast hG), .first), Or.inl rfl⟩)
      (fun j => ⟨(e (j.cast hG), .second), Or.inl rfl⟩)
  let sgnOf : Fin S.toThickened.genus ⊕ Fin S.toThickened.genus → ℝ :=
    Sum.elim (fun _ => sgn) (fun _ => -sgn)
  let bdyOf : Fin S.toThickened.genus ⊕ Fin S.toThickened.genus → FramedDiskBoundary M K :=
    Sum.elim S.toThickened.basisA S.toThickened.basisB
  have houtOf_inj : Function.Injective outOf := by
    rintro (j₁ | j₁) (j₂ | j₂) hEq
    · exact congrArg Sum.inl (Fin.ext (by simpa using congrArg Fin.val (e.injective (congrArg (fun o : r.Outlet => o.1.1) hEq))))
    · exact TorusFactor.noConfusion (congrArg (fun o : r.Outlet => o.1.2) hEq)
    · exact TorusFactor.noConfusion (congrArg (fun o : r.Outlet => o.1.2) hEq)
    · exact congrArg Sum.inr (Fin.ext (by simpa using congrArg Fin.val (e.injective (congrArg (fun o : r.Outlet => o.1.1) hEq))))
  have hsgnOf : ∀ x, |sgnOf x| = 1 := by rintro (j | j) <;> simp [sgnOf, hsgn]
  have hOutChart_eq : ∀ o : r.Outlet,
      (r.outletCircle o).chart = r.surface.chart ∘ r.surface.sites.outletChart o.1.1.1 o.1.2 1 := fun o => by
    rw [TowerStage.outletCircle, r.surface.outgoingBoundary_eq, r.freeFactorUntwisted o.1 o.2]
  have hb_match : ∀ (x : Fin S.toThickened.genus ⊕ Fin S.toThickened.genus) (p : attachingRegion),
      (bdyOf x).map p = Φ ((h (outOf x)).attachingBoundary.chart
        (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x) (TW_n (handleToEuc4 p.1)))) := by
    rintro (j | j) p
    · have h1 := (hS_basis (j.cast hG) η_c hηc0 p).1
      rw [show (j.cast hG).cast hG.symm = j from Fin.ext rfl] at h1
      have hg := hδg_eq (outOf (Sum.inl j)) hηc0 (hηc_germ _) hρtor_pos (by dsimp [ρ_tor]; linarith [hρ_g_lt (outOf (Sum.inl j))])
        hsgn hTWn_norm hTWn_snd p.1 (by rw [mem_sphere_zero_iff_norm.mp p.2]; linarith)
      simp only [bdyOf, sgnOf, Sum.elim_inl]
      rw [h1, hg, hOutChart_eq _, Function.comp_apply]
      dsimp only [outOf, TW_n, lam_tor, ρ_tor]
      rw [p1bStep3_collarTwistEuc4_on_attaching hηc0 (by linarith) p]; rfl
    · have h1 := (hS_basis (j.cast hG) η_c hηc0 p).2
      rw [show (j.cast hG).cast hG.symm = j from Fin.ext rfl] at h1
      have hg := hδg_eq (outOf (Sum.inr j)) hηc0 (hηc_germ _) hρtor_pos (by dsimp [ρ_tor]; linarith [hρ_g_lt (outOf (Sum.inr j))])
        (by rwa [abs_neg]) hTWn_norm hTWn_snd p.1 (by rw [mem_sphere_zero_iff_norm.mp p.2]; linarith)
      simp only [bdyOf, sgnOf, Sum.elim_inr]
      rw [h1, hg, hOutChart_eq _, Function.comp_apply]
      dsimp only [outOf, TW_n, lam_tor, ρ_tor]
      rw [p1bStep3_collarTwistEuc4_on_attaching hηc0 (by linarith) p]; rfl
  choose G_x hGx_W hGx_body hGx_caps hGx_open hGx_avoid using fun x =>
    hGc (outOf x) ρ_tor hρtor_pos (by dsimp [ρ_tor]; linarith [hρ_c_lt (outOf x)])
      hTWn_cd hTWn_bij hTWn_inj hTWn_norm hTWn_snd hTWn_id (hsgnOf x) (hb_match x)
  have hCol_props : ∀ (x : Fin S.toThickened.genus ⊕ Fin S.toThickened.genus) (p : StandardHandle),
      1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ →
      let o := outOf x
      let w_pol := p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x) (TW_n (handleToEuc4 p))
      let t := (o.1.2.outletCoordinates w_pol).1
      let w := (o.1.2.outletCoordinates w_pol).2
      (h o).attachingBoundary.chart w_pol = r.surface.chart (r.surface.sites.torusInclusion o.1.1.1 t, w) ∧
      t ∈ puncturedTorus ∧ ‖w‖ ≤ ρ_side ∧ ‖w‖ ≤ 2 * ρ_Os ∧
      ‖w‖ < ρ_tube ∧
      (o.1.2 = .first → 0 < w.re) ∧ (o.1.2 = .second → w.re < 0) ∧
      (‖(p.1 : Euc2)‖ < 1 → ρ_tor < ‖w‖) := by
    intro x p hge o w_pol t w
    set u_t := (euc4ToEuc2Prod (TW_n (handleToEuc4 p))).1
    set v_t := (euc4ToEuc2Prod (TW_n (handleToEuc4 p))).2
    have hu_lo : 1 - η_c / 8 ≤ ‖u_t‖ := by rw [hTWn_norm]; simpa [handleToEuc4] using hge
    have hu_le : ‖u_t‖ ≤ 1 := by rw [hTWn_norm]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2
    have hp2_le : ‖(euc4ToEuc2Prod (handleToEuc4 p)).2‖ ≤ 1 := by
      simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2
    have hv0 : |v_t 0| ≤ 3 / 2 := by
      dsimp only [v_t]; rw [hTWn_snd]
      linarith [(Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod (handleToEuc4 p)).2 0).trans hp2_le]
    have hv1 : |v_t 1| ≤ 3 / 2 := by
      dsimp only [v_t]; rw [hTWn_snd]
      linarith [(Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod (handleToEuc4 p)).2 1).trans hp2_le]
    have hρtor_rad : ρ_tor < (1 - η_c / 8) / 2 := by dsimp [ρ_tor]; linarith
    have hw_eq : w_pol = p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x) (euc2ProdToEuc4 (u_t, v_t)) := by
      simp [w_pol, u_t, v_t, euc2ProdToEuc4_euc4ToEuc2Prod]
    have hout := p1bStep3_polarCollarMap_outlet_props hηc0 (by linarith) hρtor_pos (hsgnOf x)
      hρtor_rad hu_lo hu_le hv0 hv1 o.1.2
    have hwnorm : ‖w‖ ≤ η_c / 8 + ρ_base / 4 := by
      dsimp only [w]; rw [hw_eq]; have h1 := hout.2.2.1; dsimp only [ρ_tor] at h1; linarith
    have hgerm_eq : (h o).attachingBoundary.chart w_pol =
        r.surface.chart (r.surface.sites.torusInclusion o.1.1.1 t, w) := by
      rw [hδg_eq o hηc0 (hηc_germ o) hρtor_pos (by dsimp [ρ_tor]; linarith [hρ_g_lt o])
        (hsgnOf x) hTWn_norm hTWn_snd p hge, hOutChart_eq o]
      simp only [Function.comp_apply, HandleSites.outletChart, rotateNormal_one]; rfl
    refine ⟨hgerm_eq, ?_, by linarith, by linarith, by linarith,
      by dsimp [w]; rw [hw_eq]; exact hout.1, by dsimp [w]; rw [hw_eq]; exact hout.2.1, fun hlt => ?_⟩
    · dsimp only [t]; rw [hw_eq]
      exact hδpt o.1.2 _ _ (lt_of_le_of_lt hout.2.2.2 (by dsimp [ρ_tor]; linarith))
    · dsimp only [w]; rw [hw_eq]
      exact p1bStep3_polarCollarMap_exit_norm_gt hηc0 (by linarith) hρtor_pos (hsgnOf x)
        hρtor_rad hu_lo (by rw [hTWn_norm]; simpa [handleToEuc4] using hlt) hv1 o.1.2
  have hCol_in_Osurf : ∀ x (p : StandardHandle), 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ →
      (h (outOf x)).attachingBoundary.chart
        (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x) (TW_n (handleToEuc4 p))) ∈ O_surf := by
    intro x p hge
    obtain ⟨heq, ht, _, hOs, _, _, _, _⟩ := hCol_props x p hge
    rw [heq]
    exact hρOs_sub ⟨_, ⟨Or.inr (mem_iUnion₂.mpr ⟨(outOf x).1.1.1, (outOf x).1.1.2, _, ht, rfl⟩),
      mem_closedBall_zero_iff.mpr hOs⟩, rfl⟩
  have hCol_pw_disj : ∀ x₁ x₂ (p₁ p₂ : StandardHandle), x₁ ≠ x₂ →
      1 - η_c / 8 ≤ ‖(p₁.1 : Euc2)‖ → 1 - η_c / 8 ≤ ‖(p₂.1 : Euc2)‖ →
      Φ ((h (outOf x₁)).attachingBoundary.chart
          (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x₁) (TW_n (handleToEuc4 p₁)))) ≠
        Φ ((h (outOf x₂)).attachingBoundary.chart
          (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x₂) (TW_n (handleToEuc4 p₂)))) := by
    intro x₁ x₂ p₁ p₂ hne' hge₁ hge₂ hEq
    obtain ⟨heq₁, ht₁, _, _, ht0₁, hpos₁, hneg₁, _⟩ := hCol_props x₁ p₁ hge₁
    obtain ⟨heq₂, ht₂, _, _, ht0₂, hpos₂, hneg₂, _⟩ := hCol_props x₂ p₂ hge₂
    have h1 := hΦ_inj (hUbox_W (hOsurf_cl_sub (subset_closure (hCol_in_Osurf x₁ p₁ hge₁))))
      (hUbox_W (hOsurf_cl_sub (subset_closure (hCol_in_Osurf x₂ p₂ hge₂)))) hEq
    rw [heq₁, heq₂] at h1
    have h1_src : (r.surface.sites.torusInclusion (outOf x₁).1.1.1 _, _) ∈ e_r.source :=
      (htube_sub ⟨hsurf_sub (r.surface.sites.torus_mem_surface (outOf x₁).1.1.2 _ ht₁), mem_ball_zero_iff.mpr ht0₁⟩).1
    have h2_src : (r.surface.sites.torusInclusion (outOf x₂).1.1.1 _, _) ∈ e_r.source :=
      (htube_sub ⟨hsurf_sub (r.surface.sites.torus_mem_surface (outOf x₂).1.1.2 _ ht₂), mem_ball_zero_iff.mpr ht0₂⟩).1
    have h2 := e_r.injOn h1_src h2_src (by rw [congrFun he_eq, congrFun he_eq]; exact h1)
    have h3 := r.surface.sites.torusInclusion_eq (outOf x₁).1.1.2 (outOf x₂).1.1.2
      (puncturedTorus_subset_chart ht₁) (puncturedTorus_subset_chart ht₂) (congrArg Prod.fst h2)
    have hf_ne : (outOf x₁).1.2 ≠ (outOf x₂).1.2 := fun hf =>
      hne' (houtOf_inj (Subtype.ext (Prod.ext (Subtype.ext h3.1) hf)))
    cases hf1 : (outOf x₁).1.2 <;> cases hf2 : (outOf x₂).1.2
    · exact hf_ne (hf1.trans hf2.symm)
    · linarith [hpos₁ hf1, hneg₂ hf2, congrArg (fun q : r.surface.sites.ambientSurface × ℂ => q.2.re) h2]
    · linarith [hneg₁ hf1, hpos₂ hf2, congrArg (fun q : r.surface.sites.ambientSurface × ℂ => q.2.re) h2]
    · exact hf_ne (hf1.trans hf2.symm)
  have hKc_disj_col : ∀ o₁ x₂ (p₂ : StandardHandle), o₁ ≠ outOf x₂ → 1 - η_c / 8 ≤ ‖(p₂.1 : Euc2)‖ →
      Φ ((h (outOf x₂)).attachingBoundary.chart
        (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x₂) (TW_n (handleToEuc4 p₂)))) ∉ Φ '' U_c o₁ := by
    intro o₁ x₂ p₂ hne' hge₂ ⟨y, hy, hEq⟩
    have h1 := hΦ_inj (hUbox_W (hUc_sub _ hy))
      (hUbox_W (hOsurf_cl_sub (subset_closure (hCol_in_Osurf x₂ p₂ hge₂)))) hEq
    obtain ⟨heq₂, ht₂, hside₂, _, _, hpos₂, hneg₂, _⟩ := hCol_props x₂ p₂ hge₂
    rw [heq₂] at h1
    exact hUc_side o₁ (outOf x₂) hne' _ _ ht₂ hside₂ hpos₂ hneg₂ (h1 ▸ hy)
  have hChild_inter_stage : ∀ x,
      SmoothModelGrope4D.bodyCarrier (G_x x) ∩ S.toThickened.thickening = Set.range (bdyOf x).map := by
    intro x
    apply Subset.antisymm _ (subset_inter (SmoothModelGrope4D.bdry_subset_bodyCarrier (G_x x))
      (by rcases x with j | j; exact S.toThickened.basisA_subset j; exact S.toThickened.basisB_subset j))
    rintro y ⟨hy_b, hy_S⟩
    rcases hGx_body x _ hy_b with ⟨z, hz, rfl⟩ | ⟨p, hge, rfl⟩
    · exfalso
      rcases hS_tube hy_S with ⟨z', hz', hEq⟩
      have hz'W : z' ∈ W := by
        rcases hz' with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        exact (htube_sub ⟨hsurf_sub hs, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw])⟩).2
      have hsub : r.surface.chart '' (r.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base)) ⊆
          r.surface.chart '' (r.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_sep_b (outOf x))) :=
        image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith [hρ_sb_lt (outOf x)])))
      exact Set.disjoint_left.mp (hSep_b (outOf x)) hz
        ((hΦ_inj (hUbox_W (hUc_sub _ (hKc_sub _ hz))) hz'W hEq.symm) ▸ hsub hz')
    · by_cases hlt : ‖(p.1 : Euc2)‖ < 1
      · exfalso
        obtain ⟨heq, ht, _, _, htube, _, _, hexit⟩ := hCol_props x p hge
        rw [heq] at hy_S
        have hle := hS_torNorm (Sum.elim (fun j => j.cast hG) (fun j => j.cast hG) x) _ _ ht
          (by rcases x with j | j <;> exact hy_S) htube
        have hgt := hexit hlt; dsimp only [ρ_tor] at hgt; linarith
      · have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hlt)
        exact ⟨⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩, by simpa [TW_n] using hb_match x ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩⟩
  have hChild_pw : Pairwise (fun x₁ x₂ =>
      Disjoint (SmoothModelGrope4D.bodyCarrier (G_x x₁)) (SmoothModelGrope4D.bodyCarrier (G_x x₂))) := by
    intro x₁ x₂ hne'; rw [Set.disjoint_left]; intro y hy₁ hy₂
    rcases hGx_body x₁ _ hy₁ with ⟨z₁, hz₁, rfl⟩ | ⟨p₁, hge₁, rfl⟩
    · rcases hGx_body x₂ _ hy₂ with ⟨z₂, hz₂, hEq⟩ | ⟨p₂, hge₂, hEq⟩
      · exact Set.disjoint_left.mp (hUc_pw fun h => hne' (houtOf_inj h)) (hKc_sub _ hz₁)
          ((hΦ_inj (hUbox_W (hUc_sub _ (hKc_sub _ hz₁))) (hUbox_W (hUc_sub _ (hKc_sub _ hz₂))) hEq.symm) ▸ hKc_sub _ hz₂)
      · exact hKc_disj_col (outOf x₁) x₂ p₂ (fun h => hne' (houtOf_inj h)) hge₂ (hEq ▸ ⟨z₁, hKc_sub _ hz₁, rfl⟩)
    · rcases hGx_body x₂ _ hy₂ with ⟨z₂, hz₂, hEq⟩ | ⟨p₂, hge₂, hEq⟩
      · exact hKc_disj_col (outOf x₂) x₁ p₁ (fun h => hne'.symm (houtOf_inj h)) hge₁ ⟨z₂, hKc_sub _ hz₂, hEq⟩
      · exact hCol_pw_disj x₁ x₂ p₁ p₂ hne' hge₁ hge₂ hEq
  have hChild_open_disj_S : ∀ x,
      Disjoint (SmoothModelGrope4D.openCapsCarrier (G_x x)) S.toThickened.thickening := by
    intro x; rw [Set.disjoint_left]; intro y hy_o hy_S
    rcases hGx_open x _ hy_o with ⟨z, hz, rfl⟩ | ⟨p, hge, hlt, rfl⟩
    · rcases hS_tube hy_S with ⟨z', hz', hEq⟩
      have hz'W : z' ∈ W := by
        rcases hz' with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        exact (htube_sub ⟨hsurf_sub hs, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw])⟩).2
      have hsub : r.surface.chart '' (r.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base)) ⊆
          r.surface.chart '' (r.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_sep_b (outOf x))) :=
        image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith [hρ_sb_lt (outOf x)])))
      exact Set.disjoint_left.mp (hSep_b (outOf x)) hz
        ((hΦ_inj (hUbox_W (hUc_sub _ (hKc_sub _ hz))) hz'W hEq.symm) ▸ hsub hz')
    · obtain ⟨heq, ht, _, _, htube, _, _, hexit⟩ := hCol_props x p hge
      rw [heq] at hy_S
      have hle := hS_torNorm (Sum.elim (fun j => j.cast hG) (fun j => j.cast hG) x) _ _ ht
        (by rcases x with j | j <;> exact hy_S) htube
      have hgt := hexit hlt; dsimp only [ρ_tor] at hgt; linarith
  have hChild_open_disj_one : ∀ x y_idx,
      Disjoint (SmoothModelGrope4D.openCapsCarrier (G_x x)) (SmoothModelGrope4D.bodyCarrier (G_x y_idx)) := by
    intro x y_idx
    by_cases hxy : x = y_idx
    · rw [hxy]; exact p1bStep3_grope_openCaps_disj_body (G_x y_idx)
    · rw [Set.disjoint_left]; intro y hy_o hy_b
      rcases hGx_open x _ hy_o with ⟨z₁, hz₁, rfl⟩ | ⟨p₁, hge₁, _, rfl⟩
      · rcases hGx_body y_idx _ hy_b with ⟨z₂, hz₂, hEq⟩ | ⟨p₂, hge₂, hEq⟩
        · exact Set.disjoint_left.mp (hUc_pw fun h => hxy (houtOf_inj h)) (hKc_sub _ hz₁)
            ((hΦ_inj (hUbox_W (hUc_sub _ (hKc_sub _ hz₁))) (hUbox_W (hUc_sub _ (hKc_sub _ hz₂))) hEq.symm) ▸ hKc_sub _ hz₂)
        · exact hKc_disj_col (outOf x) y_idx p₂ (fun h => hxy (houtOf_inj h)) hge₂ (hEq ▸ ⟨z₁, hKc_sub _ hz₁, rfl⟩)
      · rcases hGx_body y_idx _ hy_b with ⟨z₂, hz₂, hEq⟩ | ⟨p₂, hge₂, hEq⟩
        · exact hKc_disj_col (outOf y_idx) x p₁ (fun h => Ne.symm hxy (houtOf_inj h)) hge₁ ⟨z₂, hKc_sub _ hz₂, hEq⟩
        · exact hCol_pw_disj x y_idx p₁ p₂ hxy hge₁ hge₂ hEq
  let G : SmoothModelGrope4D b (d + 1) :=
    { stage := S
      childA := fun j => G_x (Sum.inl j)
      childB := fun j => G_x (Sum.inr j)
      childA_inter_stage := fun j => hChild_inter_stage (Sum.inl j)
      childB_inter_stage := fun j => hChild_inter_stage (Sum.inr j)
      child_body_pw := by rintro (j₁ | j₁) (j₂ | j₂) hne <;> exact hChild_pw hne
      child_openCaps_disj_body := by
        rintro (j | j) <;>
        exact Disjoint.union_right (Disjoint.union_right (hChild_open_disj_S _)
          (disjoint_iUnion_right.mpr fun k => hChild_open_disj_one _ (Sum.inl k)))
          (disjoint_iUnion_right.mpr fun k => hChild_open_disj_one _ (Sum.inr k)) }
  have hS_zone_K : ∀ y ∈ S.toThickened.thickening, y ∈ Φ '' K_body ∨
      ∃ p : StandardHandle, 1 - η / 8 ≤ ‖(p.1 : Euc2)‖ ∧
        y = Φ (r.surface.attachingBoundary.chart
          (p1bStep3A_extPolarCollarMap η δ ρ_base Λ sgn (TW (handleToEuc4 p)))) := by
    intro y hy
    rcases hS_twoZone y hy with ⟨_, ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩, rfl⟩ | hcol
    · refine Or.inl ⟨_, Or.inl (subset_closure (hρOs_sub ⟨(s, w), ⟨hs, ?_⟩, rfl⟩)), rfl⟩
      exact closedBall_subset_closedBall (by linarith) hw
    · exact Or.inr hcol
  have hGx_in_K : ∀ x y, (y ∈ Φ '' K_c (outOf x) ∨
      ∃ p : StandardHandle, 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ ∧
        y = Φ ((h (outOf x)).attachingBoundary.chart
          (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x) (TW_n (handleToEuc4 p))))) →
      y ∈ Φ '' K_body := by
    rintro x y (⟨z, hz, rfl⟩ | ⟨p, hge, rfl⟩)
    · exact ⟨z, Or.inr (mem_iUnion.mpr ⟨outOf x, hz⟩), rfl⟩
    · exact ⟨_, Or.inl (subset_closure (hCol_in_Osurf x p hge)), rfl⟩
  have hCol_avoid_r : ∀ x (p : StandardHandle), 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ →
      Φ ((h (outOf x)).attachingBoundary.chart
        (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x) (TW_n (handleToEuc4 p)))) ∉ Φ '' r.surface.image := by
    intro x p hge ⟨_, ⟨s, hs, rfl⟩, hEq⟩
    obtain ⟨heq, ht, _, _, ht0, hpos, hneg, _⟩ := hCol_props x p hge
    have h1 := hΦ_inj (hr_W ⟨s, hs, rfl⟩) (hUbox_W (hOsurf_cl_sub (subset_closure (hCol_in_Osurf x p hge)))) hEq
    rw [heq] at h1
    have hs_src : (s, (0 : ℂ)) ∈ e_r.source :=
      (htube_sub ⟨hsurf_sub hs, mem_ball_zero_iff.mpr (by rw [norm_zero]; exact hρtube_pos)⟩).1
    have ht_src : (r.surface.sites.torusInclusion (outOf x).1.1.1 _, _) ∈ e_r.source :=
      (htube_sub ⟨hsurf_sub (r.surface.sites.torus_mem_surface (outOf x).1.1.2 _ ht), mem_ball_zero_iff.mpr ht0⟩).1
    have h2 := e_r.injOn hs_src ht_src (by rw [congrFun he_eq, congrFun he_eq]; exact h1)
    have hre := congrArg (fun q : r.surface.sites.ambientSurface × ℂ => q.2.re) h2
    cases hf : (outOf x).1.2
    · linarith [hpos hf, Complex.zero_re]
    · linarith [hneg hf, Complex.zero_re]
  have hCol_avoid_sib : ∀ x (o' : r.Outlet) (p : StandardHandle), outOf x ≠ o' →
      1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ →
      Φ ((h (outOf x)).attachingBoundary.chart
        (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x) (TW_n (handleToEuc4 p)))) ∉ Φ '' fplusTowerBody (h o') := by
    intro x o' p hne' hge ⟨z_b, hzb, hEq⟩
    rcases hKho_split o' z_b hzb with hzK | ⟨zc, hlo, hhi, rfl⟩
    · exact hKc_disj_col o' x p hne'.symm hge ⟨z_b, hUc_int o' (hKho_int o' hzK), hEq⟩
    · have hg0 : (h o').attachingBoundary.chart (zc, 0) =
          r.surface.chart (r.surface.sites.outletChart o'.1.1.1 o'.1.2 1 (zc, 0)) := by
        rw [hδz_eq o' zc (by linarith [min_le_left (δ_z o') (ρ_tube / 2)]) hhi, hOutChart_eq o']; rfl
      rw [hg0, fplus_outletChart_zero_eq] at hEq
      obtain ⟨heq, ht, _, _, ht0, hpos, hneg, _⟩ := hCol_props x p hge
      have hpt := axes_subset_puncturedTorus (coordinateCircle_axes o'.1.2 (radialDirection zc))
      have hwn : ‖toComplex (o'.1.2.signedDistance (1 - ‖zc‖)) 0‖ < ρ_tube := by
        rw [fplus_signedDistance_norm hhi]; linarith [min_le_right (δ_z o') (ρ_tube / 2)]
      have ho_src : (r.surface.sites.torusInclusion o'.1.1.1 (o'.1.2.coordinateCircle (radialDirection zc)),
          toComplex (o'.1.2.signedDistance (1 - ‖zc‖)) 0) ∈ e_r.source ∩ r.surface.chart ⁻¹' W :=
        htube_sub ⟨hsurf_sub (r.surface.sites.torus_mem_surface o'.1.1.2 _ hpt), mem_ball_zero_iff.mpr hwn⟩
      have h1 := hΦ_inj ho_src.2 (hUbox_W (hOsurf_cl_sub (subset_closure (hCol_in_Osurf x p hge)))) hEq
      rw [heq] at h1
      have ht_src : (r.surface.sites.torusInclusion (outOf x).1.1.1 _, _) ∈ e_r.source :=
        (htube_sub ⟨hsurf_sub (r.surface.sites.torus_mem_surface (outOf x).1.1.2 _ ht), mem_ball_zero_iff.mpr ht0⟩).1
      have h2 := e_r.injOn ho_src.1 ht_src (by rw [congrFun he_eq, congrFun he_eq]; exact h1)
      have h3 := r.surface.sites.torusInclusion_eq o'.1.1.2 (outOf x).1.1.2
        (puncturedTorus_subset_chart hpt) (puncturedTorus_subset_chart ht) (congrArg Prod.fst h2)
      have hf_ne : o'.1.2 ≠ (outOf x).1.2 := fun hf =>
        hne'.symm (Subtype.ext (Prod.ext (Subtype.ext h3.1) hf))
      have hre := congrArg (fun q : r.surface.sites.ambientSurface × ℂ => q.2.re) h2
      cases hfo : o'.1.2 <;> cases hfx : (outOf x).1.2
      · exact hf_ne (hfo.trans hfx.symm)
      · have hge0 : 0 ≤ (toComplex (TorusFactor.first.signedDistance (1 - ‖zc‖)) 0).re := by
          simp [TorusFactor.signedDistance, toComplex]; linarith
        rw [hfo] at hre; linarith [hneg hfx]
      · have hle0 : (toComplex (TorusFactor.second.signedDistance (1 - ‖zc‖)) 0).re ≤ 0 := by
          simp [TorusFactor.signedDistance, toComplex]; linarith
        rw [hfo] at hre; linarith [hpos hfx]
      · exact hf_ne (hfo.trans hfx.symm)
  have hGx_avoid_other : ∀ x, Disjoint (SmoothModelGrope4D.carrier (G_x x)) (Φ '' r.support) ∧
      ∀ o', outOf x ≠ o' → Disjoint (SmoothModelGrope4D.carrier (G_x x)) (Φ '' fplusTowerBody (h o')) := by
    intro x
    have hmem_case : ∀ y ∈ SmoothModelGrope4D.carrier (G_x x),
        y ∈ Φ '' K_c (outOf x) ∨
        ∃ p : StandardHandle, 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ ∧
          y = Φ ((h (outOf x)).attachingBoundary.chart
            (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x) (TW_n (handleToEuc4 p)))) := by
      rintro y (hb | hc); exact hGx_body x y hb; exact hGx_caps x y hc
    refine ⟨Set.disjoint_left.mpr fun y hy hr' => ?_, fun o' hne' => Set.disjoint_left.mpr fun y hy ho' => ?_⟩
    · rcases hmem_case y hy with ⟨z, hz, rfl⟩ | ⟨p, hge, rfl⟩
      · rcases hr' with ⟨w, hw, hEq⟩
        exact Set.disjoint_left.mp (hUc_disj (outOf x)) (hKc_sub _ hz)
          ((hΦ_inj (hT_W (Tower.stage h hw)) (hUbox_W (hUc_sub _ (hKc_sub _ hz))) hEq) ▸ hw)
      · exact hCol_avoid_r x p hge (hr_supp_eq ▸ hr')
    · rcases hmem_case y hy with ⟨z, hz, rfl⟩ | ⟨p, hge, rfl⟩
      · rcases ho' with ⟨w, hw, hEq⟩
        have hw' := fplusTowerBody_subset_support (h o') hw
        exact Set.disjoint_left.mp (hUc_disj_sib (outOf x) o' hne') (hKc_sub _ hz)
          ((hΦ_inj (hT_W (Tower.child_subset h o' hw')) (hUbox_W (hUc_sub _ (hKc_sub _ hz))) hEq) ▸ hw')
      · exact hCol_avoid_sib x o' p hne' hge ho'
  refine ⟨G, η_col, hηcol0, hηcol_le, hS_col, ?_, ?_, ?_, ?_, ?_⟩
  · refine union_subset (union_subset hS_W (iUnion_subset fun j => hGx_W (Sum.inl j)))
      (iUnion_subset fun j => hGx_W (Sum.inr j))
  · rintro y ((hyS | hA) | hB)
    · exact hS_zone_K y hyS
    · rcases mem_iUnion.mp hA with ⟨j, hj⟩; exact Or.inl (hGx_in_K (Sum.inl j) y (hGx_body _ y hj))
    · rcases mem_iUnion.mp hB with ⟨j, hj⟩; exact Or.inl (hGx_in_K (Sum.inr j) y (hGx_body _ y hj))
  · rintro y (hA | hB)
    · rcases mem_iUnion.mp hA with ⟨j, hj⟩; exact hGx_in_K (Sum.inl j) y (hGx_caps _ y hj)
    · rcases mem_iUnion.mp hB with ⟨j, hj⟩; exact hGx_in_K (Sum.inr j) y (hGx_caps _ y hj)
  · rintro y (hA | hB)
    · rcases mem_iUnion.mp hA with ⟨j, hj⟩
      refine hGx_in_K (Sum.inl j) y ?_
      rcases hGx_open _ y hj with hK | ⟨p, hge, _, hp⟩; exact Or.inl hK; exact Or.inr ⟨p, hge, hp⟩
    · rcases mem_iUnion.mp hB with ⟨j, hj⟩
      refine hGx_in_K (Sum.inr j) y ?_
      rcases hGx_open _ y hj with hK | ⟨p, hge, _, hp⟩; exact Or.inl hK; exact Or.inr ⟨p, hge, hp⟩
  · intro c hc0 hc β ρ_s hβ0 hβ hρs0 hρs
    have hβ_pos : 0 < |β| := abs_pos.mpr hβ0
    have hβ200 : |β| ≤ 1 / 200 := hβ.trans (gropeShiftBound_le_200 (d + 1))
    have hρs4 : ρ_s ≤ |Real.sin β| / 4 := by linarith [abs_nonneg (Real.sin β)]
    have hρ32 : ρ_s ≤ 1 / 32 := fplus_rho_le_32 (hβ200.trans (by norm_num)) hρs4
    obtain ⟨hβA0, hβA, hρA⟩ := fplus_arcsin_eight_shift hβ_pos hβ hρs4
    have hβB0 : 0 < |-Real.arcsin (8 * β)| := by rwa [abs_neg]
    have hβB : |-Real.arcsin (8 * β)| ≤ gropeShiftBound d := by rwa [abs_neg]
    have hρB : ρ_s ≤ |Real.sin (-Real.arcsin (8 * β))| / 4 := by rwa [Real.sin_neg, abs_neg]
    let G_cut := (G.shrinkOuterCollar hc0 hc).1
    obtain ⟨hScut_base_rel, hScut_tor_eq, hScut_sub_S⟩ := p1bStep3A_shrinkOuterCollar_stage_props G hc0 hc
    have hScut_base : ∀ p : StandardHandle, p ∈ puncturedDiscBase G_cut.stage.toThickened.genus G_cut.stage.genus_pos →
        ∃ u' : ClosedD2, euc2ToComplex_A9 u'.1 ∈ r.surface.sites.planeChartSource ∧
          let q := p1bStep3A_extPolarCollarMap η δ ρ_base Λ sgn (TW (handleToEuc4 (u', p.2)))
          q.1 ∈ r.surface.sites.puncturedDisk ∧ ‖q.2‖ ≤ 2 * ρ_base ∧
          G_cut.stage.baseMap (handleToEuc4 p) = Φ (r.surface.chart (r.surface.sites.thickenedBase q)) := by
      intro p hp
      obtain ⟨q_h, hq_pb, hq_snd, hbase_eq⟩ := hScut_base_rel p hp
      obtain ⟨u', hu'_src, hq_pd, hq_n, hEq⟩ := hS_base q_h hq_pb
      refine ⟨u', hu'_src, ?_, ?_, ?_⟩
      · rwa [← hq_snd]
      · rwa [← hq_snd]
      · rw [hbase_eq, hEq, hq_snd]
    have hScut_tor : ∀ (j : Fin G_cut.stage.toThickened.genus) (z : Euc4), z ∈ modelPuncturedTorus4D →
        ∃ (s_t : r.surface.sites.sites) (t : twoTorus),
          t ∈ puncturedTorus ∧
          let v := torusThickInvV z
          let w : ℂ := ⟨(ρ_base / 8) * v 0, sgn * ((ρ_base / 8) * v 1)⟩
          ‖w‖ ≤ ρ_base / 4 ∧
          G_cut.stage.torusMap j z = Φ (r.surface.chart (r.surface.sites.torusInclusion s_t.1 t, w)) := fun j z hz => by
      obtain ⟨s_t, t, ht, hw, hEq⟩ := hS_tor j z hz
      exact ⟨s_t, t, ht, hw, (hScut_tor_eq j z).trans hEq⟩
    have hScut_rot_disj_r : Disjoint (G_cut.stage.rotNegPiDivTwo.subStage hβ200 hρs0 hρ32).toThickened.thickening
        (Φ '' r.surface.image) :=
      p1bStep3A_rotSubStage_disj_oaiImage r.surface hWo hΦ_inj hr_W he_eq hsurf_sub htube_sub
        G_cut.stage hη0 hδ0 hρ0 (by linarith) hΛ0 hΛ2 hsgn hTW_norm hTW_snd hScut_base hScut_tor
        hβ0 hβ200 hρs0 hρs
    have hScut_rot_disj_ex : ∀ (p_s : ScaledDisk) (_hp : p_s ∈ r.surface.sites.sites) (f : TorusFactor) (z_c : ℂ),
        1 - ρ_tube < ‖z_c‖ → ‖z_c‖ ≤ 1 →
        Φ (r.surface.chart (r.surface.sites.outletChart p_s f 1 (z_c, 0))) ∉
          (G_cut.stage.rotNegPiDivTwo.subStage hβ200 hρs0 hρ32).toThickened.thickening := by
      intro p_s hp_s f z_c hzc_lo hzc_hi hyS
      rw [fplus_outletChart_zero_eq] at hyS
      have hpt_c := axes_subset_puncturedTorus (coordinateCircle_axes f (radialDirection z_c))
      have hwn_c : ‖toComplex (f.signedDistance (1 - ‖z_c‖)) 0‖ < ρ_tube := by
        rw [fplus_signedDistance_norm hzc_hi]; linarith
      have hsrc_c : (r.surface.sites.torusInclusion p_s (f.coordinateCircle (radialDirection z_c)),
          toComplex (f.signedDistance (1 - ‖z_c‖)) 0) ∈ e_r.source ∩ r.surface.chart ⁻¹' W :=
        htube_sub ⟨hsurf_sub (r.surface.sites.torus_mem_surface hp_s _ hpt_c), mem_ball_zero_iff.mpr hwn_c⟩
      rw [(G_cut.stage.rotNegPiDivTwo.subStage hβ200 hρs0 hρ32).thickening_eq] at hyS
      rcases hyS with ⟨_, ⟨p, hp, rfl⟩, hEq⟩ | hyTor
      · let v_strip : Euc2 := normalStripBlendMap β ρ_s p.1.1 p.2.1
        let v_rot_val : Euc2 := (euc4ToEuc2Prod (collarRotMap (-(Real.pi / 2)) (euc2ProdToEuc4 (p.1.1, v_strip)))).2
        have hv_rot_norm : ‖v_rot_val‖ = ‖v_strip‖ := by
          dsimp [v_rot_val, collarRotMap]; simp [norm_rotAngle2D]
        let v' : ClosedD2 := ⟨v_rot_val, mem_closedBall_zero_iff.mpr (hv_rot_norm ▸
          normalStripBlendMap_maps_closedD2 (hβ200.trans (by norm_num)) hρs0 hρ32 (mem_closedBall_zero_iff.mp p.2.2))⟩
        obtain ⟨u', -, hq_pd, hq_n, hbase_eq⟩ := hScut_base (p.1, v') hp
        have harg : collarRotMap (-(Real.pi / 2)) (baseStripMap4D β ρ_s (handleToEuc4 p)) =
            handleToEuc4 (p.1, v') := by
          simp [baseStripMap4D, collarRotMap, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, v', v_rot_val, v_strip]
        change G_cut.stage.baseMap (collarRotMap (-(Real.pi / 2)) (baseStripMap4D β ρ_s (handleToEuc4 p))) = _ at hEq
        rw [harg, hbase_eq] at hEq
        set q := p1bStep3A_extPolarCollarMap η δ ρ_base Λ sgn (TW (handleToEuc4 (u', v')))
        have hsrc_q : r.surface.sites.thickenedBase q ∈ e_r.source ∩ r.surface.chart ⁻¹' W :=
          htube_sub ⟨hsurf_sub (r.surface.sites.plane_mem_surface hq_pd),
            mem_ball_zero_iff.mpr (by change ‖q.2‖ < ρ_tube; linarith)⟩
        have hch := hΦ_inj hsrc_q.2 hsrc_c.2 hEq
        have hpair := e_r.injOn hsrc_q.1 hsrc_c.1 (by rw [congrFun he_eq, congrFun he_eq]; exact hch)
        exact fplus_planeInclusion_ne_coordinateCircle hp_s hq_pd f (radialDirection z_c) (congrArg Prod.fst hpair)
      · have hdisj := p1bStep3A_subStage_disj_zeroImSlice r.surface hWo hΦ_inj hr_W he_eq hsurf_sub htube_sub
          G_cut.stage hη0 hδ0 hρ0 (by linarith) hΛ0 hΛ2 hsgn hTW_norm hTW_snd hScut_base hScut_tor
          hβ0 hβ200 hρs0 hρs
        dsimp only at hdisj
        have hsub : (G_cut.stage.rotNegPiDivTwo.subStage hβ200 hρs0 hρ32).torusMap =
            (G_cut.stage.subStage hβ200 hρs0 hρ32).torusMap := rfl
        exact Set.disjoint_left.mp hdisj
          (by rw [(G_cut.stage.subStage hβ200 hρs0 hρ32).thickening_eq]; exact Or.inr (hsub ▸ hyTor))
          ⟨_, ⟨(_, toComplex (f.signedDistance (1 - ‖z_c‖)) 0),
            ⟨hsurf_sub (r.surface.sites.torus_mem_surface hp_s _ hpt_c), hwn_c, rfl⟩, rfl⟩, rfl⟩
    have hS_disj_Kho : ∀ o, Disjoint S.toThickened.thickening (Φ '' K_ho o) := by
      intro o; rw [Set.disjoint_left]; rintro y hyS ⟨z, hz, rfl⟩
      rcases hS_tube hyS with ⟨z', hz', hEq⟩
      have hz'W : z' ∈ W := by
        rcases hz' with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        exact (htube_sub ⟨hsurf_sub hs, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw])⟩).2
      have hsub : r.surface.chart '' (r.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base)) ⊆
          r.surface.chart '' (r.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_sep_ho o)) :=
        image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith [hρ_sho_lt o])))
      exact Set.disjoint_left.mp (hSep_ho o) hz
        ((hΦ_inj (hUbox_W (hUc_sub _ (hUc_int o (hKho_int o hz)))) hz'W hEq.symm) ▸ hsub hz')
    have hbody_eq : Φ '' fplusTowerBody (Tower.attach r h) =
        Φ '' r.support ∪ ⋃ o : r.Outlet, Φ '' fplusTowerBody (h o) := by
      change Φ '' (r.support ∪ ⋃ o, fplusTowerBody (h o)) = _
      rw [image_union, image_iUnion]
    have hstage_disj : Disjoint (G_cut.stage.rotNegPiDivTwo.subStage hβ200 hρs0 hρ32).toThickened.thickening
        (Φ '' fplusTowerBody (Tower.attach r h)) := by
      rw [hbody_eq]
      refine Disjoint.union_right (hr_supp_eq ▸ hScut_rot_disj_r) (disjoint_iUnion_right.mpr fun o => ?_)
      rw [Set.disjoint_left]; rintro y hyS ⟨zb, hzb, rfl⟩
      rcases hKho_split o zb hzb with hzK | ⟨zc, hlo, hhi, rfl⟩
      · exact Set.disjoint_left.mp (hS_disj_Kho o)
          (hScut_sub_S (G_cut.stage.rotNegPiDivTwo.subStage_thickening_subset hβ200 hρs0 hρ32 hyS)) ⟨zb, hzK, rfl⟩
      · have hg0 : (h o).attachingBoundary.chart (zc, 0) =
            r.surface.chart (r.surface.sites.outletChart o.1.1.1 o.1.2 1 (zc, 0)) := by
          rw [hδz_eq o zc (by linarith [min_le_left (δ_z o) (ρ_tube / 2)]) hhi, hOutChart_eq o]; rfl
        rw [hg0] at hyS
        exact hScut_rot_disj_ex o.1.1.1 o.1.1.2 o.1.2 zc (by linarith [min_le_right (δ_z o) (ρ_tube / 2)]) hhi hyS
    have hchild_disj_all : ∀ (j : Fin S.toThickened.genus),
        Disjoint ((G_x (Sum.inl j)).subGrope hβA hρs0 hρ32).1.carrier
          (Φ '' fplusTowerBody (Tower.attach r h)) ∧
        Disjoint ((G_x (Sum.inr j)).subGrope hβB hρs0 hρ32).1.carrier
          (Φ '' fplusTowerBody (Tower.attach r h)) := by
      intro j; rw [hbody_eq]
      have hsubA : ((G_x (Sum.inl j)).subGrope hβA hρs0 hρ32).1.carrier ⊆ (G_x (Sum.inl j)).carrier :=
        union_subset_union ((G_x (Sum.inl j)).subGrope hβA hρs0 hρ32).2.1
          ((G_x (Sum.inl j)).subGrope hβA hρs0 hρ32).2.2.1
      have hsubB : ((G_x (Sum.inr j)).subGrope hβB hρs0 hρ32).1.carrier ⊆ (G_x (Sum.inr j)).carrier :=
        union_subset_union ((G_x (Sum.inr j)).subGrope hβB hρs0 hρ32).2.1
          ((G_x (Sum.inr j)).subGrope hβB hρs0 hρ32).2.2.1
      refine ⟨Disjoint.union_right ((hGx_avoid_other _).1.mono_left hsubA)
          (disjoint_iUnion_right.mpr fun o' => ?_),
        Disjoint.union_right ((hGx_avoid_other _).1.mono_left hsubB)
          (disjoint_iUnion_right.mpr fun o' => ?_)⟩
      · by_cases he : outOf (Sum.inl j) = o'
        · rw [← he]; exact (hGx_avoid (Sum.inl j) hβA0 hβA hρs0 hρA).1
        · exact ((hGx_avoid_other _).2 o' he).mono_left hsubA
      · by_cases he : outOf (Sum.inr j) = o'
        · rw [← he]; exact (hGx_avoid (Sum.inr j) hβB0 hβB hρs0 hρB).1
        · exact ((hGx_avoid_other _).2 o' he).mono_left hsubB
    refine Disjoint.mono_left (p1bStep3A_shrinkOuterCollar_subGropeRot_carrier G hc0 hc hβ hρs0 hρ32)
      (Disjoint.union_left (Disjoint.union_left hstage_disj ?_) ?_)
    · exact disjoint_iUnion_left.mpr fun j => (hchild_disj_all j).1
    · exact disjoint_iUnion_left.mpr fun j => (hchild_disj_all j).2

end ExtCollarCoreAvoidStep

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3A_Kproj_disj_r3Dual
#print axioms Poincare4DModern.Core.p1bStep3A_polarCollar_homeo_props
#print axioms Poincare4DModern.Core.p1bStep3A_lift_oaiTower_step_extCollar_coreAvoid
