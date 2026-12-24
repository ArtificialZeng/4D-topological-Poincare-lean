import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_08C_CloseChildAPiece2_4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_09B_ChildAStraightenAndCoreInj4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25Seal_01_ConcreteSub25Assembly4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.5` `ChildA` — Module R2B_09C: Unconditional Concrete `ChildA` Closure (`k = 0`)
(`BKKPR15_16Stage4_SwarmP1AF3_R2B_09C_CloseChildAConcrete4D`)

Closes the concrete `Sub2.5` `ChildA` (longitude top-cap) chain unconditionally (`k = 0`) by uniting:
- `Sub32V2_05A2A_ChildAH2DAndCCurve4D` (`childA_rhoRad`, `childA_H2D`, `childA_cCurvePath`, `childA_sigmaProf`, `childA_A_par`),
- `R2B_09B_ChildAStraightenAndCoreInj4D` (`r2b_09b_straightEntryMap`, `r2b_09b_exists_straightened_entry`),
- `R2B_08C_CloseChildAPiece2_4D` (`r2b_08c_childA_piece2_uncond : R2BChildAPiece2_CapFromModelTaper`), and
- `Sub25Seal_01_ConcreteSub25Assembly4D` (`Sub25SealConcreteChildAFactory`, `sub25Seal_v3_of_concreteSpec`).

Structure:
1. **Section 1 — Inner 4D Taper Map `r2b_09c_Fin`, Lower-Block-Triangular `fderiv` Bijectivity & Global `C^∞` Cutoff Extension**:
   - Constructs `r2b_09c_Fin` on `{‖x‖ < 61/64}` gluing `childA_H2D` with `childA_cCurvePath + childA_sigmaProf • r2b_09b_fiberMap`,
   - Proves `ContDiffOn ℝ ∞`, bijective 4D `fderiv` everywhere on `{‖x‖ < 61/64, ‖y‖ ≤ 1}`,
     exact overlap identity `r2b_09c_Fin = childA_A_par ∘ r2b_09b_prodEntryMap` on `[27/32, 59/64]`,
     and exact `C_opp`-coordinate representation on the fiber-expansion annulus `[25/32, 29/32]`.
   - Proves `r2b_09c_exists_global_extension` extending any `ContDiffOn ℝ ∞` map on an open neighborhood
     of `StandardHandle` to a global `ContDiff ℝ ∞` map `Euc4 → Euc4` agreeing on an open neighborhood.
2. **Section 2 — Exact `C_opp ↔ M_opp` Bridge, `R2BChildAEntryBundle`, & `R2BSub25ChildAShellSpecV2`**:
   - Proves `r2b_09c_C_opp_extMap_eq_M_opp_A_par` identifying `M_opp.disc.extMap (childA_A_par ... q)`
     with `(G.C y_opp).disc.extMap q` on `{max (G.r_col y_opp) (3/4) ≤ ‖fst q‖ ≤ 1, ‖snd q‖ ≤ 1}`.
   - Proves `r2b_09c_exists_entry_bundle_threshold` showing `R2BChildAEntryBundle` is unconditionally
     inhabited by `r2b_09b_exists_straightened_entry` whenever `ε_s + 3 * ε_t0 < δ_entry` and `8 * ε_t1 < δ_τ`.
   - Defines `R2BSub25ChildAShellSpecV2 Body` extending `R2BSub25ChildAShellSpec Body` with the uniform
     `δ_t`-independent corridor ceiling `r_cor_hi`, vertical `τ`-slab width `δ_τ`, `R2BChildAEntryBundle`,
     and `c_bound` / Case-A sign room (eliminating the two small margin gaps in unmodified `R2B_09A`).
3. **Section 3 — Unconditional `ModelTaperData` Builder (`r2b_09c_childA_modelTaper_of_specV2`), Concrete `ChildA` `k = 0` Closure & `Sub25Seal_01` Integration**:
   - `r2b_09c_childA_modelTaper_of_specV2`: unconditionally constructs `R2BChildAModelTaperData Spec.toV1 x j δ_t δ_w`.
   - `r2b_09c_sub25_childA_concrete_uncond`: unconditionally constructs literal `Extra05ESub25ChildAData Body` (`k = 0`).
   - `r2b_09c_sub25Seal_concreteChildAFactory_v2 : Sub25SealConcreteChildAFactory r2bSub25ChildASpecV2Family`.
   - `r2b_09c_sub25Seal_v3_of_jointR2BV2`: plugs directly into literal untouched `V0Sub2_5_Stage2GropeResolution_V3`
     with ZERO remaining `ChildA` obligations!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Inner 4D Taper Map, Block-Triangular Bijectivity & Global `C^∞` Cutoff Extension -/

section InnerTaperAndExtension

private lemma r2b_09c_fst_euc2Prod (a b : Euc 2) :
    euc4FstCLM (euc2ProdToEuc4 (a, b)) = a := by
  change (euc4ToEuc2Prod (euc2ProdToEuc4 (a, b))).1 = a
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]

private lemma r2b_09c_snd_euc2Prod (a b : Euc 2) :
    euc4SndCLM (euc2ProdToEuc4 (a, b)) = b := by
  change (euc4ToEuc2Prod (euc2ProdToEuc4 (a, b))).2 = b
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]

private lemma r2b_09c_euc2Prod_fst_snd (u : Euc4) :
    euc2ProdToEuc4 (euc4FstCLM u, euc4SndCLM u) = u :=
  euc2ProdToEuc4_euc4ToEuc2Prod u

private lemma r2b_09c_norm_le_fst_add_snd (z : Euc4) :
    ‖z‖ ≤ ‖euc4FstCLM z‖ + ‖euc4SndCLM z‖ := by
  have hsq : ‖z‖ ^ 2 = ‖euc4FstCLM z‖ ^ 2 + ‖euc4SndCLM z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      euc4ToEuc2Prod, mkEuc2, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    ring
  nlinarith [norm_nonneg z, norm_nonneg (euc4FstCLM z), norm_nonneg (euc4SndCLM z)]

private lemma r2b_09c_contDiffAt_norm_euc2 {x : Euc 2} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (fun u : Euc 2 => ‖u‖) x := by
  have hEq : (fun u : Euc 2 => ‖u‖) = fun u => Real.sqrt (‖u‖ ^ 2) :=
    funext fun u => (Real.sqrt_sq (norm_nonneg u)).symm
  rw [hEq]
  exact (Real.contDiffAt_sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))).comp x
    s2b_contDiff_norm_sq_euc2'.contDiffAt

/-- Any `ContDiff ℝ ∞` function `f : ℝ → E` that is constant on `(-∞, r₀]` with `r₀ > 0`
yields a globally `ContDiff ℝ ∞` radial function `z ↦ f ‖euc4FstCLM z‖` on all of `Euc4`. -/
private lemma r2b_09c_contDiff_radial_of_const_near_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {r₀ : ℝ} {c : E}
    (hf : ContDiff ℝ ∞ f) (hr₀ : 0 < r₀) (hconst : ∀ r : ℝ, r ≤ r₀ → f r = c) :
    ContDiff ℝ ∞ (fun z : Euc4 => f ‖euc4FstCLM z‖) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hlt : ‖euc4FstCLM z‖ < r₀
  · have hopen : IsOpen {z' : Euc4 | ‖euc4FstCLM z'‖ < r₀} :=
      isOpen_lt euc4FstCLM.continuous.norm continuous_const
    have hev : (fun z' : Euc4 => f ‖euc4FstCLM z'‖) =ᶠ[𝓝 z] fun _ => c := by
      filter_upwards [hopen.mem_nhds hlt] with z' hz'
      exact hconst _ hz'.le
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · push Not at hlt
    have hx_ne : euc4FstCLM z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    exact hf.contDiffAt.comp z ((r2b_09c_contDiffAt_norm_euc2 hx_ne).comp z euc4FstCLM.contDiff.contDiffAt)

/-- Inner 4D taper map `r2b_09c_Fin` defined on `{‖euc4FstCLM z‖ < 61/64}`:
- First 2D coordinate: `childA_H2D r_near c_Lam φ (euc4FstCLM z)`
- Second 2D coordinate: `childA_cCurvePath isB v0_s v1_s c₀ δ_t ‖x‖ + childA_sigmaProf σ_tiny 1 ‖x‖ • r2b_09b_fiberMap sgn_y sgn ρ_y ε_t1 y`. -/
def r2b_09c_Fin (isB sgn_y sgn : Bool)
    (r_near c_Lam φ v0_s v1_s c₀ δ_t σ_tiny ρ_y ε_t1 : ℝ) (z : Euc4) : Euc4 :=
  euc2ProdToEuc4
    (childA_H2D r_near c_Lam φ (euc4FstCLM z),
     childA_cCurvePath isB v0_s v1_s c₀ δ_t ‖euc4FstCLM z‖ +
       childA_sigmaProf σ_tiny 1 ‖euc4FstCLM z‖ •
         r2b_09b_fiberMap sgn_y sgn ρ_y ε_t1 (euc4SndCLM z))

lemma contDiffOn_r2b_09c_Fin (isB sgn_y sgn : Bool)
    {r_near c_Lam : ℝ} (hc0 : 0 < c_Lam) (hc_le : c_Lam ≤ 1 / 2)
    (φ v0_s v1_s c₀ δ_t σ_tiny ρ_y ε_t1 : ℝ) :
    ContDiffOn ℝ ∞ (r2b_09c_Fin isB sgn_y sgn r_near c_Lam φ v0_s v1_s c₀ δ_t σ_tiny ρ_y ε_t1)
      {z : Euc4 | ‖euc4FstCLM z‖ < 61 / 64} := by
  have hH : ContDiffOn ℝ ∞ (fun z : Euc4 => childA_H2D r_near c_Lam φ (euc4FstCLM z))
      {z : Euc4 | ‖euc4FstCLM z‖ < 61 / 64} :=
    (contDiffOn_childA_H2D hc0 hc_le).comp euc4FstCLM.contDiff.contDiffOn fun _ hz => hz
  have hC : ContDiff ℝ ∞ (fun z : Euc4 => childA_cCurvePath isB v0_s v1_s c₀ δ_t ‖euc4FstCLM z‖) :=
    r2b_09c_contDiff_radial_of_const_near_zero (contDiff_childA_cCurvePath isB v0_s v1_s c₀ δ_t)
      (by norm_num : (0 : ℝ) < 19 / 32) fun _ hr => childA_cCurvePath_eq_cent isB v0_s v1_s c₀ δ_t hr
  have hS : ContDiff ℝ ∞ (fun z : Euc4 => childA_sigmaProf σ_tiny 1 ‖euc4FstCLM z‖) :=
    r2b_09c_contDiff_radial_of_const_near_zero (contDiff_childA_sigmaProf σ_tiny 1)
      (by norm_num : (0 : ℝ) < 25 / 32) fun _ hr => childA_sigmaProf_eq_tiny hr
  have hFib : ContDiff ℝ ∞ (fun z : Euc4 => r2b_09b_fiberMap sgn_y sgn ρ_y ε_t1 (euc4SndCLM z)) :=
    (contDiff_r2b_09b_fiberMap sgn_y sgn ρ_y ε_t1).comp euc4SndCLM.contDiff
  exact contDiff_euc2ProdToEuc4.comp_contDiffOn (hH.prodMk (hC.add (hS.smul hFib)).contDiffOn)

/-- Lower-block-triangular 4D `fderiv` bijectivity of `r2b_09c_Fin` on `{‖x‖ < 61/64, ‖y‖ ≤ 1}`! -/
lemma r2b_09c_Fin_bijective_fderiv (isB sgn_y sgn : Bool)
    {r_near c_Lam φ v0_s v1_s c₀ δ_t σ_tiny ρ_y ε_t1 : ℝ}
    (hrn0 : 3 / 4 ≤ r_near) (hrn1 : r_near < 1)
    (hc0 : 0 < c_Lam) (hc_le : c_Lam ≤ 1 - r_near)
    (hσ0 : 0 < σ_tiny) (hσ1 : σ_tiny ≤ 1)
    (hρ : ρ_y ≠ 0) (hε1 : 0 < ε_t1)
    {z : Euc4} (hx : ‖euc4FstCLM z‖ < 61 / 64) (hy : ‖euc4SndCLM z‖ ≤ 1) :
    Function.Bijective
      (fderiv ℝ (r2b_09c_Fin isB sgn_y sgn r_near c_Lam φ v0_s v1_s c₀ δ_t σ_tiny ρ_y ε_t1) z) := by
  have hc_half : c_Lam ≤ 1 / 2 := by linarith
  set F := r2b_09c_Fin isB sgn_y sgn r_near c_Lam φ v0_s v1_s c₀ δ_t σ_tiny ρ_y ε_t1
  have hU_open : IsOpen {z' : Euc4 | ‖euc4FstCLM z'‖ < 61 / 64} :=
    isOpen_lt euc4FstCLM.continuous.norm continuous_const
  have hF_diff : DifferentiableAt ℝ F z :=
    ((contDiffOn_r2b_09c_Fin isB sgn_y sgn hc0 hc_half φ v0_s v1_s c₀ δ_t σ_tiny ρ_y ε_t1).contDiffAt
      (hU_open.mem_nhds hx)).differentiableAt (by simp)
  have hH_diff : DifferentiableAt ℝ (childA_H2D r_near c_Lam φ) (euc4FstCLM z) :=
    ((contDiffOn_childA_H2D hc0 hc_half).contDiffAt
      ((isOpen_lt continuous_norm continuous_const).mem_nhds hx)).differentiableAt (by simp)
  have hFib_diff : DifferentiableAt ℝ (r2b_09b_fiberMap sgn_y sgn ρ_y ε_t1) (euc4SndCLM z) :=
    (contDiff_r2b_09b_fiberMap sgn_y sgn ρ_y ε_t1).differentiable (by simp) _
  have hinj : Function.Injective (fderiv ℝ F z) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    -- Step 1: First 2D block gives `euc4FstCLM v = 0`.
    have hfst_comp : euc4FstCLM ∘ F = childA_H2D r_near c_Lam φ ∘ euc4FstCLM := by
      funext z'; exact r2b_09c_fst_euc2Prod _ _
    have h1 := euc4FstCLM.hasFDerivAt.comp z hF_diff.hasFDerivAt
    rw [hfst_comp] at h1
    have h2 := hH_diff.hasFDerivAt.comp z euc4FstCLM.hasFDerivAt
    have hL1 := congrArg (fun L : Euc4 →L[ℝ] Euc 2 => L v) (h1.unique h2)
    simp only [ContinuousLinearMap.comp_apply, hv, map_zero] at hL1
    have hvf0 : euc4FstCLM v = 0 :=
      (childA_H2D_bijective_fderiv hrn0 hrn1 hc0 hc_le hx).1 (hL1.symm.trans (map_zero _).symm)
    -- Step 2: Restrict `F` to the vertical `y`-fiber `γ_y y = (euc4FstCLM z, y)` to get `euc4SndCLM v = 0`.
    let γ_y : Euc 2 → Euc4 := fun y => euc2ProdToEuc4 (euc4FstCLM z, y)
    let j_y : Euc 2 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp (ContinuousLinearMap.inr ℝ (Euc 2) (Euc 2))
    have hγ0 : γ_y (euc4SndCLM z) = z := r2b_09c_euc2Prod_fst_snd z
    have hγ_fd : HasFDerivAt γ_y j_y (euc4SndCLM z) :=
      euc2ProdToEuc4CLM.hasFDerivAt.comp (euc4SndCLM z)
        ((hasFDerivAt_const (euc4FstCLM z) (euc4SndCLM z)).prodMk (hasFDerivAt_id (euc4SndCLM z)))
    have hslice_eq : (euc4SndCLM ∘ F) ∘ γ_y = fun y =>
        childA_cCurvePath isB v0_s v1_s c₀ δ_t ‖euc4FstCLM z‖ +
          childA_sigmaProf σ_tiny 1 ‖euc4FstCLM z‖ • r2b_09b_fiberMap sgn_y sgn ρ_y ε_t1 y := by
      funext y
      change euc4SndCLM (F (euc2ProdToEuc4 (euc4FstCLM z, y))) = _
      unfold F r2b_09c_Fin
      rw [r2b_09c_snd_euc2Prod, r2b_09c_fst_euc2Prod, r2b_09c_snd_euc2Prod]
    have hA := (euc4SndCLM.hasFDerivAt.comp (γ_y (euc4SndCLM z)) (by rw [hγ0]; exact hF_diff.hasFDerivAt)).comp
      (euc4SndCLM z) hγ_fd
    rw [hslice_eq] at hA
    have hB : HasFDerivAt (fun y =>
        childA_cCurvePath isB v0_s v1_s c₀ δ_t ‖euc4FstCLM z‖ +
          childA_sigmaProf σ_tiny 1 ‖euc4FstCLM z‖ • r2b_09b_fiberMap sgn_y sgn ρ_y ε_t1 y)
        (childA_sigmaProf σ_tiny 1 ‖euc4FstCLM z‖ • fderiv ℝ (r2b_09b_fiberMap sgn_y sgn ρ_y ε_t1) (euc4SndCLM z))
        (euc4SndCLM z) := by
      have h := (hasFDerivAt_const (childA_cCurvePath isB v0_s v1_s c₀ δ_t ‖euc4FstCLM z‖) (euc4SndCLM z)).add
        (hFib_diff.hasFDerivAt.const_smul (childA_sigmaProf σ_tiny 1 ‖euc4FstCLM z‖))
      rwa [zero_add] at h
    have hv_eq : j_y (euc4SndCLM v) = v := by
      change euc2ProdToEuc4 (0, euc4SndCLM v) = v
      rw [← hvf0, r2b_09c_euc2Prod_fst_snd]
    have hL2 := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L (euc4SndCLM v)) (hA.unique hB)
    simp only [ContinuousLinearMap.comp_apply, smul_apply, hv_eq, hv, map_zero] at hL2
    have hσ_pos : 0 < childA_sigmaProf σ_tiny 1 ‖euc4FstCLM z‖ :=
      lt_of_lt_of_le hσ0 (childA_sigmaProf_bounds hσ0 hσ1 _).1
    have hfib0 : fderiv ℝ (r2b_09b_fiberMap sgn_y sgn ρ_y ε_t1) (euc4SndCLM z) (euc4SndCLM v) = 0 :=
      (smul_eq_zero.mp hL2.symm).resolve_left hσ_pos.ne'
    have hvs0 : euc4SndCLM v = 0 :=
      (r2b_09b_fiberMap_bijective_fderiv hρ hε1 hy).1 (hfib0.trans (map_zero _).symm)
    rw [← r2b_09c_euc2Prod_fst_snd v, hvf0, hvs0]
    ext i; fin_cases i <;> simp [euc2ProdToEuc4]
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- Exact overlap identity on `[27/32, 59/64]`: `r2b_09c_Fin = childA_A_par ∘ r2b_09b_prodEntryMap`! -/
lemma r2b_09c_Fin_eq_A_par_prodEntryMap (isB sgn_y sgn : Bool)
    {r_near c_Lam : ℝ} (hc0 : 0 < c_Lam) (hc_le : c_Lam ≤ 1 / 2)
    (φ o_y ρ_y τ s c₀ δ_t σ_tiny ε_t1 : ℝ) {z : Euc4}
    (hr0 : 27 / 32 ≤ ‖euc4FstCLM z‖) (hr1 : ‖euc4FstCLM z‖ ≤ 59 / 64) :
    r2b_09c_Fin isB sgn_y sgn r_near c_Lam φ
        (ρ_y * (8 * τ)) (o_y + (if sgn_y then -ρ_y else ρ_y) * (8 * s))
        c₀ δ_t σ_tiny ρ_y ε_t1 z =
      childA_A_par sgn_y o_y ρ_y (r2b_09b_prodEntryMap τ φ s ε_t1 sgn c_Lam z) := by
  unfold r2b_09c_Fin
  rw [childA_H2D_eq_puncDiffeo_on_collar hc0 hc_le hr0 hr1,
    childA_cCurvePath_eq_start isB _ _ c₀ δ_t (by linarith),
    childA_sigmaProf_eq_hi hr0, one_smul]
  rw [← r2b_09b_A_par_snd_wIn sgn_y sgn o_y ρ_y τ s ε_t1
    (childA_lam c_Lam ‖euc4FstCLM z‖ • rotAngle2D φ (-(‖euc4FstCLM z‖⁻¹ • euc4FstCLM z))) (euc4SndCLM z)]
  unfold childA_A_par r2b_09b_prodEntryMap
  simp only [r2b_09c_fst_euc2Prod, r2b_09c_snd_euc2Prod]

/-- Exact `C_opp`-coordinate representation of `r2b_09c_Fin` on the fiber-expansion annulus `[25/32, 29/32]`. -/
lemma r2b_09c_Fin_eq_A_par_shrink (isB sgn_y sgn : Bool)
    (r_near c_Lam φ o_y ρ_y τ s c₀ δ_t σ_tiny ε_t1 : ℝ) {z : Euc4}
    (hr0 : 25 / 32 ≤ ‖euc4FstCLM z‖) :
    r2b_09c_Fin isB sgn_y sgn r_near c_Lam φ
        (ρ_y * (8 * τ)) (o_y + (if sgn_y then -ρ_y else ρ_y) * (8 * s))
        c₀ δ_t σ_tiny ρ_y ε_t1 z =
      childA_A_par sgn_y o_y ρ_y
        (euc2ProdToEuc4
          (swarmPuncDiskDiffeo2D.toEquiv.symm (childA_H2D r_near c_Lam φ (euc4FstCLM z)),
           WithLp.toLp 2 ![8 * τ, 8 * s] +
             childA_sigmaProf σ_tiny 1 ‖euc4FstCLM z‖ • r2b_09b_wInOff ε_t1 sgn (euc4SndCLM z))) := by
  unfold r2b_09c_Fin childA_A_par
  rw [childA_cCurvePath_eq_start isB _ _ c₀ δ_t hr0, r2b_09c_fst_euc2Prod, r2b_09c_snd_euc2Prod,
    swarmPuncDiskDiffeo2D.toEquiv.apply_symm_apply]
  congr 1; congr 1
  unfold r2b_09b_fiberMap
  cases sgn_y <;> ext i <;> fin_cases i <;> simp <;> ring

/-- Global `C^∞` cutoff extension: any `ContDiffOn ℝ ∞` map `F_local` on an open neighborhood
`U_full` of `K_H = {‖x‖ ≤ 1, ‖y‖ ≤ 1}` extends to a global `ContDiff ℝ ∞` map `F_cap : Euc4 → Euc4`
agreeing with `F_local` on an open neighborhood of `K_H`. -/
lemma r2b_09c_exists_global_extension
    {F_local : Euc4 → Euc4} {U_full : Set Euc4}
    (hU_open : IsOpen U_full)
    (hKH_sub : {z : Euc4 | ‖euc4FstCLM z‖ ≤ 1 ∧ ‖euc4SndCLM z‖ ≤ 1} ⊆ U_full)
    (hF_cd : ContDiffOn ℝ ∞ F_local U_full) :
    ∃ (F_cap : Euc4 → Euc4) (U_eq : Set Euc4),
      ContDiff ℝ ∞ F_cap ∧ IsOpen U_eq ∧
      {z : Euc4 | ‖euc4FstCLM z‖ ≤ 1 ∧ ‖euc4SndCLM z‖ ≤ 1} ⊆ U_eq ∧
      ∀ z ∈ U_eq, F_cap z = F_local z := by
  let K_H : Set Euc4 := {z : Euc4 | ‖euc4FstCLM z‖ ≤ 1 ∧ ‖euc4SndCLM z‖ ≤ 1}
  have hKH_eq : K_H = euc2ProdToEuc4 '' (Metric.closedBall (0 : Euc 2) 1 ×ˢ Metric.closedBall (0 : Euc 2) 1) := by
    ext z; constructor
    · intro hz
      refine ⟨(euc4FstCLM z, euc4SndCLM z),
        ⟨mem_closedBall_zero_iff.mpr hz.1, mem_closedBall_zero_iff.mpr hz.2⟩, r2b_09c_euc2Prod_fst_snd z⟩
    · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
      exact ⟨by rw [r2b_09c_fst_euc2Prod]; exact mem_closedBall_zero_iff.mp ha,
        by rw [r2b_09c_snd_euc2Prod]; exact mem_closedBall_zero_iff.mp hb⟩
  have hKH_cpt : IsCompact K_H := by
    rw [hKH_eq]
    exact ((isCompact_closedBall (0 : Euc 2) 1).prod (isCompact_closedBall (0 : Euc 2) 1)).image
      contDiff_euc2ProdToEuc4.continuous
  obtain ⟨δ_raw, hδraw0, hδraw_sub⟩ := hKH_cpt.exists_thickening_subset_open hU_open hKH_sub
  set δ : ℝ := min δ_raw (1 / 4)
  have hδ0 : 0 < δ := lt_min hδraw0 (by norm_num)
  set R_lo : ℝ := 1 + δ / 8
  set R_hi : ℝ := 1 + δ / 4
  have hR_lt : R_lo < R_hi := by dsimp only [R_lo, R_hi]; linarith
  have hR_sq_pos : 0 < R_hi ^ 2 - R_lo ^ 2 := by dsimp only [R_lo, R_hi]; nlinarith
  let χ₂ : Euc 2 → ℝ := fun u =>
    Real.smoothTransition ((R_hi ^ 2 - ‖u‖ ^ 2) / (R_hi ^ 2 - R_lo ^ 2))
  have hχ2_cd : ContDiff ℝ ∞ χ₂ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub s2b_contDiff_norm_sq_euc2').div_const _)
  let χ₄ : Euc4 → ℝ := fun z => χ₂ (euc4FstCLM z) * χ₂ (euc4SndCLM z)
  have hχ4_cd : ContDiff ℝ ∞ χ₄ :=
    (hχ2_cd.comp euc4FstCLM.contDiff).mul (hχ2_cd.comp euc4SndCLM.contDiff)
  let F_cap : Euc4 → Euc4 := fun z => if z ∈ U_full then χ₄ z • F_local z else 0
  let U_eq : Set Euc4 := {z : Euc4 | ‖euc4FstCLM z‖ < R_lo ∧ ‖euc4SndCLM z‖ < R_lo}
  have hUeq_open : IsOpen U_eq :=
    (isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
      (isOpen_lt euc4SndCLM.continuous.norm continuous_const)
  have hBox_sub : {z : Euc4 | ‖euc4FstCLM z‖ ≤ R_hi ∧ ‖euc4SndCLM z‖ ≤ R_hi} ⊆ U_full := by
    intro z hz
    apply hδraw_sub
    rw [Metric.mem_thickening_iff]
    let proj : Euc 2 → Euc 2 := fun u => if ‖u‖ ≤ 1 then u else ‖u‖⁻¹ • u
    have hproj : ∀ u : Euc 2, ‖u‖ ≤ R_hi → ‖proj u‖ ≤ 1 ∧ ‖u - proj u‖ ≤ δ / 4 := by
      intro u hu
      dsimp only [proj]
      by_cases h1 : ‖u‖ ≤ 1
      · simp only [h1, ↓reduceIte, sub_self, norm_zero, true_and]; linarith
      · simp only [h1, ↓reduceIte]
        have hup : 0 < ‖u‖ := by linarith
        have hn : ‖‖u‖⁻¹ • u‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hup, inv_mul_cancel₀ hup.ne']
        have hsub : u - ‖u‖⁻¹ • u = (1 - ‖u‖⁻¹) • u := by rw [sub_smul, one_smul]
        have hdn : ‖u - ‖u‖⁻¹ • u‖ = ‖u‖ - 1 := by
          rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by
            have : ‖u‖⁻¹ ≤ 1 := (inv_le_one₀ hup).mpr (le_of_not_ge h1); linarith)]
          field_simp [hup.ne']
        exact ⟨hn.le, by rw [hdn]; dsimp only [R_hi] at hu; linarith⟩
    have hp1 := hproj (euc4FstCLM z) hz.1
    have hp2 := hproj (euc4SndCLM z) hz.2
    refine ⟨euc2ProdToEuc4 (proj (euc4FstCLM z), proj (euc4SndCLM z)),
      ⟨by rw [r2b_09c_fst_euc2Prod]; exact hp1.1, by rw [r2b_09c_snd_euc2Prod]; exact hp2.1⟩, ?_⟩
    rw [dist_eq_norm]
    have hle := r2b_09c_norm_le_fst_add_snd (z - euc2ProdToEuc4 (proj (euc4FstCLM z), proj (euc4SndCLM z)))
    rw [map_sub, map_sub, r2b_09c_fst_euc2Prod, r2b_09c_snd_euc2Prod] at hle
    have hδ_le : δ ≤ δ_raw := min_le_left _ _
    linarith
  have hKH_Ueq : K_H ⊆ U_eq := fun z hz => ⟨by dsimp only [R_lo]; linarith [hz.1], by dsimp only [R_lo]; linarith [hz.2]⟩
  have hχ2_one : ∀ u : Euc 2, ‖u‖ ≤ R_lo → χ₂ u = 1 := fun u hu => by
    apply Real.smoothTransition.one_of_one_le
    rw [le_div_iff₀ hR_sq_pos, one_mul]
    have h1 : ‖u‖ ^ 2 ≤ R_lo ^ 2 := by nlinarith [norm_nonneg u, (by dsimp only [R_lo]; linarith : 0 ≤ R_lo)]
    linarith
  have hχ2_zero : ∀ u : Euc 2, R_hi ≤ ‖u‖ → χ₂ u = 0 := fun u hu => by
    apply Real.smoothTransition.zero_of_nonpos
    rw [div_nonpos_iff]; right
    have h1 : R_hi ^ 2 ≤ ‖u‖ ^ 2 := by nlinarith [norm_nonneg u, (by dsimp only [R_hi]; linarith : 0 ≤ R_hi)]
    exact ⟨by linarith, hR_sq_pos.le⟩
  refine ⟨F_cap, U_eq, ?_, hUeq_open, hKH_Ueq, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hzU : z ∈ U_full
    · have hev : F_cap =ᶠ[𝓝 z] fun z' => χ₄ z' • F_local z' := by
        filter_upwards [hU_open.mem_nhds hzU] with z' hz'
        dsimp only [F_cap]; simp only [hz', ↓reduceIte]
      exact (hχ4_cd.contDiffAt.smul (hF_cd.contDiffAt (hU_open.mem_nhds hzU))).congr_of_eventuallyEq hev
    · have hnotBox : R_hi < ‖euc4FstCLM z‖ ∨ R_hi < ‖euc4SndCLM z‖ := by
        by_contra h
        push Not at h
        exact hzU (hBox_sub h)
      have hopen : IsOpen {z' : Euc4 | R_hi < ‖euc4FstCLM z'‖ ∨ R_hi < ‖euc4SndCLM z'‖} :=
        (isOpen_lt continuous_const euc4FstCLM.continuous.norm).union
          (isOpen_lt continuous_const euc4SndCLM.continuous.norm)
      have hev : F_cap =ᶠ[𝓝 z] fun _ => (0 : Euc4) := by
        filter_upwards [hopen.mem_nhds hnotBox] with z' hz'
        have hχ0 : χ₄ z' = 0 := by
          dsimp only [χ₄]
          rcases hz' with h1 | h2
          · rw [hχ2_zero _ h1.le, zero_mul]
          · rw [hχ2_zero _ h2.le, mul_zero]
        dsimp only [F_cap]
        split_ifs <;> simp [hχ0]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  · intro z hz
    have hzU : z ∈ U_full := hBox_sub ⟨by linarith [hz.1], by linarith [hz.2]⟩
    dsimp only [F_cap, χ₄]
    simp only [hzU, ↓reduceIte, hχ2_one _ hz.1.le, hχ2_one _ hz.2.le, mul_one, one_smul]

end InnerTaperAndExtension

/-! ## Section 2: `C_opp ↔ M_opp` Bridge, `R2BChildAEntryBundle`, & `R2BSub25ChildAShellSpecV2` -/

section ChildASpecV2

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Exact `C_opp ↔ M_opp` outer-collar coordinate bridge:
on `{max (G.r_col y_opp) (3/4) ≤ ‖fst q‖ ≤ 1, ‖snd q‖ ≤ 1}`,
`(r2bChildAMOppCap sep l_y isB).disc.extMap (childA_A_par sgn_y o_y ρ_y q) = (G.C y_opp).disc.extMap q`! -/
lemma r2b_09c_C_opp_extMap_eq_M_opp_A_par
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep))
    (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    {q : Euc4}
    (hq_lo : max (G.r_col (s2bOppBranch y)) (3 / 4 : ℝ) ≤ ‖euc4FstCLM q‖)
    (hq_hi : ‖euc4FstCLM q‖ ≤ 1) (hq_w : ‖euc4SndCLM q‖ ≤ 1) :
    let t_y := s2bParBranchTorusIdx y
    let l_y := r2bChildATargetLabel sep y
    let isB := y.2.1.isRight
    let α_y := S1.parTorusAlpha t_y.1 t_y.2.1 t_y.2.2
    let ρ_y := S1.parTorusRho t_y.1 t_y.2.1 t_y.2.2
    let sgn_y := S1.parTorusSgn t_y.1 t_y.2.1 t_y.2.2
    let o_y : ℝ := if isB then 8 * α_y else -(8 * α_y)
    (r2bChildAMOppCap sep l_y isB).disc.extMap (childA_A_par sgn_y o_y ρ_y q) =
      (G.C (s2bOppBranch y)).disc.extMap q := by
  dsimp only
  let p : StandardHandle :=
    (⟨euc4FstCLM q, mem_closedBall_zero_iff.mpr hq_hi⟩,
     ⟨euc4SndCLM q, mem_closedBall_zero_iff.mpr hq_w⟩)
  have hp_eq : handleToEuc4 p = q := r2b_09c_euc2Prod_fst_snd q
  have hp_rcol : G.r_col (s2bOppBranch y) ≤ ‖(p.1 : Euc 2)‖ := (le_max_left _ _).trans hq_lo
  have hp_half : (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ := by
    have : (3 / 4 : ℝ) ≤ ‖(p.1 : Euc 2)‖ := (le_max_right _ _).trans hq_lo
    linarith
  have hpar_apply : ∀ {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
      (C : SmoothCap4D b) (sgnV1 : Bool) {offset ρ : ℝ}
      (hoff : |offset| ≤ 1 / 2) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32),
      (C.swarmParSubCap sgnV1 hoff hρ0 hρ).disc.framing p =
        C.disc.extMap (childA_A_par sgnV1 offset ρ q) := by
    intro K_obs b C sgnV1 offset ρ hoff hρ0 hρ
    rw [← (C.swarmParSubCap sgnV1 hoff hρ0 hρ).disc.extMap_eq p, hp_eq]
    rfl
  rcases y with ⟨k, ⟨j | j, hpar⟩⟩
  · -- Case A (`y` is `.inl j`, `isB = false`, `s2bOppBranch y` is `.inr j`, `M_opp = sep.M_B1 l_y`)
    simp only [s2bOppBranch, s2bParBranchTorusIdx, r2bChildATargetLabel, r2bChildAMOppCap, Sum.isRight,
      Sum.elim_inl, Bool.false_eq_true, ↓reduceIte]
    have hcol := r2b_C_opp_collar_eq_Mcap_parSubCap sep G ⟨k, ⟨.inr j, hpar⟩⟩ p hp_rcol hp_half
    simp only [Sum.isRight, Sum.elim_inr, ↓reduceIte] at hcol
    rw [← hp_eq, (G.C ⟨k, ⟨.inr j, hpar⟩⟩).disc.extMap_eq p, hcol]
    exact (hpar_apply (sep.M_B1 _) _ _ _ _).symm
  · -- Case B (`y` is `.inr j`, `isB = true`, `s2bOppBranch y` is `.inl j`, `M_opp = sep.M_A1 l_y`)
    simp only [s2bOppBranch, s2bParBranchTorusIdx, r2bChildATargetLabel, r2bChildAMOppCap, Sum.isRight,
      Sum.elim_inr, ↓reduceIte]
    have hcol := r2b_C_opp_collar_eq_Mcap_parSubCap sep G ⟨k, ⟨.inl j, hpar⟩⟩ p hp_rcol hp_half
    simp only [Sum.isRight, Sum.elim_inl, Bool.false_eq_true, ↓reduceIte] at hcol
    rw [← hp_eq, (G.C ⟨k, ⟨.inl j, hpar⟩⟩).disc.extMap_eq p, hcol]
    exact (hpar_apply (sep.M_A1 _) _ _ _ _).symm

/-- Packaged straightened-entry certificate on a single puncture `(x, j)` at collar scale `c_Lam`
and vertical `τ`-slab proximity `η_ext`, unconditionally inhabited by `r2b_09b_exists_straightened_entry`
whenever `ε_s + 3 * ε_t0 < δ_entry`! -/
structure R2BChildAEntryBundle
    {G : Euc4 → M} {V_inj : Set Euc4} {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C_opp : SmoothCap4D b} {isB : Bool}
    (tr : S2BCollarTransition G V_inj C_opp (!isB))
    (τ φ s ε_s ε_t0 ε_t1 : ℝ) (sgn : Bool) (r_lo r_cor_hi η_ext : ℝ) where
  c_Lam : ℝ
  hc_pos : 0 < c_Lam
  hc_le_half : c_Lam ≤ 1 / 2
  hc_le_gap : c_Lam ≤ r_cor_hi - r_lo
  U_Q : Set Euc4
  hUQ_open : IsOpen U_Q
  hKent_UQ : {z : Euc4 | 29 / 32 ≤ ‖euc4FstCLM z‖ ∧ ‖euc4FstCLM z‖ ≤ 1 ∧ ‖euc4SndCLM z‖ ≤ 1} ⊆ U_Q
  hQ_cd : ContDiffOn ℝ ∞ (r2b_09b_straightEntryMap tr τ φ s ε_s ε_t0 ε_t1 sgn c_Lam) U_Q
  hQ_bdy : ∀ p : attachingRegion,
    C_opp.disc.extMap (r2b_09b_straightEntryMap tr τ φ s ε_s ε_t0 ε_t1 sgn c_Lam (handleToEuc4 p.1)) =
      G (s2bShellPinched isB τ φ s ε_s ε_t0 ε_t1 sgn (torusBasisAMap p))
  hQ_prod : ∀ z : Euc4, 29 / 32 ≤ ‖euc4FstCLM z‖ → ‖euc4FstCLM z‖ ≤ 117 / 128 → ‖euc4SndCLM z‖ ≤ 1 →
    r2b_09b_straightEntryMap tr τ φ s ε_s ε_t0 ε_t1 sgn c_Lam z =
      r2b_09b_prodEntryMap τ φ s ε_t1 sgn c_Lam z
  hQ_bij : ∀ z : Euc4, 29 / 32 ≤ ‖euc4FstCLM z‖ → ‖euc4FstCLM z‖ ≤ 1 → ‖euc4SndCLM z‖ ≤ 1 →
    Function.Bijective (fderiv ℝ (r2b_09b_straightEntryMap tr τ φ s ε_s ε_t0 ε_t1 sgn c_Lam) z)
  hQ_bounds : ∀ z : Euc4, 29 / 32 ≤ ‖euc4FstCLM z‖ → ‖euc4FstCLM z‖ ≤ 1 → ‖euc4SndCLM z‖ ≤ 1 →
    let Q := r2b_09b_straightEntryMap tr τ φ s ε_s ε_t0 ε_t1 sgn c_Lam
    r_lo < ‖euc4FstCLM (Q z)‖ ∧ ‖euc4FstCLM (Q z)‖ < 1 ∧ ‖euc4SndCLM (Q z)‖ < 15 / 16 ∧
    ‖Q z - r2b_09b_prodEntryMap τ φ s ε_t1 sgn c_Lam z‖ < η_ext ∧
    (‖euc4FstCLM z‖ < 1 →
      (59 / 64 ≤ ‖euc4FstCLM z‖ →
        Q z ∈ tr.W_col ∧
        tr.H (Q z) ∉ s2bShellPinched isB τ φ s ε_s ε_t0 ε_t1 sgn '' swarmFullThickTorus4D) ∧
      (‖euc4FstCLM z‖ ≤ 59 / 64 →
        ‖euc4FstCLM (Q z)‖ ≤ 1 - c_Lam / 64))
  hQ_core_inj :
    Set.InjOn (fun u : Euc 2 => r2b_09b_straightEntryMap tr τ φ s ε_s ε_t0 ε_t1 sgn c_Lam (euc2ProdToEuc4 (u, 0)))
      {u : Euc 2 | 29 / 32 ≤ ‖u‖ ∧ ‖u‖ ≤ 1}
  hQ_core_gt : ∀ u : Euc 2, 29 / 32 < ‖u‖ → ‖u‖ ≤ 1 →
    childA_lam c_Lam (29 / 32) <
      ‖euc4FstCLM (r2b_09b_straightEntryMap tr τ φ s ε_s ε_t0 ε_t1 sgn c_Lam (euc2ProdToEuc4 (u, 0)))‖

omit [SecondCountableTopology M] in
/-- Unconditional inhabitation theorem for `R2BChildAEntryBundle` directly from `R2B_09B`:
for ANY collar transition `tr`, `r_lo ∈ [3/4, 1)`, `r_cor_hi ∈ (r_lo, 1)`, and `η_ext > 0`,
there exists `δ_entry > 0` such that EVERY tight `S2BShellParams` with `ε_s + 3 * ε_t0 < δ_entry`
produces an explicit `R2BChildAEntryBundle`! -/
theorem r2b_09c_exists_entry_bundle_threshold
    {G : Euc4 → M} {V_inj : Set Euc4} {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C_opp : SmoothCap4D b} {isB : Bool}
    (tr : S2BCollarTransition G V_inj C_opp (!isB))
    {r_lo r_cor_hi η_ext : ℝ}
    (hrlo0 : 3 / 4 ≤ r_lo) (hrcor : r_lo < r_cor_hi) (hrcor1 : r_cor_hi < 1) (hη0 : 0 < η_ext) :
    ∃ δ_entry : ℝ, 0 < δ_entry ∧
      ∀ {τ φ s ε_s ε_t0 ε_t1 : ℝ},
        S2BShellParams τ φ s ε_s ε_t0 ε_t1 →
        |τ| ≤ 1 / 32 → |φ| ≤ 1 / 64 → |s| ≤ 1 / 64 →
        ε_s + 3 * ε_t0 < δ_entry →
        ∀ (sgn : Bool),
          Nonempty (R2BChildAEntryBundle tr τ φ s ε_s ε_t0 ε_t1 sgn r_lo r_cor_hi η_ext) := by
  obtain ⟨c_Lam_max, hcMax0, hcMax_le, hMain⟩ :=
    r2b_09b_exists_straightened_entry tr (by linarith) (hrcor.trans hrcor1)
  set c_Lam : ℝ := min c_Lam_max (r_cor_hi - r_lo)
  have hc0 : 0 < c_Lam := lt_min hcMax0 (by linarith)
  have hc_max : c_Lam ≤ c_Lam_max := min_le_left _ _
  have hc_gap : c_Lam ≤ r_cor_hi - r_lo := min_le_right _ _
  have hc_half : c_Lam ≤ 1 / 2 := hc_max.trans hcMax_le
  obtain ⟨δ_entry, hδ0, _, hInst⟩ := hMain hc0 hc_max hη0
  refine ⟨δ_entry, hδ0, fun hp hτ hφ hs hε sgn => ?_⟩
  obtain ⟨⟨U_Q, hUQ_open, hKent_UQ, hQ_cd⟩, hQ_bdy, hQ_prod, hQ_bij, hQ_bounds, hQ_inj, hQ_gt⟩ :=
    hInst hp hτ hφ hs hε sgn
  exact ⟨{
    c_Lam := c_Lam
    hc_pos := hc0
    hc_le_half := hc_half
    hc_le_gap := hc_gap
    U_Q := U_Q
    hUQ_open := hUQ_open
    hKent_UQ := hKent_UQ
    hQ_cd := hQ_cd
    hQ_bdy := hQ_bdy
    hQ_prod := fun z h1 h2 h3 => hQ_prod z ⟨h1, by linarith, h3⟩ h2
    hQ_bij := fun z h1 h2 h3 => hQ_bij z ⟨h1, h2, h3⟩
    hQ_bounds := fun z h1 h2 h3 => hQ_bounds z ⟨h1, h2, h3⟩
    hQ_core_inj := hQ_inj
    hQ_core_gt := hQ_gt
  }⟩

/-- **Concrete Stage-2 Shell Body Certificate V2 (`R2BSub25ChildAShellSpecV2`)**:
Extends `R2BSub25ChildAShellSpec Body` (`R2B_09A`) with the exact concrete margin fields needed
to close `ChildA` Piece 1 (`R2BChildAModelTaperData`) unconditionally to `k = 0`:
1. Uniform `δ_t`-independent corridor ceiling `r_cor_hi x j ∈ (r_near x j, 1)` (cf. `R2B_10B`),
2. Vertical `τ`-slab width `δ_τ x j > 8 * ε_t1 x j`,
3. Entry bundle `entryBundle x j : R2BChildAEntryBundle ...` (unconditionally inhabited via
   `r2b_09c_exists_entry_bundle_threshold` whenever `ε_s + 3 * ε_t0 < δ_entry`),
4. `c_bound` and Case-A sign room (`hParRoom`, automatically discharged by `hS1_clear` + `R2B_10B`),
5. Vertical `τ`-slab `Z_body`-clearance on `{r_near < ‖fst q‖ < 1, ‖snd q‖ < 15/16, |snd q 0 - 8 τ| < δ_τ}`
   whenever either `‖fst q‖ ≤ 1 - c_Lam / 64` or (`q ∈ tr.W_col ∧ tr.H q ∉ own_shell`). -/
structure R2BSub25ChildAShellSpecV2
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
    (Body : Extra05ESub25BodyData G) where
  toV1 : R2BSub25ChildAShellSpec Body
  r_cor_hi : ∀ x, Fin (Body.branch x).genus → ℝ
  hr_cor_hi : ∀ x j, toV1.r_near x j < r_cor_hi x j ∧ r_cor_hi x j < 1
  δ_τ : ∀ x, Fin (Body.branch x).genus → ℝ
  hδτ_gt : ∀ x j, 8 * toV1.ε_t1 x j < δ_τ x j
  entryBundle : ∀ x j,
    let y := (Body.branch x).target j
    R2BChildAEntryBundle (toV1.tr_opp y)
      (toV1.τ_star x j) (toV1.φ_star x j) (toV1.s_star x j)
      (toV1.ε_s x j) (toV1.ε_t0 x j) (toV1.ε_t1 x j) (toV1.sgn x j)
      (toV1.r_near x j) (r_cor_hi x j) ((δ_τ x j - 8 * toV1.ε_t1 x j) / 2)
  hParRoom : ∀ x j,
    let y := (Body.branch x).target j
    let t_y := s2bParBranchTorusIdx y
    let isB := y.2.1.isRight
    let α_y := S1.parTorusAlpha t_y.1 t_y.2.1 t_y.2.2
    let ρ_y := S1.parTorusRho t_y.1 t_y.2.1 t_y.2.2
    let sgn_y := S1.parTorusSgn t_y.1 t_y.2.1 t_y.2.2
    let o_y : ℝ := if isB then 8 * α_y else -(8 * α_y)
    let v1_s : ℝ := o_y + (if sgn_y then -ρ_y else ρ_y) * (8 * toV1.s_star x j)
    (∀ w : Euc 2, ‖w‖ < 15 / 16 →
      ‖(WithLp.toLp 2 ![ρ_y * w 0, o_y + (if sgn_y then -ρ_y else ρ_y) * w 1] : Euc 2)‖ ≤ toV1.c_bound x j) ∧
    (isB = false → ∀ w : Euc 2, ‖w‖ < 15 / 16 →
      o_y + (if sgn_y then -ρ_y else ρ_y) * w 1 < 0) ∧
    (toV1.c₀ x j ^ 2 + max (v1_s ^ 2) (toV1.δ_t_max x j ^ 2) < toV1.c_bound x j ^ 2)
  hCorridor_uniform : ∀ x j (δ_t : ℝ), 0 < δ_t → δ_t < toV1.δ_t_max x j →
    let y := (Body.branch x).target j
    let t_y := s2bParBranchTorusIdx y
    let l_y := r2bChildATargetLabel sep y
    let isB := y.2.1.isRight
    let α_y := S1.parTorusAlpha t_y.1 t_y.2.1 t_y.2.2
    let ρ_y := S1.parTorusRho t_y.1 t_y.2.1 t_y.2.2
    let sgn_y := S1.parTorusSgn t_y.1 t_y.2.1 t_y.2.2
    let o_y : ℝ := if isB then 8 * α_y else -(8 * α_y)
    let v0_s : ℝ := ρ_y * (8 * toV1.τ_star x j)
    let v1_s : ℝ := o_y + (if sgn_y then -ρ_y else ρ_y) * (8 * toV1.s_star x j)
    let M_opp := r2bChildAMOppCap sep l_y isB
    let Z_body : Set M := ⋃ z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, (Body.branch z).bodyEnv
    ∃ δ_cor : ℝ, 0 < δ_cor ∧
      Disjoint
        (M_opp.disc.framing '' {p : StandardHandle |
          toV1.r_near x j < ‖(p.1 : Euc 2)‖ ∧ ‖(p.1 : Euc 2)‖ ≤ r_cor_hi x j ∧
          (p.2 : Euc 2) ∈ Metric.thickening δ_cor (r2bChildACCurve2D isB v0_s v1_s (toV1.c₀ x j) δ_t)})
        Z_body
  hVerticalSlab_clear_body : ∀ x j (q : Euc4),
    let y := (Body.branch x).target j
    let y_opp := s2bOppBranch y
    let isB := y.2.1.isRight
    let Z_body : Set M := ⋃ z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, (Body.branch z).bodyEnv
    toV1.r_near x j < ‖euc4FstCLM q‖ →
    ‖euc4FstCLM q‖ < 1 →
    ‖euc4SndCLM q‖ < 15 / 16 →
    |(euc4SndCLM q) 0 - 8 * toV1.τ_star x j| < δ_τ x j →
    (‖euc4FstCLM q‖ ≤ 1 - (entryBundle x j).c_Lam / 64 ∨
      (q ∈ (toV1.tr_opp y).W_col ∧
        (toV1.tr_opp y).H q ∉
          s2bShellPinched isB (toV1.τ_star x j) (toV1.φ_star x j) (toV1.s_star x j)
            (toV1.ε_s x j) (toV1.ε_t0 x j) (toV1.ε_t1 x j) (toV1.sgn x j) '' swarmFullThickTorus4D)) →
    (G.C y_opp).disc.extMap q ∉ Z_body

end ChildASpecV2

/-! ## Section 3: Unconditional `ModelTaperData` Builder & Concrete `ChildA` `k = 0` Closure -/

section ConcreteChildAClosure

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

set_option maxHeartbeats 1200000 in
/-- **Unconditional `ModelTaperData` Constructor (`r2b_09c_childA_modelTaper_of_specV2`)**:
Builds `R2BChildAModelTaperData Spec.toV1 x j δ_t δ_w` for every puncture `(x, j)` and every
prescribed `0 < δ_t < Spec.toV1.δ_t_max x j`, `0 < δ_w ≤ 1 / 8`, with ZERO remaining sublemmas! -/
theorem r2b_09c_childA_modelTaper_of_specV2
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
    {Body : Extra05ESub25BodyData G}
    (Spec : R2BSub25ChildAShellSpecV2 Body)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (Body.branch x).genus)
    {δ_t δ_w : ℝ}
    (hδt0 : 0 < δ_t) (hδt_lt : δ_t < Spec.toV1.δ_t_max x j)
    (hδw0 : 0 < δ_w) (_hδw_le : δ_w ≤ 1 / 8) :
    Nonempty (R2BChildAModelTaperData Spec.toV1 x j δ_t δ_w) := by
  set S := Spec.toV1
  set y := (Body.branch x).target j
  set y_opp := s2bOppBranch y
  set t_y := s2bParBranchTorusIdx y
  set l_y := r2bChildATargetLabel sep y
  set isB := y.2.1.isRight
  set M_opp := r2bChildAMOppCap sep l_y isB
  set α_y := S1.parTorusAlpha t_y.1 t_y.2.1 t_y.2.2
  set ρ_y := S1.parTorusRho t_y.1 t_y.2.1 t_y.2.2
  set sgn_y := S1.parTorusSgn t_y.1 t_y.2.1 t_y.2.2
  set o_y : ℝ := if isB then 8 * α_y else -(8 * α_y)
  set τ := S.τ_star x j
  set φ := S.φ_star x j
  set s := S.s_star x j
  set ε_s := S.ε_s x j
  set ε_t0 := S.ε_t0 x j
  set ε_t1 := S.ε_t1 x j
  set sgn := S.sgn x j
  set v0_s : ℝ := ρ_y * (8 * τ)
  set v1_s : ℝ := o_y + (if sgn_y then -ρ_y else ρ_y) * (8 * s)
  set r_near := S.r_near x j
  set r_cor_hi := Spec.r_cor_hi x j
  set c_bound := S.c_bound x j
  set c₀ := S.c₀ x j
  set δ_t_max := S.δ_t_max x j
  set δ_τ := Spec.δ_τ x j
  set B := Spec.entryBundle x j
  set c_Lam := B.c_Lam
  set Z_body : Set M := ⋃ z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, (Body.branch z).bodyEnv
  -- Basic parameter bounds from `Spec`, `S1`, and `B`.
  have hp := S.hp_params x j
  have hτ_pos : 0 < τ := S.hτ_pos x j
  have hτ_tight : |τ| ≤ 1 / 32 := S.hτ_tight x j
  have hs_tight : |s| ≤ 1 / 64 := S.hs_tight x j
  have hεt1_le : ε_t1 ≤ 1 / 1024 := by linarith [hp.hεt1_le, hp.hεs_le]
  have hρ_b := S1.parTorus_bounds t_y.1 t_y.2.1 t_y.2.2
  have hρ0 : 0 < ρ_y := hρ_b.2.1
  have hrn_b := S.hr_near_bounds x j
  have hrn_34 : 3 / 4 ≤ r_near := (le_max_right _ _).trans hrn_b.1
  have hrn_lt1 : r_near < 1 := hrn_b.2
  have hrcor_b := Spec.hr_cor_hi x j
  have hc_b := S.hc_bounds x j
  have hcb_le1 : c_bound ≤ 1 := by
    have h1 : c_bound ≤ if isB = true then outCaps.toF3S2.deltaInjA l_y else 3 / 4 := hc_b.2.2.1
    by_cases hB : isB = true
    · simp only [hB, ↓reduceIte] at h1
      exact h1.trans ((outCaps.toF3S2.deltaInjA_le l_y).trans (by norm_num))
    · rw [ite_eq_right_iff.mpr (fun ht => (hB ht).elim)] at h1
      linarith only [h1]
  have hcLam_pos : 0 < c_Lam := B.hc_pos
  have hcLam_half : c_Lam ≤ 1 / 2 := B.hc_le_half
  have hcLam_gap : c_Lam ≤ r_cor_hi - r_near := B.hc_le_gap
  have hcLam_le1m : c_Lam ≤ 1 - r_near := by linarith [hrcor_b.2]
  have hv0_nn : 0 ≤ v0_s := by dsimp only [v0_s]; positivity
  have hv0_lt_c0 : v0_s < c₀ := (S.hEntry_and_corridor_clear_body x j).1
  obtain ⟨hApar_bd, hApar_negA, hCurve_sq⟩ := Spec.hParRoom x j
  obtain ⟨δ_cor, hδcor0, hCor_disj⟩ := Spec.hCorridor_uniform x j δ_t hδt0 hδt_lt
  have hδτ_gt : 8 * ε_t1 < δ_τ := Spec.hδτ_gt x j
  -- Derive `v1_s < 0` in Case A from `hApar_negA` at `(8 * τ, 8 * s)`.
  have hv1_negA : isB = false → v1_s < 0 := fun hBf => by
    have hwn : ‖(WithLp.toLp 2 ![8 * τ, 8 * s] : Euc 2)‖ < 15 / 16 := by
      have hsq : ‖(WithLp.toLp 2 ![8 * τ, 8 * s] : Euc 2)‖ ^ 2 < (15 / 16 : ℝ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs]
        have h0 : |8 * τ| ≤ 1 / 4 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith only [hτ_tight]
        have h1 : |8 * s| ≤ 1 / 8 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith only [hs_tight]
        nlinarith only [h0, h1, abs_nonneg (8 * τ), abs_nonneg (8 * s)]
      nlinarith only [hsq, norm_nonneg (WithLp.toLp 2 ![8 * τ, 8 * s] : Euc 2)]
    simpa [v1_s] using hApar_negA hBf _ hwn
  -- Strict margin `M_curve < c_bound` for the 3-leg `C`-curve.
  set M_curve : ℝ := Real.sqrt (c₀ ^ 2 + max (v1_s ^ 2) (δ_t ^ 2))
  have hMcurve_nn : 0 ≤ M_curve := Real.sqrt_nonneg _
  have hMcurve_lt : M_curve < c_bound := by
    have hδsq : δ_t ^ 2 ≤ δ_t_max ^ 2 := by nlinarith only [hδt0, hδt_lt]
    have hmax_le : max (v1_s ^ 2) (δ_t ^ 2) ≤ max (v1_s ^ 2) (δ_t_max ^ 2) :=
      max_le_max_left _ hδsq
    have hlt_sq : c₀ ^ 2 + max (v1_s ^ 2) (δ_t ^ 2) < c_bound ^ 2 := lt_of_le_of_lt (by linarith only [hmax_le]) hCurve_sq
    have hcb0 : 0 < c_bound := lt_trans hc_b.1 hc_b.2.1
    have hsq_eq : M_curve ^ 2 = c₀ ^ 2 + max (v1_s ^ 2) (δ_t ^ 2) :=
      Real.sq_sqrt (by positivity)
    nlinarith only [hMcurve_nn, hcb0, hsq_eq, hlt_sq]
  -- Choose `σ_tiny ∈ (0, 1]` satisfying ALL inner fiber / corridor / `c_bound` / Case-A sign tolerances!
  set m_negA : ℝ := if isB = false then min (-v1_s) δ_t else 1
  have hmnegA_pos : 0 < m_negA := by
    dsimp only [m_negA]
    split_ifs with hBf
    · exact lt_min (by linarith [hv1_negA hBf]) hδt0
    · norm_num
  set σ_tiny : ℝ :=
    min 1 (min (δ_w / ρ_y) (min (δ_cor / ρ_y) (min ((c_bound - M_curve) / ρ_y) (m_negA / (2 * ρ_y)))))
  have hσ0 : 0 < σ_tiny :=
    lt_min zero_lt_one (lt_min (div_pos hδw0 hρ0)
      (lt_min (div_pos hδcor0 hρ0) (lt_min (div_pos (by linarith) hρ0) (div_pos hmnegA_pos (by positivity)))))
  have hσ1 : σ_tiny ≤ 1 := min_le_left _ _
  have hσ_dw : σ_tiny * ρ_y ≤ δ_w :=
    (le_div_iff₀ hρ0).mp ((min_le_right _ _).trans (min_le_left _ _))
  have hσ_cor : σ_tiny * ρ_y ≤ δ_cor :=
    (le_div_iff₀ hρ0).mp ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hσ_cb : σ_tiny * ρ_y ≤ c_bound - M_curve :=
    (le_div_iff₀ hρ0).mp ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hσ_negA : σ_tiny * ρ_y ≤ m_negA / 2 := by
    have h1 : σ_tiny ≤ m_negA / (2 * ρ_y) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have h2 := (le_div_iff₀ (by positivity : 0 < 2 * ρ_y)).mp h1
    linarith
  -- Define `F_in`, `Q`, `F_out`, and glued `F_local` on open `U_full ⊇ K_H`!
  set F_in : Euc4 → Euc4 :=
    r2b_09c_Fin isB sgn_y sgn r_near c_Lam φ v0_s v1_s c₀ δ_t σ_tiny ρ_y ε_t1
  set Q : Euc4 → Euc4 :=
    r2b_09b_straightEntryMap (S.tr_opp y) τ φ s ε_s ε_t0 ε_t1 sgn c_Lam
  set F_out : Euc4 → Euc4 := fun z => childA_A_par sgn_y o_y ρ_y (Q z)
  let F_local : Euc4 → Euc4 := fun z => if ‖euc4FstCLM z‖ < 233 / 256 then F_in z else F_out z
  let U_in : Set Euc4 := {z : Euc4 | ‖euc4FstCLM z‖ < 117 / 128}
  let U_out : Set Euc4 := B.U_Q ∩ {z : Euc4 | 29 / 32 < ‖euc4FstCLM z‖}
  let U_full : Set Euc4 := U_in ∪ U_out
  have hUin_open : IsOpen U_in := isOpen_lt euc4FstCLM.continuous.norm continuous_const
  have hUout_open : IsOpen U_out := B.hUQ_open.inter (isOpen_lt continuous_const euc4FstCLM.continuous.norm)
  have hUfull_open : IsOpen U_full := hUin_open.union hUout_open
  -- Exact overlap equality `F_in z = F_out z` on ALL `z` with `29/32 ≤ ‖fst z‖ ≤ 117/128`!
  have hOverlap : ∀ z : Euc4, 29 / 32 ≤ ‖euc4FstCLM z‖ → ‖euc4FstCLM z‖ ≤ 117 / 128 →
      F_in z = F_out z := by
    intro z hr0 hr1
    have h1 := r2b_09c_Fin_eq_A_par_prodEntryMap isB sgn_y sgn (r_near := r_near) hcLam_pos hcLam_half
      φ o_y ρ_y τ s c₀ δ_t σ_tiny ε_t1 (z := z) (by linarith) (by linarith)
    have h2 : Q z = r2b_09b_prodEntryMap τ φ s ε_t1 sgn c_Lam z :=
      r2b_09b_straightEntryMap_eq_prod (S.tr_opp y) τ φ s ε_s ε_t0 ε_t1 sgn c_Lam hr1
    dsimp only [F_in, F_out]
    rw [h2]; exact h1
  have hFloc_in : ∀ z : Euc4, ‖euc4FstCLM z‖ < 117 / 128 → F_local z = F_in z := by
    intro z hz
    dsimp only [F_local]
    split_ifs with hlt
    · rfl
    · exact (hOverlap z (by linarith) hz.le).symm
  have hFloc_out : ∀ z : Euc4, 29 / 32 < ‖euc4FstCLM z‖ → F_local z = F_out z := by
    intro z hz
    dsimp only [F_local]
    split_ifs with hlt
    · exact hOverlap z hz.le (by linarith)
    · rfl
  have hKH_sub : {z : Euc4 | ‖euc4FstCLM z‖ ≤ 1 ∧ ‖euc4SndCLM z‖ ≤ 1} ⊆ U_full := by
    intro z hz
    by_cases hlt : ‖euc4FstCLM z‖ < 117 / 128
    · exact Or.inl hlt
    · push Not at hlt
      exact Or.inr ⟨B.hKent_UQ ⟨by linarith only [hlt], hz.1, hz.2⟩,
        by change 29 / 32 < ‖euc4FstCLM z‖; linarith only [hlt]⟩
  have hFloc_cd : ContDiffOn ℝ ∞ F_local U_full := by
    intro z hz
    rcases hz with hzin | hzout
    · have hzin' : ‖euc4FstCLM z‖ < 117 / 128 := hzin
      have hev : F_local =ᶠ[𝓝 z] F_in := by
        filter_upwards [hUin_open.mem_nhds hzin] with z' hz'
        exact hFloc_in z' hz'
      have hcd : ContDiffAt ℝ ∞ F_in z :=
        (contDiffOn_r2b_09c_Fin isB sgn_y sgn hcLam_pos hcLam_half φ v0_s v1_s c₀ δ_t σ_tiny ρ_y ε_t1).contDiffAt
          ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).mem_nhds
            (by change ‖euc4FstCLM z‖ < 61 / 64; linarith only [hzin']))
      exact (hcd.congr_of_eventuallyEq hev).contDiffWithinAt
    · have hev : F_local =ᶠ[𝓝 z] F_out := by
        filter_upwards [hUout_open.mem_nhds hzout] with z' hz'
        exact hFloc_out z' hz'.2
      have hcd : ContDiffAt ℝ ∞ F_out z :=
        (contDiff_childA_A_par sgn_y o_y ρ_y).contDiffAt.comp z (B.hQ_cd.contDiffAt (B.hUQ_open.mem_nhds hzout.1))
      exact (hcd.congr_of_eventuallyEq hev).contDiffWithinAt
  -- Globally extend `F_local` to `F_cap : Euc4 → Euc4` agreeing on open `U_eq ⊇ K_H`!
  obtain ⟨F_cap, U_eq, hFcap_cd, hUeq_open, hKH_Ueq, hFcap_eq⟩ :=
    r2b_09c_exists_global_extension hUfull_open hKH_sub hFloc_cd
  have hp_KH : ∀ p : StandardHandle, handleToEuc4 p ∈ {z : Euc4 | ‖euc4FstCLM z‖ ≤ 1 ∧ ‖euc4SndCLM z‖ ≤ 1} := fun p =>
    ⟨by rw [handleToEuc4, r2b_09c_fst_euc2Prod]; exact mem_closedBall_zero_iff.mp p.1.2,
     by rw [handleToEuc4, r2b_09c_snd_euc2Prod]; exact mem_closedBall_zero_iff.mp p.2.2⟩
  -- Helper: on `[25/32, 29/32]`, the shrunk `C_opp` coordinate `w_C` satisfies `‖w_C‖ < 13/16` and `|w_C 0 - 8 τ| ≤ 8 ε_t1`.
  have hwC_bounds : ∀ {σ : ℝ} {y' : Euc 2}, 0 < σ → σ ≤ 1 → ‖y'‖ ≤ 1 →
      let w_C := WithLp.toLp 2 ![8 * τ, 8 * s] + σ • r2b_09b_wInOff ε_t1 sgn y'
      ‖w_C‖ < 15 / 16 ∧ |w_C 0 - 8 * τ| ≤ 8 * ε_t1 := by
    intro σ y' hσ_p hσ_l hy' w_C
    have hy0 : |y' 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le y' 0).trans hy'
    have hy1 : |y' 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le y' 1).trans hy'
    have hsin1 : |Real.sin ((1 / 8 : ℝ) * y' 1)| ≤ 1 := Real.abs_sin_le_one _
    have hwOff0 : |(r2b_09b_wInOff ε_t1 sgn y') 0| ≤ 8 * ε_t1 := by
      change |childA_wIn 0 0 ε_t1 sgn y' 0| ≤ 8 * ε_t1
      rw [childA_wIn_apply0, zero_add, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8),
        abs_mul, abs_of_pos hp.hεt1_pos]
      have h1 : |if !sgn then Real.sin ((1 / 8 : ℝ) * y' 1) else -Real.sin ((1 / 8 : ℝ) * y' 1)| ≤ 1 := by
        split_ifs <;> simpa [abs_neg] using hsin1
      nlinarith only [h1, hp.hεt1_pos]
    have hwOff1 : |(r2b_09b_wInOff ε_t1 sgn y') 1| ≤ 5 / 8 := by
      change |childA_wIn 0 0 ε_t1 sgn y' 1| ≤ 5 / 8
      rw [childA_wIn_apply1, zero_add, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      set t : ℝ := (1 / 8 : ℝ) * y' 0
      have ht_abs : |t| ≤ 1 / 8 := by
        dsimp only [t]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; linarith only [hy0]
      have hpos_bound : ∀ u : ℝ, 0 ≤ u → u ≤ 1 / 8 → |u - (1 / 2 : ℝ) * Real.sin u| ≤ 5 / 64 := by
        intro u hu0 hu1
        rcases eq_or_lt_of_le hu0 with rfl | hup
        · simp; norm_num
        · have hs_le : Real.sin u ≤ u := Real.sin_le hu0
          have hs_gt : u - u ^ 3 / 6 < Real.sin u := Real.sin_gt_sub_cube hup
          rw [abs_of_nonneg (by linarith only [hs_le, hu0])]
          nlinarith only [hu0, hu1, hs_gt, sq_nonneg u]
      have hbound : |t - (1 / 2 : ℝ) * Real.sin t| ≤ 5 / 64 := by
        rcases le_total 0 t with ht0 | ht0
        · exact hpos_bound t ht0 (by rwa [abs_of_nonneg ht0] at ht_abs)
        · have heq : t - (1 / 2 : ℝ) * Real.sin t = -((-t) - (1 / 2 : ℝ) * Real.sin (-t)) := by
            rw [Real.sin_neg]; ring
          rw [heq, abs_neg]
          exact hpos_bound (-t) (by linarith only [ht0]) (by rwa [abs_of_nonpos ht0] at ht_abs)
      linarith only [hbound]
    have hwC0_sub : |w_C 0 - 8 * τ| ≤ 8 * ε_t1 := by
      have heq : w_C 0 - 8 * τ = σ * (r2b_09b_wInOff ε_t1 sgn y') 0 := by
        dsimp only [w_C]; simp only [PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero, smul_eq_mul]; ring
      rw [heq, abs_mul, abs_of_pos hσ_p]
      nlinarith only [hσ_p, hσ_l, hwOff0, abs_nonneg ((r2b_09b_wInOff ε_t1 sgn y') 0)]
    have hwC0_abs : |w_C 0| ≤ 33 / 128 := by
      have h1 : |w_C 0| ≤ |8 * τ| + |w_C 0 - 8 * τ| := by
        have := abs_add_le (8 * τ) (w_C 0 - 8 * τ); rwa [add_sub_cancel] at this
      have h2 : |8 * τ| ≤ 1 / 4 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith only [hτ_tight]
      linarith only [h1, h2, hwC0_sub, hεt1_le]
    have hwC1_abs : |w_C 1| ≤ 3 / 4 := by
      have heq : w_C 1 = 8 * s + σ * (r2b_09b_wInOff ε_t1 sgn y') 1 := by
        dsimp only [w_C]; simp only [PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_one, Matrix.cons_val_zero, smul_eq_mul]
      rw [heq]
      have h1 := abs_add_le (8 * s) (σ * (r2b_09b_wInOff ε_t1 sgn y') 1)
      have h2 : |8 * s| ≤ 1 / 8 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith only [hs_tight]
      have hσm : |σ * (r2b_09b_wInOff ε_t1 sgn y') 1| = σ * |(r2b_09b_wInOff ε_t1 sgn y') 1| := by
        rw [abs_mul, abs_of_pos hσ_p]
      rw [hσm] at h1
      nlinarith only [h1, h2, hσ_p, hσ_l, hwOff1, abs_nonneg ((r2b_09b_wInOff ε_t1 sgn y') 1)]
    have hsq : ‖w_C‖ ^ 2 < (15 / 16 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs]
      nlinarith only [hwC0_abs, hwC1_abs, abs_nonneg (w_C 0), abs_nonneg (w_C 1)]
    exact ⟨by nlinarith only [hsq, norm_nonneg w_C], hwC0_sub⟩
  -- Assemble all 12 fields of `R2BChildAModelTaperData Spec.toV1 x j δ_t δ_w`!
  refine ⟨{
    F_cap := F_cap
    θ_rot := φ + Real.pi
    ρ_rad := childA_rhoRad r_near c_Lam
    hF_cd := hFcap_cd
    hF_bij := by
      intro p
      set z := handleToEuc4 p
      have hzKH := hp_KH p
      have hev_cap : F_cap =ᶠ[𝓝 z] F_local := by
        filter_upwards [hUeq_open.mem_nhds (hKH_Ueq hzKH)] with z' hz'
        exact hFcap_eq z' hz'
      rw [hev_cap.fderiv_eq]
      by_cases hlt : ‖euc4FstCLM z‖ < 117 / 128
      · have hev : F_local =ᶠ[𝓝 z] F_in := by
          filter_upwards [hUin_open.mem_nhds hlt] with z' hz'
          exact hFloc_in z' hz'
        rw [hev.fderiv_eq]
        exact r2b_09c_Fin_bijective_fderiv isB sgn_y sgn hrn_34 hrn_lt1 hcLam_pos hcLam_le1m
          hσ0 hσ1 hρ0.ne' hp.hεt1_pos (by linarith) hzKH.2
      · push Not at hlt
        have hzout : z ∈ U_out := ⟨B.hKent_UQ ⟨by linarith only [hlt], hzKH.1, hzKH.2⟩,
          by change 29 / 32 < ‖euc4FstCLM z‖; linarith only [hlt]⟩
        have hev : F_local =ᶠ[𝓝 z] F_out := by
          filter_upwards [hUout_open.mem_nhds hzout] with z' hz'
          exact hFloc_out z' hz'.2
        rw [hev.fderiv_eq]
        have hQ_diff : DifferentiableAt ℝ Q z :=
          (B.hQ_cd.contDiffAt (B.hUQ_open.mem_nhds hzout.1)).differentiableAt (by simp)
        have hA_diff : DifferentiableAt ℝ (childA_A_par sgn_y o_y ρ_y) (Q z) :=
          (contDiff_childA_A_par sgn_y o_y ρ_y).differentiable (by simp) _
        change Function.Bijective (fderiv ℝ (childA_A_par sgn_y o_y ρ_y ∘ Q) z)
        rw [fderiv_comp z hA_diff hQ_diff]
        exact (childA_A_par_bijective_fderiv sgn_y o_y hρ0.ne' (Q z)).comp
          (B.hQ_bij z (by linarith) hzKH.1 hzKH.2)
    hF_maps := by
      intro p
      set z := handleToEuc4 p
      have hzKH := hp_KH p
      rw [hFcap_eq z (hKH_Ueq hzKH)]
      by_cases h29 : ‖euc4FstCLM z‖ ≤ 29 / 32
      · rw [hFloc_in z (by linarith)]
        dsimp only [F_in, r2b_09c_Fin]
        rw [r2b_09c_fst_euc2Prod, r2b_09c_snd_euc2Prod, norm_childA_H2D hrn_34 hrn_lt1 hcLam_pos hcLam_le1m (by linarith)]
        have hfst_lt : childA_rhoRad r_near c_Lam ‖euc4FstCLM z‖ < 1 := by
          have hmono := (childA_rhoRad_strictMono hrn_34 hrn_lt1 hcLam_pos hcLam_le1m).monotone h29
          rw [childA_rhoRad_eq_lam (r := 29 / 32) (by norm_num) (by norm_num),
            childA_lam_linear (c_Lam := c_Lam) (r := 29 / 32) (by norm_num)] at hmono
          linarith only [hmono, hcLam_pos]
        refine ⟨hfst_lt.le, ?_⟩
        by_cases h25 : ‖euc4FstCLM z‖ ≤ 25 / 32
        · rw [childA_sigmaProf_eq_tiny h25]
          have htri := norm_add_le (childA_cCurvePath isB v0_s v1_s c₀ δ_t ‖euc4FstCLM z‖)
            (σ_tiny • r2b_09b_fiberMap sgn_y sgn ρ_y ε_t1 (euc4SndCLM z))
          have hc_le : ‖childA_cCurvePath isB v0_s v1_s c₀ δ_t ‖euc4FstCLM z‖‖ ≤ M_curve := by
            have hsq := childA_cCurvePath_norm_sq_le isB (v1_s := v1_s) hc_b.1 hv0_nn hv0_lt_c0.le hδt0 ‖euc4FstCLM z‖
            have hMsq : M_curve ^ 2 = c₀ ^ 2 + max (v1_s ^ 2) (δ_t ^ 2) := Real.sq_sqrt (by positivity)
            nlinarith only [hsq, hMsq, hMcurve_nn, norm_nonneg (childA_cCurvePath isB v0_s v1_s c₀ δ_t ‖euc4FstCLM z‖)]
          have hfib_lt : ‖σ_tiny • r2b_09b_fiberMap sgn_y sgn ρ_y ε_t1 (euc4SndCLM z)‖ < σ_tiny * ρ_y := by
            rw [norm_smul, Real.norm_of_nonneg hσ0.le]
            exact mul_lt_mul_of_pos_left (r2b_09b_fiberMap_norm_lt hρ0 hp.hεt1_pos hεt1_le hzKH.2) hσ0
          linarith only [htri, hc_le, hfib_lt, hσ_cb, hcb_le1]
        · push Not at h25
          have hsh := congrArg euc4SndCLM (r2b_09c_Fin_eq_A_par_shrink isB sgn_y sgn r_near c_Lam φ
            o_y ρ_y τ s c₀ δ_t σ_tiny ε_t1 h25.le)
          dsimp only [r2b_09c_Fin, childA_A_par] at hsh
          rw [r2b_09c_snd_euc2Prod, r2b_09c_snd_euc2Prod, r2b_09c_snd_euc2Prod] at hsh
          rw [hsh]
          have hσb := childA_sigmaProf_bounds hσ0 hσ1 ‖euc4FstCLM z‖
          have hw := (hwC_bounds (lt_of_lt_of_le hσ0 hσb.1) hσb.2 hzKH.2).1
          exact (hApar_bd _ hw).trans hcb_le1
      · push Not at h29
        rw [hFloc_out z h29]
        have hQb := B.hQ_bounds z h29.le hzKH.1 hzKH.2
        refine ⟨?_, ?_⟩
        · dsimp only [F_out]; rw [childA_A_par_fst_norm]; exact hQb.2.1.le
        · dsimp only [F_out, childA_A_par]; rw [r2b_09c_snd_euc2Prod]
          exact (hApar_bd _ hQb.2.2.1).trans hcb_le1
    hF_open := by
      intro p _hp_open
      set z := handleToEuc4 p
      have hzKH := hp_KH p
      rw [hFcap_eq z (hKH_Ueq hzKH)]
      by_cases h29 : ‖euc4FstCLM z‖ ≤ 29 / 32
      · rw [hFloc_in z (by linarith)]
        dsimp only [F_in, r2b_09c_Fin]
        rw [r2b_09c_fst_euc2Prod, norm_childA_H2D hrn_34 hrn_lt1 hcLam_pos hcLam_le1m (by linarith)]
        have hmono := (childA_rhoRad_strictMono hrn_34 hrn_lt1 hcLam_pos hcLam_le1m).monotone h29
        rw [childA_rhoRad_eq_lam (r := 29 / 32) (by norm_num) (by norm_num),
          childA_lam_linear (c_Lam := c_Lam) (r := 29 / 32) (by norm_num)] at hmono
        linarith only [hmono, hcLam_pos]
      · push Not at h29
        rw [hFloc_out z h29]
        dsimp only [F_out]; rw [childA_A_par_fst_norm]
        exact (B.hQ_bounds z h29.le hzKH.1 hzKH.2).2.1
    hF_bdy := by
      intro q
      set z := handleToEuc4 q.1
      have hzKH := hp_KH q.1
      have hxn : ‖euc4FstCLM z‖ = 1 := by
        dsimp only [z, handleToEuc4]; rw [r2b_09c_fst_euc2Prod]; exact mem_sphere_zero_iff_norm.mp q.2
      rw [hFcap_eq z (hKH_Ueq hzKH), hFloc_out z (by linarith only [hxn])]
      have hQb := B.hQ_bounds z (by linarith only [hxn]) hzKH.1 hzKH.2
      have hcol := r2b_09c_C_opp_extMap_eq_M_opp_A_par sep G y (q := Q z)
        (hrn_b.1.trans hQb.1.le) hQb.2.1.le (by linarith only [hQb.2.2.1])
      exact hcol.trans ((B.hQ_bdy q).trans (S.hbA_shell x j q).symm)
    hρ_id := fun _ _ hr => childA_rhoRad_eq_id hr
    hρ_strictMono := (childA_rhoRad_strictMono hrn_34 hrn_lt1 hcLam_pos hcLam_le1m).strictMonoOn _
    hρ_end := childA_rhoRad_at_19_32 r_near c_Lam
    hF_inner_core := by
      intro u hu
      have hzKH : euc2ProdToEuc4 (u, 0) ∈ {z : Euc4 | ‖euc4FstCLM z‖ ≤ 1 ∧ ‖euc4SndCLM z‖ ≤ 1} :=
        ⟨by rw [r2b_09c_fst_euc2Prod]; linarith only [hu], by rw [r2b_09c_snd_euc2Prod, norm_zero]; norm_num⟩
      rw [hFcap_eq _ (hKH_Ueq hzKH), hFloc_in _ (by rw [r2b_09c_fst_euc2Prod]; linarith only [hu])]
      dsimp only [F_in, r2b_09c_Fin]
      rw [r2b_09c_fst_euc2Prod, r2b_09c_snd_euc2Prod,
        childA_H2D_eq_rot_of_le_25_32 (by linarith only [hu]),
        childA_cCurvePath_eq_cent isB v0_s v1_s c₀ δ_t hu,
        r2b_09b_fiberMap_zero, smul_zero, add_zero]
    hF_inner_fiber := by
      intro p hp19
      set z := handleToEuc4 p
      have hzKH := hp_KH p
      have hx19 : ‖euc4FstCLM z‖ ≤ 19 / 32 := by
        dsimp only [z, handleToEuc4]; rw [r2b_09c_fst_euc2Prod]; exact hp19
      rw [hFcap_eq z (hKH_Ueq hzKH), hFloc_in z (by linarith only [hx19])]
      dsimp only [F_in, r2b_09c_Fin]
      rw [r2b_09c_snd_euc2Prod, childA_cCurvePath_eq_cent isB v0_s v1_s c₀ δ_t hx19,
        childA_sigmaProf_eq_tiny (by linarith only [hx19]), add_sub_cancel_left,
        norm_smul, Real.norm_of_nonneg hσ0.le]
      exact (mul_le_mul_of_nonneg_left
        (r2b_09b_fiberMap_norm_lt hρ0 hp.hεt1_pos hεt1_le hzKH.2).le hσ0.le).trans hσ_dw
    hF_taper_bounds := by
      intro p hp19
      set z := handleToEuc4 p
      have hzKH := hp_KH p
      have hx19 : 19 / 32 < ‖euc4FstCLM z‖ := by
        dsimp only [z, handleToEuc4]; rw [r2b_09c_fst_euc2Prod]; exact hp19
      rw [hFcap_eq z (hKH_Ueq hzKH)]
      by_cases h29 : ‖euc4FstCLM z‖ ≤ 29 / 32
      · rw [hFloc_in z (by linarith only [h29])]
        dsimp only [F_in, r2b_09c_Fin]
        rw [r2b_09c_fst_euc2Prod, r2b_09c_snd_euc2Prod,
          norm_childA_H2D hrn_34 hrn_lt1 hcLam_pos hcLam_le1m (by linarith only [h29])]
        have hr_gt : r_near < childA_rhoRad r_near c_Lam ‖euc4FstCLM z‖ :=
          (childA_rhoRad_at_19_32 r_near c_Lam).symm.trans_lt
            (childA_rhoRad_strictMono hrn_34 hrn_lt1 hcLam_pos hcLam_le1m hx19)
        refine ⟨hr_gt, ?_, ?_⟩
        · by_cases h25 : ‖euc4FstCLM z‖ ≤ 25 / 32
          · rw [childA_sigmaProf_eq_tiny h25]
            have htri := norm_add_le (childA_cCurvePath isB v0_s v1_s c₀ δ_t ‖euc4FstCLM z‖)
              (σ_tiny • r2b_09b_fiberMap sgn_y sgn ρ_y ε_t1 (euc4SndCLM z))
            have hc_le : ‖childA_cCurvePath isB v0_s v1_s c₀ δ_t ‖euc4FstCLM z‖‖ ≤ M_curve := by
              have hsq := childA_cCurvePath_norm_sq_le isB (v1_s := v1_s) hc_b.1 hv0_nn hv0_lt_c0.le hδt0 ‖euc4FstCLM z‖
              have hMsq : M_curve ^ 2 = c₀ ^ 2 + max (v1_s ^ 2) (δ_t ^ 2) := Real.sq_sqrt (by positivity)
              nlinarith only [hsq, hMsq, hMcurve_nn, norm_nonneg (childA_cCurvePath isB v0_s v1_s c₀ δ_t ‖euc4FstCLM z‖)]
            have hfib_lt : ‖σ_tiny • r2b_09b_fiberMap sgn_y sgn ρ_y ε_t1 (euc4SndCLM z)‖ < σ_tiny * ρ_y := by
              rw [norm_smul, Real.norm_of_nonneg hσ0.le]
              exact mul_lt_mul_of_pos_left (r2b_09b_fiberMap_norm_lt hρ0 hp.hεt1_pos hεt1_le hzKH.2) hσ0
            linarith only [htri, hc_le, hfib_lt, hσ_cb]
          · push Not at h25
            have hsh := congrArg euc4SndCLM (r2b_09c_Fin_eq_A_par_shrink isB sgn_y sgn r_near c_Lam φ
              o_y ρ_y τ s c₀ δ_t σ_tiny ε_t1 h25.le)
            dsimp only [r2b_09c_Fin, childA_A_par] at hsh
            rw [r2b_09c_snd_euc2Prod, r2b_09c_snd_euc2Prod, r2b_09c_snd_euc2Prod] at hsh
            rw [hsh]
            have hσb := childA_sigmaProf_bounds hσ0 hσ1 ‖euc4FstCLM z‖
            exact hApar_bd _ (hwC_bounds (lt_of_lt_of_le hσ0 hσb.1) hσb.2 hzKH.2).1
        · intro hBf
          by_cases h25 : ‖euc4FstCLM z‖ ≤ 25 / 32
          · rw [childA_sigmaProf_eq_tiny h25]
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            have hc1 : (childA_cCurvePath isB v0_s v1_s c₀ δ_t ‖euc4FstCLM z‖) 1 ≤ max v1_s (-δ_t) := by
              have h := childA_cCurvePath_snd_neg_of_false (v0_s := v0_s) (c₀ := c₀) (hv1_negA hBf) hδt0 ‖euc4FstCLM z‖
              rw [show isB = false from hBf]; exact h
            have hfib1 : |σ_tiny * (r2b_09b_fiberMap sgn_y sgn ρ_y ε_t1 (euc4SndCLM z)) 1| < σ_tiny * ρ_y := by
              rw [abs_mul, abs_of_pos hσ0]
              have h1 : |(r2b_09b_fiberMap sgn_y sgn ρ_y ε_t1 (euc4SndCLM z)) 1| ≤
                  ‖r2b_09b_fiberMap sgn_y sgn ρ_y ε_t1 (euc4SndCLM z)‖ :=
                Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ 1
              exact mul_lt_mul_of_pos_left (h1.trans_lt (r2b_09b_fiberMap_norm_lt hρ0 hp.hεt1_pos hεt1_le hzKH.2)) hσ0
            have hm_le : max v1_s (-δ_t) = -m_negA := by
              dsimp only [m_negA]; rw [show isB = false from hBf]; simp only [↓reduceIte]
              rcases le_total v1_s (-δ_t) with hle | hle
              · rw [max_eq_right hle, min_eq_right (by linarith only [hle])]
              · rw [max_eq_left hle, min_eq_left (by linarith only [hle])]; ring
            linarith only [hc1, (abs_lt.mp hfib1).2, hσ_negA, hmnegA_pos, hm_le]
          · push Not at h25
            have hsh := congrArg euc4SndCLM (r2b_09c_Fin_eq_A_par_shrink isB sgn_y sgn r_near c_Lam φ
              o_y ρ_y τ s c₀ δ_t σ_tiny ε_t1 h25.le)
            dsimp only [r2b_09c_Fin, childA_A_par] at hsh
            rw [r2b_09c_snd_euc2Prod, r2b_09c_snd_euc2Prod, r2b_09c_snd_euc2Prod] at hsh
            rw [hsh]
            change o_y + (if sgn_y then -ρ_y else ρ_y) * _ < 0
            have hσb := childA_sigmaProf_bounds hσ0 hσ1 ‖euc4FstCLM z‖
            exact hApar_negA hBf _ (hwC_bounds (lt_of_lt_of_le hσ0 hσb.1) hσb.2 hzKH.2).1
      · push Not at h29
        rw [hFloc_out z h29]
        have hQb := B.hQ_bounds z h29.le hzKH.1 hzKH.2
        refine ⟨?_, ?_, ?_⟩
        · dsimp only [F_out]; rw [childA_A_par_fst_norm]; exact hQb.1
        · dsimp only [F_out, childA_A_par]; rw [r2b_09c_snd_euc2Prod]
          exact hApar_bd _ hQb.2.2.1
        · intro hBf
          dsimp only [F_out, childA_A_par]; rw [r2b_09c_snd_euc2Prod]
          change o_y + (if sgn_y then -ρ_y else ρ_y) * _ < 0
          exact hApar_negA hBf _ hQb.2.2.1
    hF_taper_core_inj := by
      intro u₁ _hu₁ u₂ _hu₂ hEq
      have hz1 : euc2ProdToEuc4 (u₁.1, 0) ∈ {z : Euc4 | ‖euc4FstCLM z‖ ≤ 1 ∧ ‖euc4SndCLM z‖ ≤ 1} :=
        ⟨by rw [r2b_09c_fst_euc2Prod]; exact mem_closedBall_zero_iff.mp u₁.2,
         by rw [r2b_09c_snd_euc2Prod, norm_zero]; norm_num⟩
      have hz2 : euc2ProdToEuc4 (u₂.1, 0) ∈ {z : Euc4 | ‖euc4FstCLM z‖ ≤ 1 ∧ ‖euc4SndCLM z‖ ≤ 1} :=
        ⟨by rw [r2b_09c_fst_euc2Prod]; exact mem_closedBall_zero_iff.mp u₂.2,
         by rw [r2b_09c_snd_euc2Prod, norm_zero]; norm_num⟩
      dsimp only at hEq
      rw [hFcap_eq _ (hKH_Ueq hz1), hFcap_eq _ (hKH_Ueq hz2)] at hEq
      have hCross : ∀ a b : ClosedD2, ‖(a : Euc 2)‖ ≤ 29 / 32 → 29 / 32 < ‖(b : Euc 2)‖ →
          F_local (euc2ProdToEuc4 (a.1, 0)) = F_local (euc2ProdToEuc4 (b.1, 0)) → False := by
        intro a b ha hb hE
        rw [hFloc_in _ (by rw [r2b_09c_fst_euc2Prod]; linarith),
          hFloc_out _ (by rw [r2b_09c_fst_euc2Prod]; exact hb)] at hE
        have hn := congrArg (fun z : Euc4 => ‖euc4FstCLM z‖) hE
        dsimp only [F_in, F_out, r2b_09c_Fin] at hn
        rw [r2b_09c_fst_euc2Prod, r2b_09c_fst_euc2Prod,
          norm_childA_H2D hrn_34 hrn_lt1 hcLam_pos hcLam_le1m (by linarith only [ha]),
          childA_A_par_fst_norm] at hn
        have hle : childA_rhoRad r_near c_Lam ‖(a : Euc 2)‖ ≤ childA_lam c_Lam (29 / 32) := by
          have h1 := (childA_rhoRad_strictMono hrn_34 hrn_lt1 hcLam_pos hcLam_le1m).monotone ha
          rwa [childA_rhoRad_eq_lam (r := 29 / 32) (by norm_num) (by norm_num)] at h1
        have hgt := B.hQ_core_gt b.1 hb (mem_closedBall_zero_iff.mp b.2)
        linarith only [hn, hle, hgt]
      by_cases h1 : ‖(u₁ : Euc 2)‖ ≤ 29 / 32
      · by_cases h2 : ‖(u₂ : Euc 2)‖ ≤ 29 / 32
        · rw [hFloc_in _ (by rw [r2b_09c_fst_euc2Prod]; linarith only [h1]),
            hFloc_in _ (by rw [r2b_09c_fst_euc2Prod]; linarith only [h2])] at hEq
          have hf := congrArg euc4FstCLM hEq
          dsimp only [F_in, r2b_09c_Fin] at hf
          simp only [r2b_09c_fst_euc2Prod] at hf
          exact Subtype.ext (childA_H2D_injOn hrn_34 hrn_lt1 hcLam_pos hcLam_le1m
            (by change ‖(u₁ : Euc 2)‖ ≤ 61 / 64; linarith only [h1])
            (by change ‖(u₂ : Euc 2)‖ ≤ 61 / 64; linarith only [h2]) hf)
        · exact (hCross u₁ u₂ h1 (lt_of_not_ge h2) hEq).elim
      · by_cases h2 : ‖(u₂ : Euc 2)‖ ≤ 29 / 32
        · exact (hCross u₂ u₁ h2 (lt_of_not_ge h1) hEq.symm).elim
        · push Not at h1 h2
          rw [hFloc_out _ (by rw [r2b_09c_fst_euc2Prod]; exact h1),
            hFloc_out _ (by rw [r2b_09c_fst_euc2Prod]; exact h2)] at hEq
          have hQeq : Q (euc2ProdToEuc4 (u₁.1, 0)) = Q (euc2ProdToEuc4 (u₂.1, 0)) :=
            childA_A_par_injective sgn_y o_y hρ0.ne' hEq
          exact Subtype.ext (B.hQ_core_inj
            ⟨h1.le, mem_closedBall_zero_iff.mp u₁.2⟩ ⟨h2.le, mem_closedBall_zero_iff.mp u₂.2⟩ hQeq)
    hF_taper_clear_body := by
      intro p hp19 hp1
      set z := handleToEuc4 p
      have hzKH := hp_KH p
      have hx19 : 19 / 32 < ‖euc4FstCLM z‖ := by
        dsimp only [z, handleToEuc4]; rw [r2b_09c_fst_euc2Prod]; exact hp19
      have hx1 : ‖euc4FstCLM z‖ < 1 := by
        dsimp only [z, handleToEuc4]; rw [r2b_09c_fst_euc2Prod]; exact hp1
      change M_opp.disc.extMap (F_cap z) ∉ Z_body
      rw [hFcap_eq z (hKH_Ueq hzKH)]
      by_cases h25 : ‖euc4FstCLM z‖ ≤ 25 / 32
      · -- Zone 2 (`19/32 < ‖x‖ ≤ 25/32`): 3-leg `C`-curve corridor clearance!
        rw [hFloc_in z (by linarith only [h25])]
        have hF_u : r_near < ‖euc4FstCLM (F_in z)‖ ∧ ‖euc4FstCLM (F_in z)‖ ≤ r_cor_hi := by
          dsimp only [F_in, r2b_09c_Fin]
          rw [r2b_09c_fst_euc2Prod, norm_childA_H2D hrn_34 hrn_lt1 hcLam_pos hcLam_le1m (by linarith only [h25])]
          constructor
          · exact (childA_rhoRad_at_19_32 r_near c_Lam).symm.trans_lt
              (childA_rhoRad_strictMono hrn_34 hrn_lt1 hcLam_pos hcLam_le1m hx19)
          · rw [childA_rhoRad_on_mid hx19.le h25]
            nlinarith only [hx19, h25, hcLam_pos, hcLam_gap]
        have hF_v_le1 : ‖euc4SndCLM (F_in z)‖ ≤ 1 := by
          dsimp only [F_in, r2b_09c_Fin]; rw [r2b_09c_snd_euc2Prod, childA_sigmaProf_eq_tiny h25]
          have htri := norm_add_le (childA_cCurvePath isB v0_s v1_s c₀ δ_t ‖euc4FstCLM z‖)
            (σ_tiny • r2b_09b_fiberMap sgn_y sgn ρ_y ε_t1 (euc4SndCLM z))
          have hc_le : ‖childA_cCurvePath isB v0_s v1_s c₀ δ_t ‖euc4FstCLM z‖‖ ≤ M_curve := by
            have hsq := childA_cCurvePath_norm_sq_le isB (v1_s := v1_s) hc_b.1 hv0_nn hv0_lt_c0.le hδt0 ‖euc4FstCLM z‖
            have hMsq : M_curve ^ 2 = c₀ ^ 2 + max (v1_s ^ 2) (δ_t ^ 2) := Real.sq_sqrt (by positivity)
            nlinarith only [hsq, hMsq, hMcurve_nn, norm_nonneg (childA_cCurvePath isB v0_s v1_s c₀ δ_t ‖euc4FstCLM z‖)]
          have hfib_lt : ‖σ_tiny • r2b_09b_fiberMap sgn_y sgn ρ_y ε_t1 (euc4SndCLM z)‖ < σ_tiny * ρ_y := by
            rw [norm_smul, Real.norm_of_nonneg hσ0.le]
            exact mul_lt_mul_of_pos_left (r2b_09b_fiberMap_norm_lt hρ0 hp.hεt1_pos hεt1_le hzKH.2) hσ0
          linarith only [htri, hc_le, hfib_lt, hσ_cb, hcb_le1]
        have hF_v_th : euc4SndCLM (F_in z) ∈ Metric.thickening δ_cor (r2bChildACCurve2D isB v0_s v1_s c₀ δ_t) := by
          rw [Metric.mem_thickening_iff]
          refine ⟨childA_cCurvePath isB v0_s v1_s c₀ δ_t ‖euc4FstCLM z‖,
            childA_cCurvePath_mem_curve isB (v1_s := v1_s) hc_b.1 hv0_lt_c0.le hδt0 _, ?_⟩
          dsimp only [F_in, r2b_09c_Fin]
          rw [r2b_09c_snd_euc2Prod, childA_sigmaProf_eq_tiny h25, dist_eq_norm, add_sub_cancel_left,
            norm_smul, Real.norm_of_nonneg hσ0.le]
          exact (mul_lt_mul_of_pos_left (r2b_09b_fiberMap_norm_lt hρ0 hp.hεt1_pos hεt1_le hzKH.2) hσ0).trans_le hσ_cor
        let p_img : StandardHandle :=
          (⟨euc4FstCLM (F_in z), mem_closedBall_zero_iff.mpr (hF_u.2.trans hrcor_b.2.le)⟩,
           ⟨euc4SndCLM (F_in z), mem_closedBall_zero_iff.mpr hF_v_le1⟩)
        have hpimg_eq : M_opp.disc.extMap (F_in z) = M_opp.disc.framing p_img := by
          rw [← M_opp.disc.extMap_eq p_img]
          exact congrArg M_opp.disc.extMap (r2b_09c_euc2Prod_fst_snd (F_in z)).symm
        rw [hpimg_eq]
        exact Set.disjoint_left.mp hCor_disj ⟨p_img, ⟨hF_u.1, hF_u.2, hF_v_th⟩, rfl⟩
      · push Not at h25
        by_cases h29 : ‖euc4FstCLM z‖ ≤ 29 / 32
        · -- Zone 3 (`25/32 < ‖x‖ ≤ 29/32`): fiber-expansion annulus in `C_opp` vertical `τ`-slab!
          rw [hFloc_in z (by linarith only [h29])]
          dsimp only [F_in]
          rw [r2b_09c_Fin_eq_A_par_shrink isB sgn_y sgn r_near c_Lam φ o_y ρ_y τ s c₀ δ_t σ_tiny ε_t1 h25.le]
          set q_C : Euc4 := euc2ProdToEuc4
            (swarmPuncDiskDiffeo2D.toEquiv.symm (childA_H2D r_near c_Lam φ (euc4FstCLM z)),
             WithLp.toLp 2 ![8 * τ, 8 * s] +
               childA_sigmaProf σ_tiny 1 ‖euc4FstCLM z‖ • r2b_09b_wInOff ε_t1 sgn (euc4SndCLM z))
          have hqC_fst : ‖euc4FstCLM q_C‖ = childA_rhoRad r_near c_Lam ‖euc4FstCLM z‖ := by
            dsimp only [q_C]; rw [r2b_09c_fst_euc2Prod]
            have h1 : ‖swarmPuncDiskDiffeo2D.toEquiv (swarmPuncDiskDiffeo2D.toEquiv.symm
                (childA_H2D r_near c_Lam φ (euc4FstCLM z)))‖ = ‖childA_H2D r_near c_Lam φ (euc4FstCLM z)‖ := by
              rw [swarmPuncDiskDiffeo2D.toEquiv.apply_symm_apply]
            rw [norm_swarmPuncDiskDiffeo2D] at h1
            rw [h1, norm_childA_H2D hrn_34 hrn_lt1 hcLam_pos hcLam_le1m (by linarith only [h29])]
          have hqC_gt : r_near < ‖euc4FstCLM q_C‖ := by
            rw [hqC_fst]
            exact (childA_rhoRad_at_19_32 r_near c_Lam).symm.trans_lt
              (childA_rhoRad_strictMono hrn_34 hrn_lt1 hcLam_pos hcLam_le1m hx19)
          have hqC_le : ‖euc4FstCLM q_C‖ ≤ 1 - c_Lam / 64 := by
            rw [hqC_fst]
            have h1 := (childA_rhoRad_strictMono hrn_34 hrn_lt1 hcLam_pos hcLam_le1m).monotone h29
            rw [childA_rhoRad_eq_lam (r := 29 / 32) (by norm_num) (by norm_num),
              childA_lam_linear (c_Lam := c_Lam) (r := 29 / 32) (by norm_num)] at h1
            linarith only [h1, hcLam_pos]
          have hσb := childA_sigmaProf_bounds hσ0 hσ1 ‖euc4FstCLM z‖
          have hwC := hwC_bounds (lt_of_lt_of_le hσ0 hσb.1) hσb.2 hzKH.2
          have hqC_snd : euc4SndCLM q_C = WithLp.toLp 2 ![8 * τ, 8 * s] +
              childA_sigmaProf σ_tiny 1 ‖euc4FstCLM z‖ • r2b_09b_wInOff ε_t1 sgn (euc4SndCLM z) := by
            dsimp only [q_C]; exact r2b_09c_snd_euc2Prod _ _
          have hcol : M_opp.disc.extMap (childA_A_par sgn_y o_y ρ_y q_C) = (G.C y_opp).disc.extMap q_C :=
            r2b_09c_C_opp_extMap_eq_M_opp_A_par sep G y (q := q_C)
              (hrn_b.1.trans hqC_gt.le) (by linarith only [hqC_le, hcLam_pos])
              (by rw [hqC_snd]; linarith only [hwC.1])
          rw [hcol]
          exact Spec.hVerticalSlab_clear_body x j q_C hqC_gt (by linarith only [hqC_le, hcLam_pos])
            (by rw [hqC_snd]; exact hwC.1)
            (by rw [hqC_snd]; exact lt_of_le_of_lt hwC.2 hδτ_gt)
            (Or.inl hqC_le)
        · -- Zone 4 (`29/32 < ‖x‖ < 1`): straightened collar entry in `C_opp` vertical `τ`-slab!
          push Not at h29
          rw [hFloc_out z h29]
          dsimp only [F_out]
          have hQb := B.hQ_bounds z h29.le hzKH.1 hzKH.2
          have hcol : M_opp.disc.extMap (childA_A_par sgn_y o_y ρ_y (Q z)) = (G.C y_opp).disc.extMap (Q z) :=
            r2b_09c_C_opp_extMap_eq_M_opp_A_par sep G y (q := Q z)
              (hrn_b.1.trans hQb.1.le) hQb.2.1.le (by linarith only [hQb.2.2.1])
          rw [hcol]
          have hτ_slab : |(euc4SndCLM (Q z)) 0 - 8 * τ| < δ_τ := by
            have hdiff1 : |(euc4SndCLM (Q z)) 0 - (childA_wIn τ s ε_t1 sgn (euc4SndCLM z)) 0| <
                (δ_τ - 8 * ε_t1) / 2 := by
              have h1 : ‖euc4SndCLM (Q z) - childA_wIn τ s ε_t1 sgn (euc4SndCLM z)‖ < (δ_τ - 8 * ε_t1) / 2 := by
                have h2 := hQb.2.2.2.1
                have h3 : ‖euc4SndCLM (Q z - r2b_09b_prodEntryMap τ φ s ε_t1 sgn c_Lam z)‖ ≤
                    ‖Q z - r2b_09b_prodEntryMap τ φ s ε_t1 sgn c_Lam z‖ := by
                  have hsq : ‖Q z - r2b_09b_prodEntryMap τ φ s ε_t1 sgn c_Lam z‖ ^ 2 =
                      ‖euc4FstCLM (Q z - r2b_09b_prodEntryMap τ φ s ε_t1 sgn c_Lam z)‖ ^ 2 +
                      ‖euc4SndCLM (Q z - r2b_09b_prodEntryMap τ φ s ε_t1 sgn c_Lam z)‖ ^ 2 := by
                    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
                      Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
                    simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
                      euc4ToEuc2Prod, mkEuc2, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
                    ring
                  nlinarith only [hsq, norm_nonneg (Q z - r2b_09b_prodEntryMap τ φ s ε_t1 sgn c_Lam z),
                    norm_nonneg (euc4SndCLM (Q z - r2b_09b_prodEntryMap τ φ s ε_t1 sgn c_Lam z)),
                    sq_nonneg ‖euc4FstCLM (Q z - r2b_09b_prodEntryMap τ φ s ε_t1 sgn c_Lam z)‖]
                rw [map_sub] at h3
                have hPs : euc4SndCLM (r2b_09b_prodEntryMap τ φ s ε_t1 sgn c_Lam z) =
                    childA_wIn τ s ε_t1 sgn (euc4SndCLM z) := r2b_09c_snd_euc2Prod _ _
                rw [hPs] at h3
                exact h3.trans_lt h2
              have h0 : |(euc4SndCLM (Q z) - childA_wIn τ s ε_t1 sgn (euc4SndCLM z)) 0| ≤
                  ‖euc4SndCLM (Q z) - childA_wIn τ s ε_t1 sgn (euc4SndCLM z)‖ :=
                Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ 0
              exact h0.trans_lt h1
            have hdiff2 : |(childA_wIn τ s ε_t1 sgn (euc4SndCLM z)) 0 - 8 * τ| ≤ 8 * ε_t1 := by
              rw [childA_wIn_apply0]
              have heq : 8 * (τ + ε_t1 * (if !sgn then Real.sin ((1 / 8 : ℝ) * (euc4SndCLM z) 1)
                  else -Real.sin ((1 / 8 : ℝ) * (euc4SndCLM z) 1))) - 8 * τ =
                  8 * ε_t1 * (if !sgn then Real.sin ((1 / 8 : ℝ) * (euc4SndCLM z) 1)
                    else -Real.sin ((1 / 8 : ℝ) * (euc4SndCLM z) 1)) := by ring
              rw [heq, abs_mul, abs_of_pos (by have := hp.hεt1_pos; linarith only [this] : 0 < 8 * ε_t1)]
              have h1 : |if !sgn then Real.sin ((1 / 8 : ℝ) * (euc4SndCLM z) 1)
                  else -Real.sin ((1 / 8 : ℝ) * (euc4SndCLM z) 1)| ≤ 1 := by
                split_ifs <;> simpa [abs_neg] using Real.abs_sin_le_one _
              nlinarith only [h1, hp.hεt1_pos]
            have htri := abs_add_le
              ((euc4SndCLM (Q z)) 0 - (childA_wIn τ s ε_t1 sgn (euc4SndCLM z)) 0)
              ((childA_wIn τ s ε_t1 sgn (euc4SndCLM z)) 0 - 8 * τ)
            rw [sub_add_sub_cancel] at htri
            linarith only [htri, hdiff1, hdiff2, hδτ_gt]
          have hcase : ‖euc4FstCLM (Q z)‖ ≤ 1 - c_Lam / 64 ∨
              (Q z ∈ (S.tr_opp y).W_col ∧
                (S.tr_opp y).H (Q z) ∉
                  s2bShellPinched isB τ φ s ε_s ε_t0 ε_t1 sgn '' swarmFullThickTorus4D) := by
            by_cases h59 : 59 / 64 ≤ ‖euc4FstCLM z‖
            · exact Or.inr ((hQb.2.2.2.2 hx1).1 h59)
            · exact Or.inl ((hQb.2.2.2.2 hx1).2 (le_of_not_ge h59))
          exact Spec.hVerticalSlab_clear_body x j (Q z) hQb.1 hQb.2.1 hQb.2.2.1 hτ_slab hcase
  }⟩

/-- **Unconditional Concrete `Sub2.5` `ChildA` Closure (`r2b_09c_sub25_childA_concrete_uncond`, `k = 0`)**:
Plugs `r2b_09c_childA_modelTaper_of_specV2` directly into our compiled `r2b_08c_childA_piece2_uncond`
to construct literal `Extra05ESub25ChildAData Body` for EVERY concrete Stage-2 body family carrying
`R2BSub25ChildAShellSpecV2 Body`, with ZERO remaining sublemmas (`k = 0`)! -/
theorem r2b_09c_sub25_childA_concrete_uncond
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
    (hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hS1_clear : P1AStage4Stage1Clear ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep))
    (Body : Extra05ESub25BodyData G)
    (Spec : R2BSub25ChildAShellSpecV2 Body) :
    Nonempty (Extra05ESub25ChildAData Body) :=
  r2b_08c_childA_piece2_uncond (fun _ => le_rfl) Qv hLift hFull outCaps probe hε hεA S1 hS1_clear
    sep G Body Spec.toV1
    (fun x j _δt _δw hδt0 hδt_lt hδw0 hδw_le =>
      r2b_09c_childA_modelTaper_of_specV2 Spec x j hδt0 hδt_lt hδw0 hδw_le)

/-- `Sub25Seal_01` concrete body-certificate family for `R2BSub25ChildAShellSpecV2`. -/
abbrev r2bSub25ChildASpecV2Family : Sub25SealBodySpecFamily :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Body => R2BSub25ChildAShellSpecV2 Body

/-- **Unconditional `Sub25SealConcreteChildAFactory` on `r2bSub25ChildASpecV2Family` (`k = 0`)**:
Plugs straight into `Sub25Seal_01.sub25Seal_v3_of_concreteSpec` and `Frontier_Swarm_V11`! -/
theorem r2b_09c_sub25Seal_concreteChildAFactory_v2 :
    Sub25SealConcreteChildAFactory r2bSub25ChildASpecV2Family := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull outCaps probe ε hε hεA S1 hClear sep G _ Body Spec
  exact r2b_09c_sub25_childA_concrete_uncond Qv hLift hFull outCaps probe hε hεA S1 hClear.1 sep G Body Spec

/-- **Joint `Sub25Seal_01` Top-Down Assembly with `ChildA` Unconditionally Closed (`k_ChildA = 0`)**:
For ANY body-certificate family `Spec` equipped with a projection to `R2BSub25ChildAShellSpecV2`,
literal untouched `V0Sub2_5_Stage2GropeResolution_V3` reduces to ONLY `hBody` and `hChildB`! -/
theorem r2b_09c_sub25Seal_v3_of_body_and_childB_with_childAV2
    {Spec : Sub25SealBodySpecFamily}
    (hProjA : ∀ η_fill {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {K : Set M} {ι : Type}
      {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
      (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
      (hLift : SwarmCliffordModelLiftEq_v5 Qv)
      (outCaps : Sub24OutwardCaps Qv hLift)
      (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
      (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
      (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
        (extra05E_sub25_initCap sep) P.orient
        (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep))
      (Body : Extra05ESub25BodyData G),
      Spec η_fill Qv hLift outCaps S1 sep G Body → R2BSub25ChildAShellSpecV2 Body)
    (hBody : Sub25SealConcreteBodyFactory Spec)
    (hChildB : Sub25SealConcreteChildBFactory Spec) :
    V0Sub2_5_Stage2GropeResolution_V3 :=
  sub25Seal_v3_of_concreteSpec hBody
    (by
      intro η_fill M _ _ _ _ r K ι P Qv hLift hFull outCaps probe ε hε hεA S1 hClear sep G Sel Body hSpec
      exact r2b_09c_sub25Seal_concreteChildAFactory_v2 η_fill Qv hLift hFull outCaps probe hε hεA S1 hClear sep G Sel
        Body (hProjA η_fill Qv hLift outCaps S1 sep G Body hSpec))
    hChildB

end ConcreteChildAClosure

#print axioms Poincare4DModern.Core.r2b_09c_Fin_bijective_fderiv
#print axioms Poincare4DModern.Core.r2b_09c_exists_global_extension
#print axioms Poincare4DModern.Core.r2b_09c_C_opp_extMap_eq_M_opp_A_par
#print axioms Poincare4DModern.Core.r2b_09c_exists_entry_bundle_threshold
#print axioms Poincare4DModern.Core.r2b_09c_childA_modelTaper_of_specV2
#print axioms Poincare4DModern.Core.r2b_09c_sub25_childA_concrete_uncond
#print axioms Poincare4DModern.Core.r2b_09c_sub25Seal_concreteChildAFactory_v2
#print axioms Poincare4DModern.Core.r2b_09c_sub25Seal_v3_of_body_and_childB_with_childAV2

end Poincare4DModern.Core
