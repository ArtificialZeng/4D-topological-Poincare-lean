import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18SmoothSurgeryCore4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Smooth 4D Surgery Operations: Multi-Puncture Grope Gluing, Linking Annuli, Tubing, Contraction & Generic Perturbation
(`BKKPR17_18SmoothSurgeryOps4D`)

Completes Part 1 of Pillar 1B (building on `.olean`-cached `BKKPR17_18SmoothSurgeryCore4D`):
- **Section 2.1**: Global-injectivity seam gluing (`glueSmooth4DAlongSeamWithInner_injOn`), rotated
  parallel sub-gropes (`SmoothModelGrope4D.subGropeRot`), and multi-puncture height-`(a+1)` grope
  attachment (`attachHeightAGropesToBase`).
- **Section 2.2**: Normal-fiber torus shrinking (`SmoothModelSurfaceStage4D.shrinkTorusFiber`),
  inward radial collars, and BKKPR Fig. 17.2 punctured sphere-like grope `T_minus`
  (`puncturedSphereLikeGrope`).
- **Section 2.3**: Smooth 4D curve-of-revolution tubing along embedded guiding arcs
  (`tubeOfCurve2D`, `smooth_cap_tube_into_gropes`, `smooth_cap_tube_into_sphere`).
- **Section 2.4**: Smooth 4D symmetric contraction + BKKPR Fig. 15.8 push-off
  (`smooth_symmetric_contraction_height1`, `smooth_symmetric_contraction_heightH`).
- **Section 2.5**: Smooth generic transverse perturbation of finite cap & sphere families rel
  boundary collars (`smooth_caps_generic_transverse_rel_bdry`).
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer Poincare4DModern.Decomposition
open scoped Topology unitInterval Manifold ContDiff BigOperators

/-! ## Section 2.1 — Globally Injective Seam Gluing, Rotated Sub-Gropes & Multi-Puncture Attachment -/

section GlobalInjSeamGluingAndMultiPuncture

/-- Radial derivative of `collarLinMap Λ` along `collarRadUnit z` at `‖(euc4ToEuc2Prod z).1‖ = 1`
equals `Λ • collarRadUnit z`. -/
lemma fderiv_collarLinMap_radUnit (Λ : ℝ) {z : Euc4} (hz1 : ‖(euc4ToEuc2Prod z).1‖ = 1) :
    fderiv ℝ (collarLinMap Λ) z (collarRadUnit z) = Λ • collarRadUnit z := by
  let u := (euc4ToEuc2Prod z).1
  let v := (euc4ToEuc2Prod z).2
  let γ : ℝ → Euc4 := fun t => z + t • collarRadUnit z
  have hγ0 : γ 0 = z := by simp [γ]
  have hγ_d : HasDerivAt γ (collarRadUnit z) 0 := by
    simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const (collarRadUnit z)).const_add z
  have hγ_eq : ∀ t : ℝ, γ t = euc2ProdToEuc4 ((1 + t) • u, v) := fun t => by
    have h1 : collarRadUnit z = euc2ProdToEuc4 (u, 0) := by
      simp [collarRadUnit, u, hz1]
    rw [show γ t = z + t • euc2ProdToEuc4 (u, 0) by simp [γ, h1]]
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z]
    change euc2ProdToEuc4CLM (u, v) + t • euc2ProdToEuc4CLM (u, 0) = euc2ProdToEuc4CLM ((1 + t) • u, v)
    rw [← map_smul, ← map_add]
    congr 1; apply Prod.ext
    · simp [add_smul]
    · simp
  have hcomp_ev : (collarLinMap Λ ∘ γ) =ᶠ[𝓝 (0 : ℝ)] fun t => z + (Λ * t) • collarRadUnit z := by
    filter_upwards [Ioo_mem_nhds (by norm_num : -(1 / 2 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
    have ht_pos : 0 < 1 + t := by linarith [ht.1]
    have hu_norm : ‖u‖ = 1 := hz1
    simp only [Function.comp_def, hγ_eq t, collarLinMap, euc4ToEuc2Prod_euc2ProdToEuc4,
      norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, hu_norm, mul_one]
    have hcoeff : (1 - Λ * (1 - (1 + t))) * (1 + t)⁻¹ * (1 + t) = 1 + Λ * t := by
      field_simp [ht_pos.ne']; ring
    rw [smul_smul, hcoeff]
    have h1 : collarRadUnit z = euc2ProdToEuc4 (u, 0) := by simp [collarRadUnit, u, hz1]
    rw [h1, ← euc2ProdToEuc4_euc4ToEuc2Prod z]
    change euc2ProdToEuc4CLM ((1 + Λ * t) • u, v) = euc2ProdToEuc4CLM (u, v) + (Λ * t) • euc2ProdToEuc4CLM (u, 0)
    rw [← map_smul, ← map_add]
    congr 1; apply Prod.ext
    · simp [add_smul]
    · simp
  have hL_cd : ContDiffAt ℝ ∞ (collarLinMap Λ) z := by
    have hnorm : ContDiffAt ℝ ∞ (fun x : Euc4 => ‖(euc4ToEuc2Prod x).1‖) z :=
      (contDiffAt_norm ℝ (norm_ne_zero_iff.mp (by rw [hz1]; norm_num))).comp z euc4FstCLM.contDiff.contDiffAt
    have hcoef : ContDiffAt ℝ ∞ (fun x : Euc4 => (1 - Λ * (1 - ‖(euc4ToEuc2Prod x).1‖)) * ‖(euc4ToEuc2Prod x).1‖⁻¹) z :=
      (contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_const.sub hnorm))).mul
        (hnorm.inv (by rw [hz1]; norm_num))
    exact euc2ProdToEuc4CLM.contDiff.contDiffAt.comp z
      ((hcoef.smul euc4FstCLM.contDiff.contDiffAt).prodMk euc4SndCLM.contDiff.contDiffAt)
  have h1 : HasDerivAt (collarLinMap Λ ∘ γ) (fderiv ℝ (collarLinMap Λ) z (collarRadUnit z)) 0 := by
    have hfd : HasFDerivAt (collarLinMap Λ) (fderiv ℝ (collarLinMap Λ) z) (γ 0) := by
      rw [hγ0]; exact (hL_cd.differentiableAt (by simp)).hasFDerivAt
    exact hfd.comp_hasDerivAt 0 hγ_d
  have h2 : HasDerivAt (fun t : ℝ => z + (Λ * t) • collarRadUnit z) (Λ • collarRadUnit z) 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).const_mul Λ).smul_const (collarRadUnit z)).const_add z
    simpa [mul_one] using h
  exact h1.unique (h2.congr_of_eventuallyEq hcomp_ev)

/-- First-order quadratic Taylor remainder bound on any closed ball inside an open `C^∞` domain:
if `‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M2` on `closedBall w R ⊆ U`, then for all `y ∈ closedBall w R`,
`‖f y - f w - fderiv ℝ f w (y - w)‖ ≤ M2 * ‖y - w‖ ^ 2`. -/
lemma quadratic_taylor_rem_euc4 {U : Set Euc4} {f : Euc4 → Euc4} {w y : Euc4} {R M2 : ℝ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hM2 : 0 ≤ M2)
    (hball : Metric.closedBall w R ⊆ U) (hy : y ∈ Metric.closedBall w R)
    (hbd2 : ∀ x ∈ Metric.closedBall w R, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M2) :
    ‖f y - f w - fderiv ℝ f w (y - w)‖ ≤ M2 * ‖y - w‖ ^ 2 := by
  let r : ℝ := ‖y - w‖
  have hr_le : r ≤ R := by simpa [r, Metric.mem_closedBall, dist_eq_norm] using hy
  let g : Euc4 → Euc4 := fun x => f x - fderiv ℝ f w x
  have hconv : Convex ℝ (Metric.closedBall w r) := convex_closedBall w r
  have hsub_R : Metric.closedBall w r ⊆ Metric.closedBall w R := Metric.closedBall_subset_closedBall hr_le
  have hsub_U : Metric.closedBall w r ⊆ U := hsub_R.trans hball
  have hfd_cd : ContDiffOn ℝ ∞ (fderiv ℝ f) U :=
    hf.fderiv_of_isOpen hU (by simp)
  have hg_diff : ∀ x ∈ Metric.closedBall w r, DifferentiableAt ℝ g x := fun x hx =>
    ((hf.contDiffAt (hU.mem_nhds (hsub_U hx))).differentiableAt (by simp)).sub
      (fderiv ℝ f w).differentiableAt
  have hdg_le : ∀ x ∈ Metric.closedBall w r, ‖fderiv ℝ g x‖ ≤ M2 * r := by
    intro x hx
    have hxg : HasFDerivAt g (fderiv ℝ f x - fderiv ℝ f w) x :=
      ((hf.contDiffAt (hU.mem_nhds (hsub_U hx))).differentiableAt (by simp)).hasFDerivAt.sub
        (fderiv ℝ f w).hasFDerivAt
    rw [hxg.fderiv]
    have hlip := hconv.norm_image_sub_le_of_norm_fderiv_le
      (f := fderiv ℝ f) (C := M2)
      (fun z hz => ((hfd_cd.contDiffAt (hU.mem_nhds (hsub_U hz))).differentiableAt (by simp)))
      (fun z hz => hbd2 z (hsub_R hz))
      (Metric.mem_closedBall_self (norm_nonneg _)) hx
    have hxw : ‖x - w‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    exact hlip.trans (mul_le_mul_of_nonneg_left hxw hM2)
  have hy_mem : y ∈ Metric.closedBall w r := by simp [r, Metric.mem_closedBall, dist_eq_norm]
  have hres := hconv.norm_image_sub_le_of_norm_fderiv_le hg_diff hdg_le
    (Metric.mem_closedBall_self (norm_nonneg _)) hy_mem
  have heq : g y - g w = f y - f w - fderiv ℝ f w (y - w) := by
    dsimp only [g]; rw [map_sub]; abel
  rw [heq] at hres
  simpa [r, sq, mul_assoc] using hres

set_option maxHeartbeats 1600000 in
/-- **Globally Injective 4D Smooth Seam-Gluing Theorem (`glueSmooth4DAlongSeamWithInner_injOn`)**:
Upgrades `glueSmooth4DAlongSeamWithInner` with global injectivity `Set.InjOn F_glue (K_in ∪ K_out)`
whenever `F_in` is injective on a compact `K_in ⊆ Uin` containing `{r_in ≤ ‖u‖ ≤ 1 ∧ ‖v‖ ≤ ρ}`
and `F_in '' (K_in ∩ {‖u‖ < 1})` is disjoint from `F_out '' K_out`! -/
theorem glueSmooth4DAlongSeamWithInner_injOn
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {Uout Uin K_in : Set Euc4} {Vseam : Set M} {F_out F_in : Euc4 → M} {r_in ε₀ ρ : ℝ}
    (hrin_le : r_in ≤ 1 / 2)
    (hε₀ : 0 < ε₀) (hε₀_le : ε₀ ≤ 1 / 2) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hUout_open : IsOpen Uout) (hUin_open : IsOpen Uin) (hVseam_open : IsOpen Vseam)
    (hKin_cpt : IsCompact K_in) (hKin_sub : K_in ⊆ Uin)
    (hKin_le1 : ∀ z ∈ K_in, ‖(euc4ToEuc2Prod z).1‖ ≤ 1)
    (hKin_v : ∀ z ∈ K_in, ‖(euc4ToEuc2Prod z).2‖ ≤ ρ)
    (hKin_collar : {z : Euc4 | r_in ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ ρ} ⊆ K_in)
    (hOut_sub : {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + ε₀ ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ ρ} ⊆ Uout)
    (hFout_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_out Uout)
    (hFout_bij : ∀ z ∈ Uout, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_out z) ∘ F_out) z))
    (hFout_inj : Set.InjOn F_out {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + ε₀ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ})
    (hFin_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_in Uin)
    (hFin_bij : ∀ z ∈ Uin, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_in z) ∘ F_in) z))
    (hFin_inj : Set.InjOn F_in K_in)
    (hAgree : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ ρ →
      F_in z = F_out z)
    (hDisj : Disjoint
      (F_in '' (K_in ∩ {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1}))
      (F_out '' {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + ε₀ ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ ρ}))
    (hSeam_in_V : F_out '' {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ = 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ} ⊆ Vseam) :
    ∃ (δ : ℝ) (W : Set Euc4) (F_glue : Euc4 → M),
      0 < δ ∧ δ ≤ 1 / 8 ∧ IsOpen W ∧
      (∀ z ∈ Uin, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - δ → z ∈ W) ∧
      (K_in ∪ {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + ε₀ ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ ρ}) ⊆ W ∧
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
      Set.InjOn F_glue (K_in ∪ {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
        ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + ε₀ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ}) := by
  classical
  let K_seam : Set Euc4 := {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ = 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ}
  let K_out : Set Euc4 := {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
    ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + ε₀ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ}
  have hKseam_sub_Kin : K_seam ⊆ K_in := fun z hz => hKin_collar ⟨by linarith [hz.1], hz.1.le, hz.2⟩
  have hKseam_sub_Kout : K_seam ⊆ K_out := fun z hz => ⟨hz.1.ge, by linarith [hz.1], hz.2⟩
  have hKseam_cpt : IsCompact K_seam := by
    have hcl : IsClosed K_seam :=
      (isClosed_eq (continuous_norm.comp euc4FstCLM.continuous) continuous_const).inter
        (isClosed_le (continuous_norm.comp euc4SndCLM.continuous) continuous_const)
    have hbd : Bornology.IsBounded K_seam :=
      (Metric.isBounded_closedBall (x := (0 : Euc4)) (r := 2 + ρ)).subset fun z hz => by
        rw [mem_closedBall_zero_iff]
        have hsq : ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
            EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp [euc4ToEuc2Prod]; ring
        nlinarith [norm_nonneg z, norm_nonneg (euc4ToEuc2Prod z).2, hz.1, hz.2]
    exact Metric.isCompact_of_isClosed_isBounded hcl hbd
  have hKseam_ne : K_seam.Nonempty := ⟨euc2ProdToEuc4 (torusBaseE0, 0), by
    simp [K_seam, euc4ToEuc2Prod_euc2ProdToEuc4, norm_torusBaseE0, hρ0.le]⟩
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
          simp [euc4ToEuc2Prod]; ring
        nlinarith [norm_nonneg z, norm_nonneg (euc4ToEuc2Prod z).1, norm_nonneg (euc4ToEuc2Prod z).2,
          hz.1, hz.2.1, hz.2.2]
    exact Metric.isCompact_of_isClosed_isBounded hcl hbd
  -- Step 1: Open diffeomorphism inverses for `F_out` on `K_out` and `F_in` on `K_in`:
  obtain ⟨W_out0, inv_out0, hWout0_open, hKout_Wout0, hWout0_Uout, hFout_inj_W0, hFWout0_open,
    hinv0_cd, hinv0_left, hinv0_right⟩ :=
    exists_open_diffeo_of_compact_injOn hUout_open hKout_cpt hOut_sub hFout_cd hFout_bij hFout_inj
  obtain ⟨W_in, inv_in, hWin_open, hKin_Win, hWin_Uin, hFin_inj_W, hFWin_open,
    hinvIn_cd, hinvIn_left, hinvIn_right⟩ :=
    exists_open_diffeo_of_compact_injOn hUin_open hKin_cpt hKin_sub hFin_cd hFin_bij hFin_inj
  -- Step 2: Check positive outward radial derivative of `T₀ = inv_out0 ∘ F_in` on `K_seam`:
  let U_T0 : Set Euc4 := (Uin ∩ W_out0) ∩ (Uin ∩ F_in ⁻¹' (F_out '' W_out0))
  have hUT0_open : IsOpen U_T0 :=
    (hUin_open.inter hWout0_open).inter (hFin_cd.continuousOn.isOpen_inter_preimage hUin_open hFWout0_open)
  have hKseam_UT0 : K_seam ⊆ U_T0 := fun z hz =>
    ⟨⟨hKin_sub (hKseam_sub_Kin hz), hKout_Wout0 (hKseam_sub_Kout hz)⟩,
      ⟨hKin_sub (hKseam_sub_Kin hz),
        by rw [mem_preimage, hAgree z hz.1 hz.2]; exact ⟨z, hKout_Wout0 (hKseam_sub_Kout hz), rfl⟩⟩⟩
  let T₀ : Euc4 → Euc4 := inv_out0 ∘ F_in
  have hT0_cd : ContDiffOn ℝ ∞ T₀ U_T0 :=
    contMDiffOn_iff_contDiffOn.mp
      (hinv0_cd.comp (hFin_cd.mono (Set.inter_subset_left.trans Set.inter_subset_left))
        (fun _ hz => hz.2.2))
  have hT0_id : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ ρ → T₀ z = z :=
    fun z h1 h2 => by
      change inv_out0 (F_in z) = z
      rw [hAgree z h1 h2, hinv0_left z (hKout_Wout0 (hKseam_sub_Kout ⟨h1, h2⟩))]
  have hT0_rad_pos : ∀ z ∈ K_seam,
      0 < inner ℝ (fderiv ℝ T₀ z (collarRadUnit z)) (collarRadUnit z) := by
    intro z hz
    have h1 := hz.1; have h2 := hz.2
    have hzUT0 : z ∈ U_T0 := hKseam_UT0 hz
    have her_norm : ‖collarRadUnit z‖ = 1 := norm_collarRadUnit (norm_ne_zero_iff.mp (by rw [h1]; norm_num))
    have hT0_bij : Function.Bijective (fderiv ℝ T₀ z) := by
      let e := chartAt Euc4 (F_in z)
      have hFin_src : F_in z ∈ e.source := mem_chart_source Euc4 (F_in z)
      have hT_ev : T₀ =ᶠ[𝓝 z] (inv_out0 ∘ e.symm) ∘ (e ∘ F_in) := by
        have hopen1 : IsOpen (U_T0 ∩ F_in ⁻¹' e.source) :=
          (hFin_cd.continuousOn.mono (Set.inter_subset_left.trans Set.inter_subset_left)).isOpen_inter_preimage
            hUT0_open e.open_source
        filter_upwards [hopen1.mem_nhds ⟨hzUT0, hFin_src⟩] with w hw
        change inv_out0 (F_in w) = inv_out0 (e.symm (e (F_in w)))
        rw [e.left_inv hw.2]
      have hFin_e_cd : ContDiffAt ℝ ∞ (e ∘ F_in) z := contMDiffAt_iff_contDiffAt.mp <|
        ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (e.open_source.mem_nhds hFin_src)).comp z (hFin_cd.contMDiffAt (hUin_open.mem_nhds hzUT0.1.1))
      have hinv_e_cd : ContDiffAt ℝ ∞ (inv_out0 ∘ e.symm) (e (F_in z)) := contMDiffAt_iff_contDiffAt.mp <|
        (hinv0_cd.contMDiffAt (hFWout0_open.mem_nhds (by rw [e.left_inv hFin_src]; exact hzUT0.2.2))).comp _
          ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            (e.open_target.mem_nhds (e.map_source hFin_src)))
      have hFout_e_cd : ContDiffAt ℝ ∞ (e ∘ F_out) z := contMDiffAt_iff_contDiffAt.mp <|
        ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (e.open_source.mem_nhds (by rwa [← hAgree z h1 h2]))).comp z
          (hFout_cd.contMDiffAt (hUout_open.mem_nhds (hOut_sub ⟨h1.ge, by linarith, h2⟩)))
      have hcomp_id : (inv_out0 ∘ e.symm) ∘ (e ∘ F_out) =ᶠ[𝓝 z] id := by
        have hopen1 : IsOpen (W_out0 ∩ F_out ⁻¹' e.source) :=
          (hFout_cd.continuousOn.mono hWout0_Uout).isOpen_inter_preimage hWout0_open e.open_source
        filter_upwards [hopen1.mem_nhds ⟨hKout_Wout0 (hKseam_sub_Kout hz),
          by rw [mem_preimage, ← hAgree z h1 h2]; exact hFin_src⟩] with w hw
        change inv_out0 (e.symm (e (F_out w))) = w
        rw [e.left_inv hw.2, hinv0_left w hw.1]
      have hfd_inv_bij : Function.Bijective (fderiv ℝ (inv_out0 ∘ e.symm) (e (F_in z))) := by
        have hinv_out_cd : ContDiffAt ℝ ∞ (inv_out0 ∘ e.symm) ((e ∘ F_out) z) := by
          change ContDiffAt ℝ ∞ (inv_out0 ∘ e.symm) (e (F_out z)); rwa [← hAgree z h1 h2]
        have hfd_comp : (fderiv ℝ (inv_out0 ∘ e.symm) ((e ∘ F_out) z)).comp (fderiv ℝ (e ∘ F_out) z) =
            ContinuousLinearMap.id ℝ Euc4 := by
          rw [← fderiv_comp z (hinv_out_cd.differentiableAt (by simp))
            (hFout_e_cd.differentiableAt (by simp)), hcomp_id.fderiv_eq, fderiv_id]
        change (fderiv ℝ (inv_out0 ∘ e.symm) (e (F_out z))).comp (fderiv ℝ (e ∘ F_out) z) =
            ContinuousLinearMap.id ℝ Euc4 at hfd_comp
        rw [← hAgree z h1 h2] at hfd_comp
        have hsurj : Function.Surjective (fderiv ℝ (inv_out0 ∘ e.symm) (e (F_in z))) := fun y =>
          ⟨fderiv ℝ (e ∘ F_out) z y, by simpa using congrArg (fun L : Euc4 →L[ℝ] Euc4 => L y) hfd_comp⟩
        exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hsurj, hsurj⟩
      rw [hT_ev.fderiv_eq, fderiv_comp z (hinv_e_cd.differentiableAt (by simp))
        (hFin_e_cd.differentiableAt (by simp))]
      exact hfd_inv_bij.comp (hFin_bij z hzUT0.1.1)
    have hr_ne : inner ℝ (fderiv ℝ T₀ z (collarRadUnit z)) (collarRadUnit z) ≠ 0 := by
      intro hr0
      have hfv := fderiv_eq_id_on_tangent_of_eq_id_on_S1xD2 hUT0_open hρ0 hKseam_UT0 hT0_cd hT0_id hz hr0
      have hEq : fderiv ℝ T₀ z (collarRadUnit z) = collarRadUnit z := hT0_bij.1 hfv
      rw [hEq, real_inner_self_eq_norm_sq, her_norm] at hr0; norm_num at hr0
    have hlt_rad : ∀ z' : Euc4, ‖(euc4ToEuc2Prod z').1‖ = 1 → ‖(euc4ToEuc2Prod z').2‖ < ρ →
        0 ≤ inner ℝ (fderiv ℝ T₀ z' (collarRadUnit z')) (collarRadUnit z') := by
      intro z' h1' h2'
      by_contra hneg'; push Not at hneg'
      have hz'K : z' ∈ K_seam := ⟨h1', h2'.le⟩
      have hz'UT0 : z' ∈ U_T0 := hKseam_UT0 hz'K
      have hγ_d : HasDerivAt (fun t : ℝ => z' - t • collarRadUnit z') (-collarRadUnit z') 0 := by
        have h := (hasDerivAt_const (0 : ℝ) z').sub ((hasDerivAt_id (0 : ℝ)).smul_const (collarRadUnit z'))
        exact (show (0 : Euc4) - (1 : ℝ) • collarRadUnit z' = -collarRadUnit z' by simp) ▸ h
      have hT_at : HasFDerivAt T₀ (fderiv ℝ T₀ z') (z' - (0 : ℝ) • collarRadUnit z') := by
        rw [zero_smul, sub_zero]
        exact ((hT0_cd.contDiffAt (hUT0_open.mem_nhds hz'UT0)).differentiableAt (by simp)).hasFDerivAt
      have hTγ_d : HasDerivAt (fun t : ℝ => T₀ (z' - t • collarRadUnit z'))
          (-(fderiv ℝ T₀ z' (collarRadUnit z'))) 0 :=
        (map_neg (fderiv ℝ T₀ z') (collarRadUnit z')) ▸ hT_at.comp_hasDerivAt 0 hγ_d
      let f_sq : ℝ → ℝ := fun t => ‖(euc4ToEuc2Prod (T₀ (z' - t • collarRadUnit z'))).1‖ ^ 2
      have hf_sq_d : HasDerivAt f_sq (-2 * inner ℝ (fderiv ℝ T₀ z' (collarRadUnit z')) (collarRadUnit z')) 0 := by
        have h1d := euc4FstCLM.hasFDerivAt.comp_hasDerivAt 0 hTγ_d
        have h2d := h1d.inner ℝ h1d
        rw [show (fun t => inner ℝ ((euc4FstCLM ∘ fun s => T₀ (z' - s • collarRadUnit z')) t)
            ((euc4FstCLM ∘ fun s => T₀ (z' - s • collarRadUnit z')) t)) = f_sq from
          funext fun t => real_inner_self_eq_norm_sq _] at h2d
        refine h2d.congr_deriv ?_
        have hTz' : T₀ z' = z' := hT0_id z' h1' h2'.le
        simp only [Function.comp_apply, zero_smul, sub_zero, hTz', ContinuousLinearMap.map_neg, euc4FstCLM,
          ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, inner_neg_left, inner_neg_right]
        have hin := inner_collarRadUnit z' (fderiv ℝ T₀ z' (collarRadUnit z'))
        simp only [h1', inv_one, one_smul] at hin
        rw [real_inner_comm (euc4ToEuc2Prod ((fderiv ℝ T₀ z') (collarRadUnit z'))).1 _, ← hin]; ring
      have hpos_d : 0 < -2 * inner ℝ (fderiv ℝ T₀ z' (collarRadUnit z')) (collarRadUnit z') := by linarith
      have hslope_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 1 < f_sq t := by
        filter_upwards [hf_sq_d.tendsto_slope_zero_right.eventually (Ioi_mem_nhds hpos_d),
          self_mem_nhdsWithin] with t ht ht0
        have hf0 : f_sq 0 = 1 := by simp [f_sq, hT0_id z' h1' h2'.le, h1']
        have hgt : 0 < t⁻¹ * (f_sq t - 1) := by simpa [smul_eq_mul, hf0] using ht
        have := mul_pos (show 0 < t from ht0) hgt
        rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt ht0), one_mul] at this
        linarith
      have hcont_Tγ : ContinuousAt (fun t : ℝ => T₀ (z' - t • collarRadUnit z')) 0 := hTγ_d.continuousAt
      have hmem_UT_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), z' - t • collarRadUnit z' ∈ U_T0 :=
        nhdsWithin_le_nhds (hγ_d.continuousAt.preimage_mem_nhds (by simpa using hUT0_open.mem_nhds hz'UT0))
      have hmem_v_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖(euc4ToEuc2Prod (T₀ (z' - t • collarRadUnit z'))).2‖ < ρ := by
        have hv_c : ContinuousAt (fun t : ℝ => ‖(euc4ToEuc2Prod (T₀ (z' - t • collarRadUnit z'))).2‖) 0 :=
          (continuous_norm.comp euc4SndCLM.continuous).continuousAt.comp hcont_Tγ
        exact nhdsWithin_le_nhds (hv_c.preimage_mem_nhds (t := Iio ρ) (by
          rw [zero_smul, sub_zero, hT0_id z' h1' h2'.le]; exact Iio_mem_nhds h2'))
      have hmem_u_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖(euc4ToEuc2Prod (T₀ (z' - t • collarRadUnit z'))).1‖ < 1 + ε₀ := by
        have hu_c : ContinuousAt (fun t : ℝ => ‖(euc4ToEuc2Prod (T₀ (z' - t • collarRadUnit z'))).1‖) 0 :=
          (continuous_norm.comp euc4FstCLM.continuous).continuousAt.comp hcont_Tγ
        exact nhdsWithin_le_nhds (hu_c.preimage_mem_nhds (t := Iio (1 + ε₀)) (by
          rw [zero_smul, sub_zero, hT0_id z' h1' h2'.le, h1']; exact Iio_mem_nhds (by linarith)))
      have ht_small : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 / 2 := nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
      have hall_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ 1 < f_sq t ∧
          z' - t • collarRadUnit z' ∈ U_T0 ∧
          ‖(euc4ToEuc2Prod (T₀ (z' - t • collarRadUnit z'))).2‖ < ρ ∧
          ‖(euc4ToEuc2Prod (T₀ (z' - t • collarRadUnit z'))).1‖ < 1 + ε₀ ∧ t < 1 / 2 := by
        filter_upwards [self_mem_nhdsWithin, hslope_ev, hmem_UT_ev, hmem_v_ev, hmem_u_ev, ht_small] with
          t ht0 hgt1 htUT htv htu ht1
        exact ⟨ht0, hgt1, htUT, htv, htu, ht1⟩
      obtain ⟨t, ht0, hgt1, htUT, htv, htu, ht1⟩ := hall_ev.exists
      have hzt_u_eq : ‖(euc4ToEuc2Prod (z' - t • collarRadUnit z')).1‖ = 1 - t := by
        have hEq : (euc4ToEuc2Prod (z' - t • collarRadUnit z')).1 = (1 - t) • (euc4ToEuc2Prod z').1 := by
          have her' : collarRadUnit z' = euc2ProdToEuc4 ((euc4ToEuc2Prod z').1, 0) := by simp [collarRadUnit, h1']
          rw [her']; ext i; fin_cases i <;> simp [euc4ToEuc2Prod, euc2ProdToEuc4, sub_mul]
        rw [hEq, norm_smul, Real.norm_eq_abs, h1', mul_one, abs_of_pos (by linarith [ht1])]
      have hzt_v_eq : (euc4ToEuc2Prod (z' - t • collarRadUnit z')).2 = (euc4ToEuc2Prod z').2 := by
        have her' : collarRadUnit z' = euc2ProdToEuc4 ((euc4ToEuc2Prod z').1, 0) := by simp [collarRadUnit, h1']
        rw [her']; ext i; fin_cases i <;> simp [euc4ToEuc2Prod, euc2ProdToEuc4]
      have hzt_in : z' - t • collarRadUnit z' ∈ K_in ∩ {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ < 1} :=
        ⟨hKin_collar ⟨by linarith [hzt_u_eq, ht1, hrin_le], by linarith [hzt_u_eq, ht0],
          by rw [hzt_v_eq]; exact h2'.le⟩, by rw [Set.mem_ofPred_eq, hzt_u_eq]; linarith [ht0]⟩
      have hTzt_out : T₀ (z' - t • collarRadUnit z') ∈ K_out :=
        ⟨by nlinarith [norm_nonneg (euc4ToEuc2Prod (T₀ (z' - t • collarRadUnit z'))).1, hgt1],
          htu.le, htv.le⟩
      have hEq_im : F_in (z' - t • collarRadUnit z') = F_out (T₀ (z' - t • collarRadUnit z')) :=
        (hinv0_right (F_in (z' - t • collarRadUnit z')) htUT.2.2).symm
      exact Set.disjoint_left.mp hDisj ⟨_, hzt_in, rfl⟩ ⟨_, hTzt_out, hEq_im.symm⟩
    have hr_nonneg : 0 ≤ inner ℝ (fderiv ℝ T₀ z (collarRadUnit z)) (collarRadUnit z) := by
      let zn : ℕ → Euc4 := fun n =>
        euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, (1 - 1 / ((n : ℝ) + 2)) • (euc4ToEuc2Prod z).2)
      have hzn_tend : Tendsto zn atTop (𝓝 z) := by
        have h10 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr fun n => by
            simp [Function.comp]; ring_nf
        have h2 : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) • (euc4ToEuc2Prod z).2) atTop
            (𝓝 (euc4ToEuc2Prod z).2) := by
          simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h10).smul (tendsto_const_nhds (x := (euc4ToEuc2Prod z).2))
        have h3 := (euc2ProdToEuc4CLM.continuous.tendsto _).comp
          ((tendsto_const_nhds (x := (euc4ToEuc2Prod z).1)).prodMk_nhds h2)
        rwa [show euc2ProdToEuc4CLM ((euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2) = z from euc2ProdToEuc4_euc4ToEuc2Prod z] at h3
      have hzn_nn : ∀ n : ℕ, 0 ≤ inner ℝ (fderiv ℝ T₀ (zn n) (collarRadUnit (zn n))) (collarRadUnit (zn n)) := fun n => by
        have hfac_pos : 0 < 1 - 1 / ((n : ℝ) + 2) := by
          have : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
          linarith
        have hfac_lt1 : 1 - 1 / ((n : ℝ) + 2) < 1 := by
          have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
          linarith
        refine hlt_rad (zn n) (by simp [zn, euc4ToEuc2Prod_euc2ProdToEuc4, h1]) ?_
        simp only [zn, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_of_pos hfac_pos]
        nlinarith [h2, norm_nonneg (euc4ToEuc2Prod z).2]
      have hfd_cont : ContinuousAt (fderiv ℝ T₀) z :=
        (hT0_cd.continuousOn_fderiv_of_isOpen hUT0_open (by simp)).continuousAt (hUT0_open.mem_nhds hzUT0)
      have her_eq_zn : ∀ n : ℕ, collarRadUnit (zn n) = collarRadUnit z := fun n => by
        simp [collarRadUnit, zn, euc4ToEuc2Prod_euc2ProdToEuc4]
      have hlim : Tendsto (fun n : ℕ => inner ℝ (fderiv ℝ T₀ (zn n) (collarRadUnit (zn n))) (collarRadUnit (zn n)))
          atTop (𝓝 (inner ℝ (fderiv ℝ T₀ z (collarRadUnit z)) (collarRadUnit z))) := by
        simp_rw [her_eq_zn]
        exact (((ContinuousLinearMap.apply ℝ Euc4 (collarRadUnit z)).continuous.tendsto _).comp
          (hfd_cont.tendsto.comp hzn_tend)).inner tendsto_const_nhds
      exact ge_of_tendsto hlim (Filter.Eventually.of_forall hzn_nn)
    exact lt_of_le_of_ne hr_nonneg (Ne.symm hr_ne)
  -- Step 3: Take `c_T = min_{K_seam} rad_deriv(T₀) > 0` and set `Λ₀ := min (c_T / 4) 1`!
  have hrad0_cont : ContinuousOn (fun z => inner ℝ (fderiv ℝ T₀ z (collarRadUnit z)) (collarRadUnit z)) K_seam := by
    have hfd_c := (hT0_cd.continuousOn_fderiv_of_isOpen hUT0_open (by simp)).mono hKseam_UT0
    have her_c : ContinuousOn collarRadUnit K_seam := by
      have hEq : Set.EqOn collarRadUnit (fun z => euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0)) K_seam :=
        fun z hz => by simp [collarRadUnit, hz.1]
      exact (euc2ProdToEuc4CLM.continuous.comp (euc4FstCLM.continuous.prodMk continuous_const)).continuousOn.congr hEq
    exact (hfd_c.clm_apply her_c).inner her_c
  obtain ⟨z_min, hz_min_K, hz_min⟩ := hKseam_cpt.exists_isMinOn hKseam_ne hrad0_cont
  let c_T : ℝ := inner ℝ (fderiv ℝ T₀ z_min (collarRadUnit z_min)) (collarRadUnit z_min)
  have hcT_pos : 0 < c_T := hT0_rad_pos z_min hz_min_K
  let Λ₀ : ℝ := min (c_T / 4) 1
  have hΛ₀_pos : 0 < Λ₀ := lt_min (by positivity) zero_lt_one
  have hΛ₀_le1 : Λ₀ ≤ 1 := min_le_right _ _
  have hΛ₀_le_c4 : Λ₀ ≤ c_T / 4 := min_le_left _ _
  -- Step 4: Precompose `F_out` with `outerCollarMap4D Λ₀ ε₀` to get `F_out'` whose seam transition `T`
  -- has outward radial derivative `≥ 4`, so `S = T⁻¹` has radial derivative `≤ 1/4`!
  let F_out' : Euc4 → M := F_out ∘ outerCollarMap4D Λ₀ ε₀
  let Uout' : Set Euc4 := {z : Euc4 | (1 / 2 : ℝ) < ‖(euc4ToEuc2Prod z).1‖} ∩ outerCollarMap4D Λ₀ ε₀ ⁻¹' Uout
  have hUout'_open : IsOpen Uout' :=
    (contDiffOn_outerCollarMap4D Λ₀ ε₀).continuousOn.isOpen_inter_preimage
      (isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)) hUout_open
  have hKout_maps_Kout : ∀ z ∈ K_out, outerCollarMap4D Λ₀ ε₀ z ∈ K_out := fun z hz => by
    have hge12 : (1 / 2 : ℝ) ≤ ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1]
    refine ⟨?_, ?_, ?_⟩
    · rw [norm_fst_outerCollarMap4D hΛ₀_pos hΛ₀_le1 hε₀ hge12]
      exact (outerCollarProfile_bounds hΛ₀_pos hΛ₀_le1 hε₀ hz.1 hz.2.1).1
    · rw [norm_fst_outerCollarMap4D hΛ₀_pos hΛ₀_le1 hε₀ hge12]
      exact (outerCollarProfile_bounds hΛ₀_pos hΛ₀_le1 hε₀ hz.1 hz.2.1).2
    · rw [snd_outerCollarMap4D]; exact hz.2.2
  have hKout_Uout' : K_out ⊆ Uout' := fun z hz =>
    ⟨by change (1 / 2 : ℝ) < ‖(euc4ToEuc2Prod z).1‖; linarith [hz.1], hOut_sub (hKout_maps_Kout z hz)⟩
  have hFout'_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_out' Uout' :=
    hFout_cd.comp ((contDiffOn_outerCollarMap4D Λ₀ ε₀).contMDiffOn.mono Set.inter_subset_left)
      (fun _ hz => hz.2)
  have hFout'_bij : ∀ z ∈ Uout', Function.Bijective (fderiv ℝ (chartAt Euc4 (F_out' z) ∘ F_out') z) := fun z hz => by
    have hcd1 : ContDiffAt ℝ ∞ (chartAt Euc4 (F_out (outerCollarMap4D Λ₀ ε₀ z)) ∘ F_out) (outerCollarMap4D Λ₀ ε₀ z) :=
      contMDiffAt_iff_contDiffAt.mp <|
        ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
          (hFout_cd.contMDiffAt (hUout_open.mem_nhds hz.2))
    have hcd2 : ContDiffAt ℝ ∞ (outerCollarMap4D Λ₀ ε₀) z :=
      (contDiffOn_outerCollarMap4D Λ₀ ε₀).contDiffAt
        ((isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)).mem_nhds hz.1)
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (F_out (outerCollarMap4D Λ₀ ε₀ z)) ∘ F_out) ∘
      outerCollarMap4D Λ₀ ε₀) z)
    rw [fderiv_comp z (hcd1.differentiableAt (by simp)) (hcd2.differentiableAt (by simp))]
    exact (hFout_bij _ hz.2).comp (outerCollarMap4D_bijective_fderiv hΛ₀_pos hΛ₀_le1 hε₀ hz.1)
  have hFout'_inj : Set.InjOn F_out' K_out := fun z₁ hz₁ z₂ hz₂ hEq =>
    outerCollarMap4D_injOn hΛ₀_pos hΛ₀_le1 hε₀
      (show (1 / 2 : ℝ) ≤ ‖(euc4ToEuc2Prod z₁).1‖ by linarith [hz₁.1])
      (show (1 / 2 : ℝ) ≤ ‖(euc4ToEuc2Prod z₂).1‖ by linarith [hz₂.1])
      (hFout_inj (hKout_maps_Kout z₁ hz₁) (hKout_maps_Kout z₂ hz₂) hEq)
  obtain ⟨W_out, inv_out, hWout_open, hKout_Wout, hWout_Uout', hFout'_inj_W, hFWout_open,
    hinvOut_cd, hinvOut_left, hinvOut_right⟩ :=
    exists_open_diffeo_of_compact_injOn hUout'_open hKout_cpt hKout_Uout' hFout'_cd hFout'_bij hFout'_inj
  have hAgree' : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ ρ →
      F_in z = F_out' z := fun z h1 h2 => by
    change F_in z = F_out (outerCollarMap4D Λ₀ ε₀ z)
    rw [outerCollarMap4D_eq_collarLinMap hε₀ (by linarith),
      show collarLinMap Λ₀ z = z by simp [collarLinMap, h1, euc2ProdToEuc4_euc4ToEuc2Prod]]
    exact hAgree z h1 h2
  -- Step 5: Define `T := inv_out ∘ F_in` and `S := inv_in ∘ F_out'` on a common open neighborhood
  -- `U_TS` of `K_seam`, verify `inner (fderiv T z er) er ≥ 4` and `inner (fderiv S z er) er ≤ 1/4`!
  let W_seam : Set Euc4 := W_out ∩ F_out' ⁻¹' (Vseam ∩ (F_in '' W_in))
  have hWseam_open : IsOpen W_seam :=
    (hFout'_cd.continuousOn.mono hWout_Uout').isOpen_inter_preimage hWout_open (hVseam_open.inter hFWin_open)
  have hKseam_Wseam : K_seam ⊆ W_seam := fun z hz =>
    ⟨hKout_Wout (hKseam_sub_Kout hz),
      ⟨hSeam_in_V ⟨z, hz, by rw [← hAgree z hz.1 hz.2, hAgree' z hz.1 hz.2]⟩,
        ⟨z, hKin_Win (hKseam_sub_Kin hz), hAgree' z hz.1 hz.2⟩⟩⟩
  have hFWseam_open : IsOpen (F_out' '' W_seam) :=
    isOpen_image_of_contMDiffOn_bijective_fderiv hUout'_open hFout'_cd hFout'_bij
      hWseam_open (Set.inter_subset_left.trans hWout_Uout')
  let U_TS : Set Euc4 :=
    (W_in ∩ W_seam) ∩
    (W_in ∩ F_in ⁻¹' (F_out' '' W_seam)) ∩
    {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1 + ε₀ / 4} ∩
    (W_out ∩ outerCollarMap4D Λ₀ ε₀ ⁻¹' W_out0)
  have hUTS_open : IsOpen U_TS :=
    (((hWin_open.inter hWseam_open).inter
      ((hFin_cd.continuousOn.mono hWin_Uin).isOpen_inter_preimage hWin_open hFWseam_open)).inter
      (isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const)).inter
      (((contDiffOn_outerCollarMap4D Λ₀ ε₀).continuousOn.mono
        (hWout_Uout'.trans Set.inter_subset_left)).isOpen_inter_preimage hWout_open hWout0_open)
  have hKseam_UTS : K_seam ⊆ U_TS := fun z hz =>
    ⟨⟨⟨⟨hKin_Win (hKseam_sub_Kin hz), hKseam_Wseam hz⟩,
      ⟨hKin_Win (hKseam_sub_Kin hz),
        ⟨z, hKseam_Wseam hz, (hAgree' z hz.1 hz.2).symm⟩⟩⟩,
      by change ‖(euc4ToEuc2Prod z).1‖ < 1 + ε₀ / 4; linarith [hz.1]⟩,
      ⟨hKout_Wout (hKseam_sub_Kout hz), by
        rw [mem_preimage, outerCollarMap4D_eq_collarLinMap hε₀ (by linarith [hz.1]),
          show collarLinMap Λ₀ z = z by simp [collarLinMap, hz.1, euc2ProdToEuc4_euc4ToEuc2Prod]]
        exact hKout_Wout0 (hKseam_sub_Kout hz)⟩⟩
  let T : Euc4 → Euc4 := inv_out ∘ F_in
  let S : Euc4 → Euc4 := inv_in ∘ F_out'
  have hT_cd : ContDiffOn ℝ ∞ T U_TS :=
    contMDiffOn_iff_contDiffOn.mp
      (hinvOut_cd.comp (hFin_cd.mono ((Set.inter_subset_left.trans (Set.inter_subset_left.trans
        (Set.inter_subset_left.trans Set.inter_subset_left))).trans hWin_Uin))
        (fun _ hz => Set.image_mono Set.inter_subset_left hz.1.1.2.2))
  have hS_cd : ContDiffOn ℝ ∞ S U_TS :=
    contMDiffOn_iff_contDiffOn.mp
      (hinvIn_cd.comp (hFout'_cd.mono (Set.inter_subset_right.trans (Set.inter_subset_left.trans hWout_Uout')))
        (fun _ hz => hz.1.1.1.2.2.2))
  have hT_id : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ ρ → T z = z :=
    fun z h1 h2 => by change inv_out (F_in z) = z; rw [hAgree' z h1 h2, hinvOut_left z (hKout_Wout (hKseam_sub_Kout ⟨h1, h2⟩))]
  have hS_id : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ ρ → S z = z :=
    fun z h1 h2 => by change inv_in (F_out' z) = z; rw [← hAgree' z h1 h2, hinvIn_left z (hKin_Win (hKseam_sub_Kin ⟨h1, h2⟩))]
  have hT_rad_ge4 : ∀ z ∈ K_seam,
      4 ≤ inner ℝ (fderiv ℝ T z (collarRadUnit z)) (collarRadUnit z) := by
    intro z hz
    have hzUTS : z ∈ U_TS := hKseam_UTS hz
    have hcomp_ev : (collarLinMap Λ₀ ∘ T) =ᶠ[𝓝 z] T₀ := by
      have hO : IsOpen (U_TS ∩ T ⁻¹' U_TS) :=
        hT_cd.continuousOn.isOpen_inter_preimage hUTS_open hUTS_open
      filter_upwards [hO.mem_nhds ⟨hzUTS, by rw [mem_preimage, hT_id z hz.1 hz.2]; exact hzUTS⟩] with w hw
      have hTw_lt : ‖(euc4ToEuc2Prod (T w)).1‖ ≤ 1 + ε₀ / 4 := (show ‖(euc4ToEuc2Prod (T w)).1‖ < 1 + ε₀ / 4 from hw.2.1.2).le
      have hEq1 : outerCollarMap4D Λ₀ ε₀ (T w) = collarLinMap Λ₀ (T w) :=
        outerCollarMap4D_eq_collarLinMap hε₀ hTw_lt
      have hFout_eq : F_out (outerCollarMap4D Λ₀ ε₀ (T w)) = F_in w := by
        change F_out' (T w) = F_in w
        exact hinvOut_right (F_in w) (Set.image_mono Set.inter_subset_left hw.1.1.1.2.2)
      have h1 : outerCollarMap4D Λ₀ ε₀ (T w) = inv_out0 (F_in w) := by
        rw [← hFout_eq, hinv0_left _ hw.2.2.2]
      change collarLinMap Λ₀ (T w) = inv_out0 (F_in w)
      rw [← hEq1]; exact h1
    have hL_cd : ContDiffOn ℝ ∞ (collarLinMap Λ₀) U_TS := by
      refine (contDiffOn_outerCollarMap4D Λ₀ ε₀).mono
        (Set.inter_subset_right.trans (Set.inter_subset_left.trans (hWout_Uout'.trans Set.inter_subset_left))) |>.congr ?_
      intro w hw
      exact (outerCollarMap4D_eq_collarLinMap hε₀ (show ‖(euc4ToEuc2Prod w).1‖ < 1 + ε₀ / 4 from hw.1.2).le).symm
    have hL_id : ∀ x : Euc4, ‖(euc4ToEuc2Prod x).1‖ = 1 → ‖(euc4ToEuc2Prod x).2‖ ≤ ρ → collarLinMap Λ₀ x = x :=
      fun x h1 _ => by simp [collarLinMap, h1, euc2ProdToEuc4_euc4ToEuc2Prod]
    have hfd_comp := fderiv_comp z
      ((hL_cd.contDiffAt (hUTS_open.mem_nhds (by rw [hT_id z hz.1 hz.2]; exact hzUTS))).differentiableAt (by simp))
      ((hT_cd.contDiffAt (hUTS_open.mem_nhds hzUTS)).differentiableAt (by simp))
    rw [hT_id z hz.1 hz.2, hcomp_ev.fderiv_eq] at hfd_comp
    let er := collarRadUnit z
    have her_norm : ‖er‖ = 1 := norm_collarRadUnit (norm_ne_zero_iff.mp (by rw [hz.1]; norm_num))
    let a : ℝ := inner ℝ (fderiv ℝ T z er) er
    let τ : Euc4 := fderiv ℝ T z er - a • er
    have hτ_perp : inner ℝ τ er = 0 := by
      dsimp only [τ, a]; rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, her_norm]; simp
    have hLτ : fderiv ℝ (collarLinMap Λ₀) z τ = τ :=
      fderiv_eq_id_on_tangent_of_eq_id_on_S1xD2 hUTS_open hρ0 hKseam_UTS hL_cd hL_id hz hτ_perp
    have hLer : fderiv ℝ (collarLinMap Λ₀) z er = Λ₀ • er := fderiv_collarLinMap_radUnit Λ₀ hz.1
    have hEval : fderiv ℝ T₀ z er = (Λ₀ * a) • er + τ := by
      have := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L er) hfd_comp
      simp only [ContinuousLinearMap.comp_apply] at this
      rw [this, show fderiv ℝ T z er = a • er + τ by dsimp only [τ]; abel,
        map_add, map_smul, hLer, hLτ, smul_smul, mul_comm a Λ₀]
    have hInner : inner ℝ (fderiv ℝ T₀ z er) er = Λ₀ * a := by
      rw [hEval, inner_add_left, inner_smul_left, hτ_perp, real_inner_self_eq_norm_sq, her_norm]; simp
    have hge_cT : c_T ≤ Λ₀ * a := by rw [← hInner]; exact hz_min hz
    have h4 : 4 * Λ₀ ≤ c_T := by linarith [hΛ₀_le_c4]
    nlinarith [hΛ₀_pos]
  have hS_rad_bounds : ∀ z ∈ K_seam,
      0 < inner ℝ (fderiv ℝ S z (collarRadUnit z)) (collarRadUnit z) ∧
      inner ℝ (fderiv ℝ S z (collarRadUnit z)) (collarRadUnit z) ≤ 1 / 4 := by
    intro z hz
    have hzUTS : z ∈ U_TS := hKseam_UTS hz
    have hST_ev : (S ∘ T) =ᶠ[𝓝 z] id := by
      have hO : IsOpen (U_TS ∩ T ⁻¹' U_TS) :=
        hT_cd.continuousOn.isOpen_inter_preimage hUTS_open hUTS_open
      filter_upwards [hO.mem_nhds ⟨hzUTS, by rw [mem_preimage, hT_id z hz.1 hz.2]; exact hzUTS⟩] with w hw
      change inv_in (F_out' (inv_out (F_in w))) = w
      rw [hinvOut_right _ (Set.image_mono Set.inter_subset_left hw.1.1.1.2.2), hinvIn_left _ hw.1.1.1.1.1]
    have hfd_comp := fderiv_comp z
      ((hS_cd.contDiffAt (hUTS_open.mem_nhds (by rw [hT_id z hz.1 hz.2]; exact hzUTS))).differentiableAt (by simp))
      ((hT_cd.contDiffAt (hUTS_open.mem_nhds hzUTS)).differentiableAt (by simp))
    rw [hT_id z hz.1 hz.2, hST_ev.fderiv_eq, fderiv_id] at hfd_comp
    let er := collarRadUnit z
    have her_norm : ‖er‖ = 1 := norm_collarRadUnit (norm_ne_zero_iff.mp (by rw [hz.1]; norm_num))
    let a : ℝ := inner ℝ (fderiv ℝ T z er) er
    have ha_ge4 : 4 ≤ a := hT_rad_ge4 z hz
    let τ : Euc4 := fderiv ℝ T z er - a • er
    have hτ_perp : inner ℝ τ er = 0 := by
      dsimp only [τ, a]; rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, her_norm]; simp
    have hSτ : fderiv ℝ S z τ = τ :=
      fderiv_eq_id_on_tangent_of_eq_id_on_S1xD2 hUTS_open hρ0 hKseam_UTS hS_cd hS_id hz hτ_perp
    have hEval : a • fderiv ℝ S z er + τ = er := by
      have := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L er) hfd_comp
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this
      rw [show fderiv ℝ T z er = a • er + τ by dsimp only [τ]; abel, map_add, map_smul, hSτ] at this
      exact this.symm
    have hProd : a * inner ℝ (fderiv ℝ S z er) er = 1 := by
      have := congrArg (fun x => inner ℝ x er) hEval
      rw [inner_add_left, inner_smul_left, hτ_perp, real_inner_self_eq_norm_sq, her_norm] at this
      simpa using this
    constructor <;> nlinarith
  -- Step 6: Uniform derivative & second-derivative bounds on a compact thickening `B_η ⊆ U_TS` of `K_seam`:
  obtain ⟨η, hη_pos, hη_sub⟩ : ∃ η > 0, {z : Euc4 | Metric.infDist z K_seam ≤ η} ⊆ U_TS := by
    by_cases hUc : U_TSᶜ.Nonempty
    · obtain ⟨x₀, hx₀K, hmin⟩ := hKseam_cpt.exists_isMinOn hKseam_ne (Metric.continuous_infDist_pt U_TSᶜ).continuousOn
      have hpos : 0 < Metric.infDist x₀ U_TSᶜ :=
        (hUTS_open.isClosed_compl.notMem_iff_infDist_pos hUc).mp (fun h => h (hKseam_UTS hx₀K))
      refine ⟨Metric.infDist x₀ U_TSᶜ / 2, half_pos hpos, fun z hz => ?_⟩
      by_contra hzU
      have hle : Metric.infDist z K_seam ≤ Metric.infDist x₀ U_TSᶜ / 2 := hz
      obtain ⟨w, hwK, hdw⟩ := hKseam_cpt.exists_isMinOn hKseam_ne
        (f := fun q : Euc4 => dist z q) (continuous_const.dist continuous_id).continuousOn
      have hzw : dist z w ≤ Metric.infDist x₀ U_TSᶜ / 2 := by
        have hEq : Metric.infDist z K_seam = dist z w :=
          le_antisymm (Metric.infDist_le_dist_of_mem hwK)
            ((Metric.le_infDist hKseam_ne).mpr fun q hq => hdw hq)
        linarith
      have hmin_w : Metric.infDist x₀ U_TSᶜ ≤ Metric.infDist w U_TSᶜ := hmin hwK
      have hw_le : Metric.infDist w U_TSᶜ ≤ dist w z := Metric.infDist_le_dist_of_mem (show z ∈ U_TSᶜ from hzU)
      rw [dist_comm] at hw_le; linarith
    · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hUc
      exact ⟨1, zero_lt_one, by simp [hUc]⟩
  let B_η : Set Euc4 := {z : Euc4 | Metric.infDist z K_seam ≤ η}
  have hBη_cpt : IsCompact B_η := by
    have hcl : IsClosed B_η := isClosed_le (Metric.continuous_infDist_pt K_seam) continuous_const
    have hbd : Bornology.IsBounded B_η :=
      (Metric.isBounded_closedBall (x := (0 : Euc4)) (r := 2 + ρ + η)).subset fun z hz => by
        rw [mem_closedBall_zero_iff]
        obtain ⟨w, hwK, hdw⟩ := hKseam_cpt.exists_isMinOn hKseam_ne
          (f := fun q : Euc4 => dist z q) (continuous_const.dist continuous_id).continuousOn
        have hzw : dist z w ≤ η := by
          have hEq : Metric.infDist z K_seam = dist z w :=
            le_antisymm (Metric.infDist_le_dist_of_mem hwK)
              ((Metric.le_infDist hKseam_ne).mpr fun q hq => hdw hq)
          have hz' : Metric.infDist z K_seam ≤ η := hz
          linarith
        have hw_norm : ‖w‖ ≤ 2 + ρ := by
          have hsq : ‖w‖ ^ 2 = ‖(euc4ToEuc2Prod w).1‖ ^ 2 + ‖(euc4ToEuc2Prod w).2‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
              EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
            simp [euc4ToEuc2Prod]; ring
          nlinarith [norm_nonneg w, norm_nonneg (euc4ToEuc2Prod w).2, hwK.1, hwK.2]
        have htri : ‖z‖ ≤ dist z w + ‖w‖ := by
          rw [dist_eq_norm]; simpa using norm_add_le (z - w) w
        linarith
    exact Metric.isCompact_of_isClosed_isBounded hcl hbd
  have hKseam_sub_Bη : K_seam ⊆ B_η := fun x hx => by
    change Metric.infDist x K_seam ≤ η
    rw [Metric.infDist_zero_of_mem hx]; exact hη_pos.le
  have hBη_ne : B_η.Nonempty := hKseam_ne.mono hKseam_sub_Bη
  have hfdT_cd : ContDiffOn ℝ ∞ (fderiv ℝ T) U_TS := hT_cd.fderiv_of_isOpen hUTS_open (by simp)
  have hfdS_cd : ContDiffOn ℝ ∞ (fderiv ℝ S) U_TS := hS_cd.fderiv_of_isOpen hUTS_open (by simp)
  obtain ⟨x1T, _, hM1T_max⟩ := hBη_cpt.exists_isMaxOn hBη_ne
    (continuous_norm.comp_continuousOn ((hfdT_cd.continuousOn).mono hη_sub))
  obtain ⟨x2T, _, hM2T_max⟩ := hBη_cpt.exists_isMaxOn hBη_ne
    (continuous_norm.comp_continuousOn ((hfdT_cd.continuousOn_fderiv_of_isOpen hUTS_open (by simp)).mono hη_sub))
  obtain ⟨x1S, _, hM1S_max⟩ := hBη_cpt.exists_isMaxOn hBη_ne
    (continuous_norm.comp_continuousOn ((hfdS_cd.continuousOn).mono hη_sub))
  obtain ⟨x2S, _, hM2S_max⟩ := hBη_cpt.exists_isMaxOn hBη_ne
    (continuous_norm.comp_continuousOn ((hfdS_cd.continuousOn_fderiv_of_isOpen hUTS_open (by simp)).mono hη_sub))
  let M1T : ℝ := ‖fderiv ℝ T x1T‖ + 1
  let M2T : ℝ := ‖fderiv ℝ (fderiv ℝ T) x2T‖ + 1
  let M1S : ℝ := ‖fderiv ℝ S x1S‖ + 1
  let M2S : ℝ := ‖fderiv ℝ (fderiv ℝ S) x2S‖ + 1
  have hM1T_pos : 0 < M1T := by positivity
  have hM2T_pos : 0 < M2T := by positivity
  have hM1S_pos : 0 < M1S := by positivity
  have hM2S_pos : 0 < M2S := by positivity
  let C1 : ℝ := M1T + 2
  have hC1_pos : 0 < C1 := by positivity
  let C_rem : ℝ := M1S * M2T + M2S * C1 ^ 2 + 1
  have hCrem_pos : 0 < C_rem := by positivity
  let δ_max : ℝ := min (η / (2 * C1)) (1 / (8 * C_rem))
  have hδmax_pos : 0 < δ_max := lt_min (by positivity) (by positivity)
  -- Step 7: Restrict `U_T` by `{1 - δ_max < ‖u‖}` and `B_η`, then invoke `exists_smooth_collar_blend_4d`!
  let U_blend : Set Euc4 := U_TS ∩ {z : Euc4 | 1 - δ_max < ‖(euc4ToEuc2Prod z).1‖}
  have hUblend_open : IsOpen U_blend :=
    hUTS_open.inter (isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous))
  have hKseam_Ublend : K_seam ⊆ U_blend := fun z hz =>
    ⟨hKseam_UTS hz, by change 1 - δ_max < ‖(euc4ToEuc2Prod z).1‖; linarith [hz.1, hδmax_pos]⟩
  obtain ⟨δ, Λ, hδ_pos, hδ_le8, hΛ_pos, hΛ_le, hTb_in, hTb_out,
    ⟨V_b, hVb_open, hA_Vb, hVb_Ub, hTb_cd, hTb_bij⟩, hTb_inj, hTb_maps, hTb_lt1⟩ :=
    exists_smooth_collar_blend_4d hUblend_open hρ0 hρ1 hKseam_Ublend
      (hT_cd.mono Set.inter_subset_left) hT_id (fun z h1 h2 => by
        have hrad := hT_rad_ge4 z ⟨h1, h2⟩
        have her : collarRadUnit z = euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0) := by simp [collarRadUnit, h1]
        rw [her] at hrad; linarith)
  have hδ_lt_max : δ < δ_max := by
    let z0 : Euc4 := euc2ProdToEuc4 ((1 - δ) • torusBaseE0, 0)
    have hz0A : z0 ∈ {z : Euc4 | 1 - δ ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
        ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ} := by
      refine ⟨?_, ?_, ?_⟩ <;>
        simp [z0, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, norm_torusBaseE0, abs_of_pos (by linarith : (0 : ℝ) < 1 - δ)]
      · linarith
      · exact hρ0.le
    have hz0_lt : 1 - δ_max < ‖(euc4ToEuc2Prod z0).1‖ := (hVb_Ub (hA_Vb hz0A)).2
    have hz0_norm : ‖(euc4ToEuc2Prod z0).1‖ = 1 - δ := by
      simp [z0, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, norm_torusBaseE0, abs_of_pos (by linarith : (0 : ℝ) < 1 - δ)]
    linarith
  have hΛ_le1 : Λ ≤ 1 := by linarith
  -- Step 8: Assemble `F_glue` on `W = W_in' ∪ W_mid ∪ W_out'` (using `F_out'`):
  let W_in' : Set Euc4 := Uin ∩ {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1 - 3 * δ / 4}
  let W_mid0 : Set Euc4 := V_b ∩ {z : Euc4 | 1 - δ < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 1}
  let W_mid : Set Euc4 := W_mid0 ∩ collarBlendMap Λ δ T ⁻¹' W_seam
  let W_out' : Set Euc4 := {z : Euc4 | 1 - δ / 4 < ‖(euc4ToEuc2Prod z).1‖ ∧ outerCollarMap4D Λ ε₀ z ∈ W_out}
  have hWin'_open : IsOpen W_in' :=
    hUin_open.inter (isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const)
  have hWmid0_open : IsOpen W_mid0 :=
    hVb_open.inter ((isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)).inter
      (isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const))
  have hWmid_open : IsOpen W_mid :=
    (hTb_cd.continuousOn.mono Set.inter_subset_left).isOpen_inter_preimage hWmid0_open hWseam_open
  have hWout'_open : IsOpen W_out' := by
    have h1 : IsOpen {z : Euc4 | 1 - δ / 4 < ‖(euc4ToEuc2Prod z).1‖} :=
      isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)
    have hsub : {z : Euc4 | 1 - δ / 4 < ‖(euc4ToEuc2Prod z).1‖} ⊆ {z : Euc4 | (1 / 2 : ℝ) < ‖(euc4ToEuc2Prod z).1‖} :=
      fun z hz => by change (1 / 2 : ℝ) < ‖(euc4ToEuc2Prod z).1‖; linarith [show 1 - δ / 4 < ‖(euc4ToEuc2Prod z).1‖ from hz]
    exact ((contDiffOn_outerCollarMap4D Λ ε₀).continuousOn.mono hsub).isOpen_inter_preimage h1 hWout_open
  let W : Set Euc4 := W_in' ∪ W_mid ∪ W_out'
  have hW_open : IsOpen W := (hWin'_open.union hWmid_open).union hWout'_open
  let F_glue : Euc4 → M := fun z =>
    if ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - 3 * δ / 4 then F_in z
    else if ‖(euc4ToEuc2Prod z).1‖ < 1 then F_out' (collarBlendMap Λ δ T z)
    else F_out' (outerCollarMap4D Λ ε₀ z)
  have hFglue_Win : ∀ z ∈ W_in', F_glue z = F_in z := fun z hz => by
    dsimp only [F_glue]; exact ite_eq_left (show ‖(euc4ToEuc2Prod z).1‖ < 1 - 3 * δ / 4 from hz.2).le
  have hFglue_Wmid : ∀ z ∈ W_mid, F_glue z = F_out' (collarBlendMap Λ δ T z) := fun z hz => by
    dsimp only [F_glue]
    split_ifs with h1 h2
    · rw [hTb_in z (by linarith [show 1 - δ < ‖(euc4ToEuc2Prod z).1‖ from hz.1.2.1]) h1]
      exact (hinvOut_right (F_in z) (Set.image_mono Set.inter_subset_left (hVb_Ub hz.1.1).1.1.1.2.2)).symm
    · rfl
    · exact False.elim (h2 hz.1.2.2)
  have hFglue_Wout' : ∀ z ∈ W_out', F_glue z = F_out' (outerCollarMap4D Λ ε₀ z) := fun z hz => by
    dsimp only [F_glue]
    have hnot1 : ¬ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - 3 * δ / 4 := by
      linarith [show 1 - δ / 4 < ‖(euc4ToEuc2Prod z).1‖ from hz.1, hδ_pos]
    rw [ite_eq_right hnot1]
    split_ifs with hlt
    · rw [hTb_out z (by linarith [show 1 - δ / 4 < ‖(euc4ToEuc2Prod z).1‖ from hz.1]) (by linarith [hlt, hδ_pos]),
        outerCollarMap4D_eq_collarLinMap hε₀ (by linarith [hlt, hε₀])]
    · rfl
  have hUin_W : ∀ z ∈ Uin, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - δ → z ∈ W := fun z hz hu =>
    Or.inl (Or.inl ⟨hz, show ‖(euc4ToEuc2Prod z).1‖ < 1 - 3 * δ / 4 by linarith⟩)
  have hKinOut_W : (K_in ∪ K_out) ⊆ W := by
    intro z hz
    rcases hz with hz_in | hz_out
    · by_cases h1 : ‖(euc4ToEuc2Prod z).1‖ < 1 - 3 * δ / 4
      · exact Or.inl (Or.inl ⟨hKin_sub hz_in, h1⟩)
      · push Not at h1
        have hv : ‖(euc4ToEuc2Prod z).2‖ ≤ ρ := hKin_v z hz_in
        by_cases h2 : ‖(euc4ToEuc2Prod z).1‖ < 1
        · have hzA : 1 - δ ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ :=
            ⟨by linarith, h2.le, hv⟩
          exact Or.inl (Or.inr ⟨⟨hA_Vb hzA, by linarith, h2⟩, (hTb_maps z hzA).1.1.1.1.2⟩)
        · push Not at h2
          have hu1 : ‖(euc4ToEuc2Prod z).1‖ = 1 := le_antisymm (hKin_le1 z hz_in) h2
          exact Or.inr ⟨by linarith, by
            rw [outerCollarMap4D_eq_collarLinMap hε₀ (by linarith),
              show collarLinMap Λ z = z by simp [collarLinMap, hu1, euc2ProdToEuc4_euc4ToEuc2Prod]]
            exact hKout_Wout (hKseam_sub_Kout ⟨hu1, hv⟩)⟩
    · refine Or.inr ⟨by linarith [hz_out.1], ?_⟩
      have hge12 : (1 / 2 : ℝ) ≤ ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz_out.1]
      exact hKout_Wout ⟨by rw [norm_fst_outerCollarMap4D hΛ_pos hΛ_le1 hε₀ hge12]; exact (outerCollarProfile_bounds hΛ_pos hΛ_le1 hε₀ hz_out.1 hz_out.2.1).1,
        by rw [norm_fst_outerCollarMap4D hΛ_pos hΛ_le1 hε₀ hge12]; exact (outerCollarProfile_bounds hΛ_pos hΛ_le1 hε₀ hz_out.1 hz_out.2.1).2,
        by rw [snd_outerCollarMap4D]; exact hz_out.2.2⟩
  -- Key Step 9: Prove `1 - δ < ‖(S (collarBlendMap Λ δ T z)).1‖` for all `z ∈ {1 - 3δ/4 < ‖u‖ < 1, ‖v‖ ≤ ρ}`!
  have hS_blend_gt : ∀ z : Euc4, 1 - 3 * δ / 4 < ‖(euc4ToEuc2Prod z).1‖ →
      ‖(euc4ToEuc2Prod z).1‖ < 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ ρ →
      1 - δ < ‖(euc4ToEuc2Prod (S (collarBlendMap Λ δ T z))).1‖ := by
    intro z hlo hlt hv
    let r : ℝ := ‖(euc4ToEuc2Prod z).1‖
    have hr_pos : 0 < r := by linarith
    let u₀ : Euc2 := r⁻¹ • (euc4ToEuc2Prod z).1
    have hu₀ : ‖u₀‖ = 1 := by
      dsimp only [u₀]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr_pos, inv_mul_cancel₀ hr_pos.ne']
    let w : Euc4 := euc2ProdToEuc4 (u₀, (euc4ToEuc2Prod z).2)
    have hwK : w ∈ K_seam := ⟨by simp [w, euc4ToEuc2Prod_euc2ProdToEuc4, hu₀],
      by simp [w, euc4ToEuc2Prod_euc2ProdToEuc4, hv]⟩
    let er : Euc4 := collarRadUnit w
    have her_eq : er = euc2ProdToEuc4 (u₀, 0) := by simp [er, collarRadUnit, w, euc4ToEuc2Prod_euc2ProdToEuc4, hu₀]
    have her_norm : ‖er‖ = 1 := norm_collarRadUnit (norm_ne_zero_iff.mp (by
      simp [w, euc4ToEuc2Prod_euc2ProdToEuc4, hu₀]))
    have hzw : z - w = (r - 1) • er := by
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod z, her_eq]
      change euc2ProdToEuc4CLM ((euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2) -
        euc2ProdToEuc4CLM (u₀, (euc4ToEuc2Prod z).2) = (r - 1) • euc2ProdToEuc4CLM (u₀, 0)
      rw [← map_sub, ← map_smul]; congr 1; apply Prod.ext
      · simp only [Prod.fst_sub, Prod.smul_fst]; ext i; dsimp only [u₀]
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; field_simp [hr_pos.ne']
      · simp
    have hzw_norm : ‖z - w‖ = 1 - r := by
      rw [hzw, norm_smul, Real.norm_eq_abs, her_norm, mul_one, abs_of_neg (by linarith)]; ring
    have hLw : collarLinMap Λ z - w = (Λ * (r - 1)) • er := by
      dsimp only [collarLinMap, w]; rw [her_eq]
      change euc2ProdToEuc4CLM (((1 - Λ * (1 - r)) * r⁻¹) • (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2) -
        euc2ProdToEuc4CLM (u₀, (euc4ToEuc2Prod z).2) = (Λ * (r - 1)) • euc2ProdToEuc4CLM (u₀, 0)
      rw [← map_sub, ← map_smul]; congr 1; apply Prod.ext
      · simp only [Prod.fst_sub, Prod.smul_fst]; ext i; dsimp only [u₀]
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      · simp
    have h1mr_lt : 1 - r < δ := by linarith
    have hball_sub_Bη : Metric.closedBall w (C1 * (1 - r)) ⊆ B_η := fun x hx => by
      have hdx : dist x w ≤ η := by
        have h1 : dist x w ≤ C1 * (1 - r) := Metric.mem_closedBall.mp hx
        have h2 : δ_max ≤ η / (2 * C1) := min_le_left _ _
        have h3 : C1 * δ_max ≤ η / 2 := by
          have := mul_le_mul_of_nonneg_left h2 hC1_pos.le
          have hEq : C1 * (η / (2 * C1)) = η / 2 := by field_simp [hC1_pos.ne']
          linarith
        nlinarith [hδ_lt_max, h1mr_lt]
      exact (Metric.infDist_le_dist_of_mem hwK).trans hdx
    have hball_sub_UTS : Metric.closedBall w (C1 * (1 - r)) ⊆ U_TS := hball_sub_Bη.trans hη_sub
    have hz_ball : z ∈ Metric.closedBall w (C1 * (1 - r)) := by
      rw [Metric.mem_closedBall, dist_eq_norm, hzw_norm]
      have hC1_ge1 : 1 ≤ C1 := by dsimp only [C1]; linarith
      nlinarith
    have hTz_norm : ‖T z - w‖ ≤ M1T * (1 - r) := by
      have hconv := convex_closedBall w (C1 * (1 - r))
      have hlip := hconv.norm_image_sub_le_of_norm_fderiv_le (f := T) (C := M1T)
        (fun x hx => ((hT_cd.contDiffAt (hUTS_open.mem_nhds (hball_sub_UTS hx))).differentiableAt (by simp)))
        (fun x hx => by
          have hm : ‖fderiv ℝ T x‖ ≤ ‖fderiv ℝ T x1T‖ := hM1T_max (hball_sub_Bη hx)
          dsimp only [M1T]; linarith)
        (Metric.mem_closedBall_self (by nlinarith)) hz_ball
      rw [hT_id w hwK.1 hwK.2, hzw_norm] at hlip; exact hlip
    let φ : ℝ := collarCut δ z
    have hφ0 : 0 ≤ φ := Real.smoothTransition.nonneg _
    have hφ1 : φ ≤ 1 := Real.smoothTransition.le_one _
    let y : Euc4 := collarBlendMap Λ δ T z
    have hyw : y - w = φ • (T z - w) + (1 - φ) • (collarLinMap Λ z - w) := by
      dsimp only [y, collarBlendMap, φ]
      rw [smul_sub, smul_sub, sub_smul (1 : ℝ) φ w, one_smul]; abel
    have hyw_norm : ‖y - w‖ ≤ C1 * (1 - r) := by
      rw [hyw]
      have hL_norm : ‖collarLinMap Λ z - w‖ ≤ 1 - r := by
        rw [hLw, norm_smul, Real.norm_eq_abs, her_norm, mul_one, abs_mul, abs_of_pos hΛ_pos,
          abs_of_neg (by linarith)]
        nlinarith
      calc ‖φ • (T z - w) + (1 - φ) • (collarLinMap Λ z - w)‖
          ≤ ‖φ • (T z - w)‖ + ‖(1 - φ) • (collarLinMap Λ z - w)‖ := norm_add_le _ _
        _ = φ * ‖T z - w‖ + (1 - φ) * ‖collarLinMap Λ z - w‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hφ0,
              abs_of_nonneg (by linarith)]
        _ ≤ 1 * (M1T * (1 - r)) + 1 * (1 - r) := by
            have h1 : φ * ‖T z - w‖ ≤ 1 * (M1T * (1 - r)) :=
              mul_le_mul hφ1 hTz_norm (norm_nonneg _) zero_le_one
            have h2 : (1 - φ) * ‖collarLinMap Λ z - w‖ ≤ 1 * (1 - r) :=
              mul_le_mul (by linarith) hL_norm (norm_nonneg _) zero_le_one
            linarith
        _ ≤ C1 * (1 - r) := by dsimp only [C1]; nlinarith
    have hy_ball : y ∈ Metric.closedBall w (C1 * (1 - r)) := by
      rw [Metric.mem_closedBall, dist_eq_norm]; exact hyw_norm
    -- Quadratic Taylor remainders for `T` at `w` and `S` at `w`:
    have hremT : ‖T z - w - fderiv ℝ T w (z - w)‖ ≤ M2T * (1 - r) ^ 2 := by
      have h := quadratic_taylor_rem_euc4 hUTS_open hT_cd hM2T_pos.le hball_sub_UTS hz_ball
        (fun x hx => by
          have hm : ‖fderiv ℝ (fderiv ℝ T) x‖ ≤ ‖fderiv ℝ (fderiv ℝ T) x2T‖ := hM2T_max (hball_sub_Bη hx)
          dsimp only [M2T]; linarith)
      rwa [hT_id w hwK.1 hwK.2, hzw_norm] at h
    have hremS : ‖S y - w - fderiv ℝ S w (y - w)‖ ≤ M2S * (C1 * (1 - r)) ^ 2 := by
      have h := quadratic_taylor_rem_euc4 hUTS_open hS_cd hM2S_pos.le hball_sub_UTS hy_ball
        (fun x hx => by
          have hm : ‖fderiv ℝ (fderiv ℝ S) x‖ ≤ ‖fderiv ℝ (fderiv ℝ S) x2S‖ := hM2S_max (hball_sub_Bη hx)
          dsimp only [M2S]; linarith)
      rw [hS_id w hwK.1 hwK.2] at h
      exact h.trans (mul_le_mul_of_nonneg_left
        (sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by nlinarith)]; exact hyw_norm)) hM2S_pos.le)
    -- `fderiv S w (fderiv T w (z - w)) = z - w`:
    have hST_lin : fderiv ℝ S w (fderiv ℝ T w (z - w)) = z - w := by
      have hST_ev : (S ∘ T) =ᶠ[𝓝 w] id := by
        have hO : IsOpen (U_TS ∩ T ⁻¹' U_TS) :=
          hT_cd.continuousOn.isOpen_inter_preimage hUTS_open hUTS_open
        filter_upwards [hO.mem_nhds ⟨hKseam_UTS hwK, by rw [mem_preimage, hT_id w hwK.1 hwK.2]; exact hKseam_UTS hwK⟩] with x hx
        change inv_in (F_out' (inv_out (F_in x))) = x
        rw [hinvOut_right _ (Set.image_mono Set.inter_subset_left hx.1.1.1.2.2), hinvIn_left _ hx.1.1.1.1.1]
      have hcomp := fderiv_comp w
        ((hS_cd.contDiffAt (hUTS_open.mem_nhds (by rw [hT_id w hwK.1 hwK.2]; exact hKseam_UTS hwK))).differentiableAt (by simp))
        ((hT_cd.contDiffAt (hUTS_open.mem_nhds (hKseam_UTS hwK))).differentiableAt (by simp))
      rw [hT_id w hwK.1 hwK.2, hST_ev.fderiv_eq, fderiv_id] at hcomp
      simpa using (congrArg (fun L : Euc4 →L[ℝ] Euc4 => L (z - w)) hcomp).symm
    have hM1S_w : ‖fderiv ℝ S w‖ ≤ M1S := by
      have hm : ‖fderiv ℝ S w‖ ≤ ‖fderiv ℝ S x1S‖ := hM1S_max (hKseam_sub_Bη hwK)
      dsimp only [M1S]; linarith
    let R_T : Euc4 := T z - w - fderiv ℝ T w (z - w)
    let R_S : Euc4 := S y - w - fderiv ℝ S w (y - w)
    have hSy_split : S y - w = φ • (r - 1) • er + (1 - φ) • (Λ * (r - 1)) • fderiv ℝ S w er +
        φ • fderiv ℝ S w R_T + R_S := by
      have h1 : fderiv ℝ S w (y - w) = φ • fderiv ℝ S w (T z - w) + (1 - φ) • fderiv ℝ S w (collarLinMap Λ z - w) := by
        rw [hyw, map_add, map_smul, map_smul]
      have h2 : fderiv ℝ S w (T z - w) = (r - 1) • er + fderiv ℝ S w R_T := by
        have hEq : T z - w = fderiv ℝ T w (z - w) + R_T := by dsimp only [R_T]; abel
        rw [hEq, map_add, hST_lin, hzw]
      have h3 : fderiv ℝ S w (collarLinMap Λ z - w) = (Λ * (r - 1)) • fderiv ℝ S w er := by
        rw [hLw, map_smul]
      have h4 : S y - w = fderiv ℝ S w (y - w) + R_S := by dsimp only [R_S]; abel
      rw [h4, h1, h2, h3, smul_add]; abel
    have hRT_in : |inner ℝ (φ • fderiv ℝ S w R_T) er| ≤ M1S * M2T * (1 - r) ^ 2 := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [her_norm, mul_one, norm_smul, Real.norm_eq_abs, abs_of_nonneg hφ0]
      have h1 : ‖fderiv ℝ S w R_T‖ ≤ M1S * (M2T * (1 - r) ^ 2) :=
        ((fderiv ℝ S w).le_opNorm R_T).trans (mul_le_mul hM1S_w hremT (norm_nonneg _) hM1S_pos.le)
      have h2 : φ * ‖fderiv ℝ S w R_T‖ ≤ 1 * (M1S * (M2T * (1 - r) ^ 2)) :=
        mul_le_mul hφ1 h1 (norm_nonneg _) zero_le_one
      linarith
    have hRS_in : |inner ℝ R_S er| ≤ M2S * C1 ^ 2 * (1 - r) ^ 2 := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [her_norm, mul_one]
      change ‖S y - w - fderiv ℝ S w (y - w)‖ ≤ _
      simpa [mul_pow, mul_assoc] using hremS
    obtain ⟨hs_pos, hs_le⟩ := hS_rad_bounds w hwK
    have hcoef_le1 : φ + (1 - φ) * (Λ * inner ℝ (fderiv ℝ S w er) er) ≤ 1 := by
      have hΛs : Λ * inner ℝ (fderiv ℝ S w er) er ≤ 1 := by nlinarith
      nlinarith
    have hSy_inner : r - C_rem * (1 - r) ^ 2 ≤ inner ℝ (S y) er := by
      have hw_er : inner ℝ w er = 1 := by
        rw [her_eq]
        change inner ℝ (euc2ProdToEuc4 (u₀, (euc4ToEuc2Prod z).2)) (euc2ProdToEuc4 (u₀, 0)) = 1
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        have hu2 : u₀ 0 ^ 2 + u₀ 1 ^ 2 = 1 := by
          have h := congrArg (· ^ 2) hu₀
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
          simpa [Real.norm_eq_abs, sq_abs] using h
        simp [euc2ProdToEuc4, dotProduct, Fin.sum_univ_four]; linarith
      have hdiff : inner ℝ (S y - w) er =
          (φ + (1 - φ) * (Λ * inner ℝ (fderiv ℝ S w er) er)) * (r - 1) +
          inner ℝ (φ • fderiv ℝ S w R_T) er + inner ℝ R_S er := by
        rw [hSy_split, inner_add_left, inner_add_left, inner_add_left, inner_smul_left,
          inner_smul_left, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq, her_norm]
        simp; ring
      have hmain : r - 1 ≤ (φ + (1 - φ) * (Λ * inner ℝ (fderiv ℝ S w er) er)) * (r - 1) := by
        nlinarith
      rw [inner_sub_left, hw_er] at hdiff
      have hRT_lo := (abs_le.mp hRT_in).1
      have hRS_lo := (abs_le.mp hRS_in).1
      dsimp only [C_rem]
      nlinarith
    have hnorm_ge : inner ℝ (S y) er ≤ ‖(euc4ToEuc2Prod (S y)).1‖ := by
      have h1 : inner ℝ (S y) er = inner ℝ (euc4ToEuc2Prod (S y)).1 u₀ := by
        have h := inner_collarRadUnit w (S y)
        rw [show ‖(euc4ToEuc2Prod w).1‖ = 1 by simp [w, euc4ToEuc2Prod_euc2ProdToEuc4, hu₀],
          inv_one, one_smul, show (euc4ToEuc2Prod w).1 = u₀ by simp [w, euc4ToEuc2Prod_euc2ProdToEuc4]] at h
        exact h
      rw [h1]
      refine (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans ?_)
      rw [hu₀, mul_one]
    have hrem_small : C_rem * (1 - r) ^ 2 < δ / 4 := by
      have h1 : δ < 1 / (8 * C_rem) := lt_of_lt_of_le hδ_lt_max (min_le_right _ _)
      have h2 : C_rem * δ < 1 / 8 := by
        have := mul_lt_mul_of_pos_left h1 hCrem_pos
        have hEq : C_rem * (1 / (8 * C_rem)) = 1 / 8 := by field_simp [hCrem_pos.ne']
        linarith
      nlinarith
    linarith
  -- Step 10: Prove all remaining `F_glue` properties + global injectivity on `K_in ∪ K_out`:
  have hFglue_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_glue W := by
    intro z hz
    rcases hz with (hz1 | hz2) | hz3
    · exact ((hFin_cd.contMDiffAt (hUin_open.mem_nhds hz1.1)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hWin'_open.mem_nhds hz1) hFglue_Win)).contMDiffWithinAt
    · have hmd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (F_out' ∘ collarBlendMap Λ δ T) z :=
        (hFout'_cd.contMDiffAt (hUout'_open.mem_nhds (hWout_Uout' hz2.2.1))).comp z
          (hTb_cd.contMDiffOn.contMDiffAt (hVb_open.mem_nhds hz2.1.1))
      exact (hmd.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hWmid_open.mem_nhds hz2) hFglue_Wmid)).contMDiffWithinAt
    · have hsub : {x : Euc4 | 1 - δ / 4 < ‖(euc4ToEuc2Prod x).1‖} ⊆ {x : Euc4 | (1 / 2 : ℝ) < ‖(euc4ToEuc2Prod x).1‖} :=
        fun x hx => by change (1 / 2 : ℝ) < ‖(euc4ToEuc2Prod x).1‖; linarith [show 1 - δ / 4 < ‖(euc4ToEuc2Prod x).1‖ from hx]
      have hmd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (F_out' ∘ outerCollarMap4D Λ ε₀) z :=
        (hFout'_cd.contMDiffAt (hUout'_open.mem_nhds (hWout_Uout' hz3.2))).comp z
          ((contDiffOn_outerCollarMap4D Λ ε₀).contMDiffOn.contMDiffAt
            ((isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)).mem_nhds (hsub hz3.1)))
      exact (hmd.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hWout'_open.mem_nhds hz3) hFglue_Wout')).contMDiffWithinAt
  have hFglue_bij : ∀ z ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_glue z) ∘ F_glue) z) := by
    intro z hz
    rcases hz with (hz1 | hz2) | hz3
    · have hev : (chartAt Euc4 (F_glue z) ∘ F_glue) =ᶠ[𝓝 z] (chartAt Euc4 (F_in z) ∘ F_in) := by
        filter_upwards [hWin'_open.mem_nhds hz1] with w hw
        simp only [Function.comp_def, hFglue_Win w hw, hFglue_Win z hz1]
      rw [hev.fderiv_eq]; exact hFin_bij z hz1.1
    · have hev : (chartAt Euc4 (F_glue z) ∘ F_glue) =ᶠ[𝓝 z]
          ((chartAt Euc4 (F_out' (collarBlendMap Λ δ T z)) ∘ F_out') ∘ collarBlendMap Λ δ T) := by
        filter_upwards [hWmid_open.mem_nhds hz2] with w hw
        simp only [Function.comp_def, hFglue_Wmid w hw, hFglue_Wmid z hz2]
      have hcd1 : ContDiffAt ℝ ∞ (chartAt Euc4 (F_out' (collarBlendMap Λ δ T z)) ∘ F_out') (collarBlendMap Λ δ T z) :=
        contMDiffAt_iff_contDiffAt.mp <|
          ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
            (hFout'_cd.contMDiffAt (hUout'_open.mem_nhds (hWout_Uout' hz2.2.1)))
      rw [hev.fderiv_eq, fderiv_comp z (hcd1.differentiableAt (by simp))
        ((hTb_cd.contDiffAt (hVb_open.mem_nhds hz2.1.1)).differentiableAt (by simp))]
      exact (hFout'_bij _ (hWout_Uout' hz2.2.1)).comp (hTb_bij z hz2.1.1)
    · have hev : (chartAt Euc4 (F_glue z) ∘ F_glue) =ᶠ[𝓝 z]
          ((chartAt Euc4 (F_out' (outerCollarMap4D Λ ε₀ z)) ∘ F_out') ∘ outerCollarMap4D Λ ε₀) := by
        filter_upwards [hWout'_open.mem_nhds hz3] with w hw
        simp only [Function.comp_def, hFglue_Wout' w hw, hFglue_Wout' z hz3]
      have hcd1 : ContDiffAt ℝ ∞ (chartAt Euc4 (F_out' (outerCollarMap4D Λ ε₀ z)) ∘ F_out') (outerCollarMap4D Λ ε₀ z) :=
        contMDiffAt_iff_contDiffAt.mp <|
          ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
            (hFout'_cd.contMDiffAt (hUout'_open.mem_nhds (hWout_Uout' hz3.2)))
      have hgt12 : (1 / 2 : ℝ) < ‖(euc4ToEuc2Prod z).1‖ := by linarith [show 1 - δ / 4 < ‖(euc4ToEuc2Prod z).1‖ from hz3.1]
      rw [hev.fderiv_eq, fderiv_comp z (hcd1.differentiableAt (by simp))
        (((contDiffOn_outerCollarMap4D Λ ε₀).contDiffAt
          ((isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)).mem_nhds hgt12)).differentiableAt (by simp))]
      exact (hFout'_bij _ (hWout_Uout' hz3.2)).comp (outerCollarMap4D_bijective_fderiv hΛ_pos hΛ_le1 hε₀ hgt12)
  -- Helper `G` on `{1 - δ ≤ ‖u‖ ≤ 1 + ε₀, ‖v‖ ≤ ρ}`:
  let G : Euc4 → Euc4 := fun z =>
    if ‖(euc4ToEuc2Prod z).1‖ < 1 then collarBlendMap Λ δ T z else outerCollarMap4D Λ ε₀ z
  have hFG_eq : ∀ z, 1 - δ ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + ε₀ →
      ‖(euc4ToEuc2Prod z).2‖ ≤ ρ → G z ∈ W_out ∧ F_glue z = F_out' (G z) := by
    intro z h1 h2 h3
    by_cases hlt : ‖(euc4ToEuc2Prod z).1‖ < 1
    · have hzA : 1 - δ ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ :=
        ⟨h1, hlt.le, h3⟩
      dsimp only [G]; rw [ite_eq_left hlt]
      refine ⟨(hTb_maps z hzA).1.2.1, ?_⟩
      dsimp only [F_glue]
      split_ifs with hle
      · rw [hTb_in z (by linarith) hle]
        exact (hinvOut_right (F_in z) (Set.image_mono Set.inter_subset_left (hVb_Ub (hA_Vb hzA)).1.1.1.2.2)).symm
      · rfl
    · push Not at hlt
      have hge12 : (1 / 2 : ℝ) ≤ ‖(euc4ToEuc2Prod z).1‖ := by linarith
      dsimp only [G]; rw [ite_eq_right (not_lt.mpr hlt)]
      refine ⟨hKout_Wout ⟨by rw [norm_fst_outerCollarMap4D hΛ_pos hΛ_le1 hε₀ hge12]; exact (outerCollarProfile_bounds hΛ_pos hΛ_le1 hε₀ hlt h2).1,
          by rw [norm_fst_outerCollarMap4D hΛ_pos hΛ_le1 hε₀ hge12]; exact (outerCollarProfile_bounds hΛ_pos hΛ_le1 hε₀ hlt h2).2,
          by rw [snd_outerCollarMap4D]; exact h3⟩, ?_⟩
      dsimp only [F_glue]
      rw [ite_eq_right (show ¬ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - 3 * δ / 4 by linarith),
        ite_eq_right (not_lt.mpr hlt)]
  have hFglue_inj_ann : Set.InjOn F_glue {z : Euc4 | 1 - δ ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + ε₀ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ} := by
    intro z₁ hz₁ z₂ hz₂ hEq
    have hG1 := hFG_eq z₁ hz₁.1 hz₁.2.1 hz₁.2.2
    have hG2 := hFG_eq z₂ hz₂.1 hz₂.2.1 hz₂.2.2
    have hGeq : G z₁ = G z₂ := hFout'_inj_W hG1.1 hG2.1 (by rw [← hG1.2, ← hG2.2, hEq])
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
  have hFglue_out_img : ∀ z, 1 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + ε₀ →
      ‖(euc4ToEuc2Prod z).2‖ ≤ ρ → F_glue z ∈ F_out '' K_out := by
    intro z h1 h2 h3
    have hEq := (hFG_eq z (by linarith) h2 h3).2
    rw [hEq]; dsimp only [G, F_out']; rw [ite_eq_right (not_lt.mpr h1)]
    have hw_out : outerCollarMap4D Λ ε₀ z ∈ K_out := by
      refine ⟨?_, ?_, ?_⟩
      · rw [norm_fst_outerCollarMap4D hΛ_pos hΛ_le1 hε₀ (by linarith)]
        exact (outerCollarProfile_bounds hΛ_pos hΛ_le1 hε₀ h1 h2).1
      · rw [norm_fst_outerCollarMap4D hΛ_pos hΛ_le1 hε₀ (by linarith)]
        exact (outerCollarProfile_bounds hΛ_pos hΛ_le1 hε₀ h1 h2).2
      · rw [snd_outerCollarMap4D]; exact h3
    exact ⟨outerCollarMap4D Λ₀ ε₀ (outerCollarMap4D Λ ε₀ z), hKout_maps_Kout _ hw_out, rfl⟩
  -- Global injectivity on `K_in ∪ K_out`:
  have hFglue_inj_glob : Set.InjOn F_glue (K_in ∪ K_out) := by
    have hnorm_v : ∀ z ∈ K_in ∪ K_out, ‖(euc4ToEuc2Prod z).2‖ ≤ ρ := by
      rintro z (hz | hz); exact hKin_v z hz; exact hz.2.2
    have hnorm_le : ∀ z ∈ K_in ∪ K_out, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + ε₀ := by
      rintro z (hz | hz); linarith [hKin_le1 z hz]; exact hz.2.1
    have hcross : ∀ {z₁ z₂ : Euc4}, z₁ ∈ K_in ∪ K_out → z₂ ∈ K_in ∪ K_out →
        ‖(euc4ToEuc2Prod z₁).1‖ < 1 - δ → 1 - 3 * δ / 4 < ‖(euc4ToEuc2Prod z₂).1‖ →
        F_glue z₁ = F_glue z₂ → False := by
      intro z₁ z₂ hz₁ hz₂ h1 h2 hEq
      have hz₁_in : z₁ ∈ K_in := hz₁.resolve_right fun h => by linarith [h.1]
      have hFg1 : F_glue z₁ = F_in z₁ := by
        dsimp only [F_glue]; exact ite_eq_left (by linarith)
      rw [hFg1] at hEq
      by_cases h2lt1 : ‖(euc4ToEuc2Prod z₂).1‖ < 1
      · have hz₂A : 1 - δ ≤ ‖(euc4ToEuc2Prod z₂).1‖ ∧ ‖(euc4ToEuc2Prod z₂).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z₂).2‖ ≤ ρ :=
          ⟨by linarith, h2lt1.le, hnorm_v z₂ hz₂⟩
        have hFg2 : F_glue z₂ = F_out' (collarBlendMap Λ δ T z₂) := by
          dsimp only [F_glue]
          rw [ite_eq_right (show ¬ ‖(euc4ToEuc2Prod z₂).1‖ ≤ 1 - 3 * δ / 4 by linarith), ite_eq_left h2lt1]
        have hmem_FWin : F_out' (collarBlendMap Λ δ T z₂) ∈ F_in '' W_in :=
          (hTb_maps z₂ hz₂A).1.1.1.1.2.2.2
        have hS_in_Win : S (collarBlendMap Λ δ T z₂) ∈ W_in := by
          rcases hmem_FWin with ⟨x, hxWin, hxEq⟩
          have : S (collarBlendMap Λ δ T z₂) = x := by
            change inv_in (F_out' (collarBlendMap Λ δ T z₂)) = x
            rw [← hxEq, hinvIn_left x hxWin]
          rwa [this]
        have hFin_S : F_in (S (collarBlendMap Λ δ T z₂)) = F_in z₁ := by
          change F_in (inv_in (F_out' (collarBlendMap Λ δ T z₂))) = F_in z₁
          rw [hinvIn_right _ hmem_FWin, ← hFg2, hEq]
        have hzEq : S (collarBlendMap Λ δ T z₂) = z₁ :=
          hFin_inj_W hS_in_Win (hKin_Win hz₁_in) hFin_S
        have hgt := hS_blend_gt z₂ h2 h2lt1 (hnorm_v z₂ hz₂)
        rw [hzEq] at hgt; linarith
      · push Not at h2lt1
        have hFg2_out : F_glue z₂ ∈ F_out '' K_out :=
          hFglue_out_img z₂ h2lt1 (hnorm_le z₂ hz₂) (hnorm_v z₂ hz₂)
        exact Set.disjoint_left.mp hDisj ⟨z₁, ⟨hz₁_in, by change ‖(euc4ToEuc2Prod z₁).1‖ < 1; linarith⟩, hEq⟩ hFg2_out
    intro z₁ hz₁ z₂ hz₂ hEq
    by_cases h1 : ‖(euc4ToEuc2Prod z₁).1‖ < 1 - δ
    · by_cases h2 : ‖(euc4ToEuc2Prod z₂).1‖ ≤ 1 - 3 * δ / 4
      · have hz₁_in : z₁ ∈ K_in := hz₁.resolve_right fun h => by linarith [h.1]
        have hz₂_in : z₂ ∈ K_in := hz₂.resolve_right fun h => by linarith [h.1]
        have hFg1 : F_glue z₁ = F_in z₁ := by dsimp only [F_glue]; exact ite_eq_left (by linarith)
        have hFg2 : F_glue z₂ = F_in z₂ := by dsimp only [F_glue]; exact ite_eq_left h2
        exact hFin_inj hz₁_in hz₂_in (by rw [← hFg1, ← hFg2, hEq])
      · exact False.elim (hcross hz₁ hz₂ h1 (lt_of_not_ge h2) hEq)
    · push Not at h1
      by_cases h2 : ‖(euc4ToEuc2Prod z₂).1‖ < 1 - δ
      · by_cases h1le : ‖(euc4ToEuc2Prod z₁).1‖ ≤ 1 - 3 * δ / 4
        · have hz₁_in : z₁ ∈ K_in := hz₁.resolve_right fun h => by linarith [h.1]
          have hz₂_in : z₂ ∈ K_in := hz₂.resolve_right fun h => by linarith [h.1]
          have hFg1 : F_glue z₁ = F_in z₁ := by dsimp only [F_glue]; exact ite_eq_left h1le
          have hFg2 : F_glue z₂ = F_in z₂ := by dsimp only [F_glue]; exact ite_eq_left (by linarith)
          exact hFin_inj hz₁_in hz₂_in (by rw [← hFg1, ← hFg2, hEq])
        · exact False.elim (hcross hz₂ hz₁ h2 (lt_of_not_ge h1le) hEq.symm)
      · push Not at h2
        exact hFglue_inj_ann ⟨h1, hnorm_le z₁ hz₁, hnorm_v z₁ hz₁⟩ ⟨h2, hnorm_le z₂ hz₂, hnorm_v z₂ hz₂⟩ hEq
  refine ⟨δ, W, F_glue, hδ_pos, hδ_le8, hW_open, hUin_W, hKinOut_W, hFglue_cd, hFglue_bij,
    ?_, ?_, ?_, hFglue_out_img, hFglue_inj_glob⟩
  · intro z _ hle; dsimp only [F_glue]; exact ite_eq_left (by linarith)
  · intro z _ hge
    dsimp only [F_glue]
    rw [ite_eq_right (show ¬ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - 3 * δ / 4 by linarith),
      ite_eq_right (show ¬ ‖(euc4ToEuc2Prod z).1‖ < 1 by linarith)]
    change F_out (outerCollarMap4D Λ₀ ε₀ (outerCollarMap4D Λ ε₀ z)) = F_out z
    rw [outerCollarMap4D_eq_id hε₀ hge, outerCollarMap4D_eq_id hε₀ hge]
  · intro z h1 h2 h3
    by_cases hlt : ‖(euc4ToEuc2Prod z).1‖ < 1
    · have hzA : 1 - δ ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ :=
        ⟨h1, hlt.le, h3⟩
      have hEq := (hFG_eq z h1 (by linarith) h3).2
      rw [hEq]; dsimp only [G]; rw [ite_eq_left hlt]
      exact (hTb_maps z hzA).1.1.1.1.2.2.1
    · have hu1 : ‖(euc4ToEuc2Prod z).1‖ = 1 := le_antisymm h2 (le_of_not_gt hlt)
      have hEq := (hFG_eq z h1 (by linarith) h3).2
      rw [hEq]; dsimp only [G]
      rw [ite_eq_right hlt]
      change F_out (outerCollarMap4D Λ₀ ε₀ (outerCollarMap4D Λ ε₀ z)) ∈ Vseam
      rw [outerCollarMap4D_eq_collarLinMap (Λ := Λ) hε₀ (by linarith),
        show collarLinMap Λ z = z by simp [collarLinMap, hu1, euc2ProdToEuc4_euc4ToEuc2Prod],
        outerCollarMap4D_eq_collarLinMap (Λ := Λ₀) hε₀ (by linarith),
        show collarLinMap Λ₀ z = z by simp [collarLinMap, hu1, euc2ProdToEuc4_euc4ToEuc2Prod]]
      exact hSeam_in_V ⟨z, ⟨hu1, h3⟩, rfl⟩

/-! ### Rotated Smooth Caps & Rotated Parallel Sub-Gropes (`subGropeRot`) -/

/-- Rotate the boundary framing of any `SmoothCap4D b` by `-π/2` along the collar via `collarRotMap (-π/2)`,
preserving `Set.range`, `openCapsCarrier`, and `bij_fderiv`! -/
def SmoothCap4D.rotNegPiDivTwo
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b) :
    SmoothCap4D b.rotNegPiDivTwo :=
  let rotM : StandardHandle → StandardHandle := fun p =>
    let z := collarRotMap (-(Real.pi / 2)) (handleToEuc4 p)
    (p.1, ⟨(euc4ToEuc2Prod z).2, by
      rw [mem_closedBall_zero_iff]
      simp only [z, collarRotMap, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_rotAngle2D]
      exact mem_closedBall_zero_iff.mp p.2.2⟩)
  have hrotM_eq : ∀ p : StandardHandle, handleToEuc4 (rotM p) = collarRotMap (-(Real.pi / 2)) (handleToEuc4 p) := fun p => by
    simp only [rotM, handleToEuc4, collarRotMap, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hrotM_cont : Continuous rotM := by
    refine Continuous.prodMk continuous_fst (Continuous.subtype_mk ?_ _)
    exact euc4SndCLM.continuous.comp ((contDiff_collarRotMap (-(Real.pi / 2))).continuous.comp
      isEmbedding_handleToEuc4.continuous)
  have hrotM_bij : Function.Bijective rotM := by
    let invM : StandardHandle → StandardHandle := fun p =>
      let z := collarRotMap (Real.pi / 2) (handleToEuc4 p)
      (p.1, ⟨(euc4ToEuc2Prod z).2, by
        rw [mem_closedBall_zero_iff]
        simp only [z, collarRotMap, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_rotAngle2D]
        exact mem_closedBall_zero_iff.mp p.2.2⟩)
    have hL : ∀ p, invM (rotM p) = p := fun p => by
      apply Prod.ext
      · rfl
      · apply Subtype.ext
        have h1 := collarRotMap_comp_neg (-(Real.pi / 2)) (handleToEuc4 p)
        rw [neg_neg] at h1
        have h2 := congrArg (fun w => (euc4ToEuc2Prod w).2) h1
        change (euc4ToEuc2Prod (collarRotMap (Real.pi / 2) (handleToEuc4 (rotM p)))).2 = p.2.1
        rw [hrotM_eq p]
        simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using h2
    have hR : ∀ p, rotM (invM p) = p := fun p => by
      apply Prod.ext
      · rfl
      · apply Subtype.ext
        have h1 := collarRotMap_comp_neg (Real.pi / 2) (handleToEuc4 p)
        have h2 := congrArg (fun w => (euc4ToEuc2Prod w).2) h1
        have hinvEq : handleToEuc4 (invM p) = collarRotMap (Real.pi / 2) (handleToEuc4 p) := by
          simp only [invM, handleToEuc4, collarRotMap, euc4ToEuc2Prod_euc2ProdToEuc4]
        change (euc4ToEuc2Prod (collarRotMap (-(Real.pi / 2)) (handleToEuc4 (invM p)))).2 = p.2.1
        rw [hinvEq]
        simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using h2
    exact ⟨Function.LeftInverse.injective hL, Function.RightInverse.surjective hR⟩
  have hrotM_att : ∀ p : attachingRegion, rotM p.1 = (rotNegPiDivTwoAttachingCoord p).1 := fun p => by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      have hnorm1 : (7 / 8 : ℝ) ≤ ‖(euc4ToEuc2Prod (handleToEuc4 p.1)).1‖ := by
        simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, mem_sphere_zero_iff_norm.mp p.2] using
          (by norm_num : (7 / 8 : ℝ) ≤ 1)
      have hEq := collarRotMap_eq_rot_of_norm_ge (θ₀ := -(Real.pi / 2)) hnorm1
      have h2 := congrArg (fun w => (euc4ToEuc2Prod w).2) hEq
      simpa [rotM, rotNegPiDivTwoAttachingCoord, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using h2
  let E : Euc4 → M := C.disc.extMap ∘ collarRotMap (-(Real.pi / 2))
  have hE_md : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E :=
    C.disc.contMDiff_extMap.comp (contDiff_collarRotMap (-(Real.pi / 2))).contMDiff
  have hE_eq : ∀ p : StandardHandle, E (handleToEuc4 p) = C.disc.framing (rotM p) := fun p => by
    change C.disc.extMap (collarRotMap (-(Real.pi / 2)) (handleToEuc4 p)) = C.disc.framing (rotM p)
    rw [← hrotM_eq p, C.disc.extMap_eq]
  let disc' : CInfFramedDisc b.rotNegPiDivTwo :=
    { framing := ⟨fun p => C.disc.framing (rotM p), C.disc.framing.continuous.comp hrotM_cont⟩
      agrees_boundary := fun p => by
        change C.disc.framing (rotM p.1) = b.map (rotNegPiDivTwoAttachingCoord p)
        rw [hrotM_att p, C.disc.agrees_boundary]
      disjoint_K := C.disc.disjoint_K.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨rotM p, rfl⟩)
      locally_injective := fun p => by
        obtain ⟨U, hU, hUinj⟩ := C.disc.locally_injective (rotM p)
        refine ⟨rotM ⁻¹' U, hrotM_cont.continuousAt.preimage_mem_nhds hU, fun q₁ hq₁ q₂ hq₂ hEq => ?_⟩
        exact hrotM_bij.1 (hUinj hq₁ hq₂ hEq)
      extMap := E
      contMDiff_extMap := hE_md
      extMap_eq := hE_eq }
  { disc := disc'
    bij_fderiv := fun p => by
      have hcd1 : ContDiffAt ℝ ∞ (chartAt Euc4 (C.disc.extMap (handleToEuc4 (rotM p))) ∘ C.disc.extMap)
          (handleToEuc4 (rotM p)) :=
        contMDiffAt_iff_contDiffAt.mp <|
          ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
            C.disc.contMDiff_extMap.contMDiffAt
      change Function.Bijective (fderiv ℝ ((chartAt Euc4 (E (handleToEuc4 p)) ∘ C.disc.extMap) ∘
        collarRotMap (-(Real.pi / 2))) (handleToEuc4 p))
      have hEqE : E (handleToEuc4 p) = C.disc.extMap (handleToEuc4 (rotM p)) := by
        change C.disc.extMap (collarRotMap (-(Real.pi / 2)) (handleToEuc4 p)) = _
        rw [hrotM_eq p]
      rw [hEqE, fderiv_comp (handleToEuc4 p)
        (by rw [← hrotM_eq p]; exact hcd1.differentiableAt (by simp))
        ((contDiff_collarRotMap (-(Real.pi / 2))).differentiable (by simp) _)]
      rw [← hrotM_eq p]
      exact (C.bij_fderiv (rotM p)).comp (collarRotMap_bijective_fderiv (-(Real.pi / 2)) (handleToEuc4 p))
    open_disj_bdy := by
      have hsubO : disc'.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
          C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := by
        rintro _ ⟨p, hp, rfl⟩; exact ⟨rotM p, hp, rfl⟩
      have hsubB : Set.range b.rotNegPiDivTwo.map ⊆ Set.range b.map := by
        rintro _ ⟨p, rfl⟩; exact ⟨rotNegPiDivTwoAttachingCoord p, rfl⟩
      exact C.open_disj_bdy.mono hsubO hsubB }

lemma SmoothCap4D.rotNegPiDivTwo_range_eq
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b) :
    Set.range C.rotNegPiDivTwo.disc.framing = Set.range C.disc.framing := by
  ext y; constructor
  · rintro ⟨p, rfl⟩; exact ⟨_, rfl⟩
  · rintro ⟨p, rfl⟩
    let q : StandardHandle :=
      (p.1, ⟨(euc4ToEuc2Prod (collarRotMap (Real.pi / 2) (handleToEuc4 p))).2, by
        rw [mem_closedBall_zero_iff]
        simp only [collarRotMap, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_rotAngle2D]
        exact mem_closedBall_zero_iff.mp p.2.2⟩)
    refine ⟨q, ?_⟩
    rw [← C.rotNegPiDivTwo.disc.extMap_eq q, ← C.disc.extMap_eq p]
    change C.disc.extMap (collarRotMap (-(Real.pi / 2)) (handleToEuc4 q)) = C.disc.extMap (handleToEuc4 p)
    congr 1
    have hq : handleToEuc4 q = collarRotMap (Real.pi / 2) (handleToEuc4 p) := by
      simp only [q, handleToEuc4, collarRotMap, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hq]; exact collarRotMap_comp_neg (Real.pi / 2) (handleToEuc4 p)

lemma SmoothCap4D.rotNegPiDivTwo_open_eq
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b) :
    C.rotNegPiDivTwo.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} =
      C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := by
  ext y; constructor
  · rintro ⟨p, hp, rfl⟩
    let q : StandardHandle :=
      (p.1, ⟨(euc4ToEuc2Prod (collarRotMap (-(Real.pi / 2)) (handleToEuc4 p))).2, by
        rw [mem_closedBall_zero_iff]
        simp only [collarRotMap, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_rotAngle2D]
        exact mem_closedBall_zero_iff.mp p.2.2⟩)
    exact ⟨q, hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    let q : StandardHandle :=
      (p.1, ⟨(euc4ToEuc2Prod (collarRotMap (Real.pi / 2) (handleToEuc4 p))).2, by
        rw [mem_closedBall_zero_iff]
        simp only [collarRotMap, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_rotAngle2D]
        exact mem_closedBall_zero_iff.mp p.2.2⟩)
    refine ⟨q, hp, ?_⟩
    rw [← C.rotNegPiDivTwo.disc.extMap_eq q, ← C.disc.extMap_eq p]
    change C.disc.extMap (collarRotMap (-(Real.pi / 2)) (handleToEuc4 q)) = C.disc.extMap (handleToEuc4 p)
    congr 1
    have hq : handleToEuc4 q = collarRotMap (Real.pi / 2) (handleToEuc4 p) := by
      simp only [q, handleToEuc4, collarRotMap, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hq]; exact collarRotMap_comp_neg (Real.pi / 2) (handleToEuc4 p)

/-- Rotate the boundary framing of ANY height-`h` `SmoothModelGrope4D b h` by `-π/2` without
changing `bodyCarrier`, `capsCarrier`, or `openCapsCarrier`! -/
def SmoothModelGrope4D.rotNegPiDivTwo
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {h : ℕ} {b : FramedDiskBoundary M K} :
    SmoothModelGrope4D b h → SmoothModelGrope4D b.rotNegPiDivTwo h :=
  match h with
  | 0 => fun C => SmoothCap4D.rotNegPiDivTwo C
  | _ + 1 => fun G =>
    { stage := G.stage.rotNegPiDivTwo
      childA := G.childA
      childB := G.childB
      childA_inter_stage := G.childA_inter_stage
      childB_inter_stage := G.childB_inter_stage
      child_body_pw := G.child_body_pw
      child_openCaps_disj_body := G.child_openCaps_disj_body }

lemma SmoothModelGrope4D.rotNegPiDivTwo_bodyCarrier
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {h : ℕ} {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b h) :
    SmoothModelGrope4D.bodyCarrier G.rotNegPiDivTwo = SmoothModelGrope4D.bodyCarrier G := by
  cases h with
  | zero =>
    change Set.range b.rotNegPiDivTwo.map = Set.range b.map
    ext y; constructor
    · rintro ⟨p, rfl⟩; exact ⟨rotNegPiDivTwoAttachingCoord p, rfl⟩
    · rintro ⟨p, rfl⟩
      let q : attachingRegion := ⟨(p.1.1, ⟨rotAngle2D (Real.pi / 2) p.1.2.1, by
        rw [mem_closedBall_zero_iff, norm_rotAngle2D]; exact mem_closedBall_zero_iff.mp p.1.2.2⟩), p.2⟩
      refine ⟨q, ?_⟩
      change b.map (rotNegPiDivTwoAttachingCoord q) = b.map p
      congr 1; apply Subtype.ext; apply Prod.ext; · rfl
      apply Subtype.ext
      change rotAngle2D (-(Real.pi / 2)) (rotAngle2D (Real.pi / 2) p.1.2.1) = p.1.2.1
      rw [← rotAngle2D_add, neg_add_cancel, rotAngle2D_zero]
  | succ h' => rfl

lemma SmoothModelGrope4D.rotNegPiDivTwo_capsCarrier
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {h : ℕ} {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b h) :
    SmoothModelGrope4D.capsCarrier G.rotNegPiDivTwo = SmoothModelGrope4D.capsCarrier G := by
  cases h with
  | zero => exact SmoothCap4D.rotNegPiDivTwo_range_eq G
  | succ h' => rfl

lemma SmoothModelGrope4D.rotNegPiDivTwo_openCapsCarrier
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {h : ℕ} {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b h) :
    SmoothModelGrope4D.openCapsCarrier G.rotNegPiDivTwo = SmoothModelGrope4D.openCapsCarrier G := by
  cases h with
  | zero => exact SmoothCap4D.rotNegPiDivTwo_open_eq G
  | succ h' => rfl

lemma eqRec_smoothModelGrope4D_bodyCarrier
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {h : ℕ} {b₁ b₂ : FramedDiskBoundary M K} (heq : b₁ = b₂) (G : SmoothModelGrope4D b₁ h) :
    SmoothModelGrope4D.bodyCarrier (heq ▸ G) = SmoothModelGrope4D.bodyCarrier G := by
  subst heq; rfl

lemma eqRec_smoothModelGrope4D_capsCarrier
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {h : ℕ} {b₁ b₂ : FramedDiskBoundary M K} (heq : b₁ = b₂) (G : SmoothModelGrope4D b₁ h) :
    SmoothModelGrope4D.capsCarrier (heq ▸ G) = SmoothModelGrope4D.capsCarrier G := by
  subst heq; rfl

lemma eqRec_smoothModelGrope4D_openCapsCarrier
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {h : ℕ} {b₁ b₂ : FramedDiskBoundary M K} (heq : b₁ = b₂) (G : SmoothModelGrope4D b₁ h) :
    SmoothModelGrope4D.openCapsCarrier (heq ▸ G) = SmoothModelGrope4D.openCapsCarrier G := by
  subst heq; rfl

/-- Transport of a grope along an equality of attaching boundaries. It is `heq ▸ G`, but chosen through its specification:
with a literal transport the kernel compares the two boundaries by computation each time it meets one. -/
def SmoothModelGrope4D.castBoundary
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {h : ℕ} {b₁ b₂ : FramedDiskBoundary M K} (G : SmoothModelGrope4D b₁ h) (heq : b₁ = b₂) :
    SmoothModelGrope4D b₂ h :=
  (Classical.choice (show Nonempty {G' : SmoothModelGrope4D b₂ h // HEq G' G} by
    subst heq; exact ⟨⟨G, HEq.rfl⟩⟩)).1

lemma SmoothModelGrope4D.castBoundary_rfl
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {h : ℕ} {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b h) (heq : b = b) :
    G.castBoundary heq = G := by
  unfold SmoothModelGrope4D.castBoundary
  exact eq_of_heq (Classical.choice (α := {G' : SmoothModelGrope4D b h // HEq G' G}) _).2

lemma castBoundary_bodyCarrier
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {h : ℕ} {b₁ b₂ : FramedDiskBoundary M K} (heq : b₁ = b₂) (G : SmoothModelGrope4D b₁ h) :
    SmoothModelGrope4D.bodyCarrier (G.castBoundary heq) = SmoothModelGrope4D.bodyCarrier G := by
  subst heq; rw [SmoothModelGrope4D.castBoundary_rfl]

lemma castBoundary_capsCarrier
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {h : ℕ} {b₁ b₂ : FramedDiskBoundary M K} (heq : b₁ = b₂) (G : SmoothModelGrope4D b₁ h) :
    SmoothModelGrope4D.capsCarrier (G.castBoundary heq) = SmoothModelGrope4D.capsCarrier G := by
  subst heq; rw [SmoothModelGrope4D.castBoundary_rfl]

lemma castBoundary_openCapsCarrier
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {h : ℕ} {b₁ b₂ : FramedDiskBoundary M K} (heq : b₁ = b₂) (G : SmoothModelGrope4D b₁ h) :
    SmoothModelGrope4D.openCapsCarrier (G.castBoundary heq) = SmoothModelGrope4D.openCapsCarrier G := by
  subst heq; rw [SmoothModelGrope4D.castBoundary_rfl]

/-- **Rotated Zero-Flow Parallel Sub-Grope (`SmoothModelGrope4D.subGropeRot`)**:
Attaches along `b.subDiscRot` (matching `modelLinkingAnnulus4D` verbatim at `s = ±1`!),
with body/caps/openCaps contained in `G` and pairwise disjoint bodies across separated `α₁, α₂`! -/
def SmoothModelGrope4D.subGropeRot
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {h : ℕ} {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b h)
    {α ρ : ℝ} (hα : |α| ≤ gropeShiftBound h) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) :
    { G' : SmoothModelGrope4D (b.subDiscRot ((hα.trans (gropeShiftBound_le_200 h)).trans (by norm_num)) hρ0 hρ) h //
      SmoothModelGrope4D.bodyCarrier G' ⊆ SmoothModelGrope4D.bodyCarrier G ∧
      SmoothModelGrope4D.capsCarrier G' ⊆ SmoothModelGrope4D.capsCarrier G ∧
      SmoothModelGrope4D.openCapsCarrier G' ⊆ SmoothModelGrope4D.openCapsCarrier G ∧
      SmoothModelGrope4D.bodyCarrier G' ∩ Set.range b.map =
        Set.range (b.subDiscRot ((hα.trans (gropeShiftBound_le_200 h)).trans (by norm_num)) hρ0 hρ).map } :=
  let hα16 : |α| ≤ 1 / 16 := (hα.trans (gropeShiftBound_le_200 h)).trans (by norm_num)
  let hEqB := b.rotNegPiDivTwo_subDisc_eq_subDiscRot hα16 hρ0 hρ
  let sub := SmoothModelGrope4D.subGrope G.rotNegPiDivTwo hα hρ0 hρ
  ⟨sub.1.castBoundary hEqB, by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [castBoundary_bodyCarrier, ← G.rotNegPiDivTwo_bodyCarrier]; exact sub.2.1
    · rw [castBoundary_capsCarrier, ← G.rotNegPiDivTwo_capsCarrier]; exact sub.2.2.1
    · rw [castBoundary_openCapsCarrier, ← G.rotNegPiDivTwo_openCapsCarrier]; exact sub.2.2.2.1
    · rw [castBoundary_bodyCarrier]
      have hB : Set.range b.rotNegPiDivTwo.map = Set.range b.map := by
        ext y; constructor
        · rintro ⟨p, rfl⟩; exact ⟨rotNegPiDivTwoAttachingCoord p, rfl⟩
        · rintro ⟨p, rfl⟩
          let q : attachingRegion := ⟨(p.1.1, ⟨rotAngle2D (Real.pi / 2) p.1.2.1, by
            rw [mem_closedBall_zero_iff, norm_rotAngle2D]; exact mem_closedBall_zero_iff.mp p.1.2.2⟩), p.2⟩
          refine ⟨q, ?_⟩
          change b.map (rotNegPiDivTwoAttachingCoord q) = b.map p
          congr 1; apply Subtype.ext; apply Prod.ext; · rfl
          apply Subtype.ext
          change rotAngle2D (-(Real.pi / 2)) (rotAngle2D (Real.pi / 2) p.1.2.1) = p.1.2.1
          rw [← rotAngle2D_add, neg_add_cancel, rotAngle2D_zero]
      rw [← hB, sub.2.2.2.2, hEqB]⟩

theorem SmoothModelGrope4D.subGropeRot_body_disjoint
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {h : ℕ} {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b h)
    {α₁ α₂ ρ : ℝ} (hα₁ : |α₁| ≤ gropeShiftBound h) (hα₂ : |α₂| ≤ gropeShiftBound h)
    (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) (hsep : 5 * ρ ≤ |α₁ - α₂|) :
    Disjoint (SmoothModelGrope4D.bodyCarrier (G.subGropeRot hα₁ hρ0 hρ).1)
      (SmoothModelGrope4D.bodyCarrier (G.subGropeRot hα₂ hρ0 hρ).1) := by
  dsimp only [SmoothModelGrope4D.subGropeRot]
  rw [castBoundary_bodyCarrier, castBoundary_bodyCarrier]
  exact SmoothModelGrope4D.subGrope_body_disjoint G.rotNegPiDivTwo hα₁ hα₂ hρ0 hρ hsep

lemma SmoothModelGrope4D.isCompact_bodyCarrier
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} :
    ∀ {h : ℕ} {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b h),
      IsCompact (SmoothModelGrope4D.bodyCarrier G)
  | 0, b, _ => by
    change IsCompact (Set.range b.map)
    have : CompactSpace attachingRegion := by
      have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
      have hcl : IsClosed attachingRegion :=
        (isCompact_sphere (0 : Euc2) 1).isClosed.preimage (continuous_subtype_val.comp continuous_fst)
      exact isCompact_iff_compactSpace.mp hcl.isCompact
    exact isCompact_range b.isEmbedding.continuous
  | h + 1, _, G =>
    (G.stage.toThickened.isCompact_thickening.union
      (isCompact_iUnion fun j => SmoothModelGrope4D.isCompact_bodyCarrier (G.childA j))).union
      (isCompact_iUnion fun j => SmoothModelGrope4D.isCompact_bodyCarrier (G.childB j))

lemma SmoothModelGrope4D.isCompact_capsCarrier
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} :
    ∀ {h : ℕ} {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b h),
      IsCompact (SmoothModelGrope4D.capsCarrier G)
  | 0, _, C => by
    change IsCompact (Set.range C.disc.framing)
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    exact isCompact_range C.disc.framing.continuous
  | h + 1, _, G =>
    (isCompact_iUnion fun j => SmoothModelGrope4D.isCompact_capsCarrier (G.childA j)).union
      (isCompact_iUnion fun j => SmoothModelGrope4D.isCompact_capsCarrier (G.childB j))

/-- In any metric space, any finite pairwise disjoint family of compact sets admits pairwise
disjoint open neighborhoods! -/
lemma exists_pairwiseDisjoint_open_nhds_of_compact
    {M : Type} [MetricSpace M] {m : ℕ} (A : Fin m → Set M)
    (hA_cpt : ∀ k, IsCompact (A k)) (hA_pw : Pairwise (Disjoint on A)) :
    ∃ U : Fin m → Set M, (∀ k, IsOpen (U k)) ∧ (∀ k, A k ⊆ U k) ∧ Pairwise (Disjoint on U) := by
  classical
  have hsep : ∀ k : Fin m, ∃ d : ℝ, 0 < d ∧
      ∀ l : Fin m, l ≠ k → ∀ x ∈ A k, ∀ y ∈ A l, 2 * d < dist x y := by
    intro k
    have hpair : ∀ l : Fin m, ∃ d : ℝ, 0 < d ∧ (l ≠ k → ∀ x ∈ A k, ∀ y ∈ A l, 2 * d < dist x y) := by
      intro l
      by_cases hlk : l = k
      · exact ⟨1, zero_lt_one, fun h => False.elim (h hlk)⟩
      · by_cases hne : (A k ×ˢ A l).Nonempty
        · obtain ⟨⟨x₀, y₀⟩, hxy₀, hmin⟩ := ((hA_cpt k).prod (hA_cpt l)).exists_isMinOn hne
            (f := fun p : M × M => dist p.1 p.2) (continuous_fst.dist continuous_snd).continuousOn
          have hpos : 0 < dist x₀ y₀ := dist_pos.mpr fun hEq =>
            Set.disjoint_left.mp (hA_pw (Ne.symm hlk)) hxy₀.1 (hEq ▸ hxy₀.2)
          refine ⟨dist x₀ y₀ / 3, by positivity, fun _ x hx y hy => ?_⟩
          have hle : dist x₀ y₀ ≤ dist x y := hmin (show (x, y) ∈ A k ×ˢ A l from ⟨hx, hy⟩)
          linarith
        · rw [Set.not_nonempty_iff_eq_empty] at hne
          exact ⟨1, zero_lt_one, fun _ x hx y hy => False.elim (by
            have : (x, y) ∈ (∅ : Set (M × M)) := hne ▸ ⟨hx, hy⟩; exact this)⟩
    choose d hd_pos hd_spec using hpair
    let s : Finset ℝ := insert 1 (Finset.univ.image d)
    have hs_ne : s.Nonempty := Finset.insert_nonempty _ _
    refine ⟨s.min' hs_ne, ?_, fun l hlk x hx y hy => ?_⟩
    · rw [Finset.lt_min'_iff]; intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · exact zero_lt_one
      · rcases Finset.mem_image.mp hv' with ⟨l, -, rfl⟩; exact hd_pos l
    · have hle : s.min' hs_ne ≤ d l :=
        Finset.min'_le s _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨l, Finset.mem_univ l, rfl⟩))
      linarith [hd_spec l hlk x hx y hy]
  choose d hd_pos hd_sep using hsep
  let sD : Finset ℝ := insert 1 (Finset.univ.image d)
  have hsD_ne : sD.Nonempty := Finset.insert_nonempty _ _
  let δ : ℝ := sD.min' hsD_ne
  have hδ_pos : 0 < δ := by
    dsimp only [δ]; rw [Finset.lt_min'_iff]; intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact zero_lt_one
    · rcases Finset.mem_image.mp hv' with ⟨k, -, rfl⟩; exact hd_pos k
  have hδ_le : ∀ k, δ ≤ d k := fun k =>
    Finset.min'_le sD _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩))
  refine ⟨fun k => ⋃ x ∈ A k, Metric.ball x δ, fun k => isOpen_biUnion fun _ _ => Metric.isOpen_ball,
    fun k x hx => mem_biUnion hx (Metric.mem_ball_self hδ_pos), fun k₁ k₂ hne => ?_⟩
  change Disjoint (⋃ x ∈ A k₁, Metric.ball x δ) (⋃ y ∈ A k₂, Metric.ball y δ)
  rw [Set.disjoint_left]
  rintro z hz1 hz2
  rcases mem_iUnion₂.mp hz1 with ⟨x, hx, hzx⟩
  rcases mem_iUnion₂.mp hz2 with ⟨y, hy, hzy⟩
  have h1 : dist x y ≤ dist x z + dist z y := dist_triangle x z y
  rw [dist_comm x z] at h1
  have h2 : 2 * d k₁ < dist x y := hd_sep k₁ k₂ hne.symm x hx y hy
  linarith [Metric.mem_ball.mp hzx, Metric.mem_ball.mp hzy, hδ_le k₁]

private lemma isCompact_modelPuncturedTorus4D : IsCompact modelPuncturedTorus4D := by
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

private lemma SmoothModelGrope4D.stage_base_subset_bodyCarrier
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} {a : ℕ} (G : SmoothModelGrope4D b (a + 1)) :
    G.stage.baseMap '' (handleToEuc4 '' puncturedDiscBase G.stage.toThickened.genus G.stage.genus_pos) ⊆
      SmoothModelGrope4D.bodyCarrier G := by
  refine Subset.trans ?_ (subset_union_of_subset_left subset_union_left _)
  rw [G.stage.thickening_eq]; exact subset_union_left

private lemma SmoothModelGrope4D.stage_torus_subset_bodyCarrier
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} {a : ℕ} (G : SmoothModelGrope4D b (a + 1))
    (j : Fin G.stage.toThickened.genus) :
    G.stage.torusMap j '' modelPuncturedTorus4D ⊆ SmoothModelGrope4D.bodyCarrier G := by
  refine Subset.trans ?_ (subset_union_of_subset_left subset_union_left _)
  rw [G.stage.thickening_eq]
  exact subset_union_of_subset_right (subset_iUnion (fun j' => G.stage.torusMap j' '' modelPuncturedTorus4D) j) _

lemma torusBasis_mem_and_not_bdry :
    (∀ p : attachingRegion,
      torusBasisAMap p ∈ modelPuncturedTorus4D ∧
      torusBasisAMap p ∉ (fun q : BoundaryS1 × BoundaryS1 × ClosedD2 =>
        torusThickMap q.1.1 q.2.1.1 q.2.2.1) '' {q | (q.1, q.2.1) ∈ torusPuncturedBdry}) ∧
    (∀ p : attachingRegion,
      torusBasisBMap p ∈ modelPuncturedTorus4D ∧
      torusBasisBMap p ∉ (fun q : BoundaryS1 × BoundaryS1 × ClosedD2 =>
        torusThickMap q.1.1 q.2.1.1 q.2.2.1) '' {q | (q.1, q.2.1) ∈ torusPuncturedBdry}) := by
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
  have hw_abs : ∀ (p : attachingRegion) (i : Fin 2), |(1 / 8 : ℝ) * (p.1.2 : Euc2) i| ≤ 1 / 8 := fun p i => by
    have hci : |(p.1.2 : Euc2) i| ≤ 1 := by
      simpa [Real.norm_eq_abs] using
        (PiLp.norm_apply_le (p.1.2 : Euc2) i).trans (mem_closedBall_zero_iff.mp p.1.2.2)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; linarith
  constructor <;> intro p
  · let θ : BoundaryS1 := ⟨p.1.1.1, p.2⟩
    let φ : BoundaryS1 := ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0,
      mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
    let v : ClosedD2 := ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1) torusBaseE0,
      mem_closedBall_zero_iff.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
    have hgt : (1 / 16 : ℝ) < ‖(θ : Euc2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc2) - torusBaseE0‖ ^ 2 := by
      have h1 := hnorm_anti_sub_base _ (hw_abs p 0)
      nlinarith [sq_nonneg ‖(θ : Euc2) - torusBaseE0‖]
    refine ⟨⟨((θ, φ), v), ⟨hgt.le, trivial⟩, rfl⟩, ?_⟩
    rintro ⟨⟨θ', φ', v'⟩, hbd, hEq⟩
    have hL := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ'.2) (mem_sphere_zero_iff_norm.mp φ'.2)
      (mem_closedBall_zero_iff.mp v'.2)
    have hR := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2)
      (mem_closedBall_zero_iff.mp v.2)
    have hθe : (θ' : Euc2) = θ.1 := by
      have h := congrArg torusThickInvTheta hEq; change torusThickInvTheta (torusThickMap _ _ _) = torusThickInvTheta (torusThickMap _ _ _) at h
      rw [hL.1, hR.1] at h; exact h
    have hφe : (φ' : Euc2) = φ.1 := by
      have h := congrArg torusThickInvPhi hEq; change torusThickInvPhi (torusThickMap _ _ _) = torusThickInvPhi (torusThickMap _ _ _) at h
      rw [hL.2.1, hR.2.1] at h; exact h
    have hbd' : ‖(θ' : Euc2) - torusBaseE0‖ ^ 2 + ‖(φ' : Euc2) - torusBaseE0‖ ^ 2 = 1 / 16 := hbd
    rw [hθe, hφe] at hbd'; linarith
  · let θ : BoundaryS1 := ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0,
      mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
    let φ : BoundaryS1 := ⟨p.1.1.1, p.2⟩
    let v : ClosedD2 := ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1) torusAntiE0,
      mem_closedBall_zero_iff.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
    have hgt : (1 / 16 : ℝ) < ‖(θ : Euc2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc2) - torusBaseE0‖ ^ 2 := by
      have h1 := hnorm_anti_sub_base _ (hw_abs p 0)
      nlinarith [sq_nonneg ‖(φ : Euc2) - torusBaseE0‖]
    refine ⟨⟨((θ, φ), v), ⟨hgt.le, trivial⟩, rfl⟩, ?_⟩
    rintro ⟨⟨θ', φ', v'⟩, hbd, hEq⟩
    have hL := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ'.2) (mem_sphere_zero_iff_norm.mp φ'.2)
      (mem_closedBall_zero_iff.mp v'.2)
    have hR := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2)
      (mem_closedBall_zero_iff.mp v.2)
    have hθe : (θ' : Euc2) = θ.1 := by
      have h := congrArg torusThickInvTheta hEq; change torusThickInvTheta (torusThickMap _ _ _) = torusThickInvTheta (torusThickMap _ _ _) at h
      rw [hL.1, hR.1] at h; exact h
    have hφe : (φ' : Euc2) = φ.1 := by
      have h := congrArg torusThickInvPhi hEq; change torusThickInvPhi (torusThickMap _ _ _) = torusThickInvPhi (torusThickMap _ _ _) at h
      rw [hL.2.1, hR.2.1] at h; exact h
    have hbd' : ‖(θ' : Euc2) - torusBaseE0‖ ^ 2 + ‖(φ' : Euc2) - torusBaseE0‖ ^ 2 = 1 / 16 := hbd
    rw [hθe, hφe] at hbd'; linarith

set_option maxHeartbeats 1600000 in
/-- **Universal Multi-Puncture Height-`(a+1)` Grope Attachment (`attachHeightAGropesToBase`)**:
Given ANY `C^∞` embedded punctured base `F_base` on open `U_base` matching `b` on `attachingRegion`,
`m ≥ 1` pairwise disjoint interior discs `closedBall (c k) (r k) ⊂ OpenD2`, and `m` pairwise
disjoint height-`(a + 1)` smooth model gropes `G k` attached along the puncture seams `b_k k`,
glues all `m` gropes smoothly along their seams via `glueSmooth4DAlongSeamWithInner_injOn` and
reparametrizes via `SmoothModelSurfaceStage4D.ofMultiPuncturedBase` to produce a literal
**`SmoothModelGrope4D b (a + 1)`** whose body lies inside `(F_base '' puncturedBase) ∪ (⋃ k, (G k).bodyCarrier) ∪ V_amb`
and whose caps/openCaps are EXACTLY `⋃ k, (G k).capsCarrier` / `⋃ k, (G k).openCapsCarrier`! -/
theorem attachHeightAGropesToBase
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} {a m : ℕ} (hm : 1 ≤ m)
    (c : Fin m → Euc2) (r : Fin m → ℝ)
    (hr0 : ∀ k, 0 < r k)
    (hc_in : ∀ k, ‖c k‖ + r k < 1)
    (hc_disj : Pairwise fun k₁ k₂ => r k₁ + r k₂ < ‖c k₁ - c k₂‖)
    (F_base : Euc4 → M) (U_base : Set Euc4)
    (hUbase_open : IsOpen U_base)
    (hFbase_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_base U_base)
    (hFbase_bij : ∀ z ∈ U_base, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_base z) ∘ F_base) z))
    (hFbase_dom : handleToEuc4 '' {p : StandardHandle | ∀ k : Fin m, r k ≤ ‖(p.1 : Euc2) - c k‖} ⊆ U_base)
    (hFbase_inj : Set.InjOn F_base (handleToEuc4 '' {p : StandardHandle | ∀ k : Fin m, r k ≤ ‖(p.1 : Euc2) - c k‖}))
    (hFbase_K : Disjoint (F_base '' (handleToEuc4 '' {p : StandardHandle | ∀ k : Fin m, r k ≤ ‖(p.1 : Euc2) - c k‖})) K)
    (hFbase_b : ∀ p : attachingRegion, F_base (handleToEuc4 p.1) = b.map p)
    (b_k : Fin m → FramedDiskBoundary M K)
    (hb_k_eq : ∀ (k : Fin m) (p : attachingRegion),
      (b_k k).map p = F_base (affDisc4D (c k) (r k) (handleToEuc4 p.1)))
    (G : ∀ k : Fin m, SmoothModelGrope4D (b_k k) (a + 1))
    (hG_inter_base : ∀ k : Fin m,
      SmoothModelGrope4D.bodyCarrier (G k) ∩
        (F_base '' (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin m, r l ≤ ‖(p.1 : Euc2) - c l‖})) =
      Set.range (b_k k).map)
    (hG_pw : Pairwise fun k₁ k₂ : Fin m =>
      Disjoint (SmoothModelGrope4D.bodyCarrier (G k₁)) (SmoothModelGrope4D.bodyCarrier (G k₂)))
    (hG_openCaps_disj_base : ∀ k : Fin m,
      Disjoint (SmoothModelGrope4D.openCapsCarrier (G k))
        (F_base '' (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin m, r l ≤ ‖(p.1 : Euc2) - c l‖})))
    (hG_openCaps_disj_bodies : ∀ k₁ k₂ : Fin m,
      Disjoint (SmoothModelGrope4D.openCapsCarrier (G k₁)) (SmoothModelGrope4D.bodyCarrier (G k₂)))
    (V_amb : Set M) (hVamb_open : IsOpen V_amb)
    (hVamb_seam : ∀ k : Fin m, Set.range (b_k k).map ⊆ V_amb)
    (hVamb_K : Disjoint V_amb K)
    (hVamb_openCaps : ∀ k : Fin m, Disjoint V_amb (SmoothModelGrope4D.openCapsCarrier (G k))) :
    ∃ G_out : SmoothModelGrope4D b (a + 1),
      SmoothModelGrope4D.bodyCarrier G_out ⊆
        (F_base '' (handleToEuc4 '' {p : StandardHandle | ∀ k : Fin m, r k ≤ ‖(p.1 : Euc2) - c k‖})) ∪
        (⋃ k : Fin m, SmoothModelGrope4D.bodyCarrier (G k)) ∪ V_amb ∧
      SmoothModelGrope4D.capsCarrier G_out = ⋃ k : Fin m, SmoothModelGrope4D.capsCarrier (G k) ∧
      SmoothModelGrope4D.openCapsCarrier G_out = ⋃ k : Fin m, SmoothModelGrope4D.openCapsCarrier (G k) := by
  classical
  let P_base : Set StandardHandle := {p : StandardHandle | ∀ k : Fin m, r k ≤ ‖(p.1 : Euc2) - c k‖}
  let baseImg : Set M := F_base '' (handleToEuc4 '' P_base)
  -- Step 1: Choose uniform `ε_col ∈ (0, 1/2]` so all collars `closedBall (c k) ((1 + ε_col) * r k)`
  -- are pairwise disjoint and strictly inside `OpenD2`!
  let sEps1 : Finset ℝ := insert (1 / 2 : ℝ) (Finset.univ.image fun k : Fin m => (1 - (‖c k‖ + r k)) / (2 * r k))
  let sEps2 : Finset ℝ := (Finset.univ.offDiag).image fun pq : Fin m × Fin m =>
    (‖c pq.1 - c pq.2‖ - (r pq.1 + r pq.2)) / (2 * (r pq.1 + r pq.2))
  let sEps : Finset ℝ := sEps1 ∪ sEps2
  have hsEps_ne : sEps.Nonempty := (Finset.insert_nonempty _ _).mono Finset.subset_union_left
  let ε_col : ℝ := sEps.min' hsEps_ne
  have hεcol_pos : 0 < ε_col := by
    dsimp only [ε_col]; rw [Finset.lt_min'_iff]; intro v hv
    rcases Finset.mem_union.mp hv with hv1 | hv2
    · rcases Finset.mem_insert.mp hv1 with rfl | hv1'
      · norm_num
      · rcases Finset.mem_image.mp hv1' with ⟨k, -, rfl⟩
        exact div_pos (by linarith [hc_in k]) (by linarith [hr0 k])
    · rcases Finset.mem_image.mp hv2 with ⟨⟨k₁, k₂⟩, hne, rfl⟩
      have hne' : k₁ ≠ k₂ := (Finset.mem_offDiag.mp hne).2.2
      exact div_pos (by linarith [hc_disj hne']) (by linarith [hr0 k₁, hr0 k₂])
  have hεcol_le : ε_col ≤ 1 / 2 :=
    Finset.min'_le sEps _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
  have hcol_in : ∀ k : Fin m, ‖c k‖ + (1 + ε_col) * r k < 1 := fun k => by
    have hle : ε_col ≤ (1 - (‖c k‖ + r k)) / (2 * r k) :=
      Finset.min'_le sEps _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)))
    have hmul : ε_col * (2 * r k) ≤ 1 - (‖c k‖ + r k) := (le_div_iff₀ (by linarith [hr0 k])).mp hle
    nlinarith [hc_in k, hr0 k]
  have hcol_disj : Pairwise fun k₁ k₂ : Fin m =>
      (1 + ε_col) * r k₁ + (1 + ε_col) * r k₂ < ‖c k₁ - c k₂‖ := fun k₁ k₂ hne => by
    have hle : ε_col ≤ (‖c k₁ - c k₂‖ - (r k₁ + r k₂)) / (2 * (r k₁ + r k₂)) :=
      Finset.min'_le sEps _ (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(k₁, k₂), Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hne⟩, rfl⟩))
    have hmul : ε_col * (2 * (r k₁ + r k₂)) ≤ ‖c k₁ - c k₂‖ - (r k₁ + r k₂) :=
      (le_div_iff₀ (by linarith [hr0 k₁, hr0 k₂])).mp hle
    nlinarith [hc_disj hne, hr0 k₁, hr0 k₂]
  -- Step 2: Construct pairwise disjoint open seam neighborhoods `V k ⊆ V_amb` avoiding ALL far base points,
  -- ALL other bodies `(G l).bodyCarrier`, and ALL tori/children of `G k`!
  have hbk_cpt : ∀ k : Fin m, IsCompact (Set.range (b_k k).map) := fun k => by
    have : CompactSpace attachingRegion := by
      have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
      have hcl : IsClosed attachingRegion :=
        (isCompact_sphere (0 : Euc2) 1).isClosed.preimage (continuous_subtype_val.comp continuous_fst)
      exact isCompact_iff_compactSpace.mp hcl.isCompact
    exact isCompact_range (b_k k).isEmbedding.continuous
  have hbk_pw : Pairwise (Disjoint on fun k : Fin m => Set.range (b_k k).map) := fun k₁ k₂ hne =>
    (hG_pw hne).mono (SmoothModelGrope4D.bdry_subset_bodyCarrier (G k₁))
      (SmoothModelGrope4D.bdry_subset_bodyCarrier (G k₂))
  obtain ⟨U_sep, hUsep_open, hUsep_sub, hUsep_pw⟩ :=
    exists_pairwiseDisjoint_open_nhds_of_compact (fun k => Set.range (b_k k).map) hbk_cpt hbk_pw
  let K_far : Fin m → Set M := fun k =>
    F_base '' (handleToEuc4 '' {p : StandardHandle | (∀ l : Fin m, r l ≤ ‖(p.1 : Euc2) - c l‖) ∧
      (1 + ε_col) * r k ≤ ‖(p.1 : Euc2) - c k‖})
  let K_avoid : Fin m → Set M := fun k =>
    K_far k ∪
    (⋃ (l : Fin m) (_ : l ≠ k), SmoothModelGrope4D.bodyCarrier (G l)) ∪
    (⋃ j : Fin (G k).stage.toThickened.genus, (G k).stage.torusMap j '' modelPuncturedTorus4D) ∪
    (⋃ j : Fin (G k).stage.toThickened.genus, SmoothModelGrope4D.bodyCarrier ((G k).childA j)) ∪
    (⋃ j : Fin (G k).stage.toThickened.genus, SmoothModelGrope4D.bodyCarrier ((G k).childB j))
  have hKavoid_cl : ∀ k : Fin m, IsClosed (K_avoid k) := fun k => by
    have hc1 : IsCompact (K_far k) := by
      have hcl : IsClosed {p : StandardHandle | (∀ l : Fin m, r l ≤ ‖(p.1 : Euc2) - c l‖) ∧
          (1 + ε_col) * r k ≤ ‖(p.1 : Euc2) - c k‖} := by
        have hEq : {p : StandardHandle | (∀ l : Fin m, r l ≤ ‖(p.1 : Euc2) - c l‖) ∧
            (1 + ε_col) * r k ≤ ‖(p.1 : Euc2) - c k‖} =
            (⋂ l : Fin m, {p : StandardHandle | r l ≤ ‖(p.1 : Euc2) - c l‖}) ∩
            {p : StandardHandle | (1 + ε_col) * r k ≤ ‖(p.1 : Euc2) - c k‖} := by
          ext p; simp
        rw [hEq]
        exact (isClosed_iInter fun l => isClosed_le continuous_const
          (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm)).inter
          (isClosed_le continuous_const (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm))
      have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
      exact (hcl.isCompact.image isEmbedding_handleToEuc4.continuous).image_of_continuousOn
        (hFbase_cd.continuousOn.mono (by rintro _ ⟨p, hp, rfl⟩; exact hFbase_dom ⟨p, hp.1, rfl⟩))
    have hc2 : IsCompact (⋃ (l : Fin m) (_ : l ≠ k), SmoothModelGrope4D.bodyCarrier (G l)) :=
      isCompact_iUnion fun l => isCompact_iUnion fun _ => SmoothModelGrope4D.isCompact_bodyCarrier (G l)
    have hc3 : IsCompact (⋃ j : Fin (G k).stage.toThickened.genus, (G k).stage.torusMap j '' modelPuncturedTorus4D) :=
      isCompact_iUnion fun j => isCompact_modelPuncturedTorus4D.image_of_continuousOn
        (((G k).stage.contMDiffOn_torusMap j).continuousOn.mono ((G k).stage.torus_subset_dom j))
    have hc4 : IsCompact (⋃ j : Fin (G k).stage.toThickened.genus, SmoothModelGrope4D.bodyCarrier ((G k).childA j)) :=
      isCompact_iUnion fun j => SmoothModelGrope4D.isCompact_bodyCarrier ((G k).childA j)
    have hc5 : IsCompact (⋃ j : Fin (G k).stage.toThickened.genus, SmoothModelGrope4D.bodyCarrier ((G k).childB j)) :=
      isCompact_iUnion fun j => SmoothModelGrope4D.isCompact_bodyCarrier ((G k).childB j)
    exact ((((hc1.union hc2).union hc3).union hc4).union hc5).isClosed
  have hbk_disj_avoid : ∀ k : Fin m, Disjoint (Set.range (b_k k).map) (K_avoid k) := fun k => by
    have hd1 : Disjoint (Set.range (b_k k).map) (K_far k) := by
      rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ ⟨_, ⟨q, ⟨hqP, hqfar⟩, rfl⟩, hEq⟩
      rw [hb_k_eq k p] at hEq
      have haff_mem : affDisc4D (c k) (r k) (handleToEuc4 p.1) ∈ handleToEuc4 '' P_base := by
        let q' : StandardHandle := (⟨c k + r k • (p.1.1 : Euc2), by
          rw [mem_closedBall_zero_iff]
          calc ‖c k + r k • (p.1.1 : Euc2)‖ ≤ ‖c k‖ + ‖r k • (p.1.1 : Euc2)‖ := norm_add_le _ _
            _ = ‖c k‖ + r k := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hr0 k),
                mem_sphere_zero_iff_norm.mp p.2, mul_one]
            _ ≤ 1 := (hc_in k).le⟩, p.1.2)
        refine ⟨q', fun l => ?_, rfl⟩
        by_cases hlk : l = k
        · subst hlk; change r l ≤ ‖(c l + r l • (p.1.1 : Euc2)) - c l‖
          rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (hr0 l),
            mem_sphere_zero_iff_norm.mp p.2, mul_one]
        · have hsep := hc_disj hlk
          have htri := norm_sub_le (c k - c l) (-(r k • (p.1.1 : Euc2)))
          change r l ≤ ‖(c k + r k • (p.1.1 : Euc2)) - c l‖
          have hsub : c k - c l - -(r k • (p.1.1 : Euc2)) = (c k + r k • (p.1.1 : Euc2)) - c l := by abel
          have htri2 := norm_sub_le ((c k + r k • (p.1.1 : Euc2)) - c l) (r k • (p.1.1 : Euc2))
          have hsub2 : (c k + r k • (p.1.1 : Euc2)) - c l - r k • (p.1.1 : Euc2) = c k - c l := by abel
          rw [hsub2, norm_smul, Real.norm_eq_abs, abs_of_pos (hr0 k), mem_sphere_zero_iff_norm.mp p.2, mul_one] at htri2
          rw [norm_sub_rev (c k) (c l)] at htri2; linarith
      have hEqE := hFbase_inj haff_mem ⟨q, hqP, rfl⟩ hEq.symm
      have hq1 : (q.1 : Euc2) = c k + r k • (p.1.1 : Euc2) := by
        have := congrArg (fun z => (euc4ToEuc2Prod z).1) hEqE.symm
        simpa [handleToEuc4, affDisc4D, euc4ToEuc2Prod_euc2ProdToEuc4] using this
      rw [hq1, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (hr0 k),
        mem_sphere_zero_iff_norm.mp p.2, mul_one] at hqfar
      nlinarith [hεcol_pos, hr0 k]
    have hd2 : Disjoint (Set.range (b_k k).map) (⋃ (l : Fin m) (_ : l ≠ k), SmoothModelGrope4D.bodyCarrier (G l)) :=
      disjoint_iUnion_right.mpr fun l => disjoint_iUnion_right.mpr fun hlk =>
        (hG_pw hlk.symm).mono_left (SmoothModelGrope4D.bdry_subset_bodyCarrier (G k))
    have hd3 : Disjoint (Set.range (b_k k).map)
        (⋃ j : Fin (G k).stage.toThickened.genus, (G k).stage.torusMap j '' modelPuncturedTorus4D) :=
      disjoint_iUnion_right.mpr fun j => ((G k).stage.torus_disjoint_bdry j).symm
    have hd4 : Disjoint (Set.range (b_k k).map)
        (⋃ j : Fin (G k).stage.toThickened.genus, SmoothModelGrope4D.bodyCarrier ((G k).childA j)) :=
      disjoint_iUnion_right.mpr fun j => by
        rw [Set.disjoint_left]; intro y hyb hyA
        have hy0 : y ∈ SmoothModelGrope4D.bodyCarrier ((G k).childA j) ∩ (G k).stage.toThickened.thickening :=
          ⟨hyA, (G k).stage.toThickened.bdry_subset hyb⟩
        rw [(G k).childA_inter_stage j] at hy0
        exact Set.disjoint_left.mp ((G k).stage.torus_disjoint_bdry j)
          (((G k).stage.basisA_subset_bdry j).trans sdiff_subset hy0) hyb
    have hd5 : Disjoint (Set.range (b_k k).map)
        (⋃ j : Fin (G k).stage.toThickened.genus, SmoothModelGrope4D.bodyCarrier ((G k).childB j)) :=
      disjoint_iUnion_right.mpr fun j => by
        rw [Set.disjoint_left]; intro y hyb hyB
        have hy0 : y ∈ SmoothModelGrope4D.bodyCarrier ((G k).childB j) ∩ (G k).stage.toThickened.thickening :=
          ⟨hyB, (G k).stage.toThickened.bdry_subset hyb⟩
        rw [(G k).childB_inter_stage j] at hy0
        exact Set.disjoint_left.mp ((G k).stage.torus_disjoint_bdry j)
          (((G k).stage.basisB_subset_bdry j).trans sdiff_subset hy0) hyb
    exact Disjoint.union_right (Disjoint.union_right (Disjoint.union_right (Disjoint.union_right hd1 hd2) hd3) hd4) hd5
  let V : Fin m → Set M := fun k => V_amb ∩ U_sep k ∩ (K_avoid k)ᶜ
  have hV_open : ∀ k, IsOpen (V k) := fun k =>
    (hVamb_open.inter (hUsep_open k)).inter (hKavoid_cl k).isOpen_compl
  have hV_seam : ∀ k, Set.range (b_k k).map ⊆ V k := fun k y hy =>
    ⟨⟨hVamb_seam k hy, hUsep_sub k hy⟩, Set.disjoint_left.mp (hbk_disj_avoid k) hy⟩
  have hV_pw : Pairwise (Disjoint on V) := fun k₁ k₂ hne =>
    (hUsep_pw hne).mono (Set.inter_subset_left.trans Set.inter_subset_right)
      (Set.inter_subset_left.trans Set.inter_subset_right)
  -- Step 3: Glue each `(G k).stage.baseMap` into `F_base ∘ affDisc4D (c k) (r k)` via `glueSmooth4DAlongSeamWithInner_injOn`!
  let K_out_std : Set Euc4 := {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
    ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + ε_col ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
  have haff_Kout_sub_Pbase : ∀ k : Fin m, affDisc4D (c k) (r k) '' K_out_std ⊆ handleToEuc4 '' P_base := by
    rintro k _ ⟨z, ⟨hz1, hz2, hzv⟩, rfl⟩
    let u' : Euc2 := c k + r k • (euc4ToEuc2Prod z).1
    have hu'1 : ‖u'‖ ≤ 1 := by
      calc ‖c k + r k • (euc4ToEuc2Prod z).1‖ ≤ ‖c k‖ + ‖r k • (euc4ToEuc2Prod z).1‖ := norm_add_le _ _
        _ = ‖c k‖ + r k * ‖(euc4ToEuc2Prod z).1‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hr0 k)]
        _ ≤ ‖c k‖ + (1 + ε_col) * r k := by nlinarith [hr0 k]
        _ ≤ 1 := (hcol_in k).le
    let q : StandardHandle := (⟨u', mem_closedBall_zero_iff.mpr hu'1⟩, ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hzv⟩)
    refine ⟨q, fun l => ?_, rfl⟩
    by_cases hlk : l = k
    · subst hlk; change r l ≤ ‖(c l + r l • (euc4ToEuc2Prod z).1) - c l‖
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (hr0 l)]; nlinarith [hr0 l]
    · have hsep := hcol_disj hlk
      change r l ≤ ‖(c k + r k • (euc4ToEuc2Prod z).1) - c l‖
      have htri := norm_sub_le ((c k + r k • (euc4ToEuc2Prod z).1) - c l) (r k • (euc4ToEuc2Prod z).1)
      have hsub : (c k + r k • (euc4ToEuc2Prod z).1) - c l - r k • (euc4ToEuc2Prod z).1 = c k - c l := by abel
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (hr0 k), norm_sub_rev (c k) (c l)] at htri
      nlinarith [hr0 k, hr0 l, hεcol_pos]
  have hglue_each : ∀ k : Fin m,
      ∃ (δ : ℝ) (Wk : Set Euc4) (Fg : Euc4 → M),
        0 < δ ∧ δ ≤ 1 / 8 ∧ IsOpen Wk ∧
        (∀ z ∈ (G k).stage.baseOpenDom, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - δ → z ∈ Wk) ∧
        (handleToEuc4 '' puncturedDiscBase (G k).stage.toThickened.genus (G k).stage.genus_pos ∪ K_out_std) ⊆ Wk ∧
        ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Fg Wk ∧
        (∀ z ∈ Wk, Function.Bijective (fderiv ℝ (chartAt Euc4 (Fg z) ∘ Fg) z)) ∧
        (∀ z ∈ Wk, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - δ → Fg z = (G k).stage.baseMap z) ∧
        (∀ z ∈ Wk, 1 + ε_col / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ → Fg z = F_base (affDisc4D (c k) (r k) z)) ∧
        (∀ z, 1 - δ ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 1 →
          ‖(euc4ToEuc2Prod z).2‖ ≤ 1 → Fg z ∈ V k) ∧
        (∀ z, 1 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + ε_col →
          ‖(euc4ToEuc2Prod z).2‖ ≤ 1 → Fg z ∈ (F_base ∘ affDisc4D (c k) (r k)) '' K_out_std) ∧
        Set.InjOn Fg (handleToEuc4 '' puncturedDiscBase (G k).stage.toThickened.genus (G k).stage.genus_pos ∪ K_out_std) := by
    intro k
    let K_in_k : Set Euc4 := handleToEuc4 '' puncturedDiscBase (G k).stage.toThickened.genus (G k).stage.genus_pos
    have hKin_cpt : IsCompact K_in_k :=
      (isCompact_puncturedDiscBase _ (G k).stage.genus_pos).image isEmbedding_handleToEuc4.continuous
    have hKin_le1 : ∀ z ∈ K_in_k, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 := by
      rintro _ ⟨p, -, rfl⟩; simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.1.2
    have hKin_v : ∀ z ∈ K_in_k, ‖(euc4ToEuc2Prod z).2‖ ≤ 1 := by
      rintro _ ⟨p, -, rfl⟩; simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2
    have hKin_collar : {z : Euc4 | (1 / 4 : ℝ) ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ K_in_k := by
      intro z ⟨h1, h2, hv⟩
      let p : StandardHandle := (⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr h2⟩,
        ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hv⟩)
      refine ⟨p, fun j => ?_, euc2ProdToEuc4_euc4ToEuc2Prod z⟩
      by_contra hlt; push Not at hlt
      have hlt4 := punctureBall_norm_lt_quarter (G k).stage.genus_pos j hlt.le
      change ‖(euc4ToEuc2Prod z).1‖ < 1 / 4 at hlt4; linarith
    let Uout_k : Set Euc4 := affDisc4D (c k) (r k) ⁻¹' U_base
    have hUout_open : IsOpen Uout_k := hUbase_open.preimage (contDiff_affDisc4D (c k) (r k)).continuous
    have hOut_sub : K_out_std ⊆ Uout_k := fun z hz => hFbase_dom (haff_Kout_sub_Pbase k ⟨z, hz, rfl⟩)
    have hFout_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (F_base ∘ affDisc4D (c k) (r k)) Uout_k :=
      hFbase_cd.comp (contDiff_affDisc4D (c k) (r k)).contMDiff.contMDiffOn fun _ hz => hz
    have hFout_bij : ∀ z ∈ Uout_k, Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((F_base ∘ affDisc4D (c k) (r k)) z) ∘ (F_base ∘ affDisc4D (c k) (r k))) z) := fun z hz => by
      have hcd1 : ContDiffAt ℝ ∞ (chartAt Euc4 (F_base (affDisc4D (c k) (r k) z)) ∘ F_base) (affDisc4D (c k) (r k) z) :=
        contMDiffAt_iff_contDiffAt.mp <|
          ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
            (hFbase_cd.contMDiffAt (hUbase_open.mem_nhds hz))
      change Function.Bijective (fderiv ℝ ((chartAt Euc4 (F_base (affDisc4D (c k) (r k) z)) ∘ F_base) ∘
        affDisc4D (c k) (r k)) z)
      rw [fderiv_comp z (hcd1.differentiableAt (by simp)) ((contDiff_affDisc4D (c k) (r k)).differentiable (by simp) z)]
      exact (hFbase_bij _ hz).comp (affDisc4D_bijective_fderiv (c k) (hr0 k).ne' z)
    have hFout_inj : Set.InjOn (F_base ∘ affDisc4D (c k) (r k)) K_out_std := fun z₁ hz₁ z₂ hz₂ hEq => by
      have hE := hFbase_inj (haff_Kout_sub_Pbase k ⟨z₁, hz₁, rfl⟩) (haff_Kout_sub_Pbase k ⟨z₂, hz₂, rfl⟩) hEq
      have hL := congrArg (affDisc4DInv (c k) (r k)) hE
      rwa [affDisc4D_leftInv (c k) (hr0 k).ne', affDisc4D_leftInv (c k) (hr0 k).ne'] at hL
    have hAgree : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
        (G k).stage.baseMap z = (F_base ∘ affDisc4D (c k) (r k)) z := fun z h1 h2 => by
      let p : attachingRegion := ⟨(⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr h1.le⟩,
        ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr h2⟩), mem_sphere_zero_iff_norm.mpr h1⟩
      have hz_eq : handleToEuc4 p.1 = z := euc2ProdToEuc4_euc4ToEuc2Prod z
      rw [← hz_eq, (G k).stage.agrees_b p, hb_k_eq k p]; rfl
    have hDisj : Disjoint
        ((G k).stage.baseMap '' (K_in_k ∩ {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1}))
        ((F_base ∘ affDisc4D (c k) (r k)) '' K_out_std) := by
      rw [Set.disjoint_left]
      rintro y ⟨z, ⟨⟨p, hp, rfl⟩, hlt1⟩, rfl⟩ ⟨w, hw, hEq⟩
      have hy_body : (G k).stage.baseMap (handleToEuc4 p) ∈ SmoothModelGrope4D.bodyCarrier (G k) :=
        SmoothModelGrope4D.stage_base_subset_bodyCarrier (G k) ⟨handleToEuc4 p, ⟨p, hp, rfl⟩, rfl⟩
      have hy_base : (G k).stage.baseMap (handleToEuc4 p) ∈ baseImg :=
        ⟨affDisc4D (c k) (r k) w, haff_Kout_sub_Pbase k ⟨w, hw, rfl⟩, hEq⟩
      have hy_bk : (G k).stage.baseMap (handleToEuc4 p) ∈ Set.range (b_k k).map :=
        (hG_inter_base k) ▸ ⟨hy_body, hy_base⟩
      rcases hy_bk with ⟨q, hqEq⟩
      rw [← (G k).stage.agrees_b q] at hqEq
      have hq_mem : handleToEuc4 q.1 ∈ K_in_k := ⟨q.1, fun j => by
        by_contra hlt; push Not at hlt
        have := punctureBall_norm_lt_quarter (G k).stage.genus_pos j hlt.le
        have hq1 : ‖(q.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2; linarith, rfl⟩
      have hpq := (G k).stage.injOn_base ⟨p, hp, rfl⟩ hq_mem hqEq.symm
      have h1 : ‖(euc4ToEuc2Prod (handleToEuc4 q.1)).1‖ = 1 := by
        simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_sphere_zero_iff_norm.mp q.2
      rw [← hpq] at h1; linarith [show ‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖ < 1 from hlt1]
    have hSeam_V : (F_base ∘ affDisc4D (c k) (r k)) ''
        {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ = 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ V k := by
      rintro _ ⟨z, ⟨h1, h2⟩, rfl⟩
      let p : attachingRegion := ⟨(⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr h1.le⟩,
        ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr h2⟩), mem_sphere_zero_iff_norm.mpr h1⟩
      have hz_eq : handleToEuc4 p.1 = z := euc2ProdToEuc4_euc4ToEuc2Prod z
      apply hV_seam k; refine ⟨p, ?_⟩; rw [hb_k_eq k p, hz_eq]; rfl
    exact glueSmooth4DAlongSeamWithInner_injOn (r_in := 1 / 4) (by norm_num) hεcol_pos hεcol_le
      zero_lt_one le_rfl hUout_open (G k).stage.isOpen_baseOpenDom (hV_open k)
      hKin_cpt (G k).stage.base_subset_dom hKin_le1 hKin_v hKin_collar
      hOut_sub hFout_cd hFout_bij hFout_inj (G k).stage.contMDiffOn_baseMap
      (G k).stage.bij_fderiv_baseMap (G k).stage.injOn_base hAgree hDisj hSeam_V
  choose δk Wk Fgk hδk_pos hδk_le8 hWk_open hWk_in hWk_sub hFgk_cd hFgk_bij
    hFgk_in hFgk_out hFgk_V hFgk_out_img hFgk_inj using hglue_each
  -- Step 4: Patch `F_base` and all `m` `Fgk k ∘ affDisc4DInv (c k) (r k)` into ONE smooth map `F_tot` on open `U_tot`!
  let F_tot : Euc4 → M := fun z =>
    if h : ∃ k : Fin m, ‖(euc4ToEuc2Prod z).1 - c k‖ < (1 + ε_col) * r k then
      Fgk h.choose (affDisc4DInv (c h.choose) (r h.choose) z)
    else F_base z
  have hdisc_unique : ∀ {k₁ k₂ : Fin m} {z : Euc4},
      ‖(euc4ToEuc2Prod z).1 - c k₁‖ < (1 + ε_col) * r k₁ →
      ‖(euc4ToEuc2Prod z).1 - c k₂‖ < (1 + ε_col) * r k₂ → k₁ = k₂ := fun {k₁ k₂ z} h1 h2 => by
    by_contra hne
    have hsep := hcol_disj hne
    have htri := norm_sub_le ((euc4ToEuc2Prod z).1 - c k₂) ((euc4ToEuc2Prod z).1 - c k₁)
    have hsub : (euc4ToEuc2Prod z).1 - c k₂ - ((euc4ToEuc2Prod z).1 - c k₁) = c k₁ - c k₂ := by abel
    rw [hsub] at htri; linarith
  have hFtot_in_k : ∀ (k : Fin m) (z : Euc4), ‖(euc4ToEuc2Prod z).1 - c k‖ < (1 + ε_col) * r k →
      F_tot z = Fgk k (affDisc4DInv (c k) (r k) z) := fun k z hz => by
    have hex : ∃ l : Fin m, ‖(euc4ToEuc2Prod z).1 - c l‖ < (1 + ε_col) * r l := ⟨k, hz⟩
    dsimp only [F_tot]; rw [dite_eq_left hex]
    have hEqk : hex.choose = k := hdisc_unique hex.choose_spec hz
    rw [hEqk]
  have hFtot_out : ∀ z : Euc4, (∀ k : Fin m, (1 + ε_col) * r k ≤ ‖(euc4ToEuc2Prod z).1 - c k‖) →
      F_tot z = F_base z := fun z hz => by
    have hno : ¬ ∃ l : Fin m, ‖(euc4ToEuc2Prod z).1 - c l‖ < (1 + ε_col) * r l := by
      rintro ⟨l, hl⟩; linarith [hz l]
    dsimp only [F_tot]; exact dite_eq_right hno
  let Uk : Fin m → Set Euc4 := fun k =>
    (affDisc4DInv (c k) (r k) ⁻¹' Wk k) ∩ {z : Euc4 | ‖(euc4ToEuc2Prod z).1 - c k‖ < (1 + ε_col) * r k}
  let Uout_glob : Set Euc4 :=
    U_base ∩ (⋂ k : Fin m, {z : Euc4 | (1 + ε_col / 2) * r k < ‖(euc4ToEuc2Prod z).1 - c k‖}) ∩
    (⋂ k : Fin m, (affDisc4DInv (c k) (r k) ⁻¹' Wk k) ∪ {z : Euc4 | (1 + ε_col) * r k < ‖(euc4ToEuc2Prod z).1 - c k‖})
  let U_tot : Set Euc4 := (⋃ k : Fin m, Uk k) ∪ Uout_glob
  have hUk_open : ∀ k, IsOpen (Uk k) := fun k =>
    ((hWk_open k).preimage (contDiff_affDisc4DInv (c k) (r k)).continuous).inter
      (isOpen_lt (euc4FstCLM.continuous.sub continuous_const).norm continuous_const)
  have hUout_glob_open : IsOpen Uout_glob :=
    (hUbase_open.inter (isOpen_iInter_of_finite fun k =>
      isOpen_lt continuous_const (euc4FstCLM.continuous.sub continuous_const).norm)).inter
      (isOpen_iInter_of_finite fun k =>
        ((hWk_open k).preimage (contDiff_affDisc4DInv (c k) (r k)).continuous).union
          (isOpen_lt continuous_const (euc4FstCLM.continuous.sub continuous_const).norm))
  have hUtot_open : IsOpen U_tot := (isOpen_iUnion hUk_open).union hUout_glob_open
  have hFtot_Uout_glob : ∀ z ∈ Uout_glob, F_tot z = F_base z := fun z hz => by
    by_cases hex : ∃ k : Fin m, ‖(euc4ToEuc2Prod z).1 - c k‖ < (1 + ε_col) * r k
    · rcases hex with ⟨k, hlt⟩
      rw [hFtot_in_k k z hlt]
      have hzWk : affDisc4DInv (c k) (r k) z ∈ Wk k :=
        (mem_iInter.mp hz.2 k).resolve_right (fun h => by linarith [show (1 + ε_col) * r k < ‖(euc4ToEuc2Prod z).1 - c k‖ from h])
      have hge : 1 + ε_col / 2 ≤ ‖(euc4ToEuc2Prod (affDisc4DInv (c k) (r k) z)).1‖ := by
        simp only [affDisc4DInv, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
          abs_inv, abs_of_pos (hr0 k)]
        rw [inv_mul_eq_div, le_div_iff₀ (hr0 k)]
        exact (show (1 + ε_col / 2) * r k < ‖(euc4ToEuc2Prod z).1 - c k‖ from mem_iInter.mp hz.1.2 k).le
      rw [hFgk_out k _ hzWk hge, affDisc4D_rightInv (c k) (hr0 k).ne']
    · push Not at hex; exact hFtot_out z hex
  have hFtot_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_tot U_tot := by
    intro z hz
    rcases hz with hzk | hzo
    · rcases mem_iUnion.mp hzk with ⟨k, hzk⟩
      have hmd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Fgk k ∘ affDisc4DInv (c k) (r k)) z :=
        ((hFgk_cd k).contMDiffAt ((hWk_open k).mem_nhds hzk.1)).comp z
          (contDiff_affDisc4DInv (c k) (r k)).contMDiff.contMDiffAt
      exact (hmd.congr_of_eventuallyEq (Filter.eventually_of_mem ((hUk_open k).mem_nhds hzk)
        (fun w hw => hFtot_in_k k w hw.2))).contMDiffWithinAt
    · exact ((hFbase_cd.contMDiffAt (hUbase_open.mem_nhds hzo.1.1)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hUout_glob_open.mem_nhds hzo) hFtot_Uout_glob)).contMDiffWithinAt
  have hFtot_bij : ∀ z ∈ U_tot, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_tot z) ∘ F_tot) z) := by
    intro z hz
    rcases hz with hzk | hzo
    · rcases mem_iUnion.mp hzk with ⟨k, hzk⟩
      have hev : (chartAt Euc4 (F_tot z) ∘ F_tot) =ᶠ[𝓝 z]
          ((chartAt Euc4 (Fgk k (affDisc4DInv (c k) (r k) z)) ∘ Fgk k) ∘ affDisc4DInv (c k) (r k)) := by
        filter_upwards [(hUk_open k).mem_nhds hzk] with w hw
        simp only [Function.comp_def, hFtot_in_k k w hw.2, hFtot_in_k k z hzk.2]
      have hcd1 : ContDiffAt ℝ ∞ (chartAt Euc4 (Fgk k (affDisc4DInv (c k) (r k) z)) ∘ Fgk k)
          (affDisc4DInv (c k) (r k) z) :=
        contMDiffAt_iff_contDiffAt.mp <|
          ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
            ((hFgk_cd k).contMDiffAt ((hWk_open k).mem_nhds hzk.1))
      rw [hev.fderiv_eq, fderiv_comp z (hcd1.differentiableAt (by simp))
        ((contDiff_affDisc4DInv (c k) (r k)).differentiable (by simp) z)]
      exact (hFgk_bij k _ hzk.1).comp (affDisc4DInv_bijective_fderiv (c k) (hr0 k).ne' z)
    · have hev : (chartAt Euc4 (F_tot z) ∘ F_tot) =ᶠ[𝓝 z] (chartAt Euc4 (F_base z) ∘ F_base) := by
        filter_upwards [hUout_glob_open.mem_nhds hzo] with w hw
        simp only [Function.comp_def, hFtot_Uout_glob w hw, hFtot_Uout_glob z hzo]
      rw [hev.fderiv_eq]; exact hFbase_bij z hzo.1.1
  -- Step 5: Index all `g_tot = ∑ k, (G k).stage.toThickened.genus ≥ 1` punctures across all `m` discs!
  let Idx := Σ k : Fin m, Fin (G k).stage.toThickened.genus
  let g_tot : ℕ := Fintype.card Idx
  have hg_tot : 1 ≤ g_tot := by
    have hk0 : Fin m := ⟨0, hm⟩
    have hj0 : Fin (G hk0).stage.toThickened.genus := ⟨0, (G hk0).stage.genus_pos⟩
    have : Nonempty Idx := ⟨⟨hk0, hj0⟩⟩
    exact Fintype.card_pos
  let eIdx : Fin g_tot ≃ Idx := (Fintype.equivFin Idx).symm
  let uP : Fin g_tot → Euc2 := fun idx =>
    let ⟨k, j⟩ := eIdx idx
    c k + r k • punctureCenter (G k).stage.toThickened.genus j
  let δP : Fin g_tot → ℝ := fun idx =>
    let ⟨k, _⟩ := eIdx idx
    r k * punctureRadius (G k).stage.toThickened.genus
  have huP_eq_val : ∀ idx : Fin g_tot,
      uP idx = c (eIdx idx).1 + r (eIdx idx).1 • punctureCenter (G (eIdx idx).1).stage.toThickened.genus (eIdx idx).2 :=
    fun _ => rfl
  have hδP_eq_val : ∀ idx : Fin g_tot,
      δP idx = r (eIdx idx).1 * punctureRadius (G (eIdx idx).1).stage.toThickened.genus :=
    fun _ => rfl
  have hδP0 : ∀ idx, 0 < δP idx := fun idx => by
    dsimp only [δP]; exact mul_pos (hr0 _) (punctureRadius_pos (G _).stage.genus_pos)
  have huP_in_k : ∀ (k : Fin m) (j : Fin (G k).stage.toThickened.genus),
      ‖(c k + r k • punctureCenter (G k).stage.toThickened.genus j) - c k‖ +
      r k * punctureRadius (G k).stage.toThickened.genus < (1 / 4 : ℝ) * r k := fun k j => by
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (hr0 k)]
    have h4 := punctureCenter_norm_add_radius_lt_quarter (G k).stage.genus_pos j
    nlinarith [hr0 k]
  have huP_in : ∀ idx, ‖uP idx‖ + δP idx < 1 := fun idx => by
    let k := (eIdx idx).1; let j := (eIdx idx).2
    have h1 := huP_in_k k j
    have htri := norm_add_le (c k) (r k • punctureCenter (G k).stage.toThickened.genus j)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hr0 k)] at htri
    have h4 := punctureCenter_norm_add_radius_lt_quarter (G k).stage.genus_pos j
    have hc := hc_in k
    change ‖c k + r k • punctureCenter (G k).stage.toThickened.genus j‖ +
      r k * punctureRadius (G k).stage.toThickened.genus < 1
    nlinarith [hr0 k]
  have huP_disj : Pairwise fun idx₁ idx₂ => δP idx₁ + δP idx₂ < ‖uP idx₁ - uP idx₂‖ := fun idx₁ idx₂ hne => by
    have hne' : eIdx idx₁ ≠ eIdx idx₂ := fun h => hne (eIdx.injective h)
    rcases h1 : eIdx idx₁ with ⟨k₁, j₁⟩
    rcases h2 : eIdx idx₂ with ⟨k₂, j₂⟩
    dsimp only [uP, δP]; rw [h1, h2]
    by_cases hk : k₁ = k₂
    · subst hk
      have hjne : j₁ ≠ j₂ := fun hj => hne' (by rw [h1, h2, hj])
      have hsep := punctureCenter_sep (G k₁).stage.genus_pos hjne
      have hrad : punctureRadius (G k₁).stage.toThickened.genus =
          1 / (16 * ((G k₁).stage.toThickened.genus : ℝ)) := rfl
      have hsub : c k₁ + r k₁ • punctureCenter (G k₁).stage.toThickened.genus j₁ -
          (c k₁ + r k₁ • punctureCenter (G k₁).stage.toThickened.genus j₂) =
          r k₁ • (punctureCenter (G k₁).stage.toThickened.genus j₁ -
            punctureCenter (G k₁).stage.toThickened.genus j₂) := by rw [smul_sub]; abel
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (hr0 k₁)]
      have hrad_pos := punctureRadius_pos (G k₁).stage.genus_pos
      nlinarith [hr0 k₁, hrad]
    · have hsep := hc_disj hk
      have h4₁ := punctureCenter_norm_add_radius_lt_quarter (G k₁).stage.genus_pos j₁
      have h4₂ := punctureCenter_norm_add_radius_lt_quarter (G k₂).stage.genus_pos j₂
      have htri : ‖c k₁ - c k₂‖ ≤
          ‖(c k₁ + r k₁ • punctureCenter (G k₁).stage.toThickened.genus j₁) -
            (c k₂ + r k₂ • punctureCenter (G k₂).stage.toThickened.genus j₂)‖ +
          ‖r k₁ • punctureCenter (G k₁).stage.toThickened.genus j₁‖ +
          ‖r k₂ • punctureCenter (G k₂).stage.toThickened.genus j₂‖ := by
        have hEq : c k₁ - c k₂ =
            ((c k₁ + r k₁ • punctureCenter (G k₁).stage.toThickened.genus j₁) -
              (c k₂ + r k₂ • punctureCenter (G k₂).stage.toThickened.genus j₂)) -
            r k₁ • punctureCenter (G k₁).stage.toThickened.genus j₁ +
            r k₂ • punctureCenter (G k₂).stage.toThickened.genus j₂ := by abel
        calc ‖c k₁ - c k₂‖
            ≤ ‖((c k₁ + r k₁ • punctureCenter (G k₁).stage.toThickened.genus j₁) -
                (c k₂ + r k₂ • punctureCenter (G k₂).stage.toThickened.genus j₂)) -
              r k₁ • punctureCenter (G k₁).stage.toThickened.genus j₁‖ +
              ‖r k₂ • punctureCenter (G k₂).stage.toThickened.genus j₂‖ := by rw [hEq]; exact norm_add_le _ _
          _ ≤ ‖(c k₁ + r k₁ • punctureCenter (G k₁).stage.toThickened.genus j₁) -
                (c k₂ + r k₂ • punctureCenter (G k₂).stage.toThickened.genus j₂)‖ +
              ‖r k₁ • punctureCenter (G k₁).stage.toThickened.genus j₁‖ +
              ‖r k₂ • punctureCenter (G k₂).stage.toThickened.genus j₂‖ := by
                have hns := norm_sub_le ((c k₁ + r k₁ • punctureCenter (G k₁).stage.toThickened.genus j₁) -
                  (c k₂ + r k₂ • punctureCenter (G k₂).stage.toThickened.genus j₂))
                  (r k₁ • punctureCenter (G k₁).stage.toThickened.genus j₁)
                linarith
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hr0 k₁), abs_of_pos (hr0 k₂)] at htri
      nlinarith [hr0 k₁, hr0 k₂]
  -- Helper: any `p ∈ P_tot` inside `ball (c k) (r k)` transforms under `affDisc4DInv (c k) (r k)` into `puncturedDiscBase`!
  let P_tot : Set StandardHandle := {p : StandardHandle | ∀ idx : Fin g_tot, δP idx ≤ ‖(p.1 : Euc2) - uP idx‖}
  have hPtot_in_k : ∀ (k : Fin m) (p : StandardHandle), p ∈ P_tot → ‖(p.1 : Euc2) - c k‖ ≤ r k →
      affDisc4DInv (c k) (r k) (handleToEuc4 p) ∈
        handleToEuc4 '' puncturedDiscBase (G k).stage.toThickened.genus (G k).stage.genus_pos := by
    intro k p hp hdist
    let u' : Euc2 := (r k)⁻¹ • ((p.1 : Euc2) - c k)
    have hu'1 : ‖u'‖ ≤ 1 := by
      dsimp only [u']; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hr0 k),
        inv_mul_eq_div, div_le_one (hr0 k)]; exact hdist
    let q : StandardHandle := (⟨u', mem_closedBall_zero_iff.mpr hu'1⟩, p.2)
    refine ⟨q, fun j => ?_, rfl⟩
    let idx : Fin g_tot := eIdx.symm ⟨k, j⟩
    have hp_idx := hp idx
    have heIdx : eIdx idx = ⟨k, j⟩ := eIdx.apply_symm_apply ⟨k, j⟩
    have huP_eq : uP idx = c k + r k • punctureCenter (G k).stage.toThickened.genus j := by
      dsimp only [uP]; rw [heIdx]
    have hδP_eq : δP idx = r k * punctureRadius (G k).stage.toThickened.genus := by
      dsimp only [δP]; rw [heIdx]
    rw [huP_eq, hδP_eq] at hp_idx
    change punctureRadius (G k).stage.toThickened.genus ≤
      ‖(r k)⁻¹ • ((p.1 : Euc2) - c k) - punctureCenter (G k).stage.toThickened.genus j‖
    have hEq : (r k)⁻¹ • ((p.1 : Euc2) - c k) - punctureCenter (G k).stage.toThickened.genus j =
        (r k)⁻¹ • ((p.1 : Euc2) - (c k + r k • punctureCenter (G k).stage.toThickened.genus j)) := by
      ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [(hr0 k).ne']; ring
    rw [hEq, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hr0 k), inv_mul_eq_div, le_div_iff₀ (hr0 k)]
    linarith
  have hFtot_dom : handleToEuc4 '' P_tot ⊆ U_tot := by
    rintro _ ⟨p, hp, rfl⟩
    by_cases hex : ∃ k : Fin m, ‖(p.1 : Euc2) - c k‖ < (1 + ε_col) * r k
    · rcases hex with ⟨k, hlt⟩
      left; refine mem_iUnion.mpr ⟨k, ?_, by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hlt⟩
      by_cases hle : ‖(p.1 : Euc2) - c k‖ ≤ r k
      · exact hWk_sub k (Or.inl (hPtot_in_k k p hp hle))
      · push Not at hle
        exact hWk_sub k (Or.inr ⟨by
          simp only [affDisc4DInv, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
            abs_inv, abs_of_pos (hr0 k)]
          rw [inv_mul_eq_div, one_le_div (hr0 k)]; exact hle.le,
          by
            simp only [affDisc4DInv, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
              abs_inv, abs_of_pos (hr0 k)]
            rw [inv_mul_eq_div, div_le_iff₀ (hr0 k)]; exact hlt.le,
          by simpa [affDisc4DInv, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2⟩)
    · push Not at hex
      right
      refine ⟨⟨hFbase_dom ⟨p, fun k => by nlinarith [hex k, hεcol_pos, hr0 k], rfl⟩,
        mem_iInter.mpr fun k => by
          change (1 + ε_col / 2) * r k < ‖(euc4ToEuc2Prod (handleToEuc4 p)).1 - c k‖
          simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; nlinarith [hex k, hεcol_pos, hr0 k]⟩,
        mem_iInter.mpr fun k => ?_⟩
      by_cases hgt : (1 + ε_col) * r k < ‖(p.1 : Euc2) - c k‖
      · exact Or.inr (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hgt)
      · left; exact hWk_sub k (Or.inr ⟨by
          simp only [affDisc4DInv, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
            abs_inv, abs_of_pos (hr0 k)]
          rw [inv_mul_eq_div, one_le_div (hr0 k)]; nlinarith [hex k, hεcol_pos, hr0 k],
          by
            simp only [affDisc4DInv, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
              abs_inv, abs_of_pos (hr0 k)]
            rw [inv_mul_eq_div, div_le_iff₀ (hr0 k)]; linarith,
          by simpa [affDisc4DInv, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2⟩)
  -- Classify `F_tot (handleToEuc4 p)` for `p ∈ P_tot`:
  have hFtot_class : ∀ p ∈ P_tot,
      (∃ k : Fin m, ‖(p.1 : Euc2) - c k‖ ≤ (1 - δk k) * r k ∧
        F_tot (handleToEuc4 p) = (G k).stage.baseMap (affDisc4DInv (c k) (r k) (handleToEuc4 p)) ∧
        F_tot (handleToEuc4 p) ∈ (G k).stage.baseMap '' (handleToEuc4 '' puncturedDiscBase (G k).stage.toThickened.genus (G k).stage.genus_pos)) ∨
      (∃ k : Fin m, (1 - δk k) * r k < ‖(p.1 : Euc2) - c k‖ ∧ ‖(p.1 : Euc2) - c k‖ ≤ r k ∧
        F_tot (handleToEuc4 p) ∈ V k) ∨
      (∃ k : Fin m, r k < ‖(p.1 : Euc2) - c k‖ ∧ ‖(p.1 : Euc2) - c k‖ < (1 + ε_col) * r k ∧
        F_tot (handleToEuc4 p) ∈ (F_base ∘ affDisc4D (c k) (r k)) '' K_out_std) ∨
      ((∀ k : Fin m, (1 + ε_col) * r k ≤ ‖(p.1 : Euc2) - c k‖) ∧
        F_tot (handleToEuc4 p) = F_base (handleToEuc4 p)) := by
    intro p hp
    by_cases hex : ∃ k : Fin m, ‖(p.1 : Euc2) - c k‖ < (1 + ε_col) * r k
    · rcases hex with ⟨k, hlt⟩
      have hFk := hFtot_in_k k (handleToEuc4 p) (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hlt)
      by_cases h1 : ‖(p.1 : Euc2) - c k‖ ≤ (1 - δk k) * r k
      · left; refine ⟨k, h1, ?_, ?_⟩
        · rw [hFk, hFgk_in k _ (hWk_sub k (Or.inl (hPtot_in_k k p hp (by nlinarith [hδk_pos k, hr0 k]))))]
          simp only [affDisc4DInv, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
            abs_inv, abs_of_pos (hr0 k)]
          rw [inv_mul_eq_div, div_le_iff₀ (hr0 k)]; exact h1
        · rw [hFk, hFgk_in k _ (hWk_sub k (Or.inl (hPtot_in_k k p hp (by nlinarith [hδk_pos k, hr0 k]))))]
          · exact ⟨_, hPtot_in_k k p hp (by nlinarith [hδk_pos k, hr0 k]), rfl⟩
          · simp only [affDisc4DInv, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
              abs_inv, abs_of_pos (hr0 k)]
            rw [inv_mul_eq_div, div_le_iff₀ (hr0 k)]; exact h1
      · push Not at h1
        by_cases h2 : ‖(p.1 : Euc2) - c k‖ ≤ r k
        · right; left; refine ⟨k, h1, h2, ?_⟩
          rw [hFk]; refine hFgk_V k _ ?_ ?_ ?_
          · simp only [affDisc4DInv, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
              abs_inv, abs_of_pos (hr0 k)]
            rw [inv_mul_eq_div, le_div_iff₀ (hr0 k)]; exact h1.le
          · simp only [affDisc4DInv, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
              abs_inv, abs_of_pos (hr0 k)]
            rw [inv_mul_eq_div, div_le_iff₀ (hr0 k)]; linarith
          · simpa [affDisc4DInv, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2
        · push Not at h2
          right; right; left; refine ⟨k, h2, hlt, ?_⟩
          rw [hFk]; refine hFgk_out_img k _ ?_ ?_ ?_
          · simp only [affDisc4DInv, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
              abs_inv, abs_of_pos (hr0 k)]
            rw [inv_mul_eq_div, one_le_div (hr0 k)]; exact h2.le
          · simp only [affDisc4DInv, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
              abs_inv, abs_of_pos (hr0 k)]
            rw [inv_mul_eq_div, div_le_iff₀ (hr0 k)]; exact hlt.le
          · simpa [affDisc4DInv, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2
    · push Not at hex
      right; right; right
      exact ⟨hex, hFtot_out (handleToEuc4 p) fun k => by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hex k⟩
  -- Helper: image of `F_tot '' (handleToEuc4 '' P_tot)` lies in `baseImg ∪ (⋃ k, (G k).bodyCarrier) ∪ V_amb` and is disjoint from `K`:
  have hFtot_range_sub : F_tot '' (handleToEuc4 '' P_tot) ⊆
      baseImg ∪ (⋃ k : Fin m, SmoothModelGrope4D.bodyCarrier (G k)) ∪ V_amb := by
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    rcases hFtot_class p hp with ⟨k, _, _, hGk⟩ | ⟨k, _, _, hVk⟩ | ⟨k, _, _, hOutk⟩ | ⟨hfar, hEq⟩
    · left; right; exact mem_iUnion.mpr ⟨k, SmoothModelGrope4D.stage_base_subset_bodyCarrier (G k) hGk⟩
    · exact Or.inr hVk.1.1
    · left; left; rcases hOutk with ⟨w, hw, hwEq⟩
      exact ⟨affDisc4D (c k) (r k) w, haff_Kout_sub_Pbase k ⟨w, hw, rfl⟩, hwEq⟩
    · left; left; rw [hEq]
      exact ⟨handleToEuc4 p, ⟨p, fun k => by nlinarith [hfar k, hεcol_pos, hr0 k], rfl⟩, rfl⟩
  have hFtot_K : Disjoint (F_tot '' (handleToEuc4 '' P_tot)) K := by
    refine (Disjoint.union_left (Disjoint.union_left hFbase_K (disjoint_iUnion_left.mpr fun k => ?_)) hVamb_K).mono_left hFtot_range_sub
    -- `(G k).bodyCarrier` is disjoint from `K`:
    have hbody_K : ∀ {h : ℕ} {b' : FramedDiskBoundary M K} (G' : SmoothModelGrope4D b' h),
        Disjoint (SmoothModelGrope4D.bodyCarrier G') K := by
      intro h; induction h with
      | zero => intro b' _; exact b'.disjoint_obstacle
      | succ h' ih =>
        intro b' G'
        exact Disjoint.union_left
          (Disjoint.union_left G'.stage.toThickened.disjoint_K (disjoint_iUnion_left.mpr fun j => ih (G'.childA j)))
          (disjoint_iUnion_left.mpr fun j => ih (G'.childB j))
    exact hbody_K (G k)
  -- Global injectivity of `F_tot` on `handleToEuc4 '' P_tot`:
  have hFtot_inj : Set.InjOn F_tot (handleToEuc4 '' P_tot) := by
    have hdisj_G_far : ∀ (k : Fin m) {p : StandardHandle}, p ∈ P_tot → ‖(p.1 : Euc2) - c k‖ ≤ (1 - δk k) * r k →
        ∀ {q : StandardHandle}, q ∈ P_tot → (∀ l, (1 + ε_col) * r l ≤ ‖(q.1 : Euc2) - c l‖) →
        F_tot (handleToEuc4 p) ≠ F_tot (handleToEuc4 q) := by
      intro k p hp hp1 q hq hqfar hEq
      have hp_eq : F_tot (handleToEuc4 p) = (G k).stage.baseMap (affDisc4DInv (c k) (r k) (handleToEuc4 p)) := by
        rw [hFtot_in_k k _ (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using
            (show ‖(p.1 : Euc2) - c k‖ < (1 + ε_col) * r k by nlinarith [hδk_pos k, hεcol_pos, hr0 k])),
          hFgk_in k _ (hWk_sub k (Or.inl (hPtot_in_k k p hp (by nlinarith [hδk_pos k, hr0 k]))))]
        simp only [affDisc4DInv, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
          abs_inv, abs_of_pos (hr0 k)]
        rw [inv_mul_eq_div, div_le_iff₀ (hr0 k)]; exact hp1
      have hq_eq : F_tot (handleToEuc4 q) = F_base (handleToEuc4 q) :=
        hFtot_out _ fun l => by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hqfar l
      have hy_body : F_tot (handleToEuc4 p) ∈ SmoothModelGrope4D.bodyCarrier (G k) := by
        rw [hp_eq]; exact SmoothModelGrope4D.stage_base_subset_bodyCarrier (G k)
          ⟨_, hPtot_in_k k p hp (by nlinarith [hδk_pos k, hr0 k]), rfl⟩
      have hy_base : F_tot (handleToEuc4 p) ∈ baseImg := by
        rw [hEq, hq_eq]; exact ⟨handleToEuc4 q, ⟨q, fun l => by nlinarith [hqfar l, hεcol_pos, hr0 l], rfl⟩, rfl⟩
      have hy_bk : F_tot (handleToEuc4 p) ∈ Set.range (b_k k).map := (hG_inter_base k) ▸ ⟨hy_body, hy_base⟩
      have hq_far_mem : F_tot (handleToEuc4 p) ∈ K_far k := by
        rw [hEq, hq_eq]; exact ⟨handleToEuc4 q, ⟨q, ⟨fun l => by nlinarith [hqfar l, hεcol_pos, hr0 l], hqfar k⟩, rfl⟩, rfl⟩
      exact Set.disjoint_left.mp (hbk_disj_avoid k) hy_bk (Or.inl (Or.inl (Or.inl (Or.inl hq_far_mem))))
    -- Classify every `p ∈ P_tot` into either inside some collar `{‖p.1 - c k‖ < (1 + ε_col) * r k}` or far `{∀ l, ≥ (1+ε_col)*r l}`!
    rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ hEq
    by_cases h1 : ∃ k₁ : Fin m, ‖(p₁.1 : Euc2) - c k₁‖ < (1 + ε_col) * r k₁
    · rcases h1 with ⟨k₁, hk₁⟩
      by_cases h2 : ∃ k₂ : Fin m, ‖(p₂.1 : Euc2) - c k₂‖ < (1 + ε_col) * r k₂
      · rcases h2 with ⟨k₂, hk₂⟩
        by_cases heqK : k₁ = k₂
        · subst heqK
          rw [hFtot_in_k k₁ _ (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hk₁),
            hFtot_in_k k₁ _ (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hk₂)] at hEq
          have hmem : ∀ p ∈ P_tot, ‖(p.1 : Euc2) - c k₁‖ < (1 + ε_col) * r k₁ →
              affDisc4DInv (c k₁) (r k₁) (handleToEuc4 p) ∈
                handleToEuc4 '' puncturedDiscBase (G k₁).stage.toThickened.genus (G k₁).stage.genus_pos ∪ K_out_std := by
            intro p hp hlt
            by_cases hle : ‖(p.1 : Euc2) - c k₁‖ ≤ r k₁
            · exact Or.inl (hPtot_in_k k₁ p hp hle)
            · push Not at hle
              exact Or.inr ⟨by
                simp only [affDisc4DInv, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
                  abs_inv, abs_of_pos (hr0 k₁)]
                rw [inv_mul_eq_div, one_le_div (hr0 k₁)]; exact hle.le,
                by
                  simp only [affDisc4DInv, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
                    abs_inv, abs_of_pos (hr0 k₁)]
                  rw [inv_mul_eq_div, div_le_iff₀ (hr0 k₁)]; exact hlt.le,
                by simpa [affDisc4DInv, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2⟩
          have hInvEq := hFgk_inj k₁ (hmem p₁ hp₁ hk₁) (hmem p₂ hp₂ hk₂) hEq
          have hA := congrArg (affDisc4D (c k₁) (r k₁)) hInvEq
          rwa [affDisc4D_rightInv (c k₁) (hr0 k₁).ne', affDisc4D_rightInv (c k₁) (hr0 k₁).ne'] at hA
        · -- `k₁ ≠ k₂`: impossible by pairwise disjointness of `(G k).bodyCarrier`, `V k`, and collars in `F_base`!
          exfalso
          have h1c := hFtot_class p₁ hp₁; have h2c := hFtot_class p₂ hp₂
          have hun1 : ∀ l, ‖(p₁.1 : Euc2) - c l‖ < (1 + ε_col) * r l → l = k₁ := fun l hl =>
            hdisc_unique (z := handleToEuc4 p₁)
              (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hl)
              (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hk₁)
          have hun2 : ∀ l, ‖(p₂.1 : Euc2) - c l‖ < (1 + ε_col) * r l → l = k₂ := fun l hl =>
            hdisc_unique (z := handleToEuc4 p₂)
              (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hl)
              (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hk₂)
          have hmem_k_in : ∀ (k : Fin m) {p : StandardHandle}, p ∈ P_tot →
              ‖(p.1 : Euc2) - c k‖ < (1 + ε_col) * r k →
              (F_tot (handleToEuc4 p) ∈ SmoothModelGrope4D.bodyCarrier (G k) \ Set.range (b_k k).map) ∨
              (F_tot (handleToEuc4 p) ∈ V k) ∨
              (F_tot (handleToEuc4 p) ∈ (F_base ∘ affDisc4D (c k) (r k)) '' K_out_std) := by
            intro k p hp hlt
            rcases hFtot_class p hp with ⟨l, hl1, _, hlG⟩ | ⟨l, _, hl2, hlV⟩ | ⟨l, _, hl2, hlO⟩ | ⟨hfar, _⟩
            · have hlk : l = k := hdisc_unique (z := handleToEuc4 p)
                (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using
                  (show ‖(p.1 : Euc2) - c l‖ < (1 + ε_col) * r l by nlinarith [hδk_pos l, hεcol_pos, hr0 l]))
                (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hlt)
              subst hlk; left
              refine ⟨SmoothModelGrope4D.stage_base_subset_bodyCarrier (G l) hlG, fun hbk => ?_⟩
              rcases hbk with ⟨q, hqEq⟩
              rw [← (G l).stage.agrees_b q] at hqEq
              have hp_eq : F_tot (handleToEuc4 p) = (G l).stage.baseMap (affDisc4DInv (c l) (r l) (handleToEuc4 p)) := by
                rw [hFtot_in_k l _ (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hlt),
                  hFgk_in l _ (hWk_sub l (Or.inl (hPtot_in_k l p hp (by nlinarith [hδk_pos l, hr0 l]))))]
                simp only [affDisc4DInv, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
                  abs_inv, abs_of_pos (hr0 l)]
                rw [inv_mul_eq_div, div_le_iff₀ (hr0 l)]; exact hl1
              have hq_in : handleToEuc4 q.1 ∈ handleToEuc4 '' puncturedDiscBase (G l).stage.toThickened.genus (G l).stage.genus_pos :=
                ⟨q.1, fun j => by
                  by_contra hltj; push Not at hltj
                  have := punctureBall_norm_lt_quarter (G l).stage.genus_pos j hltj.le
                  have hq1 : ‖(q.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2; linarith, rfl⟩
              have hEqE := (G l).stage.injOn_base (hPtot_in_k l p hp (by nlinarith [hδk_pos l, hr0 l])) hq_in (hp_eq.symm.trans hqEq.symm)
              have hn1 : ‖(euc4ToEuc2Prod (handleToEuc4 q.1)).1‖ = 1 := by
                simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_sphere_zero_iff_norm.mp q.2
              rw [← hEqE] at hn1
              simp only [affDisc4DInv, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
                abs_inv, abs_of_pos (hr0 l)] at hn1
              rw [inv_mul_eq_div, div_eq_one_iff_eq (hr0 l).ne'] at hn1
              nlinarith [hδk_pos l, hr0 l]
            · have hlk : l = k := hdisc_unique (z := handleToEuc4 p)
                (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using
                  (show ‖(p.1 : Euc2) - c l‖ < (1 + ε_col) * r l by nlinarith [hεcol_pos, hr0 l]))
                (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hlt)
              subst hlk; exact Or.inr (Or.inl hlV)
            · have hlk : l = k := hdisc_unique (z := handleToEuc4 p)
                (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hl2)
                (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hlt)
              subst hlk; exact Or.inr (Or.inr hlO)
            · linarith [hfar k]
          -- Notice `(F_base ∘ affDisc4D (c k₂) (r k₂)) '' K_out_std ⊆ K_far k₁` when `k₁ ≠ k₂`!
          have hOut_sub_Kfar : ∀ {a b : Fin m}, a ≠ b →
              (F_base ∘ affDisc4D (c b) (r b)) '' K_out_std ⊆ K_far a := by
            rintro a b hab _ ⟨w, hw, rfl⟩
            rcases haff_Kout_sub_Pbase b ⟨w, hw, rfl⟩ with ⟨q, hqP, hqEq⟩
            refine ⟨handleToEuc4 q, ⟨q, ⟨hqP, ?_⟩, rfl⟩, by rw [hqEq]; rfl⟩
            have hq1 : (q.1 : Euc2) = c b + r b • (euc4ToEuc2Prod w).1 := by
              have := congrArg (fun z => (euc4ToEuc2Prod z).1) hqEq
              simpa [handleToEuc4, affDisc4D, euc4ToEuc2Prod_euc2ProdToEuc4] using this
            rw [hq1]
            have hsep := hcol_disj hab
            have htri := norm_sub_le (c b + r b • (euc4ToEuc2Prod w).1 - c a) (r b • (euc4ToEuc2Prod w).1)
            have hsub : c b + r b • (euc4ToEuc2Prod w).1 - c a - r b • (euc4ToEuc2Prod w).1 = c b - c a := by abel
            rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (hr0 b), norm_sub_rev (c b) (c a)] at htri
            nlinarith [hw.2.1, hr0 b]
          rcases hmem_k_in k₁ hp₁ hk₁ with h1G | h1V | h1O <;>
            rcases hmem_k_in k₂ hp₂ hk₂ with h2G | h2V | h2O
          · exact Set.disjoint_left.mp (hG_pw heqK) h1G.1 (hEq ▸ h2G.1)
          · exact h2V.2 (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨k₁, mem_iUnion.mpr ⟨heqK, hEq ▸ h1G.1⟩⟩)))))
          · have hbase : F_tot (handleToEuc4 p₁) ∈ baseImg := by
              rw [hEq]; rcases h2O with ⟨w, hw, hwEq⟩; exact ⟨_, haff_Kout_sub_Pbase k₂ ⟨w, hw, rfl⟩, hwEq⟩
            exact h1G.2 ((hG_inter_base k₁) ▸ ⟨h1G.1, hbase⟩)
          · exact h1V.2 (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨k₂, mem_iUnion.mpr ⟨Ne.symm heqK, hEq.symm ▸ h2G.1⟩⟩)))))
          · exact Set.disjoint_left.mp (hV_pw heqK) h1V (hEq ▸ h2V)
          · exact h1V.2 (Or.inl (Or.inl (Or.inl (Or.inl (hOut_sub_Kfar heqK (hEq ▸ h2O))))))
          · have hbase : F_tot (handleToEuc4 p₂) ∈ baseImg := by
              rw [← hEq]; rcases h1O with ⟨w, hw, hwEq⟩; exact ⟨_, haff_Kout_sub_Pbase k₁ ⟨w, hw, rfl⟩, hwEq⟩
            exact h2G.2 ((hG_inter_base k₂) ▸ ⟨h2G.1, hbase⟩)
          · exact h2V.2 (Or.inl (Or.inl (Or.inl (Or.inl (hOut_sub_Kfar (Ne.symm heqK) (hEq.symm ▸ h1O))))))
          · rcases h1O with ⟨w₁, hw₁, hw₁Eq⟩; rcases h2O with ⟨w₂, hw₂, hw₂Eq⟩
            have hEqA := hFbase_inj (haff_Kout_sub_Pbase k₁ ⟨w₁, hw₁, rfl⟩)
              (haff_Kout_sub_Pbase k₂ ⟨w₂, hw₂, rfl⟩) (hw₁Eq.trans (hEq.trans hw₂Eq.symm))
            have h1c := congrArg (fun z => (euc4ToEuc2Prod z).1) hEqA
            simp only [affDisc4D, euc4ToEuc2Prod_euc2ProdToEuc4] at h1c
            have hsep := hcol_disj heqK
            have hsub : c k₁ - c k₂ = r k₂ • (euc4ToEuc2Prod w₂).1 - r k₁ • (euc4ToEuc2Prod w₁).1 := by
              rw [sub_eq_iff_eq_add]; calc c k₁ = c k₁ + r k₁ • (euc4ToEuc2Prod w₁).1 - r k₁ • (euc4ToEuc2Prod w₁).1 := by abel
                _ = c k₂ + r k₂ • (euc4ToEuc2Prod w₂).1 - r k₁ • (euc4ToEuc2Prod w₁).1 := by rw [h1c]
                _ = r k₂ • (euc4ToEuc2Prod w₂).1 - r k₁ • (euc4ToEuc2Prod w₁).1 + c k₂ := by abel
            have htri := norm_sub_le (r k₂ • (euc4ToEuc2Prod w₂).1) (r k₁ • (euc4ToEuc2Prod w₁).1)
            rw [← hsub, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_pos (hr0 k₁), abs_of_pos (hr0 k₂)] at htri
            nlinarith [hw₁.2.1, hw₂.2.1, hr0 k₁, hr0 k₂]
      · push Not at h2
        exfalso
        have hqfar : ∀ l, (1 + ε_col) * r l ≤ ‖(p₂.1 : Euc2) - c l‖ := h2
        rcases hFtot_class p₁ hp₁ with ⟨l, hl1, _, _⟩ | ⟨l, _, hl2, hlV⟩ | ⟨l, _, hl2, hlO⟩ | ⟨hfar, _⟩
        · exact hdisj_G_far l hp₁ hl1 hp₂ hqfar hEq
        · have h2_far : F_tot (handleToEuc4 p₂) ∈ K_far l := by
            rw [hFtot_out _ fun j => by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hqfar j]
            exact ⟨handleToEuc4 p₂, ⟨p₂, ⟨fun j => by nlinarith [hqfar j, hεcol_pos, hr0 j], hqfar l⟩, rfl⟩, rfl⟩
          exact hlV.2 (Or.inl (Or.inl (Or.inl (Or.inl (hEq ▸ h2_far)))))
        · rcases hlO with ⟨w, hw, hwEq⟩
          have h2_out := hFtot_out (handleToEuc4 p₂) fun j => by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hqfar j
          have hEqA := hFbase_inj (haff_Kout_sub_Pbase l ⟨w, hw, rfl⟩)
            ⟨p₂, fun j => by nlinarith [hqfar j, hεcol_pos, hr0 j], rfl⟩ (hwEq.trans (hEq.trans h2_out))
          have h1c := congrArg (fun z => (euc4ToEuc2Prod z).1) hEqA
          simp only [affDisc4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h1c
          have hle : ‖(p₂.1 : Euc2) - c l‖ ≤ (1 + ε_col) * r l := by
            rw [← h1c, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (hr0 l)]
            nlinarith [hw.2.1, hr0 l]
          have hp₂_eq : F_base (handleToEuc4 p₂) = Fgk l (affDisc4DInv (c l) (r l) (handleToEuc4 p₂)) := by
            have hge2 : 1 + ε_col / 2 ≤ ‖(euc4ToEuc2Prod (affDisc4DInv (c l) (r l) (handleToEuc4 p₂))).1‖ := by
              simp only [affDisc4DInv, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
                abs_inv, abs_of_pos (hr0 l)]
              rw [inv_mul_eq_div, le_div_iff₀ (hr0 l)]; nlinarith [hqfar l, hεcol_pos, hr0 l]
            have hmem2 : affDisc4DInv (c l) (r l) (handleToEuc4 p₂) ∈ K_out_std := ⟨by
              simp only [affDisc4DInv, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
                abs_inv, abs_of_pos (hr0 l)]
              rw [inv_mul_eq_div, one_le_div (hr0 l)]; nlinarith [hqfar l, hεcol_pos, hr0 l],
              by
                simp only [affDisc4DInv, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
                  abs_inv, abs_of_pos (hr0 l)]
                rw [inv_mul_eq_div, div_le_iff₀ (hr0 l)]; linarith,
              by simpa [affDisc4DInv, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p₂.2.2⟩
            rw [hFgk_out l _ (hWk_sub l (Or.inr hmem2)) hge2, affDisc4D_rightInv (c l) (hr0 l).ne']
          have h1eq : Fgk l (affDisc4DInv (c l) (r l) (handleToEuc4 p₁)) =
              Fgk l (affDisc4DInv (c l) (r l) (handleToEuc4 p₂)) := by
            rw [← hFtot_in_k l _ (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hl2), ← hp₂_eq]
            exact hEq.trans h2_out
          have hmem1 : affDisc4DInv (c l) (r l) (handleToEuc4 p₁) ∈
              handleToEuc4 '' puncturedDiscBase (G l).stage.toThickened.genus (G l).stage.genus_pos ∪ K_out_std := by
            by_cases hle1 : ‖(p₁.1 : Euc2) - c l‖ ≤ r l
            · exact Or.inl (hPtot_in_k l p₁ hp₁ hle1)
            · push Not at hle1
              exact Or.inr ⟨by
                simp only [affDisc4DInv, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
                  abs_inv, abs_of_pos (hr0 l)]
                rw [inv_mul_eq_div, one_le_div (hr0 l)]; exact hle1.le,
                by
                  simp only [affDisc4DInv, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
                    abs_inv, abs_of_pos (hr0 l)]
                  rw [inv_mul_eq_div, div_le_iff₀ (hr0 l)]; exact hl2.le,
                by simpa [affDisc4DInv, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p₁.2.2⟩
          have hmem2 : affDisc4DInv (c l) (r l) (handleToEuc4 p₂) ∈ K_out_std := ⟨by
            simp only [affDisc4DInv, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
              abs_inv, abs_of_pos (hr0 l)]
            rw [inv_mul_eq_div, one_le_div (hr0 l)]; nlinarith [hqfar l, hεcol_pos, hr0 l],
            by
              simp only [affDisc4DInv, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
                abs_inv, abs_of_pos (hr0 l)]
              rw [inv_mul_eq_div, div_le_iff₀ (hr0 l)]; linarith,
            by simpa [affDisc4DInv, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p₂.2.2⟩
          have hEqI := hFgk_inj l hmem1 (Or.inr hmem2) h1eq
          have hEqH := congrArg (affDisc4D (c l) (r l)) hEqI
          rw [affDisc4D_rightInv (c l) (hr0 l).ne', affDisc4D_rightInv (c l) (hr0 l).ne'] at hEqH
          have hpEq := isEmbedding_handleToEuc4.injective hEqH
          subst hpEq; linarith [hqfar l]
        · linarith [hfar k₁]
    · push Not at h1
      by_cases h2 : ∃ k₂ : Fin m, ‖(p₂.1 : Euc2) - c k₂‖ < (1 + ε_col) * r k₂
      · exfalso
        rcases h2 with ⟨k₂, hk₂⟩
        have hpfar : ∀ l, (1 + ε_col) * r l ≤ ‖(p₁.1 : Euc2) - c l‖ := h1
        rcases hFtot_class p₂ hp₂ with ⟨l, hl1, _, _⟩ | ⟨l, _, hl2, hlV⟩ | ⟨l, _, hl2, hlO⟩ | ⟨hfar, _⟩
        · exact hdisj_G_far l hp₂ hl1 hp₁ hpfar hEq.symm
        · have h1_far : F_tot (handleToEuc4 p₁) ∈ K_far l := by
            rw [hFtot_out _ fun j => by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hpfar j]
            exact ⟨handleToEuc4 p₁, ⟨p₁, ⟨fun j => by nlinarith [hpfar j, hεcol_pos, hr0 j], hpfar l⟩, rfl⟩, rfl⟩
          exact hlV.2 (Or.inl (Or.inl (Or.inl (Or.inl (hEq.symm ▸ h1_far)))))
        · rcases hlO with ⟨w, hw, hwEq⟩
          have h1_out := hFtot_out (handleToEuc4 p₁) fun j => by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hpfar j
          have hEqA := hFbase_inj (haff_Kout_sub_Pbase l ⟨w, hw, rfl⟩)
            ⟨p₁, fun j => by nlinarith [hpfar j, hεcol_pos, hr0 j], rfl⟩ (hwEq.trans (hEq.symm.trans h1_out))
          have h1c := congrArg (fun z => (euc4ToEuc2Prod z).1) hEqA
          simp only [affDisc4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h1c
          have hle : ‖(p₁.1 : Euc2) - c l‖ ≤ (1 + ε_col) * r l := by
            rw [← h1c, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (hr0 l)]
            nlinarith [hw.2.1, hr0 l]
          have hmem1 : affDisc4DInv (c l) (r l) (handleToEuc4 p₁) ∈ K_out_std := ⟨by
            simp only [affDisc4DInv, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
              abs_inv, abs_of_pos (hr0 l)]
            rw [inv_mul_eq_div, one_le_div (hr0 l)]; nlinarith [hpfar l, hεcol_pos, hr0 l],
            by
              simp only [affDisc4DInv, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
                abs_inv, abs_of_pos (hr0 l)]
              rw [inv_mul_eq_div, div_le_iff₀ (hr0 l)]; linarith,
            by simpa [affDisc4DInv, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p₁.2.2⟩
          have hp₁_eq : F_base (handleToEuc4 p₁) = Fgk l (affDisc4DInv (c l) (r l) (handleToEuc4 p₁)) := by
            have hge1 : 1 + ε_col / 2 ≤ ‖(euc4ToEuc2Prod (affDisc4DInv (c l) (r l) (handleToEuc4 p₁))).1‖ := by
              simp only [affDisc4DInv, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
                abs_inv, abs_of_pos (hr0 l)]
              rw [inv_mul_eq_div, le_div_iff₀ (hr0 l)]; nlinarith [hpfar l, hεcol_pos, hr0 l]
            rw [hFgk_out l _ (hWk_sub l (Or.inr hmem1)) hge1, affDisc4D_rightInv (c l) (hr0 l).ne']
          have h2eq : Fgk l (affDisc4DInv (c l) (r l) (handleToEuc4 p₂)) =
              Fgk l (affDisc4DInv (c l) (r l) (handleToEuc4 p₁)) := by
            rw [← hFtot_in_k l _ (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hl2), ← hp₁_eq]
            exact hEq.symm.trans h1_out
          have hmem2 : affDisc4DInv (c l) (r l) (handleToEuc4 p₂) ∈
              handleToEuc4 '' puncturedDiscBase (G l).stage.toThickened.genus (G l).stage.genus_pos ∪ K_out_std := by
            by_cases hle2 : ‖(p₂.1 : Euc2) - c l‖ ≤ r l
            · exact Or.inl (hPtot_in_k l p₂ hp₂ hle2)
            · push Not at hle2
              exact Or.inr ⟨by
                simp only [affDisc4DInv, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
                  abs_inv, abs_of_pos (hr0 l)]
                rw [inv_mul_eq_div, one_le_div (hr0 l)]; exact hle2.le,
                by
                  simp only [affDisc4DInv, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
                    abs_inv, abs_of_pos (hr0 l)]
                  rw [inv_mul_eq_div, div_le_iff₀ (hr0 l)]; exact hl2.le,
                by simpa [affDisc4DInv, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p₂.2.2⟩
          have hEqI := hFgk_inj l hmem2 (Or.inr hmem1) h2eq
          have hEqH := congrArg (affDisc4D (c l) (r l)) hEqI
          rw [affDisc4D_rightInv (c l) (hr0 l).ne', affDisc4D_rightInv (c l) (hr0 l).ne'] at hEqH
          have hpEq := isEmbedding_handleToEuc4.injective hEqH
          subst hpEq; linarith [hpfar l]
        · linarith [hfar k₂]
      · push Not at h2
        rw [hFtot_out _ fun k => by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using h1 k,
          hFtot_out _ fun k => by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using h2 k] at hEq
        exact hFbase_inj ⟨p₁, fun k => by nlinarith [h1 k, hεcol_pos, hr0 k], rfl⟩
          ⟨p₂, fun k => by nlinarith [h2 k, hεcol_pos, hr0 k], rfl⟩ hEq
  -- Step 6: Verify `F_tot` agrees with `b` on `attachingRegion`, and with `(G k).stage.baseMap` near every puncture!
  have hFtot_b : ∀ p : attachingRegion, F_tot (handleToEuc4 p.1) = b.map p := fun p => by
    rw [hFtot_out (handleToEuc4 p.1) fun k => ?_, hFbase_b p]
    have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have htri := norm_sub_norm_le (p.1.1 : Euc2) (c k)
    simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
    linarith [hcol_in k]
  let torusMapP : Fin g_tot → Euc4 → M := fun idx => (G (eIdx idx).1).stage.torusMap (eIdx idx).2
  let torusDomP : Fin g_tot → Set Euc4 := fun idx => (G (eIdx idx).1).stage.torusOpenDom (eIdx idx).2
  let seamParamP : Fin g_tot → (BoundaryS1 ≃ₜ torusPuncturedBdry) := fun idx =>
    (G (eIdx idx).1).stage.seamParam (eIdx idx).2
  have hFtot_near_punc : ∀ (idx : Fin g_tot) (p : StandardHandle),
      ‖(p.1 : Euc2) - uP idx‖ = δP idx →
      F_tot (handleToEuc4 p) = (G (eIdx idx).1).stage.baseMap (affDisc4DInv (c (eIdx idx).1) (r (eIdx idx).1) (handleToEuc4 p)) := by
    intro idx p hp
    let k := (eIdx idx).1; let j := (eIdx idx).2
    have hdist_lt : ‖(p.1 : Euc2) - c k‖ < (1 / 4 : ℝ) * r k := by
      have htri := norm_add_le ((p.1 : Euc2) - uP idx) (uP idx - c k)
      have hsub : (p.1 : Euc2) - uP idx + (uP idx - c k) = (p.1 : Euc2) - c k := by abel
      rw [hsub, hp] at htri
      have h4 := huP_in_k k j
      change ‖(p.1 : Euc2) - c k‖ < (1 / 4 : ℝ) * r k
      have huP_eq : uP idx - c k = r k • punctureCenter (G k).stage.toThickened.genus j := by
        dsimp only [uP, k, j]; exact add_sub_cancel_left _ _
      have hδP_eq : δP idx = r k * punctureRadius (G k).stage.toThickened.genus := rfl
      rw [huP_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (hr0 k)] at htri
      have h4' := punctureCenter_norm_add_radius_lt_quarter (G k).stage.genus_pos j
      nlinarith [hr0 k, hδP_eq]
    have hlt_col : ‖(euc4ToEuc2Prod (handleToEuc4 p)).1 - c k‖ < (1 + ε_col) * r k := by
      simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; nlinarith [hεcol_pos, hr0 k]
    rw [hFtot_in_k k _ hlt_col]
    have hle14 : ‖(euc4ToEuc2Prod (affDisc4DInv (c k) (r k) (handleToEuc4 p))).1‖ ≤ 1 - δk k := by
      simp only [affDisc4DInv, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
        abs_inv, abs_of_pos (hr0 k)]
      rw [inv_mul_eq_div, div_le_iff₀ (hr0 k)]; nlinarith [hδk_le8 k, hr0 k]
    have hmem_punc : affDisc4DInv (c k) (r k) (handleToEuc4 p) ∈
        handleToEuc4 '' puncturedDiscBase (G k).stage.toThickened.genus (G k).stage.genus_pos := by
      let u' : Euc2 := (r k)⁻¹ • ((p.1 : Euc2) - c k)
      have hu'1 : ‖u'‖ ≤ 1 := by
        dsimp only [u']; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hr0 k),
          inv_mul_eq_div, div_le_one (hr0 k)]; linarith [hr0 k]
      let q : StandardHandle := (⟨u', mem_closedBall_zero_iff.mpr hu'1⟩, p.2)
      refine ⟨q, fun j' => ?_, rfl⟩
      have hdist_j : ‖u' - punctureCenter (G k).stage.toThickened.genus j‖ =
          punctureRadius (G k).stage.toThickened.genus := by
        have hEq : u' - punctureCenter (G k).stage.toThickened.genus j = (r k)⁻¹ • ((p.1 : Euc2) - uP idx) := by
          rw [huP_eq_val idx]; dsimp only [u', k, j]
          rw [smul_sub, smul_sub, smul_add, smul_smul, inv_mul_cancel₀ (hr0 (eIdx idx).1).ne', one_smul]; abel
        rw [hEq, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hr0 k), hp, hδP_eq_val idx]
        rw [← mul_assoc, inv_mul_cancel₀ (hr0 k).ne', one_mul]
      by_cases hjj : j' = j
      · subst hjj; exact hdist_j.ge
      · have hsep := punctureCenter_sep (G k).stage.genus_pos hjj
        have hrad : punctureRadius (G k).stage.toThickened.genus = 1 / (16 * ((G k).stage.toThickened.genus : ℝ)) := rfl
        have htri := norm_sub_le (u' - punctureCenter (G k).stage.toThickened.genus j')
          (u' - punctureCenter (G k).stage.toThickened.genus j)
        have hsub : u' - punctureCenter (G k).stage.toThickened.genus j' -
            (u' - punctureCenter (G k).stage.toThickened.genus j) =
            punctureCenter (G k).stage.toThickened.genus j -
              punctureCenter (G k).stage.toThickened.genus j' := by abel
        rw [hsub, norm_sub_rev, hdist_j] at htri
        have hrad_pos := punctureRadius_pos (G k).stage.genus_pos
        linarith
    exact hFgk_in k _ (hWk_sub k (Or.inl hmem_punc)) hle14
  -- Step 7: Invoke `SmoothModelSurfaceStage4D.ofMultiPuncturedBase`!
  have htor_pw : Pairwise fun idx₁ idx₂ : Fin g_tot =>
      Disjoint (torusMapP idx₁ '' modelPuncturedTorus4D) (torusMapP idx₂ '' modelPuncturedTorus4D) := by
    intro idx₁ idx₂ hne
    have hne' : eIdx idx₁ ≠ eIdx idx₂ := fun h => hne (eIdx.injective h)
    dsimp only [torusMapP]
    revert hne'
    generalize eIdx idx₁ = p1; generalize eIdx idx₂ = p2
    rcases p1 with ⟨k₁, j₁⟩; rcases p2 with ⟨k₂, j₂⟩
    dsimp only; intro hne'
    by_cases hk : k₁ = k₂
    · subst hk
      exact (G k₁).stage.torus_pw_disjoint (fun hj => hne' (by simp [hj]))
    · exact (hG_pw hk).mono
        (SmoothModelGrope4D.stage_torus_subset_bodyCarrier (G k₁) j₁)
        (SmoothModelGrope4D.stage_torus_subset_bodyCarrier (G k₂) j₂)
  have htor_K : ∀ idx : Fin g_tot, Disjoint (torusMapP idx '' modelPuncturedTorus4D) K := fun idx => by
    dsimp only [torusMapP]
    exact (G (eIdx idx).1).stage.toThickened.disjoint_K.mono_left (by
      rw [(G (eIdx idx).1).stage.thickening_eq]
      exact subset_union_of_subset_right
        (subset_iUnion (fun j => (G (eIdx idx).1).stage.torusMap j '' modelPuncturedTorus4D) (eIdx idx).2) _)
  have hseam_glue : ∀ (idx : Fin g_tot) (p : attachingRegion),
      F_tot (handleToEuc4 (⟨uP idx + δP idx • (p.1.1 : Euc2), by
        rw [mem_closedBall_zero_iff]
        calc ‖uP idx + δP idx • (p.1.1 : Euc2)‖ ≤ ‖uP idx‖ + ‖δP idx • (p.1.1 : Euc2)‖ := norm_add_le _ _
          _ = ‖uP idx‖ + δP idx := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hδP0 idx),
              mem_sphere_zero_iff_norm.mp p.2, mul_one]
          _ ≤ 1 := (huP_in idx).le⟩, p.1.2)) =
      torusMapP idx (torusThickMap (seamParamP idx ⟨p.1.1.1, p.2⟩).1.1.1
        (seamParamP idx ⟨p.1.1.1, p.2⟩).1.2.1 p.1.2.1) := by
    intro idx p
    let p0 : StandardHandle := (⟨uP idx + δP idx • (p.1.1 : Euc2), by
      rw [mem_closedBall_zero_iff]
      calc ‖uP idx + δP idx • (p.1.1 : Euc2)‖ ≤ ‖uP idx‖ + ‖δP idx • (p.1.1 : Euc2)‖ := norm_add_le _ _
        _ = ‖uP idx‖ + δP idx := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hδP0 idx),
            mem_sphere_zero_iff_norm.mp p.2, mul_one]
        _ ≤ 1 := (huP_in idx).le⟩, p.1.2)
    have hnorm : ‖(p0.1 : Euc2) - uP idx‖ = δP idx := by
      change ‖(uP idx + δP idx • (p.1.1 : Euc2)) - uP idx‖ = δP idx
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (hδP0 idx),
        mem_sphere_zero_iff_norm.mp p.2, mul_one]
    change F_tot (handleToEuc4 p0) = _
    rw [hFtot_near_punc idx p0 hnorm]
    let k := (eIdx idx).1; let j := (eIdx idx).2
    have harg : affDisc4DInv (c k) (r k) (handleToEuc4 p0) =
        handleToEuc4 (punctureSeamMap (G k).stage.toThickened.genus (G k).stage.genus_pos j p) := by
      simp only [affDisc4DInv, p0, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, punctureSeamMap]
      congr 1; apply Prod.ext
      · rw [huP_eq_val idx, hδP_eq_val idx]; dsimp only [k, j]
        have hsub : c (eIdx idx).1 + r (eIdx idx).1 • punctureCenter (G (eIdx idx).1).stage.toThickened.genus (eIdx idx).2 +
            (r (eIdx idx).1 * punctureRadius (G (eIdx idx).1).stage.toThickened.genus) • (p.1.1 : Euc2) - c (eIdx idx).1 =
            r (eIdx idx).1 • (punctureCenter (G (eIdx idx).1).stage.toThickened.genus (eIdx idx).2 +
              punctureRadius (G (eIdx idx).1).stage.toThickened.genus • (p.1.1 : Euc2)) := by
          rw [smul_add, smul_smul]; abel
        rw [hsub, smul_smul, inv_mul_cancel₀ (hr0 (eIdx idx).1).ne', one_smul]
      · rfl
    rw [harg]; exact (G k).stage.seam_glue j p
  have hbase_inter_torus : ∀ idx : Fin g_tot,
      (F_tot '' (handleToEuc4 '' P_tot)) ∩ (torusMapP idx '' modelPuncturedTorus4D) =
      F_tot '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc2) - uP idx‖ = δP idx}) := by
    intro idx
    let k := (eIdx idx).1; let j := (eIdx idx).2
    apply Subset.antisymm
    · rintro y ⟨⟨_, ⟨p, hp, rfl⟩, rfl⟩, hyT⟩
      have hT_in_Gk : torusMapP idx '' modelPuncturedTorus4D ⊆ SmoothModelGrope4D.bodyCarrier (G k) :=
        SmoothModelGrope4D.stage_torus_subset_bodyCarrier (G k) j
      have hT_disj_base : Disjoint (torusMapP idx '' modelPuncturedTorus4D) baseImg := by
        rw [Set.disjoint_left]; intro z hzT hzB
        have hz_bk : z ∈ Set.range (b_k k).map := (hG_inter_base k) ▸ ⟨hT_in_Gk hzT, hzB⟩
        exact Set.disjoint_left.mp ((G k).stage.torus_disjoint_bdry j) hzT hz_bk
      rcases hFtot_class p hp with ⟨l, hl1, hlEq, hlG⟩ | ⟨l, _, _, hlV⟩ | ⟨l, _, _, hlO⟩ | ⟨hfar, hEq⟩
      · have hlk : l = k := by
          by_contra hne
          exact Set.disjoint_left.mp (hG_pw hne)
            (SmoothModelGrope4D.stage_base_subset_bodyCarrier (G l) hlG) (hT_in_Gk hyT)
        subst hlk
        have hy_inter : F_tot (handleToEuc4 p) ∈
            ((G k).stage.baseMap '' (handleToEuc4 '' puncturedDiscBase (G k).stage.toThickened.genus (G k).stage.genus_pos)) ∩
            ((G k).stage.torusMap j '' modelPuncturedTorus4D) := ⟨hlG, hyT⟩
        rw [(G k).stage.base_inter_torus j] at hy_inter
        rcases hy_inter with ⟨_, ⟨q, hq_seam, rfl⟩, hqEq⟩
        have hq_mem : handleToEuc4 q ∈ handleToEuc4 '' puncturedDiscBase (G k).stage.toThickened.genus (G k).stage.genus_pos :=
          ⟨q, punctureSeam_subset_puncturedDiscBase (G k).stage.genus_pos j hq_seam, rfl⟩
        have hp_in := hPtot_in_k k p hp (by nlinarith [hδk_pos k, hr0 k])
        have hEqE := (G k).stage.injOn_base hp_in hq_mem (hlEq.symm.trans hqEq.symm)
        refine ⟨handleToEuc4 p, ⟨p, ?_, rfl⟩, rfl⟩
        change ‖(p.1 : Euc2) - uP idx‖ = δP idx
        have h1 : (q.1 : Euc2) = (r k)⁻¹ • ((p.1 : Euc2) - c k) := by
          have := congrArg (fun z => (euc4ToEuc2Prod z).1) hEqE.symm
          simpa [affDisc4DInv, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using this
        have hseam : ‖(r k)⁻¹ • ((p.1 : Euc2) - c k) - punctureCenter (G k).stage.toThickened.genus j‖ =
            punctureRadius (G k).stage.toThickened.genus := by rw [← h1]; exact hq_seam
        have hEq2 : (r k)⁻¹ • ((p.1 : Euc2) - c k) - punctureCenter (G k).stage.toThickened.genus j =
            (r k)⁻¹ • ((p.1 : Euc2) - uP idx) := by
          rw [huP_eq_val idx]; dsimp only [k, j]
          rw [smul_sub, smul_sub, smul_add, smul_smul, inv_mul_cancel₀ (hr0 (eIdx idx).1).ne', one_smul]; abel
        rw [hEq2, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hr0 k), inv_mul_eq_div,
          div_eq_iff (hr0 k).ne'] at hseam
        rw [hδP_eq_val idx]; change ‖(p.1 : Euc2) - uP idx‖ = r k * punctureRadius (G k).stage.toThickened.genus; linarith
      · exfalso
        by_cases hlk : l = k
        · subst hlk; exact hlV.2 (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hyT⟩))))
        · exact hlV.2 (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨Ne.symm hlk, hT_in_Gk hyT⟩⟩)))))
      · exfalso
        rcases hlO with ⟨w, hw, hwEq⟩
        exact Set.disjoint_left.mp hT_disj_base hyT ⟨_, haff_Kout_sub_Pbase l ⟨w, hw, rfl⟩, hwEq⟩
      · exfalso
        exact Set.disjoint_left.mp hT_disj_base hyT
          ⟨handleToEuc4 p, ⟨p, fun l => by nlinarith [hfar l, hεcol_pos, hr0 l], rfl⟩, hEq.symm⟩
    · rintro _ ⟨_, ⟨p, hp_s, rfl⟩, rfl⟩
      have hp_tot : p ∈ P_tot := fun idx' => by
        by_cases heq : idx' = idx
        · subst heq; exact hp_s.ge
        · have hsep := huP_disj heq
          have htri := norm_sub_le ((p.1 : Euc2) - uP idx') ((p.1 : Euc2) - uP idx)
          have hsub : (p.1 : Euc2) - uP idx' - ((p.1 : Euc2) - uP idx) = uP idx - uP idx' := by abel
          rw [hsub, norm_sub_rev, hp_s] at htri; linarith
      refine ⟨⟨handleToEuc4 p, ⟨p, hp_tot, rfl⟩, rfl⟩, ?_⟩
      let θ : BoundaryS1 := ⟨(δP idx)⁻¹ • ((p.1 : Euc2) - uP idx),
        mem_sphere_zero_iff_norm.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hδP0 idx), hp_s, inv_mul_cancel₀ (hδP0 idx).ne'])⟩
      let q_att : attachingRegion := ⟨(⟨θ.1, mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp θ.2).le⟩, p.2), θ.2⟩
      have hp_eq : (⟨uP idx + δP idx • (q_att.1.1 : Euc2), by
        rw [mem_closedBall_zero_iff]
        calc ‖uP idx + δP idx • (q_att.1.1 : Euc2)‖ ≤ ‖uP idx‖ + ‖δP idx • (q_att.1.1 : Euc2)‖ := norm_add_le _ _
          _ = ‖uP idx‖ + δP idx := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hδP0 idx),
              mem_sphere_zero_iff_norm.mp q_att.2, mul_one]
          _ ≤ 1 := (huP_in idx).le⟩, q_att.1.2) = p := by
        apply Prod.ext
        · apply Subtype.ext
          change uP idx + δP idx • ((δP idx)⁻¹ • ((p.1 : Euc2) - uP idx)) = p.1.1
          rw [smul_smul, mul_inv_cancel₀ (hδP0 idx).ne', one_smul, add_sub_cancel]
        · rfl
      rw [← hp_eq, hseam_glue idx q_att]
      exact ⟨torusThickMap (seamParamP idx ⟨q_att.1.1.1, q_att.2⟩).1.1.1
          (seamParamP idx ⟨q_att.1.1.1, q_att.2⟩).1.2.1 q_att.1.2.1,
        ⟨((seamParamP idx ⟨q_att.1.1.1, q_att.2⟩).1, q_att.1.2),
          ⟨(seamParamP idx ⟨q_att.1.1.1, q_att.2⟩).2.ge, trivial⟩, rfl⟩, rfl⟩
  -- Openness across each puncture seam (`hseam_open` for `ofMultiPuncturedBase`):
  have hseam_open : ∀ (idx : Fin g_tot) (p : StandardHandle),
      ‖(p.1 : Euc2) - uP idx‖ = δP idx → (p.2 : Euc2) ∈ OpenD2 →
      ∃ W : Set M, IsOpen W ∧ F_tot (handleToEuc4 p) ∈ W ∧
        W ⊆ F_tot '' (handleToEuc4 '' (handleInterior ∩ {q : StandardHandle | ∀ idx' : Fin g_tot, δP idx' < ‖(q.1 : Euc2) - uP idx'‖})) ∪
          (torusMapP idx '' modelPuncturedTorus4DInt) ∪
          F_tot '' (handleToEuc4 '' ({q : StandardHandle | ‖(q.1 : Euc2) - uP idx‖ = δP idx} ∩ {q : StandardHandle | (q.2 : Euc2) ∈ OpenD2})) := by
    intro idx p hp hpv
    let k := (eIdx idx).1; let j := (eIdx idx).2
    let u' : Euc2 := (r k)⁻¹ • ((p.1 : Euc2) - c k)
    have hdist_p : ‖(p.1 : Euc2) - c k‖ < (1 / 4 : ℝ) * r k := by
      have htri := norm_add_le ((p.1 : Euc2) - uP idx) (uP idx - c k)
      have hsub : (p.1 : Euc2) - uP idx + (uP idx - c k) = (p.1 : Euc2) - c k := by abel
      rw [hsub, hp] at htri
      have huP_eq : uP idx - c k = r k • punctureCenter (G k).stage.toThickened.genus j := by
        rw [huP_eq_val idx]; dsimp only [k, j]; abel
      rw [huP_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (hr0 k)] at htri
      have h4 := punctureCenter_norm_add_radius_lt_quarter (G k).stage.genus_pos j
      change ‖(p.1 : Euc2) - c k‖ < (1 / 4 : ℝ) * r k
      have hδP_eq : δP idx = r k * punctureRadius (G k).stage.toThickened.genus := hδP_eq_val idx
      nlinarith [hr0 k, hδP_eq]
    have hu'1 : ‖u'‖ < 1 / 4 := by
      dsimp only [u']; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hr0 k),
        inv_mul_eq_div, div_lt_iff₀ (hr0 k)]; linarith
    let q0 : StandardHandle := (⟨u', mem_closedBall_zero_iff.mpr (by linarith)⟩, p.2)
    have hq0_seam : ‖(q0.1 : Euc2) - punctureCenter (G k).stage.toThickened.genus j‖ =
        punctureRadius (G k).stage.toThickened.genus := by
      change ‖u' - punctureCenter (G k).stage.toThickened.genus j‖ = _
      have hEq : u' - punctureCenter (G k).stage.toThickened.genus j = (r k)⁻¹ • ((p.1 : Euc2) - uP idx) := by
        rw [huP_eq_val idx]; dsimp only [u', k, j]
        rw [smul_sub, smul_sub, smul_add, smul_smul, inv_mul_cancel₀ (hr0 (eIdx idx).1).ne', one_smul]; abel
      rw [hEq, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hr0 k), hp, hδP_eq_val idx]
      rw [← mul_assoc, inv_mul_cancel₀ (hr0 k).ne', one_mul]
    -- Subtract from `(G k).stage.toThickened.intSet` the closed compact sets:
    -- `baseMap '' {‖u‖ ≥ 1/2}`, other tori `j' ≠ j`, and other seams `j' ≠ j`!
    let K_cut1 : Set M := (G k).stage.baseMap '' (handleToEuc4 ''
      (puncturedDiscBase (G k).stage.toThickened.genus (G k).stage.genus_pos ∩
        {q : StandardHandle | (1 / 2 : ℝ) ≤ ‖(q.1 : Euc2)‖}))
    let K_cut2 : Set M := ⋃ (j' : Fin (G k).stage.toThickened.genus) (_ : j' ≠ j),
      (G k).stage.torusMap j' '' modelPuncturedTorus4D
    have hKcut_cl : IsClosed (K_cut1 ∪ K_cut2) := by
      have hc1 : IsCompact K_cut1 := by
        have hcl : IsClosed (puncturedDiscBase (G k).stage.toThickened.genus (G k).stage.genus_pos ∩
            {q : StandardHandle | (1 / 2 : ℝ) ≤ ‖(q.1 : Euc2)‖}) :=
          (isCompact_puncturedDiscBase _ (G k).stage.genus_pos).isClosed.inter
            (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm)
        have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
        exact (hcl.isCompact.image isEmbedding_handleToEuc4.continuous).image_of_continuousOn
          ((G k).stage.contMDiffOn_baseMap.continuousOn.mono
            ((Set.image_mono Set.inter_subset_left).trans (G k).stage.base_subset_dom))
      have hc2 : IsCompact K_cut2 := by
        refine isCompact_iUnion fun j' => isCompact_iUnion fun _ => ?_
        exact isCompact_modelPuncturedTorus4D.image_of_continuousOn (((G k).stage.contMDiffOn_torusMap j').continuousOn.mono
          ((G k).stage.torus_subset_dom j'))
      exact (hc1.union hc2).isClosed
    let W : Set M := (G k).stage.toThickened.intSet ∩ (K_cut1 ∪ K_cut2)ᶜ
    have hW_open : IsOpen W := (G k).stage.toThickened.isOpen_intSet.inter hKcut_cl.isOpen_compl
    have hval_eq : F_tot (handleToEuc4 p) = (G k).stage.baseMap (handleToEuc4 q0) := by
      rw [hFtot_near_punc idx p hp]; rfl
    have hmem_W : F_tot (handleToEuc4 p) ∈ W := by
      rw [hval_eq]; refine ⟨?_, ?_⟩
      · rw [(G k).stage.intSet_eq]
        exact Or.inr (mem_iUnion.mpr ⟨j, ⟨handleToEuc4 q0, ⟨q0, ⟨hq0_seam, hpv⟩, rfl⟩, rfl⟩⟩)
      · rintro (⟨_, ⟨q1, ⟨hq1P, hq1ge⟩, rfl⟩, hEq⟩ | hy2)
        · have hEqE := (G k).stage.injOn_base ⟨q0, punctureSeam_subset_puncturedDiscBase (G k).stage.genus_pos j hq0_seam, rfl⟩
            ⟨q1, hq1P, rfl⟩ hEq.symm
          have hqEq := isEmbedding_handleToEuc4.injective hEqE
          subst hqEq; change (1 / 2 : ℝ) ≤ ‖u'‖ at hq1ge; linarith
        · rcases mem_iUnion.mp hy2 with ⟨j', hy2'⟩; rcases mem_iUnion.mp hy2' with ⟨hjj', hyT'⟩
          have hmemT : (G k).stage.baseMap (handleToEuc4 q0) ∈ (G k).stage.torusMap j '' modelPuncturedTorus4D := by
            have hI : (G k).stage.baseMap (handleToEuc4 q0) ∈
                ((G k).stage.baseMap '' (handleToEuc4 '' puncturedDiscBase (G k).stage.toThickened.genus (G k).stage.genus_pos)) ∩
                ((G k).stage.torusMap j '' modelPuncturedTorus4D) := by
              rw [(G k).stage.base_inter_torus j]; exact ⟨handleToEuc4 q0, ⟨q0, hq0_seam, rfl⟩, rfl⟩
            exact hI.2
          exact Set.disjoint_left.mp ((G k).stage.torus_pw_disjoint hjj') hyT' hmemT
    refine ⟨W, hW_open, hmem_W, fun y hy => ?_⟩
    have hyInt := hy.1; rw [(G k).stage.intSet_eq] at hyInt
    rcases hyInt with ((⟨_, ⟨q, ⟨⟨hq1, hq2⟩, hqgt⟩, rfl⟩, rfl⟩ | hyT) | hyS)
    · have hq_lt12 : ‖(q.1 : Euc2)‖ < 1 / 2 := by
        by_contra hge; push Not at hge
        exact hy.2 (Or.inl ⟨handleToEuc4 q, ⟨q, ⟨fun j' => (hqgt j').le, hge⟩, rfl⟩, rfl⟩)
      let p' : StandardHandle := (⟨c k + r k • (q.1 : Euc2), by
        rw [mem_closedBall_zero_iff]
        exact le_of_lt <| calc ‖c k + r k • (q.1 : Euc2)‖ ≤ ‖c k‖ + ‖r k • (q.1 : Euc2)‖ := norm_add_le _ _
          _ = ‖c k‖ + r k * ‖(q.1 : Euc2)‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hr0 k)]
          _ < ‖c k‖ + r k := by nlinarith [hr0 k]
          _ ≤ 1 := (hc_in k).le⟩, q.2)
      have hp'_eq : F_tot (handleToEuc4 p') = (G k).stage.baseMap (handleToEuc4 q) := by
        have hlt_col : ‖(euc4ToEuc2Prod (handleToEuc4 p')).1 - c k‖ < (1 + ε_col) * r k := by
          simp only [p', handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, add_sub_cancel_left,
            norm_smul, Real.norm_eq_abs, abs_of_pos (hr0 k)]
          nlinarith [hεcol_pos, hr0 k]
        rw [hFtot_in_k k _ hlt_col]
        have harg : affDisc4DInv (c k) (r k) (handleToEuc4 p') = handleToEuc4 q := by
          simp only [affDisc4DInv, p', handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, add_sub_cancel_left,
            smul_smul, inv_mul_cancel₀ (hr0 k).ne', one_smul]
        rw [harg, hFgk_in k _ (hWk_sub k (Or.inl ⟨q, fun j' => (hqgt j').le, rfl⟩))]
        simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using (by linarith [hδk_le8 k] : ‖(q.1 : Euc2)‖ ≤ 1 - δk k)
      left; left; refine ⟨handleToEuc4 p', ⟨p', ⟨⟨?_, hq2⟩, fun idx' => ?_⟩, rfl⟩, hp'_eq⟩
      · rw [OpenD2, Metric.mem_ball, dist_zero_right]
        change ‖c k + r k • (q.1 : Euc2)‖ < 1
        calc ‖c k + r k • (q.1 : Euc2)‖ ≤ ‖c k‖ + ‖r k • (q.1 : Euc2)‖ := norm_add_le _ _
          _ = ‖c k‖ + r k * ‖(q.1 : Euc2)‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hr0 k)]
          _ < ‖c k‖ + r k := by nlinarith [hr0 k]
          _ < 1 := hc_in k
      · by_cases hk' : (eIdx idx').1 = k
        · rcases hidx' : eIdx idx' with ⟨k', j'⟩
          rw [hidx'] at hk'; dsimp only at hk'; subst hk'
          have huP' : uP idx' = c k + r k • punctureCenter (G k).stage.toThickened.genus j' := by
            dsimp only [uP]; rw [hidx']
          have hδP' : δP idx' = r k * punctureRadius (G k).stage.toThickened.genus := by
            dsimp only [δP]; rw [hidx']
          rw [hδP', huP']
          change r k * punctureRadius (G k).stage.toThickened.genus <
            ‖(c k + r k • (q.1 : Euc2)) - (c k + r k • punctureCenter (G k).stage.toThickened.genus j')‖
          rw [show c k + r k • (q.1 : Euc2) - (c k + r k • punctureCenter (G k).stage.toThickened.genus j') =
            r k • ((q.1 : Euc2) - punctureCenter (G k).stage.toThickened.genus j') by rw [smul_sub]; abel,
            norm_smul, Real.norm_eq_abs, abs_of_pos (hr0 k)]
          have hgtj' := hqgt j'
          nlinarith [hr0 k]
        · have hsep := hc_disj hk'
          have h4' := punctureCenter_norm_add_radius_lt_quarter (G (eIdx idx').1).stage.genus_pos (eIdx idx').2
          rw [hδP_eq_val idx', huP_eq_val idx']
          change r (eIdx idx').1 * punctureRadius (G (eIdx idx').1).stage.toThickened.genus <
            ‖(c k + r k • (q.1 : Euc2)) - (c (eIdx idx').1 + r (eIdx idx').1 • punctureCenter (G (eIdx idx').1).stage.toThickened.genus (eIdx idx').2)‖
          have htri : ‖c (eIdx idx').1 - c k‖ ≤
              ‖(c k + r k • (q.1 : Euc2)) - (c (eIdx idx').1 + r (eIdx idx').1 • punctureCenter (G (eIdx idx').1).stage.toThickened.genus (eIdx idx').2)‖ +
              ‖r k • (q.1 : Euc2)‖ +
              ‖r (eIdx idx').1 • punctureCenter (G (eIdx idx').1).stage.toThickened.genus (eIdx idx').2‖ := by
            have hEq : c (eIdx idx').1 - c k =
                -((c k + r k • (q.1 : Euc2)) - (c (eIdx idx').1 + r (eIdx idx').1 • punctureCenter (G (eIdx idx').1).stage.toThickened.genus (eIdx idx').2)) +
                r k • (q.1 : Euc2) - r (eIdx idx').1 • punctureCenter (G (eIdx idx').1).stage.toThickened.genus (eIdx idx').2 := by abel
            calc ‖c (eIdx idx').1 - c k‖
                ≤ ‖-((c k + r k • (q.1 : Euc2)) - (c (eIdx idx').1 + r (eIdx idx').1 • punctureCenter (G (eIdx idx').1).stage.toThickened.genus (eIdx idx').2)) +
                    r k • (q.1 : Euc2)‖ + ‖r (eIdx idx').1 • punctureCenter (G (eIdx idx').1).stage.toThickened.genus (eIdx idx').2‖ := by
                    rw [hEq]; exact norm_sub_le _ _
              _ ≤ ‖(c k + r k • (q.1 : Euc2)) - (c (eIdx idx').1 + r (eIdx idx').1 • punctureCenter (G (eIdx idx').1).stage.toThickened.genus (eIdx idx').2)‖ +
                  ‖r k • (q.1 : Euc2)‖ + ‖r (eIdx idx').1 • punctureCenter (G (eIdx idx').1).stage.toThickened.genus (eIdx idx').2‖ := by
                    have h1 := norm_add_le (-((c k + r k • (q.1 : Euc2)) - (c (eIdx idx').1 + r (eIdx idx').1 • punctureCenter (G (eIdx idx').1).stage.toThickened.genus (eIdx idx').2)))
                      (r k • (q.1 : Euc2))
                    rw [norm_neg] at h1; linarith
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hr0 k),
            abs_of_pos (hr0 (eIdx idx').1)] at htri
          nlinarith [hr0 k, hr0 (eIdx idx').1]
    · rcases mem_iUnion.mp hyT with ⟨j', hyTj'⟩
      by_cases hjj : j' = j
      · subst hjj; exact Or.inl (Or.inr hyTj')
      · exfalso; apply hy.2; right; refine mem_iUnion.mpr ⟨j', mem_iUnion.mpr ⟨hjj, ?_⟩⟩
        rcases hyTj' with ⟨z, hz, rfl⟩
        exact ⟨z, (by rcases hz with ⟨q, ⟨hq, -⟩, rfl⟩; exact ⟨q, ⟨torusPuncturedInt2D_subset hq, trivial⟩, rfl⟩), rfl⟩
    · rcases mem_iUnion.mp hyS with ⟨j', _, ⟨q, ⟨hqs, hqv⟩, rfl⟩, rfl⟩
      by_cases hjj : j' = j
      · subst hjj
        let p' : StandardHandle := (⟨c k + r k • (q.1 : Euc2), by
          rw [mem_closedBall_zero_iff]
          have h4 := punctureBall_norm_lt_quarter (G k).stage.genus_pos j hqs.le
          exact le_of_lt <| calc ‖c k + r k • (q.1 : Euc2)‖ ≤ ‖c k‖ + ‖r k • (q.1 : Euc2)‖ := norm_add_le _ _
            _ = ‖c k‖ + r k * ‖(q.1 : Euc2)‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hr0 k)]
            _ < ‖c k‖ + r k := by nlinarith [hr0 k]
            _ ≤ 1 := (hc_in k).le⟩, q.2)
        have hp'_s : ‖(p'.1 : Euc2) - uP idx‖ = δP idx := by
          rw [huP_eq_val idx, hδP_eq_val idx]
          change ‖(c k + r k • (q.1 : Euc2)) - (c k + r k • punctureCenter (G k).stage.toThickened.genus j)‖ =
            r k * punctureRadius (G k).stage.toThickened.genus
          rw [show c k + r k • (q.1 : Euc2) - (c k + r k • punctureCenter (G k).stage.toThickened.genus j) =
            r k • ((q.1 : Euc2) - punctureCenter (G k).stage.toThickened.genus j) by rw [smul_sub]; abel,
            norm_smul, Real.norm_eq_abs, abs_of_pos (hr0 k), hqs]
        right; refine ⟨handleToEuc4 p', ⟨p', ⟨hp'_s, hqv⟩, rfl⟩, ?_⟩
        rw [hFtot_near_punc idx p' hp'_s]
        have harg : affDisc4DInv (c k) (r k) (handleToEuc4 p') = handleToEuc4 q := by
          simp only [affDisc4DInv, p', handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, add_sub_cancel_left,
            smul_smul, inv_mul_cancel₀ (hr0 k).ne', one_smul]
        rw [harg]
      · exfalso; apply hy.2; right; refine mem_iUnion.mpr ⟨j', mem_iUnion.mpr ⟨hjj, ?_⟩⟩
        have hI : (G k).stage.baseMap (handleToEuc4 q) ∈
            ((G k).stage.baseMap '' (handleToEuc4 '' puncturedDiscBase (G k).stage.toThickened.genus (G k).stage.genus_pos)) ∩
            ((G k).stage.torusMap j' '' modelPuncturedTorus4D) := by
          rw [(G k).stage.base_inter_torus j']; exact ⟨handleToEuc4 q, ⟨q, hqs, rfl⟩, rfl⟩
        exact hI.2
  -- Build Stage 1 `S_out : SmoothModelSurfaceStage4D b`!
  let hS := SmoothModelSurfaceStage4D.ofMultiPuncturedBase hg_tot uP δP hδP0 huP_in huP_disj
    F_tot U_tot hUtot_open hFtot_cd hFtot_bij hFtot_dom hFtot_inj hFtot_K hFtot_b
    torusMapP torusDomP (fun idx => (G (eIdx idx).1).stage.isOpen_torusOpenDom (eIdx idx).2)
    (fun idx => (G (eIdx idx).1).stage.contMDiffOn_torusMap (eIdx idx).2)
    (fun idx => (G (eIdx idx).1).stage.bij_fderiv_torusMap (eIdx idx).2)
    (fun idx => (G (eIdx idx).1).stage.torus_subset_dom (eIdx idx).2)
    (fun idx => (G (eIdx idx).1).stage.injOn_torus (eIdx idx).2)
    htor_pw htor_K seamParamP hseam_glue hbase_inter_torus hseam_open
  let S_out : SmoothModelSurfaceStage4D b := hS.1
  obtain ⟨hG_eq, hS_thick, hS_basisA, hS_basisB⟩ := hS.2
  -- Transport `childA`, `childB` across the exact `FramedDiskBoundary` equalities!
  have hEq_bA : ∀ idx : Fin S_out.toThickened.genus,
      (G (eIdx (idx.cast hG_eq)).1).stage.toThickened.basisA (eIdx (idx.cast hG_eq)).2 =
      S_out.toThickened.basisA idx := fun idx => by
    cases hB1 : (G (eIdx (idx.cast hG_eq)).1).stage.toThickened.basisA (eIdx (idx.cast hG_eq)).2
    cases hB2 : S_out.toThickened.basisA idx
    congr 1; funext p
    have h1 := hS_basisA (idx.cast hG_eq) p
    have hcast : (idx.cast hG_eq).cast hG_eq.symm = idx := by ext; simp
    rw [hcast, hB2] at h1
    have h2 := (G (eIdx (idx.cast hG_eq)).1).stage.basisA_eq (eIdx (idx.cast hG_eq)).2 p
    rw [hB1] at h2
    exact h2.trans h1.symm
  have hEq_bB : ∀ idx : Fin S_out.toThickened.genus,
      (G (eIdx (idx.cast hG_eq)).1).stage.toThickened.basisB (eIdx (idx.cast hG_eq)).2 =
      S_out.toThickened.basisB idx := fun idx => by
    cases hB1 : (G (eIdx (idx.cast hG_eq)).1).stage.toThickened.basisB (eIdx (idx.cast hG_eq)).2
    cases hB2 : S_out.toThickened.basisB idx
    congr 1; funext p
    have h1 := hS_basisB (idx.cast hG_eq) p
    have hcast : (idx.cast hG_eq).cast hG_eq.symm = idx := by ext; simp
    rw [hcast, hB2] at h1
    have h2 := (G (eIdx (idx.cast hG_eq)).1).stage.basisB_eq (eIdx (idx.cast hG_eq)).2 p
    rw [hB1] at h2
    exact h2.trans h1.symm
  let cA : ∀ idx : Fin S_out.toThickened.genus, SmoothModelGrope4D (S_out.toThickened.basisA idx) a := fun idx =>
    hEq_bA idx ▸ (G (eIdx (idx.cast hG_eq)).1).childA (eIdx (idx.cast hG_eq)).2
  let cB : ∀ idx : Fin S_out.toThickened.genus, SmoothModelGrope4D (S_out.toThickened.basisB idx) a := fun idx =>
    hEq_bB idx ▸ (G (eIdx (idx.cast hG_eq)).1).childB (eIdx (idx.cast hG_eq)).2
  have hcA_body : ∀ idx, SmoothModelGrope4D.bodyCarrier (cA idx) =
      SmoothModelGrope4D.bodyCarrier ((G (eIdx (idx.cast hG_eq)).1).childA (eIdx (idx.cast hG_eq)).2) := fun idx =>
    eqRec_smoothModelGrope4D_bodyCarrier _ _
  have hcB_body : ∀ idx, SmoothModelGrope4D.bodyCarrier (cB idx) =
      SmoothModelGrope4D.bodyCarrier ((G (eIdx (idx.cast hG_eq)).1).childB (eIdx (idx.cast hG_eq)).2) := fun idx =>
    eqRec_smoothModelGrope4D_bodyCarrier _ _
  have hcA_caps : ∀ idx, SmoothModelGrope4D.capsCarrier (cA idx) =
      SmoothModelGrope4D.capsCarrier ((G (eIdx (idx.cast hG_eq)).1).childA (eIdx (idx.cast hG_eq)).2) := fun idx =>
    eqRec_smoothModelGrope4D_capsCarrier _ _
  have hcB_caps : ∀ idx, SmoothModelGrope4D.capsCarrier (cB idx) =
      SmoothModelGrope4D.capsCarrier ((G (eIdx (idx.cast hG_eq)).1).childB (eIdx (idx.cast hG_eq)).2) := fun idx =>
    eqRec_smoothModelGrope4D_capsCarrier _ _
  have hcA_open : ∀ idx, SmoothModelGrope4D.openCapsCarrier (cA idx) =
      SmoothModelGrope4D.openCapsCarrier ((G (eIdx (idx.cast hG_eq)).1).childA (eIdx (idx.cast hG_eq)).2) := fun idx =>
    eqRec_smoothModelGrope4D_openCapsCarrier _ _
  have hcB_open : ∀ idx, SmoothModelGrope4D.openCapsCarrier (cB idx) =
      SmoothModelGrope4D.openCapsCarrier ((G (eIdx (idx.cast hG_eq)).1).childB (eIdx (idx.cast hG_eq)).2) := fun idx =>
    eqRec_smoothModelGrope4D_openCapsCarrier _ _
  -- Verify `childA_inter_stage`, `childB_inter_stage`, `child_body_pw`, `child_openCaps_disj_body`!
  have hbasis_disj_base : ∀ (k : Fin m) (j : Fin (G k).stage.toThickened.genus),
      Disjoint (Set.range ((G k).stage.toThickened.basisA j).map)
        ((G k).stage.baseMap '' (handleToEuc4 '' puncturedDiscBase (G k).stage.toThickened.genus (G k).stage.genus_pos)) ∧
      Disjoint (Set.range ((G k).stage.toThickened.basisB j).map)
        ((G k).stage.baseMap '' (handleToEuc4 '' puncturedDiscBase (G k).stage.toThickened.genus (G k).stage.genus_pos)) := by
    intro k j
    have hTB := torusBasis_mem_and_not_bdry
    have hseam_to_bdry : ∀ (q : StandardHandle), ‖(q.1 : Euc2) - punctureCenter (G k).stage.toThickened.genus j‖ =
        punctureRadius (G k).stage.toThickened.genus →
        ∃ t : BoundaryS1 × BoundaryS1 × ClosedD2, (t.1, t.2.1) ∈ torusPuncturedBdry ∧
          (G k).stage.baseMap (handleToEuc4 q) = (G k).stage.torusMap j (torusThickMap t.1.1 t.2.1.1 t.2.2.1) := by
      intro q hqs
      let θ : BoundaryS1 := ⟨(punctureRadius (G k).stage.toThickened.genus)⁻¹ •
        ((q.1 : Euc2) - punctureCenter (G k).stage.toThickened.genus j),
        mem_sphere_zero_iff_norm.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (punctureRadius_pos (G k).stage.genus_pos),
            hqs, inv_mul_cancel₀ (punctureRadius_pos (G k).stage.genus_pos).ne'])⟩
      let q_att : attachingRegion := ⟨(⟨θ.1, mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp θ.2).le⟩, q.2), θ.2⟩
      have hq_eq : punctureSeamMap (G k).stage.toThickened.genus (G k).stage.genus_pos j q_att = q := by
        apply Prod.ext
        · apply Subtype.ext
          change punctureCenter (G k).stage.toThickened.genus j +
            punctureRadius (G k).stage.toThickened.genus • θ.1 = q.1.1
          dsimp only [θ]
          rw [smul_smul, mul_inv_cancel₀ (punctureRadius_pos (G k).stage.genus_pos).ne', one_smul, add_sub_cancel]
        · rfl
      refine ⟨((G k).stage.seamParam j ⟨q_att.1.1.1, q_att.2⟩ |>.1.1,
        (G k).stage.seamParam j ⟨q_att.1.1.1, q_att.2⟩ |>.1.2, q_att.1.2),
        ((G k).stage.seamParam j ⟨q_att.1.1.1, q_att.2⟩).2, ?_⟩
      rw [← hq_eq, (G k).stage.seam_glue j q_att]
    constructor
    · rw [Set.disjoint_left]; rintro y ⟨p, rfl⟩ hyB
      have hyT : ((G k).stage.toThickened.basisA j).map p ∈ (G k).stage.torusMap j '' modelPuncturedTorus4D := by
        rw [(G k).stage.basisA_eq j p]; exact ⟨torusBasisAMap p, (hTB.1 p).1, rfl⟩
      have hyI : ((G k).stage.toThickened.basisA j).map p ∈
          ((G k).stage.baseMap '' (handleToEuc4 '' puncturedDiscBase (G k).stage.toThickened.genus (G k).stage.genus_pos)) ∩
          ((G k).stage.torusMap j '' modelPuncturedTorus4D) := ⟨hyB, hyT⟩
      rw [(G k).stage.base_inter_torus j] at hyI
      rcases hyI with ⟨_, ⟨q, hqs, rfl⟩, hqEq⟩
      obtain ⟨t, htB, htEq⟩ := hseam_to_bdry q hqs
      rw [(G k).stage.basisA_eq j p] at hqEq
      have ht_mem : torusThickMap t.1.1 t.2.1.1 t.2.2.1 ∈ modelPuncturedTorus4D :=
        ⟨((t.1, t.2.1), t.2.2), ⟨htB.ge, trivial⟩, rfl⟩
      have hEqE := (G k).stage.injOn_torus j (hTB.1 p).1 ht_mem (hqEq.symm.trans htEq)
      exact (hTB.1 p).2 ⟨t, htB, hEqE.symm⟩
    · rw [Set.disjoint_left]; rintro y ⟨p, rfl⟩ hyB
      have hyT : ((G k).stage.toThickened.basisB j).map p ∈ (G k).stage.torusMap j '' modelPuncturedTorus4D := by
        rw [(G k).stage.basisB_eq j p]; exact ⟨torusBasisBMap p, (hTB.2 p).1, rfl⟩
      have hyI : ((G k).stage.toThickened.basisB j).map p ∈
          ((G k).stage.baseMap '' (handleToEuc4 '' puncturedDiscBase (G k).stage.toThickened.genus (G k).stage.genus_pos)) ∩
          ((G k).stage.torusMap j '' modelPuncturedTorus4D) := ⟨hyB, hyT⟩
      rw [(G k).stage.base_inter_torus j] at hyI
      rcases hyI with ⟨_, ⟨q, hqs, rfl⟩, hqEq⟩
      obtain ⟨t, htB, htEq⟩ := hseam_to_bdry q hqs
      rw [(G k).stage.basisB_eq j p] at hqEq
      have ht_mem : torusThickMap t.1.1 t.2.1.1 t.2.2.1 ∈ modelPuncturedTorus4D :=
        ⟨((t.1, t.2.1), t.2.2), ⟨htB.ge, trivial⟩, rfl⟩
      have hEqE := (G k).stage.injOn_torus j (hTB.2 p).1 ht_mem (hqEq.symm.trans htEq)
      exact (hTB.2 p).2 ⟨t, htB, hEqE.symm⟩
  have hchild_disj_Ftot : ∀ (k : Fin m) (j : Fin (G k).stage.toThickened.genus) (B : Set M),
      (B ⊆ SmoothModelGrope4D.bodyCarrier (G k)) →
      (B ∩ (G k).stage.toThickened.thickening ⊆
        Set.range ((G k).stage.toThickened.basisA j).map ∪ Set.range ((G k).stage.toThickened.basisB j).map) →
      (∀ l, Disjoint B (V l)) →
      Disjoint B (F_tot '' (handleToEuc4 '' P_tot)) := by
    intro k j B hB_sub hB_bas hB_V
    rw [Set.disjoint_left]
    rintro y hyB ⟨_, ⟨p, hp, rfl⟩, hyEq⟩
    rw [← hyEq] at hyB
    rcases hFtot_class p hp with ⟨l, _, _, hlG⟩ | ⟨l, _, _, hlV⟩ | ⟨l, _, _, hlO⟩ | ⟨hfar, hEq⟩
    · by_cases hlk : l = k
      · subst hlk
        have hy_st : F_tot (handleToEuc4 p) ∈ (G l).stage.toThickened.thickening := by
          rw [(G l).stage.thickening_eq]; exact Or.inl hlG
        rcases hB_bas ⟨hyB, hy_st⟩ with hyA | hyB'
        · exact Set.disjoint_left.mp (hbasis_disj_base l j).1 hyA hlG
        · exact Set.disjoint_left.mp (hbasis_disj_base l j).2 hyB' hlG
      · exact Set.disjoint_left.mp (hG_pw hlk) (SmoothModelGrope4D.stage_base_subset_bodyCarrier (G l) hlG) (hB_sub hyB)
    · exact Set.disjoint_left.mp (hB_V l) hyB hlV
    · rcases hlO with ⟨w, hw, hwEq⟩
      have hy_bk : F_tot (handleToEuc4 p) ∈ Set.range (b_k k).map :=
        (hG_inter_base k) ▸ ⟨hB_sub hyB, ⟨_, haff_Kout_sub_Pbase l ⟨w, hw, rfl⟩, hwEq⟩⟩
      exact Set.disjoint_left.mp (hB_V k) hyB (hV_seam k hy_bk)
    · have hy_bk : F_tot (handleToEuc4 p) ∈ Set.range (b_k k).map :=
        (hG_inter_base k) ▸ ⟨hB_sub hyB, ⟨handleToEuc4 p, ⟨p, fun l => by nlinarith [hfar l, hεcol_pos, hr0 l], rfl⟩, hEq.symm⟩⟩
      exact Set.disjoint_left.mp (hB_V k) hyB (hV_seam k hy_bk)
  have hchildA_sub_body : ∀ (k : Fin m) (j : Fin (G k).stage.toThickened.genus),
      SmoothModelGrope4D.bodyCarrier ((G k).childA j) ⊆ (G k).bodyCarrier :=
    fun _ j _ hy => Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hy⟩))
  have hchildB_sub_body : ∀ (k : Fin m) (j : Fin (G k).stage.toThickened.genus),
      SmoothModelGrope4D.bodyCarrier ((G k).childB j) ⊆ (G k).bodyCarrier :=
    fun _ j _ hy => Or.inr (mem_iUnion.mpr ⟨j, hy⟩)
  have hchildA_sub_open : ∀ (k : Fin m) (j : Fin (G k).stage.toThickened.genus),
      SmoothModelGrope4D.openCapsCarrier ((G k).childA j) ⊆ (G k).openCapsCarrier :=
    fun _ j _ hy => Or.inl (mem_iUnion.mpr ⟨j, hy⟩)
  have hchildB_sub_open : ∀ (k : Fin m) (j : Fin (G k).stage.toThickened.genus),
      SmoothModelGrope4D.openCapsCarrier ((G k).childB j) ⊆ (G k).openCapsCarrier :=
    fun _ j _ hy => Or.inr (mem_iUnion.mpr ⟨j, hy⟩)
  have hG_sub_tot : ∀ (k : Fin m),
      (G k).bodyCarrier ⊆ baseImg ∪ (⋃ k' : Fin m, (G k').bodyCarrier) ∪ V_amb :=
    fun k _ hy => Or.inl (Or.inr (mem_iUnion.mpr ⟨k, hy⟩))
  have hcA_disj_V : ∀ (k : Fin m) (j : Fin (G k).stage.toThickened.genus) (l : Fin m),
      Disjoint (SmoothModelGrope4D.bodyCarrier ((G k).childA j)) (V l) := fun k j l => by
    rw [Set.disjoint_left]; intro y hyA hyV
    by_cases hlk : l = k
    · subst hlk; exact hyV.2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hyA⟩)))
    · exact hyV.2 (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨Ne.symm hlk,
        hchildA_sub_body k j hyA⟩⟩)))))
  have hcB_disj_V : ∀ (k : Fin m) (j : Fin (G k).stage.toThickened.genus) (l : Fin m),
      Disjoint (SmoothModelGrope4D.bodyCarrier ((G k).childB j)) (V l) := fun k j l => by
    rw [Set.disjoint_left]; intro y hyB hyV
    by_cases hlk : l = k
    · subst hlk; exact hyV.2 (Or.inr (mem_iUnion.mpr ⟨j, hyB⟩))
    · exact hyV.2 (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨Ne.symm hlk,
        hchildB_sub_body k j hyB⟩⟩)))))
  let G_out : SmoothModelGrope4D b (a + 1) :=
    { stage := S_out
      childA := cA
      childB := cB
      childA_inter_stage := fun idx => by
        let k := (eIdx (idx.cast hG_eq)).1; let j := (eIdx (idx.cast hG_eq)).2
        change SmoothModelGrope4D.bodyCarrier (cA idx) ∩ S_out.toThickened.thickening = _
        rw [hcA_body idx, hS_thick]
        apply Subset.antisymm
        · rintro y ⟨hyA, hyF | hyT⟩
          · exact False.elim (Set.disjoint_left.mp (hchild_disj_Ftot k j _
              (hchildA_sub_body k j)
              (by rw [(G k).childA_inter_stage j]; exact subset_union_left)
              (hcA_disj_V k j)) hyA hyF)
          · rcases mem_iUnion.mp hyT with ⟨idx', hyT'⟩
            by_cases hk : (eIdx idx').1 = k
            · have hy_st : y ∈ (G k).stage.toThickened.thickening := by
                rw [(G k).stage.thickening_eq]; right
                dsimp only [torusMapP] at hyT'
                revert hk hyT'; generalize eIdx idx' = p; rcases p with ⟨k', j'⟩; dsimp only
                intro hyT' hk; subst hk; exact mem_iUnion.mpr ⟨j', hyT'⟩
              have hy_bA : y ∈ Set.range ((G k).stage.toThickened.basisA j).map :=
                ((G k).childA_inter_stage j) ▸ ⟨hyA, hy_st⟩
              rwa [hEq_bA idx] at hy_bA
            · exfalso
              have h1 : y ∈ SmoothModelGrope4D.bodyCarrier (G k) := hchildA_sub_body k j hyA
              have h2 : y ∈ SmoothModelGrope4D.bodyCarrier (G (eIdx idx').1) :=
                SmoothModelGrope4D.stage_torus_subset_bodyCarrier (G (eIdx idx').1) (eIdx idx').2 hyT'
              exact Set.disjoint_left.mp (hG_pw hk) h2 h1
        · refine subset_inter ?_ ?_
          · rw [← hcA_body idx]; exact SmoothModelGrope4D.bdry_subset_bodyCarrier (cA idx)
          · rw [← hS_thick]; exact S_out.toThickened.basisA_subset idx
      childB_inter_stage := fun idx => by
        let k := (eIdx (idx.cast hG_eq)).1; let j := (eIdx (idx.cast hG_eq)).2
        change SmoothModelGrope4D.bodyCarrier (cB idx) ∩ S_out.toThickened.thickening = _
        rw [hcB_body idx, hS_thick]
        apply Subset.antisymm
        · rintro y ⟨hyB, hyF | hyT⟩
          · exact False.elim (Set.disjoint_left.mp (hchild_disj_Ftot k j _
              (hchildB_sub_body k j)
              (by rw [(G k).childB_inter_stage j]; exact subset_union_right)
              (hcB_disj_V k j)) hyB hyF)
          · rcases mem_iUnion.mp hyT with ⟨idx', hyT'⟩
            by_cases hk : (eIdx idx').1 = k
            · have hy_st : y ∈ (G k).stage.toThickened.thickening := by
                rw [(G k).stage.thickening_eq]; right
                dsimp only [torusMapP] at hyT'
                revert hk hyT'; generalize eIdx idx' = p; rcases p with ⟨k', j'⟩; dsimp only
                intro hyT' hk; subst hk; exact mem_iUnion.mpr ⟨j', hyT'⟩
              have hy_bB : y ∈ Set.range ((G k).stage.toThickened.basisB j).map :=
                ((G k).childB_inter_stage j) ▸ ⟨hyB, hy_st⟩
              rwa [hEq_bB idx] at hy_bB
            · exfalso
              have h1 : y ∈ SmoothModelGrope4D.bodyCarrier (G k) := hchildB_sub_body k j hyB
              have h2 : y ∈ SmoothModelGrope4D.bodyCarrier (G (eIdx idx').1) :=
                SmoothModelGrope4D.stage_torus_subset_bodyCarrier (G (eIdx idx').1) (eIdx idx').2 hyT'
              exact Set.disjoint_left.mp (hG_pw hk) h2 h1
        · refine subset_inter ?_ ?_
          · rw [← hcB_body idx]; exact SmoothModelGrope4D.bdry_subset_bodyCarrier (cB idx)
          · rw [← hS_thick]; exact S_out.toThickened.basisB_subset idx
      child_body_pw := fun x y hxy => by
        rcases x with idx₁ | idx₁ <;> rcases y with idx₂ | idx₂ <;>
          simp only [Sum.elim_inl, Sum.elim_inr, hcA_body, hcB_body]
        · have hne : eIdx (idx₁.cast hG_eq) ≠ eIdx (idx₂.cast hG_eq) := fun h =>
            hxy (congrArg Sum.inl (Fin.ext (by simpa using congrArg Fin.val (eIdx.injective h))))
          revert hne
          generalize eIdx (idx₁.cast hG_eq) = p1; generalize eIdx (idx₂.cast hG_eq) = p2
          rcases p1 with ⟨k₁, j₁⟩; rcases p2 with ⟨k₂, j₂⟩; dsimp only; intro hne
          by_cases hk : k₁ = k₂
          · subst hk
            exact (G k₁).child_body_pw (show (Sum.inl j₁ : Fin _ ⊕ Fin _) ≠ Sum.inl j₂ by
              intro h; exact hne (by simp [Sum.inl.inj h]))
          · exact (hG_pw hk).mono (hchildA_sub_body k₁ j₁) (hchildA_sub_body k₂ j₂)
        · generalize eIdx (idx₁.cast hG_eq) = p1; generalize eIdx (idx₂.cast hG_eq) = p2
          rcases p1 with ⟨k₁, j₁⟩; rcases p2 with ⟨k₂, j₂⟩; dsimp only
          by_cases hk : k₁ = k₂
          · subst hk
            exact (G k₁).child_body_pw (show (Sum.inl j₁ : Fin _ ⊕ Fin _) ≠ Sum.inr j₂ by simp)
          · exact (hG_pw hk).mono (hchildA_sub_body k₁ j₁) (hchildB_sub_body k₂ j₂)
        · generalize eIdx (idx₁.cast hG_eq) = p1; generalize eIdx (idx₂.cast hG_eq) = p2
          rcases p1 with ⟨k₁, j₁⟩; rcases p2 with ⟨k₂, j₂⟩; dsimp only
          by_cases hk : k₁ = k₂
          · subst hk
            exact (G k₁).child_body_pw (show (Sum.inr j₁ : Fin _ ⊕ Fin _) ≠ Sum.inl j₂ by simp)
          · exact (hG_pw hk).mono (hchildB_sub_body k₁ j₁) (hchildA_sub_body k₂ j₂)
        · have hne : eIdx (idx₁.cast hG_eq) ≠ eIdx (idx₂.cast hG_eq) := fun h =>
            hxy (congrArg Sum.inr (Fin.ext (by simpa using congrArg Fin.val (eIdx.injective h))))
          revert hne
          generalize eIdx (idx₁.cast hG_eq) = p1; generalize eIdx (idx₂.cast hG_eq) = p2
          rcases p1 with ⟨k₁, j₁⟩; rcases p2 with ⟨k₂, j₂⟩; dsimp only; intro hne
          by_cases hk : k₁ = k₂
          · subst hk
            exact (G k₁).child_body_pw (show (Sum.inr j₁ : Fin _ ⊕ Fin _) ≠ Sum.inr j₂ by
              intro h; exact hne (by simp [Sum.inr.inj h]))
          · exact (hG_pw hk).mono (hchildB_sub_body k₁ j₁) (hchildB_sub_body k₂ j₂)
      child_openCaps_disj_body := fun x => by
        have hbody_sub : S_out.toThickened.thickening ∪
            (⋃ idx, SmoothModelGrope4D.bodyCarrier (cA idx)) ∪
            (⋃ idx, SmoothModelGrope4D.bodyCarrier (cB idx)) ⊆
            baseImg ∪ (⋃ k : Fin m, SmoothModelGrope4D.bodyCarrier (G k)) ∪ V_amb := by
          refine union_subset (union_subset ?_ (iUnion_subset fun idx => ?_)) (iUnion_subset fun idx => ?_)
          · rw [hS_thick]
            refine union_subset hFtot_range_sub (iUnion_subset fun idx => ?_)
            exact (SmoothModelGrope4D.stage_torus_subset_bodyCarrier (G (eIdx idx).1) (eIdx idx).2).trans
              (hG_sub_tot (eIdx idx).1)
          · rw [hcA_body idx]
            exact (hchildA_sub_body _ _).trans (hG_sub_tot _)
          · rw [hcB_body idx]
            exact (hchildB_sub_body _ _).trans (hG_sub_tot _)
        cases x with
        | inl idx =>
          simp only [Sum.elim_inl, hcA_open]
          let k := (eIdx (idx.cast hG_eq)).1; let j := (eIdx (idx.cast hG_eq)).2
          exact (Disjoint.union_right (Disjoint.union_right (hG_openCaps_disj_base k)
            (disjoint_iUnion_right.mpr fun k' => hG_openCaps_disj_bodies k k'))
            (hVamb_openCaps k).symm).mono (hchildA_sub_open k j) hbody_sub
        | inr idx =>
          simp only [Sum.elim_inr, hcB_open]
          let k := (eIdx (idx.cast hG_eq)).1; let j := (eIdx (idx.cast hG_eq)).2
          exact (Disjoint.union_right (Disjoint.union_right (hG_openCaps_disj_base k)
            (disjoint_iUnion_right.mpr fun k' => hG_openCaps_disj_bodies k k'))
            (hVamb_openCaps k).symm).mono (hchildB_sub_open k j) hbody_sub }
  refine ⟨G_out, ?_, ?_, ?_⟩
  · change S_out.toThickened.thickening ∪ (⋃ idx, SmoothModelGrope4D.bodyCarrier (cA idx)) ∪
        (⋃ idx, SmoothModelGrope4D.bodyCarrier (cB idx)) ⊆ _
    refine union_subset (union_subset ?_ (iUnion_subset fun idx => ?_)) (iUnion_subset fun idx => ?_)
    · rw [hS_thick]
      refine union_subset hFtot_range_sub (iUnion_subset fun idx => ?_)
      exact (SmoothModelGrope4D.stage_torus_subset_bodyCarrier (G (eIdx idx).1) (eIdx idx).2).trans
        (hG_sub_tot (eIdx idx).1)
    · rw [hcA_body idx]
      exact (hchildA_sub_body _ _).trans (hG_sub_tot _)
    · rw [hcB_body idx]
      exact (hchildB_sub_body _ _).trans (hG_sub_tot _)
  · ext y; change y ∈ (⋃ idx, SmoothModelGrope4D.capsCarrier (cA idx)) ∪
        (⋃ idx, SmoothModelGrope4D.capsCarrier (cB idx)) ↔ _
    simp only [mem_union, mem_iUnion, hcA_caps, hcB_caps]
    constructor
    · rintro (⟨idx, hy⟩ | ⟨idx, hy⟩)
      · exact ⟨(eIdx (idx.cast hG_eq)).1, Or.inl (mem_iUnion.mpr ⟨(eIdx (idx.cast hG_eq)).2, hy⟩)⟩
      · exact ⟨(eIdx (idx.cast hG_eq)).1, Or.inr (mem_iUnion.mpr ⟨(eIdx (idx.cast hG_eq)).2, hy⟩)⟩
    · rintro ⟨k, hyA | hyB⟩
      · rcases mem_iUnion.mp hyA with ⟨j, hy⟩
        left; refine ⟨(eIdx.symm ⟨k, j⟩).cast hG_eq.symm, ?_⟩
        generalize hp : eIdx (((eIdx.symm ⟨k, j⟩).cast hG_eq.symm).cast hG_eq) = p
        have hpeq : p = ⟨k, j⟩ := by
          rw [← hp, show ((eIdx.symm ⟨k, j⟩).cast hG_eq.symm).cast hG_eq = eIdx.symm ⟨k, j⟩ from Fin.ext rfl]
          exact eIdx.apply_symm_apply ⟨k, j⟩
        subst hpeq; exact hy
      · rcases mem_iUnion.mp hyB with ⟨j, hy⟩
        right; refine ⟨(eIdx.symm ⟨k, j⟩).cast hG_eq.symm, ?_⟩
        generalize hp : eIdx (((eIdx.symm ⟨k, j⟩).cast hG_eq.symm).cast hG_eq) = p
        have hpeq : p = ⟨k, j⟩ := by
          rw [← hp, show ((eIdx.symm ⟨k, j⟩).cast hG_eq.symm).cast hG_eq = eIdx.symm ⟨k, j⟩ from Fin.ext rfl]
          exact eIdx.apply_symm_apply ⟨k, j⟩
        subst hpeq; exact hy
  · ext y; change y ∈ (⋃ idx, SmoothModelGrope4D.openCapsCarrier (cA idx)) ∪
        (⋃ idx, SmoothModelGrope4D.openCapsCarrier (cB idx)) ↔ _
    simp only [mem_union, mem_iUnion, hcA_open, hcB_open]
    constructor
    · rintro (⟨idx, hy⟩ | ⟨idx, hy⟩)
      · exact ⟨(eIdx (idx.cast hG_eq)).1, Or.inl (mem_iUnion.mpr ⟨(eIdx (idx.cast hG_eq)).2, hy⟩)⟩
      · exact ⟨(eIdx (idx.cast hG_eq)).1, Or.inr (mem_iUnion.mpr ⟨(eIdx (idx.cast hG_eq)).2, hy⟩)⟩
    · rintro ⟨k, hyA | hyB⟩
      · rcases mem_iUnion.mp hyA with ⟨j, hy⟩
        left; refine ⟨(eIdx.symm ⟨k, j⟩).cast hG_eq.symm, ?_⟩
        generalize hp : eIdx (((eIdx.symm ⟨k, j⟩).cast hG_eq.symm).cast hG_eq) = p
        have hpeq : p = ⟨k, j⟩ := by
          rw [← hp, show ((eIdx.symm ⟨k, j⟩).cast hG_eq.symm).cast hG_eq = eIdx.symm ⟨k, j⟩ from Fin.ext rfl]
          exact eIdx.apply_symm_apply ⟨k, j⟩
        subst hpeq; exact hy
      · rcases mem_iUnion.mp hyB with ⟨j, hy⟩
        right; refine ⟨(eIdx.symm ⟨k, j⟩).cast hG_eq.symm, ?_⟩
        generalize hp : eIdx (((eIdx.symm ⟨k, j⟩).cast hG_eq.symm).cast hG_eq) = p
        have hpeq : p = ⟨k, j⟩ := by
          rw [← hp, show ((eIdx.symm ⟨k, j⟩).cast hG_eq.symm).cast hG_eq = eIdx.symm ⟨k, j⟩ from Fin.ext rfl]
          exact eIdx.apply_symm_apply ⟨k, j⟩
        subst hpeq; exact hy

end GlobalInjSeamGluingAndMultiPuncture

end Poincare4DModern.Core
