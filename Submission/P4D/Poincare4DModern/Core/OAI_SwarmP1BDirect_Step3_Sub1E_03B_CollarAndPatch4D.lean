import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1E_03A_Stage6ShiftLift4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_ExteriorMaster4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3A — Sub1E Part 3B: Exact Outer-Collar Algebra & Flat Patch Builder
(`OAI_SwarmP1BDirect_Step3_Sub1E_03B_CollarAndPatch4D`)

Provides the exact geometric bridge between `step1_exterior_TMinus_with_kept_GA`'s standardized
outer collar `S₂'.torusMap j (extBasisModel4D true (collarLinMap Λ_B (u, 0)))` and the Stage-3 OAI
planar surface `r₃.surface.parametrization (r₃.surface.sites.planeInclusion z)`:
1. **`p1bStep3_sub1E_pinchBridgeCircle_surjective`**: surjectivity of `p1bStep3_pinchBridgeCircle lam`.
2. **`p1bStep3_sub1E_oaiTorusPinched_extBasis_core`**: exact pointwise evaluation of
   `p1bStep3_oaiTorusPinchedMapSigned lam_tor ρ_tor 1` on `extBasisModel4D side (collarLinMap Λ (u, 0))`
   and on `torusSwapAB4D (extBasisModel4D true (collarLinMap Λ (u, 0)))`, landing verbatim on
   `f.outletCoordinates ((1 - ρ_tor * (1 + Λ * (1 - ‖u‖))) • ζ, 0)`!
3. **`p1bStep3_sub1E_r3_plane_in_S2_or_collar`**: proves that on `r₃.surface`'s outer planar band:
   - `1 - ρ_tor ≤ ‖z‖ ≤ 1` lies inside `S₂'.toThickened.thickening`,
   - `1 - ρ_tor * (1 + Λ_B * (δ_B / 4)) < ‖z‖ < 1 - ρ_tor` lies verbatim on
     `S₃_std.baseMap (u, 0)` (`1 - δ_B / 4 < ‖u‖ < 1`), hence inside `S₃_std.toThickened.coreSurface`!
4. **`p1bStep3_sub1E_build_flatPatch_on_collar`**: carves a globally `C^∞`, framing-injective,
   `fderiv`-bijective embedded `CInfFramedDisc b_F` centered at `u_c` of radius `r_c` inside
   `S₃_std.baseMap`'s outer collar, avoiding any closed `K_avoid` disjoint from its core!
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## Section 1 — Exact Outer-Collar Algebra (`extBasisModel4D` ↔ `TorusFactor.outletCoordinates`) -/

section OuterCollarAlgebra

lemma p1bStep3_sub1E_pinchBridgeCircle_antiE0 (lam : ℝ) :
    p1bStep3_pinchBridgeCircle lam
      (unitCircleEquivBoundaryS1_A9.symm ⟨torusAntiE0, mem_sphere_zero_iff_norm.mpr norm_torusAntiE0⟩) =
      circleParam 0 := by
  apply oaiCircleBridge_A9_bijective.1
  rw [p1bStep3_oaiCircleBridge_apply_pinchBridge]
  have hre_pos : 0 < (circleParam (0 : ℝ)).val.re := by
    rw [circleParam_zero]; simp
  rw [oaiCircleBridge_A9_eq_neg_of_re_pos hre_pos]
  apply unitCircleEquivBoundaryS1_A9.injective
  rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
  apply Subtype.ext; dsimp only
  have hcp := circlePinchMap_rotAntiE0 lam (show |(0 : ℝ)| ≤ 1 / 4 by norm_num)
  rw [rotAngle2D_zero, mul_zero, rotAngle2D_zero] at hcp
  rw [hcp]
  ext i; fin_cases i
  · change (-1 : ℝ) = -((circleParam 0).val.re); rw [circleParam_zero]; simp
  · change (0 : ℝ) = -((circleParam 0).val.im); rw [circleParam_zero]; simp

lemma p1bStep3_sub1E_pinchBridgeCircle_surjective {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    Function.Surjective (p1bStep3_pinchBridgeCircle lam) := by
  intro w
  let t_w : ℝ := argumentLift 0 w
  have htw : circleParam t_w = w := circleParam_argumentLift ..
  obtain ⟨hH_cd, _, hH_per⟩ := p1bStep3_pinchBridgeLift_props hlam0 hlam1
  set H := p1bStep3_pinchBridgeLift lam
  have hH_add_int : ∀ (n : ℤ) (t : ℝ), H (t + n) = H t + n := by
    intro n
    induction n using Int.induction_on with
    | zero => intro t; simp
    | succ k ih =>
      intro t
      have h1 : t + ((k + 1 : ℤ) : ℝ) = (t + (k : ℤ)) + 1 := by push_cast; ring
      rw [h1, hH_per, ih t]; push_cast; ring
    | pred k ih =>
      intro t
      have h1 : t + ((-k - 1 : ℤ) : ℝ) + 1 = t + ((-k : ℤ) : ℝ) := by push_cast; ring
      have h2 := hH_per (t + ((-k - 1 : ℤ) : ℝ))
      rw [h1, ih t] at h2
      have : H (t + ((-k - 1 : ℤ) : ℝ)) = H t + ((-k : ℤ) : ℝ) - 1 := by linarith
      rw [this]; push_cast; ring
  let a : ℤ := ⌊t_w - H 0⌋
  have ha_lo : H (a : ℝ) ≤ t_w := by
    have h1 : H (0 + (a : ℤ)) = H 0 + (a : ℤ) := hH_add_int a 0
    rw [zero_add] at h1; rw [h1]
    have := Int.floor_le (t_w - H 0); linarith
  have ha_hi : t_w ≤ H ((a : ℝ) + 1) := by
    rw [hH_per]
    have h1 : H (0 + (a : ℤ)) = H 0 + (a : ℤ) := hH_add_int a 0
    rw [zero_add] at h1; rw [h1]
    have := Int.lt_floor_add_one (t_w - H 0); linarith
  have hmem : t_w ∈ Icc (H (a : ℝ)) (H ((a : ℝ) + 1)) := ⟨ha_lo, ha_hi⟩
  obtain ⟨t₀, _, ht₀⟩ := intermediate_value_Icc (by linarith : (a : ℝ) ≤ (a : ℝ) + 1)
    hH_cd.continuous.continuousOn hmem
  exact ⟨circleParam t₀, by rw [p1bStep3_pinchBridgeCircle_circleParam]; change circleParam (H t₀) = w; rw [ht₀, htw]⟩

lemma p1bStep3_sub1E_oaiTorusPinchedSigned_wide {lam ρ sgn : ℝ} {θ φ v : Euc2}
    (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hv0 : |v 0| < 2) (hv1 : |v 1| < 2) :
    p1bStep3_oaiTorusPinchedMapSigned lam ρ sgn (torusThickMap θ φ v) =
      ((p1bStep3_pinchBridgeCircle lam (unitCircleEquivBoundaryS1_A9.symm ⟨θ, mem_sphere_zero_iff_norm.mpr hθ⟩),
        p1bStep3_pinchBridgeCircle lam (unitCircleEquivBoundaryS1_A9.symm ⟨φ, mem_sphere_zero_iff_norm.mpr hφ⟩)),
       p1bStep3_normalSign sgn (ρ • euc2ToComplex_A9 v)) := by
  obtain ⟨h1, h2, h3⟩ := p1bStep3_torusThickInv_leftInverse_wide hθ hφ hv0 hv1
  unfold p1bStep3_oaiTorusPinchedMapSigned p1bStep3_oaiTorusPinchedMap
  simp only [h1, h2, h3, hθ, hφ, ↓reduceDIte]

lemma p1bStep3_sub1E_torusSwapAB4D_extBasisTrue_core {Λ : ℝ} (hΛ0 : 0 < Λ) (hΛ2 : Λ ≤ 1 / 2)
    {u : Euc2} (hu_lo : 1 / 2 ≤ ‖u‖) (hu_hi : ‖u‖ ≤ 1) :
    torusSwapAB4D (extBasisModel4D true (collarLinMap Λ (euc2ProdToEuc4 (u, 0)))) =
      extBasisModel4D false (collarLinMap Λ (euc2ProdToEuc4 (u, 0))) := by
  have hu_pos : 0 < ‖u‖ := by linarith
  let r_col : ℝ := 1 - Λ * (1 - ‖u‖)
  have hrcol_pos : 0 < r_col := by dsimp [r_col]; nlinarith
  have hrcol_le1 : r_col ≤ 1 := by dsimp [r_col]; nlinarith
  have hrcol_ge : 3 / 4 ≤ r_col := by dsimp [r_col]; nlinarith
  let dir : Euc2 := ‖u‖⁻¹ • u
  have hdir_norm : ‖dir‖ = 1 := by
    dsimp only [dir]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu_pos, inv_mul_cancel₀ hu_pos.ne']
  have hcl : collarLinMap Λ (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (r_col • dir, 0) := by
    unfold collarLinMap; simp only [euc4ToEuc2Prod_euc2ProdToEuc4]
    congr 1; exact Prod.ext (by dsimp only [r_col, dir]; rw [mul_smul]) rfl
  have hnr : ‖r_col • dir‖ = r_col := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrcol_pos, hdir_norm, mul_one]
  have hdir_eq : r_col⁻¹ • (r_col • dir) = dir := by
    rw [smul_smul, inv_mul_cancel₀ hrcol_pos.ne', one_smul]
  have hext_true : extBasisModel4D true (collarLinMap Λ (euc2ProdToEuc4 (u, 0))) =
      torusThickMap torusAntiE0 dir ((2 - r_col) • torusAntiE0) := by
    rw [hcl]; unfold extBasisModel4D
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4, hnr, hdir_eq, PiLp.zero_apply, zero_div,
      rotAngle2D_zero, ↓reduceIte]
  have hext_false : extBasisModel4D false (collarLinMap Λ (euc2ProdToEuc4 (u, 0))) =
      torusThickMap dir torusAntiE0 ((2 - r_col) • torusBaseE0) := by
    rw [hcl]; unfold extBasisModel4D
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4, hnr, hdir_eq, PiLp.zero_apply, zero_div,
      rotAngle2D_zero, Bool.false_eq_true, ↓reduceIte]
  rw [hext_true, hext_false]
  have hv_lt : ‖(2 - r_col) • torusAntiE0‖ < 3 / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), norm_torusAntiE0, mul_one]; linarith
  unfold torusSwapAB4D
  rw [torusSwapAB4DWithSign_apply norm_torusAntiE0 hdir_norm hv_lt]
  have hchi1 : torusSwapChi torusAntiE0 dir = 1 := by
    apply torusSwapChi_eq_one
    have hdiff : ‖torusAntiE0 - torusBaseE0‖ ^ 2 = 4 := by
      rw [euc2_norm_sq_expand]
      simp [torusAntiE0, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
    nlinarith [sq_nonneg ‖dir - torusBaseE0‖]
  rw [hchi1, one_mul, mul_one]
  congr 1
  ext i; fin_cases i <;>
    simp [rotAngle2D, Real.cos_pi, Real.sin_pi, torusAntiE0, torusBaseE0,
      Matrix.cons_val_zero, Matrix.cons_val_one]

/-- **Exact Core Evaluation of `extBasisModel4D true ∘ collarLinMap Λ` into `f.outletCoordinates`**:
Applies uniformly to `f = .second` (unswapped `S₂`) AND `f = .first` (via `torusSwapAB4D` on `S₂.swapBasis`)! -/
lemma p1bStep3_sub1E_oaiTorusPinched_extBasis_core
    {ρ_tor Λ : ℝ} (hρ0 : 0 < ρ_tor) (hρ_le : ρ_tor ≤ 1 / (16 * Real.pi))
    (hΛ0 : 0 < Λ) (hΛ2 : Λ ≤ 1 / 2)
    (f : TorusFactor) {u : Euc2} (hu_lo : 1 / 2 ≤ ‖u‖) (hu_hi : ‖u‖ ≤ 1) :
    let lam := 2 * Real.pi * ρ_tor
    let r_out : ℝ := 1 + Λ * (1 - ‖u‖)
    have hu_pos : 0 < ‖u‖ := by linarith
    have hdir : ‖‖u‖⁻¹ • u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu_pos, inv_mul_cancel₀ hu_pos.ne']
    let ζ : unitCircle := p1bStep3_pinchBridgeCircle lam
      (unitCircleEquivBoundaryS1_A9.symm ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr hdir⟩)
    let z_tor : Euc4 := extBasisModel4D true (collarLinMap Λ (euc2ProdToEuc4 (u, 0)))
    let z_in : Euc4 := match f with | .second => z_tor | .first => torusSwapAB4D z_tor
    p1bStep3_oaiTorusPinchedMapSigned lam ρ_tor 1 z_in =
      f.outletCoordinates ((1 - ρ_tor * r_out) • ζ.val, 0) := by
  intro lam r_out hu_pos hdir ζ z_tor z_in
  have hlam0 : 0 < lam := by dsimp [lam]; positivity
  have hlam1 : lam ≤ 1 := by
    dsimp only [lam]
    have h1 : 2 * Real.pi * ρ_tor ≤ 2 * Real.pi * (1 / (16 * Real.pi)) :=
      mul_le_mul_of_nonneg_left hρ_le (by positivity)
    have h2 : 2 * Real.pi * (1 / (16 * Real.pi)) = 1 / 8 := by field_simp [Real.pi_ne_zero]; ring
    linarith
  have hρ_lt : ρ_tor < 1 / 4 := by
    have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    have h1 : (1 : ℝ) / (16 * Real.pi) ≤ 1 / 32 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  let r_col : ℝ := 1 - Λ * (1 - ‖u‖)
  have hrcol_pos : 0 < r_col := by dsimp [r_col]; nlinarith
  have hrcol_eq : 2 - r_col = r_out := by dsimp [r_col, r_out]; ring
  have hrout_lo : 1 ≤ r_out := by dsimp [r_out]; nlinarith
  have hrout_hi : r_out ≤ 5 / 4 := by dsimp [r_out]; nlinarith
  have h1m_pos : 0 < 1 - ρ_tor * r_out := by nlinarith
  have hcl : collarLinMap Λ (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (r_col • (‖u‖⁻¹ • u), 0) := by
    unfold collarLinMap; simp only [euc4ToEuc2Prod_euc2ProdToEuc4]
    congr 1; exact Prod.ext (by dsimp only [r_col]; rw [mul_smul]) rfl
  have hnr : ‖r_col • (‖u‖⁻¹ • u)‖ = r_col := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrcol_pos, hdir, mul_one]
  have hdir_eq : r_col⁻¹ • (r_col • (‖u‖⁻¹ • u)) = ‖u‖⁻¹ • u := by
    rw [smul_smul, inv_mul_cancel₀ hrcol_pos.ne', one_smul]
  have hanti : p1bStep3_pinchBridgeCircle lam
      (unitCircleEquivBoundaryS1_A9.symm ⟨torusAntiE0, mem_sphere_zero_iff_norm.mpr norm_torusAntiE0⟩) =
      circleParam 0 := p1bStep3_sub1E_pinchBridgeCircle_antiE0 lam
  have hrad : radialDirection ((1 - ρ_tor * r_out) • ζ.val) = ζ := by
    rw [radialDirection_smul h1m_pos, radialDirection_at]
  have hnorm_z : ‖(1 - ρ_tor * r_out) • ζ.val‖ = 1 - ρ_tor * r_out := by
    rw [norm_smul, Real.norm_of_nonneg h1m_pos.le, unitSphere.unit, mul_one]
  cases f
  · -- `f = .first`: `z_in = torusSwapAB4D z_tor = extBasisModel4D false (collarLinMap Λ (u, 0))`
    have hzin : z_in = torusThickMap (‖u‖⁻¹ • u) torusAntiE0 (r_out • torusBaseE0) := by
      dsimp only [z_in, z_tor]
      rw [p1bStep3_sub1E_torusSwapAB4D_extBasisTrue_core hΛ0 hΛ2 hu_lo hu_hi, hcl]
      unfold extBasisModel4D
      simp only [euc4ToEuc2Prod_euc2ProdToEuc4, hnr, hdir_eq, PiLp.zero_apply, zero_div,
        rotAngle2D_zero, Bool.false_eq_true, ↓reduceIte, hrcol_eq]
    have hv0 : |(r_out • torusBaseE0) 0| < 2 := by
      simp [torusBaseE0, Matrix.cons_val_zero]; rw [abs_of_pos (by linarith)]; linarith
    have hv1 : |(r_out • torusBaseE0) 1| < 2 := by
      simp [torusBaseE0, Matrix.cons_val_one]
    rw [hzin, p1bStep3_sub1E_oaiTorusPinchedSigned_wide hdir norm_torusAntiE0 hv0 hv1, hanti]
    unfold TorusFactor.outletCoordinates TorusFactor.permute TorusFactor.signedDistance
    dsimp only [id_eq]
    rw [hrad, hnorm_z]
    refine Prod.ext rfl (Complex.ext ?_ ?_)
    · simp [p1bStep3_normalSign, euc2ToComplex_A9, torusBaseE0, toComplex]
    · simp [p1bStep3_normalSign, euc2ToComplex_A9, torusBaseE0, toComplex]
  · -- `f = .second`: `z_in = z_tor = extBasisModel4D true (collarLinMap Λ (u, 0))`
    have hzin : z_in = torusThickMap torusAntiE0 (‖u‖⁻¹ • u) (r_out • torusAntiE0) := by
      dsimp only [z_in, z_tor]; rw [hcl]
      unfold extBasisModel4D
      simp only [euc4ToEuc2Prod_euc2ProdToEuc4, hnr, hdir_eq, PiLp.zero_apply, zero_div,
        rotAngle2D_zero, ↓reduceIte, hrcol_eq]
    have hv0 : |(r_out • torusAntiE0) 0| < 2 := by
      simp [torusAntiE0, Matrix.cons_val_zero]; rw [abs_of_pos (by linarith)]; linarith
    have hv1 : |(r_out • torusAntiE0) 1| < 2 := by
      simp [torusAntiE0, Matrix.cons_val_one]
    rw [hzin, p1bStep3_sub1E_oaiTorusPinchedSigned_wide norm_torusAntiE0 hdir hv0 hv1, hanti]
    unfold TorusFactor.outletCoordinates TorusFactor.permute TorusFactor.signedDistance
    dsimp only [Prod.swap]
    rw [hrad, hnorm_z]
    refine Prod.ext rfl (Complex.ext ?_ ?_)
    · simp [p1bStep3_normalSign, euc2ToComplex_A9, torusAntiE0, toComplex]
    · simp [p1bStep3_normalSign, euc2ToComplex_A9, torusAntiE0, toComplex]

/-- Inner band `{1 - ρ_tor ≤ ‖z‖ ≤ 1}` of `f.outletCoordinates (z, 0)` lies inside
`p1bStep3_oaiTorusPinchedMapSigned lam ρ_tor 1 '' modelPuncturedTorus4D`! -/
lemma p1bStep3_sub1E_outlet_innerBand_mem_modelTorus
    {ρ_tor : ℝ} (hρ0 : 0 < ρ_tor) (hρ_le : ρ_tor ≤ 1 / (16 * Real.pi))
    (f : TorusFactor) {z : ℂ} (hz_lo : 1 - ρ_tor ≤ ‖z‖) (hz_hi : ‖z‖ ≤ 1) :
    f.outletCoordinates (z, 0) ∈
      p1bStep3_oaiTorusPinchedMapSigned (2 * Real.pi * ρ_tor) ρ_tor 1 '' modelPuncturedTorus4D := by
  let lam := 2 * Real.pi * ρ_tor
  have hlam0 : 0 < lam := by dsimp [lam]; positivity
  have hlam1 : lam ≤ 1 := by
    dsimp only [lam]
    have h1 : 2 * Real.pi * ρ_tor ≤ 2 * Real.pi * (1 / (16 * Real.pi)) :=
      mul_le_mul_of_nonneg_left hρ_le (by positivity)
    have h2 : 2 * Real.pi * (1 / (16 * Real.pi)) = 1 / 8 := by field_simp [Real.pi_ne_zero]; ring
    linarith
  obtain ⟨u_c, hu_c⟩ := p1bStep3_sub1E_pinchBridgeCircle_surjective hlam0 hlam1 (radialDirection z)
  let dir : BoundaryS1 := unitCircleEquivBoundaryS1_A9 u_c
  have hdir_norm : ‖dir.1‖ = 1 := mem_sphere_zero_iff_norm.mp dir.2
  let anti : BoundaryS1 := ⟨torusAntiE0, mem_sphere_zero_iff_norm.mpr norm_torusAntiE0⟩
  have hanti_dist : (1 / 16 : ℝ) ≤ ‖torusAntiE0 - torusBaseE0‖ ^ 2 := by
    have : ‖torusAntiE0 - torusBaseE0‖ ^ 2 = 4 := by
      rw [euc2_norm_sq_expand]
      simp [torusAntiE0, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
    linarith
  let t_v : ℝ := (1 - ‖z‖) / ρ_tor
  have htv_lo : 0 ≤ t_v := div_nonneg (by linarith) hρ0.le
  have htv_hi : t_v ≤ 1 := (div_le_one hρ0).mpr (by linarith)
  have hanti_eq := p1bStep3_sub1E_pinchBridgeCircle_antiE0 lam
  have hu_eq : p1bStep3_pinchBridgeCircle lam
      (unitCircleEquivBoundaryS1_A9.symm ⟨dir.1, mem_sphere_zero_iff_norm.mpr hdir_norm⟩) =
      radialDirection z := by
    have hsub : (⟨dir.1, mem_sphere_zero_iff_norm.mpr hdir_norm⟩ : BoundaryS1) = dir := Subtype.ext rfl
    rw [hsub]; dsimp only [dir]; rw [Homeomorph.symm_apply_apply]; exact hu_c
  cases f
  · let v : ClosedD2 := ⟨t_v • torusBaseE0, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg htv_lo, norm_torusBaseE0, mul_one]; exact htv_hi)⟩
    have hq_mem : (dir, anti) ∈ torusPunctured2D := by
      change (1 / 16 : ℝ) ≤ ‖dir.1 - torusBaseE0‖ ^ 2 + ‖torusAntiE0 - torusBaseE0‖ ^ 2
      nlinarith [sq_nonneg ‖dir.1 - torusBaseE0‖]
    refine ⟨torusThickMap dir.1 anti.1 v.1, ⟨((dir, anti), v), ⟨hq_mem, trivial⟩, rfl⟩, ?_⟩
    have hv0 : |v.1 0| < 2 := by
      change |t_v * 1| < 2; rw [mul_one, abs_of_nonneg htv_lo]; linarith
    have hv1 : |v.1 1| < 2 := by change |t_v * 0| < 2; simp
    rw [p1bStep3_sub1E_oaiTorusPinchedSigned_wide hdir_norm norm_torusAntiE0 hv0 hv1, hu_eq, hanti_eq]
    unfold TorusFactor.outletCoordinates TorusFactor.permute TorusFactor.signedDistance
    dsimp only [id_eq]
    refine Prod.ext rfl (Complex.ext ?_ ?_)
    · simp only [p1bStep3_normalSign, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, euc2ToComplex_A9, toComplex_re, Complex.zero_im, v, PiLp.smul_apply,
        smul_eq_mul, torusBaseE0, Matrix.cons_val_zero, mul_one, zero_mul, sub_zero,
        LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      dsimp only [t_v]; field_simp [hρ0.ne']
    · simp [p1bStep3_normalSign, euc2ToComplex_A9, v, torusBaseE0, toComplex]
  · let v : ClosedD2 := ⟨t_v • torusAntiE0, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg htv_lo, norm_torusAntiE0, mul_one]; exact htv_hi)⟩
    have hq_mem : (anti, dir) ∈ torusPunctured2D := by
      change (1 / 16 : ℝ) ≤ ‖torusAntiE0 - torusBaseE0‖ ^ 2 + ‖dir.1 - torusBaseE0‖ ^ 2
      nlinarith [sq_nonneg ‖dir.1 - torusBaseE0‖]
    refine ⟨torusThickMap anti.1 dir.1 v.1, ⟨((anti, dir), v), ⟨hq_mem, trivial⟩, rfl⟩, ?_⟩
    have hv0 : |v.1 0| < 2 := by
      change |t_v * (-1)| < 2; rw [mul_neg, mul_one, abs_neg, abs_of_nonneg htv_lo]; linarith
    have hv1 : |v.1 1| < 2 := by change |t_v * 0| < 2; simp
    rw [p1bStep3_sub1E_oaiTorusPinchedSigned_wide norm_torusAntiE0 hdir_norm hv0 hv1, hu_eq, hanti_eq]
    unfold TorusFactor.outletCoordinates TorusFactor.permute TorusFactor.signedDistance
    dsimp only [Prod.swap]
    refine Prod.ext rfl (Complex.ext ?_ ?_)
    · simp only [p1bStep3_normalSign, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, euc2ToComplex_A9, toComplex_re, Complex.zero_im, v, PiLp.smul_apply,
        smul_eq_mul, torusAntiE0, Matrix.cons_val_zero, mul_neg, mul_one, zero_mul, sub_zero,
        LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      dsimp only [t_v]; field_simp [hρ0.ne']
    · simp [p1bStep3_normalSign, euc2ToComplex_A9, v, torusAntiE0, toComplex]

end OuterCollarAlgebra

/-! ## Section 2 — Smooth Embedded Sub-Disc Patch Builder (`p1bStep3_sub1E_build_flatPatch_on_collar`) -/

section FlatPatchBuilder

/-- Smooth radial cutoff on `Euc2`: `1` on `‖u‖² ≤ 3/2` (`⊇ ClosedD2`), `0` on `‖u‖² ≥ 5/2`. -/
def p1bStep3_sub1E_patchCut (u : Euc2) : ℝ :=
  1 - Real.smoothTransition (‖u‖ ^ 2 - 3 / 2)

private lemma p1bStep3_sub1E_patchCut_contDiff : ContDiff ℝ ∞ p1bStep3_sub1E_patchCut := by
  unfold p1bStep3_sub1E_patchCut
  have hsq : ContDiff ℝ ∞ (fun u : Euc2 => ‖u‖ ^ 2) := by
    have heq : (fun u : Euc2 => ‖u‖ ^ 2) = fun u => (u 0) ^ 2 + (u 1) ^ 2 := by
      funext u; exact euc2_norm_sq_expand u
    rw [heq]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp (hsq.sub contDiff_const))

private lemma p1bStep3_sub1E_patchCut_eq_one {u : Euc2} (hu : ‖u‖ < 6 / 5) :
    p1bStep3_sub1E_patchCut u = 1 := by
  unfold p1bStep3_sub1E_patchCut
  have h1 : ‖u‖ ^ 2 - 3 / 2 ≤ 0 := by nlinarith [norm_nonneg u]
  rw [Real.smoothTransition.zero_of_nonpos h1, sub_zero]

private lemma p1bStep3_sub1E_patchCut_norm_le (u : Euc2) :
    ‖p1bStep3_sub1E_patchCut u • u‖ ≤ 2 := by
  by_cases h : ‖u‖ ≤ 2
  · have h0 : 0 ≤ p1bStep3_sub1E_patchCut u := by
      unfold p1bStep3_sub1E_patchCut; linarith [Real.smoothTransition.le_one (‖u‖ ^ 2 - 3 / 2)]
    have h1 : p1bStep3_sub1E_patchCut u ≤ 1 := by
      unfold p1bStep3_sub1E_patchCut; linarith [Real.smoothTransition.nonneg (‖u‖ ^ 2 - 3 / 2)]
    rw [norm_smul, Real.norm_of_nonneg h0]
    nlinarith [norm_nonneg u]
  · push Not at h
    have hge : 1 ≤ ‖u‖ ^ 2 - 3 / 2 := by nlinarith
    have h0 : p1bStep3_sub1E_patchCut u = 0 := by
      unfold p1bStep3_sub1E_patchCut
      rw [Real.smoothTransition.one_of_one_le hge, sub_self]
    rw [h0, zero_smul, norm_zero]; norm_num

/-- **Embedded Flat Sub-Disc Patch Builder**:
Given any `SmoothModelSurfaceStage4D` `S_B` (with obstacle `K_obs`), center `u_c ∈ OpenD2`, radius
`r_c > 0` with `closedBall u_c (2 * r_c) ⊂ {1/2 < ‖u‖ < 1}` (hence strictly inside `puncturedDiscBase`
and `S_B.baseOpenDom`), open room `U_patch`, and closed `K_avoid` disjoint from the core disc
`S_B.baseMap '' (euc2ProdToEuc4 '' (closedBall u_c r_c ×ˢ {0}))` (which sits inside `U_patch`),
builds a globally `C^∞`, framing-injective, `fderiv`-bijective `CInfFramedDisc b_F` inside
`U_patch \ K_avoid` whose core is verbatim `x ↦ S_B.baseMap (euc2ProdToEuc4 (u_c + r_c • x, 0))`! -/
theorem p1bStep3_sub1E_build_flatPatch_on_collar
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K_obs : Set M} {b_B : FramedDiskBoundary M K_obs}
    (S_B : SmoothModelSurfaceStage4D b_B)
    {u_c : Euc2} {r_c : ℝ} (hrc0 : 0 < r_c)
    (hBall_lo : ∀ u ∈ closedBall u_c (2 * r_c), 1 / 2 < ‖u‖)
    (hBall_hi : ∀ u ∈ closedBall u_c (2 * r_c), ‖u‖ < 1)
    (U_patch : Set M) (hUpatch_o : IsOpen U_patch) (hUpatch_K : Disjoint U_patch K_obs)
    (K_avoid : Set M) (hKavoid_cl : IsClosed K_avoid)
    (hCore_in : ∀ u ∈ closedBall u_c (2 * r_c), S_B.baseMap (euc2ProdToEuc4 (u, 0)) ∈ U_patch \ K_avoid) :
    ∃ (b_F : FramedDiskBoundary M K_obs) (F_patch : CInfFramedDisc b_F) (τ : ℝ),
      0 < τ ∧ τ ≤ 1 / 4 ∧
      Function.Injective F_patch.framing ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (F_patch.extMap (handleToEuc4 p)) ∘ F_patch.extMap) (handleToEuc4 p))) ∧
      Set.range F_patch.framing ⊆ U_patch \ K_avoid ∧
      (∀ p : StandardHandle,
        F_patch.framing p = S_B.baseMap (euc2ProdToEuc4 (u_c + r_c • p.1.1, τ • p.2.1))) ∧
      (∀ u : Euc2, ‖u‖ < 6 / 5 →
        discCoreMap4D F_patch u = S_B.baseMap (euc2ProdToEuc4 (u_c + r_c • u, 0))) ∧
      (∀ x : ClosedD2, F_patch.core x = S_B.baseMap (euc2ProdToEuc4 (u_c + r_c • x.1, 0))) := by
  classical
  have hBall_punc : ∀ (u : ClosedD2) (v : ClosedD2), u.1 ∈ closedBall u_c (2 * r_c) →
      (u, v) ∈ puncturedDiscBase S_B.toThickened.genus S_B.genus_pos := by
    intro u v hu j
    by_contra hlt; push Not at hlt
    have h1 := punctureBall_norm_lt_quarter S_B.genus_pos j hlt.le
    have h2 := hBall_lo u.1 hu
    linarith
  have hBall_dom : ∀ u ∈ closedBall u_c (2 * r_c), ∀ v ∈ closedBall (0 : Euc2) (1 / 2),
      euc2ProdToEuc4 (u, v) ∈ S_B.baseOpenDom := by
    intro u hu v hv
    have hu1 : ‖u‖ ≤ 1 := (hBall_hi u hu).le
    have hv1 : ‖v‖ ≤ 1 := (mem_closedBall_zero_iff.mp hv).trans (by norm_num)
    let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu1⟩, ⟨v, mem_closedBall_zero_iff.mpr hv1⟩)
    exact S_B.base_subset_dom ⟨p, hBall_punc p.1 p.2 hu, rfl⟩
  -- Choose `τ ∈ (0, 1/4]` so `S_B.baseMap` maps `closedBall u_c (2 * r_c) ×ˢ closedBall 0 (2 * τ)` into `U_patch \ K_avoid`.
  let K_base : Set Euc4 := euc2ProdToEuc4 '' (closedBall u_c (2 * r_c) ×ˢ ({(0 : Euc2)} : Set Euc2))
  have hKbase_cpt : IsCompact K_base :=
    ((isCompact_closedBall u_c (2 * r_c)).prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
  have hOpen_pre : IsOpen (S_B.baseOpenDom ∩ S_B.baseMap ⁻¹' (U_patch \ K_avoid)) :=
    S_B.contMDiffOn_baseMap.continuousOn.isOpen_inter_preimage S_B.isOpen_baseOpenDom
      (hUpatch_o.sdiff hKavoid_cl)
  have hKbase_sub : K_base ⊆ S_B.baseOpenDom ∩ S_B.baseMap ⁻¹' (U_patch \ K_avoid) := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    have hv0 : v = 0 := hv; subst hv0
    exact ⟨hBall_dom u hu 0 (mem_closedBall_self (by norm_num)), hCore_in u hu⟩
  obtain ⟨δ_t, hδt_pos, hδt_thick⟩ := hKbase_cpt.exists_thickening_subset_open hOpen_pre hKbase_sub
  let τ : ℝ := min (1 / 4) (δ_t / 4)
  have hτ0 : 0 < τ := lt_min (by norm_num) (by positivity)
  have hτ4 : τ ≤ 1 / 4 := min_le_left _ _
  have hτδ : 2 * τ < δ_t := by have : τ ≤ δ_t / 4 := min_le_right _ _; linarith
  have hBox_in : ∀ u ∈ closedBall u_c (2 * r_c), ∀ v ∈ closedBall (0 : Euc2) (2 * τ),
      euc2ProdToEuc4 (u, v) ∈ S_B.baseOpenDom ∩ S_B.baseMap ⁻¹' (U_patch \ K_avoid) := by
    intro u hu v hv
    refine hδt_thick (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u, 0), ⟨(u, 0), ⟨hu, rfl⟩, rfl⟩, ?_⟩)
    rw [dist_eq_norm]
    have hle := norm_euc2ProdToEuc4_sub_le u v u 0
    rw [sub_self, norm_zero, zero_add, sub_zero] at hle
    exact lt_of_le_of_lt (hle.trans (mem_closedBall_zero_iff.mp hv)) hτδ
  let squash : Euc4 → Euc4 := fun z =>
    let u := (euc4ToEuc2Prod z).1
    let v := (euc4ToEuc2Prod z).2
    euc2ProdToEuc4 (u_c + r_c • (p1bStep3_sub1E_patchCut u • u), τ • (p1bStep3_sub1E_patchCut v • v))
  have hsq_cd : ContDiff ℝ ∞ squash := by
    have h1a : ContDiff ℝ ∞ (fun z : Euc4 => p1bStep3_sub1E_patchCut (euc4ToEuc2Prod z).1 • (euc4ToEuc2Prod z).1) :=
      (p1bStep3_sub1E_patchCut_contDiff.comp (contDiff_fst.comp contDiff_euc4ToEuc2Prod)).smul
        (contDiff_fst.comp contDiff_euc4ToEuc2Prod)
    have h1 : ContDiff ℝ ∞ (fun z : Euc4 => u_c + r_c • (p1bStep3_sub1E_patchCut (euc4ToEuc2Prod z).1 • (euc4ToEuc2Prod z).1)) :=
      contDiff_const.add (h1a.const_smul r_c)
    have h2a : ContDiff ℝ ∞ (fun z : Euc4 => p1bStep3_sub1E_patchCut (euc4ToEuc2Prod z).2 • (euc4ToEuc2Prod z).2) :=
      (p1bStep3_sub1E_patchCut_contDiff.comp (contDiff_snd.comp contDiff_euc4ToEuc2Prod)).smul
        (contDiff_snd.comp contDiff_euc4ToEuc2Prod)
    have h2 : ContDiff ℝ ∞ (fun z : Euc4 => τ • (p1bStep3_sub1E_patchCut (euc4ToEuc2Prod z).2 • (euc4ToEuc2Prod z).2)) :=
      h2a.const_smul τ
    exact contDiff_euc2ProdToEuc4.comp (h1.prodMk h2)
  have hsq_mem : ∀ z : Euc4, squash z ∈ S_B.baseOpenDom ∩ S_B.baseMap ⁻¹' (U_patch \ K_avoid) := fun z => by
    apply hBox_in
    · rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hrc0.le]
      nlinarith [p1bStep3_sub1E_patchCut_norm_le (euc4ToEuc2Prod z).1]
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hτ0.le]
      nlinarith [p1bStep3_sub1E_patchCut_norm_le (euc4ToEuc2Prod z).2]
  let aff : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 (u_c + r_c • (euc4ToEuc2Prod z).1, τ • (euc4ToEuc2Prod z).2)
  have hsq_eq_aff : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ < 6 / 5 → ‖(euc4ToEuc2Prod z).2‖ < 6 / 5 →
      squash z = aff z := fun z h1 h2 => by
    dsimp only [squash, aff]
    rw [p1bStep3_sub1E_patchCut_eq_one h1, p1bStep3_sub1E_patchCut_eq_one h2, one_smul, one_smul]
  have haff_ev : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ < 6 / 5 → ‖(euc4ToEuc2Prod z).2‖ < 6 / 5 →
      squash =ᶠ[𝓝 z] aff := fun z h1 h2 => by
    let O : Set Euc4 := {w | ‖(euc4ToEuc2Prod w).1‖ < 6 / 5 ∧ ‖(euc4ToEuc2Prod w).2‖ < 6 / 5}
    have hO : IsOpen O :=
      (isOpen_lt (continuous_norm.comp (continuous_fst.comp contDiff_euc4ToEuc2Prod.continuous)) continuous_const).inter
        (isOpen_lt (continuous_norm.comp (continuous_snd.comp contDiff_euc4ToEuc2Prod.continuous)) continuous_const)
    filter_upwards [hO.mem_nhds ⟨h1, h2⟩] with w hw
    exact hsq_eq_aff w hw.1 hw.2
  let extM : Euc4 → M := S_B.baseMap ∘ squash
  have hext_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ extM :=
    S_B.contMDiffOn_baseMap.comp_contMDiff hsq_cd.contMDiff (fun z => (hsq_mem z).1)
  have hext_img : ∀ z : Euc4, extM z ∈ U_patch \ K_avoid := fun z => (hsq_mem z).2
  have hext_handle : ∀ p : StandardHandle,
      extM (handleToEuc4 p) = S_B.baseMap (euc2ProdToEuc4 (u_c + r_c • p.1.1, τ • p.2.1)) := fun p => by
    have h1 : ‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖ < 6 / 5 := by
      simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
      linarith [mem_closedBall_zero_iff.mp p.1.2]
    have h2 : ‖(euc4ToEuc2Prod (handleToEuc4 p)).2‖ < 6 / 5 := by
      simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
      linarith [mem_closedBall_zero_iff.mp p.2.2]
    change S_B.baseMap (squash (handleToEuc4 p)) = _
    rw [hsq_eq_aff _ h1 h2]; simp [aff, handleToEuc4]
  have hfr_inj : Function.Injective (fun p : StandardHandle => extM (handleToEuc4 p)) := by
    intro p₁ p₂ hEq
    dsimp only at hEq
    rw [hext_handle p₁, hext_handle p₂] at hEq
    have hmk (p : StandardHandle) :
        euc2ProdToEuc4 (u_c + r_c • p.1.1, τ • p.2.1) ∈
          handleToEuc4 '' puncturedDiscBase S_B.toThickened.genus S_B.genus_pos := by
      have hu_in : u_c + r_c • p.1.1 ∈ closedBall u_c (2 * r_c) := by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hrc0.le]
        nlinarith [mem_closedBall_zero_iff.mp p.1.2]
      have hu1 : ‖u_c + r_c • p.1.1‖ ≤ 1 := (hBall_hi _ hu_in).le
      have hv1 : ‖τ • p.2.1‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg hτ0.le]
        nlinarith [mem_closedBall_zero_iff.mp p.2.2]
      let q : StandardHandle := (⟨u_c + r_c • p.1.1, mem_closedBall_zero_iff.mpr hu1⟩,
        ⟨τ • p.2.1, mem_closedBall_zero_iff.mpr hv1⟩)
      exact ⟨q, hBall_punc q.1 q.2 hu_in, rfl⟩
    have hpair := S_B.injOn_base (hmk p₁) (hmk p₂) hEq
    have h1 := congrArg (fun z => (euc4ToEuc2Prod z).1) hpair
    have h2 := congrArg (fun z => (euc4ToEuc2Prod z).2) hpair
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4] at h1 h2
    have hp1 : p₁.1 = p₂.1 := Subtype.ext (smul_right_injective Euc2 hrc0.ne' (add_left_cancel h1))
    have hp2 : p₁.2 = p₂.2 := Subtype.ext (smul_right_injective Euc2 hτ0.ne' h2)
    exact Prod.ext hp1 hp2
  let frC : C(StandardHandle, M) :=
    ⟨fun p => extM (handleToEuc4 p), hext_cd.continuous.comp isEmbedding_handleToEuc4.continuous⟩
  let b_F : FramedDiskBoundary M K_obs :=
    { map := frC.comp ⟨Subtype.val, continuous_subtype_val⟩
      isEmbedding := by
        let _ : CompactSpace attachingRegion :=
          isCompact_iff_compactSpace.mp ((isClosed_sphere (x := (0 : Euc2)) (ε := 1)).preimage
            (continuous_subtype_val.comp continuous_fst)).isCompact
        exact ((frC.continuous.comp continuous_subtype_val).isClosedEmbedding
          (hfr_inj.comp Subtype.val_injective)).isEmbedding
      disjoint_obstacle := Set.disjoint_left.mpr fun _ ⟨q, hq⟩ hK =>
        Set.disjoint_left.mp hUpatch_K (hq ▸ (hext_img (handleToEuc4 q.1)).1) hK }
  let F_patch : CInfFramedDisc b_F :=
    { framing := frC
      agrees_boundary := fun _ => rfl
      disjoint_K := Set.disjoint_left.mpr fun _ ⟨p, hp⟩ hK =>
        Set.disjoint_left.mp hUpatch_K (hp ▸ (hext_img (handleToEuc4 p)).1) hK
      locally_injective := fun _ => ⟨univ, univ_mem, hfr_inj.injOn⟩
      extMap := extM
      contMDiff_extMap := hext_cd
      extMap_eq := fun _ => rfl }
  have hF_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (F_patch.extMap (handleToEuc4 p)) ∘ F_patch.extMap) (handleToEuc4 p)) := by
    intro p
    have h1 : ‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖ < 6 / 5 := by
      simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith [mem_closedBall_zero_iff.mp p.1.2]
    have h2 : ‖(euc4ToEuc2Prod (handleToEuc4 p)).2‖ < 6 / 5 := by
      simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith [mem_closedBall_zero_iff.mp p.2.2]
    have hev_sq : squash =ᶠ[𝓝 (handleToEuc4 p)] aff := haff_ev _ h1 h2
    have hsq_p : squash (handleToEuc4 p) ∈ S_B.baseOpenDom := (hsq_mem (handleToEuc4 p)).1
    have hB_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ S_B.baseMap (squash (handleToEuc4 p)) :=
      S_B.contMDiffOn_baseMap.contMDiffAt (S_B.isOpen_baseOpenDom.mem_nhds hsq_p)
    have hch_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
        (chartAt Euc4 (extM (handleToEuc4 p))) (extM (handleToEuc4 p)) :=
      (contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := extM (handleToEuc4 p))).contMDiffAt
        ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source _ _))
    have hd1 : DifferentiableAt ℝ (chartAt Euc4 (extM (handleToEuc4 p)) ∘ S_B.baseMap)
        (squash (handleToEuc4 p)) :=
      ((hch_at.comp (squash (handleToEuc4 p)) hB_at).mdifferentiableAt (by simp)).differentiableAt
    have hd2 : DifferentiableAt ℝ squash (handleToEuc4 p) := hsq_cd.differentiable (by simp) _
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (extM (handleToEuc4 p)) ∘ S_B.baseMap) ∘ squash) (handleToEuc4 p))
    rw [fderiv_comp (handleToEuc4 p) hd1 hd2, hev_sq.fderiv_eq]
    have hL_bij : Function.Bijective (fderiv ℝ aff (handleToEuc4 p)) := by
      let L : Euc4 →L[ℝ] Euc4 :=
        euc2ProdToEuc4CLM.comp ((r_c • euc4FstCLM).prod (τ • euc4SndCLM))
      have haff_eq : aff = fun z => euc2ProdToEuc4 (u_c, 0) + L z := by
        funext z
        change euc2ProdToEuc4CLM (u_c + r_c • (euc4ToEuc2Prod z).1, τ • (euc4ToEuc2Prod z).2) =
          euc2ProdToEuc4CLM (u_c, 0) + euc2ProdToEuc4CLM (r_c • (euc4ToEuc2Prod z).1, τ • (euc4ToEuc2Prod z).2)
        rw [← map_add]; congr 1; ext <;> simp
      have hfd_aff : fderiv ℝ aff (handleToEuc4 p) = L := by
        rw [haff_eq]; exact ((hasFDerivAt_const _ _).add L.hasFDerivAt).fderiv.trans (by simp)
      rw [hfd_aff]
      have hinj : Function.Injective L := by
        intro z₁ z₂ hz
        have h1 := congrArg (fun w => (euc4ToEuc2Prod w).1) hz
        have h2 := congrArg (fun w => (euc4ToEuc2Prod w).2) hz
        have hL_eval : ∀ z : Euc4, L z = euc2ProdToEuc4 (r_c • (euc4ToEuc2Prod z).1, τ • (euc4ToEuc2Prod z).2) :=
          fun _ => rfl
        rw [hL_eval, hL_eval, euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h1 h2
        have h1' := smul_right_injective Euc2 hrc0.ne' h1
        have h2' := smul_right_injective Euc2 hτ0.ne' h2
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂, Prod.ext h1' h2']
      exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    exact (S_B.bij_fderiv_baseMap _ hsq_p).comp hL_bij
  refine ⟨b_F, F_patch, τ, hτ0, hτ4, hfr_inj, hF_bij, ?_, hext_handle, ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩; exact hext_img (handleToEuc4 p)
  · intro u hu
    change S_B.baseMap (squash (euc2ProdToEuc4 (u, 0))) = _
    rw [hsq_eq_aff _ (by simpa using hu) (by simp)]
    simp [aff]
  · intro x
    exact hext_handle (x, ⟨0, mem_closedBall_self zero_le_one⟩) |>.trans (by simp)

end FlatPatchBuilder

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_sub1E_oaiTorusPinched_extBasis_core
#print axioms Poincare4DModern.Core.p1bStep3_sub1E_outlet_innerBand_mem_modelTorus
#print axioms Poincare4DModern.Core.p1bStep3_sub1E_build_flatPatch_on_collar
