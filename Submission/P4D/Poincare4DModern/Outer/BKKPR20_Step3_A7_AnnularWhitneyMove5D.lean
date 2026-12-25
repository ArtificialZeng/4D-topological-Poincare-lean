import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_A7_WhitneyDiscInCompl5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_A7_Prelims5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_A7_FingerIsotopyBase5D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3SpherePatch4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3StripOrientation4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3MixedStripCollars4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3WhitneyMove4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# W2-A7 Module 3b: Annular Sphere Whitney Collars & Framed Dual Whitney Moves

Provides the annular-sphere (`AnnularCInfFramedSphere M ∅`) counterparts of:
1. Stereographic framing regularity (`annular_sphere_stereo_framing_regular_A7`) and
   constant orientation-sign transport (`annular_sphere_plus_constant_sign_A7`);
2. Controlled embedded Whitney circle collar construction (`exists_annular_whitney_collar_on_strips_A7`)
   with exact bottom-sheet exclusion (`hSbot_col`, `hΦ_int_disj`, `hΦ_top_disj`);
3. Annular patch replacement (`replaceAnnularSphereByMovedPatch4D_A7`) using direct radial
   normalization on `annularSphereDomain`;
4. Single-disc (`exists_dual_whitney_move_patch_A7`) and finite-family sequential
   (`exists_dual_whitney_move_finite_patches_A7`) framed immersed Whitney moves for geometric duals,
   calling `whitneyMove_framed_sheared_patch` directly with fixed `W.r_top` (zero gap on `S_bot`).
-/

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff InnerProductSpace BigOperators
open Set Metric Filter Topology Function
open Poincare4DModern.Core Poincare4DModern.DiffTop

namespace Poincare4DModern.Outer

/-! ## Part 1 — Annular Sphere Local Injectivity, Stereographic Regularity & Orientation Sign -/

section AnnularSphereRegularity

private def euc4ProdCLE_A7 : Euc4 ≃L[ℝ] (Euc 2 × Euc 2) :=
  ({ toFun := euc4ToEuc2Prod
     invFun := euc2ProdToEuc4
     left_inv := euc2ProdToEuc4_euc4ToEuc2Prod
     right_inv := euc4ToEuc2Prod_euc2ProdToEuc4
     map_add' := fun _ _ =>
       Prod.ext (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
     map_smul' := fun _ _ =>
       Prod.ext (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl) } :
    Euc4 ≃ₗ[ℝ] (Euc 2 × Euc 2)).toContinuousLinearEquiv

private lemma contDiff_sphereLocalParam4D_A7 (x : SphereS2) :
    ContDiff ℝ ∞ (sphereLocalParam4D x) := by
  unfold sphereLocalParam4D
  split_ifs
  · exact contDiff_sphereS2HemispherePlus
  · unfold sphereS2HemisphereMinusOriented
    refine contDiff_sphereS2HemisphereMinus.comp ((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_))
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.neg

private lemma radNorm_mem_sphere_m3b {x : Euc 3} (hx : x ≠ 0) : ‖x‖⁻¹ • x ∈ SphereS2 := by
  rw [SphereS2, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos (norm_pos_iff.mpr hx), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

private lemma radNorm_eq_self_of_sphere_m3b (x : SphereS2) : ‖x.1‖⁻¹ • x.1 = x.1 := by
  rw [mem_sphere_zero_iff_norm.mp x.2, inv_one, one_smul]

private lemma contDiffOn_radNorm_euc3_A7 :
    ContDiffOn ℝ ∞ (fun x : Euc 3 => ‖x‖⁻¹ • x) {x : Euc 3 | x ≠ 0} := by
  intro x hx
  have hnorm : ContDiffAt ℝ ∞ (fun q : Euc 3 => ‖q‖) x := contDiffAt_norm ℝ hx
  have hinv : ContDiffAt ℝ ∞ (fun q : Euc 3 => ‖q‖⁻¹) x :=
    (contDiffAt_inv (𝕜 := ℝ) (norm_ne_zero_iff.mpr hx)).comp x hnorm
  exact (hinv.smul contDiffAt_id).contDiffWithinAt

private lemma sphere_local_chart_nhd_A7 (y₀ : SphereS2) :
    let hemi : Euc 2 → Euc 3 := if 0 ≤ y₀.1 2 then sphereS2HemispherePlus else sphereS2HemisphereMinusOriented
    let invH : SphereS2 → Euc 2 := if 0 ≤ y₀.1 2 then sphereUPlus else sphereUMinus
    let good : Set SphereS2 := if 0 ≤ y₀.1 2 then {y | -(1 / 2 : ℝ) < y.1 2} else {y | y.1 2 < 1 / 2}
    IsOpen good ∧ y₀ ∈ good ∧ ContinuousOn invH good ∧ (∀ y ∈ good, hemi (invH y) = y.1) := by
  intro hemi invH good
  by_cases hz : 0 ≤ y₀.1 2
  · have hgood_open : IsOpen {y : SphereS2 | -(1 / 2 : ℝ) < y.1 2} :=
      isOpen_lt continuous_const ((continuous_apply 2).comp
        ((EuclideanSpace.equiv (Fin 3) ℝ).continuous.comp continuous_subtype_val))
    have hinv_cont : ContinuousOn sphereUPlus {y : SphereS2 | -(1 / 2 : ℝ) < y.1 2} := by
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp_continuousOn (continuousOn_pi.mpr fun i => ?_)
      have hden : ContinuousOn (fun y : SphereS2 => 1 + y.1 2) {y : SphereS2 | -(1 / 2 : ℝ) < y.1 2} :=
        continuousOn_const.add (((continuous_apply 2).comp
          ((EuclideanSpace.equiv (Fin 3) ℝ).continuous.comp continuous_subtype_val))).continuousOn
      have hne : ∀ y : SphereS2, -(1 / 2 : ℝ) < y.1 2 → (1 + y.1 2 : ℝ) ≠ 0 := fun y hy => by linarith
      fin_cases i
      · exact ((((continuous_apply 0).comp ((EuclideanSpace.equiv (Fin 3) ℝ).continuous.comp
          continuous_subtype_val))).continuousOn).div hden hne
      · exact ((((continuous_apply 1).comp ((EuclideanSpace.equiv (Fin 3) ℝ).continuous.comp
          continuous_subtype_val))).continuousOn).div hden hne
    refine ⟨by simpa [good, hz] using hgood_open,
      by dsimp only [good]; rw [ite_eq_left hz]; change -(1 / 2 : ℝ) < y₀.1 2; linarith,
      by simpa [invH, good, hz] using hinv_cont,
      fun y hy => by
        simp only [hemi, invH, good, hz, ↓reduceIte] at hy ⊢
        exact sphereS2HemispherePlus_uPlus (y := y) (by linarith [show -(1 / 2 : ℝ) < y.1 2 from hy])⟩
  · have hgood_open : IsOpen {y : SphereS2 | y.1 2 < 1 / 2} :=
      isOpen_lt ((continuous_apply 2).comp
        ((EuclideanSpace.equiv (Fin 3) ℝ).continuous.comp continuous_subtype_val)) continuous_const
    have hinv_cont : ContinuousOn sphereUMinus {y : SphereS2 | y.1 2 < 1 / 2} := by
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp_continuousOn (continuousOn_pi.mpr fun i => ?_)
      have hden : ContinuousOn (fun y : SphereS2 => 1 - y.1 2) {y : SphereS2 | y.1 2 < 1 / 2} :=
        continuousOn_const.sub (((continuous_apply 2).comp
          ((EuclideanSpace.equiv (Fin 3) ℝ).continuous.comp continuous_subtype_val))).continuousOn
      have hne : ∀ y : SphereS2, y.1 2 < 1 / 2 → (1 - y.1 2 : ℝ) ≠ 0 := fun y hy => by linarith
      fin_cases i
      · exact ((((continuous_apply 0).comp ((EuclideanSpace.equiv (Fin 3) ℝ).continuous.comp
          continuous_subtype_val))).continuousOn).div hden hne
      · exact (((((continuous_apply 1).comp ((EuclideanSpace.equiv (Fin 3) ℝ).continuous.comp
          continuous_subtype_val))).continuousOn).div hden hne).neg
    refine ⟨by simpa [good, hz] using hgood_open,
      by dsimp only [good]; rw [ite_eq_right hz]; change y₀.1 2 < 1 / 2; linarith [not_le.mp hz],
      by simpa [invH, good, hz] using hinv_cont,
      fun y hy => by
        simp only [hemi, invH, good, hz, ↓reduceIte] at hy ⊢
        exact sphereS2HemisphereMinusOriented_uMinus (y := y) (by linarith [show y.1 2 < 1 / 2 from hy])⟩

private def sphereEqTransition_A7 (u : Euc 2) : Euc 2 :=
  WithLp.toLp 2 ![u 0 / ‖u‖ ^ 2, -(u 1 / ‖u‖ ^ 2)]

private lemma sphereEqTransition_coord_A7 {y : SphereS2} (hy0 : y.1 2 < 1) (hy1 : -1 < y.1 2) :
    sphereEqTransition_A7 (sphereUPlus y) = sphereUMinus y := by
  have hnorm1 : y.1 0 ^ 2 + y.1 1 ^ 2 + y.1 2 ^ 2 = 1 := by
    have h := mem_sphere_zero_iff_norm.mp y.2
    have hsq : ‖(y : Euc 3)‖ ^ 2 = 1 := by rw [h, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hsq
    simpa [Real.norm_eq_abs, sq_abs] using hsq
  have hp : 0 < 1 + y.1 2 := by linarith
  have hm : 0 < 1 - y.1 2 := by linarith
  have hnsq : ‖sphereUPlus y‖ ^ 2 = (1 - y.1 2) / (1 + y.1 2) := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [sphereUPlus, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hp.ne']
    nlinarith [hnorm1]
  ext i; fin_cases i
  · change (y.1 0 / (1 + y.1 2)) / ‖sphereUPlus y‖ ^ 2 = y.1 0 / (1 - y.1 2)
    rw [hnsq]; field_simp [hp.ne', hm.ne']
  · change -((y.1 1 / (1 + y.1 2)) / ‖sphereUPlus y‖ ^ 2) = -(y.1 1 / (1 - y.1 2))
    rw [hnsq]; field_simp [hp.ne', hm.ne']

private lemma det_fderiv_sphereEqTransition_pos_A7 {u : Euc 2} (hu : u ≠ 0) :
    0 < LinearMap.det (fderiv ℝ sphereEqTransition_A7 u).toLinearMap := by
  have hr2 : 0 < u 0 ^ 2 + u 1 ^ 2 := by
    have hsq : u 0 ^ 2 + u 1 ^ 2 = ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    rw [hsq]; exact sq_pos_of_pos (norm_pos_iff.mpr hu)
  set r2 : ℝ := u 0 ^ 2 + u 1 ^ 2
  have hfun : sphereEqTransition_A7 = fun x : Euc 2 =>
      WithLp.toLp 2 ![x 0 / (x 0 ^ 2 + x 1 ^ 2), -(x 1 / (x 0 ^ 2 + x 1 ^ 2))] := by
    funext x; ext k; fin_cases k <;>
      simp [sphereEqTransition_A7, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  let p0 : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1 : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hp0_fd : HasFDerivAt (fun x : Euc 2 => x 0) p0 u := p0.hasFDerivAt
  have hp1_fd : HasFDerivAt (fun x : Euc 2 => x 1) p1 u := p1.hasFDerivAt
  have hd_r2 : HasFDerivAt (fun x : Euc 2 => x 0 ^ 2 + x 1 ^ 2)
      ((2 * u 0) • p0 + (2 * u 1) • p1) u := by
    have h0 : HasFDerivAt (fun x : Euc 2 => x 0 ^ 2) ((2 * u 0) • p0) u := by
      convert hp0_fd.mul hp0_fd using 1
      · funext x; exact sq (x 0)
      · ext v; simp; ring
    have h1 : HasFDerivAt (fun x : Euc 2 => x 1 ^ 2) ((2 * u 1) • p1) u := by
      convert hp1_fd.mul hp1_fd using 1
      · funext x; exact sq (x 1)
      · ext v; simp; ring
    exact h0.add h1
  have hd_inv : HasFDerivAt (fun x : Euc 2 => (x 0 ^ 2 + x 1 ^ 2)⁻¹)
      ((-1 / r2 ^ 2) • ((2 * u 0) • p0 + (2 * u 1) • p1)) u := by
    have h := (hasFDerivAt_inv hr2.ne').comp u hd_r2
    have hL : (ContinuousLinearMap.toSpanSingleton ℝ (-(r2 ^ 2)⁻¹)).comp
        ((2 * u 0) • p0 + (2 * u 1) • p1) =
        (-1 / r2 ^ 2) • ((2 * u 0) • p0 + (2 * u 1) • p1) := by
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
        smul_apply, add_apply, smul_eq_mul]
      ring
    simpa [Function.comp_def, hL] using h
  have hd_c0 : HasFDerivAt (fun x : Euc 2 => x 0 / (x 0 ^ 2 + x 1 ^ 2))
      (((u 1 ^ 2 - u 0 ^ 2) / r2 ^ 2) • p0 + (-(2 * u 0 * u 1) / r2 ^ 2) • p1) u := by
    convert hp0_fd.mul hd_inv using 1
    · funext x; exact div_eq_mul_inv _ _
    · ext v
      simp only [add_apply, smul_apply, smul_eq_mul]
      change ((u 1 ^ 2 - u 0 ^ 2) / r2 ^ 2) * v 0 + (-(2 * u 0 * u 1) / r2 ^ 2) * v 1 =
        u 0 * (-1 / r2 ^ 2 * (2 * u 0 * v 0 + 2 * u 1 * v 1)) + r2⁻¹ * v 0
      dsimp only [r2]; field_simp [hr2.ne']; ring
  have hd_c1 : HasFDerivAt (fun x : Euc 2 => -(x 1 / (x 0 ^ 2 + x 1 ^ 2)))
      (((2 * u 0 * u 1) / r2 ^ 2) • p0 + ((u 1 ^ 2 - u 0 ^ 2) / r2 ^ 2) • p1) u := by
    convert (hp1_fd.mul hd_inv).neg using 1
    · funext x; exact congrArg Neg.neg (div_eq_mul_inv _ _)
    · ext v
      simp only [neg_apply, add_apply, smul_apply, smul_eq_mul]
      change (2 * u 0 * u 1 / r2 ^ 2) * v 0 + ((u 1 ^ 2 - u 0 ^ 2) / r2 ^ 2) * v 1 =
        -(u 1 * (-1 / r2 ^ 2 * (2 * u 0 * v 0 + 2 * u 1 * v 1)) + r2⁻¹ * v 1)
      dsimp only [r2]; field_simp [hr2.ne']; ring
  let a : ℝ := (u 1 ^ 2 - u 0 ^ 2) / r2 ^ 2
  let b : ℝ := (2 * u 0 * u 1) / r2 ^ 2
  let L0 : Euc 2 →L[ℝ] ℝ := a • p0 + (-b) • p1
  let L1 : Euc 2 →L[ℝ] ℝ := b • p0 + a • p1
  let J : Euc 2 →L[ℝ] Euc 2 :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin 2 => Fin.cases L0 (fun _ => L1) i)
  have hd_T : HasFDerivAt sphereEqTransition_A7 J u := by
    rw [hfun]
    have hpi : HasFDerivAt (fun x : Euc 2 => fun i : Fin 2 =>
        ![x 0 / (x 0 ^ 2 + x 1 ^ 2), -(x 1 / (x 0 ^ 2 + x 1 ^ 2))] i)
        (ContinuousLinearMap.pi fun i : Fin 2 => Fin.cases L0 (fun _ => L1) i) u := by
      refine hasFDerivAt_pi.mpr fun i => ?_
      fin_cases i
      · change HasFDerivAt (fun x : Euc 2 => x 0 / (x 0 ^ 2 + x 1 ^ 2)) L0 u
        have hEqL : L0 = ((u 1 ^ 2 - u 0 ^ 2) / r2 ^ 2) • p0 + (-(2 * u 0 * u 1) / r2 ^ 2) • p1 := by
          ext v; simp [L0, a, b, neg_div]
        rwa [hEqL]
      · exact hd_c1
    exact ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt).comp u hpi
  rw [hd_T.fderiv]
  let bas := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix bas J.toLinearMap, Matrix.det_fin_two]
  have hJ : ∀ v : Euc 2, J v 0 = a * v 0 + (-b) * v 1 ∧ J v 1 = b * v 0 + a * v 1 := fun v => by
    constructor
    · change L0 v = _; simp [L0, p0, p1]
    · change L1 v = _; simp [L1, p0, p1]
  have h00 : LinearMap.toMatrix bas bas J.toLinearMap 0 0 = a := by
    rw [LinearMap.toMatrix_apply]; change J (EuclideanSpace.basisFun (Fin 2) ℝ 0) 0 = a; rw [(hJ _).1]; simp
  have h01 : LinearMap.toMatrix bas bas J.toLinearMap 0 1 = -b := by
    rw [LinearMap.toMatrix_apply]; change J (EuclideanSpace.basisFun (Fin 2) ℝ 1) 0 = -b; rw [(hJ _).1]; simp
  have h10 : LinearMap.toMatrix bas bas J.toLinearMap 1 0 = b := by
    rw [LinearMap.toMatrix_apply]; change J (EuclideanSpace.basisFun (Fin 2) ℝ 0) 1 = b; rw [(hJ _).2]; simp
  have h11 : LinearMap.toMatrix bas bas J.toLinearMap 1 1 = a := by
    rw [LinearMap.toMatrix_apply]; change J (EuclideanSpace.basisFun (Fin 2) ℝ 1) 1 = a; rw [(hJ _).2]; simp
  rw [h00, h01, h10, h11]
  have hsum : a * a - (-b) * b = 1 / r2 ^ 2 := by
    have hnum : (u 1 ^ 2 - u 0 ^ 2) ^ 2 + (2 * u 0 * u 1) ^ 2 = r2 ^ 2 := by dsimp only [r2]; ring
    dsimp only [a, b]; field_simp [hr2.ne']; linarith [hnum]
  rw [hsum]; positivity

/-- Local injectivity on `SphereS2 × ClosedD2` follows from `ContMDiffOn ∞` on
`annularSphereDomain` plus bijective local framing derivative at every `(x, v)`. -/
lemma locally_injective_of_bij_fderiv_annularSphere_A7
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {ext : Euc 3 × Euc 2 → M}
    (hext_sm : ContMDiffOn (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞ ext annularSphereDomain)
    (hbij : ∀ (x : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (ext (x.1, v.1)) ∘
        fun z : Euc4 => ext (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)))) :
    ∀ p : SphereS2 × ClosedD2, ∃ U ∈ 𝓝 p,
      Set.InjOn (fun q : SphereS2 × ClosedD2 => ext (q.1.1, q.2.1)) U := by
  rintro ⟨x, v⟩
  let L : Euc4 → M := fun z => ext (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  have hL_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ L :=
    hext_sm.comp_contMDiff
      (((contDiff_sphereLocalParam4D_A7 x).comp euc4ProdCLE_A7.contDiff.fst).prodMk
        euc4ProdCLE_A7.contDiff.snd).contMDiff
      (fun z => ⟨sphereLocalParam4D_ne_zero x _, trivial⟩)
  let z₀ : Euc4 := euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)
  have hLz₀ : L z₀ = ext (x.1, v.1) := by
    dsimp only [L, z₀]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, sphereLocalParam4D_apply_coord x]
  let c := chartAt Euc4 (ext (x.1, v.1))
  have hc_max : c ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M := IsManifold.chart_mem_maximalAtlas _
  have hcL_cd : ContDiffAt ℝ ∞ (c ∘ L) z₀ := contMDiffAt_iff_contDiffAt.mp <|
    ((contMDiffOn_of_mem_maximalAtlas hc_max).contMDiffAt
      (c.open_source.mem_nhds (hLz₀.symm ▸ mem_chart_source Euc4 _))).comp z₀ hL_sm.contMDiffAt
  let D : Euc4 ≃L[ℝ] Euc4 :=
    (LinearEquiv.ofBijective (fderiv ℝ (c ∘ L) z₀).toLinearMap (hbij x v)).toContinuousLinearEquiv
  have hfd : HasFDerivAt (c ∘ L) (D : Euc4 →L[ℝ] Euc4) z₀ := by
    have hD : (D : Euc4 →L[ℝ] Euc4) = fderiv ℝ (c ∘ L) z₀ := ContinuousLinearMap.ext fun _ => rfl
    rw [hD]; exact (hcL_cd.differentiableAt (by simp)).hasFDerivAt
  let ph := hcL_cd.toOpenPartialHomeomorph (c ∘ L) hfd (by simp)
  have hz₀_src : z₀ ∈ ph.source := hcL_cd.mem_toOpenPartialHomeomorph_source hfd (by simp)
  have hL_inj : Set.InjOn L ph.source := fun a ha b hb hEq => by
    have hcoe : ∀ z, ph z = c (L z) := fun z => congrFun (hcL_cd.toOpenPartialHomeomorph_coe hfd (by simp)) z
    exact ph.injOn ha hb (by rw [hcoe, hcoe, hEq])
  obtain ⟨hgood_open, hx_good, hinv_cont, hhemi_inv⟩ := sphere_local_chart_nhd_A7 x
  let invH : SphereS2 → Euc 2 := if 0 ≤ x.1 2 then sphereUPlus else sphereUMinus
  let good : Set SphereS2 := if 0 ≤ x.1 2 then {w | -(1 / 2 : ℝ) < w.1 2} else {w | w.1 2 < 1 / 2}
  let toZ : SphereS2 × ClosedD2 → Euc4 := fun q => euc2ProdToEuc4 (invH q.1, q.2.1)
  have htoZ_cont : ContinuousOn toZ (good ×ˢ Set.univ) :=
    euc4ProdCLE_A7.symm.continuous.comp_continuousOn
      ((hinv_cont.comp continuousOn_fst (fun _ h => (by exact h.1))).prodMk (continuous_subtype_val.comp continuous_snd).continuousOn)
  have htoZ_p : toZ (x, v) = z₀ := by
    dsimp only [toZ, z₀, invH, sphereLocalCoord4D]
    split_ifs <;> rfl
  let U : Set (SphereS2 × ClosedD2) := (good ×ˢ Set.univ) ∩ toZ ⁻¹' ph.source
  have hU_open : IsOpen U := htoZ_cont.isOpen_inter_preimage (hgood_open.prod isOpen_univ) ph.open_source
  have hp_U : (x, v) ∈ U := ⟨⟨hx_good, trivial⟩, by rw [Set.mem_preimage, htoZ_p]; exact hz₀_src⟩
  refine ⟨U, hU_open.mem_nhds hp_U, fun q₁ hq₁ q₂ hq₂ hEq => ?_⟩
  have hL1 : L (toZ q₁) = ext (q₁.1.1, q₁.2.1) := by
    dsimp only [L, toZ]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have h1 : sphereLocalParam4D x (invH q₁.1) = q₁.1.1 := by
      dsimp only [sphereLocalParam4D, invH]; split_ifs with h <;> simpa [h] using hhemi_inv q₁.1 hq₁.1.1
    rw [h1]
  have hL2 : L (toZ q₂) = ext (q₂.1.1, q₂.2.1) := by
    dsimp only [L, toZ]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have h2 : sphereLocalParam4D x (invH q₂.1) = q₂.1.1 := by
      dsimp only [sphereLocalParam4D, invH]; split_ifs with h <;> simpa [h] using hhemi_inv q₂.1 hq₂.1.1
    rw [h2]
  have htoZ_eq : toZ q₁ = toZ q₂ := hL_inj hq₁.2 hq₂.2 (hL1.trans (hEq.trans hL2.symm))
  have hprod_eq := congrArg euc4ToEuc2Prod htoZ_eq
  dsimp only [toZ] at hprod_eq
  rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at hprod_eq
  have hinv_eq : invH q₁.1 = invH q₂.1 := congrArg Prod.fst hprod_eq
  have hv_eq : q₁.2.1 = q₂.2.1 := congrArg Prod.snd hprod_eq
  have hx_eq : q₁.1.1 = q₂.1.1 := by
    have h1 : sphereLocalParam4D x (invH q₁.1) = q₁.1.1 := by
      dsimp only [sphereLocalParam4D, invH]; split_ifs with h <;> simpa [h] using hhemi_inv q₁.1 hq₁.1.1
    have h2 : sphereLocalParam4D x (invH q₂.1) = q₂.1.1 := by
      dsimp only [sphereLocalParam4D, invH]; split_ifs with h <;> simpa [h] using hhemi_inv q₂.1 hq₂.1.1
    rw [← h1, ← h2, hinv_eq]
  exact Prod.ext (Subtype.ext hx_eq) (Subtype.ext hv_eq)

/-- Full reflected stereographic parametrization regularity for an `AnnularCInfFramedSphere`. -/
theorem annular_sphere_stereo_framing_regular_A7
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (g : AnnularCInfFramedSphere M ∅)
    (hg_bij : ∀ (y : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (g.framing (y, v)) ∘ annularSphereLocalFramedMap4D g y)
        (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1))))
    (u₀ : SphereS2) (flip_b : Bool)
    (φ : Euc 2 → Euc 2) (hφ : ContDiff ℝ ∞ φ)
    (hbφ : ∀ q, Function.Bijective (fderiv ℝ φ q)) :
    let ψ_g : Euc4 → M := fun z =>
      g.extMap (sphereReflectTo u₀ (sphereS2HemispherePlus (flipEuc2 flip_b (φ (euc4ToEuc2Prod z).1))),
        (euc4ToEuc2Prod z).2)
    ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ψ_g ∧
      ∀ (q w : Euc 2), ‖w‖ ≤ 1 →
        Function.Bijective (fderiv ℝ (chartAt Euc4 (ψ_g (euc2ProdToEuc4 (q, w))) ∘ ψ_g)
          (euc2ProdToEuc4 (q, w))) := by
  intro ψ_g
  let ψ_raw : Euc4 → M := fun z =>
    g.extMap (sphereReflectTo u₀ (sphereS2HemispherePlus (flipEuc2 flip_b (euc4ToEuc2Prod z).1)),
      (euc4ToEuc2Prod z).2)
  have hψraw_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ψ_raw :=
    g.contMDiffOn_extMap.comp_contMDiff
      ((((contDiff_sphereReflectTo u₀).comp
        (contDiff_sphereS2HemispherePlus.comp (flipEuc2_contDiff flip_b))).comp
          (contDiff_fst.comp euc4ProdCLE_A7.contDiff)).prodMk
        (contDiff_snd.comp euc4ProdCLE_A7.contDiff)).contMDiff
      (fun z => mem_annularSphereDomain_of_sphere
        ⟨_, sphereReflectTo_mem_sphere u₀ (sphereS2HemispherePlus_mem_sphere _)⟩ _)
  have hψraw_bij : ∀ (q w : Euc 2), ‖w‖ ≤ 1 →
      Function.Bijective (fderiv ℝ (chartAt Euc4 (ψ_raw (euc2ProdToEuc4 (q, w))) ∘ ψ_raw)
        (euc2ProdToEuc4 (q, w))) := by
    intro q w hw
    obtain ⟨hh_q, hh_cd, hh_bij, hh_ev⟩ := sphereHemispherePlus_bijective_coord u₀ flip_b q
    let ψ_s : Euc 2 → Euc 3 := fun u => sphereReflectTo u₀ (sphereS2HemispherePlus (flipEuc2 flip_b u))
    let y : SphereS2 := ⟨ψ_s q, sphereReflectTo_mem_sphere u₀ (sphereS2HemispherePlus_mem_sphere _)⟩
    let v : ClosedD2 := ⟨w, mem_closedBall_zero_iff.mpr hw⟩
    let h : Euc 2 → Euc 2 := fun u =>
      if 0 ≤ y.1 2 then WithLp.toLp 2 ![ψ_s u 0 / (1 + ψ_s u 2), ψ_s u 1 / (1 + ψ_s u 2)]
      else WithLp.toLp 2 ![ψ_s u 0 / (1 - ψ_s u 2), -(ψ_s u 1 / (1 - ψ_s u 2))]
    let T : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (h (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
    set z0 : Euc4 := euc2ProdToEuc4 (q, w)
    have hval : ψ_raw z0 = g.framing (y, v) := by
      dsimp only [ψ_raw, z0]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact g.extMap_eq y v
    have hTz0 : T z0 = euc2ProdToEuc4 (sphereLocalCoord4D y, v.1) := by
      dsimp only [T, z0]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact congrArg euc2ProdToEuc4 (Prod.ext hh_q rfl)
    have hfst_z0 : (euc4ToEuc2Prod z0).1 = q := by dsimp only [z0]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hev : ψ_raw =ᶠ[𝓝 z0] (annularSphereLocalFramedMap4D g y) ∘ T := by
      have hcont : ContinuousAt (fun z : Euc4 => (euc4ToEuc2Prod z).1) z0 :=
        (continuous_fst.comp continuous_euc4ToEuc2Prod).continuousAt
      have hh_ev' : ∀ᶠ u in 𝓝 q, sphereLocalParam4D y (h u) = ψ_s u := hh_ev
      filter_upwards [hcont.eventually (hfst_z0 ▸ hh_ev')] with z hz
      dsimp only [ψ_raw, Function.comp_apply, annularSphereLocalFramedMap4D, annularLocalFramedMap4D, T]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      exact congrArg (fun p => g.extMap (p, (euc4ToEuc2Prod z).2)) hz.symm
    have hT_hfd : HasFDerivAt T
        ((euc4ProdCLE_A7.symm : (Euc 2 × Euc 2) →L[ℝ] Euc4).comp
          (((fderiv ℝ h q).prodMap (ContinuousLinearMap.id ℝ (Euc 2))).comp
            (euc4ProdCLE_A7 : Euc4 →L[ℝ] (Euc 2 × Euc 2)))) z0 := by
      let Fh : Euc 2 × Euc 2 → Euc 2 × Euc 2 := fun p => (h p.1, p.2)
      have hd1 : HasFDerivAt (h ∘ Prod.fst)
          ((fderiv ℝ h q).comp (ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2))) (q, w) :=
        (hh_cd.differentiableAt (by simp)).hasFDerivAt.comp (q, w) hasFDerivAt_fst
      have hFh : HasFDerivAt Fh ((fderiv ℝ h q).prodMap (ContinuousLinearMap.id ℝ (Euc 2))) (q, w) :=
        hd1.prodMk hasFDerivAt_snd
      have h0 : euc4ProdCLE_A7 z0 = (q, w) := euc4ToEuc2Prod_euc2ProdToEuc4 _
      exact euc4ProdCLE_A7.symm.hasFDerivAt.comp z0 ((h0 ▸ hFh).comp z0 euc4ProdCLE_A7.hasFDerivAt)
    have hT_bij : Function.Bijective (fderiv ℝ T z0) := by
      rw [hT_hfd.fderiv]
      exact euc4ProdCLE_A7.symm.bijective.comp ((hh_bij.prodMap Function.bijective_id).comp euc4ProdCLE_A7.bijective)
    rw [hval, (hev.fun_comp (chartAt Euc4 (g.framing (y, v)))).fderiv_eq]
    let c := chartAt Euc4 (g.framing (y, v))
    have hc_max : c ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M := IsManifold.chart_mem_maximalAtlas _
    have hsrc : annularSphereLocalFramedMap4D g y (T z0) = g.framing (y, v) := by
      have h1 := hev.self_of_nhds; dsimp only [Function.comp_apply] at h1; rw [← h1, hval]
    have hdiff : DifferentiableAt ℝ (c ∘ annularSphereLocalFramedMap4D g y) (T z0) :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas hc_max).contMDiffAt
          (c.open_source.mem_nhds (hsrc ▸ mem_chart_source _ _))).comp (T z0)
            (contMDiff_annularSphereLocalFramedMap4D g y).contMDiffAt)).differentiableAt (by simp)
    have hchain : fderiv ℝ (c ∘ (annularSphereLocalFramedMap4D g y ∘ T)) z0 =
        (fderiv ℝ (c ∘ annularSphereLocalFramedMap4D g y) (T z0)).comp (fderiv ℝ T z0) :=
      fderiv_comp z0 hdiff hT_hfd.differentiableAt
    rw [hchain, hTz0]
    exact (hg_bij y v).comp hT_bij
  have hcomp_eq : ψ_g = ψ_raw ∘ stage3StripBaseLift φ := by
    funext z
    dsimp only [ψ_g, ψ_raw, Function.comp_apply, stage3StripBaseLift]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have HG := stage3_strip_regular_of_base_change ψ_raw hψraw_sm φ hφ hbφ
  rw [hcomp_eq]
  refine ⟨HG.1, fun q w hw => HG.2 _ ?_⟩
  have hT : stage3StripBaseLift φ (euc2ProdToEuc4 (q, w)) = euc2ProdToEuc4 (φ q, w) := by
    unfold stage3StripBaseLift; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  rw [hT]; exact hψraw_bij (φ q) w hw

/-- Constant orientation-sign factor relating `fun t => G.extMap (sphereReflectTo u (sphereS2HemispherePlus t), 0)`
to `annularSphereLocalCoreMap4D G y` for ANY `AnnularCInfFramedSphere`. -/
theorem annular_sphere_plus_constant_sign_A7 (u₀ : SphereS2) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      ∀ {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
        (orient : SmoothOrientation4D M) (G : AnnularCInfFramedSphere M ∅)
        (β : Euc 2 → M) (x z : Euc 2),
        let y : SphereS2 := ⟨sphereReflectTo u₀ (sphereS2HemispherePlus x),
          sphereReflectTo_mem_sphere u₀ (sphereS2HemispherePlus_mem_sphere _)⟩
        G.core y = β z →
        manifoldTransverseSign4D orient
          (fun t => G.extMap (sphereReflectTo u₀ (sphereS2HemispherePlus t), 0)) β x z =
          ε * manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D G y) β (sphereLocalCoord4D y) z := by
  classical
  let ψ : Euc 2 → Euc 3 := fun t => sphereReflectTo u₀ (sphereS2HemispherePlus t)
  have hψ_cd : ContDiff ℝ ∞ ψ := (contDiff_sphereReflectTo u₀).comp contDiff_sphereS2HemispherePlus
  have hψ_S2 : ∀ t : Euc 2, ψ t ∈ SphereS2 := fun t =>
    sphereReflectTo_mem_sphere u₀ (sphereS2HemispherePlus_mem_sphere _)
  let sgnAt : Euc 2 → ℤ := fun x =>
    let y : SphereS2 := ⟨ψ x, hψ_S2 x⟩
    let invH : SphereS2 → Euc 2 := if 0 ≤ y.1 2 then sphereUPlus else sphereUMinus
    let h : Euc 2 → Euc 2 := fun t => invH ⟨ψ t, hψ_S2 t⟩
    if 0 < LinearMap.det (fderiv ℝ h x).toLinearMap then 1 else -1
  have hEqTr_inv : ∀ u : Euc 2, u ≠ 0 → sphereEqTransition_A7 (sphereEqTransition_A7 u) = u := fun u hu => by
    have hnsq_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
    have hu_sq : u 0 ^ 2 + u 1 ^ 2 = ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    have hnorm_tr : ‖sphereEqTransition_A7 u‖ ^ 2 = (‖u‖ ^ 2)⁻¹ := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [sphereEqTransition_A7, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      field_simp [hnsq_pos.ne']; rw [← hu_sq]
    ext i; fin_cases i
    · change (u 0 / ‖u‖ ^ 2) / ‖sphereEqTransition_A7 u‖ ^ 2 = u 0
      rw [hnorm_tr]; field_simp [hnsq_pos.ne']
    · change -(-(u 1 / ‖u‖ ^ 2) / ‖sphereEqTransition_A7 u‖ ^ 2) = u 1
      rw [hnorm_tr]; field_simp [hnsq_pos.ne']
  have hEqTr_diff : ∀ u : Euc 2, u ≠ 0 → DifferentiableAt ℝ sphereEqTransition_A7 u := fun u hu => by
    have hsq_ne : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
    have hnorm_cd : ContDiffAt ℝ ∞ (fun v : Euc 2 => ‖v‖ ^ 2) u := by
      have : (fun v : Euc 2 => ‖v‖ ^ 2) = fun v => v 0 ^ 2 + v 1 ^ 2 := by
        funext v; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      rw [this]
      exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)).contDiffAt
    have hpi : ContDiffAt ℝ ∞ (fun v : Euc 2 => fun i : Fin 2 =>
        ![v 0 / ‖v‖ ^ 2, -(v 1 / ‖v‖ ^ 2)] i) u := by
      refine contDiffAt_pi.mpr fun i => ?_
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.div hnorm_cd hsq_ne
      · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.div hnorm_cd hsq_ne).neg
    exact ((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp u hpi).differentiableAt (by simp)
  have hdet_and_loc : ∀ x : Euc 2,
      (let y : SphereS2 := ⟨ψ x, hψ_S2 x⟩
       let invH : SphereS2 → Euc 2 := if 0 ≤ y.1 2 then sphereUPlus else sphereUMinus
       let h : Euc 2 → Euc 2 := fun t => invH ⟨ψ t, hψ_S2 t⟩
       ContDiffAt ℝ ∞ h x ∧ LinearMap.det (fderiv ℝ h x).toLinearMap ≠ 0 ∧
       (∀ᶠ t in 𝓝 x, sphereLocalParam4D y (h t) = ψ t)) ∧
      ∀ᶠ u in 𝓝 x, sgnAt u = sgnAt x := by
    intro x
    let y : SphereS2 := ⟨ψ x, hψ_S2 x⟩
    let ψ_f : Euc 2 → Euc 3 := fun t => sphereReflectTo u₀ (sphereS2HemispherePlus (flipEuc2 false t))
    have hflip_id : ∀ t : Euc 2, flipEuc2 false t = t := fun t => by ext i; fin_cases i <;> simp [flipEuc2]
    have hψ_f_eq : ψ_f = ψ := funext fun t => by simp [ψ_f, ψ, hflip_id]
    let y_f : SphereS2 := ⟨ψ_f x, sphereReflectTo_mem_sphere u₀ (sphereS2HemispherePlus_mem_sphere _)⟩
    have hyf_eq : y_f = y := Subtype.ext (congrFun hψ_f_eq x)
    let h_f : Euc 2 → Euc 2 := fun t =>
      if 0 ≤ y_f.1 2 then WithLp.toLp 2 ![ψ_f t 0 / (1 + ψ_f t 2), ψ_f t 1 / (1 + ψ_f t 2)]
      else WithLp.toLp 2 ![ψ_f t 0 / (1 - ψ_f t 2), -(ψ_f t 1 / (1 - ψ_f t 2))]
    have hh_raw : h_f x = sphereLocalCoord4D y_f ∧ ContDiffAt ℝ ∞ h_f x ∧
        Function.Bijective (fderiv ℝ h_f x) ∧
        (∀ᶠ t in 𝓝 x, sphereLocalParam4D y_f (h_f t) = ψ_f t) :=
      sphereHemispherePlus_bijective_coord u₀ false x
    obtain ⟨hgood_open, hy_good, _, hhemi_inv⟩ := sphere_local_chart_nhd_A7 y
    set hemi : Euc 2 → Euc 3 :=
      if 0 ≤ y.1 2 then sphereS2HemispherePlus else sphereS2HemisphereMinusOriented
    set invH : SphereS2 → Euc 2 :=
      if 0 ≤ y.1 2 then sphereUPlus else sphereUMinus
    set good : Set SphereS2 :=
      if 0 ≤ y.1 2 then {w | -(1 / 2 : ℝ) < w.1 2} else {w | w.1 2 < 1 / 2}
    let h : Euc 2 → Euc 2 := fun t => invH ⟨ψ t, hψ_S2 t⟩
    let h_raw : Euc 2 → Euc 2 := fun t =>
      if 0 ≤ y.1 2 then WithLp.toLp 2 ![ψ t 0 / (1 + ψ t 2), ψ t 1 / (1 + ψ t 2)]
      else WithLp.toLp 2 ![ψ t 0 / (1 - ψ t 2), -(ψ t 1 / (1 - ψ t 2))]
    have hh_eq_raw : h = h_raw := by
      funext t; dsimp only [h, h_raw, invH]; split_ifs <;> rfl
    have hhf_eq : h_f = h_raw := by
      funext t; dsimp only [h_f, h_raw]; rw [hyf_eq, hψ_f_eq]
    have hh_cd : ContDiffAt ℝ ∞ h x := by
      rw [hh_eq_raw, ← hhf_eq]; exact hh_raw.2.1
    have hh_bij : Function.Bijective (fderiv ℝ h x) := by
      rw [hh_eq_raw, ← hhf_eq]; exact hh_raw.2.2.1
    have hh_ev : ∀ᶠ t in 𝓝 x, sphereLocalParam4D y (h t) = ψ t := by
      rw [hh_eq_raw, ← hhf_eq, ← hyf_eq, ← hψ_f_eq]; exact hh_raw.2.2.2
    have hdet_ne : LinearMap.det (fderiv ℝ h x).toLinearMap ≠ 0 := det_ne_zero_of_bijective_euc2 hh_bij
    refine ⟨⟨hh_cd, hdet_ne, hh_ev⟩, ?_⟩
    have hO_good : IsOpen {u : Euc 2 | (⟨ψ u, hψ_S2 u⟩ : SphereS2) ∈ good} :=
      hgood_open.preimage (Continuous.subtype_mk hψ_cd.continuous hψ_S2)
    have hhh_cd_on : ContDiffOn ℝ ∞ h {u : Euc 2 | (⟨ψ u, hψ_S2 u⟩ : SphereS2) ∈ good} := by
      intro u hu
      rw [hh_eq_raw]
      dsimp only [h_raw]; split_ifs with hz
      · have hden_ne : (1 + (ψ u) 2 : ℝ) ≠ 0 := by
          have : -(1 / 2 : ℝ) < (ψ u) 2 := by simpa [good, hz] using hu
          linarith
        refine ((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp u (contDiffAt_pi.mpr fun i => ?_)).contDiffWithinAt
        fin_cases i
        · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp hψ_cd).contDiffAt.div
            (contDiffAt_const.add ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp hψ_cd).contDiffAt) hden_ne
        · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp hψ_cd).contDiffAt.div
            (contDiffAt_const.add ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp hψ_cd).contDiffAt) hden_ne
      · have hden_ne : (1 - (ψ u) 2 : ℝ) ≠ 0 := by
          have : (ψ u) 2 < 1 / 2 := by simpa [good, hz] using hu
          linarith
        refine ((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp u (contDiffAt_pi.mpr fun i => ?_)).contDiffWithinAt
        fin_cases i
        · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp hψ_cd).contDiffAt.div
            (contDiffAt_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp hψ_cd).contDiffAt) hden_ne
        · exact (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp hψ_cd).contDiffAt.div
            (contDiffAt_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp hψ_cd).contDiffAt) hden_ne).neg
    have hdet_cont : ContinuousAt (fun u : Euc 2 => LinearMap.det (fderiv ℝ h u).toLinearMap) x := by
      have hfd_cont : ContinuousAt (fderiv ℝ h) x :=
        (hhh_cd_on.continuousOn_fderiv_of_isOpen hO_good (by simp)).continuousAt (hO_good.mem_nhds hy_good)
      let b2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      have hdet_eq : (fun u : Euc 2 => LinearMap.det (fderiv ℝ h u).toLinearMap) =
          fun u => (fderiv ℝ h u (EuclideanSpace.single 0 1)) 0 * (fderiv ℝ h u (EuclideanSpace.single 1 1)) 1 -
            (fderiv ℝ h u (EuclideanSpace.single 1 1)) 0 * (fderiv ℝ h u (EuclideanSpace.single 0 1)) 1 := by
        funext u
        rw [← LinearMap.det_toMatrix b2, Matrix.det_fin_two]
        simp [LinearMap.toMatrix_apply, b2, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]
      rw [hdet_eq]
      have hc : ∀ (i j : Fin 2), ContinuousAt (fun u : Euc 2 => fderiv ℝ h u (EuclideanSpace.single j 1) i) x := fun i j =>
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt).comp
          (((ContinuousLinearMap.apply ℝ (Euc 2) (EuclideanSpace.single j 1)).continuous.continuousAt).comp hfd_cont)
      exact ((hc 0 0).mul (hc 1 1)).sub ((hc 0 1).mul (hc 1 0))
    have hsgn_same : ∀ᶠ u in 𝓝 x,
        (if 0 < LinearMap.det (fderiv ℝ h u).toLinearMap then (1 : ℤ) else -1) =
        (if 0 < LinearMap.det (fderiv ℝ h x).toLinearMap then (1 : ℤ) else -1) := by
      rcases lt_or_gt_of_ne hdet_ne with hneg | hpos
      · filter_upwards [hdet_cont.eventually (isOpen_Iio.mem_nhds hneg)] with u hu
        rw [ite_eq_right (not_lt.mpr hu.le), ite_eq_right (not_lt.mpr hneg.le)]
      · filter_upwards [hdet_cont.eventually (isOpen_Ioi.mem_nhds hpos)] with u hu
        rw [ite_eq_left hu, ite_eq_left hpos]
    filter_upwards [hO_good.mem_nhds hy_good, hsgn_same] with u hu_good hu_sgn
    dsimp only [sgnAt]
    rw [← hu_sgn]
    by_cases hzu : 0 ≤ (ψ u) 2 <;> by_cases hzy : 0 ≤ y.1 2
    · have heq : (fun t => (if 0 ≤ (ψ u) 2 then sphereUPlus else sphereUMinus) ⟨ψ t, hψ_S2 t⟩) = h := by
        funext t; simp [h, invH, hzu, hzy]
      rw [heq]
    · have htr_ev : (fun t => sphereUPlus ⟨ψ t, hψ_S2 t⟩) =ᶠ[𝓝 u] sphereEqTransition_A7 ∘ h := by
        have hO2 : IsOpen {t : Euc 2 | -(1 / 2 : ℝ) < (ψ t) 2 ∧ (ψ t) 2 < 1 / 2} :=
          (isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hψ_cd.continuous)).inter
            (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hψ_cd.continuous) continuous_const)
        filter_upwards [hO2.mem_nhds ⟨by linarith, by simpa [good, hzy] using hu_good⟩] with t ht
        have heq_t : h t = sphereUMinus ⟨ψ t, hψ_S2 t⟩ := by simp [h, invH, hzy]
        rw [Function.comp_apply, heq_t]
        have hcoord : sphereEqTransition_A7 (sphereUPlus ⟨ψ t, hψ_S2 t⟩) = sphereUMinus ⟨ψ t, hψ_S2 t⟩ :=
          sphereEqTransition_coord_A7 (y := ⟨ψ t, hψ_S2 t⟩) (by linarith [ht.2]) (by linarith [ht.1])
        have hne_p : sphereUPlus ⟨ψ t, hψ_S2 t⟩ ≠ 0 := by
          intro h0
          have h1 := sphereS2HemispherePlus_uPlus (y := ⟨ψ t, hψ_S2 t⟩) (by linarith [ht.1])
          rw [h0] at h1
          have h2 : (ψ t) 2 = 1 := by
            have := congrArg (fun w : Euc 3 => w 2) h1.symm
            simpa [sphereS2HemispherePlus, stereoDenom] using this
          linarith [ht.2]
        rw [← hcoord, hEqTr_inv _ hne_p]
      have hne0 : h u ≠ 0 := by
        intro h0
        have h1 : hemi (h u) = ψ u := hhemi_inv ⟨ψ u, hψ_S2 u⟩ hu_good
        have h2 : hemi 0 = WithLp.toLp 2 ![(0 : ℝ), 0, -1] := by
          simp [hemi, hzy, sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus, stereoDenom]
        rw [h0, h2] at h1
        have h3 : (ψ u) 2 = -1 := by rw [← h1]; rfl
        linarith
      have hh_diff_u : DifferentiableAt ℝ h u :=
        (hhh_cd_on.contDiffAt (hO_good.mem_nhds hu_good)).differentiableAt (by simp)
      have hfd_eq : fderiv ℝ (fun t => sphereUPlus ⟨ψ t, hψ_S2 t⟩) u =
          (fderiv ℝ sphereEqTransition_A7 (h u)).comp (fderiv ℝ h u) := by
        rw [htr_ev.fderiv_eq]; exact fderiv_comp u (hEqTr_diff (h u) hne0) hh_diff_u
      have hpos_tr : 0 < LinearMap.det (fderiv ℝ sphereEqTransition_A7 (h u)).toLinearMap :=
        det_fderiv_sphereEqTransition_pos_A7 hne0
      have hdet_mul : LinearMap.det (fderiv ℝ (fun t => sphereUPlus ⟨ψ t, hψ_S2 t⟩) u).toLinearMap =
          LinearMap.det (fderiv ℝ sphereEqTransition_A7 (h u)).toLinearMap *
          LinearMap.det (fderiv ℝ h u).toLinearMap := by
        rw [hfd_eq]; exact LinearMap.det_comp _ _
      simp only [hzu, ↓reduceIte]
      rw [hdet_mul]
      by_cases hp : 0 < LinearMap.det (fderiv ℝ h u).toLinearMap
      · rw [ite_eq_left (mul_pos hpos_tr hp), ite_eq_left hp]
      · rw [ite_eq_right (fun hm => hp (pos_of_mul_pos_right hm hpos_tr.le)), ite_eq_right hp]
    · have htr_ev : (fun t => sphereUMinus ⟨ψ t, hψ_S2 t⟩) =ᶠ[𝓝 u] sphereEqTransition_A7 ∘ h := by
        have hO2 : IsOpen {t : Euc 2 | -(1 / 2 : ℝ) < (ψ t) 2 ∧ (ψ t) 2 < 1 / 2} :=
          (isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hψ_cd.continuous)).inter
            (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hψ_cd.continuous) continuous_const)
        filter_upwards [hO2.mem_nhds ⟨by simpa [good, hzy] using hu_good, by linarith [not_le.mp hzu]⟩] with t ht
        have heq_t : h t = sphereUPlus ⟨ψ t, hψ_S2 t⟩ := by simp [h, invH, hzy]
        rw [Function.comp_apply, heq_t]
        exact (sphereEqTransition_coord_A7 (y := ⟨ψ t, hψ_S2 t⟩) (by linarith [ht.2]) (by linarith [ht.1])).symm
      have hne0 : h u ≠ 0 := by
        intro h0
        have h1 : hemi (h u) = ψ u := hhemi_inv ⟨ψ u, hψ_S2 u⟩ hu_good
        have h2 : hemi 0 = Core.northPoleS2.1 := by
          simp [hemi, hzy, sphereS2HemispherePlus, stereoDenom, Core.northPoleS2]
        rw [h0, h2] at h1
        have h3 : (ψ u) 2 = 1 := by rw [← h1]; rfl
        linarith [not_le.mp hzu]
      have hh_diff_u : DifferentiableAt ℝ h u :=
        (hhh_cd_on.contDiffAt (hO_good.mem_nhds hu_good)).differentiableAt (by simp)
      have hfd_eq : fderiv ℝ (fun t => sphereUMinus ⟨ψ t, hψ_S2 t⟩) u =
          (fderiv ℝ sphereEqTransition_A7 (h u)).comp (fderiv ℝ h u) := by
        rw [htr_ev.fderiv_eq]; exact fderiv_comp u (hEqTr_diff (h u) hne0) hh_diff_u
      have hpos_tr : 0 < LinearMap.det (fderiv ℝ sphereEqTransition_A7 (h u)).toLinearMap :=
        det_fderiv_sphereEqTransition_pos_A7 hne0
      have hdet_mul : LinearMap.det (fderiv ℝ (fun t => sphereUMinus ⟨ψ t, hψ_S2 t⟩) u).toLinearMap =
          LinearMap.det (fderiv ℝ sphereEqTransition_A7 (h u)).toLinearMap *
          LinearMap.det (fderiv ℝ h u).toLinearMap := by
        rw [hfd_eq]; exact LinearMap.det_comp _ _
      simp only [hzu, ↓reduceIte]
      rw [hdet_mul]
      by_cases hp : 0 < LinearMap.det (fderiv ℝ h u).toLinearMap
      · rw [ite_eq_left (mul_pos hpos_tr hp), ite_eq_left hp]
      · rw [ite_eq_right (fun hm => hp (pos_of_mul_pos_right hm hpos_tr.le)), ite_eq_right hp]
    · have heq : (fun t => (if 0 ≤ (ψ u) 2 then sphereUPlus else sphereUMinus) ⟨ψ t, hψ_S2 t⟩) = h := by
        funext t; simp [h, invH, hzu, hzy]
      rw [heq]
  have hsgn_const : ∀ x : Euc 2, sgnAt x = sgnAt 0 := by
    let S : Set (Euc 2) := {x | sgnAt x = sgnAt 0}
    have hS_clopen : IsClopen S := by
      refine ⟨isOpen_compl_iff.mp ?_, ?_⟩
      · rw [isOpen_iff_mem_nhds]
        intro x hx
        filter_upwards [(hdet_and_loc x).2] with u hu
        intro h0; exact hx (hu.symm.trans h0)
      · rw [isOpen_iff_mem_nhds]
        intro x hx
        filter_upwards [(hdet_and_loc x).2] with u hu
        exact hu.trans hx
    rcases isClopen_iff.mp hS_clopen with hemp | huniv
    · exfalso; exact Set.notMem_empty (0 : Euc 2) (hemp ▸ (rfl : (0 : Euc 2) ∈ S))
    · intro x; exact show x ∈ S from huniv.symm ▸ Set.mem_univ x
  have hε_pm : sgnAt 0 = 1 ∨ sgnAt 0 = -1 := by
    dsimp only [sgnAt]; split_ifs <;> simp
  refine ⟨sgnAt 0, hε_pm, ?_⟩
  intro M _ _ _ orient G β x z y _
  obtain ⟨⟨hh_cd, hdet_ne, hh_ev⟩, _⟩ := hdet_and_loc x
  let invH : SphereS2 → Euc 2 := if 0 ≤ y.1 2 then sphereUPlus else sphereUMinus
  let h : Euc 2 → Euc 2 := fun t => invH ⟨ψ t, hψ_S2 t⟩
  have hhx : h x = sphereLocalCoord4D y := by
    dsimp only [h, invH, sphereLocalCoord4D, y]; split_ifs <;> rfl
  have hev_map : (fun t => G.extMap (ψ t, 0)) =ᶠ[𝓝 x] (annularSphereLocalCoreMap4D G y) ∘ h := by
    filter_upwards [hh_ev] with t ht
    change G.extMap (ψ t, 0) = G.extMap (sphereLocalParam4D y (h t), 0)
    rw [ht]
  have hG_diff : DifferentiableAt ℝ (chartAt Euc4 (annularSphereLocalCoreMap4D G y (h x)) ∘
      annularSphereLocalCoreMap4D G y) (h x) := by
    have hcd : ContDiffAt ℝ ∞ (chartAt Euc4 (annularSphereLocalCoreMap4D G y (h x)) ∘
        annularSphereLocalCoreMap4D G y) (h x) :=
      contMDiffAt_iff_contDiffAt.mp <|
        ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source _ _))).comp (h x)
            (contMDiff_annularSphereLocalCoreMap4D G y).contMDiffAt
    exact hcd.differentiableAt (by simp)
  have hsign_ev : manifoldTransverseSign4D orient (fun t => G.extMap (ψ t, 0)) β x z =
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D G y ∘ h) β x z := by
    have hval : G.extMap (ψ x, 0) = (annularSphereLocalCoreMap4D G y ∘ h) x := hev_map.self_of_nhds
    unfold manifoldTransverseSign4D
    dsimp only
    rw [hval]
    have hfd : fderiv ℝ (chartAt Euc4 ((annularSphereLocalCoreMap4D G y ∘ h) x) ∘
          fun t => G.extMap (ψ t, 0)) x =
        fderiv ℝ (chartAt Euc4 ((annularSphereLocalCoreMap4D G y ∘ h) x) ∘
          (annularSphereLocalCoreMap4D G y ∘ h)) x :=
      (hev_map.fun_comp (chartAt Euc4 _)).fderiv_eq
    unfold transverseSign transverseDiffMap
    rw [hfd]
  rw [hsign_ev, manifoldTransverseSign4D_comp_diffeo_left orient hG_diff
    (hh_cd.differentiableAt (by simp)) hdet_ne, hhx, ← hsgn_const x]

end AnnularSphereRegularity

/-! ## Part 2 — Controlled Whitney Circle Collar on Annular Spheres -/

section AnnularWhitneyCollar

private lemma stage3ArcAffine_regular_A7 (y : ℝ) (swap : Bool) :
    ContDiff ℝ ∞ (stage3ArcAffine y swap) ∧
      ∀ q, Function.Bijective (fderiv ℝ (stage3ArcAffine y swap) q) := by
  let inv : Euc 2 → Euc 2 := fun q =>
    if swap then WithLp.toLp 2 ![q 1 - y, 4 * q 0] else WithLp.toLp 2 ![4 * q 0, q 1 - y]
  have hφ : ContDiff ℝ ∞ (stage3ArcAffine y swap) := by
    cases swap
    · change ContDiff ℝ ∞ (fun q : Euc 2 => (WithLp.toLp 2 ![q 0 / 4, y + q 1] : Euc 2))
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.div_const 4
      · exact contDiff_const.add (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    · change ContDiff ℝ ∞ (fun q : Euc 2 => (WithLp.toLp 2 ![q 1 / 4, y + q 0] : Euc 2))
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.div_const 4
      · exact contDiff_const.add (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hψ : ContDiff ℝ ∞ inv := by
    cases swap
    · change ContDiff ℝ ∞ (fun q : Euc 2 => (WithLp.toLp 2 ![4 * q 0, q 1 - y] : Euc 2))
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
      fin_cases i
      · exact contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.sub contDiff_const
    · change ContDiff ℝ ∞ (fun q : Euc 2 => (WithLp.toLp 2 ![q 1 - y, 4 * q 0] : Euc 2))
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.sub contDiff_const
      · exact contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  refine ⟨hφ, fun q => ?_⟩
  have hcomp : inv ∘ stage3ArcAffine y swap = id := by
    funext p; cases swap <;> ext i <;> fin_cases i <;> simp [inv, stage3ArcAffine] <;> ring
  have hc := fderiv_comp q (hψ.differentiable (by simp) _) (hφ.differentiable (by simp) q)
  rw [hcomp, fderiv_id] at hc
  have hinj : Function.Injective (fderiv ℝ (stage3ArcAffine y swap) q).toLinearMap := fun v₁ v₂ hv => by
    have h1 := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L v₁) hc
    have h2 := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L v₂) hc
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
    have hv' : (fderiv ℝ (stage3ArcAffine y swap) q) v₁ = (fderiv ℝ (stage3ArcAffine y swap) q) v₂ := hv
    rw [h1, h2, hv']
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- Homeomorphism `Euc 2 ≃ₜ Euc 2` combining `stage3ArcAffine y swap`, `Ψ`, and scaling by `R > 0`. -/
def stripChartDiffeo_A7 (R : ℝ) (hR : 0 < R) (Ψ : Euc 2 ≃ₜ Euc 2) (y : ℝ) (swap : Bool) :
    Euc 2 ≃ₜ Euc 2 where
  toFun q := R • Ψ (stage3ArcAffine y swap q)
  invFun w :=
    let u := Ψ.symm (R⁻¹ • w)
    if swap then WithLp.toLp 2 ![u 1 - y, 4 * u 0] else WithLp.toLp 2 ![4 * u 0, u 1 - y]
  left_inv q := by
    have h1 : Ψ.symm (R⁻¹ • (R • Ψ (stage3ArcAffine y swap q))) = stage3ArcAffine y swap q := by
      rw [smul_smul, inv_mul_cancel₀ hR.ne', one_smul, Ψ.symm_apply_apply]
    dsimp only; rw [h1]
    cases swap <;> ext i <;> fin_cases i <;> simp [stage3ArcAffine] <;> ring
  right_inv w := by
    have h1 : stage3ArcAffine y swap
        (if swap then WithLp.toLp 2 ![Ψ.symm (R⁻¹ • w) 1 - y, 4 * Ψ.symm (R⁻¹ • w) 0]
         else WithLp.toLp 2 ![4 * Ψ.symm (R⁻¹ • w) 0, Ψ.symm (R⁻¹ • w) 1 - y]) = Ψ.symm (R⁻¹ • w) := by
      cases swap <;> ext i <;> fin_cases i <;> simp [stage3ArcAffine]
    dsimp only; rw [h1, Ψ.apply_symm_apply, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  continuous_toFun := (Ψ.continuous.comp (stage3ArcAffine_regular_A7 y swap).1.continuous).const_smul R
  continuous_invFun := by
    have hu : Continuous (fun w : Euc 2 => Ψ.symm (R⁻¹ • w)) :=
      Ψ.symm.continuous.comp (continuous_id.const_smul R⁻¹)
    cases swap
    · refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hu)
      · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hu).sub continuous_const
    · refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hu).sub continuous_const
      · exact continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hu)

lemma stripChartDiffeo_A7_contDiff {R : ℝ} (hR : 0 < R) {Ψ : Euc 2 ≃ₜ Euc 2}
    (hΨ : ContDiff ℝ ∞ Ψ) (y : ℝ) (swap : Bool) :
    ContDiff ℝ ∞ (stripChartDiffeo_A7 R hR Ψ y swap) := by
  change ContDiff ℝ ∞ (fun q : Euc 2 => R • Ψ (stage3ArcAffine y swap q))
  exact (hΨ.comp (stage3ArcAffine_regular_A7 y swap).1).const_smul R

lemma stripChartDiffeo_A7_symm_contDiff {R : ℝ} (hR : 0 < R) {Ψ : Euc 2 ≃ₜ Euc 2}
    (hΨinv : ContDiff ℝ ∞ Ψ.symm) (y : ℝ) (swap : Bool) :
    ContDiff ℝ ∞ (stripChartDiffeo_A7 R hR Ψ y swap).symm := by
  have hu : ContDiff ℝ ∞ (fun w : Euc 2 => Ψ.symm (R⁻¹ • w)) :=
    hΨinv.comp (contDiff_id.const_smul R⁻¹)
  cases swap
  · have hEq : ((stripChartDiffeo_A7 R hR Ψ y false).symm : Euc 2 → Euc 2) =
        fun w : Euc 2 => WithLp.toLp 2 ![4 * Ψ.symm (R⁻¹ • w) 0, Ψ.symm (R⁻¹ • w) 1 - y] := by
      funext w; rfl
    rw [hEq]
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hu)
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hu).sub contDiff_const
  · have hEq : ((stripChartDiffeo_A7 R hR Ψ y true).symm : Euc 2 → Euc 2) =
        fun w : Euc 2 => WithLp.toLp 2 ![Ψ.symm (R⁻¹ • w) 1 - y, 4 * Ψ.symm (R⁻¹ • w) 0] := by
      funext w; rfl
    rw [hEq]
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hu).sub contDiff_const
    · exact contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hu)

private lemma stage3_flip_sign_A7 (b : Bool) (x : Euc 2) :
    (if 0 < LinearMap.det (fderiv ℝ (flipEuc2CLE b : Euc 2 → Euc 2) x).toLinearMap
      then (1 : ℤ) else -1) = if b then -1 else 1 := by
  have hdet : LinearMap.det (fderiv ℝ (flipEuc2CLE b : Euc 2 → Euc 2) x).toLinearMap =
      if b then -1 else 1 := by
    rw [(flipEuc2CLE b).hasFDerivAt.fderiv]
    let B := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    rw [← LinearMap.det_toMatrix B, Matrix.det_fin_two]
    cases b <;> simp [B, flipEuc2CLE, flipEuc2, LinearMap.toMatrix_apply]
  rw [hdet]; cases b <;> norm_num

set_option maxHeartbeats 1200000 in
/-- **Embedded Smooth 4D Whitney Circle Collar Between Two Annular Spheres
(`exists_annular_whitney_collar_on_strips_A7`)**:
Builds a `C^∞` 4D collar embedding `Φ_col` on `Metric.thickening ρ_c parabLensBdry4D ⊆ U_amb`
matching `F_bot` on `parabSheetF` (with transverse flip `b_flip`) and `G_top` (UNFLIPPED!) on
`parabSheetG`, together with exact bottom-sphere containment `hSbot_col` (and therefore automatic
`hΦ_int_disj` and `hΦ_top_disj` for `exists_framed_whitney_disc_on_collar_int_disj_4d_A7`). -/
theorem exists_annular_whitney_collar_on_strips_A7
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {U_amb : Set M} (hU_amb : IsOpen U_amb)
    (F_bot G_top : AnnularCInfFramedSphere M ∅)
    (hF_inj : Function.Injective F_bot.core)
    (hF_bij : ∀ (x : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (F_bot.framing (x, v)) ∘ annularSphereLocalFramedMap4D F_bot x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))))
    (hG_inj : Function.Injective G_top.core)
    (hG_bij : ∀ (x : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (G_top.framing (x, v)) ∘ annularSphereLocalFramedMap4D G_top x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))))
    (p_F : SphereS2) {R_F : ℝ} (hRF : 0 < R_F) (Ψ_F : Euc 2 ≃ₜ Euc 2)
    (hΨF_cd : ContDiff ℝ ∞ Ψ_F) (hΨFinv_cd : ContDiff ℝ ∞ Ψ_F.symm) (y_F : ℝ)
    (p_G : SphereS2) {R_G : ℝ} (hRG : 0 < R_G) (Ψ_G : Euc 2 ≃ₜ Euc 2)
    (hΨG_cd : ContDiff ℝ ∞ Ψ_G) (hΨGinv_cd : ContDiff ℝ ∞ Ψ_G.symm) (y_G : ℝ)
    {δ_lim : ℝ} (hδ_lim : 0 < δ_lim)
    (x_pos x_neg y_pos y_neg : SphereS2)
    (hx_pos : sphereReflectTo p_F (sphereS2HemispherePlus (stripChartDiffeo_A7 R_F hRF Ψ_F y_F false (WithLp.toLp 2 ![(1 : ℝ), 0]))) = x_pos.1)
    (hx_neg : sphereReflectTo p_F (sphereS2HemispherePlus (stripChartDiffeo_A7 R_F hRF Ψ_F y_F false (WithLp.toLp 2 ![(-1 : ℝ), 0]))) = x_neg.1)
    (hy_pos : sphereReflectTo p_G (sphereS2HemispherePlus (stripChartDiffeo_A7 R_G hRG Ψ_G y_G true (WithLp.toLp 2 ![(0 : ℝ), 1]))) = y_pos.1)
    (hy_neg : sphereReflectTo p_G (sphereS2HemispherePlus (stripChartDiffeo_A7 R_G hRG Ψ_G y_G true (WithLp.toLp 2 ![(0 : ℝ), -1]))) = y_neg.1)
    (hmeet_pos : F_bot.core x_pos = G_top.core y_pos)
    (hmeet_neg : F_bot.core x_neg = G_top.core y_neg)
    (hsign_pos : manifoldTransverseSign4D orient
      (annularSphereLocalCoreMap4D F_bot x_pos) (annularSphereLocalCoreMap4D G_top y_pos)
      (sphereLocalCoord4D x_pos) (sphereLocalCoord4D y_pos) = 1)
    (hsign_neg : manifoldTransverseSign4D orient
      (annularSphereLocalCoreMap4D F_bot x_neg) (annularSphereLocalCoreMap4D G_top y_neg)
      (sphereLocalCoord4D x_neg) (sphereLocalCoord4D y_neg) = -1)
    (hG_int_avoid_F : ∀ s : ℝ, -1 < s → s < 1 →
      G_top.core ⟨sphereReflectTo p_G (sphereS2HemispherePlus (stripChartDiffeo_A7 R_G hRG Ψ_G y_G true (WithLp.toLp 2 ![(0 : ℝ), s]))),
        sphereReflectTo_mem_sphere p_G (sphereS2HemispherePlus_mem_sphere _)⟩ ∉ Set.range F_bot.core)
    (hαF_U : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      F_bot.core ⟨sphereReflectTo p_F (sphereS2HemispherePlus (stripChartDiffeo_A7 R_F hRF Ψ_F y_F false (WithLp.toLp 2 ![s, (0 : ℝ)]))),
        sphereReflectTo_mem_sphere p_F (sphereS2HemispherePlus_mem_sphere _)⟩ ∈ U_amb)
    (hαG_U : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      G_top.core ⟨sphereReflectTo p_G (sphereS2HemispherePlus (stripChartDiffeo_A7 R_G hRG Ψ_G y_G true (WithLp.toLp 2 ![(0 : ℝ), s]))),
        sphereReflectTo_mem_sphere p_G (sphereS2HemispherePlus_mem_sphere _)⟩ ∈ U_amb) :
    let φ_F := stripChartDiffeo_A7 R_F hRF Ψ_F y_F false
    let φ_G := stripChartDiffeo_A7 R_G hRG Ψ_G y_G true
    ∃ (b_flip : Bool) (ρ_c : ℝ) (Φ_col : Euc4 → M),
      0 < ρ_c ∧ ρ_c < min (1 / 4) δ_lim ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D) ∧
      Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D) ∧
      (∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
        Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z)) ∧
      Φ_col '' Metric.thickening ρ_c parabLensBdry4D ⊆ U_amb ∧
      (∀ s t : ℝ, |s| ≤ 1 + ρ_c / 4 → |t| < ρ_c / 4 →
        Φ_col (parabSheetF (WithLp.toLp 2 ![s, t])) =
          F_bot.extMap (sphereReflectTo p_F (sphereS2HemispherePlus (φ_F (flipEuc2 b_flip (WithLp.toLp 2 ![s, t])))), 0)) ∧
      (∀ t s : ℝ, |s| ≤ 1 + ρ_c / 4 → |t| < ρ_c / 4 →
        Φ_col (parabSheetG (WithLp.toLp 2 ![t, s])) =
          G_top.extMap (sphereReflectTo p_G (sphereS2HemispherePlus (φ_G (WithLp.toLp 2 ![t, s]))), 0)) ∧
      (∀ z ∈ Metric.thickening ρ_c parabLensBdry4D, Φ_col z ∈ Set.range F_bot.core →
        ∃ q : Euc 2, z = parabSheetF q) ∧
      Disjoint (Φ_col '' (parabLensInt4D ∩ Metric.thickening ρ_c parabLensBdry4D)) (Set.range F_bot.core) ∧
      Disjoint (Φ_col '' {z ∈ Metric.thickening ρ_c parabLensBdry4D | |z 1| < 1 / 2 ∧ 0 < z 2}) (Set.range F_bot.core) := by
  classical
  let φ_F := stripChartDiffeo_A7 R_F hRF Ψ_F y_F false
  let φ_G := stripChartDiffeo_A7 R_G hRG Ψ_G y_G true
  have hφF_cd : ContDiff ℝ ∞ φ_F := stripChartDiffeo_A7_contDiff hRF hΨF_cd y_F false
  have hφFinv_cd : ContDiff ℝ ∞ φ_F.symm := stripChartDiffeo_A7_symm_contDiff hRF hΨFinv_cd y_F false
  have hφG_cd : ContDiff ℝ ∞ φ_G := stripChartDiffeo_A7_contDiff hRG hΨG_cd y_G true
  have hφGinv_cd : ContDiff ℝ ∞ φ_G.symm := stripChartDiffeo_A7_symm_contDiff hRG hΨGinv_cd y_G true
  have hφF_bij : ∀ q, Function.Bijective (fderiv ℝ φ_F q) := stage3_strip_base_diffeo_regular φ_F hφF_cd hφFinv_cd
  have hφG_bij : ∀ q, Function.Bijective (fderiv ℝ φ_G q) := stage3_strip_base_diffeo_regular φ_G hφG_cd hφGinv_cd
  have hF_raw := annular_sphere_stereo_framing_regular_A7 F_bot hF_bij p_F false φ_F hφF_cd hφF_bij
  have hG_raw := annular_sphere_stereo_framing_regular_A7 G_top hG_bij p_G false φ_G hφG_cd hφG_bij
  let fF_raw : Euc4 → M := fun z =>
    F_bot.extMap (sphereReflectTo p_F (sphereS2HemispherePlus (flipEuc2 false (φ_F (euc4ToEuc2Prod z).1))),
      (euc4ToEuc2Prod z).2)
  let fG_raw : Euc4 → M := fun z =>
    G_top.extMap (sphereReflectTo p_G (sphereS2HemispherePlus (flipEuc2 false (φ_G (euc4ToEuc2Prod z).1))),
      (euc4ToEuc2Prod z).2)
  have hflipF : ∀ u : Euc 2, flipEuc2 false u = u := fun u => by ext i; fin_cases i <;> simp [flipEuc2]
  -- Compute constant orientation sign factor across both endpoints `±1`
  obtain ⟨ε_φF, hε_φF, hφF_sgn⟩ := stage3_const_sign_of_regular_plane_map φ_F hφF_cd hφF_bij
  obtain ⟨ε_φG, hε_φG, hφG_sgn⟩ := stage3_const_sign_of_regular_plane_map φ_G hφG_cd hφG_bij
  obtain ⟨ε_pF, hε_pF, hpF_sgn⟩ := annular_sphere_plus_constant_sign_A7 p_F
  obtain ⟨ε_pG, hε_pG, hpG_sgn⟩ := annular_sphere_plus_constant_sign_A7 p_G
  let ε_tot : ℤ := ε_φF * ε_pF * ε_φG * ε_pG
  have hε_tot : ε_tot = 1 ∨ ε_tot = -1 := by
    rcases hε_φF with h1 | h1 <;> rcases hε_pF with h2 | h2 <;>
      rcases hε_φG with h3 | h3 <;> rcases hε_pG with h4 | h4 <;> simp [ε_tot, h1, h2, h3, h4]
  let b_flip : Bool := decide (ε_tot = -1)
  have hb_mul : (if b_flip then (-1 : ℤ) else 1) * ε_tot = 1 := by
    rcases hε_tot with h | h <;> simp [b_flip, h]
  let f_A : Euc4 → M := fF_raw ∘ stage3StripBaseLift (flipEuc2 b_flip)
  let f_B : Euc4 → M := fG_raw
  have hfA_reg := stage3_strip_regular_of_base_change fF_raw hF_raw.1 (flipEuc2 b_flip) (flipEuc2_contDiff b_flip)
    (fun q => by
      change Function.Bijective (fderiv ℝ (flipEuc2CLE b_flip : Euc 2 → Euc 2) q)
      rw [(flipEuc2CLE b_flip).hasFDerivAt.fderiv]; exact (flipEuc2CLE b_flip).bijective)
  have hpair_sgn : ∀ (s : Bool),
      let pA : Euc 2 := WithLp.toLp 2 ![(if s then 1 else -1 : ℝ), 0]
      let pB : Euc 2 := WithLp.toLp 2 ![(0 : ℝ), (if s then 1 else -1 : ℝ)]
      manifoldTransverseSign4D orient
        (fun p : Euc 2 => f_A (WithLp.toLp 2 ![p 0, p 1, (0 : ℝ), 0]))
        (fun q : Euc 2 => f_B (WithLp.toLp 2 ![q 0, q 1, (0 : ℝ), 0])) pA pB = signToInt s := by
    intro s pA pB
    let x_s : SphereS2 := if s then x_pos else x_neg
    let y_s : SphereS2 := if s then y_pos else y_neg
    have hxs_eq : sphereReflectTo p_F (sphereS2HemispherePlus (φ_F pA)) = x_s.1 := by
      cases s <;> simpa [x_s, pA, φ_F] using (by first | exact hx_pos | exact hx_neg)
    have hys_eq : sphereReflectTo p_G (sphereS2HemispherePlus (φ_G pB)) = y_s.1 := by
      cases s <;> simpa [y_s, pB, φ_G] using (by first | exact hy_pos | exact hy_neg)
    have hmeet_s : F_bot.core x_s = G_top.core y_s := by
      cases s <;> simpa [x_s, y_s] using (by first | exact hmeet_pos | exact hmeet_neg)
    have hsig_s : manifoldTransverseSign4D orient
        (annularSphereLocalCoreMap4D F_bot x_s) (annularSphereLocalCoreMap4D G_top y_s)
        (sphereLocalCoord4D x_s) (sphereLocalCoord4D y_s) = signToInt s := by
      cases s <;> simpa [x_s, y_s, signToInt] using (by first | exact hsign_pos | exact hsign_neg)
    let cF0 : Euc 2 → M := fun t => F_bot.extMap (sphereReflectTo p_F (sphereS2HemispherePlus t), 0)
    let cG0 : Euc 2 → M := fun t => G_top.extMap (sphereReflectTo p_G (sphereS2HemispherePlus t), 0)
    have hcF0_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ cF0 :=
      F_bot.contMDiffOn_extMap.comp_contMDiff
        (((contDiff_sphereReflectTo p_F).comp contDiff_sphereS2HemispherePlus).prodMk contDiff_const).contMDiff
        (fun t => mem_annularSphereDomain_of_sphere ⟨_, sphereReflectTo_mem_sphere p_F (sphereS2HemispherePlus_mem_sphere t)⟩ 0)
    have hcG0_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ cG0 :=
      G_top.contMDiffOn_extMap.comp_contMDiff
        (((contDiff_sphereReflectTo p_G).comp contDiff_sphereS2HemispherePlus).prodMk contDiff_const).contMDiff
        (fun t => mem_annularSphereDomain_of_sphere ⟨_, sphereReflectTo_mem_sphere p_G (sphereS2HemispherePlus_mem_sphere t)⟩ 0)
    have hdiff_2d : ∀ {f : Euc 2 → M}, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f → ∀ u,
        DifferentiableAt ℝ (chartAt Euc4 (f u) ∘ f) u := fun {f} hf u =>
      (contMDiffAt_iff_contDiffAt.mp <|
        ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source _ _))).comp u hf.contMDiffAt).differentiableAt (by simp)
    have hfA_core : (fun p : Euc 2 => f_A (WithLp.toLp 2 ![p 0, p 1, (0 : ℝ), 0])) =
        (cF0 ∘ φ_F) ∘ flipEuc2CLE b_flip := by
      funext p
      dsimp only [f_A, fF_raw, stage3StripBaseLift, Function.comp_apply, cF0, flipEuc2CLE]
      have h0 : (WithLp.toLp 2 ![p 0, p 1, (0 : ℝ), 0] : Euc4) = euc2ProdToEuc4 (p, 0) := by ext i; fin_cases i <;> rfl
      rw [h0, euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hflipF]; rfl
    have hfB_core : (fun q : Euc 2 => f_B (WithLp.toLp 2 ![q 0, q 1, (0 : ℝ), 0])) = cG0 ∘ φ_G := by
      funext q
      dsimp only [f_B, fG_raw, Function.comp_apply, cG0]
      have h0 : (WithLp.toLp 2 ![q 0, q 1, (0 : ℝ), 0] : Euc4) = euc2ProdToEuc4 (q, 0) := by ext i; fin_cases i <;> rfl
      rw [h0, euc4ToEuc2Prod_euc2ProdToEuc4, hflipF]
    have hflip_pA : flipEuc2CLE b_flip pA = pA := by
      ext i; cases b_flip <;> cases s <;> fin_cases i <;> simp [flipEuc2CLE, flipEuc2, pA]
    have hcF0_val : cF0 (φ_F pA) = F_bot.core x_s := by
      change F_bot.extMap (sphereReflectTo p_F (sphereS2HemispherePlus (φ_F pA)), 0) = F_bot.core x_s
      rw [hxs_eq]; exact F_bot.extMap_eq x_s ⟨0, mem_closedBall_self zero_le_one⟩
    have hcG0_val : cG0 (φ_G pB) = G_top.core y_s := by
      change G_top.extMap (sphereReflectTo p_G (sphereS2HemispherePlus (φ_G pB)), 0) = G_top.core y_s
      rw [hys_eq]; exact G_top.extMap_eq y_s ⟨0, mem_closedBall_self zero_le_one⟩
    have hdet_flip : LinearMap.det (fderiv ℝ (flipEuc2CLE b_flip : Euc 2 → Euc 2) pA).toLinearMap ≠ 0 := by
      rw [(flipEuc2CLE b_flip).hasFDerivAt.fderiv]; exact det_ne_zero_of_bijective_euc2 (flipEuc2CLE b_flip).bijective
    rw [hfA_core, hfB_core]
    rw [manifoldTransverseSign4D_comp_diffeo_left orient (hdiff_2d (hcF0_sm.comp hφF_cd.contMDiff) _)
      (flipEuc2CLE b_flip).differentiableAt hdet_flip, stage3_flip_sign_A7, hflip_pA]
    rw [manifoldTransverseSign4D_comp_diffeo_left orient (hdiff_2d hcF0_sm _)
      (hφF_cd.differentiable (by simp) pA) (det_ne_zero_of_bijective_euc2 (hφF_bij pA)), hφF_sgn]
    have hEq1 : F_bot.core ⟨sphereReflectTo p_F (sphereS2HemispherePlus (φ_F pA)),
        sphereReflectTo_mem_sphere p_F (sphereS2HemispherePlus_mem_sphere _)⟩ = (cG0 ∘ φ_G) pB := by
      have hx_sub : (⟨sphereReflectTo p_F (sphereS2HemispherePlus (φ_F pA)),
          sphereReflectTo_mem_sphere p_F (sphereS2HemispherePlus_mem_sphere _)⟩ : SphereS2) = x_s := Subtype.ext hxs_eq
      rw [hx_sub]; exact hmeet_s.trans hcG0_val.symm
    have h1 := hpF_sgn orient F_bot (cG0 ∘ φ_G) (φ_F pA) pB hEq1
    have hx_sub : (⟨sphereReflectTo p_F (sphereS2HemispherePlus (φ_F pA)),
        sphereReflectTo_mem_sphere p_F (sphereS2HemispherePlus_mem_sphere _)⟩ : SphereS2) = x_s := Subtype.ext hxs_eq
    change manifoldTransverseSign4D orient cF0 (cG0 ∘ φ_G) (φ_F pA) pB =
      ε_pF * manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D F_bot _) (cG0 ∘ φ_G) (sphereLocalCoord4D _) pB at h1
    rw [hx_sub] at h1
    change (if b_flip then (-1 : ℤ) else 1) * (ε_φF * manifoldTransverseSign4D orient cF0 (cG0 ∘ φ_G) (φ_F pA) pB) = _
    rw [h1]
    have hEq2 : annularSphereLocalCoreMap4D F_bot x_s (sphereLocalCoord4D x_s) = (cG0 ∘ φ_G) pB := by
      rw [annularSphereLocalCoreMap4D, annularLocalCoreMap4D_apply_coord]; exact hmeet_s.trans hcG0_val.symm
    rw [← manifoldTransverseSign4D_swap orient hEq2]
    rw [manifoldTransverseSign4D_comp_diffeo_left orient (hdiff_2d hcG0_sm _)
      (hφG_cd.differentiable (by simp) pB) (det_ne_zero_of_bijective_euc2 (hφG_bij pB)), hφG_sgn]
    have hEq3 : G_top.core ⟨sphereReflectTo p_G (sphereS2HemispherePlus (φ_G pB)),
        sphereReflectTo_mem_sphere p_G (sphereS2HemispherePlus_mem_sphere _)⟩ =
        annularSphereLocalCoreMap4D F_bot x_s (sphereLocalCoord4D x_s) := by
      have hy_sub : (⟨sphereReflectTo p_G (sphereS2HemispherePlus (φ_G pB)),
          sphereReflectTo_mem_sphere p_G (sphereS2HemispherePlus_mem_sphere _)⟩ : SphereS2) = y_s := Subtype.ext hys_eq
      rw [hy_sub, annularSphereLocalCoreMap4D, annularLocalCoreMap4D_apply_coord]; exact hmeet_s.symm
    have h2 := hpG_sgn orient G_top (annularSphereLocalCoreMap4D F_bot x_s) (φ_G pB) (sphereLocalCoord4D x_s) hEq3
    have hy_sub : (⟨sphereReflectTo p_G (sphereS2HemispherePlus (φ_G pB)),
        sphereReflectTo_mem_sphere p_G (sphereS2HemispherePlus_mem_sphere _)⟩ : SphereS2) = y_s := Subtype.ext hys_eq
    change manifoldTransverseSign4D orient cG0 (annularSphereLocalCoreMap4D F_bot x_s) (φ_G pB) (sphereLocalCoord4D x_s) =
      ε_pG * manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D G_top _) (annularSphereLocalCoreMap4D F_bot x_s) (sphereLocalCoord4D _) (sphereLocalCoord4D x_s) at h2
    rw [hy_sub] at h2
    change (if b_flip then (-1 : ℤ) else 1) * (ε_φF * (ε_pF *
      (ε_φG * manifoldTransverseSign4D orient cG0 (annularSphereLocalCoreMap4D F_bot x_s) (φ_G pB) (sphereLocalCoord4D x_s)))) = _
    rw [h2]
    have hEq4 : annularSphereLocalCoreMap4D G_top y_s (sphereLocalCoord4D y_s) =
        annularSphereLocalCoreMap4D F_bot x_s (sphereLocalCoord4D x_s) := by
      rw [annularSphereLocalCoreMap4D, annularSphereLocalCoreMap4D, annularLocalCoreMap4D_apply_coord, annularLocalCoreMap4D_apply_coord]; exact hmeet_s.symm
    rw [← manifoldTransverseSign4D_swap orient hEq4, hsig_s]
    have hmul : (if b_flip then (-1 : ℤ) else 1) * (ε_φF * (ε_pF * (ε_φG * (ε_pG * signToInt s)))) =
        ((if b_flip then (-1 : ℤ) else 1) * ε_tot) * signToInt s := by dsimp [ε_tot]; ring
    rw [hmul, hb_mul, one_mul]
  -- Prepare strip hypotheses for `exists_whitney_circle_collar_chart_4d`
  let δ₀ : ℝ := min (1 / 8) (δ_lim / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (half_pos hδ_lim)
  have hδ₀_lt : δ₀ < 1 / 4 := (min_le_left _ _).trans_lt (by norm_num)
  have hflip_arc : ∀ s : ℝ, flipEuc2 b_flip (WithLp.toLp 2 ![s, (0 : ℝ)]) = WithLp.toLp 2 ![s, (0 : ℝ)] := fun s => by
    cases b_flip <;> ext i <;> fin_cases i <;> simp [flipEuc2]
  have hfA_arc : ∀ s : ℝ, f_A (WithLp.toLp 2 ![s, (0 : ℝ), 0, 0]) =
      F_bot.core ⟨sphereReflectTo p_F (sphereS2HemispherePlus (φ_F (WithLp.toLp 2 ![s, (0 : ℝ)]))),
        sphereReflectTo_mem_sphere p_F (sphereS2HemispherePlus_mem_sphere _)⟩ := fun s => by
    have h0 : (WithLp.toLp 2 ![s, (0 : ℝ), 0, 0] : Euc4) = euc2ProdToEuc4 (WithLp.toLp 2 ![s, (0 : ℝ)], 0) := by
      ext i; fin_cases i <;> rfl
    dsimp only [f_A, fF_raw, stage3StripBaseLift, Function.comp_apply]
    simp only [h0, euc4ToEuc2Prod_euc2ProdToEuc4, hflip_arc, hflipF]
    exact F_bot.extMap_eq
      ⟨sphereReflectTo p_F (sphereS2HemispherePlus (φ_F (WithLp.toLp 2 ![s, (0 : ℝ)]))),
        sphereReflectTo_mem_sphere p_F (sphereS2HemispherePlus_mem_sphere _)⟩
      ⟨0, mem_closedBall_self zero_le_one⟩
  have hfB_arc : ∀ s : ℝ, f_B (WithLp.toLp 2 ![(0 : ℝ), s, 0, 0]) =
      G_top.core ⟨sphereReflectTo p_G (sphereS2HemispherePlus (φ_G (WithLp.toLp 2 ![(0 : ℝ), s]))),
        sphereReflectTo_mem_sphere p_G (sphereS2HemispherePlus_mem_sphere _)⟩ := fun s => by
    have h0 : (WithLp.toLp 2 ![(0 : ℝ), s, 0, 0] : Euc4) = euc2ProdToEuc4 (WithLp.toLp 2 ![(0 : ℝ), s], 0) := by
      ext i; fin_cases i <;> rfl
    dsimp only [f_B, fG_raw]
    simp only [h0, euc4ToEuc2Prod_euc2ProdToEuc4, hflipF]
    exact G_top.extMap_eq
      ⟨sphereReflectTo p_G (sphereS2HemispherePlus (φ_G (WithLp.toLp 2 ![(0 : ℝ), s]))),
        sphereReflectTo_mem_sphere p_G (sphereS2HemispherePlus_mem_sphere _)⟩
      ⟨0, mem_closedBall_self zero_le_one⟩
  have hnorm_le1 : ∀ z : Euc4, |z 2| < δ₀ → |z 3| < δ₀ → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 := fun z h2 h3 => by
    have h2' : |z 2| < 1 / 4 := lt_of_lt_of_le h2 (min_le_left _ _ |>.trans (by norm_num))
    have h3' : |z 3| < 1 / 4 := lt_of_lt_of_le h3 (min_le_left _ _ |>.trans (by norm_num))
    have hsq : ‖(euc4ToEuc2Prod z).2‖ ^ 2 = z 2 ^ 2 + z 3 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]
    have hz2 : z 2 ^ 2 < 1 / 16 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 2)]
    have hz3 : z 3 ^ 2 < 1 / 16 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 3)]
    nlinarith [norm_nonneg (euc4ToEuc2Prod z).2]
  have hfA_bij : ∀ z : Euc4, |z 0| < 1 + δ₀ → |z 1| < δ₀ → |z 2| < δ₀ → |z 3| < δ₀ →
      Function.Bijective (fderiv ℝ (chartAt Euc4 (f_A z) ∘ f_A) z) := fun z _ _ h2 h3 => by
    apply hfA_reg.2
    have hzn : ‖(euc4ToEuc2Prod z).2‖ ≤ 1 := hnorm_le1 z h2 h3
    have h1 := hF_raw.2 (flipEuc2 b_flip (euc4ToEuc2Prod z).1) (euc4ToEuc2Prod z).2 hzn
    simpa only [fF_raw, stage3StripBaseLift] using h1
  have hfB_bij : ∀ z : Euc4, |z 0| < δ₀ → |z 1| < 1 + δ₀ → |z 2| < δ₀ → |z 3| < δ₀ →
      Function.Bijective (fderiv ℝ (chartAt Euc4 (f_B z) ∘ f_B) z) := fun z _ _ h2 h3 => by
    have hzn : ‖(euc4ToEuc2Prod z).2‖ ≤ 1 := hnorm_le1 z h2 h3
    have h1 := hG_raw.2 (euc4ToEuc2Prod z).1 (euc4ToEuc2Prod z).2 hzn
    change Function.Bijective (fderiv ℝ (chartAt Euc4 (fG_raw (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))) ∘ fG_raw)
      (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))) at h1
    rw [euc2ProdToEuc4_euc4ToEuc2Prod] at h1
    exact h1
  have hΨF_inj : Function.Injective (fun p : Euc 2 => sphereReflectTo p_F (sphereS2HemispherePlus (φ_F p))) := by
    intro a b hEq
    have h1 : sphereS2HemispherePlus (φ_F a) = sphereS2HemispherePlus (φ_F b) := by
      have := congrArg (sphereReflectTo p_F) hEq
      rwa [sphereReflectTo_involutive, sphereReflectTo_involutive] at this
    exact φ_F.injective (sphereS2HemispherePlus_injective h1)
  have hΨG_inj : Function.Injective (fun p : Euc 2 => sphereReflectTo p_G (sphereS2HemispherePlus (φ_G p))) := by
    intro a b hEq
    have h1 : sphereS2HemispherePlus (φ_G a) = sphereS2HemispherePlus (φ_G b) := by
      have := congrArg (sphereReflectTo p_G) hEq
      rwa [sphereReflectTo_involutive, sphereReflectTo_involutive] at this
    exact φ_G.injective (sphereS2HemispherePlus_injective h1)
  have hαA_inj : Set.InjOn (fun s : ℝ => f_A (WithLp.toLp 2 ![s, (0 : ℝ), 0, 0])) (Set.Icc (-1) 1) := by
    intro s₁ _ s₂ _ hEq
    change f_A (WithLp.toLp 2 ![s₁, (0 : ℝ), 0, 0]) = f_A (WithLp.toLp 2 ![s₂, (0 : ℝ), 0, 0]) at hEq
    rw [hfA_arc, hfA_arc] at hEq
    have h1 := hΨF_inj (congrArg Subtype.val (hF_inj hEq))
    simpa using congrArg (fun v : Euc 2 => v 0) h1
  have hαB_inj : Set.InjOn (fun s : ℝ => f_B (WithLp.toLp 2 ![(0 : ℝ), s, 0, 0])) (Set.Icc (-1) 1) := by
    intro s₁ _ s₂ _ hEq
    change f_B (WithLp.toLp 2 ![(0 : ℝ), s₁, 0, 0]) = f_B (WithLp.toLp 2 ![(0 : ℝ), s₂, 0, 0]) at hEq
    rw [hfB_arc, hfB_arc] at hEq
    have h1 := hΨG_inj (congrArg Subtype.val (hG_inj hEq))
    simpa using congrArg (fun v : Euc 2 => v 1) h1
  have hα_meet : ∀ s₁ ∈ Set.Icc (-1 : ℝ) 1, ∀ s₂ ∈ Set.Icc (-1 : ℝ) 1,
      f_A (WithLp.toLp 2 ![s₁, (0 : ℝ), 0, 0]) = f_B (WithLp.toLp 2 ![(0 : ℝ), s₂, 0, 0]) →
      (s₁ = -1 ∧ s₂ = -1) ∨ (s₁ = 1 ∧ s₂ = 1) := by
    intro s₁ hs₁ s₂ hs₂ hEq
    rw [hfA_arc, hfB_arc] at hEq
    by_cases hs2_neg : s₂ = -1
    · left; refine ⟨?_, hs2_neg⟩
      subst hs2_neg
      have hGeq : G_top.core ⟨sphereReflectTo p_G (sphereS2HemispherePlus (φ_G (WithLp.toLp 2 ![(0 : ℝ), -1]))),
            sphereReflectTo_mem_sphere p_G (sphereS2HemispherePlus_mem_sphere _)⟩ =
          F_bot.core x_neg := by
        have hsub : (⟨sphereReflectTo p_G (sphereS2HemispherePlus (φ_G (WithLp.toLp 2 ![(0 : ℝ), -1]))),
            sphereReflectTo_mem_sphere p_G (sphereS2HemispherePlus_mem_sphere _)⟩ : SphereS2) = y_neg :=
          Subtype.ext hy_neg
        rw [hsub]; exact hmeet_neg.symm
      have hx1 : sphereReflectTo p_F (sphereS2HemispherePlus (φ_F (WithLp.toLp 2 ![s₁, (0 : ℝ)]))) =
          sphereReflectTo p_F (sphereS2HemispherePlus (φ_F (WithLp.toLp 2 ![(-1 : ℝ), 0]))) := by
        rw [hx_neg]; exact congrArg Subtype.val (hF_inj (hEq.trans hGeq))
      simpa using congrArg (fun v : Euc 2 => v 0) (hΨF_inj hx1)
    · by_cases hs2_pos : s₂ = 1
      · right; refine ⟨?_, hs2_pos⟩
        subst hs2_pos
        have hGeq : G_top.core ⟨sphereReflectTo p_G (sphereS2HemispherePlus (φ_G (WithLp.toLp 2 ![(0 : ℝ), 1]))),
              sphereReflectTo_mem_sphere p_G (sphereS2HemispherePlus_mem_sphere _)⟩ =
            F_bot.core x_pos := by
          have hsub : (⟨sphereReflectTo p_G (sphereS2HemispherePlus (φ_G (WithLp.toLp 2 ![(0 : ℝ), 1]))),
              sphereReflectTo_mem_sphere p_G (sphereS2HemispherePlus_mem_sphere _)⟩ : SphereS2) = y_pos :=
            Subtype.ext hy_pos
          rw [hsub]; exact hmeet_pos.symm
        have hx1 : sphereReflectTo p_F (sphereS2HemispherePlus (φ_F (WithLp.toLp 2 ![s₁, (0 : ℝ)]))) =
            sphereReflectTo p_F (sphereS2HemispherePlus (φ_F (WithLp.toLp 2 ![(1 : ℝ), 0]))) := by
          rw [hx_pos]; exact congrArg Subtype.val (hF_inj (hEq.trans hGeq))
        simpa using congrArg (fun v : Euc 2 => v 0) (hΨF_inj hx1)
      · exfalso
        exact hG_int_avoid_F s₂ (lt_of_le_of_ne hs₂.1 (Ne.symm hs2_neg)) (lt_of_le_of_ne hs₂.2 hs2_pos)
          ⟨_, hEq⟩
  have hmeet_neg_f : f_A (WithLp.toLp 2 ![(-1 : ℝ), 0, 0, 0]) = f_B (WithLp.toLp 2 ![(0 : ℝ), -1, 0, 0]) := by
    rw [hfA_arc, hfB_arc]
    have hx : (⟨sphereReflectTo p_F (sphereS2HemispherePlus (φ_F (WithLp.toLp 2 ![(-1 : ℝ), 0]))),
        sphereReflectTo_mem_sphere p_F (sphereS2HemispherePlus_mem_sphere _)⟩ : SphereS2) = x_neg :=
      Subtype.ext hx_neg
    have hy : (⟨sphereReflectTo p_G (sphereS2HemispherePlus (φ_G (WithLp.toLp 2 ![(0 : ℝ), -1]))),
        sphereReflectTo_mem_sphere p_G (sphereS2HemispherePlus_mem_sphere _)⟩ : SphereS2) = y_neg :=
      Subtype.ext hy_neg
    rw [hx, hy]; exact hmeet_neg
  have hmeet_pos_f : f_A (WithLp.toLp 2 ![(1 : ℝ), 0, 0, 0]) = f_B (WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0]) := by
    rw [hfA_arc, hfB_arc]
    have hx : (⟨sphereReflectTo p_F (sphereS2HemispherePlus (φ_F (WithLp.toLp 2 ![(1 : ℝ), 0]))),
        sphereReflectTo_mem_sphere p_F (sphereS2HemispherePlus_mem_sphere _)⟩ : SphereS2) = x_pos :=
      Subtype.ext hx_pos
    have hy : (⟨sphereReflectTo p_G (sphereS2HemispherePlus (φ_G (WithLp.toLp 2 ![(0 : ℝ), 1]))),
        sphereReflectTo_mem_sphere p_G (sphereS2HemispherePlus_mem_sphere _)⟩ : SphereS2) = y_pos :=
      Subtype.ext hy_pos
    rw [hx, hy]; exact hmeet_pos
  obtain ⟨ρ₀, Φ_col, hρ₀_pos, hρ₀_lt, hΦ_sm, hΦ_inj, hΦ_bij, hΦ_U, hΦ_F, hΦ_G⟩ :=
    exists_whitney_circle_collar_chart_4d (f_A := f_A) (f_B := f_B) orient hU_amb hδ₀_pos hδ₀_lt
      hfA_reg.1.contMDiffOn hG_raw.1.contMDiffOn hfA_bij hfB_bij
      hmeet_neg_f hmeet_pos_f hαA_inj hαB_inj hα_meet
      (fun s hs => by rw [hfA_arc]; exact hαF_U s hs)
      (fun s hs => by rw [hfB_arc]; exact hαG_U s hs)
      (by simpa [signToInt] using hpair_sgn true)
      (by simpa [signToInt] using hpair_sgn false)
  -- Shrink `ρ_c ≤ ρ₀ / 8` so `Φ_col '' thickening ρ_c parabLensBdry4D` avoids `F_bot.core` outside `B_in`!
  let B_in : Set (Euc 2) := {p : Euc 2 | |p 0| < 1 + ρ₀ / 8 ∧ |p 1| < ρ₀ / 8}
  have hBin_open : IsOpen B_in :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const)
  let Ψ_F_full : Euc 2 → SphereS2 := fun p =>
    ⟨sphereReflectTo p_F (sphereS2HemispherePlus (φ_F (flipEuc2 b_flip p))),
      sphereReflectTo_mem_sphere p_F (sphereS2HemispherePlus_mem_sphere _)⟩
  have hΨF_full_open : IsOpen (Ψ_F_full '' B_in) := by
    let invS : SphereS2 → Euc 2 := fun y =>
      flipEuc2 b_flip (φ_F.symm (sphereUPlusVec (sphereReflectTo p_F y.1)))
    have hV_open : IsOpen {y : SphereS2 | -(1 : ℝ) < (sphereReflectTo p_F y.1) 2} :=
      isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
        ((continuous_sphereReflectTo p_F).comp continuous_subtype_val))
    have hinv_cont : ContinuousOn invS {y : SphereS2 | -(1 : ℝ) < (sphereReflectTo p_F y.1) 2} :=
      ((flipEuc2_contDiff b_flip).continuous.comp hφFinv_cd.continuous).comp_continuousOn <|
        sphereUPlusVec_contDiffOn.continuousOn.comp
          ((continuous_sphereReflectTo p_F).comp continuous_subtype_val).continuousOn
          (fun y hy => by
            have hy' : -(1 : ℝ) < (sphereReflectTo p_F y.1) 2 := hy
            change 1 + (sphereReflectTo p_F y.1) 2 ≠ 0; linarith)
    have hEq_im : Ψ_F_full '' B_in = {y : SphereS2 | -(1 : ℝ) < (sphereReflectTo p_F y.1) 2} ∩ invS ⁻¹' B_in := by
      ext y; constructor
      · rintro ⟨p, hp, rfl⟩
        refine ⟨?_, ?_⟩
        · change -(1 : ℝ) < (sphereReflectTo p_F (sphereReflectTo p_F (sphereS2HemispherePlus _))) 2
          rw [sphereReflectTo_involutive]; exact hemispherePlus_coord2_gt_neg_one _
        · change flipEuc2 b_flip (φ_F.symm (sphereUPlusVec (sphereReflectTo p_F (sphereReflectTo p_F (sphereS2HemispherePlus _))))) ∈ B_in
          rw [sphereReflectTo_involutive, sphereUPlusVec_hemispherePlus, φ_F.symm_apply_apply]
          have hinv_fl : flipEuc2 b_flip (flipEuc2 b_flip p) = p := by
            cases b_flip <;> ext i <;> fin_cases i <;> simp [flipEuc2]
          rwa [hinv_fl]
      · rintro ⟨hy, hinv⟩
        refine ⟨invS y, hinv, Subtype.ext ?_⟩
        dsimp only [Ψ_F_full, invS]
        have hinv_fl : flipEuc2 b_flip (flipEuc2 b_flip (φ_F.symm (sphereUPlusVec (sphereReflectTo p_F y.1)))) =
            φ_F.symm (sphereUPlusVec (sphereReflectTo p_F y.1)) := by
          cases b_flip <;> ext i <;> fin_cases i <;> simp [flipEuc2]
        rw [hinv_fl, φ_F.apply_symm_apply]
        let z : SphereS2 := ⟨sphereReflectTo p_F y.1, sphereReflectTo_mem_sphere p_F y.2⟩
        have hz : -(1 : ℝ) < z.1 2 := hy
        rw [sphereUPlusVec_eq_sphereUPlus z, sphereS2HemispherePlus_uPlus hz, sphereReflectTo_involutive]
    rw [hEq_im]; exact hinv_cont.isOpen_inter_preimage hV_open hBin_open
  let K_F_out : Set M := F_bot.core '' (Ψ_F_full '' B_in)ᶜ
  have hKFout_cl : IsClosed K_F_out := by
    have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
    exact (hΨF_full_open.isClosed_compl.isCompact.image F_bot.core.continuous).isClosed
  have hBdry_disj_KFout : ∀ z ∈ parabLensBdry4D, Φ_col z ∉ K_F_out := by
    rintro z ⟨hz0, hz3, hz1, hz2 | hz2⟩ ⟨x, hxNot, hxeq⟩
    · have hz_eq : z = parabSheetF (WithLp.toLp 2 ![z 1, (0 : ℝ)]) := by
        ext i; fin_cases i <;> simp [parabSheetF, hz0, hz3, hz2]
      have hΦz : Φ_col z = F_bot.core (Ψ_F_full (WithLp.toLp 2 ![z 1, (0 : ℝ)])) := by
        conv_lhs => rw [hz_eq]
        rw [hΦ_F (z 1) 0 (by linarith) (by simp; linarith)]
        have h0 : (WithLp.toLp 2 ![z 1, (0 : ℝ), 0, 0] : Euc4) = euc2ProdToEuc4 (WithLp.toLp 2 ![z 1, (0 : ℝ)], 0) := by
          ext i; fin_cases i <;> rfl
        dsimp only [f_A, fF_raw, stage3StripBaseLift, Function.comp_apply, Ψ_F_full]
        simp only [h0, euc4ToEuc2Prod_euc2ProdToEuc4, hflipF]
        exact F_bot.extMap_eq
          ⟨sphereReflectTo p_F (sphereS2HemispherePlus (φ_F (flipEuc2 b_flip (WithLp.toLp 2 ![z 1, (0 : ℝ)])))),
            sphereReflectTo_mem_sphere p_F (sphereS2HemispherePlus_mem_sphere _)⟩
          ⟨0, mem_closedBall_self zero_le_one⟩
      have hx_eq : x = Ψ_F_full (WithLp.toLp 2 ![z 1, (0 : ℝ)]) := hF_inj (hxeq.trans hΦz)
      exact hxNot ⟨WithLp.toLp 2 ![z 1, (0 : ℝ)], ⟨by simp; linarith, by simp; linarith⟩, hx_eq.symm⟩
    · have hz_eq : z = parabSheetG (WithLp.toLp 2 ![(0 : ℝ), z 1]) := by
        ext i; fin_cases i <;> simp [parabSheetG, hz0, hz3, hz2]
      have hΦz : Φ_col z = G_top.core ⟨sphereReflectTo p_G (sphereS2HemispherePlus (φ_G (WithLp.toLp 2 ![(0 : ℝ), z 1]))),
          sphereReflectTo_mem_sphere p_G (sphereS2HemispherePlus_mem_sphere _)⟩ := by
        conv_lhs => rw [hz_eq]
        rw [hΦ_G 0 (z 1) (by linarith) (by simp; linarith), hfB_arc]
      by_cases hneg : z 1 = -1
      · have hΦz' : Φ_col z = F_bot.core (Ψ_F_full (WithLp.toLp 2 ![(-1 : ℝ), 0])) := by
          rw [hΦz, hneg]
          have hy : (⟨sphereReflectTo p_G (sphereS2HemispherePlus (φ_G (WithLp.toLp 2 ![(0 : ℝ), -1]))),
              sphereReflectTo_mem_sphere p_G (sphereS2HemispherePlus_mem_sphere _)⟩ : SphereS2) = y_neg :=
            Subtype.ext hy_neg
          have hx' : Ψ_F_full (WithLp.toLp 2 ![(-1 : ℝ), 0]) = x_neg := by
            apply Subtype.ext; dsimp only [Ψ_F_full]; rw [hflip_arc]; exact hx_neg
          rw [hy, hx']; exact hmeet_neg.symm
        have hx_eq : x = Ψ_F_full (WithLp.toLp 2 ![(-1 : ℝ), 0]) := hF_inj (hxeq.trans hΦz')
        exact hxNot ⟨WithLp.toLp 2 ![(-1 : ℝ), 0], ⟨by norm_num; linarith, by simp; linarith⟩, hx_eq.symm⟩
      · by_cases hpos : z 1 = 1
        · have hΦz' : Φ_col z = F_bot.core (Ψ_F_full (WithLp.toLp 2 ![(1 : ℝ), 0])) := by
            rw [hΦz, hpos]
            have hy : (⟨sphereReflectTo p_G (sphereS2HemispherePlus (φ_G (WithLp.toLp 2 ![(0 : ℝ), 1]))),
                sphereReflectTo_mem_sphere p_G (sphereS2HemispherePlus_mem_sphere _)⟩ : SphereS2) = y_pos :=
              Subtype.ext hy_pos
            have hx' : Ψ_F_full (WithLp.toLp 2 ![(1 : ℝ), 0]) = x_pos := by
              apply Subtype.ext; dsimp only [Ψ_F_full]; rw [hflip_arc]; exact hx_pos
            rw [hy, hx']; exact hmeet_pos.symm
          have hx_eq : x = Ψ_F_full (WithLp.toLp 2 ![(1 : ℝ), 0]) := hF_inj (hxeq.trans hΦz')
          exact hxNot ⟨WithLp.toLp 2 ![(1 : ℝ), 0], ⟨by norm_num; linarith, by simp; linarith⟩, hx_eq.symm⟩
        · have h1 := abs_le.mp hz1
          exact hG_int_avoid_F (z 1) (lt_of_le_of_ne h1.1 (Ne.symm hneg)) (lt_of_le_of_ne h1.2 hpos)
            ⟨x, hxeq.trans hΦz⟩
  have hBdry_cpt : IsCompact parabLensBdry4D := by
    have hEq : parabLensBdry4D =
        ((fun s : ℝ => parabSheetF (WithLp.toLp 2 ![s, (0 : ℝ)])) '' Set.Icc (-1) 1) ∪
        ((fun s : ℝ => parabSheetG (WithLp.toLp 2 ![(0 : ℝ), s])) '' Set.Icc (-1) 1) := by
      ext z; constructor
      · rintro ⟨h0, h3, h1, h2 | h2⟩
        · left; refine ⟨z 1, abs_le.mp h1, ?_⟩; ext i; fin_cases i <;> simp [parabSheetF, h0, h3, h2]
        · right; refine ⟨z 1, abs_le.mp h1, ?_⟩; ext i; fin_cases i <;> simp [parabSheetG, h0, h3, h2]
      · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
        · exact ⟨rfl, rfl, abs_le.mpr hs, Or.inl rfl⟩
        · exact ⟨rfl, rfl, abs_le.mpr hs, Or.inr rfl⟩
    rw [hEq]
    have hc1 : Continuous (fun s : ℝ => parabSheetF (WithLp.toLp 2 ![s, (0 : ℝ)])) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by fin_cases i <;> fun_prop)
    have hc2 : Continuous (fun s : ℝ => parabSheetG (WithLp.toLp 2 ![(0 : ℝ), s])) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by fin_cases i <;> fun_prop)
    exact (isCompact_Icc.image hc1).union (isCompact_Icc.image hc2)
  have hOpen_pre : IsOpen (Metric.thickening ρ₀ parabLensBdry4D ∩ Φ_col ⁻¹' K_F_outᶜ) :=
    hΦ_sm.continuousOn.isOpen_inter_preimage Metric.isOpen_thickening hKFout_cl.isOpen_compl
  have hBdry_sub_pre : parabLensBdry4D ⊆ Metric.thickening ρ₀ parabLensBdry4D ∩ Φ_col ⁻¹' K_F_outᶜ :=
    fun z hz => ⟨Metric.self_subset_thickening hρ₀_pos _ hz, hBdry_disj_KFout z hz⟩
  obtain ⟨ρ₁, hρ₁_pos, hρ₁_sub⟩ := hBdry_cpt.exists_thickening_subset_open hOpen_pre hBdry_sub_pre
  let ρ_c : ℝ := min ρ₁ (ρ₀ / 8)
  have hρc_pos : 0 < ρ_c := lt_min hρ₁_pos (by positivity)
  have hρc_le_ρ0 : ρ_c ≤ ρ₀ := (min_le_right _ _).trans (by linarith)
  have hρc_lt_lim : ρ_c < min (1 / 4) δ_lim := by
    refine lt_min ?_ ?_
    · calc ρ_c ≤ ρ₀ / 8 := min_le_right _ _
        _ < δ₀ / 2 / 8 := by linarith
        _ < 1 / 4 := by linarith [hδ₀_lt]
    · calc ρ_c ≤ ρ₀ / 8 := min_le_right _ _
        _ < δ₀ / 2 / 8 := by linarith
        _ ≤ (δ_lim / 2) / 2 / 8 := by linarith [min_le_right (1 / 8 : ℝ) (δ_lim / 2)]
        _ < δ_lim := by linarith
  have hth_sub : Metric.thickening ρ_c parabLensBdry4D ⊆ Metric.thickening ρ₀ parabLensBdry4D :=
    Metric.thickening_mono hρc_le_ρ0 _
  have hSbot_col : ∀ z ∈ Metric.thickening ρ_c parabLensBdry4D, Φ_col z ∈ Set.range F_bot.core →
      ∃ q : Euc 2, z = parabSheetF q := by
    intro z hz ⟨x, hxEq⟩
    have hz_not_out : Φ_col z ∉ K_F_out := (hρ₁_sub (Metric.thickening_mono (min_le_left _ _) _ hz)).2
    have hx_in : x ∈ Ψ_F_full '' B_in := by
      by_contra hnot; exact hz_not_out ⟨x, hnot, hxEq⟩
    rcases hx_in with ⟨q, hqB, rfl⟩
    have hq_th0 : parabSheetF q ∈ Metric.thickening ρ₀ parabLensBdry4D := by
      let s_cl : ℝ := max (-1) (min 1 (q 0))
      have hscl : |s_cl| ≤ 1 := abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
      have hbd : parabSheetF (WithLp.toLp 2 ![s_cl, (0 : ℝ)]) ∈ parabLensBdry4D := ⟨rfl, rfl, hscl, Or.inl rfl⟩
      refine Metric.mem_thickening_iff.mpr ⟨parabSheetF (WithLp.toLp 2 ![s_cl, (0 : ℝ)]), hbd, ?_⟩
      rw [dist_eq_norm]
      have hs_diff : |q 0 - s_cl| ≤ ρ₀ / 8 := by
        rcases abs_le.mp hqB.1.le with ⟨hlo, hhi⟩
        by_cases h1 : q 0 ≤ -1
        · have : s_cl = -1 := by dsimp [s_cl]; rw [min_eq_right (by linarith), max_eq_left h1]
          rw [this, abs_of_nonpos (by linarith)]; linarith
        · by_cases h2 : 1 ≤ q 0
          · have : s_cl = 1 := by dsimp [s_cl]; rw [min_eq_left h2, max_eq_right (by norm_num)]
            rw [this, abs_of_nonneg (by linarith)]; linarith
          · push Not at h1 h2
            have : s_cl = q 0 := by dsimp [s_cl]; rw [min_eq_right h2.le, max_eq_right h1.le]
            rw [this, sub_self, abs_zero]; linarith
      have hy_diff : |q 0 ^ 2 - s_cl ^ 2| ≤ 3 * (ρ₀ / 8) := by
        have hfac : q 0 ^ 2 - s_cl ^ 2 = (q 0 - s_cl) * (q 0 + s_cl) := by ring
        rw [hfac, abs_mul]
        have hsum : |q 0 + s_cl| ≤ 3 := by
          have hq0 : |q 0| < 2 := by linarith [hqB.1, hρ₀_lt, hδ₀_lt]
          calc |q 0 + s_cl| ≤ |q 0| + |s_cl| := abs_add_le _ _
            _ ≤ 2 + 1 := by linarith
            _ = 3 := by norm_num
        nlinarith [abs_nonneg (q 0 - s_cl), abs_nonneg (q 0 + s_cl)]
      have hsq : ‖parabSheetF q - parabSheetF (WithLp.toLp 2 ![s_cl, (0 : ℝ)])‖ ^ 2 =
          (q 0 - s_cl) ^ 2 + (q 0 ^ 2 - s_cl ^ 2) ^ 2 + q 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        simp only [PiLp.sub_apply, parabSheetF, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, sub_self, sub_zero, Real.norm_eq_abs, abs_zero,
          zero_pow (by norm_num : 2 ≠ 0), zero_add, sq_abs]
        ring
      have hle : ‖parabSheetF q - parabSheetF (WithLp.toLp 2 ![s_cl, (0 : ℝ)])‖ ≤
          |q 0 - s_cl| + |q 0 ^ 2 - s_cl ^ 2| + |q 1| := by
        nlinarith [norm_nonneg (parabSheetF q - parabSheetF (WithLp.toLp 2 ![s_cl, (0 : ℝ)])),
          abs_nonneg (q 0 - s_cl), abs_nonneg (q 0 ^ 2 - s_cl ^ 2), abs_nonneg (q 1),
          sq_abs (q 0 - s_cl), sq_abs (q 0 ^ 2 - s_cl ^ 2), sq_abs (q 1), hsq]
      linarith [hqB.2]
    have hΦq : Φ_col (parabSheetF q) = F_bot.core (Ψ_F_full q) := by
      have hq_re : q = WithLp.toLp 2 ![q 0, q 1] := by ext i; fin_cases i <;> rfl
      conv_lhs => rw [hq_re]
      rw [hΦ_F (q 0) (q 1) (by linarith [hqB.1]) (by linarith [hqB.2])]
      have h0 : (WithLp.toLp 2 ![q 0, q 1, (0 : ℝ), 0] : Euc4) = euc2ProdToEuc4 (q, 0) := by
        ext i; fin_cases i <;> rfl
      dsimp only [f_A, fF_raw, stage3StripBaseLift, Function.comp_apply, Ψ_F_full]
      simp only [h0, euc4ToEuc2Prod_euc2ProdToEuc4, hflipF]
      exact F_bot.extMap_eq
        ⟨sphereReflectTo p_F (sphereS2HemispherePlus (φ_F (flipEuc2 b_flip q))),
          sphereReflectTo_mem_sphere p_F (sphereS2HemispherePlus_mem_sphere _)⟩
        ⟨0, mem_closedBall_self zero_le_one⟩
    exact ⟨q, hΦ_inj (hth_sub hz) hq_th0 (hxEq.symm.trans hΦq.symm)⟩
  refine ⟨b_flip, ρ_c, Φ_col, hρc_pos, hρc_lt_lim, hΦ_sm.mono hth_sub, hΦ_inj.mono hth_sub,
    fun z hz => hΦ_bij z (hth_sub hz), (Set.image_mono hth_sub).trans hΦ_U,
    fun s t hs ht => ?_, fun t s hs ht => ?_, hSbot_col, ?_, ?_⟩
  · rw [hΦ_F s t (by linarith) (by linarith)]
    have h0 : (WithLp.toLp 2 ![s, t, (0 : ℝ), 0] : Euc4) = euc2ProdToEuc4 (WithLp.toLp 2 ![s, t], 0) := by
      ext i; fin_cases i <;> rfl
    dsimp only [f_A, fF_raw, stage3StripBaseLift, Function.comp_apply]
    rw [h0, euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hflipF]
  · rw [hΦ_G t s (by linarith) (by linarith)]
    have h0 : (WithLp.toLp 2 ![t, s, (0 : ℝ), 0] : Euc4) = euc2ProdToEuc4 (WithLp.toLp 2 ![t, s], 0) := by
      ext i; fin_cases i <;> rfl
    dsimp only [f_B, fG_raw]
    rw [h0, euc4ToEuc2Prod_euc2ProdToEuc4, hflipF]
  · rw [Set.disjoint_left]
    rintro _ ⟨z, ⟨hzInt, hzTh⟩, rfl⟩ hzF
    obtain ⟨q, rfl⟩ := hSbot_col z hzTh hzF
    have h1 := hzInt.2.2.2.1
    change q 0 ^ 2 - 1 < q 0 ^ 2 - 1 at h1
    exact lt_irrefl _ h1
  · rw [Set.disjoint_left]
    rintro _ ⟨z, ⟨hzTh, hz1, hz2⟩, rfl⟩ hzF
    obtain ⟨q, rfl⟩ := hSbot_col z hzTh hzF
    change |q 0| < 1 / 2 at hz1
    change 0 < q 0 ^ 2 - 1 at hz2
    have : q 0 ^ 2 < 1 / 4 := by rw [← sq_abs]; nlinarith [abs_nonneg (q 0)]
    linarith

end AnnularWhitneyCollar

/-! ## Part 3 — Annular Sphere Patch Replacement & Dual Whitney Move -/

section AnnularPatchAndWhitneyMove

set_option maxHeartbeats 1200000 in
/-- **Smooth `AnnularCInfFramedSphere` Patch Replacement (`replaceAnnularSphereByMovedPatch4D_A7`)**:
Direct annular counterpart of `replaceSphereByMovedPatch4D` using radial normalization
`‖x‖⁻¹ • x` on `annularSphereDomain` (no `H_moved` or `τ_rad` needed!). Preserves `hG_bij`
everywhere, matches `f_moved` on `Ψ_S '' P_G`, fixes `G.core` (and its local germ!) outside
`Ψ_S '' P_G`, and keeps `Set.range G'.framing ⊆ Set.range G.framing ∪ S_img`. -/
theorem replaceAnnularSphereByMovedPatch4D_A7
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (G : AnnularCInfFramedSphere M ∅)
    (hG_bij : ∀ (x : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (G.framing (x, v)) ∘ annularSphereLocalFramedMap4D G x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))))
    (p_north : SphereS2)
    (φ_2d : Euc 2 ≃ₜ Euc 2)
    (hφ_cd : ContDiff ℝ ∞ φ_2d)
    (hφ_inv_cd : ContDiff ℝ ∞ φ_2d.symm)
    {t_0 s_0 η : ℝ} (ht0 : 0 < t_0) (hs0 : 1 < s_0) (hη0 : 0 < η) (hη1 : η ≤ 1)
    {U_P U_col : Set (Euc 2)} (hUP_open : IsOpen U_P)
    (hPG_sub_UP : {p : Euc 2 | |p 0| ≤ t_0 ∧ |p 1| ≤ s_0} ⊆ U_P)
    (hUcol_open : IsOpen U_col)
    (hbdy_sub_Ucol : {p : Euc 2 | (|p 0| = t_0 ∧ |p 1| ≤ s_0) ∨ (|p 0| ≤ t_0 ∧ |p 1| = s_0)} ⊆ U_col)
    {f_moved : Euc4 → M} {S_img : Set M}
    (hfmv_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ f_moved {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ U_P})
    (hfmv_col : ∀ z : Euc4, (euc4ToEuc2Prod z).1 ∈ U_P ∩ U_col →
      f_moved z = G.extMap (sphereReflectTo p_north (sphereS2HemispherePlus (φ_2d (euc4ToEuc2Prod z).1)),
        η • smoothClamp2DR (3 / 2) (euc4ToEuc2Prod z).2))
    (hfmv_bij : ∀ z : Euc4, |(euc4ToEuc2Prod z).1 0| ≤ t_0 → |(euc4ToEuc2Prod z).1 1| ≤ s_0 →
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      Function.Bijective (fderiv ℝ (chartAt Euc4 (f_moved z) ∘ f_moved) z))
    (hfmv_img : ∀ z : Euc4, |(euc4ToEuc2Prod z).1 0| ≤ t_0 → |(euc4ToEuc2Prod z).1 1| ≤ s_0 →
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1 → f_moved z ∈ S_img) :
    let Ψ_S : Euc 2 → Euc 3 := fun p => sphereReflectTo p_north (sphereS2HemispherePlus (φ_2d p))
    let P_G : Set (Euc 2) := {p : Euc 2 | |p 0| ≤ t_0 ∧ |p 1| ≤ s_0}
    ∃ G' : AnnularCInfFramedSphere M ∅,
      (∀ (x : SphereS2) (v : ClosedD2), Function.Bijective
        (fderiv ℝ (chartAt Euc4 (G'.framing (x, v)) ∘ annularSphereLocalFramedMap4D G' x)
          (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)))) ∧
      (∀ p ∈ P_G, ∀ v : ClosedD2,
        G'.framing (⟨Ψ_S p, sphereReflectTo_mem_sphere p_north (sphereS2HemispherePlus_mem_sphere _)⟩, v) =
          f_moved (euc2ProdToEuc4 (p, v.1))) ∧
      (∀ (x : SphereS2) (v : ClosedD2), x.1 ∉ Ψ_S '' P_G →
        G'.framing (x, v) = G.framing (x, ⟨η • v.1, by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hη0]
          have hv : ‖(v : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
          nlinarith only [hη0, hη1, hv]⟩)) ∧
      (∀ x : SphereS2, x.1 ∉ Ψ_S '' P_G → G'.core x = G.core x) ∧
      Set.range G'.framing ⊆ Set.range G.framing ∪ S_img ∧
      (∀ x : SphereS2, x.1 ∉ Ψ_S '' P_G →
        annularSphereLocalCoreMap4D G' x =ᶠ[𝓝 (sphereLocalCoord4D x)] annularSphereLocalCoreMap4D G x) := by
  classical
  let Ψ_S : Euc 2 → Euc 3 := fun p => sphereReflectTo p_north (sphereS2HemispherePlus (φ_2d p))
  let Ψ_S_inv : Euc 3 → Euc 2 := fun y => φ_2d.symm (sphereUPlusVec (sphereReflectTo p_north y))
  let P_G : Set (Euc 2) := {p : Euc 2 | |p 0| ≤ t_0 ∧ |p 1| ≤ s_0}
  have hΨS_cd : ContDiff ℝ ∞ Ψ_S :=
    (contDiff_sphereReflectTo p_north).comp (contDiff_sphereS2HemispherePlus.comp hφ_cd)
  have hΨS_mem : ∀ p : Euc 2, Ψ_S p ∈ SphereS2 := fun p =>
    sphereReflectTo_mem_sphere p_north (sphereS2HemispherePlus_mem_sphere _)
  have hΨS_pos : ∀ p : Euc 2, 0 < 1 + (sphereReflectTo p_north (Ψ_S p)) 2 := fun p => by
    dsimp only [Ψ_S]; rw [sphereReflectTo_involutive]
    linarith only [hemispherePlus_coord2_gt_neg_one (φ_2d p)]
  have hΨS_left : ∀ p : Euc 2, Ψ_S_inv (Ψ_S p) = p := fun p => by
    dsimp only [Ψ_S_inv, Ψ_S]
    rw [sphereReflectTo_involutive, sphereUPlusVec_hemispherePlus, φ_2d.symm_apply_apply]
  have hΨS_right : ∀ y : SphereS2, 0 < 1 + (sphereReflectTo p_north y.1) 2 → Ψ_S (Ψ_S_inv y.1) = y.1 := fun y hy => by
    dsimp only [Ψ_S, Ψ_S_inv]
    rw [φ_2d.apply_symm_apply]
    let z : SphereS2 := ⟨sphereReflectTo p_north y.1, sphereReflectTo_mem_sphere p_north y.2⟩
    have hz : -1 < z.1 2 := by change -1 < (sphereReflectTo p_north y.1) 2; linarith only [hy]
    rw [sphereUPlusVec_eq_sphereUPlus z, sphereS2HemispherePlus_uPlus hz]
    exact sphereReflectTo_involutive p_north y.1
  have hPG_cpt : IsCompact P_G := by
    have hcl : IsClosed P_G :=
      (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
        (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const)
    have hbd : P_G ⊆ Metric.closedBall (0 : Euc 2) (t_0 + s_0) := by
      intro p ⟨hp0, hp1⟩
      rw [mem_closedBall_zero_iff]
      have hsq : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      have h0 : p 0 ^ 2 ≤ t_0 ^ 2 := by rw [← sq_abs]; exact sq_le_sq' (by linarith only [abs_nonneg (p 0), ht0]) hp0
      have h1 : p 1 ^ 2 ≤ s_0 ^ 2 := by rw [← sq_abs]; exact sq_le_sq' (by linarith only [abs_nonneg (p 1), hs0]) hp1
      nlinarith only [norm_nonneg p, hsq, h0, h1, ht0, hs0]
    exact (isCompact_closedBall (0 : Euc 2) (t_0 + s_0)).of_isClosed_subset hcl hbd
  let radNorm : Euc 3 → Euc 3 := fun x => ‖x‖⁻¹ • x
  let V_pos : Set (Euc 3) := {x : Euc 3 | x ≠ 0 ∧ 0 < 1 + (sphereReflectTo p_north (radNorm x)) 2}
  have hVpos_open : IsOpen V_pos := by
    have hcont : ContinuousOn (fun x : Euc 3 => 1 + (sphereReflectTo p_north (radNorm x)) 2) {x : Euc 3 | x ≠ 0} :=
      continuousOn_const.add (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
        (continuous_sphereReflectTo p_north)).comp_continuousOn contDiffOn_radNorm_euc3_A7.continuousOn)
    exact hcont.isOpen_inter_preimage isOpen_ne isOpen_Ioi
  let p_of_x : Euc 3 → Euc 2 := fun x => Ψ_S_inv (radNorm x)
  have hpofx_cd : ContDiffOn ℝ ∞ p_of_x V_pos := by
    have h1 : ContDiffOn ℝ ∞ (fun x : Euc 3 => sphereReflectTo p_north (radNorm x)) V_pos :=
      (contDiff_sphereReflectTo p_north).comp_contDiffOn (contDiffOn_radNorm_euc3_A7.mono fun _ hx => hx.1)
    exact hφ_inv_cd.comp_contDiffOn (sphereUPlusVec_contDiffOn.comp h1 fun x hx => hx.2.ne')
  let extOut : Euc 3 × Euc 2 → M := fun xv => G.extMap (radNorm xv.1, η • smoothClamp2DR (3 / 2) xv.2)
  have hextOut_sm : ContMDiffOn (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞ extOut annularSphereDomain := by
    have hmap : ContDiffOn ℝ ∞ (fun xv : Euc 3 × Euc 2 => (radNorm xv.1, η • smoothClamp2DR (3 / 2) xv.2)) annularSphereDomain :=
      (contDiffOn_radNorm_euc3_A7.comp contDiff_fst.contDiffOn (fun _ h => (by exact h.1))).prodMk
        (((smoothClamp2DR_contDiff (3 / 2)).comp contDiff_snd).const_smul η).contDiffOn
    exact G.contMDiffOn_extMap.comp hmap.contMDiffOn fun xv hxv =>
      mem_annularSphereDomain_of_sphere ⟨radNorm xv.1, radNorm_mem_sphere_m3b hxv.1⟩ _
  let extIn : Euc 3 × Euc 2 → M := fun xv => f_moved (euc2ProdToEuc4 (p_of_x xv.1, xv.2))
  let extNew : Euc 3 × Euc 2 → M := fun xv => if xv.1 ∈ V_pos ∧ p_of_x xv.1 ∈ P_G then extIn xv else extOut xv
  let U_open_PG : Set (Euc 2) := {p : Euc 2 | |p 0| < t_0 ∧ |p 1| < s_0} ∪ (U_P ∩ U_col)
  have hUopenPG_open : IsOpen U_open_PG :=
    ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const)).union
      (hUP_open.inter hUcol_open)
  have hPG_sub_Uopen : P_G ⊆ U_open_PG := fun p ⟨hp0, hp1⟩ => by
    by_cases h0 : |p 0| < t_0
    · by_cases h1 : |p 1| < s_0
      · exact Or.inl ⟨h0, h1⟩
      · exact Or.inr ⟨hPG_sub_UP ⟨hp0, hp1⟩, hbdy_sub_Ucol (Or.inr ⟨hp0, le_antisymm hp1 (not_lt.mp h1)⟩)⟩
    · exact Or.inr ⟨hPG_sub_UP ⟨hp0, hp1⟩, hbdy_sub_Ucol (Or.inl ⟨le_antisymm hp0 (not_lt.mp h0), hp1⟩)⟩
  have hUopen_sub_UP : U_open_PG ⊆ U_P := by
    rintro p (⟨h0, h1⟩ | ⟨hP, _⟩)
    · exact hPG_sub_UP ⟨h0.le, h1.le⟩
    · exact hP
  let O_in : Set (Euc 3 × Euc 2) := (V_pos ∩ p_of_x ⁻¹' U_open_PG) ×ˢ Set.univ
  have hOin_open : IsOpen O_in :=
    (hpofx_cd.continuousOn.isOpen_inter_preimage hVpos_open hUopenPG_open).prod isOpen_univ
  have hK_cl : IsClosed (Ψ_S '' P_G) := (hPG_cpt.image hΨS_cd.continuous).isClosed
  let O_out : Set (Euc 3 × Euc 2) := ({x : Euc 3 | x ≠ 0} ∩ radNorm ⁻¹' (Ψ_S '' P_G)ᶜ) ×ˢ Set.univ
  have hOout_open : IsOpen O_out :=
    (contDiffOn_radNorm_euc3_A7.continuousOn.isOpen_inter_preimage isOpen_ne hK_cl.isOpen_compl).prod isOpen_univ
  have hextNew_on_Oin : Set.EqOn extNew extIn O_in := by
    intro xv hxv
    have hxV : xv.1 ∈ V_pos := hxv.1.1
    have hxU : p_of_x xv.1 ∈ U_open_PG := hxv.1.2
    dsimp only [extNew]; split_ifs with h
    · rfl
    · have hxCol : p_of_x xv.1 ∈ U_P ∩ U_col := by
        rcases hxU with ⟨h0, h1⟩ | hUC
        · exact absurd ⟨hxV, h0.le, h1.le⟩ h
        · exact hUC
      have hΨ_back : Ψ_S (p_of_x xv.1) = radNorm xv.1 :=
        hΨS_right ⟨radNorm xv.1, radNorm_mem_sphere_m3b hxV.1⟩ hxV.2
      dsimp only [extIn, extOut]
      rw [hfmv_col _ (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hxCol), euc4ToEuc2Prod_euc2ProdToEuc4]
      exact (congrArg (fun a => G.extMap (a, _)) hΨ_back).symm
  have hextNew_on_Oout : Set.EqOn extNew extOut O_out := by
    intro xv hxv
    dsimp only [extNew]; split_ifs with h
    · exfalso
      apply hxv.1.2
      refine ⟨p_of_x xv.1, h.2, ?_⟩
      exact hΨS_right ⟨radNorm xv.1, radNorm_mem_sphere_m3b h.1.1⟩ h.1.2
    · rfl
  have hcov : annularSphereDomain ⊆ O_in ∪ O_out := by
    intro xv hxv
    by_cases hmem : radNorm xv.1 ∈ Ψ_S '' P_G
    · left
      rcases hmem with ⟨p, hpPG, hpeq⟩
      have hxV : xv.1 ∈ V_pos := ⟨hxv.1, by rw [← hpeq]; exact hΨS_pos p⟩
      have hp_eq : p_of_x xv.1 = p := by dsimp only [p_of_x]; rw [← hpeq]; exact hΨS_left p
      refine ⟨⟨hxV, ?_⟩, trivial⟩
      change p_of_x xv.1 ∈ U_open_PG; rw [hp_eq]; exact hPG_sub_Uopen hpPG
    · right; exact ⟨⟨hxv.1, hmem⟩, trivial⟩
  have hextIn_sm : ContMDiffOn (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞ extIn O_in := by
    have hpair : ContDiffOn ℝ ∞ (fun xv : Euc 3 × Euc 2 => euc2ProdToEuc4 (p_of_x xv.1, xv.2)) O_in :=
      euc4ProdCLE_A7.symm.contDiff.comp_contDiffOn
        ((hpofx_cd.comp contDiff_fst.contDiffOn fun _ h => (by exact h.1.1)).prodMk contDiff_snd.contDiffOn)
    exact hfmv_sm.comp hpair.contMDiffOn fun xv hxv => by
      simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hUopen_sub_UP hxv.1.2
  have hextNew_sm : ContMDiffOn (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞ extNew annularSphereDomain := by
    intro xv hxv
    rcases hcov hxv with hin | hout
    · exact ((hextIn_sm.contMDiffAt (hOin_open.mem_nhds hin)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hOin_open.mem_nhds hin) fun _ hw => hextNew_on_Oin hw)).contMDiffWithinAt
    · exact ((hextOut_sm.contMDiffAt (isOpen_annularSphereDomain.mem_nhds hxv)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hOout_open.mem_nhds hout) fun _ hw => hextNew_on_Oout hw)).contMDiffWithinAt
  have hextNew_on_Uopen : ∀ p ∈ U_open_PG, ∀ v : Euc 2, extNew (Ψ_S p, v) = f_moved (euc2ProdToEuc4 (p, v)) := fun p hp v => by
    have hS : Ψ_S p ∈ SphereS2 := hΨS_mem p
    have hne : Ψ_S p ≠ 0 := by intro h0; have h1 := mem_sphere_zero_iff_norm.mp hS; rw [h0, norm_zero] at h1; norm_num at h1
    have hrn : radNorm (Ψ_S p) = Ψ_S p := radNorm_eq_self_of_sphere_m3b ⟨Ψ_S p, hS⟩
    have hxV : Ψ_S p ∈ V_pos := ⟨hne, by rw [hrn]; exact hΨS_pos p⟩
    have hp_eq : p_of_x (Ψ_S p) = p := by dsimp only [p_of_x]; rw [hrn]; exact hΨS_left p
    have hmem : (Ψ_S p, v) ∈ O_in := ⟨⟨hxV, by change p_of_x (Ψ_S p) ∈ U_open_PG; rw [hp_eq]; exact hp⟩, trivial⟩
    rw [hextNew_on_Oin hmem]; dsimp only [extIn]; rw [hp_eq]
  have hextNew_on_PG : ∀ p ∈ P_G, ∀ v : Euc 2, extNew (Ψ_S p, v) = f_moved (euc2ProdToEuc4 (p, v)) :=
    fun p hp => hextNew_on_Uopen p (hPG_sub_Uopen hp)
  have hextNew_out_PG : ∀ (x : SphereS2) (v : Euc 2), x.1 ∉ Ψ_S '' P_G →
      extNew (x.1, v) = G.extMap (x.1, η • smoothClamp2DR (3 / 2) v) := fun x v hxout => by
    have hne : x.1 ≠ 0 := (mem_annularSphereDomain_of_sphere x v).1
    have hrn : radNorm x.1 = x.1 := radNorm_eq_self_of_sphere_m3b x
    have hmem : (x.1, v) ∈ O_out := ⟨⟨hne, by change radNorm x.1 ∉ Ψ_S '' P_G; rw [hrn]; exact hxout⟩, trivial⟩
    rw [hextNew_on_Oout hmem]; dsimp only [extOut]; rw [hrn]
  have hclamp_v : ∀ v : ClosedD2, smoothClamp2DR (3 / 2) v.1 = v.1 := fun v =>
    smoothClamp2DR_eq_self (by norm_num) ((mem_closedBall_zero_iff.mp v.2).trans (by norm_num))
  have hηv_mem : ∀ v : ClosedD2, η • v.1 ∈ ClosedD2 := fun v => by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hη0]
    have hv : ‖(v : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
    nlinarith only [hη0, hη1, hv]
  let L (x : SphereS2) (z : Euc4) := extNew (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  have hLsm (x : SphereS2) : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (L x) :=
    hextNew_sm.comp_contMDiff
      (((contDiff_sphereLocalParam4D_A7 x).comp euc4ProdCLE_A7.contDiff.fst).prodMk
        euc4ProdCLE_A7.contDiff.snd).contMDiff
      (fun z => ⟨sphereLocalParam4D_ne_zero x _, trivial⟩)
  have hExtReg : ∀ (x : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (extNew (x.1, v.1)) ∘ L x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))) := by
    intro x v
    let z₀ := euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)
    by_cases hx : x.1 ∈ Ψ_S '' P_G
    · obtain ⟨p, hp, hpeq⟩ := hx
      let q := φ_2d p
      let ψ : Euc 2 → Euc 3 := fun u => sphereReflectTo p_north (sphereS2HemispherePlus (flipEuc2 false u))
      let y : SphereS2 := ⟨ψ q, sphereReflectTo_mem_sphere _ (sphereS2HemispherePlus_mem_sphere _)⟩
      have hxy : y = x := Subtype.ext (by simpa [y, ψ, q, Ψ_S, flipEuc2] using hpeq)
      let h : Euc 2 → Euc 2 := fun u =>
        if 0 ≤ y.1 2 then WithLp.toLp 2 ![ψ u 0 / (1 + ψ u 2), ψ u 1 / (1 + ψ u 2)]
        else WithLp.toLp 2 ![ψ u 0 / (1 - ψ u 2), -(ψ u 1 / (1 - ψ u 2))]
      have hh : h q = sphereLocalCoord4D y ∧ ContDiffAt ℝ ∞ h q ∧
          Function.Bijective (fderiv ℝ h q) ∧
          (∀ᶠ u in 𝓝 q, sphereLocalParam4D y (h u) = ψ u) :=
        sphereHemispherePlus_bijective_coord p_north false q
      let zP := euc2ProdToEuc4 (p, v.1)
      let T : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (h (φ_2d (euc4ToEuc2Prod z).1), (euc4ToEuc2Prod z).2)
      have hTz : T zP = z₀ := by
        dsimp only [T, zP, z₀]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact congrArg euc2ProdToEuc4 (Prod.ext (by rw [hh.1, hxy]) rfl)
      have hqz : φ_2d (euc4ToEuc2Prod zP).1 = q := by dsimp only [zP, q]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have hTcd : ContDiffAt ℝ ∞ T zP := by
        have hC : ContDiffAt ℝ ∞ (fun z : Euc4 => φ_2d (euc4ToEuc2Prod z).1) zP :=
          (hφ_cd.comp (contDiff_fst.comp euc4ProdCLE_A7.contDiff)).contDiffAt
        have hhc : ContDiffAt ℝ ∞ h (φ_2d (euc4ToEuc2Prod zP).1) := by rw [hqz]; exact hh.2.1
        have hH : ContDiffAt ℝ ∞ (fun z : Euc4 => h (φ_2d (euc4ToEuc2Prod z).1)) zP := by
          change ContDiffAt ℝ ∞ (h ∘ fun z : Euc4 => φ_2d (euc4ToEuc2Prod z).1) zP
          exact hhc.comp zP hC
        exact euc4ProdCLE_A7.symm.contDiff.contDiffAt.comp zP
          (hH.prodMk (contDiff_snd.comp euc4ProdCLE_A7.contDiff).contDiffAt)
      have hEv : f_moved =ᶠ[𝓝 zP] L x ∘ T := by
        have hC : ContinuousAt (fun z : Euc4 => φ_2d (euc4ToEuc2Prod z).1) zP :=
          (hφ_cd.continuous.comp (continuous_fst.comp continuous_euc4ToEuc2Prod)).continuousAt
        have hhEv : ∀ᶠ u in 𝓝 (φ_2d (euc4ToEuc2Prod zP).1), sphereLocalParam4D y (h u) = ψ u := by
          rw [hqz]; exact hh.2.2.2
        have hOpen : IsOpen ((fun z : Euc4 => (euc4ToEuc2Prod z).1) ⁻¹' U_open_PG) :=
          hUopenPG_open.preimage (continuous_fst.comp continuous_euc4ToEuc2Prod)
        have hzOpen : zP ∈ ((fun z : Euc4 => (euc4ToEuc2Prod z).1) ⁻¹' U_open_PG) := by
          change (euc4ToEuc2Prod zP).1 ∈ U_open_PG
          dsimp only [zP]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hPG_sub_Uopen hp
        filter_upwards [hC.eventually hhEv, hOpen.mem_nhds hzOpen] with z hz hzO
        dsimp only [L, Function.comp_apply, T]
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, ← hxy, hz]
        have hψ : ψ (φ_2d (euc4ToEuc2Prod z).1) = Ψ_S (euc4ToEuc2Prod z).1 := by simp [ψ, Ψ_S, flipEuc2]
        rw [hψ, hextNew_on_Uopen _ hzO, euc2ProdToEuc4_euc4ToEuc2Prod]
      let c := chartAt Euc4 (extNew (x.1, v.1))
      have hval : L x z₀ = extNew (x.1, v.1) := by
        dsimp only [L, z₀]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, sphereLocalParam4D_apply_coord]
      have hfval : f_moved zP = extNew (x.1, v.1) := by
        change f_moved (euc2ProdToEuc4 (p, v.1)) = _; rw [← hpeq, hextNew_on_PG p hp]
      have hcdC : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ c (L x z₀) := by
        rw [hval]; exact contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 _)
      have hLd : DifferentiableAt ℝ (c ∘ L x) z₀ :=
        (contMDiffAt_iff_contDiffAt.mp (hcdC.comp z₀ (hLsm x).contMDiffAt)).differentiableAt (by simp)
      have hreg := hfmv_bij zP
        (by dsimp only [zP]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hp.1)
        (by dsimp only [zP]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hp.2)
        (by dsimp only [zP]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_closedBall_zero_iff.mp v.2)
      rw [hfval] at hreg
      change Function.Bijective (fderiv ℝ (c ∘ f_moved) zP) at hreg
      rw [(hEv.fun_comp c).fderiv_eq] at hreg
      change Function.Bijective (fderiv ℝ ((c ∘ L x) ∘ T) zP) at hreg
      rw [fderiv_comp zP (hTz.symm ▸ hLd) (hTcd.differentiableAt (by simp)), hTz] at hreg
      have hsur : Function.Surjective (fderiv ℝ (c ∘ L x) z₀) :=
        fun w => let ⟨a, ha⟩ := hreg.2 w; ⟨fderiv ℝ T zP a, ha⟩
      exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hsur, hsur⟩
    · -- Outside `Ψ_S '' P_G`: `L x` locally equals `(annularSphereLocalFramedMap4D G x) ∘ scale_η`!
      let scale_η : Euc4 → Euc4 := fun z => euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, η • (euc4ToEuc2Prod z).2)
      have hOpen : IsOpen {z : Euc4 | sphereLocalParam4D x (euc4ToEuc2Prod z).1 ∉ Ψ_S '' P_G ∧ ‖(euc4ToEuc2Prod z).2‖ < 3 / 2} :=
        (hK_cl.isOpen_compl.preimage ((contDiff_sphereLocalParam4D_A7 x).continuous.comp
          (continuous_fst.comp continuous_euc4ToEuc2Prod))).inter
          (isOpen_lt (continuous_snd.comp continuous_euc4ToEuc2Prod).norm continuous_const)
      have hzOpen : z₀ ∈ {z : Euc4 | sphereLocalParam4D x (euc4ToEuc2Prod z).1 ∉ Ψ_S '' P_G ∧ ‖(euc4ToEuc2Prod z).2‖ < 3 / 2} := by
        change sphereLocalParam4D x (euc4ToEuc2Prod z₀).1 ∉ Ψ_S '' P_G ∧ ‖(euc4ToEuc2Prod z₀).2‖ < 3 / 2
        dsimp only [z₀]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, sphereLocalParam4D_apply_coord]
        exact ⟨hx, (mem_closedBall_zero_iff.mp v.2).trans_lt (by norm_num)⟩
      have hEv : L x =ᶠ[𝓝 z₀] annularSphereLocalFramedMap4D G x ∘ scale_η := by
        filter_upwards [hOpen.mem_nhds hzOpen] with z hz
        have hS := sphereLocalParam4D_mem_sphere x (euc4ToEuc2Prod z).1
        have hne := sphereLocalParam4D_ne_zero x (euc4ToEuc2Prod z).1
        have hrn : radNorm (sphereLocalParam4D x (euc4ToEuc2Prod z).1) = sphereLocalParam4D x (euc4ToEuc2Prod z).1 :=
          radNorm_eq_self_of_sphere_m3b ⟨_, hS⟩
        have hm : (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2) ∈ O_out :=
          ⟨⟨hne, by change radNorm _ ∉ Ψ_S '' P_G; rw [hrn]; exact hz.1⟩, trivial⟩
        change extNew _ = G.extMap (sphereLocalParam4D x (euc4ToEuc2Prod (scale_η z)).1, (euc4ToEuc2Prod (scale_η z)).2)
        rw [hextNew_on_Oout hm]; dsimp only [extOut, scale_η]
        rw [hrn, euc4ToEuc2Prod_euc2ProdToEuc4, smoothClamp2DR_eq_self (by norm_num) hz.2.le]
      have hval : extNew (x.1, v.1) = G.framing (x, ⟨η • v.1, hηv_mem v⟩) := by
        rw [hextNew_out_PG x v.1 hx, hclamp_v v, G.extMap_eq x ⟨η • v.1, hηv_mem v⟩]
      let scaleCLM : Euc4 ≃L[ℝ] Euc4 :=
        ({ toFun := scale_η
           invFun := fun z => euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, η⁻¹ • (euc4ToEuc2Prod z).2)
           left_inv := fun z => by
             dsimp only [scale_η]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, inv_mul_cancel₀ hη0.ne', one_smul,
               euc2ProdToEuc4_euc4ToEuc2Prod]
           right_inv := fun z => by
             dsimp only [scale_η]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, mul_inv_cancel₀ hη0.ne', one_smul,
               euc2ProdToEuc4_euc4ToEuc2Prod]
           map_add' := fun a b => by
             dsimp only [scale_η]; ext i; fin_cases i <;> simp [euc2ProdToEuc4, euc4ToEuc2Prod] <;> ring
           map_smul' := fun r a => by
             dsimp only [scale_η]; ext i; fin_cases i <;> simp [euc2ProdToEuc4, euc4ToEuc2Prod] <;> ring } :
          Euc4 ≃ₗ[ℝ] Euc4).toContinuousLinearEquiv
      have hscale_eq : scale_η = scaleCLM := rfl
      have hsz₀ : scale_η z₀ = euc2ProdToEuc4 (sphereLocalCoord4D x, η • v.1) := by
        dsimp only [scale_η, z₀]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      let c := chartAt Euc4 (G.framing (x, ⟨η • v.1, hηv_mem v⟩))
      have hG_diff : DifferentiableAt ℝ (c ∘ annularSphereLocalFramedMap4D G x) (scale_η z₀) := by
        have hpt : annularSphereLocalFramedMap4D G x (scale_η z₀) = G.framing (x, ⟨η • v.1, hηv_mem v⟩) := by
          rw [hsz₀]; dsimp only [annularSphereLocalFramedMap4D, annularLocalFramedMap4D]
          rw [euc4ToEuc2Prod_euc2ProdToEuc4, sphereLocalParam4D_apply_coord]
          dsimp only; exact G.extMap_eq x ⟨η • v.1, hηv_mem v⟩
        exact (contMDiffAt_iff_contDiffAt.mp <|
          ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            (c.open_source.mem_nhds (hpt.symm ▸ mem_chart_source _ _))).comp (scale_η z₀)
              (contMDiff_annularSphereLocalFramedMap4D G x).contMDiffAt).differentiableAt (by simp)
      have hG_diff' : DifferentiableAt ℝ (c ∘ annularSphereLocalFramedMap4D G x) (scaleCLM z₀) := hG_diff
      have hsz₀' : scaleCLM z₀ = euc2ProdToEuc4 (sphereLocalCoord4D x, η • v.1) := hsz₀
      rw [hval, (hEv.fun_comp c).fderiv_eq, hscale_eq]
      change Function.Bijective (fderiv ℝ ((c ∘ annularSphereLocalFramedMap4D G x) ∘ scaleCLM) z₀)
      rw [fderiv_comp z₀ hG_diff' scaleCLM.differentiableAt, hsz₀', scaleCLM.hasFDerivAt.fderiv]
      exact (hG_bij x ⟨η • v.1, hηv_mem v⟩).comp scaleCLM.bijective
  let G' : AnnularCInfFramedSphere M ∅ :=
    { framing := ⟨fun p => extNew (p.1.1, p.2.1),
        (hextNew_sm.continuousOn.comp_continuous
          ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
          (fun p => mem_annularSphereDomain_of_sphere p.1 p.2.1))⟩
      disjoint_K := Set.disjoint_empty _
      locally_injective := locally_injective_of_bij_fderiv_annularSphere_A7 hextNew_sm hExtReg
      extMap := extNew
      contMDiffOn_extMap := hextNew_sm
      extMap_eq := fun _ _ => rfl }
  refine ⟨G', hExtReg, fun p hp v => hextNew_on_PG p hp v.1, fun x v hx => ?_, fun x hx => ?_, ?_, fun x hx => ?_⟩
  · change extNew (x.1, v.1) = _
    rw [hextNew_out_PG x v.1 hx, hclamp_v v, G.extMap_eq x ⟨η • v.1, hηv_mem v⟩]
  · change extNew (x.1, 0) = G.core x
    rw [hextNew_out_PG x 0 hx, smoothClamp2DR_eq_self (by norm_num) (by simp; norm_num), smul_zero]
    exact G.extMap_eq x ⟨0, mem_closedBall_self zero_le_one⟩
  · rintro _ ⟨⟨x, v⟩, rfl⟩
    by_cases hx : x.1 ∈ Ψ_S '' P_G
    · rcases hx with ⟨p, hp, hpeq⟩
      right; change extNew (x.1, v.1) ∈ S_img
      rw [← hpeq, hextNew_on_PG p hp v.1]
      exact hfmv_img _ (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hp.1)
        (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hp.2)
        (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp v.2)
    · left; change extNew (x.1, v.1) ∈ Set.range G.framing
      rw [hextNew_out_PG x v.1 hx, hclamp_v v, G.extMap_eq x ⟨η • v.1, hηv_mem v⟩]
      exact ⟨(x, ⟨η • v.1, hηv_mem v⟩), rfl⟩
  · have hopen : IsOpen {u : Euc 2 | sphereLocalParam4D x u ∉ Ψ_S '' P_G} :=
      hK_cl.isOpen_compl.preimage (contDiff_sphereLocalParam4D_A7 x).continuous
    have hu0 : sphereLocalCoord4D x ∈ {u : Euc 2 | sphereLocalParam4D x u ∉ Ψ_S '' P_G} := by
      change sphereLocalParam4D x (sphereLocalCoord4D x) ∉ Ψ_S '' P_G
      rw [sphereLocalParam4D_apply_coord]; exact hx
    filter_upwards [hopen.mem_nhds hu0] with u hu
    have hS := sphereLocalParam4D_mem_sphere x u
    have hne := sphereLocalParam4D_ne_zero x u
    have hrn : radNorm (sphereLocalParam4D x u) = sphereLocalParam4D x u := radNorm_eq_self_of_sphere_m3b ⟨_, hS⟩
    have hm : (sphereLocalParam4D x u, (0 : Euc 2)) ∈ O_out :=
      ⟨⟨hne, by change radNorm _ ∉ Ψ_S '' P_G; rw [hrn]; exact hu⟩, trivial⟩
    change extNew (sphereLocalParam4D x u, 0) = G.extMap (sphereLocalParam4D x u, 0)
    rw [hextNew_on_Oout hm]; dsimp only [extOut]
    rw [hrn, smoothClamp2DR_eq_self (by norm_num) (by simp; norm_num), smul_zero]

set_option maxHeartbeats 1200000 in
/-- **Single Dual Whitney Move on an `AnnularCInfFramedSphere` (`exists_dual_whitney_move_patch_A7`)**:
Executes `whitneyMove_framed_sheared_patch` DIRECTLY on `W.Ψ_W` (preserving `W.r_top` with zero gap!)
and replaces the patch `Ψ_S '' P_G` on `G` via `replaceAnnularSphereByMovedPatch4D_A7`.
The moved core avoids **100% of `K_other ∪ S_bot`** on `Ψ_S '' P_G`, agrees identically with `G.core`
(and its local germ!) outside `Ψ_S '' P_G`, and keeps `Set.range G'.framing ⊆ Set.range G.framing ∪
W.Ψ_W '' Metric.thickening W.r_W parabLens4D`! -/
theorem exists_dual_whitney_move_patch_A7
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {ρ_c : ℝ} {Φ_col : Euc4 → M}
    (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_bij : ∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z))
    (W : WhitneyDiscCore_A7 ρ_c Φ_col)
    (G : AnnularCInfFramedSphere M ∅)
    (hG_bij : ∀ (x : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (G.framing (x, v)) ∘ annularSphereLocalFramedMap4D G x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))))
    (p_north : SphereS2) (φ_2d : Euc 2 ≃ₜ Euc 2)
    (hφ_cd : ContDiff ℝ ∞ φ_2d) (hφ_inv_cd : ContDiff ℝ ∞ φ_2d.symm)
    {r_patch : ℝ} (hrpatch : 0 < r_patch)
    (hG_match : ∀ t s : ℝ, |s| ≤ 1 + min (ρ_c / 4) r_patch → |t| < min (ρ_c / 4) r_patch →
      G.core ⟨sphereReflectTo p_north (sphereS2HemispherePlus (φ_2d (WithLp.toLp 2 ![t, s]))),
        sphereReflectTo_mem_sphere p_north (sphereS2HemispherePlus_mem_sphere _)⟩ =
      Φ_col (parabSheetG (WithLp.toLp 2 ![t, s])))
    {K_other S_bot : Set M} (hKother_cl : IsClosed K_other) (hSbot_cl : IsClosed S_bot)
    (hKother_disj_W : Disjoint (W.wCore '' parabLens2D) K_other)
    (hSbot_disj_Wint : Disjoint (W.wCore '' parabLensInt2D) S_bot)
    (hSbot_col : ∀ z ∈ Metric.thickening ρ_c parabLensBdry4D, Φ_col z ∈ S_bot → ∃ q : Euc 2, z = parabSheetF q)
    (hΦ_F_in_Sbot : ∀ s t : ℝ, |s| ≤ 1 + ρ_c / 4 → |t| < ρ_c / 4 →
      Φ_col (parabSheetF (WithLp.toLp 2 ![s, t])) ∈ S_bot) :
    let Ψ_S : Euc 2 → Euc 3 := fun p => sphereReflectTo p_north (sphereS2HemispherePlus (φ_2d p))
    ∃ (t_0 s_0 : ℝ) (G' : AnnularCInfFramedSphere M ∅),
      0 < t_0 ∧ t_0 < r_patch ∧ 1 < s_0 ∧ s_0 - 1 < r_patch ∧
      (∀ (x : SphereS2) (v : ClosedD2), Function.Bijective
        (fderiv ℝ (chartAt Euc4 (G'.framing (x, v)) ∘ annularSphereLocalFramedMap4D G' x)
          (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)))) ∧
      (∀ p : Euc 2, |p 0| ≤ t_0 → |p 1| ≤ s_0 →
        G'.core ⟨Ψ_S p, sphereReflectTo_mem_sphere p_north (sphereS2HemispherePlus_mem_sphere _)⟩ ∉ K_other ∪ S_bot) ∧
      (∀ x : SphereS2, x.1 ∉ Ψ_S '' {p : Euc 2 | |p 0| ≤ t_0 ∧ |p 1| ≤ s_0} → G'.core x = G.core x) ∧
      Set.range G'.framing ⊆ Set.range G.framing ∪ W.Ψ_W '' Metric.thickening W.r_W parabLens4D ∧
      (∀ x : SphereS2, x.1 ∉ Ψ_S '' {p : Euc 2 | |p 0| ≤ t_0 ∧ |p 1| ≤ s_0} →
        annularSphereLocalCoreMap4D G' x =ᶠ[𝓝 (sphereLocalCoord4D x)] annularSphereLocalCoreMap4D G x) := by
  classical
  let Ψ_S : Euc 2 → Euc 3 := fun p => sphereReflectTo p_north (sphereS2HemispherePlus (φ_2d p))
  have hrtop_lt_ρc : W.r_top < ρ_c / 4 := by
    have h1 := W.hrtop_le
    have h2 := W.hrW_lt
    linarith
  obtain ⟨Φ_inv, hΦim_open, hΦinv_sm, hΦinv_left, hΦinv_right, _⟩ :=
    exists_smooth_inverse_of_injOn_immersion Metric.isOpen_thickening hΦ_sm hΦ_bij hΦ_inj
  let V_F : Set Euc4 := {z ∈ Metric.thickening ρ_c parabLensBdry4D | |z 1| < 1 + W.r_top / 8 ∧ |z 3| < W.r_top / 8}
  have hVF_open : IsOpen V_F :=
    Metric.isOpen_thickening.inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const).inter
        (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.abs continuous_const))
  let U_F_open : Set M := Φ_col '' V_F
  have hUF_open : IsOpen U_F_open := by
    have hEq : U_F_open = (Φ_col '' Metric.thickening ρ_c parabLensBdry4D) ∩ Φ_inv ⁻¹' V_F := by
      ext y; constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨⟨z, hz.1, rfl⟩, by rw [Set.mem_preimage, hΦinv_left z hz.1]; exact hz⟩
      · rintro ⟨hy, hinv⟩
        exact ⟨Φ_inv y, hinv, hΦinv_right y hy⟩
    rw [hEq]; exact hΦinv_sm.continuousOn.isOpen_inter_preimage hΦim_open hVF_open
  let K_disj : Set M := K_other ∪ (S_bot \ U_F_open)
  have hKdisj_cl : IsClosed K_disj := hKother_cl.union (hSbot_cl.inter hUF_open.isClosed_compl)
  have hKdisj_W : ∀ p ∈ parabLens2D, W.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) ∉ K_disj := by
    intro p hpL hm
    rcases hm with hK | ⟨hS, hNotUF⟩
    · exact Set.disjoint_left.mp hKother_disj_W ⟨p, hpL, rfl⟩ hK
    · by_cases hpInt : p ∈ parabLensInt2D
      · exact Set.disjoint_left.mp hSbot_disj_Wint ⟨p, hpInt, rfl⟩ hS
      · have hz_bdry : WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] ∈ parabLensBdry4D := by
          refine ⟨rfl, rfl, hpL.1, ?_⟩
          by_contra hnot; push Not at hnot
          have h1 : p 0 ^ 2 - 1 < p 1 := lt_of_le_of_ne hpL.2.1 (Ne.symm hnot.1)
          have h2 : p 1 < 1 - p 0 ^ 2 := lt_of_le_of_ne hpL.2.2 hnot.2
          have h0 : |p 0| < 1 := by
            have : p 0 ^ 2 < 1 := by linarith
            rw [← sq_abs] at this; nlinarith [abs_nonneg (p 0)]
          exact hpInt ⟨h0, h1, h2⟩
        have hΨ_eq : W.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) =
            Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) := by
          rw [W.eq_topTwist_near_bdry _ (Metric.self_subset_thickening W.hrtop_pos _ hz_bdry),
            topTwistDiffeo_fixes_parabLensBdry4D W.m hz_bdry]
        apply hNotUF
        rw [hΨ_eq]
        refine ⟨WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0],
          ⟨Metric.self_subset_thickening hρc0 _ hz_bdry, ?_, ?_⟩, rfl⟩
        · change |p 0| < 1 + W.r_top / 8; linarith [hpL.1, W.hrtop_pos]
        · change |(0 : ℝ)| < W.r_top / 8; rw [abs_zero]; linarith [W.hrtop_pos]
  have hF_disj_int : ∀ p ∈ parabLensInt2D, ∀ q : Euc 2, |q 0| ≤ 1 + W.r_top / 8 → |q 1| ≤ W.r_top / 8 →
      W.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) ≠ Φ_col (parabSheetF q) := by
    intro p hpInt q hq0 hq1 hEq
    have hq_eq : q = WithLp.toLp 2 ![q 0, q 1] := by ext i; fin_cases i <;> rfl
    have hmem : Φ_col (parabSheetF q) ∈ S_bot := by
      rw [hq_eq]
      exact hΦ_F_in_Sbot (q 0) (q 1) (by linarith) (by linarith)
    have hEq' : W.wCore p = Φ_col (parabSheetF q) := hEq
    exact Set.disjoint_left.mp hSbot_disj_Wint ⟨p, hpInt, rfl⟩ (hEq' ▸ hmem)
  -- Enumerate finite self-double points of `W.wCore` to call `exists_env_thickening_for_whitney_move`!
  let DP := {pq : Euc 2 × Euc 2 | pq.1 ∈ parabLens2D ∧ pq.2 ∈ parabLens2D ∧ pq.1 ≠ pq.2 ∧
    W.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), pq.1 0, pq.1 1, 0]) = W.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), pq.2 0, pq.2 1, 0])}
  have hDP_fin : DP.Finite := W.core_finite_dp
  let _ : Fintype DP := hDP_fin.fintype
  let m_dp : ℕ := Fintype.card DP
  let e_dp : Fin m_dp ≃ DP := (Fintype.equivFin DP).symm
  let a_dp : Fin m_dp → Euc 2 := fun r => (e_dp r).1.1
  let b_dp : Fin m_dp → Euc 2 := fun r => (e_dp r).1.2
  obtain ⟨ρ_env, hρenv_pos, hρenv_le, hρenv_disj, hρenv_F, _, _⟩ :=
    exists_env_thickening_for_whitney_move (N_ext := 0) (m_ext := 0) (m_dp := m_dp)
      hρc0 hρc1 W.hrW_pos W.hrtop_pos W.hrtop_le hrtop_lt_ρc
      hΦ_inj W.contMDiffOn_Ψ W.bij_fderiv_Ψ W.eq_topTwist_near_bdry
      hKdisj_cl hKdisj_W hF_disj_int
      (extSurf := Fin.elim0) (fun j => j.elim0)
      (extDom := Fin.elim0) (fun j => j.elim0)
      (j_ext := Fin.elim0) (p_ext := Fin.elim0) (y_ext := Fin.elim0)
      (r_loc_ext := Fin.elim0) (r_y_ext := Fin.elim0)
      (fun k => k.elim0) (fun k => k.elim0) (fun j => j.elim0)
      (a_dp := a_dp) (b_dp := b_dp) (r_a := fun _ => 1) (r_b := fun _ => 1)
      (fun _ => zero_lt_one) (fun _ => zero_lt_one)
      (fun p hp q hq hpq hEq => ⟨e_dp.symm ⟨(p, q), ⟨hp, hq, hpq, hEq⟩⟩,
        Or.inl ⟨by simp [a_dp], by simp [b_dp]⟩⟩)
  -- Choose patch & move parameters `(t_0, s_0, δ_mv, ε_max)` cleanly inside `min (r_patch, ρ_c/8, W.r_top/64, ρ_env/64)`!
  let μ : ℝ := min (min (r_patch / 2) (ρ_c / 8)) (min (W.r_top / 64) (ρ_env / 64))
  have hμ_pos : 0 < μ := lt_min (lt_min (half_pos hrpatch) (div_pos hρc0 (by norm_num)))
    (lt_min (div_pos W.hrtop_pos (by norm_num)) (div_pos hρenv_pos (by norm_num)))
  have hμ_rpatch : μ < r_patch := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hrpatch)
  have hμ_ρc : μ ≤ ρ_c / 8 := (min_le_left _ _).trans (min_le_right _ _)
  have hμ_rtop : μ ≤ W.r_top / 64 := (min_le_right _ _).trans (min_le_left _ _)
  have hμ_ρenv : μ ≤ ρ_env / 64 := (min_le_right _ _).trans (min_le_right _ _)
  have hμ_lt1 : μ < 1 := by linarith [hμ_ρc, hρc1]
  let t_0 : ℝ := μ
  let s_0 : ℝ := 1 + μ
  let δ_mv : ℝ := μ
  let ε_max : ℝ := μ / 4
  let ε_fun : ℝ → ℝ := fun _ => μ / 4
  have hs0_sq : s_0 ^ 2 - 1 < 3 * μ := by dsimp [s_0]; nlinarith
  have hsize_rtop : t_0 + (s_0 - 1) + (s_0 ^ 2 - 1) < W.r_top / 4 := by dsimp [t_0, s_0]; linarith
  have hsize_ρenv : t_0 + 4 * δ_mv + (s_0 - 1) + (s_0 ^ 2 - 1) < (2 * ρ_env) / 2 := by
    dsimp [t_0, s_0, δ_mv]; linarith
  have hsize_rW : t_0 + 4 * δ_mv + (s_0 - 1) + (s_0 ^ 2 - 1) < W.r_W / 2 := by
    linarith [hsize_ρenv, hρenv_le]
  -- Prepare framed strip `f_B` on `G`
  have hφ_bij : ∀ q, Function.Bijective (fderiv ℝ φ_2d q) := stage3_strip_base_diffeo_regular φ_2d hφ_cd hφ_inv_cd
  have hG_reg := annular_sphere_stereo_framing_regular_A7 G hG_bij p_north false φ_2d hφ_cd hφ_bij
  have hflipF : ∀ u : Euc 2, flipEuc2 false u = u := fun u => by ext i; fin_cases i <;> simp [flipEuc2]
  let f_B : Euc4 → M := fun z => G.extMap (Ψ_S (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  have hfB_eq_reg : f_B = fun z =>
      G.extMap (sphereReflectTo p_north (sphereS2HemispherePlus (flipEuc2 false (φ_2d (euc4ToEuc2Prod z).1))),
        (euc4ToEuc2Prod z).2) := by
    funext z; simp [f_B, Ψ_S, hflipF]
  let U_B : Set Euc4 := {z : Euc4 | ‖(euc4ToEuc2Prod z).2‖ < 1}
  have hUB_open : IsOpen U_B := isOpen_lt (continuous_snd.comp continuous_euc4ToEuc2Prod).norm continuous_const
  have hfB_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ f_B U_B := by
    rw [hfB_eq_reg]; exact hG_reg.1.contMDiffOn
  have hfB_bij : ∀ z ∈ U_B, Function.Bijective (fderiv ℝ (chartAt Euc4 (f_B z) ∘ f_B) z) := fun z hz => by
    rw [hfB_eq_reg]
    have h1 := hG_reg.2 (euc4ToEuc2Prod z).1 (euc4ToEuc2Prod z).2 (le_of_lt hz)
    simpa [euc2ProdToEuc4_euc4ToEuc2Prod] using h1
  have hPG_sub_UB : {z : Euc4 | |z 0| ≤ t_0 ∧ |z 1| ≤ s_0 ∧ z 2 = 0 ∧ z 3 = 0} ⊆ U_B := by
    intro z ⟨_, _, h2, h3⟩
    have h0 : (euc4ToEuc2Prod z).2 = 0 := by ext i; fin_cases i <;> simp [euc4ToEuc2Prod, h2, h3]
    change ‖(euc4ToEuc2Prod z).2‖ < 1; rw [h0, norm_zero]; exact zero_lt_one
  have hfB_core : ∀ t s : ℝ, |t| ≤ t_0 → |s| ≤ s_0 →
      f_B (WithLp.toLp 2 ![t, s, (0 : ℝ), 0]) = Φ_col (parabSheetG (WithLp.toLp 2 ![t, s])) := fun t s ht hs => by
    have h0 : (WithLp.toLp 2 ![t, s, (0 : ℝ), 0] : Euc4) = euc2ProdToEuc4 (WithLp.toLp 2 ![t, s], 0) := by
      ext i; fin_cases i <;> rfl
    dsimp only [f_B]; rw [h0, euc4ToEuc2Prod_euc2ProdToEuc4]
    have h1 := G.extMap_eq ⟨Ψ_S (WithLp.toLp 2 ![t, s]), sphereReflectTo_mem_sphere p_north (sphereS2HemispherePlus_mem_sphere _)⟩
      ⟨0, mem_closedBall_self zero_le_one⟩
    rw [h1]
    exact hG_match t s (hs.trans (by dsimp [s_0]; linarith [le_min (by linarith [hμ_ρc] : μ ≤ ρ_c / 4) hμ_rpatch.le]))
      (ht.trans_lt (lt_min (by linarith [hμ_ρc] : μ < ρ_c / 4) hμ_rpatch))
  obtain ⟨η, U_P, U_col, f_moved, hη0, hη1, hUP_open, hPG_sub_UP, hUcol_open, hbdy_sub_Ucol,
      hfmv_sm, hfmv_bij, hfmv_core, hfmv_col, hfmv_img, _⟩ :=
    whitneyMove_framed_sheared_patch (t_0 := t_0) (s_0 := s_0) (δ_mv := δ_mv) (ε_max := ε_max) (ε_fun := ε_fun)
      hρc0 hρc1 W.hrW_pos W.hrtop_pos W.hrtop_le hrtop_lt_ρc
      hΦ_sm hΦ_inj hΦ_bij W.contMDiffOn_Ψ W.bij_fderiv_Ψ W.eq_topTwist_near_bdry
      hμ_pos (by dsimp [s_0]; linarith) hμ_pos (by dsimp [ε_max]; positivity)
      (by dsimp [ε_max, t_0]; linarith) (by dsimp [δ_mv, s_0]; nlinarith)
      hsize_rtop hsize_rW contDiff_const (fun _ => by dsimp [ε_fun]; positivity) (fun _ => le_rfl)
      hUB_open hfB_sm hfB_bij hPG_sub_UB hfB_core
  have hfmv_col' : ∀ z : Euc4, (euc4ToEuc2Prod z).1 ∈ U_P ∩ U_col →
      f_moved z = G.extMap (sphereReflectTo p_north (sphereS2HemispherePlus (φ_2d (euc4ToEuc2Prod z).1)),
        η • smoothClamp2DR (3 / 2) (euc4ToEuc2Prod z).2) := fun z hz => by
    rw [hfmv_col z hz]; dsimp only [f_B, Ψ_S]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  obtain ⟨G', hG'_bij, hG'_PG, _, hG'_out_core, hG'_range, hG'_germ⟩ :=
    replaceAnnularSphereByMovedPatch4D_A7 G hG_bij p_north φ_2d hφ_cd hφ_inv_cd
      hμ_pos (by dsimp [s_0]; linarith) hη0 hη1 hUP_open hPG_sub_UP hUcol_open hbdy_sub_Ucol
      hfmv_sm hfmv_col' hfmv_bij hfmv_img
  refine ⟨t_0, s_0, G', hμ_pos, hμ_rpatch, by dsimp [s_0]; linarith, by dsimp [s_0]; linarith,
    hG'_bij, ?_, hG'_out_core, hG'_range, hG'_germ⟩
  intro p hp0 hp1 hmem
  have hcore_eq : G'.core ⟨Ψ_S p, sphereReflectTo_mem_sphere p_north (sphereS2HemispherePlus_mem_sphere _)⟩ =
      W.Ψ_W (whitneyMovedCoreVar δ_mv ε_fun p) := by
    have h1 := hG'_PG p ⟨hp0, hp1⟩ ⟨0, mem_closedBall_self zero_le_one⟩
    have h0 : euc2ProdToEuc4 (p, (0 : Euc 2)) = WithLp.toLp 2 ![p 0, p 1, (0 : ℝ), 0] := by
      ext i; fin_cases i <;> rfl
    have hp_re : WithLp.toLp 2 ![p 0, p 1] = p := by ext i; fin_cases i <;> rfl
    change G'.framing (_, ⟨0, _⟩) = _
    rw [h1, h0, hfmv_core (p 0) (p 1) hp0 hp1, hp_re]
  rw [hcore_eq] at hmem
  have hmv_th : whitneyMovedCoreVar δ_mv ε_fun p ∈ Metric.thickening ρ_env parabLens4D := by
    have h := whitneyMovedCoreVar_mem_thickening (δ := δ_mv) (r_W := 2 * ρ_env) (t_0 := t_0) (s_0 := s_0)
      (ε_fun := ε_fun) hμ_pos hμ_pos
      (by dsimp [s_0]; linarith) (fun _ => by dsimp [ε_fun]; positivity) hsize_ρenv hp0 hp1
    simpa [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using h
  rcases hmem with hK | hS
  · exact Set.disjoint_left.mp hρenv_disj ⟨_, hmv_th, rfl⟩ (Or.inl hK)
  · by_cases hUF : W.Ψ_W (whitneyMovedCoreVar δ_mv ε_fun p) ∈ U_F_open
    · rcases hUF with ⟨z', ⟨hz'_th, hz'1, hz'3⟩, hz'Eq⟩
      obtain ⟨q, rfl⟩ := hSbot_col z' hz'_th (hz'Eq.symm ▸ hS)
      have hq0 : |q 0| ≤ 1 + W.r_top / 8 := le_of_lt hz'1
      have hq1 : |q 1| ≤ W.r_top / 8 := le_of_lt hz'3
      have hEq_z := hρenv_F _ hmv_th q hq0 hq1 hz'Eq.symm
      exact whitneyMovedCoreVar_ne_parabSheetF hμ_pos (fun _ => by positivity) p q hEq_z
    · exact Set.disjoint_left.mp hρenv_disj ⟨_, hmv_th, rfl⟩ (Or.inr ⟨hS, hUF⟩)

set_option maxHeartbeats 1200000 in
/-- **Finite Disjoint-Patch Sequential Dual Whitney Moves (`exists_dual_whitney_move_finite_patches_A7`)**:
Applies `exists_dual_whitney_move_patch_A7` sequentially across `m : ℕ` pairwise-disjoint target
patches on ONE `AnnularCInfFramedSphere M ∅`, eliminating all `m` excess pairs while keeping
`G.core` (and its local germ!) identically fixed outside the `m` patches! -/
theorem exists_dual_whitney_move_finite_patches_A7
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (G : AnnularCInfFramedSphere M ∅)
    (hG_bij : ∀ (x : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (G.framing (x, v)) ∘ annularSphereLocalFramedMap4D G x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))))
    {m : ℕ}
    (ρ_c : Fin m → ℝ) (Φ_col : Fin m → Euc4 → M)
    (hρc0 : ∀ k, 0 < ρ_c k) (hρc1 : ∀ k, ρ_c k < 1 / 4)
    (hΦ_sm : ∀ k, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ_col k) (Metric.thickening (ρ_c k) parabLensBdry4D))
    (hΦ_inj : ∀ k, Set.InjOn (Φ_col k) (Metric.thickening (ρ_c k) parabLensBdry4D))
    (hΦ_bij : ∀ k, ∀ z ∈ Metric.thickening (ρ_c k) parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col k z) ∘ Φ_col k) z))
    (W : ∀ k : Fin m, WhitneyDiscCore_A7 (ρ_c k) (Φ_col k))
    (p_north : Fin m → SphereS2) (φ_2d : Fin m → (Euc 2 ≃ₜ Euc 2))
    (hφ_cd : ∀ k, ContDiff ℝ ∞ (φ_2d k)) (hφ_inv_cd : ∀ k, ContDiff ℝ ∞ (φ_2d k).symm)
    (r_patch : Fin m → ℝ) (hrpatch : ∀ k, 0 < r_patch k)
    (hG_match : ∀ k, ∀ t s : ℝ, |s| ≤ 1 + min (ρ_c k / 4) (r_patch k) → |t| < min (ρ_c k / 4) (r_patch k) →
      G.core ⟨sphereReflectTo (p_north k) (sphereS2HemispherePlus (φ_2d k (WithLp.toLp 2 ![t, s]))),
        sphereReflectTo_mem_sphere (p_north k) (sphereS2HemispherePlus_mem_sphere _)⟩ =
      Φ_col k (parabSheetG (WithLp.toLp 2 ![t, s])))
    (hpatch_disj : Pairwise (Disjoint on fun k : Fin m =>
      (fun p : Euc 2 => sphereReflectTo (p_north k) (sphereS2HemispherePlus (φ_2d k p))) ''
        {p : Euc 2 | |p 0| ≤ r_patch k ∧ |p 1| ≤ 1 + r_patch k}))
    (K_other S_bot : Fin m → Set M)
    (hKother_cl : ∀ k, IsClosed (K_other k)) (hSbot_cl : ∀ k, IsClosed (S_bot k))
    (hKother_disj_W : ∀ k, Disjoint ((W k).wCore '' parabLens2D) (K_other k))
    (hSbot_disj_Wint : ∀ k, Disjoint ((W k).wCore '' parabLensInt2D) (S_bot k))
    (hSbot_col : ∀ k, ∀ z ∈ Metric.thickening (ρ_c k) parabLensBdry4D, Φ_col k z ∈ S_bot k → ∃ q : Euc 2, z = parabSheetF q)
    (hΦ_F_in_Sbot : ∀ k, ∀ s t : ℝ, |s| ≤ 1 + ρ_c k / 4 → |t| < ρ_c k / 4 →
      Φ_col k (parabSheetF (WithLp.toLp 2 ![s, t])) ∈ S_bot k) :
    let Ψ_S : Fin m → Euc 2 → Euc 3 := fun k p => sphereReflectTo (p_north k) (sphereS2HemispherePlus (φ_2d k p))
    ∃ (t_0 s_0 : Fin m → ℝ) (G' : AnnularCInfFramedSphere M ∅),
      (∀ k, 0 < t_0 k ∧ t_0 k < r_patch k ∧ 1 < s_0 k ∧ s_0 k - 1 < r_patch k) ∧
      (∀ (x : SphereS2) (v : ClosedD2), Function.Bijective
        (fderiv ℝ (chartAt Euc4 (G'.framing (x, v)) ∘ annularSphereLocalFramedMap4D G' x)
          (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)))) ∧
      (∀ k (p : Euc 2), |p 0| ≤ t_0 k → |p 1| ≤ s_0 k →
        G'.core ⟨Ψ_S k p, sphereReflectTo_mem_sphere (p_north k) (sphereS2HemispherePlus_mem_sphere _)⟩ ∉
          K_other k ∪ S_bot k) ∧
      (∀ x : SphereS2, (∀ k : Fin m, x.1 ∉ Ψ_S k '' {p : Euc 2 | |p 0| ≤ t_0 k ∧ |p 1| ≤ s_0 k}) →
        G'.core x = G.core x) ∧
      Set.range G'.framing ⊆ Set.range G.framing ∪ ⋃ k : Fin m, (W k).Ψ_W '' Metric.thickening (W k).r_W parabLens4D ∧
      (∀ x : SphereS2, (∀ k : Fin m, x.1 ∉ Ψ_S k '' {p : Euc 2 | |p 0| ≤ t_0 k ∧ |p 1| ≤ s_0 k}) →
        annularSphereLocalCoreMap4D G' x =ᶠ[𝓝 (sphereLocalCoord4D x)] annularSphereLocalCoreMap4D G x) := by
  classical
  let Ψ_S : Fin m → Euc 2 → Euc 3 := fun k p => sphereReflectTo (p_north k) (sphereS2HemispherePlus (φ_2d k p))
  let P_bd : Fin m → Set (Euc 3) := fun k => Ψ_S k '' {p : Euc 2 | |p 0| ≤ r_patch k ∧ |p 1| ≤ 1 + r_patch k}
  have hind : ∀ n : ℕ, (hn : n ≤ m) →
      ∃ (t_0 s_0 : Fin n → ℝ) (Gn : AnnularCInfFramedSphere M ∅),
        (∀ k : Fin n, 0 < t_0 k ∧ t_0 k < r_patch ⟨k.1, lt_of_lt_of_le k.2 hn⟩ ∧
          1 < s_0 k ∧ s_0 k - 1 < r_patch ⟨k.1, lt_of_lt_of_le k.2 hn⟩) ∧
        (∀ (x : SphereS2) (v : ClosedD2), Function.Bijective
          (fderiv ℝ (chartAt Euc4 (Gn.framing (x, v)) ∘ annularSphereLocalFramedMap4D Gn x)
            (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)))) ∧
        (∀ k : Fin n, ∀ p : Euc 2, |p 0| ≤ t_0 k → |p 1| ≤ s_0 k →
          Gn.core ⟨Ψ_S ⟨k.1, lt_of_lt_of_le k.2 hn⟩ p,
            sphereReflectTo_mem_sphere _ (sphereS2HemispherePlus_mem_sphere _)⟩ ∉
            K_other ⟨k.1, lt_of_lt_of_le k.2 hn⟩ ∪ S_bot ⟨k.1, lt_of_lt_of_le k.2 hn⟩) ∧
        (∀ x : SphereS2, (∀ k : Fin n, x.1 ∉ Ψ_S ⟨k.1, lt_of_lt_of_le k.2 hn⟩ ''
            {p : Euc 2 | |p 0| ≤ t_0 k ∧ |p 1| ≤ s_0 k}) → Gn.core x = G.core x) ∧
        Set.range Gn.framing ⊆ Set.range G.framing ∪
          ⋃ k : Fin n, (W ⟨k.1, lt_of_lt_of_le k.2 hn⟩).Ψ_W ''
            Metric.thickening (W ⟨k.1, lt_of_lt_of_le k.2 hn⟩).r_W parabLens4D ∧
        (∀ x : SphereS2, (∀ k : Fin n, x.1 ∉ Ψ_S ⟨k.1, lt_of_lt_of_le k.2 hn⟩ ''
            {p : Euc 2 | |p 0| ≤ t_0 k ∧ |p 1| ≤ s_0 k}) →
          annularSphereLocalCoreMap4D Gn x =ᶠ[𝓝 (sphereLocalCoord4D x)] annularSphereLocalCoreMap4D G x) := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨Fin.elim0, Fin.elim0, G, fun k => k.elim0, hG_bij, fun k => k.elim0,
        fun _ _ => rfl, Set.subset_union_left, fun _ _ => Filter.EventuallyEq.rfl⟩
    | succ n ih =>
      intro hn
      have hn_le : n ≤ m := Nat.le_of_succ_le hn
      obtain ⟨t_prev, s_prev, Gn, hbd_prev, hGn_bij, hGn_avoid, hGn_out, hGn_rng, hGn_germ⟩ := ih hn_le
      let k₀ : Fin m := ⟨n, hn⟩
      have hGn_match : ∀ t s : ℝ, |s| ≤ 1 + min (ρ_c k₀ / 4) (r_patch k₀) → |t| < min (ρ_c k₀ / 4) (r_patch k₀) →
          Gn.core ⟨Ψ_S k₀ (WithLp.toLp 2 ![t, s]),
            sphereReflectTo_mem_sphere (p_north k₀) (sphereS2HemispherePlus_mem_sphere _)⟩ =
          Φ_col k₀ (parabSheetG (WithLp.toLp 2 ![t, s])) := by
        intro t s hs ht
        have hmem_k0 : Ψ_S k₀ (WithLp.toLp 2 ![t, s]) ∈ P_bd k₀ :=
          ⟨WithLp.toLp 2 ![t, s], ⟨(ht.trans_le (min_le_right _ _)).le, hs.trans (by linarith [min_le_right (ρ_c k₀ / 4) (r_patch k₀)])⟩, rfl⟩
        rw [hGn_out _ fun j hj => ?_]
        · exact hG_match k₀ t s hs ht
        · rcases hj with ⟨q, hq, hqEq⟩
          have hj_ne : (⟨j.1, lt_of_lt_of_le j.2 hn_le⟩ : Fin m) ≠ k₀ := fun h => Nat.ne_of_lt j.2 (congrArg Fin.val h)
          have hjb := hbd_prev j
          have hmem_j : Ψ_S k₀ (WithLp.toLp 2 ![t, s]) ∈ P_bd ⟨j.1, lt_of_lt_of_le j.2 hn_le⟩ :=
            ⟨q, ⟨hq.1.trans hjb.2.1.le, hq.2.trans (by linarith [hjb.2.2.2])⟩, hqEq⟩
          exact Set.disjoint_left.mp (hpatch_disj hj_ne) hmem_j hmem_k0
      obtain ⟨t_new, s_new, Gn1, ht_pos, ht_lt, hs_gt, hs_lt, hGn1_bij, hGn1_avoid, hGn1_out, hGn1_rng, hGn1_germ⟩ :=
        exists_dual_whitney_move_patch_A7 (hρc0 k₀) (hρc1 k₀) (hΦ_sm k₀) (hΦ_inj k₀) (hΦ_bij k₀)
          (W k₀) Gn hGn_bij (p_north k₀) (φ_2d k₀) (hφ_cd k₀) (hφ_inv_cd k₀) (hrpatch k₀)
          hGn_match (hKother_cl k₀) (hSbot_cl k₀) (hKother_disj_W k₀) (hSbot_disj_Wint k₀)
          (hSbot_col k₀) (hΦ_F_in_Sbot k₀)
      let t_all : Fin (n + 1) → ℝ := Fin.snoc t_prev t_new
      let s_all : Fin (n + 1) → ℝ := Fin.snoc s_prev s_new
      refine ⟨t_all, s_all, Gn1, ?_, hGn1_bij, ?_, ?_, ?_, ?_⟩
      · intro j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · simpa [t_all, s_all, k₀] using ⟨ht_pos, ht_lt, hs_gt, hs_lt⟩
        · simpa [t_all, s_all] using hbd_prev i
      · intro j p
        refine Fin.lastCases ?_ (fun i => ?_) j
        · intro hp0 hp1
          simp only [t_all, s_all, Fin.snoc_last] at hp0 hp1
          exact hGn1_avoid p hp0 hp1
        · intro hp0 hp1
          simp only [t_all, s_all, Fin.snoc_castSucc] at hp0 hp1
          have hi_ne : (⟨i.1, lt_of_lt_of_le i.2 hn_le⟩ : Fin m) ≠ k₀ := fun h => Nat.ne_of_lt i.2 (congrArg Fin.val h)
          have hib := hbd_prev i
          have hmem_i : Ψ_S ⟨i.1, lt_of_lt_of_le i.2 hn_le⟩ p ∈ P_bd ⟨i.1, lt_of_lt_of_le i.2 hn_le⟩ :=
            ⟨p, ⟨hp0.trans hib.2.1.le, hp1.trans (by linarith [hib.2.2.2])⟩, rfl⟩
          have hnot_k0 : Ψ_S ⟨i.1, lt_of_lt_of_le i.2 hn_le⟩ p ∉
              Ψ_S k₀ '' {q : Euc 2 | |q 0| ≤ t_new ∧ |q 1| ≤ s_new} := by
            rintro ⟨q, hq, hqEq⟩
            have hmem_k0 : Ψ_S ⟨i.1, lt_of_lt_of_le i.2 hn_le⟩ p ∈ P_bd k₀ :=
              ⟨q, ⟨hq.1.trans ht_lt.le, hq.2.trans (by linarith [hs_lt])⟩, hqEq⟩
            exact Set.disjoint_left.mp (hpatch_disj hi_ne) hmem_i hmem_k0
          rw [hGn1_out _ hnot_k0]
          exact hGn_avoid i p hp0 hp1
      · intro x hx
        have hx_k0 : x.1 ∉ Ψ_S k₀ '' {p : Euc 2 | |p 0| ≤ t_new ∧ |p 1| ≤ s_new} := by
          simpa [t_all, s_all, k₀] using hx (Fin.last n)
        rw [hGn1_out x hx_k0]
        exact hGn_out x (fun i => by simpa [t_all, s_all] using hx i.castSucc)
      · refine hGn1_rng.trans (Set.union_subset ?_ ?_)
        · refine hGn_rng.trans (Set.union_subset Set.subset_union_left ?_)
          intro y hy
          rcases Set.mem_iUnion.mp hy with ⟨i, hi⟩
          exact Or.inr (Set.mem_iUnion.mpr ⟨i.castSucc, hi⟩)
        · intro y hy
          exact Or.inr (Set.mem_iUnion.mpr ⟨Fin.last n, hy⟩)
      · intro x hx
        have hx_k0 : x.1 ∉ Ψ_S k₀ '' {p : Euc 2 | |p 0| ≤ t_new ∧ |p 1| ≤ s_new} := by
          simpa [t_all, s_all, k₀] using hx (Fin.last n)
        exact (hGn1_germ x hx_k0).trans (hGn_germ x (fun i => by simpa [t_all, s_all] using hx i.castSucc))
  exact hind m le_rfl

end AnnularPatchAndWhitneyMove

#print axioms locally_injective_of_bij_fderiv_annularSphere_A7
#print axioms annular_sphere_stereo_framing_regular_A7
#print axioms annular_sphere_plus_constant_sign_A7
#print axioms exists_annular_whitney_collar_on_strips_A7
#print axioms replaceAnnularSphereByMovedPatch4D_A7
#print axioms exists_dual_whitney_move_patch_A7
#print axioms exists_dual_whitney_move_finite_patches_A7

end Poincare4DModern.Outer
