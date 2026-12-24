import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_PhysicalWhitneyCircles5D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3SpherePatch4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3StripOrientation4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3MixedStripCollars4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Regularity and orientation transport for both guiding strips in annular
sphere framings. We isolate the A7 local stereographic and sign calculations
from the Whitney-move module (the latter is not needed for collar charts). -/
set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff InnerProductSpace BigOperators
open Set Metric Filter Topology Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
namespace Poincare4DModern.Outer
section AnnularSphereRegularity
private lemma manifoldTransverseSign4D_congr_nhds_S3
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {α α' β β' : Euc 2 → M} {x y : Euc 2}
    (hα : α =ᶠ[𝓝 x] α') (hβ : β =ᶠ[𝓝 y] β') :
    manifoldTransverseSign4D orient α β x y = manifoldTransverseSign4D orient α' β' x y := by
  have hαx : α x = α' x := hα.eq_of_nhds
  unfold manifoldTransverseSign4D
  rw [hαx]
  dsimp only
  congr 1
  unfold transverseSign transverseDiffMap
  have h1 : fderiv ℝ (chartAt Euc4 (α' x) ∘ α) x = fderiv ℝ (chartAt Euc4 (α' x) ∘ α') x :=
    (hα.fun_comp (chartAt Euc4 (α' x))).fderiv_eq
  have h2 : fderiv ℝ (chartAt Euc4 (α' x) ∘ β) y = fderiv ℝ (chartAt Euc4 (α' x) ∘ β') y :=
    (hβ.fun_comp (chartAt Euc4 (α' x))).fderiv_eq
  rw [h1, h2]

private def euc4ProdCLE_S3 : Euc4 ≃L[ℝ] (Euc 2 × Euc 2) :=
  ({ toFun := euc4ToEuc2Prod
     invFun := euc2ProdToEuc4
     left_inv := euc2ProdToEuc4_euc4ToEuc2Prod
     right_inv := euc4ToEuc2Prod_euc2ProdToEuc4
     map_add' := fun _ _ =>
       Prod.ext (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
     map_smul' := fun _ _ =>
       Prod.ext (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl) } :
    Euc4 ≃ₗ[ℝ] (Euc 2 × Euc 2)).toContinuousLinearEquiv

private lemma sphere_local_chart_nhd_S3 (y₀ : SphereS2) :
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

private def sphereEqTransition_S3 (u : Euc 2) : Euc 2 :=
  WithLp.toLp 2 ![u 0 / ‖u‖ ^ 2, -(u 1 / ‖u‖ ^ 2)]

private lemma sphereEqTransition_coord_S3 {y : SphereS2} (hy0 : y.1 2 < 1) (hy1 : -1 < y.1 2) :
    sphereEqTransition_S3 (sphereUPlus y) = sphereUMinus y := by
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

private lemma det_fderiv_sphereEqTransition_pos_S3 {u : Euc 2} (hu : u ≠ 0) :
    0 < LinearMap.det (fderiv ℝ sphereEqTransition_S3 u).toLinearMap := by
  have hr2 : 0 < u 0 ^ 2 + u 1 ^ 2 := by
    have hsq : u 0 ^ 2 + u 1 ^ 2 = ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    rw [hsq]; exact sq_pos_of_pos (norm_pos_iff.mpr hu)
  set r2 : ℝ := u 0 ^ 2 + u 1 ^ 2
  have hfun : sphereEqTransition_S3 = fun x : Euc 2 =>
      WithLp.toLp 2 ![x 0 / (x 0 ^ 2 + x 1 ^ 2), -(x 1 / (x 0 ^ 2 + x 1 ^ 2))] := by
    funext x; ext k; fin_cases k <;>
      simp [sphereEqTransition_S3, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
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
  have hd_T : HasFDerivAt sphereEqTransition_S3 J u := by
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

/-- Full reflected stereographic parametrization regularity for an `AnnularCInfFramedSphere`. -/
theorem annular_sphere_stereo_framing_regular_S3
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
          (contDiff_fst.comp euc4ProdCLE_S3.contDiff)).prodMk
        (contDiff_snd.comp euc4ProdCLE_S3.contDiff)).contMDiff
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
        ((euc4ProdCLE_S3.symm : (Euc 2 × Euc 2) →L[ℝ] Euc4).comp
          (((fderiv ℝ h q).prodMap (ContinuousLinearMap.id ℝ (Euc 2))).comp
            (euc4ProdCLE_S3 : Euc4 →L[ℝ] (Euc 2 × Euc 2)))) z0 := by
      let Fh : Euc 2 × Euc 2 → Euc 2 × Euc 2 := fun p => (h p.1, p.2)
      have hd1 : HasFDerivAt (h ∘ Prod.fst)
          ((fderiv ℝ h q).comp (ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2))) (q, w) :=
        (hh_cd.differentiableAt (by simp)).hasFDerivAt.comp (q, w) hasFDerivAt_fst
      have hFh : HasFDerivAt Fh ((fderiv ℝ h q).prodMap (ContinuousLinearMap.id ℝ (Euc 2))) (q, w) :=
        hd1.prodMk hasFDerivAt_snd
      have h0 : euc4ProdCLE_S3 z0 = (q, w) := euc4ToEuc2Prod_euc2ProdToEuc4 _
      exact euc4ProdCLE_S3.symm.hasFDerivAt.comp z0 ((h0 ▸ hFh).comp z0 euc4ProdCLE_S3.hasFDerivAt)
    have hT_bij : Function.Bijective (fderiv ℝ T z0) := by
      rw [hT_hfd.fderiv]
      exact euc4ProdCLE_S3.symm.bijective.comp ((hh_bij.prodMap Function.bijective_id).comp euc4ProdCLE_S3.bijective)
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
theorem annular_sphere_plus_constant_sign_S3 (u₀ : SphereS2) :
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
  have hEqTr_inv : ∀ u : Euc 2, u ≠ 0 → sphereEqTransition_S3 (sphereEqTransition_S3 u) = u := fun u hu => by
    have hnsq_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
    have hu_sq : u 0 ^ 2 + u 1 ^ 2 = ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    have hnorm_tr : ‖sphereEqTransition_S3 u‖ ^ 2 = (‖u‖ ^ 2)⁻¹ := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [sphereEqTransition_S3, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      field_simp [hnsq_pos.ne']; rw [← hu_sq]
    ext i; fin_cases i
    · change (u 0 / ‖u‖ ^ 2) / ‖sphereEqTransition_S3 u‖ ^ 2 = u 0
      rw [hnorm_tr]; field_simp [hnsq_pos.ne']
    · change -(-(u 1 / ‖u‖ ^ 2) / ‖sphereEqTransition_S3 u‖ ^ 2) = u 1
      rw [hnorm_tr]; field_simp [hnsq_pos.ne']
  have hEqTr_diff : ∀ u : Euc 2, u ≠ 0 → DifferentiableAt ℝ sphereEqTransition_S3 u := fun u hu => by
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
    obtain ⟨hh_q, hh_cd_raw, hh_bij_raw, hh_ev_raw⟩ := sphereHemispherePlus_bijective_coord u₀ false x
    obtain ⟨hgood_open, hy_good, _, hhemi_inv⟩ := sphere_local_chart_nhd_S3 y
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
    have hflip_id : ∀ t : Euc 2, flipEuc2 false t = t := fun t => by ext i; fin_cases i <;> simp [flipEuc2]
    have hψ_eq_flip : (fun t => sphereReflectTo u₀ (sphereS2HemispherePlus (flipEuc2 false t))) = ψ := by
      funext t; simp [ψ, hflip_id]
    have hh_cd : ContDiffAt ℝ ∞ h x := by
      rw [hh_eq_raw]
      simpa only [hflip_id, y, ψ, h_raw] using hh_cd_raw
    have hh_bij : Function.Bijective (fderiv ℝ h x) := by
      rw [hh_eq_raw]
      simpa only [hflip_id, y, ψ, h_raw] using hh_bij_raw
    have hh_ev : ∀ᶠ t in 𝓝 x, sphereLocalParam4D y (h t) = ψ t := by
      rw [hh_eq_raw]
      simpa only [hflip_id, y, ψ, h_raw] using hh_ev_raw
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
    · have htr_ev : (fun t => sphereUPlus ⟨ψ t, hψ_S2 t⟩) =ᶠ[𝓝 u] sphereEqTransition_S3 ∘ h := by
        have hO2 : IsOpen {t : Euc 2 | -(1 / 2 : ℝ) < (ψ t) 2 ∧ (ψ t) 2 < 1 / 2} :=
          (isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hψ_cd.continuous)).inter
            (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hψ_cd.continuous) continuous_const)
        filter_upwards [hO2.mem_nhds ⟨by linarith, by simpa [good, hzy] using hu_good⟩] with t ht
        have heq_t : h t = sphereUMinus ⟨ψ t, hψ_S2 t⟩ := by simp [h, invH, hzy]
        rw [Function.comp_apply, heq_t]
        have hcoord : sphereEqTransition_S3 (sphereUPlus ⟨ψ t, hψ_S2 t⟩) = sphereUMinus ⟨ψ t, hψ_S2 t⟩ :=
          sphereEqTransition_coord_S3 (y := ⟨ψ t, hψ_S2 t⟩) (by linarith [ht.2]) (by linarith [ht.1])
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
          (fderiv ℝ sphereEqTransition_S3 (h u)).comp (fderiv ℝ h u) := by
        rw [htr_ev.fderiv_eq]; exact fderiv_comp u (hEqTr_diff (h u) hne0) hh_diff_u
      have hpos_tr : 0 < LinearMap.det (fderiv ℝ sphereEqTransition_S3 (h u)).toLinearMap :=
        det_fderiv_sphereEqTransition_pos_S3 hne0
      have hdet_mul : LinearMap.det (fderiv ℝ (fun t => sphereUPlus ⟨ψ t, hψ_S2 t⟩) u).toLinearMap =
          LinearMap.det (fderiv ℝ sphereEqTransition_S3 (h u)).toLinearMap *
          LinearMap.det (fderiv ℝ h u).toLinearMap := by
        rw [hfd_eq]; exact LinearMap.det_comp _ _
      simp only [hzu, ↓reduceIte]
      rw [hdet_mul]
      by_cases hp : 0 < LinearMap.det (fderiv ℝ h u).toLinearMap
      · rw [ite_eq_left (mul_pos hpos_tr hp), ite_eq_left hp]
      · rw [ite_eq_right (fun hm => hp (pos_of_mul_pos_right hm hpos_tr.le)), ite_eq_right hp]
    · have htr_ev : (fun t => sphereUMinus ⟨ψ t, hψ_S2 t⟩) =ᶠ[𝓝 u] sphereEqTransition_S3 ∘ h := by
        have hO2 : IsOpen {t : Euc 2 | -(1 / 2 : ℝ) < (ψ t) 2 ∧ (ψ t) 2 < 1 / 2} :=
          (isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hψ_cd.continuous)).inter
            (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hψ_cd.continuous) continuous_const)
        filter_upwards [hO2.mem_nhds ⟨by simpa [good, hzy] using hu_good, by linarith [not_le.mp hzu]⟩] with t ht
        have heq_t : h t = sphereUPlus ⟨ψ t, hψ_S2 t⟩ := by simp [h, invH, hzy]
        rw [Function.comp_apply, heq_t]
        exact (sphereEqTransition_coord_S3 (y := ⟨ψ t, hψ_S2 t⟩) (by linarith [ht.2]) (by linarith [ht.1])).symm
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
          (fderiv ℝ sphereEqTransition_S3 (h u)).comp (fderiv ℝ h u) := by
        rw [htr_ev.fderiv_eq]; exact fderiv_comp u (hEqTr_diff (h u) hne0) hh_diff_u
      have hpos_tr : 0 < LinearMap.det (fderiv ℝ sphereEqTransition_S3 (h u)).toLinearMap :=
        det_fderiv_sphereEqTransition_pos_S3 hne0
      have hdet_mul : LinearMap.det (fderiv ℝ (fun t => sphereUMinus ⟨ψ t, hψ_S2 t⟩) u).toLinearMap =
          LinearMap.det (fderiv ℝ sphereEqTransition_S3 (h u)).toLinearMap *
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
    · intro x
      have hm : x ∈ S := huniv.symm ▸ Set.mem_univ x
      exact hm
  have hε_pm : sgnAt 0 = 1 ∨ sgnAt 0 = -1 := by
    dsimp only [sgnAt]; split_ifs <;> simp
  refine ⟨sgnAt 0, hε_pm, ?_⟩
  intro M _ _ _ orient G β x z y hEq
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
    exact manifoldTransverseSign4D_congr_nhds_S3 orient hev_map
      (Filter.EventuallyEq.rfl : β =ᶠ[𝓝 z] β)
  rw [hsign_ev, manifoldTransverseSign4D_comp_diffeo_left orient hG_diff
    (hh_cd.differentiableAt (by simp)) hdet_ne, hhx, ← hsgn_const x]

end AnnularSphereRegularity

section AnnularWhitneyCollar

private lemma stage3ArcAffine_regular_S3 (y : ℝ) (swap : Bool) :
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
def stripChartDiffeo_S3 (R : ℝ) (hR : 0 < R) (Ψ : Euc 2 ≃ₜ Euc 2) (y : ℝ) (swap : Bool) :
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
      cases swap <;> ext i <;> fin_cases i <;> simp [stage3ArcAffine] <;> ring
    dsimp only; rw [h1, Ψ.apply_symm_apply, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  continuous_toFun := (Ψ.continuous.comp (stage3ArcAffine_regular_S3 y swap).1.continuous).const_smul R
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

lemma stripChartDiffeo_S3_contDiff {R : ℝ} (hR : 0 < R) {Ψ : Euc 2 ≃ₜ Euc 2}
    (hΨ : ContDiff ℝ ∞ Ψ) (y : ℝ) (swap : Bool) :
    ContDiff ℝ ∞ (stripChartDiffeo_S3 R hR Ψ y swap) := by
  change ContDiff ℝ ∞ (fun q : Euc 2 => R • Ψ (stage3ArcAffine y swap q))
  exact (hΨ.comp (stage3ArcAffine_regular_S3 y swap).1).const_smul R

lemma stripChartDiffeo_S3_symm_contDiff {R : ℝ} (hR : 0 < R) {Ψ : Euc 2 ≃ₜ Euc 2}
    (hΨinv : ContDiff ℝ ∞ Ψ.symm) (y : ℝ) (swap : Bool) :
    ContDiff ℝ ∞ (stripChartDiffeo_S3 R hR Ψ y swap).symm := by
  have hu : ContDiff ℝ ∞ (fun w : Euc 2 => Ψ.symm (R⁻¹ • w)) :=
    hΨinv.comp (contDiff_id.const_smul R⁻¹)
  cases swap
  · have hEq : ((stripChartDiffeo_S3 R hR Ψ y false).symm : Euc 2 → Euc 2) =
        fun w : Euc 2 => WithLp.toLp 2 ![4 * Ψ.symm (R⁻¹ • w) 0, Ψ.symm (R⁻¹ • w) 1 - y] := by
      funext w; rfl
    rw [hEq]
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hu)
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hu).sub contDiff_const
  · have hEq : ((stripChartDiffeo_S3 R hR Ψ y true).symm : Euc 2 → Euc 2) =
        fun w : Euc 2 => WithLp.toLp 2 ![Ψ.symm (R⁻¹ • w) 1 - y, 4 * Ψ.symm (R⁻¹ • w) 0] := by
      funext w; rfl
    rw [hEq]
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hu).sub contDiff_const
    · exact contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hu)

private lemma stage3_flip_sign_S3 (b : Bool) (x : Euc 2) :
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
theorem exists_step3_thinCollar_on_annular_strips_4d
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
    (hx_pos : sphereReflectTo p_F (sphereS2HemispherePlus (stripChartDiffeo_S3 R_F hRF Ψ_F y_F false (WithLp.toLp 2 ![(1 : ℝ), 0]))) = x_pos.1)
    (hx_neg : sphereReflectTo p_F (sphereS2HemispherePlus (stripChartDiffeo_S3 R_F hRF Ψ_F y_F false (WithLp.toLp 2 ![(-1 : ℝ), 0]))) = x_neg.1)
    (hy_pos : sphereReflectTo p_G (sphereS2HemispherePlus (stripChartDiffeo_S3 R_G hRG Ψ_G y_G true (WithLp.toLp 2 ![(0 : ℝ), 1]))) = y_pos.1)
    (hy_neg : sphereReflectTo p_G (sphereS2HemispherePlus (stripChartDiffeo_S3 R_G hRG Ψ_G y_G true (WithLp.toLp 2 ![(0 : ℝ), -1]))) = y_neg.1)
    (hmeet_pos : F_bot.core x_pos = G_top.core y_pos)
    (hmeet_neg : F_bot.core x_neg = G_top.core y_neg)
    (hsign_pos : manifoldTransverseSign4D orient
      (annularSphereLocalCoreMap4D F_bot x_pos) (annularSphereLocalCoreMap4D G_top y_pos)
      (sphereLocalCoord4D x_pos) (sphereLocalCoord4D y_pos) = 1)
    (hsign_neg : manifoldTransverseSign4D orient
      (annularSphereLocalCoreMap4D F_bot x_neg) (annularSphereLocalCoreMap4D G_top y_neg)
      (sphereLocalCoord4D x_neg) (sphereLocalCoord4D y_neg) = -1)
    (hG_int_avoid_F : ∀ s : ℝ, -1 < s → s < 1 →
      G_top.core ⟨sphereReflectTo p_G (sphereS2HemispherePlus (stripChartDiffeo_S3 R_G hRG Ψ_G y_G true (WithLp.toLp 2 ![(0 : ℝ), s]))),
        sphereReflectTo_mem_sphere p_G (sphereS2HemispherePlus_mem_sphere _)⟩ ∉ Set.range F_bot.core)
    (hαF_U : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      F_bot.core ⟨sphereReflectTo p_F (sphereS2HemispherePlus (stripChartDiffeo_S3 R_F hRF Ψ_F y_F false (WithLp.toLp 2 ![s, (0 : ℝ)]))),
        sphereReflectTo_mem_sphere p_F (sphereS2HemispherePlus_mem_sphere _)⟩ ∈ U_amb)
    (hαG_U : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      G_top.core ⟨sphereReflectTo p_G (sphereS2HemispherePlus (stripChartDiffeo_S3 R_G hRG Ψ_G y_G true (WithLp.toLp 2 ![(0 : ℝ), s]))),
        sphereReflectTo_mem_sphere p_G (sphereS2HemispherePlus_mem_sphere _)⟩ ∈ U_amb) :
    let φ_F := stripChartDiffeo_S3 R_F hRF Ψ_F y_F false
    let φ_G := stripChartDiffeo_S3 R_G hRG Ψ_G y_G true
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
          G_top.extMap (sphereReflectTo p_G (sphereS2HemispherePlus (φ_G (WithLp.toLp 2 ![t, s]))), 0)) := by
  classical
  let φ_F := stripChartDiffeo_S3 R_F hRF Ψ_F y_F false
  let φ_G := stripChartDiffeo_S3 R_G hRG Ψ_G y_G true
  have hφF_cd : ContDiff ℝ ∞ φ_F := stripChartDiffeo_S3_contDiff hRF hΨF_cd y_F false
  have hφFinv_cd : ContDiff ℝ ∞ φ_F.symm := stripChartDiffeo_S3_symm_contDiff hRF hΨFinv_cd y_F false
  have hφG_cd : ContDiff ℝ ∞ φ_G := stripChartDiffeo_S3_contDiff hRG hΨG_cd y_G true
  have hφGinv_cd : ContDiff ℝ ∞ φ_G.symm := stripChartDiffeo_S3_symm_contDiff hRG hΨGinv_cd y_G true
  have hφF_bij : ∀ q, Function.Bijective (fderiv ℝ φ_F q) := stage3_strip_base_diffeo_regular φ_F hφF_cd hφFinv_cd
  have hφG_bij : ∀ q, Function.Bijective (fderiv ℝ φ_G q) := stage3_strip_base_diffeo_regular φ_G hφG_cd hφGinv_cd
  have hF_raw := annular_sphere_stereo_framing_regular_S3 F_bot hF_bij p_F false φ_F hφF_cd hφF_bij
  have hG_raw := annular_sphere_stereo_framing_regular_S3 G_top hG_bij p_G false φ_G hφG_cd hφG_bij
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
  obtain ⟨ε_pF, hε_pF, hpF_sgn⟩ := annular_sphere_plus_constant_sign_S3 p_F
  obtain ⟨ε_pG, hε_pG, hpG_sgn⟩ := annular_sphere_plus_constant_sign_S3 p_G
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
      (flipEuc2CLE b_flip).differentiableAt hdet_flip, stage3_flip_sign_S3, hflip_pA]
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
      rw [annularSphereLocalCoreMap4D_apply_coord]; exact hmeet_s.trans hcG0_val.symm
    rw [← manifoldTransverseSign4D_swap orient hEq2]
    rw [manifoldTransverseSign4D_comp_diffeo_left orient (hdiff_2d hcG0_sm _)
      (hφG_cd.differentiable (by simp) pB) (det_ne_zero_of_bijective_euc2 (hφG_bij pB)), hφG_sgn]
    have hEq3 : G_top.core ⟨sphereReflectTo p_G (sphereS2HemispherePlus (φ_G pB)),
        sphereReflectTo_mem_sphere p_G (sphereS2HemispherePlus_mem_sphere _)⟩ =
        annularSphereLocalCoreMap4D F_bot x_s (sphereLocalCoord4D x_s) := by
      have hy_sub : (⟨sphereReflectTo p_G (sphereS2HemispherePlus (φ_G pB)),
          sphereReflectTo_mem_sphere p_G (sphereS2HemispherePlus_mem_sphere _)⟩ : SphereS2) = y_s := Subtype.ext hys_eq
      rw [hy_sub, annularSphereLocalCoreMap4D_apply_coord]; exact hmeet_s.symm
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
      rw [annularSphereLocalCoreMap4D_apply_coord, annularSphereLocalCoreMap4D_apply_coord]; exact hmeet_s.symm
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
    exact F_bot.extMap_eq ⟨sphereReflectTo p_F (sphereS2HemispherePlus (φ_F (WithLp.toLp 2 ![s,(0:ℝ)]))), sphereReflectTo_mem_sphere _ (sphereS2HemispherePlus_mem_sphere _)⟩ ⟨0,mem_closedBall_self zero_le_one⟩
  have hfB_arc : ∀ s : ℝ, f_B (WithLp.toLp 2 ![(0 : ℝ), s, 0, 0]) =
      G_top.core ⟨sphereReflectTo p_G (sphereS2HemispherePlus (φ_G (WithLp.toLp 2 ![(0 : ℝ), s]))),
        sphereReflectTo_mem_sphere p_G (sphereS2HemispherePlus_mem_sphere _)⟩ := fun s => by
    have h0 : (WithLp.toLp 2 ![(0 : ℝ), s, 0, 0] : Euc4) = euc2ProdToEuc4 (WithLp.toLp 2 ![(0 : ℝ), s], 0) := by
      ext i; fin_cases i <;> rfl
    dsimp only [f_B, fG_raw]
    simp only [h0, euc4ToEuc2Prod_euc2ProdToEuc4, hflipF]
    exact G_top.extMap_eq ⟨sphereReflectTo p_G (sphereS2HemispherePlus (φ_G (WithLp.toLp 2 ![(0:ℝ),s]))), sphereReflectTo_mem_sphere _ (sphereS2HemispherePlus_mem_sphere _)⟩ ⟨0,mem_closedBall_self zero_le_one⟩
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
    have hh := hG_raw.2 (euc4ToEuc2Prod z).1 (euc4ToEuc2Prod z).2 hzn
    change Function.Bijective (fderiv ℝ (chartAt Euc4
      (fG_raw (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1,(euc4ToEuc2Prod z).2))) ∘ fG_raw)
      (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1,(euc4ToEuc2Prod z).2))) at hh
    have hz : euc2ProdToEuc4 ((euc4ToEuc2Prod z).1,(euc4ToEuc2Prod z).2) = z :=
      by simpa only [Prod.eta] using euc2ProdToEuc4_euc4ToEuc2Prod z
    rw [hz] at hh
    exact hh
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
      have hGeq : G_top.core ⟨sphereReflectTo p_G (sphereS2HemispherePlus (φ_G (WithLp.toLp 2 ![(0 : ℝ), -1]))), sphereReflectTo_mem_sphere _ (sphereS2HemispherePlus_mem_sphere _)⟩ =
          F_bot.core x_neg := by
        have hsub : (⟨sphereReflectTo p_G (sphereS2HemispherePlus (φ_G (WithLp.toLp 2 ![(0 : ℝ), -1]))), sphereReflectTo_mem_sphere _ (sphereS2HemispherePlus_mem_sphere _)⟩ : SphereS2) = y_neg :=
          Subtype.ext hy_neg
        rw [hsub]; exact hmeet_neg.symm
      have hx1 : sphereReflectTo p_F (sphereS2HemispherePlus (φ_F (WithLp.toLp 2 ![s₁, (0 : ℝ)]))) =
          sphereReflectTo p_F (sphereS2HemispherePlus (φ_F (WithLp.toLp 2 ![(-1 : ℝ), 0]))) := by
        rw [hx_neg]; exact congrArg Subtype.val (hF_inj (hEq.trans hGeq))
      simpa using congrArg (fun v : Euc 2 => v 0) (hΨF_inj hx1)
    · by_cases hs2_pos : s₂ = 1
      · right; refine ⟨?_, hs2_pos⟩
        subst hs2_pos
        have hGeq : G_top.core ⟨sphereReflectTo p_G (sphereS2HemispherePlus (φ_G (WithLp.toLp 2 ![(0 : ℝ), 1]))), sphereReflectTo_mem_sphere _ (sphereS2HemispherePlus_mem_sphere _)⟩ =
            F_bot.core x_pos := by
          have hsub : (⟨sphereReflectTo p_G (sphereS2HemispherePlus (φ_G (WithLp.toLp 2 ![(0 : ℝ), 1]))), sphereReflectTo_mem_sphere _ (sphereS2HemispherePlus_mem_sphere _)⟩ : SphereS2) = y_pos :=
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
    have hx : (⟨sphereReflectTo p_F (sphereS2HemispherePlus (φ_F (WithLp.toLp 2 ![(-1 : ℝ), 0]))), sphereReflectTo_mem_sphere _ (sphereS2HemispherePlus_mem_sphere _)⟩ : SphereS2) = x_neg :=
      Subtype.ext hx_neg
    have hy : (⟨sphereReflectTo p_G (sphereS2HemispherePlus (φ_G (WithLp.toLp 2 ![(0 : ℝ), -1]))), sphereReflectTo_mem_sphere _ (sphereS2HemispherePlus_mem_sphere _)⟩ : SphereS2) = y_neg :=
      Subtype.ext hy_neg
    rw [hx, hy]; exact hmeet_neg
  have hmeet_pos_f : f_A (WithLp.toLp 2 ![(1 : ℝ), 0, 0, 0]) = f_B (WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0]) := by
    rw [hfA_arc, hfB_arc]
    have hx : (⟨sphereReflectTo p_F (sphereS2HemispherePlus (φ_F (WithLp.toLp 2 ![(1 : ℝ), 0]))), sphereReflectTo_mem_sphere _ (sphereS2HemispherePlus_mem_sphere _)⟩ : SphereS2) = x_pos :=
      Subtype.ext hx_pos
    have hy : (⟨sphereReflectTo p_G (sphereS2HemispherePlus (φ_G (WithLp.toLp 2 ![(0 : ℝ), 1]))), sphereReflectTo_mem_sphere _ (sphereS2HemispherePlus_mem_sphere _)⟩ : SphereS2) = y_pos :=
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
  refine ⟨b_flip,ρ₀,Φ_col,hρ₀_pos,?_,hΦ_sm,hΦ_inj,hΦ_bij,hΦ_U,?_,?_⟩
  · refine lt_min (hρ₀_lt.trans ?_) (hρ₀_lt.trans ?_)
    · have h : δ₀ ≤ 1 / 8 := min_le_left _ _
      linarith
    · have h : δ₀ ≤ δ_lim / 2 := min_le_right _ _
      linarith
  · intro s t hs ht
    rw [hΦ_F s t hs ht]
    have h0 : (WithLp.toLp 2 ![s,t,(0 : ℝ),0] : Euc4) =
      euc2ProdToEuc4 (WithLp.toLp 2 ![s,t], 0) := by ext i; fin_cases i <;> rfl
    simp [f_A,fF_raw,stage3StripBaseLift,h0,euc4ToEuc2Prod_euc2ProdToEuc4,hflipF,φ_F]
  · intro t s hs ht
    rw [hΦ_G t s hs ht]
    have h0 : (WithLp.toLp 2 ![t,s,(0 : ℝ),0] : Euc4) =
      euc2ProdToEuc4 (WithLp.toLp 2 ![t,s], 0) := by ext i; fin_cases i <;> rfl
    simp [f_B,fG_raw,h0,euc4ToEuc2Prod_euc2ProdToEuc4,hflipF,φ_G]
/-- The reflected chart on the original embedded sphere is a genuine
relative-open embedding, including after the optional transverse flip. -/
theorem annularSphere_strip_openEmbedding_S3
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    (F : AnnularCInfFramedSphere M ∅) (hF : Function.Injective F.core)
    (n : SphereS2) (φ : Euc 2 ≃ₜ Euc 2) (b : Bool) :
    let a : Euc 2 → M := fun u => F.extMap
      (sphereReflectTo n (sphereS2HemispherePlus (φ (flipEuc2 b u))), 0)
    ∃ hsub : ∀ u, a u ∈ Set.range F.core,
      IsOpenEmbedding (fun u => (⟨a u,hsub u⟩ : Set.range F.core)) := by
  intro a
  let Ψ : Euc 2 → SphereS2 := fun u =>
    ⟨sphereReflectTo n (sphereS2HemispherePlus (φ (flipEuc2 b u))),
      sphereReflectTo_mem_sphere _ (sphereS2HemispherePlus_mem_sphere _)⟩
  let Inv : SphereS2 → Euc 2 := fun y =>
    flipEuc2 b (φ.symm (sphereUPlusVec (sphereReflectTo n y.1)))
  let good : Set SphereS2 := {y | -(1 : ℝ) < (sphereReflectTo n y.1) 2}
  have hgood_open : IsOpen good :=
    isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
      ((continuous_sphereReflectTo n).comp continuous_subtype_val))
  have hinv_cd : ContinuousOn Inv good :=
    ((flipEuc2_contDiff b).continuous.comp φ.symm.continuous).comp_continuousOn <|
      sphereUPlusVec_contDiffOn.continuousOn.comp
        ((continuous_sphereReflectTo n).comp continuous_subtype_val).continuousOn
        (fun y hy => by
          have h : -(1 : ℝ) < (sphereReflectTo n y.1) 2 := hy
          change 1 + (sphereReflectTo n y.1) 2 ≠ 0
          linarith)
  have hflip (u : Euc 2) : flipEuc2 b (flipEuc2 b u) = u := by
    cases b <;> ext i <;> fin_cases i <;> simp [flipEuc2]
  have hleft (u : Euc 2) : Inv (Ψ u) = u := by
    unfold Inv Ψ
    rw [sphereReflectTo_involutive, sphereUPlusVec_hemispherePlus, φ.symm_apply_apply,hflip]
  have hright (y : SphereS2) (hy : y ∈ good) : Ψ (Inv y) = y := by
    apply Subtype.ext
    change sphereReflectTo n (sphereS2HemispherePlus
      (φ (flipEuc2 b (flipEuc2 b (φ.symm (sphereUPlusVec (sphereReflectTo n y.1))))))) = y.1
    rw [hflip,φ.apply_symm_apply]
    let z : SphereS2 := ⟨sphereReflectTo n y.1, sphereReflectTo_mem_sphere n y.2⟩
    have hz : -(1 : ℝ) < z.1 2 := hy
    rw [show sphereUPlusVec (sphereReflectTo n y.1) = sphereUPlus z from
      sphereUPlusVec_eq_sphereUPlus z, sphereS2HemispherePlus_uPlus hz]
    exact sphereReflectTo_involutive n y.1
  have hΨ_good (u : Euc 2) : Ψ u ∈ good := by
    change -(1 : ℝ) < (sphereReflectTo n (sphereReflectTo n (sphereS2HemispherePlus _))) 2
    rw [sphereReflectTo_involutive]
    exact hemispherePlus_coord2_gt_neg_one _
  have hΨ_cont : Continuous Ψ :=
    ((continuous_sphereReflectTo n).comp (contDiff_sphereS2HemispherePlus.continuous.comp
      (φ.continuous.comp (flipEuc2_contDiff b).continuous))).subtype_mk _
  have hΨ_open : IsOpenEmbedding Ψ := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap hΨ_cont
      (fun u v h => (hleft u).symm.trans ((congrArg Inv h).trans (hleft v))) ?_
    intro V hV
    have heq : Ψ '' V = good ∩ Inv ⁻¹' V := by
      ext y
      constructor
      · rintro ⟨u,hu,rfl⟩
        refine ⟨hΨ_good u, ?_⟩
        change Inv (Ψ u) ∈ V
        rw [hleft]
        exact hu
      · rintro ⟨hy,hyV⟩
        exact ⟨Inv y,hyV,hright y hy⟩
    rw [heq]
    exact hinv_cd.isOpen_inter_preimage hgood_open hV
  letI : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let H : SphereS2 ≃ₜ Set.range F.core :=
    (F.core.continuous.isClosedEmbedding hF).isEmbedding.toHomeomorph
  have ha (u : Euc 2) : a u = F.core (Ψ u) := F.extMap_eq (Ψ u) ⟨0,mem_closedBall_self zero_le_one⟩
  refine ⟨fun u => ⟨Ψ u,(ha u).symm⟩, ?_⟩
  have heq : (fun u => (⟨a u,show a u ∈ Set.range F.core from ⟨Ψ u,(ha u).symm⟩⟩ :
      Set.range F.core)) = H ∘ Ψ := by
    funext u
    exact Subtype.ext (ha u)
  rw [heq]
  exact H.isOpenEmbedding.comp hΨ_open

end AnnularWhitneyCollar
#print axioms exists_step3_thinCollar_on_annular_strips_4d
end Poincare4DModern.Outer
