import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney12_Attack_DualDisj_Model2A_4D

/-!
# AGY #58 — `Fin 3` Linking Casson Model (Part 2B: Orientation Signs & Transverse Charts)
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Section 2: Orientation Signs & Transverse Charts -/

private lemma atk_hasFDerivAt_disc0_core (u : Euc 2) :
    HasFDerivAt (discCoreMap4D witnessDisc0)
      ((EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi ![EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2),
          EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2), 0, 0])) u := by
  have heq : discCoreMap4D witnessDisc0 = fun z : Euc 2 =>
      WithLp.toLp 2 (fun k : Fin 4 => ![z 0, z 1, (0 : ℝ), 0] k) := by
    funext z; ext k; fin_cases k <;> simp [discCoreMap4D, witnessDisc0, scaleNorm16CLE, euc2ProdToEuc4]
  rw [heq]
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp u
    (hasFDerivAt_pi.mpr fun k => ?_)
  fin_cases k
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  · exact hasFDerivAt_const 0 u
  · exact hasFDerivAt_const 0 u

private lemma atk_hasFDerivAt_disc2_core (u : Euc 2) :
    HasFDerivAt (discCoreMap4D atkDisc2)
      ((EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi ![0, -(1 / 8 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2),
          (1 / 8 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2), 0])) u := by
  have heq : discCoreMap4D atkDisc2 = fun z : Euc 2 =>
      WithLp.toLp 2 (fun k : Fin 4 => ![(0 : ℝ), 1 / 4 - (1 / 8 : ℝ) * z 0,
        -1999 / 10 + (1 / 8 : ℝ) * z 1, 0] k) := by
    funext z; ext k; fin_cases k <;> simp [discCoreMap4D, atkDisc2, atkAffDisc2, euc2ProdToEuc4]
  rw [heq]
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp u
    (hasFDerivAt_pi.mpr fun k => ?_)
  fin_cases k
  · exact hasFDerivAt_const 0 u
  · have h := (hasFDerivAt_const (1 / 4 : ℝ) u).sub
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := u)).const_mul (1 / 8 : ℝ))
    have hd : (0 : Euc 2 →L[ℝ] ℝ) - (1 / 8 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) =
        -(1 / 8 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) := by ext w; simp
    exact hd ▸ h
  · have h := (hasFDerivAt_const (-1999 / 10 : ℝ) u).add
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := u)).const_mul (1 / 8 : ℝ))
    have hd : (0 : Euc 2 →L[ℝ] ℝ) + (1 / 8 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) =
        (1 / 8 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) := by ext w; simp
    exact hd ▸ h
  · exact hasFDerivAt_const 0 u

private lemma atk_hasFDerivAt_stereoInv0 :
    HasFDerivAt (fun u : Euc 2 => ((1 : ℝ) + u 0 ^ 2 + u 1 ^ 2)⁻¹) (0 : Euc 2 →L[ℝ] ℝ) (0 : Euc 2) := by
  let c0 : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let c1 : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hden : HasFDerivAt (fun u : Euc 2 => (1 : ℝ) + u 0 ^ 2 + u 1 ^ 2) (0 : Euc 2 →L[ℝ] ℝ) (0 : Euc 2) := by
    have hsum := ((hasFDerivAt_const (1 : ℝ) (0 : Euc 2)).add ((c0.hasFDerivAt (x := 0)).pow 2)).add
      ((c1.hasFDerivAt (x := 0)).pow 2)
    have hd : (0 : Euc 2 →L[ℝ] ℝ) + ((2 : ℕ) • c0 0 ^ (2 - 1)) • c0 + ((2 : ℕ) • c1 0 ^ (2 - 1)) • c1 = 0 := by
      ext w; simp [c0, c1]
    exact hd ▸ hsum
  have hinv := (hasDerivAt_inv (by simp : (1 : ℝ) + (0 : Euc 2) 0 ^ 2 + (0 : Euc 2) 1 ^ 2 ≠ 0)).comp_hasFDerivAt 0 hden
  have hd : (-(((1 : ℝ) + (0 : Euc 2) 0 ^ 2 + (0 : Euc 2) 1 ^ 2) ^ 2)⁻¹) • (0 : Euc 2 →L[ℝ] ℝ) = 0 := by
    ext w; simp
  exact hd ▸ hinv

private lemma atk_hasFDerivAt_dual0_core_north :
    HasFDerivAt (sphereLocalCoreMap4D atkDual0 northPoleS2)
      ((EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi ![0, 0, (1 / 4 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2),
          (1 / 4 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)])) (0 : Euc 2) := by
  let c0 : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let c1 : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have heq : sphereLocalCoreMap4D atkDual0 northPoleS2 = fun u : Euc 2 =>
      WithLp.toLp 2 (fun k : Fin 4 =>
        ![3 / 2 - (1 - u 0 ^ 2 - u 1 ^ 2) * ((1 : ℝ) + u 0 ^ 2 + u 1 ^ 2)⁻¹, (0 : ℝ),
          (1 / 8 : ℝ) * ((2 * u 0) * ((1 : ℝ) + u 0 ^ 2 + u 1 ^ 2)⁻¹),
          (1 / 8 : ℝ) * ((2 * u 1) * ((1 : ℝ) + u 0 ^ 2 + u 1 ^ 2)⁻¹)] k) := by
    funext u; ext k; fin_cases k <;>
      simp [sphereLocalCoreMap4D, sphereLocalParam4D, northPoleS2, atkDual0, atkAffDual0,
        atkStdSphere, atkStdSphereExt, sphereS2HemispherePlus, stereoDenom, div_eq_mul_inv]
  rw [heq]
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp (0 : Euc 2)
    (hasFDerivAt_pi.mpr fun k => ?_)
  fin_cases k
  · have hnum : HasFDerivAt (fun u : Euc 2 => (1 : ℝ) - u 0 ^ 2 - u 1 ^ 2) (0 : Euc 2 →L[ℝ] ℝ) 0 := by
      have h := ((hasFDerivAt_const (1 : ℝ) 0).sub ((c0.hasFDerivAt (x := 0)).pow 2)).sub ((c1.hasFDerivAt (x := 0)).pow 2)
      have hd : (0 : Euc 2 →L[ℝ] ℝ) - ((2 : ℕ) • c0 0 ^ (2 - 1)) • c0 - ((2 : ℕ) • c1 0 ^ (2 - 1)) • c1 = 0 := by
        ext w; simp [c0, c1]
      exact hd ▸ h
    have hsub := (hasFDerivAt_const (3 / 2 : ℝ) 0).sub (hnum.mul atk_hasFDerivAt_stereoInv0)
    have hd : (0 : Euc 2 →L[ℝ] ℝ) - (((1 : ℝ) - (0 : Euc 2) 0 ^ 2 - (0 : Euc 2) 1 ^ 2) • (0 : Euc 2 →L[ℝ] ℝ) +
        ((1 : ℝ) + (0 : Euc 2) 0 ^ 2 + (0 : Euc 2) 1 ^ 2)⁻¹ • (0 : Euc 2 →L[ℝ] ℝ)) = 0 := by ext w; simp
    exact hd ▸ hsub
  · exact hasFDerivAt_const 0 0
  · have hm := ((c0.hasFDerivAt (x := 0)).const_mul 2 |>.mul atk_hasFDerivAt_stereoInv0).const_mul (1 / 8 : ℝ)
    have hd : (1 / 8 : ℝ) • ((2 * (0 : Euc 2) 0) • (0 : Euc 2 →L[ℝ] ℝ) +
        ((1 : ℝ) + (0 : Euc 2) 0 ^ 2 + (0 : Euc 2) 1 ^ 2)⁻¹ • ((2 : ℝ) • c0)) = (1 / 4 : ℝ) • c0 := by
      ext w; simp [c0]; ring
    exact hd ▸ hm
  · have hm := ((c1.hasFDerivAt (x := 0)).const_mul 2 |>.mul atk_hasFDerivAt_stereoInv0).const_mul (1 / 8 : ℝ)
    have hd : (1 / 8 : ℝ) • ((2 * (0 : Euc 2) 1) • (0 : Euc 2 →L[ℝ] ℝ) +
        ((1 : ℝ) + (0 : Euc 2) 0 ^ 2 + (0 : Euc 2) 1 ^ 2)⁻¹ • ((2 : ℝ) • c1)) = (1 / 4 : ℝ) • c1 := by
      ext w; simp [c1]; ring
    exact hd ▸ hm

private lemma atk_hasFDerivAt_dual2_core_south :
    HasFDerivAt (sphereLocalCoreMap4D atkDual2 atkSouthPoleS2)
      ((EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi ![(999 / 5 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2), 0, 0,
          -(999 / 5 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)])) (0 : Euc 2) := by
  let c0 : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let c1 : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have heq : sphereLocalCoreMap4D atkDual2 atkSouthPoleS2 = fun u : Euc 2 =>
      WithLp.toLp 2 (fun k : Fin 4 =>
        ![(999 / 10 : ℝ) * ((2 * u 0) * ((1 : ℝ) + u 0 ^ 2 + u 1 ^ 2)⁻¹), (1 / 4 : ℝ),
          -100 + (999 / 10 : ℝ) * ((u 0 ^ 2 + u 1 ^ 2 - 1) * ((1 : ℝ) + u 0 ^ 2 + u 1 ^ 2)⁻¹),
          (999 / 10 : ℝ) * ((2 * (-u 1)) * ((1 : ℝ) + u 0 ^ 2 + u 1 ^ 2)⁻¹)] k) := by
    funext u; ext k; fin_cases k <;>
      simp [sphereLocalCoreMap4D, sphereLocalParam4D, atkSouthPoleS2, atkDual2, atkAffDual2,
        atkStdSphere, atkStdSphereExt, sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus,
        stereoDenom, div_eq_mul_inv, show ¬ ((1 : ℝ) ≤ 0) by norm_num]
  rw [heq]
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp (0 : Euc 2)
    (hasFDerivAt_pi.mpr fun k => ?_)
  fin_cases k
  · have hm := ((c0.hasFDerivAt (x := 0)).const_mul 2 |>.mul atk_hasFDerivAt_stereoInv0).const_mul (999 / 10 : ℝ)
    have hd : (999 / 10 : ℝ) • ((2 * (0 : Euc 2) 0) • (0 : Euc 2 →L[ℝ] ℝ) +
        ((1 : ℝ) + (0 : Euc 2) 0 ^ 2 + (0 : Euc 2) 1 ^ 2)⁻¹ • ((2 : ℝ) • c0)) = (999 / 5 : ℝ) • c0 := by
      ext w; simp [c0]; ring
    exact hd ▸ hm
  · exact hasFDerivAt_const (1 / 4 : ℝ) 0
  · have hnum : HasFDerivAt (fun u : Euc 2 => u 0 ^ 2 + u 1 ^ 2 - (1 : ℝ)) (0 : Euc 2 →L[ℝ] ℝ) 0 := by
      have h := (((c0.hasFDerivAt (x := 0)).pow 2).add ((c1.hasFDerivAt (x := 0)).pow 2)).sub (hasFDerivAt_const (1 : ℝ) 0)
      have hd : ((2 : ℕ) • c0 0 ^ (2 - 1)) • c0 + ((2 : ℕ) • c1 0 ^ (2 - 1)) • c1 - (0 : Euc 2 →L[ℝ] ℝ) = 0 := by
        ext w; simp [c0, c1]
      exact hd ▸ h
    have hadd := (hasFDerivAt_const (-100 : ℝ) 0).add ((hnum.mul atk_hasFDerivAt_stereoInv0).const_mul (999 / 10 : ℝ))
    have hd : (0 : Euc 2 →L[ℝ] ℝ) + (999 / 10 : ℝ) •
        (((0 : Euc 2) 0 ^ 2 + (0 : Euc 2) 1 ^ 2 - 1) • (0 : Euc 2 →L[ℝ] ℝ) +
          ((1 : ℝ) + (0 : Euc 2) 0 ^ 2 + (0 : Euc 2) 1 ^ 2)⁻¹ • (0 : Euc 2 →L[ℝ] ℝ)) = 0 := by ext w; simp
    exact hd ▸ hadd
  · have hm := (((c1.hasFDerivAt (x := 0)).neg.const_mul 2).mul atk_hasFDerivAt_stereoInv0).const_mul (999 / 10 : ℝ)
    have hd : (999 / 10 : ℝ) • ((2 * -(0 : Euc 2) 1) • (0 : Euc 2 →L[ℝ] ℝ) +
        ((1 : ℝ) + (0 : Euc 2) 0 ^ 2 + (0 : Euc 2) 1 ^ 2)⁻¹ • ((2 : ℝ) • -c1)) = -(999 / 5 : ℝ) • c1 := by
      ext w; simp [c1]; ring
    exact hd ▸ hm

lemma atk_diag_sign_eq_one (i : Fin 3) :
    manifoldTransverseSign4D atkOrientEuc4
      (discCoreMap4D (atkDisc i)) (sphereLocalCoreMap4D (atkDual i) (atkHitS2 i))
      (atkHitD2 i).1 (sphereLocalCoord4D (atkHitS2 i)) = 1 := by
  have hdet0 : LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num)
      (discCoreMap4D witnessDisc0) (sphereLocalCoreMap4D atkDual0 northPoleS2)
      witnessHitD2.1 (sphereLocalCoord4D northPoleS2)).toLinearMap = 1 / 16 := by
    have hsc : sphereLocalCoord4D northPoleS2 = 0 := by ext k; fin_cases k <;> simp [sphereLocalCoord4D, northPoleS2]
    rw [hsc, atk_det_eq_matrix_det]
    have hf0 := (atk_hasFDerivAt_disc0_core witnessHitD2.1).fderiv
    have hg0 := atk_hasFDerivAt_dual0_core_north.fderiv
    have hm : (fun r c : Fin 4 =>
        ((transverseDiffMap (show 2 + 2 = 4 by norm_num) (discCoreMap4D witnessDisc0)
          (sphereLocalCoreMap4D atkDual0 northPoleS2) witnessHitD2.1 0) (EuclideanSpace.single c (1 : ℝ))) r) =
        !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1 / 4, 0; 0, 0, 0, 1 / 4] := by
      ext r c; simp only [transverseDiffMap, add_apply, ContinuousLinearMap.comp_apply, hf0, hg0]
      fin_cases r <;> fin_cases c <;>
        simp [projLeft, projRight, prodEucEquiv, EuclideanSpace.single, PiLp.single_apply]
    rw [hm, Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]; norm_num
  unfold manifoldTransverseSign4D; dsimp only
  rw [atkOrientEuc4_chartAt_eq_one, one_mul]
  change transverseSign (show 2 + 2 = 4 by norm_num)
    (discCoreMap4D (atkDisc i)) (sphereLocalCoreMap4D (atkDual i) (atkHitS2 i))
    (atkHitD2 i).1 (sphereLocalCoord4D (atkHitS2 i)) = 1
  unfold transverseSign
  fin_cases i
  · change (let d := LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num)
        (discCoreMap4D witnessDisc0) (sphereLocalCoreMap4D atkDual0 northPoleS2)
        witnessHitD2.1 (sphereLocalCoord4D northPoleS2)).toLinearMap;
      if 0 < d then 1 else if d < 0 then -1 else 0) = 1
    rw [hdet0]; norm_num
  · have hα_cd : ContDiff ℝ ∞ (discCoreMap4D witnessDisc0) :=
      scaleNorm16CLE.contDiff.comp (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const))
    have hβ_cd : ContDiff ℝ ∞ (sphereLocalCoreMap4D atkDual0 northPoleS2) := by
      have hnp : sphereLocalCoreMap4D atkDual0 northPoleS2 =
          fun u => atkAffDual0 (atkStdSphereExt (1 / 64) (sphereS2HemispherePlus u, 0)) := by
        funext u; simp [sphereLocalCoreMap4D, sphereLocalParam4D, northPoleS2, atkDual0, atkStdSphere]
      rw [hnp]
      exact atk_contDiff_affDual0.comp ((atk_contDiff_stdSphereExt _).comp (contDiff_sphereS2HemispherePlus.prodMk contDiff_const))
    have hEq0 : discCoreMap4D witnessDisc0 witnessHitD2.1 =
        sphereLocalCoreMap4D atkDual0 northPoleS2 (sphereLocalCoord4D northPoleS2) := by
      have hsc : sphereLocalCoord4D northPoleS2 = 0 := by ext k; fin_cases k <;> simp [sphereLocalCoord4D, northPoleS2]
      rw [hsc]; ext k; fin_cases k <;>
        simp [discCoreMap4D, witnessDisc0, scaleNorm16CLE, euc2ProdToEuc4, witnessHitD2,
          sphereLocalCoreMap4D, sphereLocalParam4D, northPoleS2, atkDual0, atkAffDual0,
          atkStdSphere, atkStdSphereExt, sphereS2HemispherePlus, stereoDenom]; norm_num
    have hcomp := atk_transverseDiffMap_comp_diffeo bentDiffeoEuc4 contDiff_bentDiffeoEuc4
      (discCoreMap4D witnessDisc0) (sphereLocalCoreMap4D atkDual0 northPoleS2)
      hα_cd hβ_cd witnessHitD2.1 (sphereLocalCoord4D northPoleS2) hEq0
    change (let d := LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num)
        (bentDiffeoEuc4 ∘ discCoreMap4D witnessDisc0)
        (bentDiffeoEuc4 ∘ sphereLocalCoreMap4D atkDual0 northPoleS2)
        witnessHitD2.1 (sphereLocalCoord4D northPoleS2)).toLinearMap;
      if 0 < d then 1 else if d < 0 then -1 else 0) = 1
    rw [hcomp]
    have hdet1 : LinearMap.det ((fderiv ℝ bentDiffeoEuc4 (discCoreMap4D witnessDisc0 witnessHitD2.1)).comp
        (transverseDiffMap (show 2 + 2 = 4 by norm_num) (discCoreMap4D witnessDisc0)
          (sphereLocalCoreMap4D atkDual0 northPoleS2) witnessHitD2.1
          (sphereLocalCoord4D northPoleS2))).toLinearMap = 1 / 16 := by
      change LinearMap.det ((fderiv ℝ bentDiffeoEuc4 (discCoreMap4D witnessDisc0 witnessHitD2.1)).toLinearMap.comp _) = 1 / 16
      rw [LinearMap.det_comp, atk_det_fderiv_bentDiffeoEuc4, hdet0, one_mul]
    rw [hdet1]; norm_num
  · have hsc : sphereLocalCoord4D atkSouthPoleS2 = 0 := by
      ext k; fin_cases k <;> simp [sphereLocalCoord4D, atkSouthPoleS2]
    have hdet2 : LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num)
        (discCoreMap4D atkDisc2) (sphereLocalCoreMap4D atkDual2 atkSouthPoleS2)
        atkZeroD2.1 (sphereLocalCoord4D atkSouthPoleS2)).toLinearMap = (999 / 5 : ℝ) ^ 2 / 64 := by
      rw [hsc, atk_det_eq_matrix_det]
      have hf2 := (atk_hasFDerivAt_disc2_core atkZeroD2.1).fderiv
      have hg2 := atk_hasFDerivAt_dual2_core_south.fderiv
      have hm : (fun r c : Fin 4 =>
          ((transverseDiffMap (show 2 + 2 = 4 by norm_num) (discCoreMap4D atkDisc2)
            (sphereLocalCoreMap4D atkDual2 atkSouthPoleS2) atkZeroD2.1 0) (EuclideanSpace.single c (1 : ℝ))) r) =
          !![0, 0, 999 / 5, 0; -(1 / 8), 0, 0, 0; 0, 1 / 8, 0, 0; 0, 0, 0, -(999 / 5)] := by
        ext r c; simp only [transverseDiffMap, add_apply, ContinuousLinearMap.comp_apply, hf2, hg2]
        fin_cases r <;> fin_cases c <;>
          simp [projLeft, projRight, prodEucEquiv, EuclideanSpace.single, PiLp.single_apply]
      rw [hm, Matrix.det_succ_row_zero, Fin.sum_univ_four]
      simp [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]; ring
    change (let d := LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num)
        (discCoreMap4D atkDisc2) (sphereLocalCoreMap4D atkDual2 atkSouthPoleS2)
        atkZeroD2.1 (sphereLocalCoord4D atkSouthPoleS2)).toLinearMap;
      if 0 < d then 1 else if d < 0 then -1 else 0) = 1
    rw [hdet2]; norm_num

lemma atk_disc0_disc1_signs :
    manifoldTransverseSign4D atkOrientEuc4 (discCoreMap4D witnessDisc0) (discCoreMap4D witnessDisc1)
        xPosEuc4.1 xPosEuc4.1 = 1 ∧
    manifoldTransverseSign4D atkOrientEuc4 (discCoreMap4D witnessDisc0) (discCoreMap4D witnessDisc1)
        xNegEuc4.1 xNegEuc4.1 = -1 ∧
    manifoldTransverseSign4D atkOrientEuc4 (discCoreMap4D witnessDisc1) (discCoreMap4D witnessDisc0)
        xPosEuc4.1 xPosEuc4.1 = 1 ∧
    manifoldTransverseSign4D atkOrientEuc4 (discCoreMap4D witnessDisc1) (discCoreMap4D witnessDisc0)
        xNegEuc4.1 xNegEuc4.1 = -1 := by
  have hdet01 : ∀ u : Euc 2, LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num)
      (discCoreMap4D witnessDisc0) (discCoreMap4D witnessDisc1) u u).toLinearMap = -(2 * u 1) := fun u => by
    have hf0 := (atk_hasFDerivAt_disc0_core u).fderiv
    have hf1 : fderiv ℝ (discCoreMap4D witnessDisc1) u =
        (fderiv ℝ bentDiffeoEuc4 (discCoreMap4D witnessDisc0 u)).comp (fderiv ℝ (discCoreMap4D witnessDisc0) u) :=
      fderiv_comp u (contDiff_bentDiffeoEuc4.differentiable (by simp) _) (atk_hasFDerivAt_disc0_core u).differentiableAt
    have hB := (atk_hasFDerivAt_bentDiffeoEuc4 (discCoreMap4D witnessDisc0 u)).fderiv
    have hu1 : discCoreMap4D witnessDisc0 u 1 = u 1 := by simp [discCoreMap4D, witnessDisc0, scaleNorm16CLE, euc2ProdToEuc4]
    rw [atk_det_eq_matrix_det]
    have hm : (fun r c : Fin 4 =>
        ((transverseDiffMap (show 2 + 2 = 4 by norm_num) (discCoreMap4D witnessDisc0)
          (discCoreMap4D witnessDisc1) u u) (EuclideanSpace.single c (1 : ℝ))) r) =
        !![1, 0, 1, 0; 0, 1, 0, 1; 0, 0, 0, 2 * u 1; 0, 0, 1, 0] := by
      ext r c; simp only [transverseDiffMap, add_apply, ContinuousLinearMap.comp_apply, hf1, hf0, hB, hu1]
      fin_cases r <;> fin_cases c <;>
        simp [projLeft, projRight, prodEucEquiv, EuclideanSpace.single, PiLp.single_apply]
    rw [hm, Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]
  have hdet10 : ∀ u : Euc 2, LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num)
      (discCoreMap4D witnessDisc1) (discCoreMap4D witnessDisc0) u u).toLinearMap = -(2 * u 1) := fun u => by
    have hf0 := (atk_hasFDerivAt_disc0_core u).fderiv
    have hf1 : fderiv ℝ (discCoreMap4D witnessDisc1) u =
        (fderiv ℝ bentDiffeoEuc4 (discCoreMap4D witnessDisc0 u)).comp (fderiv ℝ (discCoreMap4D witnessDisc0) u) :=
      fderiv_comp u (contDiff_bentDiffeoEuc4.differentiable (by simp) _) (atk_hasFDerivAt_disc0_core u).differentiableAt
    have hB := (atk_hasFDerivAt_bentDiffeoEuc4 (discCoreMap4D witnessDisc0 u)).fderiv
    have hu1 : discCoreMap4D witnessDisc0 u 1 = u 1 := by simp [discCoreMap4D, witnessDisc0, scaleNorm16CLE, euc2ProdToEuc4]
    rw [atk_det_eq_matrix_det]
    have hm : (fun r c : Fin 4 =>
        ((transverseDiffMap (show 2 + 2 = 4 by norm_num) (discCoreMap4D witnessDisc1)
          (discCoreMap4D witnessDisc0) u u) (EuclideanSpace.single c (1 : ℝ))) r) =
        !![1, 0, 1, 0; 0, 1, 0, 1; 0, 2 * u 1, 0, 0; 1, 0, 0, 0] := by
      ext r c; simp only [transverseDiffMap, add_apply, ContinuousLinearMap.comp_apply, hf1, hf0, hB, hu1]
      fin_cases r <;> fin_cases c <;>
        simp [projLeft, projRight, prodEucEquiv, EuclideanSpace.single, PiLp.single_apply]
    rw [hm, Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]
  have hxpos1 : xPosEuc4.1 1 = -(1 / 2 : ℝ) := by simp [xPosEuc4]; ring
  have hxneg1 : xNegEuc4.1 1 = 1 / 2 := by simp [xNegEuc4]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold manifoldTransverseSign4D; dsimp only; rw [atkOrientEuc4_chartAt_eq_one, one_mul]
    change transverseSign (show 2 + 2 = 4 by norm_num)
      (discCoreMap4D witnessDisc0) (discCoreMap4D witnessDisc1) xPosEuc4.1 xPosEuc4.1 = 1
    unfold transverseSign; rw [hdet01, hxpos1]; norm_num
  · unfold manifoldTransverseSign4D; dsimp only; rw [atkOrientEuc4_chartAt_eq_one, one_mul]
    change transverseSign (show 2 + 2 = 4 by norm_num)
      (discCoreMap4D witnessDisc0) (discCoreMap4D witnessDisc1) xNegEuc4.1 xNegEuc4.1 = -1
    unfold transverseSign; rw [hdet01, hxneg1]; norm_num
  · unfold manifoldTransverseSign4D; dsimp only; rw [atkOrientEuc4_chartAt_eq_one, one_mul]
    change transverseSign (show 2 + 2 = 4 by norm_num)
      (discCoreMap4D witnessDisc1) (discCoreMap4D witnessDisc0) xPosEuc4.1 xPosEuc4.1 = 1
    unfold transverseSign; rw [hdet10, hxpos1]; norm_num
  · unfold manifoldTransverseSign4D; dsimp only; rw [atkOrientEuc4_chartAt_eq_one, one_mul]
    change transverseSign (show 2 + 2 = 4 by norm_num)
      (discCoreMap4D witnessDisc1) (discCoreMap4D witnessDisc0) xNegEuc4.1 xNegEuc4.1 = -1
    unfold transverseSign; rw [hdet10, hxneg1]; norm_num

lemma atk_exists_diagChart (δ : ControlRadius) (i : Fin 3) :
    Nonempty (SmoothTransverseChart (shellControlAt atkR) δ
      ((∅ : Set Euc4) ∪ ⋃ l : Fin 3, Set.range (atkBoundary l).map)
      (Set.range (atkDisc i).core) (Set.range (atkDual i).core)
      ((atkDisc i).core (atkHitD2 i))) := by
  have hK_cl : IsClosed ((∅ : Set Euc4) ∪ ⋃ l : Fin 3, Set.range (atkBoundary l).map) := by
    rw [empty_union]
    have hcptAtt : CompactSpace attachingRegion := by
      have hsub : IsClosed {p : StandardHandle | (p.1 : Euc 2) ∈ Metric.sphere (0 : Euc 2) 1} :=
        isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)
      exact isCompact_iff_compactSpace.mp hsub.isCompact
    exact isClosed_iUnion_of_finite fun l => (isCompact_range (atkBoundary l).isEmbedding.continuous).isClosed
  have hf_sm : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D (atkDisc i)) OpenD2 :=
    ((atkDisc i).contMDiff_extMap.comp
      (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff).contMDiffOn
  have hg_sm : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞
      (sphereLocalCoreMap4D (atkDual i) (atkHitS2 i)) OpenD2 := by
    have hσ_cd : ContDiff ℝ ∞ (sphereLocalParam4D (atkHitS2 i)) := by
      unfold sphereLocalParam4D; split_ifs
      · exact contDiff_sphereS2HemispherePlus
      · exact contDiff_sphereS2HemisphereMinusOriented
    exact ((atkDual i).contMDiff_extMap.comp (hσ_cd.prodMk contDiff_const).contMDiff).contMDiffOn
  have hsc : sphereLocalCoord4D (atkHitS2 i) = 0 := by
    fin_cases i <;> (ext k; fin_cases k <;> simp [atkHitS2, sphereLocalCoord4D, northPoleS2, atkSouthPoleS2])
  have hsp0 : sphereLocalParam4D (atkHitS2 i) 0 = (atkHitS2 i).1 := by
    fin_cases i
    · ext k; fin_cases k <;> simp [atkHitS2, sphereLocalParam4D, northPoleS2, sphereS2HemispherePlus, stereoDenom]
    · ext k; fin_cases k <;> simp [atkHitS2, sphereLocalParam4D, northPoleS2, sphereS2HemispherePlus, stereoDenom]
    · ext k; fin_cases k <;> simp [atkHitS2, sphereLocalParam4D, atkSouthPoleS2,
        sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus, stereoDenom,
        show ¬ ((1 : ℝ) ≤ 0) by norm_num]
  have hEq_pt : discCoreMap4D (atkDisc i) (atkHitD2 i).1 =
      sphereLocalCoreMap4D (atkDual i) (atkHitS2 i) 0 := by
    have h1 : discCoreMap4D (atkDisc i) (atkHitD2 i).1 = (atkDisc i).core (atkHitD2 i) :=
      (atkDisc i).extMap_eq (atkHitD2 i, atkZeroD2)
    have h2 : sphereLocalCoreMap4D (atkDual i) (atkHitS2 i) 0 = (atkDual i).core (atkHitS2 i) := by
      change (atkDual i).extMap (sphereLocalParam4D (atkHitS2 i) 0, 0) = _
      rw [hsp0]; exact (atkDual i).extMap_eq (atkHitS2 i) atkZeroD2
    rw [h1, h2]
    exact (atk_diag_unique i (atkHitD2 i) (atkHitS2 i)).mpr ⟨rfl, rfl⟩
  have hnot_K : discCoreMap4D (atkDisc i) (atkHitD2 i).1 ∉
      (∅ : Set Euc4) ∪ ⋃ l : Fin 3, Set.range (atkBoundary l).map := by
    rw [empty_union, mem_iUnion]; rintro ⟨l, hl⟩
    have hmem : discCoreMap4D (atkDisc i) (atkHitD2 i).1 ∈ Set.range (atkDual i).framing := by
      rw [hEq_pt]; refine ⟨(atkHitS2 i, atkZeroD2), ?_⟩
      rw [← (atkDual i).extMap_eq (atkHitS2 i) atkZeroD2]
      change (atkDual i).extMap ((atkHitS2 i).1, 0) = (atkDual i).extMap (sphereLocalParam4D (atkHitS2 i) 0, 0)
      rw [hsp0]
    exact Set.disjoint_left.mp (atkDual_disjoint_bdy i l) hmem hl
  have hopen_hit : (atkHitD2 i).1 ∈ OpenD2 := by
    fin_cases i
    · exact witnessHitD2_mem_openD2
    · exact witnessHitD2_mem_openD2
    · exact Metric.mem_ball_self zero_lt_one
  have htrans : IsManifoldTransverseAt 4 (discCoreMap4D (atkDisc i))
      (sphereLocalCoreMap4D (atkDual i) (atkHitS2 i)) (atkHitD2 i).1 0 := by
    have hsign := atk_diag_sign_eq_one i
    rw [hsc] at hsign
    unfold manifoldTransverseSign4D at hsign; dsimp only at hsign
    rw [atkOrientEuc4_chartAt_eq_one, one_mul] at hsign
    intro _
    have hne : LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num)
        (discCoreMap4D (atkDisc i)) (sphereLocalCoreMap4D (atkDual i) (atkHitS2 i))
        (atkHitD2 i).1 0).toLinearMap ≠ 0 := by
      intro h0
      have : transverseSign (show 2 + 2 = 4 by norm_num) (discCoreMap4D (atkDisc i))
          (sphereLocalCoreMap4D (atkDual i) (atkHitS2 i)) (atkHitD2 i).1 0 = 0 := by
        unfold transverseSign; simp [h0]
      change transverseSign (show 2 + 2 = 4 by norm_num) (discCoreMap4D (atkDisc i))
        (sphereLocalCoreMap4D (atkDual i) (atkHitS2 i)) (atkHitD2 i).1 0 = 1 at hsign
      omega
    exact (transverseDiffMap_det_ne_zero_iff (show 2 + 2 = 4 by norm_num) _ _ _ _).mp hne
  obtain ⟨T⟩ := exists_smoothTransverseChart_of_manifold_transverse
    (continuous_shellControlAt atkR) δ hK_cl Metric.isOpen_ball Metric.isOpen_ball
    hf_sm hg_sm hopen_hit (Metric.mem_ball_self zero_lt_one) hEq_pt hnot_K htrans
  have hA_sub : discCoreMap4D (atkDisc i) '' OpenD2 ⊆ Set.range (atkDisc i).core := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨⟨u, Metric.ball_subset_closedBall hu⟩, ((atkDisc i).extMap_eq (⟨u, Metric.ball_subset_closedBall hu⟩, atkZeroD2)).symm⟩
  have hB_sub : sphereLocalCoreMap4D (atkDual i) (atkHitS2 i) '' OpenD2 ⊆ Set.range (atkDual i).core := by
    rintro _ ⟨u, _, rfl⟩
    have hmem : sphereLocalParam4D (atkHitS2 i) u ∈ SphereS2 := by
      unfold sphereLocalParam4D; split_ifs
      · exact sphereS2HemispherePlus_mem_sphere u
      · exact sphereS2HemisphereMinusOriented_mem_sphere u
    exact ⟨⟨sphereLocalParam4D (atkHitS2 i) u, hmem⟩, ((atkDual i).extMap_eq ⟨_, hmem⟩ atkZeroD2).symm⟩
  exact ⟨{
    chart := T.chart
    center_eq := by rw [T.center_eq]; exact (atkDisc i).extMap_eq (atkHitD2 i, atkZeroD2)
    scale_four := T.scale_four
    imgBall_small := T.imgBall_small
    planeA_subset := T.planeA_subset.trans hA_sub
    planeB_subset := T.planeB_subset.trans hB_sub }⟩


end Poincare4DModern.Core
