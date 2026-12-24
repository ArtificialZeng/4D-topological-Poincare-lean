import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_SmoothNeckCapCoordinates5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_SmoothDoubleTubeAlgebra5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Inverse cap chart coordinates and exact reconstruction of the stretched
spherical caps from the Euclidean blend's horizontal variables. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold RealInnerProductSpace

/-- Inverse of doubled, unoriented southern stereographic coordinates. -/
def neckSouthStereoInv (u : Euc 2) : Euc 3 :=
  sphereS2HemisphereMinus ((1/2:ℝ) • u)

/-- Gnomonic inverse on the hemisphere whose prescribed sign is σ = ±1. -/
def neckGnomonicInv (σ : ℝ) (u : Euc 2) : Euc 3 :=
  unitVec3 (WithLp.toLp 2 ![u 0,u 1,σ])

lemma neckSouthStereoInv_roundtrip (w : SphereS2) (hw : w.1 2 < 1) :
    neckSouthStereoInv (neckSouthStereo w.1) = w.1 := by
  have h := sphereLocalParam4D_sphereLocalInv4D southPoleS2 w.2 (by
    change (if (0:ℝ)≤ -1 then 1+w.1 2≠0 else 1-w.1 2≠0)
    norm_num; exact sub_ne_zero.mpr (ne_of_gt hw))
  have hp : ¬ (0:ℝ) ≤ southPoleS2.1 2 := by change ¬(0:ℝ)≤ -1; norm_num
  rw [sphereLocalParam4D,if_neg hp,sphereLocalInv4D,if_neg hp] at h
  unfold sphereS2HemisphereMinusOriented at h
  rw [neckSouthStereoInv]
  convert h using 1
  congr 1
  ext i;fin_cases i <;> simp [neckSouthStereo] <;> ring

lemma neckGnomonicInv_roundtrip_north (w : SphereS2) (hw : 0 < w.1 2) :
    neckGnomonicInv 1 (neckPolarGnomonic w.1) = w.1 := by
  have heq : (WithLp.toLp 2 ![(neckPolarGnomonic w.1) 0,(neckPolarGnomonic w.1) 1,(1:ℝ)] : Euc 3)
      = (w.1 2)⁻¹ • w.1 := by
    ext i;fin_cases i <;> simp [neckPolarGnomonic,abs_of_pos hw,div_eq_mul_inv,hw.ne'] <;> ring
  rw [neckGnomonicInv,heq,unitVec3,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hw),
    mem_sphere_zero_iff_norm.mp w.2,mul_one,inv_inv,smul_smul,mul_inv_cancel₀ hw.ne',one_smul]

lemma neckGnomonicInv_roundtrip_south (w : SphereS2) (hw : w.1 2 < 0) :
    neckGnomonicInv (-1) (neckPolarGnomonic w.1) = w.1 := by
  have hpos : 0 < -w.1 2 := by linarith
  have heq : (WithLp.toLp 2 ![(neckPolarGnomonic w.1) 0,(neckPolarGnomonic w.1) 1,(-1:ℝ)] : Euc 3)
      = (-w.1 2)⁻¹ • w.1 := by
    ext i;fin_cases i <;> simp [neckPolarGnomonic,abs_of_neg hw,div_eq_mul_inv] <;> ring_nf
    rw [mul_inv_cancel₀ (ne_of_lt hw)]
  rw [neckGnomonicInv,heq,unitVec3,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hpos),
    mem_sphere_zero_iff_norm.mp w.2,mul_one,inv_inv,smul_smul,mul_inv_cancel₀ hpos.ne',one_smul]

lemma contDiff_neckSouthStereoInv : ContDiff ℝ ∞ neckSouthStereoInv :=
  contDiff_sphereS2HemisphereMinus.comp (contDiff_id.const_smul _)

lemma contDiffAt_neckGnomonicInv (σ : ℝ) (hσ : σ≠0) (u : Euc 2) :
    ContDiffAt ℝ ∞ (neckGnomonicInv σ) u := by
  let f : Euc 2 → Euc 3 := fun x => WithLp.toLp 2 ![x 0,x 1,σ]
  have hf : ContDiff ℝ ∞ f := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff.comp
    (contDiff_pi.mpr fun i => match i with
      | 0 => (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 2)).contDiff
      | 1 => (EuclideanSpace.proj (𝕜 := ℝ) (1:Fin 2)).contDiff
      | 2 => contDiff_const)
  have hfu : f u ≠ 0 := by
    intro he
    apply hσ
    exact congrArg (fun x : Euc 3 => x 2) he
  exact (contDiffAt_unitVec3 hfu).comp u hf.contDiffAt

/-- Reconstruction of the reparametrized G cap in the exact blend coordinates. -/
theorem neckSouthStereoInv_scaledCap {δ : ℝ} (hδ : 0<δ) {u : Euc 2}
    (hu : ‖u‖<3) :
    neckSouthStereoInv (δ • blendCapMap 0 u) =
      mobiusBoostZ (mobiusSouthParam δ) (smoothSouthCapDisk u) := by
  let w : SphereS2 := ⟨smoothSouthCapDisk u,smoothSouthCapDisk_mem_sphere hu⟩
  let μ := mobiusSouthParam δ
  have hμ : |μ|<1 := mobiusSouthParam_abs_lt_one hδ
  let t : SphereS2 := ⟨mobiusBoostZ μ w.1,mobiusBoostZ_mem_sphere hμ w⟩
  have hw : w.1 2<1 := by
    change smoothSouthCapLat (u 0^2+u 1^2)<1
    have hsq : u 0^2+u 1^2<9 := by
      rw [← show ‖u‖^2=u 0^2+u 1^2 by
        rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two];simp [Real.norm_eq_abs,sq_abs]]
      nlinarith [norm_nonneg u]
    linarith [(smoothSouthCapLat_bounds (by positivity) hsq).2.1]
  have hd : 0<1+μ*w.1 2 := mobiusBoostZ_denom_pos hμ
  have ht : t.1 2<1 := by
    change (w.1 2+μ)/(1+μ*w.1 2)<1
    apply (div_lt_iff₀ hd).mpr
    nlinarith [mul_pos (show 0<1-μ by linarith [(abs_lt.mp hμ).2])
      (show 0<1-w.1 2 by linarith)]
  rw [← neckSouthStereo_scaled_smoothSouthCapDisk hδ hu]
  exact neckSouthStereoInv_roundtrip t ht

/-- Reconstruction of the stretched north cap using gnomonic coordinates. -/
theorem neckGnomonicInv_scaledNorthCap {δ : ℝ} (hδ : 0<δ) {u : Euc 2}
    (hu : ‖u‖<3) :
    neckGnomonicInv 1 (δ • blendCapMap 1 u) =
      sphereLatStretch δ⁻¹ (smoothNorthCapDiskL u) := by
  let w : SphereS2 := ⟨smoothNorthCapDiskL u,smoothNorthCapDiskL_mem_sphere hu⟩
  let t : SphereS2 := ⟨sphereLatStretch δ⁻¹ w.1,sphereLatStretch_mem_sphere (inv_pos.mpr hδ) w⟩
  have hsq : u 0^2+u 1^2<9 := by
    rw [← show ‖u‖^2=u 0^2+u 1^2 by
      rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two];simp [Real.norm_eq_abs,sq_abs]]
    nlinarith [norm_nonneg u]
  have hw : 0<w.1 2 := (smoothNorthCapLatL_bounds (by positivity) hsq).1
  have ht : 0<t.1 2 := by
    change 0<δ⁻¹*w.1 2/Real.sqrt (w.1 0^2+w.1 1^2+(δ⁻¹*w.1 2)^2)
    exact div_pos (mul_pos (inv_pos.mpr hδ) hw)
      (Real.sqrt_pos.mpr (sphereLatStretch_rad_pos (inv_pos.mpr hδ)))
  rw [← neckPolarGnomonic_scaled_smoothNorthCapDiskL hδ hu]
  exact neckGnomonicInv_roundtrip_north t ht

/-- Reconstruction of the stretched south cap using gnomonic coordinates. -/
theorem neckGnomonicInv_scaledSouthCap {δ : ℝ} (hδ : 0<δ) {u : Euc 2}
    (hu : ‖u‖<3) :
    neckGnomonicInv (-1) (δ • blendCapMap 1 u) =
      sphereLatStretch δ⁻¹ (smoothSouthCapDiskL u) := by
  let w : SphereS2 := ⟨smoothSouthCapDiskL u,smoothSouthCapDiskL_mem_sphere hu⟩
  let t : SphereS2 := ⟨sphereLatStretch δ⁻¹ w.1,sphereLatStretch_mem_sphere (inv_pos.mpr hδ) w⟩
  have hsq : u 0^2+u 1^2<9 := by
    rw [← show ‖u‖^2=u 0^2+u 1^2 by
      rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two];simp [Real.norm_eq_abs,sq_abs]]
    nlinarith [norm_nonneg u]
  have hw : w.1 2<0 := by
    change -smoothNorthCapLatL (u 0^2+u 1^2)<0
    linarith [(smoothNorthCapLatL_bounds (by positivity) hsq).1]
  have ht : t.1 2<0 := by
    change δ⁻¹*w.1 2/Real.sqrt (w.1 0^2+w.1 1^2+(δ⁻¹*w.1 2)^2)<0
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (inv_pos.mpr hδ) hw)
      (Real.sqrt_pos.mpr (sphereLatStretch_rad_pos (inv_pos.mpr hδ)))
  rw [← neckPolarGnomonic_scaled_smoothSouthCapDiskL hδ hu]
  exact neckGnomonicInv_roundtrip_south t ht

#print axioms neckSouthStereoInv_scaledCap
#print axioms neckGnomonicInv_scaledNorthCap
#print axioms neckGnomonicInv_scaledSouthCap

end Poincare4DModern.Outer
