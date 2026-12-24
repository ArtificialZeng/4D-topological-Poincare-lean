import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_EuclideanNeckPrimitives5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# W2-A6 Euclidean Neck Primitives & Building Blocks

Compiled replacement re-exporting every public theorem/lemma of the primitive sections
of `BKKPR20_Step3_EuclideanNeckModel5D` (extracted by S3 into
`BKKPR20_Step3_EuclideanNeckPrimitives5D`) under the `_A6` suffix, together with:
- a compiled counterexample `sphereLatStretch_smoothNorthCapDiskL_xy_uninverted_false_A6`
  confirming that the original uninverted north-cap stretch (`sphereLatStretch δ`) is false
  and must be `sphereLatStretch δ⁻¹`;
- clean reusable Euclidean, `GL₂⁺` path, and 1D bump helpers used by the modular proof of
  `exists_euclidean_neck_blend_4d_A6`.
-/

set_option autoImplicit false

noncomputable section

open scoped Topology Manifold ContDiff BigOperators
open Set Metric Filter Poincare4DModern.Core Poincare4DModern.DiffTop

namespace Poincare4DModern.Outer

/-! ## Section 1 — `_A6` Re-exports of All Primitive Theorems -/

section PrimitiveReexportsA6

lemma rot2Mat_contDiff_A6 : ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => rot2Mat p.1 p.2) :=
  rot2Mat_contDiff

lemma rot2Mat_norm_sq_A6 (α : ℝ) (u : Euc 2) :
    rot2Mat α u 0 ^ 2 + rot2Mat α u 1 ^ 2 = u 0 ^ 2 + u 1 ^ 2 :=
  rot2Mat_norm_sq α u

lemma rot2Mat_zero_A6 (u : Euc 2) : rot2Mat 0 u = u :=
  rot2Mat_zero u

lemma rot2Mat_add_A6 (α β : ℝ) (u : Euc 2) : rot2Mat α (rot2Mat β u) = rot2Mat (α + β) u :=
  rot2Mat_add α β u

lemma rot2Mat_neg_cancel_A6 (α : ℝ) (u : Euc 2) : rot2Mat (-α) (rot2Mat α u) = u :=
  rot2Mat_neg_cancel α u

lemma exists_angle_cos_sin_euc2_A6 {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    ∃ θ : ℝ, Real.cos θ = c ∧ Real.sin θ = s :=
  exists_angle_cos_sin_euc2 hcs

lemma exists_rot2Mat_align_posY_A6 (v : Euc 2) (hv : v ≠ 0) :
    ∃ θ : ℝ, rot2Mat (-θ) v = WithLp.toLp 2 ![0, ‖v‖] :=
  exists_rot2Mat_align_posY v hv

lemma swirlBump_contDiff_A6 (r₀ : ℝ) : ContDiff ℝ ∞ (swirlBump r₀) :=
  swirlBump_contDiff r₀

lemma swirlBump_eq_one_A6 {r₀ : ℝ} (hr₀ : 0 < r₀) {u : Euc 2} (hu : ‖u‖ ≤ r₀ / 2) :
    swirlBump r₀ u = 1 :=
  swirlBump_eq_one hr₀ hu

lemma swirlBump_eq_zero_A6 {r₀ : ℝ} (hr₀ : 0 < r₀) {u : Euc 2} (hu : r₀ ≤ ‖u‖) :
    swirlBump r₀ u = 0 :=
  swirlBump_eq_zero hr₀ hu

lemma swirl2D_contDiff_A6 (θ r₀ : ℝ) : ContDiff ℝ ∞ (swirl2D θ r₀) :=
  swirl2D_contDiff θ r₀

lemma swirl2D_norm_sq_A6 (θ r₀ : ℝ) (u : Euc 2) :
    swirl2D θ r₀ u 0 ^ 2 + swirl2D θ r₀ u 1 ^ 2 = u 0 ^ 2 + u 1 ^ 2 :=
  swirl2D_norm_sq θ r₀ u

lemma swirl2D_norm_A6 (θ r₀ : ℝ) (u : Euc 2) : ‖swirl2D θ r₀ u‖ = ‖u‖ :=
  swirl2D_norm θ r₀ u

lemma swirl2D_inv_A6 (θ r₀ : ℝ) (u : Euc 2) : swirl2D (-θ) r₀ (swirl2D θ r₀ u) = u :=
  swirl2D_inv θ r₀ u

lemma swirl2D_bijective_A6 (θ r₀ : ℝ) : Function.Bijective (swirl2D θ r₀) :=
  swirl2D_bijective θ r₀

lemma swirl2D_bijective_fderiv_A6 (θ r₀ : ℝ) (u : Euc 2) :
    Function.Bijective (fderiv ℝ (swirl2D θ r₀) u) :=
  swirl2D_bijective_fderiv θ r₀ u

lemma swirl2D_eq_self_of_ge_A6 {θ r₀ : ℝ} (hr₀ : 0 < r₀) {u : Euc 2} (hu : r₀ ≤ ‖u‖) :
    swirl2D θ r₀ u = u :=
  swirl2D_eq_self_of_ge hr₀ hu

lemma swirl2D_eq_rot2_of_le_A6 {θ r₀ : ℝ} (hr₀ : 0 < r₀) {u : Euc 2} (hu : ‖u‖ ≤ r₀ / 2) :
    swirl2D θ r₀ u = rot2Mat θ u :=
  swirl2D_eq_rot2_of_le hr₀ hu

lemma swirl2D_zero_A6 (θ r₀ : ℝ) : swirl2D θ r₀ 0 = 0 :=
  swirl2D_zero θ r₀

lemma neckHeightReparam_contDiff_A6 (δ c₀ c₁ : ℝ) : ContDiff ℝ ∞ (neckHeightReparam δ c₀ c₁) :=
  neckHeightReparam_contDiff δ c₀ c₁

lemma neckHeightReparam_of_le_A6 (δ c₀ c₁ : ℝ) {x : ℝ} (hx : x ≤ -1 / 2) :
    neckHeightReparam δ c₀ c₁ x = -1 + δ * c₀ * (x + 1) :=
  neckHeightReparam_of_le δ c₀ c₁ hx

lemma neckHeightReparam_of_ge_A6 (δ c₀ c₁ : ℝ) {x : ℝ} (hx : 1 / 2 ≤ x) :
    neckHeightReparam δ c₀ c₁ x = 1 + δ * c₁ * (x - 1) :=
  neckHeightReparam_of_ge δ c₀ c₁ hx

lemma hasDerivAt_neckHeightReparam_A6 (δ c₀ c₁ x : ℝ) :
    HasDerivAt (neckHeightReparam δ c₀ c₁)
      (deriv Real.smoothTransition (x + 1 / 2) * (2 - δ * c₀ * (x + 1) + δ * c₁ * (x - 1)) +
        (1 - Real.smoothTransition (x + 1 / 2)) * (δ * c₀) +
        Real.smoothTransition (x + 1 / 2) * (δ * c₁)) x :=
  hasDerivAt_neckHeightReparam δ c₀ c₁ x

lemma deriv_smoothTransition_nonneg_e5d_A6 (t : ℝ) : 0 ≤ deriv Real.smoothTransition t :=
  deriv_smoothTransition_nonneg_e5d t

lemma deriv_neckHeightReparam_ge_A6 {δ c₀ c₁ : ℝ} (hδ : 0 < δ) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hsmall : δ * (c₀ + c₁) ≤ 1 / 2) (x : ℝ) :
    min (δ * c₀) (δ * c₁) ≤ deriv (neckHeightReparam δ c₀ c₁) x ∧
    (x ∈ Set.Icc (-3 / 8 : ℝ) (3 / 8) →
      deriv Real.smoothTransition (x + 1 / 2) ≤ deriv (neckHeightReparam δ c₀ c₁) x) :=
  deriv_neckHeightReparam_ge hδ hc₀ hc₁ hsmall x

lemma strictMono_neckHeightReparam_A6 {δ c₀ c₁ : ℝ} (hδ : 0 < δ) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hsmall : δ * (c₀ + c₁) ≤ 1 / 2) : StrictMono (neckHeightReparam δ c₀ c₁) :=
  strictMono_neckHeightReparam hδ hc₀ hc₁ hsmall

lemma deriv_smoothSouthCapLat_pos_A6 {t : ℝ} (ht0 : 0 ≤ t) (ht9 : t < 9) :
    0 < deriv smoothSouthCapLat t :=
  deriv_smoothSouthCapLat_pos ht0 ht9

lemma deriv_smoothNorthCapLatL_neg_A6 {t : ℝ} (ht0 : 0 ≤ t) (ht9 : t < 9) :
    deriv smoothNorthCapLatL t < 0 :=
  deriv_smoothNorthCapLatL_neg ht0 ht9

lemma contDiffAt_southCapBlowupScale_A6 {t : ℝ} (ht0 : 0 ≤ t) (ht9 : t < 9) :
    ContDiffAt ℝ ∞ southCapBlowupScale t :=
  contDiffAt_southCapBlowupScale ht0 ht9

lemma southCapBlowupScale_pos_A6 {t : ℝ} (ht0 : 0 ≤ t) (ht9 : t < 9) :
    0 < southCapBlowupScale t :=
  southCapBlowupScale_pos ht0 ht9

lemma contDiffAt_northCapBlowupScale_A6 {t : ℝ} (ht0 : 0 ≤ t) (ht9 : t < 9) :
    ContDiffAt ℝ ∞ northCapBlowupScale t :=
  contDiffAt_northCapBlowupScale ht0 ht9

lemma northCapBlowupScale_pos_A6 {t : ℝ} (ht0 : 0 ≤ t) (ht9 : t < 9) :
    0 < northCapBlowupScale t :=
  northCapBlowupScale_pos ht0 ht9

lemma southCapBlowupScale_radDeriv_pos_A6 {t : ℝ} (ht0 : 0 ≤ t) (ht9 : t < 9) :
    0 < southCapBlowupScale t + 2 * t * deriv southCapBlowupScale t :=
  southCapBlowupScale_radDeriv_pos ht0 ht9

lemma northCapBlowupScale_radDeriv_pos_A6 {t : ℝ} (ht0 : 0 ≤ t) (ht9 : t < 9) :
    0 < northCapBlowupScale t + 2 * t * deriv northCapBlowupScale t :=
  northCapBlowupScale_radDeriv_pos ht0 ht9

lemma blendCapScale_pos_A6 {lam t : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (ht0 : 0 ≤ t) (ht9 : t < 9) :
    0 < blendCapScale lam t :=
  blendCapScale_pos h0 h1 ht0 ht9

lemma contDiffAt_blendCapMap_A6 {lam : ℝ} {w : Euc 2} (hw : ‖w‖ < 3) :
    ContDiffAt ℝ ∞ (fun p : ℝ × Euc 2 => blendCapMap p.1 p.2) (lam, w) :=
  contDiffAt_blendCapMap hw

lemma blendCapMap_injOn_A6 {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    Set.InjOn (blendCapMap lam) {w : Euc 2 | ‖w‖ < 3} :=
  blendCapMap_injOn h0 h1

lemma blendCapMap_det_pos_A6 {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) {w : Euc 2} (hw : ‖w‖ < 3) :
    0 < LinearMap.det (fderiv ℝ (blendCapMap lam) w).toLinearMap :=
  blendCapMap_det_pos h0 h1 hw

lemma mobiusSouthParam_abs_lt_one_A6 {δ : ℝ} (hδ : 0 < δ) : |mobiusSouthParam δ| < 1 :=
  mobiusSouthParam_abs_lt_one hδ

lemma mobiusBoostZ_smoothSouthCapDisk_xy_A6 {δ : ℝ} (hδ : 0 < δ) {w : Euc 2} (hw : ‖w‖ < 3) :
    let u := mobiusBoostZ (mobiusSouthParam δ) (smoothSouthCapDisk w)
    let z := smoothSouthCapLat (w 0 ^ 2 + w 1 ^ 2)
    WithLp.toLp 2 ![u 0, u 1] =
      (δ * ((1 - z) / ((1 - z) + δ ^ 2 * (1 + z)))) • blendCapMap 0 w :=
  mobiusBoostZ_smoothSouthCapDisk_xy hδ hw

/-- Corrected north-cap stretch identity using `sphereLatStretch δ⁻¹`. -/
lemma sphereLatStretch_smoothNorthCapDiskL_xy_A6 {δ : ℝ} (hδ : 0 < δ) {w : Euc 2} (hw : ‖w‖ < 3) :
    let u := sphereLatStretch δ⁻¹ (smoothNorthCapDiskL w)
    let z := smoothNorthCapLatL (w 0 ^ 2 + w 1 ^ 2)
    WithLp.toLp 2 ![u 0, u 1] =
      (δ * (z / Real.sqrt (δ ^ 2 * (1 - z ^ 2) + z ^ 2))) • blendCapMap 1 w :=
  sphereLatStretch_smoothNorthCapDiskL_xy hδ hw

/-- Compiled refutation of the original uninverted stretch statement (`sphereLatStretch δ`
instead of `sphereLatStretch δ⁻¹`), evaluated at `δ = 1/2` and `w = (1/2, 0)`. -/
theorem sphereLatStretch_smoothNorthCapDiskL_xy_uninverted_false_A6 :
    ¬ (∀ {δ : ℝ} (_hδ : 0 < δ) {w : Euc 2} (_hw : ‖w‖ < 3),
      let u := sphereLatStretch δ (smoothNorthCapDiskL w)
      let z := smoothNorthCapLatL (w 0 ^ 2 + w 1 ^ 2)
      WithLp.toLp 2 ![u 0, u 1] =
        (δ * (z / Real.sqrt (δ ^ 2 * (1 - z ^ 2) + z ^ 2))) • blendCapMap 1 w) := by
  intro hfalse
  let w : Euc 2 := WithLp.toLp 2 ![1 / 2, 0]
  have hw_norm : ‖w‖ = 1 / 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [w]
  have hw_lt : ‖w‖ < 3 := by rw [hw_norm]; norm_num
  have hspec := hfalse (δ := (1 / 2 : ℝ)) (by norm_num) hw_lt
  have h0 := congrArg (fun v : Euc 2 => v 0) hspec
  have ht_eq : w 0 ^ 2 + w 1 ^ 2 = 1 / 4 := by simp [w]; norm_num
  have hz_eq : smoothNorthCapLatL (w 0 ^ 2 + w 1 ^ 2) = 127 / 128 := by
    rw [ht_eq, smoothNorthCapLatL_of_le (by norm_num)]; norm_num
  have hs_eq : smoothNorthCapScaleL (w 0 ^ 2 + w 1 ^ 2) = Real.sqrt (255 / 4096) := by
    rw [ht_eq, smoothNorthCapScaleL_of_le (by norm_num)]; norm_num
  have hs_pos : 0 < smoothNorthCapScaleL (w 0 ^ 2 + w 1 ^ 2) := by
    rw [hs_eq]; exact Real.sqrt_pos.mpr (by norm_num)
  have hsq_xy : (smoothNorthCapScaleL (w 0 ^ 2 + w 1 ^ 2) * w 0) ^ 2 +
      (smoothNorthCapScaleL (w 0 ^ 2 + w 1 ^ 2) * w 1) ^ 2 = 255 / 16384 := by
    have hw0 : w 0 = 1 / 2 := by simp [w]
    have hw1 : w 1 = 0 := by simp [w]
    rw [hs_eq, hw0, hw1, mul_zero, zero_pow two_ne_zero, add_zero, mul_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num
  have hdenR : Real.sqrt ((1 / 2 : ℝ) ^ 2 * (1 - (127 / 128 : ℝ) ^ 2) + (127 / 128 : ℝ) ^ 2) =
      Real.sqrt (64771 / 65536) := by
    congr 1; norm_num
  simp only [sphereLatStretch, smoothNorthCapDiskL, blendCapMap, blendCapScale, northCapBlowupScale,
    WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, PiLp.smul_apply, smul_eq_mul, sub_self, zero_mul,
    zero_add, one_mul] at h0
  rw [hz_eq, hsq_xy, hdenR, hs_eq] at h0
  have hdenL_val : (255 / 16384 : ℝ) + (1 / 2 * (127 / 128)) ^ 2 = 17149 / 65536 := by norm_num
  have hw0 : w 0 = 1 / 2 := by simp [w]
  rw [hdenL_val, hw0] at h0
  have hc_pos : 0 < Real.sqrt (255 / 4096) * (1 / 2 : ℝ) := by positivity
  have h1 : 1 / Real.sqrt (17149 / 65536 : ℝ) = (1 / 2) / Real.sqrt (64771 / 65536 : ℝ) := by
    have h0' : (Real.sqrt (255 / 4096) * (1 / 2 : ℝ)) * (1 / Real.sqrt (17149 / 65536 : ℝ)) =
        (Real.sqrt (255 / 4096) * (1 / 2 : ℝ)) * ((1 / 2) / Real.sqrt (64771 / 65536 : ℝ)) := by
      have hL : (Real.sqrt (255 / 4096) * (1 / 2 : ℝ)) / Real.sqrt (17149 / 65536 : ℝ) =
          (Real.sqrt (255 / 4096) * (1 / 2 : ℝ)) * (1 / Real.sqrt (17149 / 65536 : ℝ)) := by ring
      have hR : (1 / 2 : ℝ) * (127 / 128 / Real.sqrt (64771 / 65536 : ℝ)) *
            (1 / (127 / 128) * Real.sqrt (255 / 4096) * (1 / 2)) =
          (Real.sqrt (255 / 4096) * (1 / 2 : ℝ)) * ((1 / 2) / Real.sqrt (64771 / 65536 : ℝ)) := by
        ring
      linarith
    exact mul_left_cancel₀ hc_pos.ne' h0'
  have hsq1 := congrArg (fun x : ℝ => x ^ 2) h1
  rw [div_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hsq1
  norm_num at hsq1

end PrimitiveReexportsA6

/-! ## Section 2 — Reusable Euclidean, `GL₂⁺` Path, and 1D Bump Helpers -/

section HelpersA6

def euc4ToEuc2ProdCLE_A6 : Euc4 ≃L[ℝ] Euc 2 × Euc 2 :=
  ({ toFun := euc4ToEuc2Prod
     invFun := euc2ProdToEuc4
     left_inv := euc2ProdToEuc4_euc4ToEuc2Prod
     right_inv := euc4ToEuc2Prod_euc2ProdToEuc4
     map_add' := fun _ _ => Prod.ext
       (PiLp.ext fun i => match i with | 0 => rfl | 1 => rfl)
       (PiLp.ext fun i => match i with | 0 => rfl | 1 => rfl)
     map_smul' := fun _ _ => Prod.ext
       (PiLp.ext fun i => match i with | 0 => rfl | 1 => rfl)
       (PiLp.ext fun i => match i with | 0 => rfl | 1 => rfl) } :
    Euc4 ≃ₗ[ℝ] Euc 2 × Euc 2).toContinuousLinearEquiv

def euc4IncL_A6 : Euc 2 →L[ℝ] Euc4 :=
  euc4ToEuc2ProdCLE_A6.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2))

def euc4IncR_A6 : Euc 2 →L[ℝ] Euc4 :=
  euc4ToEuc2ProdCLE_A6.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ (Euc 2) (Euc 2))

def euc4PrjL_A6 : Euc4 →L[ℝ] Euc 2 :=
  (ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)).comp euc4ToEuc2ProdCLE_A6.toContinuousLinearMap

def euc4PrjR_A6 : Euc4 →L[ℝ] Euc 2 :=
  (ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)).comp euc4ToEuc2ProdCLE_A6.toContinuousLinearMap

lemma euc4IncL_A6_apply (v : Euc 2) : euc4IncL_A6 v = euc2ProdToEuc4 (v, 0) := rfl

lemma euc4PrjL_A6_apply (z : Euc4) : euc4PrjL_A6 z = (euc4ToEuc2Prod z).1 := rfl

lemma euc4PrjR_A6_apply (z : Euc4) : euc4PrjR_A6 z = (euc4ToEuc2Prod z).2 := rfl

lemma norm_euc4IncL_A6_eq (v : Euc 2) : ‖euc4IncL_A6 v‖ = ‖v‖ := by
  have hsq : ‖euc4IncL_A6 v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
    simp [euc4IncL_A6, euc4ToEuc2ProdCLE_A6, euc2ProdToEuc4]
  nlinarith [norm_nonneg (euc4IncL_A6 v), norm_nonneg v]

lemma opNorm_euc4IncL_A6_le : ‖euc4IncL_A6‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    rw [one_mul, norm_euc4IncL_A6_eq]

lemma norm_euc4PrjL_A6_le (z : Euc4) : ‖(euc4ToEuc2Prod z).1‖ ≤ ‖z‖ := by
  have hsq : ‖(euc4ToEuc2Prod z).1‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
    simp [euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (z 2), sq_nonneg (z 3)]
  nlinarith [norm_nonneg (euc4ToEuc2Prod z).1, norm_nonneg z]

lemma norm_euc4PrjR_A6_le (z : Euc4) : ‖(euc4ToEuc2Prod z).2‖ ≤ ‖z‖ := by
  have hsq : ‖(euc4ToEuc2Prod z).2‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
    simp [euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
  nlinarith [norm_nonneg (euc4ToEuc2Prod z).2, norm_nonneg z]

lemma opNorm_euc4PrjL_A6_le : ‖euc4PrjL_A6‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
    rw [one_mul]; exact norm_euc4PrjL_A6_le z

lemma opNorm_euc4IncR_comp_prjR_A6_le : ‖euc4IncR_A6.comp euc4PrjR_A6‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    rw [one_mul]
    have hsq : ‖(euc4IncR_A6.comp euc4PrjR_A6) v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_four]
      simp [euc4IncR_A6, euc4PrjR_A6, euc4ToEuc2ProdCLE_A6, euc4ToEuc2Prod, euc2ProdToEuc4,
        Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    nlinarith [norm_nonneg ((euc4IncR_A6.comp euc4PrjR_A6) v), norm_nonneg v]

lemma norm_sq_euc4_split_A6 (z : Euc4) :
    ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 + z 2 ^ 2 + z 3 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
  simp [euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]

lemma toMatrix_basisFun_apply_A6 {n : ℕ} (L : Euc n →ₗ[ℝ] Euc n) (i j : Fin n) :
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis L i j =
      L (EuclideanSpace.single j (1 : ℝ)) i := by
  rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
  have hkj : (EuclideanSpace.basisFun (Fin n) ℝ) j = EuclideanSpace.single j (1 : ℝ) := by
    ext k; simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single]
  rw [hkj]

lemma exists_pos_lower_bound_deriv_smoothTransition_A6 {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ Set.Icc a b, c ≤ deriv Real.smoothTransition x := by
  have hcont : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 2)).continuous_deriv (by simp)
  have hne : (Set.Icc a b).Nonempty := ⟨a, le_rfl, hab⟩
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne hcont.continuousOn
  exact ⟨deriv Real.smoothTransition x₀, deriv_smoothTransition_pos (lt_of_lt_of_le ha hx₀.1)
    (lt_of_le_of_lt hx₀.2 hb), fun x hx => hmin hx⟩

lemma deriv_smoothTransition_one_A6 : deriv Real.smoothTransition 1 = 0 := by
  have hd1 := ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) (1 : ℝ)).hasDerivAt
  have hright : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝[>] (1 : ℝ)] slope Real.smoothTransition 1 := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [slope_def_field, Real.smoothTransition.one_of_one_le (mem_Ioi.mp hs).le,
      Real.smoothTransition.one_of_one_le le_rfl, sub_self, zero_div]
  have htend : Tendsto (slope Real.smoothTransition 1) (𝓝[>] (1 : ℝ)) (𝓝 (deriv Real.smoothTransition 1)) :=
    (hasDerivAt_iff_tendsto_slope.mp hd1).mono_left
      (nhdsWithin_mono (1 : ℝ) fun s hs => ne_of_gt (mem_Ioi.mp hs))
  exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' hright)

/-- Smooth `GL₂⁺` path connecting two orientation-preserving invertible 2D linear maps. -/
lemma exists_gl2Pos_smoothPath_A6
    (P₀ P₁ : Euc 2 →L[ℝ] Euc 2)
    (hP₀_det : 0 < LinearMap.det P₀.toLinearMap) (hP₁_det : 0 < LinearMap.det P₁.toLinearMap) :
    ∃ P : ℝ → Euc 2 →L[ℝ] Euc 2,
      ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => P p.1 p.2) ∧
      (∀ s ≤ 0, P s = P₀) ∧ (∀ s ≥ 1, P s = P₁) ∧
      (∀ s, Function.Bijective (P s)) := by
  have hP0_bij : Function.Bijective P₀ := by
    have hk : LinearMap.ker P₀.toLinearMap = ⊥ := by
      by_contra h
      exact hP₀_det.ne' (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr h)
    have hinj : Function.Injective P₀.toLinearMap := LinearMap.ker_eq_bot.mp hk
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let eP0 : Euc 2 ≃L[ℝ] Euc 2 :=
    (LinearEquiv.ofBijective P₀.toLinearMap hP0_bij).toContinuousLinearEquiv
  let Q : Euc 2 →L[ℝ] Euc 2 := eP0.symm.toContinuousLinearMap.comp P₁
  have hQ_det : 0 < LinearMap.det Q.toLinearMap := by
    have hmul : P₀.toLinearMap.comp Q.toLinearMap = P₁.toLinearMap := by
      apply LinearMap.ext; intro v
      change eP0 (eP0.symm (P₁ v)) = P₁ v
      exact eP0.apply_symm_apply (P₁ v)
    have hd := congrArg LinearMap.det hmul
    rw [LinearMap.det_comp] at hd
    nlinarith
  let a := (Q (WithLp.toLp 2 ![1, 0])) 0
  let b := (Q (WithLp.toLp 2 ![0, 1])) 0
  let c := (Q (WithLp.toLp 2 ![1, 0])) 1
  let d := (Q (WithLp.toLp 2 ![0, 1])) 1
  have hQ_mat : ∀ v : Euc 2, Q v = WithLp.toLp 2 ![a * v 0 + b * v 1, c * v 0 + d * v 1] := fun v => by
    have hv : v = v 0 • WithLp.toLp 2 ![1, 0] + v 1 • WithLp.toLp 2 ![0, 1] := by
      refine PiLp.ext fun i => match i with | 0 => by simp | 1 => by simp
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul]
    refine PiLp.ext fun i => match i with
      | 0 => by simp [a, b]; ring
      | 1 => by simp [c, d]; ring
  have hdet_abcd : 0 < a * d - b * c := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two] at hQ_det
    simp only [toMatrix_basisFun_apply_A6, ContinuousLinearMap.coe_coe] at hQ_det
    have hsingle0 : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) = WithLp.toLp 2 ![1, 0] := by
      ext i; fin_cases i <;> simp
    have hsingle1 : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) = WithLp.toLp 2 ![0, 1] := by
      ext i; fin_cases i <;> simp
    rw [hsingle0, hsingle1] at hQ_det
    exact hQ_det
  have hlin : ∀ t : ℝ, ∃ L : Euc 2 →L[ℝ] Euc 2, ∀ v, gl2PosPath a b c d t v = L v :=
    gl2PosPath_linear a b c d
  choose Lq hLq using hlin
  refine ⟨fun s => P₀.comp (Lq s), ?_, ?_, ?_, ?_⟩
  · have heq : (fun p : ℝ × Euc 2 => (P₀.comp (Lq p.1)) p.2) = fun p => P₀ (gl2PosPath a b c d p.1 p.2) := by
      funext p; exact congrArg P₀ (hLq p.1 p.2).symm
    rw [heq]; exact P₀.contDiff.comp (gl2PosPath_contDiff a b c d)
  · intro s hs; ext v
    change (P₀ (Lq s v)) _ = _
    rw [← hLq s v, gl2PosPath_zero_of_nonpos a b c d hs v]
  · intro s hs; ext v
    change (P₀ (Lq s v)) _ = _
    rw [← hLq s v, gl2PosPath_one_of_one_le hdet_abcd hs v, ← hQ_mat v]
    show (P₀ (eP0.symm (P₁ v))) _ = _
    exact congrArg (fun u : Euc 2 => u _) (eP0.apply_symm_apply (P₁ v))
  · intro s
    have hbij_q : Function.Bijective (Lq s) := by
      have heq : (Lq s : Euc 2 → Euc 2) = gl2PosPath a b c d s := funext fun v => (hLq s v).symm
      rw [heq]; exact gl2PosPath_bijective hdet_abcd s
    exact hP0_bij.comp hbij_q

/-- Smooth 1D bump equal to `1` on `|x - c| ≤ r₁` and `0` on `|x - c| ≥ r₁ + ε`. -/
def blendBump1D_A6 (ε c r₁ x : ℝ) : ℝ :=
  1 - Real.smoothTransition (((x - c) ^ 2 - r₁ ^ 2) / ((r₁ + ε) ^ 2 - r₁ ^ 2))

lemma blendBump1D_A6_contDiff (ε c r₁ : ℝ) : ContDiff ℝ ∞ (blendBump1D_A6 ε c r₁) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((((contDiff_id.sub contDiff_const).pow 2).sub contDiff_const).div_const _))

lemma blendBump1D_A6_eq_one {ε c r₁ x : ℝ} (hε : 0 < ε) (hr₁ : 0 < r₁) (hx : |x - c| ≤ r₁) :
    blendBump1D_A6 ε c r₁ x = 1 := by
  have hden : 0 < (r₁ + ε) ^ 2 - r₁ ^ 2 := by nlinarith
  have hnp : ((x - c) ^ 2 - r₁ ^ 2) / ((r₁ + ε) ^ 2 - r₁ ^ 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by rw [← sq_abs]; nlinarith [abs_nonneg (x - c)]) hden.le
  unfold blendBump1D_A6; rw [Real.smoothTransition.zero_of_nonpos hnp, sub_zero]

lemma blendBump1D_A6_eq_zero {ε c r₁ x : ℝ} (hε : 0 < ε) (hr₁ : 0 < r₁) (hx : r₁ + ε ≤ |x - c|) :
    blendBump1D_A6 ε c r₁ x = 0 := by
  have hden : 0 < (r₁ + ε) ^ 2 - r₁ ^ 2 := by nlinarith
  have hge : 1 ≤ ((x - c) ^ 2 - r₁ ^ 2) / ((r₁ + ε) ^ 2 - r₁ ^ 2) := by
    rw [le_div_iff₀ hden]
    nlinarith [sq_abs (x - c), abs_nonneg (x - c),
      mul_nonneg (show 0 ≤ r₁ + ε by positivity) (sub_nonneg.mpr hx)]
  unfold blendBump1D_A6; rw [Real.smoothTransition.one_of_one_le hge, sub_self]

lemma blendBump1D_A6_bds (ε c r₁ x : ℝ) :
    0 ≤ blendBump1D_A6 ε c r₁ x ∧ blendBump1D_A6 ε c r₁ x ≤ 1 :=
  ⟨by unfold blendBump1D_A6; linarith [Real.smoothTransition.le_one (((x - c) ^ 2 - r₁ ^ 2) / ((r₁ + ε) ^ 2 - r₁ ^ 2))],
   by unfold blendBump1D_A6; linarith [Real.smoothTransition.nonneg (((x - c) ^ 2 - r₁ ^ 2) / ((r₁ + ε) ^ 2 - r₁ ^ 2))]⟩

lemma blendBump1D_A6_deriv_eq_zero_at_outer {ε c r₁ x : ℝ} (hε : 0 < ε) (hr₁ : 0 < r₁)
    (hx : |x - c| = r₁ + ε) : deriv (blendBump1D_A6 ε c r₁) x = 0 := by
  have hinner : HasDerivAt (fun t : ℝ => ((t - c) ^ 2 - r₁ ^ 2) / ((r₁ + ε) ^ 2 - r₁ ^ 2))
      (2 * (x - c) / ((r₁ + ε) ^ 2 - r₁ ^ 2)) x := by
    have hsq := ((hasDerivAt_id x).sub_const c).pow 2
    simpa [pow_one] using (hsq.sub_const (r₁ ^ 2)).div_const ((r₁ + ε) ^ 2 - r₁ ^ 2)
  have h1 : HasDerivAt (blendBump1D_A6 ε c r₁)
      (-(deriv Real.smoothTransition (((x - c) ^ 2 - r₁ ^ 2) / ((r₁ + ε) ^ 2 - r₁ ^ 2)) *
        (2 * (x - c) / ((r₁ + ε) ^ 2 - r₁ ^ 2)))) x :=
    (((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt.comp x hinner).const_sub (1 : ℝ)
  have harg1 : ((x - c) ^ 2 - r₁ ^ 2) / ((r₁ + ε) ^ 2 - r₁ ^ 2) = 1 := by
    rw [← sq_abs (x - c), hx]
    have hden : (r₁ + ε) ^ 2 - r₁ ^ 2 ≠ 0 := by nlinarith
    exact div_self hden
  rw [h1.deriv, harg1, deriv_smoothTransition_one_A6, zero_mul, neg_zero]

end HelpersA6

end Poincare4DModern.Outer
