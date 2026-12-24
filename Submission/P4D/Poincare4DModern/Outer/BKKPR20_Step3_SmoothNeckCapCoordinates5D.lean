import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_A6_EuclideanNeckPrimitives5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Exact polar cap blowups in adapted chart coordinates

Using doubled stereographic coordinates at the southern cap and gnomonic
coordinates at both L caps, the cap scaling is EXACT rather than asymptotic.
Thus the cap-family remainder assumptions of the Euclidean neck blend can
be discharged with zero remainder in these coordinates.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold RealInnerProductSpace

/-- Doubled unoriented south stereographic coordinates. -/
def neckSouthStereo (w : Euc 3) : Euc 2 :=
  WithLp.toLp 2 ![2*w 0/(1-w 2),2*w 1/(1-w 2)]

/-- Gnomonic coordinates at either pole, with the same azimuth convention. -/
def neckPolarGnomonic (w : Euc 3) : Euc 2 :=
  WithLp.toLp 2 ![w 0/|w 2|,w 1/|w 2|]

/-- A south Möbius shrink is exactly a scalar dilation in doubled south
stereographic coordinates. -/
theorem neckSouthStereo_mobiusSouthParam {δ : ℝ} (hδ : 0 < δ)
    (w : SphereS2) (hw : w.1 2 < 1) :
    neckSouthStereo (mobiusBoostZ (mobiusSouthParam δ) w.1) =
      δ • neckSouthStereo w.1 := by
  let μ := mobiusSouthParam δ
  have hμ : |μ| < 1 := mobiusSouthParam_abs_lt_one hδ
  have hden : 0 < 1+μ*w.1 2 := mobiusBoostZ_denom_pos hμ
  have h1δ : 0 < 1+δ^2 := by positivity
  have hμsqrt : Real.sqrt (1-μ^2) = 2*δ/(1+δ^2) := by
    have heq : 1-μ^2 = (2*δ/(1+δ^2))^2 := by
      unfold μ mobiusSouthParam
      field_simp [h1δ.ne']; ring
    rw [heq,Real.sqrt_sq (by positivity)]
  have hμone : 1-μ=2/(1+δ^2) := by
    unfold μ mobiusSouthParam
    field_simp [h1δ.ne']; ring
  have hr : (mobiusBoostZ μ w.1) 2 = (w.1 2+μ)/(1+μ*w.1 2) := rfl
  have hz : 1-(mobiusBoostZ μ w.1) 2 = (1-μ)*(1-w.1 2)/(1+μ*w.1 2) := by
    rw [hr]
    apply (eq_div_iff hden.ne').mpr
    rw [sub_mul, div_mul_cancel₀ _ hden.ne']
    ring
  have hμ1 : 0 < 1-μ := by linarith [(abs_lt.mp hμ).2]
  have hw1 : 0 < 1-w.1 2 := by linarith
  have h0 : (mobiusBoostZ μ w.1) 0 =
      Real.sqrt (1-μ^2)*w.1 0/(1+μ*w.1 2) := rfl
  have h1 : (mobiusBoostZ μ w.1) 1 =
      Real.sqrt (1-μ^2)*w.1 1/(1+μ*w.1 2) := rfl
  ext i; fin_cases i
  · change 2*(mobiusBoostZ μ w.1) 0/(1-(mobiusBoostZ μ w.1) 2) =
      δ*(2*w.1 0/(1-w.1 2))
    rw [h0,hz,hμsqrt,hμone]
    field_simp [hden.ne',h1δ.ne',hw1.ne'] <;> ring
  · change 2*(mobiusBoostZ μ w.1) 1/(1-(mobiusBoostZ μ w.1) 2) =
      δ*(2*w.1 1/(1-w.1 2))
    rw [h1,hz,hμsqrt,hμone]
    field_simp [hden.ne',h1δ.ne',hw1.ne'] <;> ring

/-- Latitude stretch at either pole is exactly inverse scalar dilation in
gnomonic coordinates. -/
theorem neckPolarGnomonic_sphereLatStretch {δ : ℝ} (hδ : 0 < δ)
    (w : SphereS2) (hw : w.1 2 ≠ 0) :
    neckPolarGnomonic (sphereLatStretch δ⁻¹ w.1) =
      δ • neckPolarGnomonic w.1 := by
  let d := Real.sqrt (w.1 0^2+w.1 1^2+(δ⁻¹*w.1 2)^2)
  have hd : 0 < d := Real.sqrt_pos.mpr (sphereLatStretch_rad_pos (inv_pos.mpr hδ))
  have hlat : (sphereLatStretch δ⁻¹ w.1) 2 = δ⁻¹*w.1 2/d := rfl
  have hlatabs : |(sphereLatStretch δ⁻¹ w.1) 2| = δ⁻¹*|w.1 2|/d := by
    rw [hlat,abs_div,abs_mul,abs_of_pos (inv_pos.mpr hδ),abs_of_pos hd]
  have h0 : (sphereLatStretch δ⁻¹ w.1) 0=w.1 0/d := rfl
  have h1 : (sphereLatStretch δ⁻¹ w.1) 1=w.1 1/d := rfl
  ext i; fin_cases i
  · change (sphereLatStretch δ⁻¹ w.1) 0/|(sphereLatStretch δ⁻¹ w.1) 2| =
      δ*(w.1 0/|w.1 2|)
    rw [h0,hlatabs]; field_simp [hδ.ne',hd.ne',abs_ne_zero.mpr hw]
  · change (sphereLatStretch δ⁻¹ w.1) 1/|(sphereLatStretch δ⁻¹ w.1) 2| =
      δ*(w.1 1/|w.1 2|)
    rw [h1,hlatabs]; field_simp [hδ.ne',hd.ne',abs_ne_zero.mpr hw]

private lemma capCoordSq (w : Euc 2) {r : ℝ} (hw : ‖w‖ < r) (hr : 0 < r) :
    w 0^2+w 1^2 < r^2 := by
  have h := EuclideanSpace.norm_sq_eq w
  rw [Fin.sum_univ_two] at h
  simp only [Real.norm_eq_abs,sq_abs] at h
  rw [← h]
  nlinarith [norm_nonneg w]

lemma neckSouthStereo_smoothSouthCapDisk (w : Euc 2) :
    neckSouthStereo (smoothSouthCapDisk w) = blendCapMap 0 w := by
  ext i; fin_cases i <;>
    simp only [neckSouthStereo,smoothSouthCapDisk,blendCapMap,blendCapScale,southCapBlowupScale,
      WithLp.ofLp_toLp,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons,PiLp.smul_apply,smul_eq_mul,zero_mul,sub_zero,one_mul,add_zero]
  all_goals simp <;> ring

/-- Exact scaled cap family for the G south-pole chart. -/
theorem neckSouthStereo_scaled_smoothSouthCapDisk {δ : ℝ} (hδ : 0 < δ)
    {w : Euc 2} (hw : ‖w‖ < 3) :
    neckSouthStereo (mobiusBoostZ (mobiusSouthParam δ) (smoothSouthCapDisk w)) =
      δ • blendCapMap 0 w := by
  let s : SphereS2 := ⟨smoothSouthCapDisk w,smoothSouthCapDisk_mem_sphere hw⟩
  have hz : s.1 2 < 1 := by
    change smoothSouthCapLat (w 0^2+w 1^2)<1
    have hb := smoothSouthCapLat_bounds (by positivity : 0≤w 0^2+w 1^2) (by
      have h := capCoordSq w hw (by norm_num)
      norm_num at h
      exact h)
    linarith [hb.2.1]
  rw [show neckSouthStereo (mobiusBoostZ (mobiusSouthParam δ) (smoothSouthCapDisk w)) =
      neckSouthStereo (mobiusBoostZ (mobiusSouthParam δ) s.1) by rfl,
    neckSouthStereo_mobiusSouthParam hδ s hz]
  exact congrArg (δ • ·) (neckSouthStereo_smoothSouthCapDisk w)

lemma neckPolarGnomonic_smoothNorthCapDiskL {w : Euc 2} (hw : ‖w‖ < 3) :
    neckPolarGnomonic (smoothNorthCapDiskL w) = blendCapMap 1 w := by
  have hz : 0< smoothNorthCapLatL (w 0^2+w 1^2) :=
    (smoothNorthCapLatL_bounds (by positivity) (by
      have h := capCoordSq w hw (by norm_num)
      norm_num at h
      exact h)).1
  ext i; fin_cases i <;>
    simp only [neckPolarGnomonic,smoothNorthCapDiskL,blendCapMap,blendCapScale,northCapBlowupScale,
      WithLp.ofLp_toLp,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons,PiLp.smul_apply,smul_eq_mul,zero_mul,one_mul,zero_add,
      abs_of_pos hz]
  all_goals simp <;> ring

/-- Exact scaled cap family for the L north-pole chart. -/
theorem neckPolarGnomonic_scaled_smoothNorthCapDiskL {δ : ℝ} (hδ : 0 < δ)
    {w : Euc 2} (hw : ‖w‖ < 3) :
    neckPolarGnomonic (sphereLatStretch δ⁻¹ (smoothNorthCapDiskL w)) =
      δ • blendCapMap 1 w := by
  let s : SphereS2 := ⟨smoothNorthCapDiskL w,smoothNorthCapDiskL_mem_sphere hw⟩
  have hz : s.1 2 ≠ 0 := by
    change smoothNorthCapLatL (w 0^2+w 1^2) ≠ 0
    exact (smoothNorthCapLatL_bounds (by positivity) (by
      have h := capCoordSq w hw (by norm_num)
      norm_num at h
      exact h)).1.ne'
  rw [show neckPolarGnomonic (sphereLatStretch δ⁻¹ (smoothNorthCapDiskL w)) =
      neckPolarGnomonic (sphereLatStretch δ⁻¹ s.1) by rfl,
    neckPolarGnomonic_sphereLatStretch hδ s hz]
  exact congrArg (δ • ·) (neckPolarGnomonic_smoothNorthCapDiskL hw)

/-- The same exact scaled gnomonic family works for the reflected L cap. -/
theorem neckPolarGnomonic_scaled_smoothSouthCapDiskL {δ : ℝ} (hδ : 0 < δ)
    {w : Euc 2} (hw : ‖w‖ < 3) :
    neckPolarGnomonic (sphereLatStretch δ⁻¹ (smoothSouthCapDiskL w)) =
      δ • blendCapMap 1 w := by
  let s : SphereS2 := ⟨smoothSouthCapDiskL w,smoothSouthCapDiskL_mem_sphere hw⟩
  have hz : s.1 2 ≠ 0 := by
    change -smoothNorthCapLatL (w 0^2+w 1^2) ≠ 0
    exact neg_ne_zero.mpr (smoothNorthCapLatL_bounds (by positivity) (by
      have h := capCoordSq w hw (by norm_num)
      norm_num at h
      exact h)).1.ne'
  have href : neckPolarGnomonic (smoothSouthCapDiskL w) =
      neckPolarGnomonic (smoothNorthCapDiskL w) := by
    ext i; fin_cases i <;> simp [neckPolarGnomonic,smoothSouthCapDiskL,reflectZEuc3CLE,abs_neg]
  rw [show neckPolarGnomonic (sphereLatStretch δ⁻¹ (smoothSouthCapDiskL w)) =
      neckPolarGnomonic (sphereLatStretch δ⁻¹ s.1) by rfl,
    neckPolarGnomonic_sphereLatStretch hδ s hz]
  exact congrArg (δ • ·) (href.trans (neckPolarGnomonic_smoothNorthCapDiskL hw))

#print axioms neckSouthStereo_scaled_smoothSouthCapDisk
#print axioms neckPolarGnomonic_scaled_smoothNorthCapDiskL
#print axioms neckPolarGnomonic_scaled_smoothSouthCapDiskL

end Poincare4DModern.Outer
