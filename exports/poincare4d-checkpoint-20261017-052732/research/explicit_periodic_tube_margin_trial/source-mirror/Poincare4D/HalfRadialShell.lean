import Poincare4D.HalfRoofGeometry

/-! The actual radial annulus in either convex half-disk is the original
port circle times a closed interval. All inverse coordinates are recovered
from the actual vector. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ParentHalfOutsideCollar
open Set Metric Topology
open GlobalSelfPlumbing
open ActualParentKirbyBridge

abbrev RaySource := sphere (0 : Plane) portRadius × unitInterval

def shell (b : Bool) : Set Plane := {v | v ∈ shiftedHalf b ∧ portRadius ≤ ‖v‖}

def rayScale (b : Bool) (p : RaySource) : ℝ := 1 + (p.2 : ℝ)*(roof b p.1-1)

theorem one_le_rayScale (b : Bool) (p : RaySource) : 1 ≤ rayScale b p := by
  dsimp [rayScale]
  have h := mul_nonneg p.2.property.1 (sub_pos.mpr (roof_gt_one b p.1)).le
  linarith

theorem rayScale_le_roof (b : Bool) (p : RaySource) : rayScale b p ≤ roof b p.1 := by
  dsimp [rayScale]
  have h := mul_le_mul_of_nonneg_right p.2.property.2 (sub_pos.mpr (roof_gt_one b p.1)).le
  linarith

def radialMap (b : Bool) : C(RaySource,shell b) where
  toFun p := ⟨rayScale b p • (p.1 : Plane),
    (ray_mem_shiftedHalf_iff b p.1 _ (by linarith [one_le_rayScale b p])).mpr (rayScale_le_roof b p),by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith [one_le_rayScale b p]),
        mem_sphere_zero_iff_norm.mp p.1.property]
      exact le_mul_of_one_le_left (by norm_num : 0 ≤ portRadius) (one_le_rayScale b p)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_const.add (continuous_subtype_val.comp continuous_snd |>.mul
      ((continuous_roof b).comp continuous_fst |>.sub continuous_const))).smul
        (continuous_subtype_val.comp continuous_fst)

theorem norm_shell_pos (b : Bool) (v : shell b) : 0 < ‖(v : Plane)‖ :=
  (by norm_num : 0 < portRadius).trans_le v.property.2

def direction (b : Bool) (v : shell b) : sphere (0 : Plane) portRadius :=
  ⟨(portRadius/‖(v : Plane)‖) • (v : Plane),by
    rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,
      abs_of_pos (div_pos (by norm_num : 0 < portRadius) (norm_shell_pos b v))]
    exact div_mul_cancel₀ _ (norm_shell_pos b v).ne'⟩

def magnitude (b : Bool) (v : shell b) : ℝ := ‖(v : Plane)‖/portRadius

theorem one_le_magnitude (b : Bool) (v : shell b) : 1 ≤ magnitude b v :=
  (one_le_div (by norm_num : 0 < portRadius)).mpr v.property.2

theorem magnitude_smul_direction (b : Bool) (v : shell b) :
    magnitude b v • (direction b v : Plane) = (v : Plane) := by
  change (‖(v : Plane)‖/portRadius) • ((portRadius/‖(v : Plane)‖) • (v : Plane)) = _
  rw [smul_smul]
  have he : (‖(v : Plane)‖/portRadius)*(portRadius/‖(v : Plane)‖) = 1 := by
    field_simp [(norm_shell_pos b v).ne']
  rw [he,one_smul]

theorem magnitude_le_roof (b : Bool) (v : shell b) : magnitude b v ≤ roof b (direction b v) := by
  apply (ray_mem_shiftedHalf_iff b (direction b v) _ (by linarith [one_le_magnitude b v])).mp
  rw [magnitude_smul_direction]
  exact v.property.1

def radialTime (b : Bool) (v : shell b) : unitInterval :=
  ⟨(magnitude b v-1)/(roof b (direction b v)-1),
    div_nonneg (by linarith [one_le_magnitude b v]) (sub_pos.mpr (roof_gt_one b _)).le,
    (div_le_one (sub_pos.mpr (roof_gt_one b _))).mpr (by linarith [magnitude_le_roof b v])⟩

def radialInverse (b : Bool) (v : shell b) : RaySource := (direction b v,radialTime b v)

theorem direction_radialMap (b : Bool) (p : RaySource) : direction b (radialMap b p) = p.1 := by
  apply Subtype.ext
  have ha : 0 < rayScale b p := by linarith [one_le_rayScale b p]
  change (portRadius/‖rayScale b p • (p.1 : Plane)‖) •
    (rayScale b p • (p.1 : Plane)) = (p.1 : Plane)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha,mem_sphere_zero_iff_norm.mp p.1.property,smul_smul]
  have he : portRadius/(rayScale b p*portRadius)*rayScale b p=1 := by
    field_simp
  rw [he,one_smul]

theorem magnitude_radialMap (b : Bool) (p : RaySource) : magnitude b (radialMap b p) = rayScale b p := by
  change ‖rayScale b p • (p.1 : Plane)‖/portRadius = _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith [one_le_rayScale b p]),
    mem_sphere_zero_iff_norm.mp p.1.property]
  exact mul_div_cancel_right₀ _ (by norm_num : portRadius ≠ 0)

theorem radialInverse_radialMap (b : Bool) (p : RaySource) : radialInverse b (radialMap b p) = p := by
  apply Prod.ext
  · exact direction_radialMap b p
  · apply Subtype.ext
    change (magnitude b (radialMap b p)-1)/(roof b (direction b (radialMap b p))-1) = (p.2 : ℝ)
    rw [magnitude_radialMap,direction_radialMap]
    dsimp [rayScale]
    field_simp [(sub_pos.mpr (roof_gt_one b p.1)).ne']
    ring

theorem radialMap_radialInverse (b : Bool) (v : shell b) : radialMap b (radialInverse b v) = v := by
  apply Subtype.ext
  change (1+((magnitude b v-1)/(roof b (direction b v)-1))*(roof b (direction b v)-1)) •
    (direction b v : Plane) = (v : Plane)
  rw [div_mul_cancel₀ _ (sub_pos.mpr (roof_gt_one b _)).ne']
  rw [show 1+(magnitude b v-1)=magnitude b v by ring]
  exact magnitude_smul_direction b v

def radialHomeomorph (b : Bool) : RaySource ≃ₜ shell b :=
  Continuous.homeoOfEquivCompactToT2 (f :=
    ⟨radialMap b,radialInverse b,radialInverse_radialMap b,radialMap_radialInverse b⟩)
      (radialMap b).continuous

theorem radialHomeomorph_apply (b : Bool) (z : sphere (0 : Plane) portRadius) (t : unitInterval) :
    (radialHomeomorph b (z,t) : Plane) = (1+(t:ℝ)*(roof b z-1)) • (z : Plane) := rfl

theorem radialHomeomorph_zero (b : Bool) (z : sphere (0 : Plane) portRadius) :
    (radialHomeomorph b (z,0) : Plane) = (z : Plane) := by
  simp [radialHomeomorph_apply]

end Poincare4D.ParentHalfOutsideCollar
