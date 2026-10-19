import Poincare4D.CutParent
import Mathlib.Analysis.Convex.Gauge

/-! Actual convex radial roofs for the two half-disks used when cutting
open the parent. Convexity, boundedness and the inner ball are proved for
these literal sets; no collar or four-ball identification is assumed. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ParentHalfOutsideCollar
open Set Metric Topology Bornology
open DifferentialGeometry.Topology
open GlobalSelfPlumbing
open ActualParentKirbyBridge

def shiftedHalf (b : Bool) : Set Plane :=
  closedBall (-GlobalSelfPlumbing.center b) 3 ∩
    {v | sideCondition b (GlobalSelfPlumbing.center b + v)}

theorem mem_shiftedHalf (b : Bool) (v : Plane) : v ∈ shiftedHalf b ↔
    ‖GlobalSelfPlumbing.center b + v‖ ≤ 3 ∧
      sideCondition b (GlobalSelfPlumbing.center b + v) := by
  simp only [shiftedHalf,mem_inter_iff,mem_ofPred_eq,mem_closedBall,dist_eq_norm,sub_neg_eq_add,add_comm]

theorem convex_shiftedHalf (b : Bool) : Convex ℝ (shiftedHalf b) := by
  have hre : IsLinearMap ℝ (fun z : Plane => z.re) :=
    ⟨Complex.add_re,fun r z => Complex.smul_re r z⟩
  apply (convex_closedBall (-GlobalSelfPlumbing.center b) 3).inter
  cases b
  · convert convex_halfSpace_ge hre (-1 : ℝ) using 1
    ext v
    change (0 ≤ 1+v.re) ↔ -1 ≤ v.re
    constructor <;> intro h <;> linarith
  · convert convex_halfSpace_le hre (1 : ℝ) using 1
    ext v
    change (-1+v.re ≤ 0) ↔ v.re ≤ 1
    constructor <;> intro h <;> linarith

theorem isClosed_shiftedHalf (b : Bool) : IsClosed (shiftedHalf b) := by
  apply isClosed_closedBall.inter
  cases b
  · exact isClosed_le continuous_const (Complex.continuous_re.comp (continuous_const.add continuous_id))
  · exact isClosed_le (Complex.continuous_re.comp (continuous_const.add continuous_id)) continuous_const

theorem closedBall_one_subset_shiftedHalf (b : Bool) : closedBall (0 : Plane) 1 ⊆ shiftedHalf b := by
  intro v hv
  have hn : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.mp hv
  have hre := abs_le.mp ((Complex.abs_re_le_norm v).trans hn)
  apply (mem_shiftedHalf b v).mpr
  refine ⟨(norm_add_le _ _).trans ?_,?_⟩
  · rw [norm_center]
    linarith
  · cases b <;> dsimp [sideCondition,GlobalSelfPlumbing.center] <;> linarith [hre.1,hre.2]

theorem shiftedHalf_mem_nhds (b : Bool) : shiftedHalf b ∈ 𝓝 (0 : Plane) :=
  Filter.mem_of_superset (closedBall_mem_nhds (0 : Plane) (by norm_num : (0:ℝ)<1))
    (closedBall_one_subset_shiftedHalf b)

theorem shiftedHalf_subset_closedBall_four (b : Bool) : shiftedHalf b ⊆ closedBall (0 : Plane) 4 := by
  intro v hv
  have htriangle := norm_add_le (v+GlobalSelfPlumbing.center b) (-GlobalSelfPlumbing.center b)
  have he : v+GlobalSelfPlumbing.center b+-GlobalSelfPlumbing.center b = v := by abel
  rw [he,norm_neg,norm_center] at htriangle
  rw [mem_closedBall_zero_iff]
  have hn := (mem_shiftedHalf b v).mp hv |>.1
  have hn' : ‖v+GlobalSelfPlumbing.center b‖ ≤ 3 := by simpa only [add_comm] using hn
  linarith

theorem isVonNBounded_shiftedHalf (b : Bool) : IsVonNBounded ℝ (shiftedHalf b) :=
  NormedSpace.isVonNBounded_of_isBounded _
    ((isBounded_closedBall : IsBounded (closedBall (0 : Plane) 4)).subset
      (shiftedHalf_subset_closedBall_four b))

theorem gauge_shiftedHalf_pos (b : Bool) {z : Plane} (hz : z ≠ 0) : 0 < gauge (shiftedHalf b) z :=
  (gauge_pos (absorbent_nhds_zero (shiftedHalf_mem_nhds b)) (isVonNBounded_shiftedHalf b)).mpr hz

theorem gauge_shiftedHalf_le_norm (b : Bool) (z : Plane) : gauge (shiftedHalf b) z ≤ ‖z‖ := by
  have h := gauge_mono (absorbent_nhds_zero
    (closedBall_mem_nhds (0 : Plane) (by norm_num : (0:ℝ)<1)))
    (closedBall_one_subset_shiftedHalf b) z
  simpa only [gauge_closedBall (by norm_num : (0:ℝ) ≤ 1),div_one] using h

theorem gauge_shiftedHalf_le_one_iff (b : Bool) (v : Plane) :
    gauge (shiftedHalf b) v ≤ 1 ↔ v ∈ shiftedHalf b := by
  rw [gauge_le_one_iff_mem_closure (convex_shiftedHalf b) (shiftedHalf_mem_nhds b),
    (isClosed_shiftedHalf b).closure_eq]

def roof (b : Bool) (z : sphere (0 : Plane) portRadius) : ℝ := (gauge (shiftedHalf b) z)⁻¹

theorem roof_pos (b : Bool) (z : sphere (0 : Plane) portRadius) : 0 < roof b z := by
  apply inv_pos.mpr
  apply gauge_shiftedHalf_pos b
  intro h
  have hn := mem_sphere_zero_iff_norm.mp z.property
  rw [h,norm_zero] at hn
  norm_num [portRadius] at hn

theorem roof_gt_one (b : Bool) (z : sphere (0 : Plane) portRadius) : 1 < roof b z := by
  have hg := gauge_shiftedHalf_le_norm b z
  rw [mem_sphere_zero_iff_norm.mp z.property] at hg
  have hp := gauge_shiftedHalf_pos b (z := (z : Plane)) (by
    intro h
    have hn := mem_sphere_zero_iff_norm.mp z.property
    rw [h,norm_zero] at hn
    norm_num [portRadius] at hn)
  change 1 < (gauge (shiftedHalf b) z)⁻¹
  exact (one_lt_inv₀ hp).mpr (hg.trans_lt (by norm_num : portRadius < 1))

theorem continuous_roof (b : Bool) : Continuous (roof b) :=
  ((continuous_gauge (convex_shiftedHalf b) (shiftedHalf_mem_nhds b)).comp
    continuous_subtype_val).inv₀ (fun z => (inv_pos.mp (roof_pos b z)).ne')

/-- The complete actual ray test, with the entire port angle unchanged. -/
theorem ray_mem_shiftedHalf_iff (b : Bool) (z : sphere (0 : Plane) portRadius) (a : ℝ)
    (ha : 0 ≤ a) : a • (z : Plane) ∈ shiftedHalf b ↔ a ≤ roof b z := by
  rw [← gauge_shiftedHalf_le_one_iff,gauge_smul_of_nonneg ha]
  have hp := inv_pos.mp (roof_pos b z)
  change a * gauge (shiftedHalf b) z ≤ 1 ↔ a ≤ (gauge (shiftedHalf b) z)⁻¹
  rw [inv_eq_one_div,le_div_iff₀ hp]

end Poincare4D.ParentHalfOutsideCollar
