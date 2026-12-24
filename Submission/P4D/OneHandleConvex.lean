import Submission.P4D.Port436
import Submission.P4D.OneHandleTraces
import Submission.P4D.PhysicalCoreCompression
import Mathlib.Analysis.Normed.Module.Convex

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section

noncomputable section
set_option autoImplicit false
open Set Poincare4D LashofHandleContract DS042OneHandleTrace
namespace DS043OneHandleConvex

/-! ## Linearity of the transverse projection and the axial coordinate -/

theorem transverse_add (x y : Euclidean4) :
    transverse (x + y) = transverse x + transverse y := by
  ext i
  simp [transverse]

theorem transverse_smul (c : ℝ) (x : Euclidean4) :
    transverse (c • x) = c • transverse x := by
  ext i
  simp [transverse]

theorem coord_affine (x y : Euclidean4) (a b : ℝ) :
    (a • x + b • y : Euclidean4) 0 = a * (x 0) + b * (y 0) := by simp

theorem norm_transverse_affine (x y : Euclidean4) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (hx : ‖transverse x‖ ≤ 1) (hy : ‖transverse y‖ ≤ 1) :
    ‖transverse (a • x + b • y)‖ ≤ 1 := by
  have hlin : transverse (a • x + b • y) = a • transverse x + b • transverse y := by
    rw [transverse_add, transverse_smul, transverse_smul]
  have h1 : ‖a • transverse x + b • transverse y‖
      ≤ ‖a • transverse x‖ + ‖b • transverse y‖ := norm_add_le _ _
  have h2 : ‖a • transverse x‖ = a * ‖transverse x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
  have h3 : ‖b • transverse y‖ = b * ‖transverse y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]
  calc ‖transverse (a • x + b • y)‖
      = ‖a • transverse x + b • transverse y‖ := by rw [hlin]
    _ ≤ ‖a • transverse x‖ + ‖b • transverse y‖ := h1
    _ = a * ‖transverse x‖ + b * ‖transverse y‖ := by rw [h2, h3]
    _ ≤ a * 1 + b * 1 := by
        have hxa : a * ‖transverse x‖ ≤ a * 1 := by
          exact mul_le_mul_of_nonneg_left hx ha
        have hyb : b * ‖transverse y‖ ≤ b * 1 := by
          exact mul_le_mul_of_nonneg_left hy hb
        linarith
    _ = 1 := by
        rw [mul_one, mul_one, hab]

/-! ## Compactness: reuse the physical-core compression -/

theorem core_compact : IsCompact handleCore := by
  rw [← LashofPhysicalCoreCompression.one_core]
  exact LashofPhysicalCoreCompression.oneCoordinates.isCompact_preimage.mpr
    (isCompact_closedBall (0 : ℝ × EuclideanSpace ℝ (Fin 3)) 1)

/-! ## Convexity of the whole core -/

theorem core_convex : Convex ℝ handleCore := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, norm_transverse_affine x y ha hb hab hx.2 hy.2⟩
  have hc : (a • x + b • y : Euclidean4) 0 = a * (x 0) + b * (y 0) := coord_affine x y a b
  rw [hc]
  have hx1 : |x 0| ≤ 1 := hx.1
  have hy1 : |y 0| ≤ 1 := hy.1
  rw [abs_le] at hx1 hy1 ⊢
  constructor <;> nlinarith

/-! ## The two thin endpoint three-disks -/

theorem negative_compact : IsCompact negativeTrace :=
  IsCompact.of_isClosed_subset core_compact negative_closed (by
    intro x hx
    exact ⟨by rw [hx.1]; norm_num, hx.2⟩)

theorem positive_compact : IsCompact positiveTrace :=
  IsCompact.of_isClosed_subset core_compact positive_closed (by
    intro x hx
    exact ⟨by rw [hx.1]; norm_num, hx.2⟩)

theorem negative_convex : Convex ℝ negativeTrace := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, norm_transverse_affine x y ha hb hab hx.2 hy.2⟩
  have hc : (a • x + b • y : Euclidean4) 0 = a * (x 0) + b * (y 0) := coord_affine x y a b
  rw [hc, hx.1, hy.1]
  have : a * (-1) + b * (-1) = -(a + b) := by ring
  rw [this, hab]

theorem positive_convex : Convex ℝ positiveTrace := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, norm_transverse_affine x y ha hb hab hx.2 hy.2⟩
  have hc : (a • x + b • y : Euclidean4) 0 = a * (x 0) + b * (y 0) := coord_affine x y a b
  rw [hc, hx.1, hy.1]
  have : a * 1 + b * 1 = a + b := by ring
  rw [this, hab]

/-! ## The two explicit centers -/

theorem negative_center_mem :
    -EuclideanSpace.single (0 : Fin 4) (1 : ℝ) ∈ negativeTrace := by
  refine ⟨?_, ?_⟩
  · show (-EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) 0 = -1
    simp
  · have hz : transverse (-EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) = 0 := by
      ext i
      simp [transverse]
    rw [hz, norm_zero]
    norm_num

theorem positive_center_mem :
    EuclideanSpace.single (0 : Fin 4) (1 : ℝ) ∈ positiveTrace := by
  refine ⟨?_, ?_⟩
  · show (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) 0 = 1
    simp
  · have hz : transverse (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) = 0 := by
      ext i
      simp [transverse]
    rw [hz, norm_zero]
    norm_num

end DS043OneHandleConvex
#print axioms DS043OneHandleConvex.core_compact
#print axioms DS043OneHandleConvex.core_convex
#print axioms DS043OneHandleConvex.negative_compact
#print axioms DS043OneHandleConvex.negative_convex
#print axioms DS043OneHandleConvex.positive_compact
#print axioms DS043OneHandleConvex.positive_convex
#print axioms DS043OneHandleConvex.negative_center_mem
#print axioms DS043OneHandleConvex.positive_center_mem
