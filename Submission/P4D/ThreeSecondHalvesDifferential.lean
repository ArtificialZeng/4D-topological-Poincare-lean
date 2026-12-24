import Submission.P4D.Port436
import Submission.P4D.HyperplaneHemisphereDifferential
import Submission.P4D.ThreeEquatorTargets

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
open Set CategoryTheory
open scoped RealInnerProductSpace

namespace LashofOriginalHigherEquatorComparison
open LashofThreeHandleGeometry LashofHigherHandleTargets
open LashofHyperplaneHemisphereChart

def threeSecondPole : Side := EuclideanSpace.single 1 1

theorem threeSecondPole_norm : ‖threeSecondPole‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).norm_eq_one 1

def threeFirstCoordinate : Side →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0

theorem threeFirstCoordinate_pole : threeFirstCoordinate threeSecondPole = 0 := by
  norm_num [threeFirstCoordinate,threeSecondPole,EuclideanSpace.single]

theorem sectionHalf_eq_threeSecondNegative :
    sectionHalf (v := threeSecondPole) (F := Free) threeFirstCoordinate = threeSecondNegative := by
  ext x
  simp only [sectionHalf,LashofAmbientStereographicChart.hemisphere,
    threeSecondNegative,threeEquator,LashofThreeHandleGeometry.attaching,
    mem_prod,mem_inter_iff,mem_ofPred_eq,Metric.mem_closedBall,dist_zero_right,
    threeSecondPole,EuclideanSpace.inner_single_left,map_one,one_mul]
  change ((‖x.1‖ = 1 ∧ x.1 1 ≤ 0) ∧ x.1 0 = 0) ∧ ‖x.2‖ ≤ 1 ↔
    ((‖x.1‖ = 1 ∧ ‖x.2‖ ≤ 1) ∧ x.1 0 = 0) ∧ x.1 1 ≤ 0
  tauto

theorem sectionHalf_eq_threeSecondPositive :
    sectionHalf (v := -threeSecondPole) (F := Free) threeFirstCoordinate = threeSecondPositive := by
  ext x
  simp only [sectionHalf,LashofAmbientStereographicChart.hemisphere,
    threeSecondPositive,threeEquator,LashofThreeHandleGeometry.attaching,
    mem_prod,mem_inter_iff,mem_ofPred_eq,Metric.mem_closedBall,dist_zero_right,
    threeSecondPole,inner_neg_left,EuclideanSpace.inner_single_left,map_one,one_mul,neg_nonpos]
  change ((‖x.1‖ = 1 ∧ 0 ≤ x.1 1) ∧ x.1 0 = 0) ∧ ‖x.2‖ ≤ 1 ↔
    ((‖x.1‖ = 1 ∧ ‖x.2‖ ≤ 1) ∧ x.1 0 = 0) ∧ 0 ≤ x.1 1
  tauto

/-- Original three-equator negative half, with the literal first-coordinate
zero constraint retained by the actual ambient chart. -/
theorem threeSecondNegative_differential_homotopy_equivalence :
    ThreeOriginalComparisonOn threeSecondNegative := by
  unfold ThreeOriginalComparisonOn
  rw [← sectionHalf_eq_threeSecondNegative]
  exact sectionHalf_differential_homotopy_equivalence threeSecondPole_norm
    finrank_space threeFirstCoordinate threeFirstCoordinate_pole

/-- The corresponding positive half, still on the original source/model. -/
theorem threeSecondPositive_differential_homotopy_equivalence :
    ThreeOriginalComparisonOn threeSecondPositive := by
  unfold ThreeOriginalComparisonOn
  rw [← sectionHalf_eq_threeSecondPositive]
  exact sectionHalf_differential_homotopy_equivalence
    (show ‖-threeSecondPole‖ = 1 by simpa using threeSecondPole_norm)
    finrank_space threeFirstCoordinate (by simp [threeFirstCoordinate_pole])

end LashofOriginalHigherEquatorComparison
#print axioms LashofOriginalHigherEquatorComparison.threeSecondNegative_differential_homotopy_equivalence
#print axioms LashofOriginalHigherEquatorComparison.threeSecondPositive_differential_homotopy_equivalence
