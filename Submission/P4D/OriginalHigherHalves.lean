import Submission.P4D.Port436
import Submission.P4D.HemisphereDifferential
import Submission.P4D.Targets

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
open Set CategoryTheory
open scoped RealInnerProductSpace
open LashofHemisphereSelfChart LashofHigherHandleTargets

namespace LashofOriginalHigherHalves

def twoPole : LashofTwoHandleGeometry.Plane := EuclideanSpace.single 0 1
def threePole : LashofThreeHandleGeometry.Side := EuclideanSpace.single 0 1

theorem twoPole_norm : ‖twoPole‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).norm_eq_one 0
theorem threePole_norm : ‖threePole‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).norm_eq_one 0

theorem half_eq_twoNegative : half (v:=twoPole) (F:=LashofTwoHandleGeometry.Plane) = twoNegative := by
  ext x
  simp only [half,LashofAmbientStereographicChart.hemisphere,twoNegative,
    LashofTwoHandleGeometry.attaching,mem_prod,mem_ofPred_eq,Metric.mem_closedBall,dist_zero_right,twoPole]
  simp only [EuclideanSpace.inner_single_left,map_one,one_mul]
  tauto

theorem half_eq_twoPositive : half (v:=-twoPole) (F:=LashofTwoHandleGeometry.Plane) = twoPositive := by
  ext x
  simp only [half,LashofAmbientStereographicChart.hemisphere,twoPositive,
    LashofTwoHandleGeometry.attaching,mem_prod,mem_ofPred_eq,Metric.mem_closedBall,dist_zero_right,twoPole]
  simp only [inner_neg_left,EuclideanSpace.inner_single_left,map_one,one_mul,neg_nonpos]
  tauto

theorem half_eq_threeNegative : half (v:=threePole) (F:=LashofThreeHandleGeometry.Free) = threeNegative := by
  ext x
  simp only [half,LashofAmbientStereographicChart.hemisphere,threeNegative,
    LashofThreeHandleGeometry.attaching,mem_prod,mem_ofPred_eq,Metric.mem_closedBall,dist_zero_right,threePole]
  simp only [EuclideanSpace.inner_single_left,map_one,one_mul]
  tauto

theorem half_eq_threePositive : half (v:=-threePole) (F:=LashofThreeHandleGeometry.Free) = threePositive := by
  ext x
  simp only [half,LashofAmbientStereographicChart.hemisphere,threePositive,
    LashofThreeHandleGeometry.attaching,mem_prod,mem_ofPred_eq,Metric.mem_closedBall,dist_zero_right,threePole]
  simp only [inner_neg_left,EuclideanSpace.inner_single_left,map_one,one_mul,neg_nonpos]
  tauto

/-- The actual differential on the original two-handle negative half,
with its literal original carrier and original ordinary product source. -/
theorem two_negative_differential_homotopy_equivalence :
    ∃ r : LashofFormalGermSSet.formal (E := LashofTwoHandleGeometry.Space)
        LashofTwoHandleGeometry.Space LashofTwoHandleGeometry.Space twoNegative ⟶
        LashofRegularGermSSet.regular LashofTwoHandleGeometry.Space LashofTwoHandleGeometry.Space twoNegative,
      Nonempty (SSet.Homotopy
        (LashofFormalGermSSet.differential (E := LashofTwoHandleGeometry.Space)
          LashofTwoHandleGeometry.Space LashofTwoHandleGeometry.Space twoNegative ≫ r) (𝟙 _)) ∧
      Nonempty (SSet.Homotopy
        (r ≫ LashofFormalGermSSet.differential (E := LashofTwoHandleGeometry.Space)
          LashofTwoHandleGeometry.Space LashofTwoHandleGeometry.Space twoNegative) (𝟙 _)) := by
  rw [← half_eq_twoNegative]
  exact LashofHemisphereDifferential.original_half_differential_homotopy_equivalence
    (by simpa using twoPole_norm : ‖(twoPole)‖ = 1) LashofTwoHandleGeometry.finrank_space

/-- The actual differential on the original two-handle positive half,
with its literal original carrier and original ordinary product source. -/
theorem two_positive_differential_homotopy_equivalence :
    ∃ r : LashofFormalGermSSet.formal (E := LashofTwoHandleGeometry.Space)
        LashofTwoHandleGeometry.Space LashofTwoHandleGeometry.Space twoPositive ⟶
        LashofRegularGermSSet.regular LashofTwoHandleGeometry.Space LashofTwoHandleGeometry.Space twoPositive,
      Nonempty (SSet.Homotopy
        (LashofFormalGermSSet.differential (E := LashofTwoHandleGeometry.Space)
          LashofTwoHandleGeometry.Space LashofTwoHandleGeometry.Space twoPositive ≫ r) (𝟙 _)) ∧
      Nonempty (SSet.Homotopy
        (r ≫ LashofFormalGermSSet.differential (E := LashofTwoHandleGeometry.Space)
          LashofTwoHandleGeometry.Space LashofTwoHandleGeometry.Space twoPositive) (𝟙 _)) := by
  rw [← half_eq_twoPositive]
  exact LashofHemisphereDifferential.original_half_differential_homotopy_equivalence
    (by simpa using twoPole_norm : ‖(-twoPole)‖ = 1) LashofTwoHandleGeometry.finrank_space

/-- The actual differential on the original three-handle negative half,
with its literal original carrier and original ordinary product source. -/
theorem three_negative_differential_homotopy_equivalence :
    ∃ r : LashofFormalGermSSet.formal (E := LashofThreeHandleGeometry.Space)
        LashofThreeHandleGeometry.Space LashofThreeHandleGeometry.Space threeNegative ⟶
        LashofRegularGermSSet.regular LashofThreeHandleGeometry.Space LashofThreeHandleGeometry.Space threeNegative,
      Nonempty (SSet.Homotopy
        (LashofFormalGermSSet.differential (E := LashofThreeHandleGeometry.Space)
          LashofThreeHandleGeometry.Space LashofThreeHandleGeometry.Space threeNegative ≫ r) (𝟙 _)) ∧
      Nonempty (SSet.Homotopy
        (r ≫ LashofFormalGermSSet.differential (E := LashofThreeHandleGeometry.Space)
          LashofThreeHandleGeometry.Space LashofThreeHandleGeometry.Space threeNegative) (𝟙 _)) := by
  rw [← half_eq_threeNegative]
  exact LashofHemisphereDifferential.original_half_differential_homotopy_equivalence
    (by simpa using threePole_norm : ‖(threePole)‖ = 1) LashofThreeHandleGeometry.finrank_space

/-- The actual differential on the original three-handle positive half,
with its literal original carrier and original ordinary product source. -/
theorem three_positive_differential_homotopy_equivalence :
    ∃ r : LashofFormalGermSSet.formal (E := LashofThreeHandleGeometry.Space)
        LashofThreeHandleGeometry.Space LashofThreeHandleGeometry.Space threePositive ⟶
        LashofRegularGermSSet.regular LashofThreeHandleGeometry.Space LashofThreeHandleGeometry.Space threePositive,
      Nonempty (SSet.Homotopy
        (LashofFormalGermSSet.differential (E := LashofThreeHandleGeometry.Space)
          LashofThreeHandleGeometry.Space LashofThreeHandleGeometry.Space threePositive ≫ r) (𝟙 _)) ∧
      Nonempty (SSet.Homotopy
        (r ≫ LashofFormalGermSSet.differential (E := LashofThreeHandleGeometry.Space)
          LashofThreeHandleGeometry.Space LashofThreeHandleGeometry.Space threePositive) (𝟙 _)) := by
  rw [← half_eq_threePositive]
  exact LashofHemisphereDifferential.original_half_differential_homotopy_equivalence
    (by simpa using threePole_norm : ‖(-threePole)‖ = 1) LashofThreeHandleGeometry.finrank_space

end LashofOriginalHigherHalves
#print axioms LashofOriginalHigherHalves.twoPole
#print axioms LashofOriginalHigherHalves.threePole
#print axioms LashofOriginalHigherHalves.twoPole_norm
#print axioms LashofOriginalHigherHalves.threePole_norm
#print axioms LashofOriginalHigherHalves.half_eq_twoNegative
#print axioms LashofOriginalHigherHalves.half_eq_twoPositive
#print axioms LashofOriginalHigherHalves.half_eq_threeNegative
#print axioms LashofOriginalHigherHalves.half_eq_threePositive
#print axioms LashofOriginalHigherHalves.two_negative_differential_homotopy_equivalence
#print axioms LashofOriginalHigherHalves.two_positive_differential_homotopy_equivalence
#print axioms LashofOriginalHigherHalves.three_negative_differential_homotopy_equivalence
#print axioms LashofOriginalHigherHalves.three_positive_differential_homotopy_equivalence
