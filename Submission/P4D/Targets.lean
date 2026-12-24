import Submission.P4D.Port436
import Submission.P4D.DifferentialClosedGluing
import Submission.P4D.ActualCompactConvexDifferential
import Submission.P4D.RestrictionFibration
import Submission.P4D.FormalRestrictionFibration
import Submission.P4D.GeneralComparison
import Mathlib.Geometry.Manifold.Instances.Sphere

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
open Set CategoryTheory HomotopicalAlgebra Metric
open scoped RealInnerProductSpace SSet.modelCategoryQuillen

namespace LashofHigherHandleTargets
/-- Literal subsets of the original index-two source, with no transport yet. -/
def twoNegative : Set LashofTwoHandleGeometry.Space :=
  {x | x ∈ LashofTwoHandleGeometry.attaching ∧ x.1 0 ≤ 0}
def twoPositive : Set LashofTwoHandleGeometry.Space :=
  {x | x ∈ LashofTwoHandleGeometry.attaching ∧ 0 ≤ x.1 0}
def twoEquator : Set LashofTwoHandleGeometry.Space :=
  {x | x ∈ LashofTwoHandleGeometry.attaching ∧ x.1 0 = 0}
/-- Literal subsets of the original index-three source. -/
def threeNegative : Set LashofThreeHandleGeometry.Space :=
  {x | x ∈ LashofThreeHandleGeometry.attaching ∧ x.1 0 ≤ 0}
def threePositive : Set LashofThreeHandleGeometry.Space :=
  {x | x ∈ LashofThreeHandleGeometry.attaching ∧ 0 ≤ x.1 0}
def threeEquator : Set LashofThreeHandleGeometry.Space :=
  {x | x ∈ LashofThreeHandleGeometry.attaching ∧ x.1 0 = 0}

-- Type-checked target expressions only; no proof of these obligations is claimed.
#check (Fibration (LashofRegularGermSSet.restriction
  (Q := LashofTwoHandleGeometry.Space)
  (show twoEquator ⊆ twoNegative from fun _ hx => ⟨hx.1,hx.2.le⟩)) : Prop)
#check (Fibration (LashofRegularGermSSet.restriction
  (Q := LashofThreeHandleGeometry.Space)
  (show threeEquator ⊆ threeNegative from fun _ hx => ⟨hx.1,hx.2.le⟩)) : Prop)
#check LashofRegularGermSSet.index_two_restriction_fibration
#check LashofRegularGermSSet.index_three_restriction_fibration
#check LashofFormalGermSSet.formal_restriction_fibration
#check LashofRegularClosedSSet.restriction_isPullback
#check LashofFormalClosedSSet.restriction_isPullback
#check LashofComparison.exists_comparison_of_homotopy_equivalences
#check LashofActualCompactConvexDifferential.actual_compact_convex_differential_homotopy_equivalence
#check LashofRegularSourceChart.chartIso
#check LashofFormalSourceChart.sourceIsoTo
#check LashofSourceChartDifferential.differential_square
#check stereographic
#check stereographic_source
#check stereographic_target
#check stereographic_apply
#check stereoInvFun_apply
#check Submodule.mem_orthogonal_singleton_iff_inner_left
end LashofHigherHandleTargets
