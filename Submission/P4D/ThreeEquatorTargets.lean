import Submission.P4D.Port436
import Submission.P4D.Targets

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Exact remaining second-coordinate targets. These definitions/type checks
are a task specification, not claimed proofs of the three-equator comparison. -/
noncomputable section
open Set CategoryTheory

namespace LashofOriginalHigherEquatorComparison
open LashofThreeHandleGeometry LashofHigherHandleTargets

def threeSecondNegative : Set Space := {x | x ∈ threeEquator ∧ x.1 1 ≤ 0}
def threeSecondPositive : Set Space := {x | x ∈ threeEquator ∧ 0 ≤ x.1 1}
def threeSubEquator : Set Space := {x | x ∈ threeEquator ∧ x.1 1 = 0}

/-- Exact proposition to be discharged on each original second half and the
subequator; declaring this proposition is not evidence for it. -/
def ThreeOriginalComparisonOn (K : Set Space) : Prop :=
  ∃ r : LashofFormalGermSSet.formal (E := Space) Space Space K ⟶
      LashofRegularGermSSet.regular Space Space K,
    Nonempty (SSet.Homotopy
      (LashofFormalGermSSet.differential (E := Space) Space Space K ≫ r) (𝟙 _)) ∧
    Nonempty (SSet.Homotopy
      (r ≫ LashofFormalGermSSet.differential (E := Space) Space Space K) (𝟙 _))

#check (ThreeOriginalComparisonOn threeSecondNegative : Prop)
#check (ThreeOriginalComparisonOn threeSecondPositive : Prop)
#check (ThreeOriginalComparisonOn threeSubEquator : Prop)
#check (ThreeOriginalComparisonOn threeEquator : Prop)
end LashofOriginalHigherEquatorComparison
