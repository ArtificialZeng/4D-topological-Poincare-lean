import Submission.P4D.Port436
import Submission.P4D.TwoEquatorSlices
import Submission.P4D.DisjointDifferentialComparison

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
open Set CategoryTheory

namespace LashofOriginalHigherEquatorComparison
open LashofTwoHandleGeometry LashofHigherHandleTargets

/-- The original index-two equator differential has a genuine two-sided
simplicial homotopy inverse, in the original ordinary product space and
original tangent microbundle model. No comparison premise is supplied. -/
theorem twoEquator_differential_homotopy_equivalence :
    ∃ r : LashofFormalGermSSet.formal (E := Space) Space Space twoEquator ⟶
        LashofRegularGermSSet.regular Space Space twoEquator,
      Nonempty (SSet.Homotopy
        (LashofFormalGermSSet.differential (E := Space) Space Space twoEquator ≫ r) (𝟙 _)) ∧
      Nonempty (SSet.Homotopy
        (r ≫ LashofFormalGermSSet.differential (E := Space) Space Space twoEquator) (𝟙 _)) :=
  LashofDisjointDifferentialComparison.differential_of_disjoint_closed_cover
    (twoSlice_compact (-1)).isClosed (twoSlice_compact 1).isClosed
    twoSlices_disjoint twoSlice_negative_subset twoSlice_positive_subset twoSlices_union
    (twoSlice_differential_homotopy_equivalence (-1))
    (twoSlice_differential_homotopy_equivalence 1)

end LashofOriginalHigherEquatorComparison
#print axioms LashofOriginalHigherEquatorComparison.twoEquator_differential_homotopy_equivalence
