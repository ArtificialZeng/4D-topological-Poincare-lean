import Submission.P4D.Port436
import Submission.P4D.TwoEquatorDifferential
import Submission.P4D.IsPullbackComparison
import Submission.P4D.OriginalHalfRestrictionFibration
import Submission.P4D.HigherHalfCover
import Submission.P4D.NamedCoverPullback

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
open Set CategoryTheory HomotopicalAlgebra
open SSet.modelCategoryQuillen

namespace LashofOriginalHigherEquatorComparison
open LashofTwoHandleGeometry LashofHigherHandleTargets
open DS049HigherHalfCover LashofKanPullbackComparison

/-- The original entire index-two attaching carrier, source, formal model and
actual differential. All geometric, fibration and comparison inputs are
proved producers; there is no remaining mathematical premise. -/
theorem twoAttaching_differential_homotopy_equivalence :
    ∃ r : LashofFormalGermSSet.formal (E := Space) Space Space attaching ⟶
        LashofRegularGermSSet.regular Space Space attaching,
      Nonempty (SSet.Homotopy
        (LashofFormalGermSSet.differential (E := Space) Space Space attaching ≫ r) (𝟙 _)) ∧
      Nonempty (SSet.Homotopy
        (r ≫ LashofFormalGermSSet.differential (E := Space) Space Space attaching) (𝟙 _)) := by
  let p := LashofRegularGermSSet.restriction (Q := Space) twoEquator_subset_negative
  let g := LashofRegularGermSSet.restriction (Q := Space) twoEquator_subset_positive
  let p' := LashofFormalGermSSet.restriction (E := Space) (Q := Space) twoEquator_subset_negative
  let g' := LashofFormalGermSSet.restriction (E := Space) (Q := Space) twoEquator_subset_positive
  let : Fibration p := LashofOriginalHalfRestrictionFibration.two_negative_restriction_fibration Space
  let : Fibration p' := LashofFormalGermSSet.formal_restriction_fibration
    twoEquator_subset_negative isClosed_twoEquator
  let dn := LashofFormalGermSSet.differential (E := Space) Space Space twoNegative
  let dp := LashofFormalGermSSet.differential (E := Space) Space Space twoPositive
  let de := LashofFormalGermSSet.differential (E := Space) Space Space twoEquator
  obtain ⟨rn,⟨Hn⟩,⟨Gn⟩⟩ :=
    LashofOriginalHigherHalves.two_negative_differential_homotopy_equivalence
  obtain ⟨rp,⟨Hp⟩,⟨Gp⟩⟩ :=
    LashofOriginalHigherHalves.two_positive_differential_homotopy_equivalence
  obtain ⟨re,⟨He⟩,⟨Ge⟩⟩ := twoEquator_differential_homotopy_equivalence
  exact exists_original_pullback_homotopy_equivalence p g p' g' dn dp de
    ⟨rn,Hn,Gn⟩ ⟨rp,Hp,Gp⟩ ⟨re,He,Ge⟩
    (LashofFormalGermSSet.differential_restriction twoEquator_subset_negative)
    (LashofFormalGermSSet.differential_restriction twoEquator_subset_positive)
    (LashofRegularGermSSet.restriction (Q := Space) twoNegative_subset_attaching)
    (LashofRegularGermSSet.restriction (Q := Space) twoPositive_subset_attaching)
    (LashofFormalGermSSet.restriction (E := Space) (Q := Space) twoNegative_subset_attaching)
    (LashofFormalGermSSet.restriction (E := Space) (Q := Space) twoPositive_subset_attaching)
    (LashofNamedCoverPullback.regular_isPullback isClosed_twoNegative isClosed_twoPositive
      twoNegative_union twoNegative_inter _ _ _ _)
    (LashofNamedCoverPullback.formal_isPullback isClosed_twoNegative isClosed_twoPositive
      twoNegative_union twoNegative_inter _ _ _ _)
    (LashofFormalGermSSet.differential (E := Space) Space Space attaching)
    (LashofFormalGermSSet.differential_restriction twoNegative_subset_attaching)
    (LashofFormalGermSSet.differential_restriction twoPositive_subset_attaching)

end LashofOriginalHigherEquatorComparison
#print axioms LashofOriginalHigherEquatorComparison.twoAttaching_differential_homotopy_equivalence
