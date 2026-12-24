import Submission.P4D.Port436
import Submission.P4D.ThreeEquatorDifferential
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
open LashofThreeHandleGeometry LashofHigherHandleTargets
open DS049HigherHalfCover LashofKanPullbackComparison

/-- The original entire index-three attaching carrier, source, formal model and
actual differential. All geometric, fibration and comparison inputs are
proved producers; there is no remaining mathematical premise. -/
theorem threeAttaching_differential_homotopy_equivalence :
    ∃ r : LashofFormalGermSSet.formal (E := Space) Space Space attaching ⟶
        LashofRegularGermSSet.regular Space Space attaching,
      Nonempty (SSet.Homotopy
        (LashofFormalGermSSet.differential (E := Space) Space Space attaching ≫ r) (𝟙 _)) ∧
      Nonempty (SSet.Homotopy
        (r ≫ LashofFormalGermSSet.differential (E := Space) Space Space attaching) (𝟙 _)) := by
  let p := LashofRegularGermSSet.restriction (Q := Space) threeEquator_subset_negative
  let g := LashofRegularGermSSet.restriction (Q := Space) threeEquator_subset_positive
  let p' := LashofFormalGermSSet.restriction (E := Space) (Q := Space) threeEquator_subset_negative
  let g' := LashofFormalGermSSet.restriction (E := Space) (Q := Space) threeEquator_subset_positive
  let : Fibration p := LashofOriginalHalfRestrictionFibration.three_negative_restriction_fibration Space
  let : Fibration p' := LashofFormalGermSSet.formal_restriction_fibration
    threeEquator_subset_negative isClosed_threeEquator
  let dn := LashofFormalGermSSet.differential (E := Space) Space Space threeNegative
  let dp := LashofFormalGermSSet.differential (E := Space) Space Space threePositive
  let de := LashofFormalGermSSet.differential (E := Space) Space Space threeEquator
  obtain ⟨rn,⟨Hn⟩,⟨Gn⟩⟩ :=
    LashofOriginalHigherHalves.three_negative_differential_homotopy_equivalence
  obtain ⟨rp,⟨Hp⟩,⟨Gp⟩⟩ :=
    LashofOriginalHigherHalves.three_positive_differential_homotopy_equivalence
  obtain ⟨re,⟨He⟩,⟨Ge⟩⟩ := threeEquator_differential_homotopy_equivalence
  exact exists_original_pullback_homotopy_equivalence p g p' g' dn dp de
    ⟨rn,Hn,Gn⟩ ⟨rp,Hp,Gp⟩ ⟨re,He,Ge⟩
    (LashofFormalGermSSet.differential_restriction threeEquator_subset_negative)
    (LashofFormalGermSSet.differential_restriction threeEquator_subset_positive)
    (LashofRegularGermSSet.restriction (Q := Space) threeNegative_subset_attaching)
    (LashofRegularGermSSet.restriction (Q := Space) threePositive_subset_attaching)
    (LashofFormalGermSSet.restriction (E := Space) (Q := Space) threeNegative_subset_attaching)
    (LashofFormalGermSSet.restriction (E := Space) (Q := Space) threePositive_subset_attaching)
    (LashofNamedCoverPullback.regular_isPullback isClosed_threeNegative isClosed_threePositive
      threeNegative_union threeNegative_inter _ _ _ _)
    (LashofNamedCoverPullback.formal_isPullback isClosed_threeNegative isClosed_threePositive
      threeNegative_union threeNegative_inter _ _ _ _)
    (LashofFormalGermSSet.differential (E := Space) Space Space attaching)
    (LashofFormalGermSSet.differential_restriction threeNegative_subset_attaching)
    (LashofFormalGermSSet.differential_restriction threePositive_subset_attaching)

end LashofOriginalHigherEquatorComparison
#print axioms LashofOriginalHigherEquatorComparison.threeAttaching_differential_homotopy_equivalence
