import Submission.P4D.Port436
import Submission.P4D.ThreeSecondHalvesDifferential
import Submission.P4D.ThreeSubEquatorDifferential
import Submission.P4D.IsPullbackComparison
import Submission.P4D.ThreeEquatorRestrictionFibration
import Submission.P4D.ThreeEquatorCover
import Submission.P4D.NamedCoverPullback

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
open Set CategoryTheory HomotopicalAlgebra
open SSet.modelCategoryQuillen

namespace LashofOriginalHigherEquatorComparison
open LashofThreeHandleGeometry LashofHigherHandleTargets
open DS050ThreeEquatorCover LashofKanPullbackComparison

/-- The original entire index-three equator carrier, source, formal model and
actual differential. All geometric, fibration and comparison inputs are
proved producers; there is no remaining mathematical premise. -/
theorem threeEquator_differential_homotopy_equivalence :
    ∃ r : LashofFormalGermSSet.formal (E := Space) Space Space threeEquator ⟶
        LashofRegularGermSSet.regular Space Space threeEquator,
      Nonempty (SSet.Homotopy
        (LashofFormalGermSSet.differential (E := Space) Space Space threeEquator ≫ r) (𝟙 _)) ∧
      Nonempty (SSet.Homotopy
        (r ≫ LashofFormalGermSSet.differential (E := Space) Space Space threeEquator) (𝟙 _)) := by
  let p := LashofRegularGermSSet.restriction (Q := Space) threeSubEquator_subset_negative
  let g := LashofRegularGermSSet.restriction (Q := Space) threeSubEquator_subset_positive
  let p' := LashofFormalGermSSet.restriction (E := Space) (Q := Space) threeSubEquator_subset_negative
  let g' := LashofFormalGermSSet.restriction (E := Space) (Q := Space) threeSubEquator_subset_positive
  let : Fibration p := LashofThreeEquatorRestrictionFibration.negative_restriction_fibration Space
  let : Fibration p' := LashofFormalGermSSet.formal_restriction_fibration
    threeSubEquator_subset_negative isClosed_threeSubEquator
  let dn := LashofFormalGermSSet.differential (E := Space) Space Space threeSecondNegative
  let dp := LashofFormalGermSSet.differential (E := Space) Space Space threeSecondPositive
  let de := LashofFormalGermSSet.differential (E := Space) Space Space threeSubEquator
  obtain ⟨rn,⟨Hn⟩,⟨Gn⟩⟩ :=
    threeSecondNegative_differential_homotopy_equivalence
  obtain ⟨rp,⟨Hp⟩,⟨Gp⟩⟩ :=
    threeSecondPositive_differential_homotopy_equivalence
  obtain ⟨re,⟨He⟩,⟨Ge⟩⟩ := threeSubEquator_differential_homotopy_equivalence
  exact exists_original_pullback_homotopy_equivalence p g p' g' dn dp de
    ⟨rn,Hn,Gn⟩ ⟨rp,Hp,Gp⟩ ⟨re,He,Ge⟩
    (LashofFormalGermSSet.differential_restriction threeSubEquator_subset_negative)
    (LashofFormalGermSSet.differential_restriction threeSubEquator_subset_positive)
    (LashofRegularGermSSet.restriction (Q := Space) threeSecondNegative_subset_equator)
    (LashofRegularGermSSet.restriction (Q := Space) threeSecondPositive_subset_equator)
    (LashofFormalGermSSet.restriction (E := Space) (Q := Space) threeSecondNegative_subset_equator)
    (LashofFormalGermSSet.restriction (E := Space) (Q := Space) threeSecondPositive_subset_equator)
    (LashofNamedCoverPullback.regular_isPullback isClosed_threeSecondNegative isClosed_threeSecondPositive
      threeSecondNegative_union threeSecondNegative_inter _ _ _ _)
    (LashofNamedCoverPullback.formal_isPullback isClosed_threeSecondNegative isClosed_threeSecondPositive
      threeSecondNegative_union threeSecondNegative_inter _ _ _ _)
    (LashofFormalGermSSet.differential (E := Space) Space Space threeEquator)
    (LashofFormalGermSSet.differential_restriction threeSecondNegative_subset_equator)
    (LashofFormalGermSSet.differential_restriction threeSecondPositive_subset_equator)

end LashofOriginalHigherEquatorComparison
#print axioms LashofOriginalHigherEquatorComparison.threeEquator_differential_homotopy_equivalence
