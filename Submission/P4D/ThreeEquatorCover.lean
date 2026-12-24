import Submission.P4D.Port436
import Submission.P4D.ThreeEquatorTargets
import Submission.P4D.HigherHalfCover

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false
open Set
open LashofHigherHandleTargets LashofOriginalHigherEquatorComparison

namespace DS050ThreeEquatorCover

/-! ### Closedness -/

theorem isClosed_threeSecondNegative : IsClosed threeSecondNegative := by
  have hcoord : IsClosed {x : LashofThreeHandleGeometry.Space | x.1 1 ≤ 0} :=
    isClosed_le ((PiLp.continuous_apply 2 _ (1 : Fin 3)).comp continuous_fst) continuous_const
  have h := DS049HigherHalfCover.isClosed_threeEquator.inter hcoord
  exact h

theorem isClosed_threeSecondPositive : IsClosed threeSecondPositive := by
  have hcoord : IsClosed {x : LashofThreeHandleGeometry.Space | 0 ≤ x.1 1} :=
    isClosed_le continuous_const ((PiLp.continuous_apply 2 _ (1 : Fin 3)).comp continuous_fst)
  have h := DS049HigherHalfCover.isClosed_threeEquator.inter hcoord
  exact h

theorem isClosed_threeSubEquator : IsClosed threeSubEquator := by
  have hcoord : IsClosed {x : LashofThreeHandleGeometry.Space | x.1 1 = 0} :=
    isClosed_eq ((PiLp.continuous_apply 2 _ (1 : Fin 3)).comp continuous_fst) continuous_const
  have h := DS049HigherHalfCover.isClosed_threeEquator.inter hcoord
  exact h

/-! ### Compactness (closed subsets of the already compact original equator) -/

theorem isCompact_threeSecondNegative : IsCompact threeSecondNegative :=
  IsCompact.of_isClosed_subset DS049HigherHalfCover.isCompact_threeEquator
    isClosed_threeSecondNegative (fun _ hx => hx.1)

theorem isCompact_threeSecondPositive : IsCompact threeSecondPositive :=
  IsCompact.of_isClosed_subset DS049HigherHalfCover.isCompact_threeEquator
    isClosed_threeSecondPositive (fun _ hx => hx.1)

theorem isCompact_threeSubEquator : IsCompact threeSubEquator :=
  IsCompact.of_isClosed_subset DS049HigherHalfCover.isCompact_threeEquator
    isClosed_threeSubEquator (fun _ hx => hx.1)

/-! ### Literal union, intersection and subset relations -/

theorem threeSecondNegative_union :
    threeSecondNegative ∪ threeSecondPositive = threeEquator := by
  ext x
  constructor
  · rintro (hx | hx)
    · exact hx.1
    · exact hx.1
  · intro hx
    rcases le_total (x.1 1) 0 with h | h
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx, h⟩

theorem threeSecondNegative_inter :
    threeSecondNegative ∩ threeSecondPositive = threeSubEquator := by
  ext x
  constructor
  · rintro ⟨hx, hx'⟩
    exact ⟨hx.1, le_antisymm hx.2 hx'.2⟩
  · rintro ⟨hx, h0⟩
    exact ⟨⟨hx, h0.le⟩, ⟨hx, h0.ge⟩⟩

theorem threeSubEquator_subset_negative : threeSubEquator ⊆ threeSecondNegative :=
  fun _ hx => ⟨hx.1, hx.2.le⟩

theorem threeSubEquator_subset_positive : threeSubEquator ⊆ threeSecondPositive :=
  fun _ hx => ⟨hx.1, hx.2.ge⟩

theorem threeSecondNegative_subset_equator : threeSecondNegative ⊆ threeEquator :=
  fun _ hx => hx.1

theorem threeSecondPositive_subset_equator : threeSecondPositive ⊆ threeEquator :=
  fun _ hx => hx.1

end DS050ThreeEquatorCover
#print axioms DS050ThreeEquatorCover.isClosed_threeSecondNegative
#print axioms DS050ThreeEquatorCover.isClosed_threeSecondPositive
#print axioms DS050ThreeEquatorCover.isClosed_threeSubEquator
#print axioms DS050ThreeEquatorCover.isCompact_threeSecondNegative
#print axioms DS050ThreeEquatorCover.isCompact_threeSecondPositive
#print axioms DS050ThreeEquatorCover.isCompact_threeSubEquator
#print axioms DS050ThreeEquatorCover.threeSecondNegative_union
#print axioms DS050ThreeEquatorCover.threeSecondNegative_inter
#print axioms DS050ThreeEquatorCover.threeSubEquator_subset_negative
#print axioms DS050ThreeEquatorCover.threeSubEquator_subset_positive
#print axioms DS050ThreeEquatorCover.threeSecondNegative_subset_equator
#print axioms DS050ThreeEquatorCover.threeSecondPositive_subset_equator
