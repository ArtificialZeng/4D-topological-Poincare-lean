import Submission.P4D.Port436
import Submission.P4D.Targets
import Submission.P4D.DifferentialClosedGluing

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false
open Set CategoryTheory
open LashofHigherHandleTargets

namespace DS049HigherHalfCover

/-! ### 1. Closedness and compactness of the six original subsets -/

theorem isClosed_twoNegative : IsClosed twoNegative := by
  have hc : IsClosed LashofTwoHandleGeometry.attaching :=
    LashofTwoHandleGeometry.isCompact_attaching.isClosed
  have hcoord : IsClosed {x : LashofTwoHandleGeometry.Space | x.1 0 ≤ 0} :=
    isClosed_le ((PiLp.continuous_apply 2 _ (0 : Fin 2)).comp continuous_fst) continuous_const
  show IsClosed (LashofTwoHandleGeometry.attaching ∩ {x : LashofTwoHandleGeometry.Space | x.1 0 ≤ 0})
  exact hc.inter hcoord

theorem isClosed_twoPositive : IsClosed twoPositive := by
  have hc : IsClosed LashofTwoHandleGeometry.attaching :=
    LashofTwoHandleGeometry.isCompact_attaching.isClosed
  have hcoord : IsClosed {x : LashofTwoHandleGeometry.Space | 0 ≤ x.1 0} :=
    isClosed_le continuous_const ((PiLp.continuous_apply 2 _ (0 : Fin 2)).comp continuous_fst)
  show IsClosed (LashofTwoHandleGeometry.attaching ∩ {x : LashofTwoHandleGeometry.Space | 0 ≤ x.1 0})
  exact hc.inter hcoord

theorem isClosed_twoEquator : IsClosed twoEquator := by
  have hc : IsClosed LashofTwoHandleGeometry.attaching :=
    LashofTwoHandleGeometry.isCompact_attaching.isClosed
  have hcoord : IsClosed {x : LashofTwoHandleGeometry.Space | x.1 0 = 0} :=
    isClosed_eq ((PiLp.continuous_apply 2 _ (0 : Fin 2)).comp continuous_fst) continuous_const
  show IsClosed (LashofTwoHandleGeometry.attaching ∩ {x : LashofTwoHandleGeometry.Space | x.1 0 = 0})
  exact hc.inter hcoord

theorem isClosed_threeNegative : IsClosed threeNegative := by
  have hc : IsClosed LashofThreeHandleGeometry.attaching :=
    LashofThreeHandleGeometry.isCompact_attaching.isClosed
  have hcoord : IsClosed {x : LashofThreeHandleGeometry.Space | x.1 0 ≤ 0} :=
    isClosed_le ((PiLp.continuous_apply 2 _ (0 : Fin 3)).comp continuous_fst) continuous_const
  show IsClosed (LashofThreeHandleGeometry.attaching ∩ {x : LashofThreeHandleGeometry.Space | x.1 0 ≤ 0})
  exact hc.inter hcoord

theorem isClosed_threePositive : IsClosed threePositive := by
  have hc : IsClosed LashofThreeHandleGeometry.attaching :=
    LashofThreeHandleGeometry.isCompact_attaching.isClosed
  have hcoord : IsClosed {x : LashofThreeHandleGeometry.Space | 0 ≤ x.1 0} :=
    isClosed_le continuous_const ((PiLp.continuous_apply 2 _ (0 : Fin 3)).comp continuous_fst)
  show IsClosed (LashofThreeHandleGeometry.attaching ∩ {x : LashofThreeHandleGeometry.Space | 0 ≤ x.1 0})
  exact hc.inter hcoord

theorem isClosed_threeEquator : IsClosed threeEquator := by
  have hc : IsClosed LashofThreeHandleGeometry.attaching :=
    LashofThreeHandleGeometry.isCompact_attaching.isClosed
  have hcoord : IsClosed {x : LashofThreeHandleGeometry.Space | x.1 0 = 0} :=
    isClosed_eq ((PiLp.continuous_apply 2 _ (0 : Fin 3)).comp continuous_fst) continuous_const
  show IsClosed (LashofThreeHandleGeometry.attaching ∩ {x : LashofThreeHandleGeometry.Space | x.1 0 = 0})
  exact hc.inter hcoord

theorem isCompact_twoNegative : IsCompact twoNegative :=
  IsCompact.of_isClosed_subset LashofTwoHandleGeometry.isCompact_attaching isClosed_twoNegative
    (fun _ hx => hx.1)

theorem isCompact_twoPositive : IsCompact twoPositive :=
  IsCompact.of_isClosed_subset LashofTwoHandleGeometry.isCompact_attaching isClosed_twoPositive
    (fun _ hx => hx.1)

theorem isCompact_twoEquator : IsCompact twoEquator :=
  IsCompact.of_isClosed_subset LashofTwoHandleGeometry.isCompact_attaching isClosed_twoEquator
    (fun _ hx => hx.1)

theorem isCompact_threeNegative : IsCompact threeNegative :=
  IsCompact.of_isClosed_subset LashofThreeHandleGeometry.isCompact_attaching isClosed_threeNegative
    (fun _ hx => hx.1)

theorem isCompact_threePositive : IsCompact threePositive :=
  IsCompact.of_isClosed_subset LashofThreeHandleGeometry.isCompact_attaching isClosed_threePositive
    (fun _ hx => hx.1)

theorem isCompact_threeEquator : IsCompact threeEquator :=
  IsCompact.of_isClosed_subset LashofThreeHandleGeometry.isCompact_attaching isClosed_threeEquator
    (fun _ hx => hx.1)

/-! ### 2. The original attaching/equator identities and subset relations -/

theorem twoNegative_union :
    twoNegative ∪ twoPositive = LashofTwoHandleGeometry.attaching := by
  ext x
  constructor
  · rintro (hx | hx)
    · exact hx.1
    · exact hx.1
  · intro hx
    rcases le_total (x.1 0) 0 with h | h
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx, h⟩

theorem twoNegative_inter :
    twoNegative ∩ twoPositive = twoEquator := by
  ext x
  constructor
  · rintro ⟨hx, hx'⟩
    exact ⟨hx.1, le_antisymm hx.2 hx'.2⟩
  · rintro ⟨hx, h0⟩
    exact ⟨⟨hx, h0.le⟩, ⟨hx, h0.ge⟩⟩

theorem threeNegative_union :
    threeNegative ∪ threePositive = LashofThreeHandleGeometry.attaching := by
  ext x
  constructor
  · rintro (hx | hx)
    · exact hx.1
    · exact hx.1
  · intro hx
    rcases le_total (x.1 0) 0 with h | h
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx, h⟩

theorem threeNegative_inter :
    threeNegative ∩ threePositive = threeEquator := by
  ext x
  constructor
  · rintro ⟨hx, hx'⟩
    exact ⟨hx.1, le_antisymm hx.2 hx'.2⟩
  · rintro ⟨hx, h0⟩
    exact ⟨⟨hx, h0.le⟩, ⟨hx, h0.ge⟩⟩

theorem twoEquator_subset_negative : twoEquator ⊆ twoNegative :=
  fun _ hx => ⟨hx.1, hx.2.le⟩

theorem twoEquator_subset_positive : twoEquator ⊆ twoPositive :=
  fun _ hx => ⟨hx.1, hx.2.ge⟩

theorem twoNegative_subset_attaching : twoNegative ⊆ LashofTwoHandleGeometry.attaching :=
  fun _ hx => hx.1

theorem twoPositive_subset_attaching : twoPositive ⊆ LashofTwoHandleGeometry.attaching :=
  fun _ hx => hx.1

theorem threeEquator_subset_negative : threeEquator ⊆ threeNegative :=
  fun _ hx => ⟨hx.1, hx.2.le⟩

theorem threeEquator_subset_positive : threeEquator ⊆ threePositive :=
  fun _ hx => ⟨hx.1, hx.2.ge⟩

theorem threeNegative_subset_attaching : threeNegative ⊆ LashofThreeHandleGeometry.attaching :=
  fun _ hx => hx.1

theorem threePositive_subset_attaching : threePositive ⊆ LashofThreeHandleGeometry.attaching :=
  fun _ hx => hx.1

/-! ### 3. The concrete regular and formal pullback squares -/

theorem two_regular_restriction_isPullback :
    IsPullback
      (LashofRegularGermSSet.restriction (Q := LashofTwoHandleGeometry.Space)
        (show twoNegative ⊆ twoNegative ∪ twoPositive from subset_union_left))
      (LashofRegularGermSSet.restriction (Q := LashofTwoHandleGeometry.Space)
        (show twoPositive ⊆ twoNegative ∪ twoPositive from subset_union_right))
      (LashofRegularGermSSet.restriction (Q := LashofTwoHandleGeometry.Space)
        (show twoNegative ∩ twoPositive ⊆ twoNegative from inter_subset_left))
      (LashofRegularGermSSet.restriction (Q := LashofTwoHandleGeometry.Space)
        (show twoNegative ∩ twoPositive ⊆ twoPositive from inter_subset_right)) :=
  LashofRegularClosedSSet.restriction_isPullback
    (M := LashofTwoHandleGeometry.Space) (Q := LashofTwoHandleGeometry.Space)
    (X := twoNegative) (Y := twoPositive) isClosed_twoNegative isClosed_twoPositive

theorem two_formal_restriction_isPullback :
    IsPullback
      (LashofFormalGermSSet.restriction (E := LashofTwoHandleGeometry.Space)
        (Q := LashofTwoHandleGeometry.Space)
        (show twoNegative ⊆ twoNegative ∪ twoPositive from subset_union_left))
      (LashofFormalGermSSet.restriction (E := LashofTwoHandleGeometry.Space)
        (Q := LashofTwoHandleGeometry.Space)
        (show twoPositive ⊆ twoNegative ∪ twoPositive from subset_union_right))
      (LashofFormalGermSSet.restriction (E := LashofTwoHandleGeometry.Space)
        (Q := LashofTwoHandleGeometry.Space)
        (show twoNegative ∩ twoPositive ⊆ twoNegative from inter_subset_left))
      (LashofFormalGermSSet.restriction (E := LashofTwoHandleGeometry.Space)
        (Q := LashofTwoHandleGeometry.Space)
        (show twoNegative ∩ twoPositive ⊆ twoPositive from inter_subset_right)) :=
  LashofFormalClosedSSet.restriction_isPullback
    (E := LashofTwoHandleGeometry.Space) (M := LashofTwoHandleGeometry.Space)
    (Q := LashofTwoHandleGeometry.Space)
    (X := twoNegative) (Y := twoPositive) isClosed_twoNegative isClosed_twoPositive

theorem three_regular_restriction_isPullback :
    IsPullback
      (LashofRegularGermSSet.restriction (Q := LashofThreeHandleGeometry.Space)
        (show threeNegative ⊆ threeNegative ∪ threePositive from subset_union_left))
      (LashofRegularGermSSet.restriction (Q := LashofThreeHandleGeometry.Space)
        (show threePositive ⊆ threeNegative ∪ threePositive from subset_union_right))
      (LashofRegularGermSSet.restriction (Q := LashofThreeHandleGeometry.Space)
        (show threeNegative ∩ threePositive ⊆ threeNegative from inter_subset_left))
      (LashofRegularGermSSet.restriction (Q := LashofThreeHandleGeometry.Space)
        (show threeNegative ∩ threePositive ⊆ threePositive from inter_subset_right)) :=
  LashofRegularClosedSSet.restriction_isPullback
    (M := LashofThreeHandleGeometry.Space) (Q := LashofThreeHandleGeometry.Space)
    (X := threeNegative) (Y := threePositive) isClosed_threeNegative isClosed_threePositive

theorem three_formal_restriction_isPullback :
    IsPullback
      (LashofFormalGermSSet.restriction (E := LashofThreeHandleGeometry.Space)
        (Q := LashofThreeHandleGeometry.Space)
        (show threeNegative ⊆ threeNegative ∪ threePositive from subset_union_left))
      (LashofFormalGermSSet.restriction (E := LashofThreeHandleGeometry.Space)
        (Q := LashofThreeHandleGeometry.Space)
        (show threePositive ⊆ threeNegative ∪ threePositive from subset_union_right))
      (LashofFormalGermSSet.restriction (E := LashofThreeHandleGeometry.Space)
        (Q := LashofThreeHandleGeometry.Space)
        (show threeNegative ∩ threePositive ⊆ threeNegative from inter_subset_left))
      (LashofFormalGermSSet.restriction (E := LashofThreeHandleGeometry.Space)
        (Q := LashofThreeHandleGeometry.Space)
        (show threeNegative ∩ threePositive ⊆ threePositive from inter_subset_right)) :=
  LashofFormalClosedSSet.restriction_isPullback
    (E := LashofThreeHandleGeometry.Space) (M := LashofThreeHandleGeometry.Space)
    (Q := LashofThreeHandleGeometry.Space)
    (X := threeNegative) (Y := threePositive) isClosed_threeNegative isClosed_threePositive

/-! ### 4. Differential compatibility of the concrete squares -/

theorem two_differential_negative :
    LashofRegularGermSSet.restriction (Q := LashofTwoHandleGeometry.Space)
        twoNegative_subset_attaching ≫
      LashofFormalGermSSet.differential (E := LashofTwoHandleGeometry.Space)
        LashofTwoHandleGeometry.Space LashofTwoHandleGeometry.Space twoNegative =
    LashofFormalGermSSet.differential (E := LashofTwoHandleGeometry.Space)
        LashofTwoHandleGeometry.Space LashofTwoHandleGeometry.Space
        LashofTwoHandleGeometry.attaching ≫
      LashofFormalGermSSet.restriction (E := LashofTwoHandleGeometry.Space)
        (Q := LashofTwoHandleGeometry.Space) twoNegative_subset_attaching :=
  LashofFormalGermSSet.differential_restriction (E := LashofTwoHandleGeometry.Space)
    (M := LashofTwoHandleGeometry.Space) (Q := LashofTwoHandleGeometry.Space)
    (X := twoNegative) (K := LashofTwoHandleGeometry.attaching) twoNegative_subset_attaching

theorem two_differential_equator_negative :
    LashofRegularGermSSet.restriction (Q := LashofTwoHandleGeometry.Space)
        twoEquator_subset_negative ≫
      LashofFormalGermSSet.differential (E := LashofTwoHandleGeometry.Space)
        LashofTwoHandleGeometry.Space LashofTwoHandleGeometry.Space twoEquator =
    LashofFormalGermSSet.differential (E := LashofTwoHandleGeometry.Space)
        LashofTwoHandleGeometry.Space LashofTwoHandleGeometry.Space twoNegative ≫
      LashofFormalGermSSet.restriction (E := LashofTwoHandleGeometry.Space)
        (Q := LashofTwoHandleGeometry.Space) twoEquator_subset_negative :=
  LashofFormalGermSSet.differential_restriction (E := LashofTwoHandleGeometry.Space)
    (M := LashofTwoHandleGeometry.Space) (Q := LashofTwoHandleGeometry.Space)
    (X := twoEquator) (K := twoNegative) twoEquator_subset_negative

theorem three_differential_negative :
    LashofRegularGermSSet.restriction (Q := LashofThreeHandleGeometry.Space)
        threeNegative_subset_attaching ≫
      LashofFormalGermSSet.differential (E := LashofThreeHandleGeometry.Space)
        LashofThreeHandleGeometry.Space LashofThreeHandleGeometry.Space threeNegative =
    LashofFormalGermSSet.differential (E := LashofThreeHandleGeometry.Space)
        LashofThreeHandleGeometry.Space LashofThreeHandleGeometry.Space
        LashofThreeHandleGeometry.attaching ≫
      LashofFormalGermSSet.restriction (E := LashofThreeHandleGeometry.Space)
        (Q := LashofThreeHandleGeometry.Space) threeNegative_subset_attaching :=
  LashofFormalGermSSet.differential_restriction (E := LashofThreeHandleGeometry.Space)
    (M := LashofThreeHandleGeometry.Space) (Q := LashofThreeHandleGeometry.Space)
    (X := threeNegative) (K := LashofThreeHandleGeometry.attaching) threeNegative_subset_attaching

theorem three_differential_equator_negative :
    LashofRegularGermSSet.restriction (Q := LashofThreeHandleGeometry.Space)
        threeEquator_subset_negative ≫
      LashofFormalGermSSet.differential (E := LashofThreeHandleGeometry.Space)
        LashofThreeHandleGeometry.Space LashofThreeHandleGeometry.Space threeEquator =
    LashofFormalGermSSet.differential (E := LashofThreeHandleGeometry.Space)
        LashofThreeHandleGeometry.Space LashofThreeHandleGeometry.Space threeNegative ≫
      LashofFormalGermSSet.restriction (E := LashofThreeHandleGeometry.Space)
        (Q := LashofThreeHandleGeometry.Space) threeEquator_subset_negative :=
  LashofFormalGermSSet.differential_restriction (E := LashofThreeHandleGeometry.Space)
    (M := LashofThreeHandleGeometry.Space) (Q := LashofThreeHandleGeometry.Space)
    (X := threeEquator) (K := threeNegative) threeEquator_subset_negative

end DS049HigherHalfCover
#print axioms DS049HigherHalfCover.isClosed_twoNegative
#print axioms DS049HigherHalfCover.isClosed_twoPositive
#print axioms DS049HigherHalfCover.isClosed_twoEquator
#print axioms DS049HigherHalfCover.isClosed_threeNegative
#print axioms DS049HigherHalfCover.isClosed_threePositive
#print axioms DS049HigherHalfCover.isClosed_threeEquator
#print axioms DS049HigherHalfCover.isCompact_twoNegative
#print axioms DS049HigherHalfCover.isCompact_twoPositive
#print axioms DS049HigherHalfCover.isCompact_twoEquator
#print axioms DS049HigherHalfCover.isCompact_threeNegative
#print axioms DS049HigherHalfCover.isCompact_threePositive
#print axioms DS049HigherHalfCover.isCompact_threeEquator
#print axioms DS049HigherHalfCover.twoNegative_union
#print axioms DS049HigherHalfCover.twoNegative_inter
#print axioms DS049HigherHalfCover.threeNegative_union
#print axioms DS049HigherHalfCover.threeNegative_inter
#print axioms DS049HigherHalfCover.two_regular_restriction_isPullback
#print axioms DS049HigherHalfCover.two_formal_restriction_isPullback
#print axioms DS049HigherHalfCover.three_regular_restriction_isPullback
#print axioms DS049HigherHalfCover.three_formal_restriction_isPullback
#print axioms DS049HigherHalfCover.two_differential_negative
#print axioms DS049HigherHalfCover.two_differential_equator_negative
#print axioms DS049HigherHalfCover.three_differential_negative
#print axioms DS049HigherHalfCover.three_differential_equator_negative
