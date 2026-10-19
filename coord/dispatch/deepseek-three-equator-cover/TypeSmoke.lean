import ThreeEquatorTargets
import HigherHalfCover

set_option autoImplicit false
open Set
open LashofHigherHandleTargets LashofOriginalHigherEquatorComparison

#check (threeSecondNegative : Set LashofThreeHandleGeometry.Space)
#check (threeSecondPositive : Set LashofThreeHandleGeometry.Space)
#check (threeSubEquator : Set LashofThreeHandleGeometry.Space)
#check (IsClosed threeSecondNegative : Prop)
#check (IsClosed threeSecondPositive : Prop)
#check (IsClosed threeSubEquator : Prop)
#check (IsCompact threeSecondNegative : Prop)
#check (IsCompact threeSecondPositive : Prop)
#check (IsCompact threeSubEquator : Prop)
#check (threeSecondNegative ∪ threeSecondPositive = threeEquator : Prop)
#check (threeSecondNegative ∩ threeSecondPositive = threeSubEquator : Prop)
#check (threeSubEquator ⊆ threeSecondNegative : Prop)
#check (threeSubEquator ⊆ threeSecondPositive : Prop)
#check (threeSecondNegative ⊆ threeEquator : Prop)
#check (threeSecondPositive ⊆ threeEquator : Prop)
#check DS049HigherHalfCover.isClosed_threeEquator
#check DS049HigherHalfCover.isCompact_threeEquator
#check ((PiLp.continuous_apply 2 _ (1 : Fin 3)).comp
  (continuous_fst : Continuous (Prod.fst : LashofThreeHandleGeometry.Space → _)))
