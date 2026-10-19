import DesignProperQuotient
import WhiteheadLimitQuotient
import Mathlib.Topology.Maps.Proper.Basic

/-! DS070 specifications only. Existing compact-collapse closedness is reused.
Neither checkpoint is asserted as proved by defining these propositions. -/
noncomputable section
set_option autoImplicit false
universe u
namespace Poincare4D.BingShrinking.Whitehead.CompactCollapseQuotientContract
open Set Topology

/-- CP1: the original metric collapse of a nonempty compact set is proper and
is a quotient map. The ambient metric space need not be proper or compact. -/
def CompactCollapseCheckpoint : Prop :=
  ∀ {X : Type u} [MetricSpace X] (K : Set X), IsCompact K → K.Nonempty →
    IsProperMap (collapseMap K) ∧ IsQuotientMap (collapseMap K)

/-- CP2: the SAME actual levelwise Whitehead collapse is proper and a quotient
map, on its existing domain and codomain topologies. -/
def ActualLevelCollapseCheckpoint : Prop :=
  IsProperMap PrototypeLimitQuotientContract.levelCollapse ∧
    IsQuotientMap PrototypeLimitQuotientContract.levelCollapse

#check CompactCollapseCheckpoint
#check ActualLevelCollapseCheckpoint
#check Poincare4D.BingShrinking.Whitehead.isClosedMap_collapseMap
#check Poincare4D.BingShrinking.Whitehead.collapseMap_eq_iff
#check isProperMap_iff_isClosedMap_and_compact_fibers
#check IsProperMap.prodMap
#check Homeomorph.isProperMap
#check isProperMap_id
#check IsClosedMap.isQuotientMap
#check PrototypeLimitQuotientContract.isCompact_whSpatial
#check PrototypeLimitQuotientContract.whSpatial_nonempty

end Poincare4D.BingShrinking.Whitehead.CompactCollapseQuotientContract
