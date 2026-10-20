import ActualRegularFootHalfcorner
import ActualFilledRegularTailIdentity
import RetainedClosedComponents

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualRetainedFootPreimage
open ProperCobordism OriginalCountableMorseDecomposition ProperMorseSlabCrossing
  ActualRegularFootHalfcorner ActualFilledRegularTailIdentity
  ActualClosedTailCompactRegion RetainedClosedComponents

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P}

#check @exists_original_regular_foot_halfcorner
#check @OriginalFootHalfcornerData
#check @OriginalFootHalfcornerData.map
#check @OriginalFootHalfcornerData.height
#check @OriginalFootHalfcornerData.center
#check @original_retained_frontier_eq_level_inter
#check @retainedSet
#check @RetainedClosedComponents.component_subset_retained
#check @IsPreconnected.subset_connectedComponentIn
#check @isPreconnected_range
#check @pathConnectedSpace_iff_univ
#check @Convex.isPathConnected
#check @convex_Icc
#check @convex_closedBall
#check @Metric.mem_closedBall_self
#check @IsPathConnected.prod
#check @Set.univ_prod_univ
#check @IsPathConnected.image
#check @isPathConnected_univ
#check @IsPathConnected.prod

end Poincare4D.ActualRetainedFootPreimage
