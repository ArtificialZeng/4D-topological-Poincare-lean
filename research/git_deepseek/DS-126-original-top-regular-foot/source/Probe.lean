import ActualTopRegularFootHalfcorner

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualTopRegularFootHalfcorner
open ProperCobordism OriginalCountableMorseDecomposition ProperMorseSlabCrossing
  ActualRegularFootHalfcorner ActualFilledRegularTailIdentity
  ActualClosedTailCompactRegion RetainedClosedComponents

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} (R : OriginalRealization U) (n : ℕ) (p : U)

#check @exists_original_top_regular_foot_coordinates
#check @exists_original_top_wide_foot_coordinates
#check @topCompensatedFootMap
#check @OriginalTopFootHalfcornerData
#check @OriginalTopFootHalfcornerData.chart
#check @OriginalTopFootHalfcornerData.radius_pos
#check @OriginalTopFootHalfcornerData.thickness_pos
#check @OriginalTopFootHalfcornerData.thickness_lt_one
#check @OriginalTopFootHalfcornerData.thickness_le_radius
#check @OriginalTopFootHalfcornerData.wide_target
#check @OriginalTopFootHalfcornerData.embedding
#check @OriginalTopFootHalfcornerData.in_top_neighborhood
#check @OriginalTopFootHalfcornerData.base
#check @OriginalTopFootHalfcornerData.nativeTime
#check @OriginalTopFootHalfcornerData.height
#check @OriginalTopFootHalfcornerData.top_iff
#check @OriginalTopFootHalfcornerData.avoids_bottom
#check @OriginalTopFootHalfcornerData.zero
#check @OriginalTopFootHalfcornerData.center
#check @exists_original_top_regular_foot_halfcorner
#check @upperTopFootMap
#check @isPathConnected_upperTopFootSource
#check @upperTopFootMap_mem_retained
#check @exists_actual_retained_top_foot_preimage
#print axioms exists_original_top_regular_foot_halfcorner
#print axioms exists_actual_retained_top_foot_preimage

end Poincare4D.ActualTopRegularFootHalfcorner
