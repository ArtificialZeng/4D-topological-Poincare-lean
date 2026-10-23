import EdgeAndPortInputResidents

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualEdgeAndPortNDR
open Set Metric Topology Function ContinuousMap unitInterval
open GlobalSelfPlumbing ActualReembeddingContract ActualAttachingCoreNDR
open RelativeMappingCylinderCollapse ActualMultiportCoreNDR ActualCornerEdgeNDR
open ActualStageSpineRelativeCollapse
variable {n : ℕ}

/-- The already constructed whole edge NDR stays in its actual closed collar. -/
def edgeLocalNDR (sign : Fin n → Bool) : LocalNDR (PositiveBoundary sign) (edge sign) where
  data := actualEdgeNDR n sign
  region := range (edgeCollar sign)
  core_subset := by
    rw [←edgeCollar_zero_range sign]
    rintro _ ⟨p,rfl⟩
    exact ⟨(p,0),rfl⟩
  motion_mem t := by
    rintro _ ⟨p,rfl⟩
    change (actualEdgeNDR n sign).motion (t,edgeCollar sign p)∈range (edgeCollar sign)
    rw [actualEdgeNDR_motion]
    exact ⟨_,rfl⟩
  motion_outside t b hb := by
    apply actualEdgeNDR_fixed_off_support
    rintro ⟨p,_,hp⟩
    exact hb ⟨p,hp⟩
  distance_outside b hb := by
    simp only [actualEdgeNDR,ndr_cast_distance]
    change collarDistance (edgeCollar sign) (isClosedEmbedding_edgeCollar sign) b=1
    simp [collarDistance,hb]

/-- The actual enlarged original port chart avoids the WHOLE edge collar.
This derives the compatibility needed for the union from the original geometry. -/
theorem edge_port_regions_disjoint (sign : Fin n → Bool) (k : Fin n) (R : ℝ)
    (hR : ExplicitFiniteGeneratorTubes.radius sign k < R)
    (hs : univ ×ˢ closedBall (0 : Plane) R ⊆ originalOpenCoordinates sign k) :
    Disjoint (edgeLocalNDR sign).region (portData sign k R hR hs).region := by
  change Disjoint (range (edgeCollar sign)) (range (widePositiveChart sign k R hs))
  rw [disjoint_left]
  rintro b ⟨p,rfl⟩ ⟨q,hq⟩
  apply wideBoundaryChart_avoids_collar sign k R hs q
  exact ⟨(p.1.val,p.2),(congrArg Subtype.val hq).symm⟩

#print axioms edge_port_regions_disjoint
end Poincare4D.ActualEdgeAndPortNDR
