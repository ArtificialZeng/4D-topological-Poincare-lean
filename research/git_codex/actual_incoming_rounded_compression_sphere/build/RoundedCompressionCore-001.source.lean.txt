import CompressionCapChain
import CompressionMarkings

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualIncomingJointCollar
open Set Metric Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ActualRoundedCompressionProfiles ActualIncomingImmersedCap
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageMeridian ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualIncomingNativeCutNextSpec

/-- Full original assembly from one independent SOURCE-sphere projection lemma.
This intermediate is not the final raw producer: the named source lemma must be
supplied by its actual proof, never assumed as a final mathematical input. -/
theorem originalRoundedCompression_from_source_projection
    (hprojection:∀ p:CellBoundary 3,CompressionSphere.sh p≠0 →
      Injective (mfderiv 𝓘(ℝ,E2) IPlane CompressionSphere.capCoord p)) :
    actualRoundedCompressionSphereTarget := by
  intro T hT v
  letI := lChartedSpace (ieFamily T v)
  letI := lIsManifold (ieFamily T v)
  intro j β δ hδ hδπ
  obtain ⟨d,hd,hrank,ε,hε,hεR,hcol,_⟩:=actualIncomingImmersedCapTarget_holds T hT v j β
  have hR:0<TorusNeighborhood.collarWidth/2:=by norm_num [TorusNeighborhood.collarWidth]
  have hsmall:ε<1/4:=by norm_num [TorusNeighborhood.collarWidth] at hεR;linarith
  obtain ⟨hj,hDrank,_⟩:=jointCollarTarget_holds (ieSet T v) (ieMarkedChart T v hT j)
    (TorusNeighborhood.collarWidth/2) ε hR hε hεR hsmall
    (incoming_marked_chart_annulus T hT v j) β d hd hrank hcol
  obtain ⟨a,b,ha,hab,hbh,hθ,hl,hpos,hlow,hhigh,hclock,hleft,hright,houter,hinner,hm⟩:=
    compressionProfilesTarget_holds ε δ hε hsmall hδ hδπ
  have hb:0<b:=ha.trans hab
  refine ⟨d,ε,a,b,phaseClock δ b,radialProfile a b,hε,hεR,hd,hrank,hcol,ha,hab,hbh,
    hθ,hl,hpos,hlow,hhigh,hclock,hleft,hright,houter,hinner,
    (fun p hp=>profile_sphere_margin hab hbh hm p hp),
    roundedCompressionMap_smooth (ieMarkedChart T v hT j) d ε β hθ hl hj,?_,
    (fun p hp=>roundedCompression_lower_mark (ieMarkedChart T v hT j) d ε δ β hab hb p hp),
    (fun p hp=>roundedCompression_upper_mark (ieMarkedChart T v hT j) d ε δ β hab hb p hp),
    (fun p hp=>roundedCompression_middle_mark (ieMarkedChart T v hT j) d hε β hab hbh p hp)⟩
  intro p
  by_cases hp:|CompressionSphere.sh p|<b
  · exact roundedCompressionMap_rank_middle (ieMarkedChart T v hT j) d hR hε hεR
      (incoming_marked_chart_annulus T hT v j) β hθ hl p
      (hclock _ hp).ne' (hpos _).ne' (profile_sphere_margin hab hbh hm p hp.le)
  · have hp':b≤|CompressionSphere.sh p|:=le_of_not_gt hp
    have hn:CompressionSphere.sh p≠0:=by intro he;rw [he,abs_zero] at hp';linarith
    exact roundedCompressionMap_rank_cap (ieMarkedChart T v hT j) d ε β hθ hl hj p
      (phaseClock_deriv_flat δ hb hp') (radialProfile_deriv_flat hab hbh hp')
      (radialProfile_outer hab hp') (hprojection p hn)
      (hDrank _ _ (capCoord_in_rank_region hε hab hb hbh hm p hp'))
end Poincare4D.ActualIncomingJointCollar
