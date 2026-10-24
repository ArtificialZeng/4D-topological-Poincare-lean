import ControlledImageTarget
import CompressionCapChain
import CompressionMarkings

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
namespace Poincare4D.ActualCompressionWholeImage
open Set Metric Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ActualIncomingJointCollar ActualRoundedCompressionProfiles ActualIncomingImmersedCap
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageMeridian ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualIncomingNativeCutNextSpec

/-- Original filling obtained ONCE; any requested positive radius controls
its new collar width. Reuses the actual phase/radial producer and native rank
proofs, never changes the filling or assumes the final immersion. -/
theorem controlledRoundedTarget_holds : controlledRoundedTarget := by
  intro T hT v
  letI := lChartedSpace (ieFamily T v)
  letI := lIsManifold (ieFamily T v)
  intro j β δ ρ hδ hδπ hρ
  obtain ⟨d,hd,hrank,ε₀,hε₀,hε₀R,hcol₀,_⟩:=actualIncomingImmersedCapTarget_holds T hT v j β
  let ε:=min (ε₀/2) (ρ/2)
  have hε:0<ε:=lt_min (by linarith) (by linarith)
  have hε₀':ε<ε₀:=(min_le_left _ _).trans_lt (by linarith)
  have hερ:ε<ρ:=(min_le_right _ _).trans_lt (by linarith)
  have hεR:ε<TorusNeighborhood.collarWidth/2:=hε₀'.trans hε₀R
  have hcol:∀ z:ℂ,|‖z‖-1|<ε → d z=(ieMarkedChart T v hT j).toPartialEquiv (z,(β:ℂ)):=
    fun z hz=>hcol₀ z (hz.trans hε₀')
  have hR:0<TorusNeighborhood.collarWidth/2:=by norm_num [TorusNeighborhood.collarWidth]
  have hsmall:ε<1/4:=by norm_num [TorusNeighborhood.collarWidth] at hεR;linarith
  obtain ⟨hj,hDrank,_⟩:=jointCollarTarget_holds (ieSet T v) (ieMarkedChart T v hT j)
    (TorusNeighborhood.collarWidth/2) ε hR hε hεR hsmall
    (incoming_marked_chart_annulus T hT v j) β d hd hrank hcol
  obtain ⟨a,b,ha,hab,hbh,hθ,hl,hpos,hlow,hhigh,hclock,hleft,hright,houter,hinner,hm⟩:=
    compressionProfilesTarget_holds ε δ hε hsmall hδ hδπ
  have hb:0<b:=ha.trans hab
  refine ⟨d,ε,a,b,phaseClock δ b,radialProfile a b,hε,hεR,hερ,hd,hrank,hcol,ha,hab,hbh,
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
      (radialProfile_outer hab hp') (ActualCompressionHemisphereRank.original_capCoord_derivative_injective p hn)
      (hDrank _ _ (capCoord_in_rank_region hε hab hb hbh hm p hp'))
end Poincare4D.ActualCompressionWholeImage
#print axioms Poincare4D.ActualCompressionWholeImage.controlledRoundedTarget_holds
