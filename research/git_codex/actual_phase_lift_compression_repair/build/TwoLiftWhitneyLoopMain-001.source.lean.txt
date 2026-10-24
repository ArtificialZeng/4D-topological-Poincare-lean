import TwoLiftWhitneyLoopCore

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
namespace Poincare4D.ActualPhaseLiftCompression
open Set Metric Function Topology
open scoped Manifold ContDiff
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualIncomingJointCollar ActualCompressionCapPairing ActualCompressionWholeImage
open ActualIncomingNativeCutNextSpec
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageMeridian ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming

/-- One actual native immersed sphere, with signed paired caps and every
paired-point source path null in the ORIGINAL ambient space. All cap, profile
and longitude inputs are internally obtained from the original tree data. -/
theorem twoLiftWhitneyLoopTarget_holds : twoLiftWhitneyLoopTarget := by
  intro T hT v
  letI := lChartedSpace (ieFamily T v)
  letI := lIsManifold (ieFamily T v)
  intro j β δ ρ hδ0 hδ hρ
  obtain ⟨d,ε,a,b,θ,ell,hε,hεR,hερ,hd,_hdrank,hcol,ha,hab,hbh,hθ,hell,
    _hpos,hlow,hhigh,_hclock,_hleft,_hright,houter,hinner,hm,hs,hsi,hlo,hup,_hmid⟩:=
    actualTwoLiftCompressionTarget_holds T hT v j β δ ρ hδ0
      (by linarith [Real.pi_pos]) hρ
  let c:=ieMarkedChart T v hT j
  let S:=twoLiftCompressionMap c d ε β θ ell
  have hε2 : ε≤2:=by norm_num [TorusNeighborhood.collarWidth] at hεR;linarith
  obtain ⟨hln,hun⟩:=cores_nonempty hε2
  have hpair:∀ q,q∈lowerCore ε → SignedPair S q:=by
    intro q hq
    exact signed_pair_from_cap_markings T hT v j β δ ε b d S (-δ)
      hε hεR hd hcol hbh hlo hup q hq.1 hq.2
  have hR:0<TorusNeighborhood.collarWidth/2:=by norm_num [TorusNeighborhood.collarWidth]
  have hsmall:ε<1/4:=by norm_num [TorusNeighborhood.collarWidth] at hεR;linarith
  have hJ:=jointCap_smooth c hR hε hεR hsmall
    (incoming_marked_chart_annulus T hT v j) β d hcol hd
  refine ⟨d,ε,a,b,θ,ell,hε,hεR,hερ,ha,hab,hbh,hd,hs,hsi,hln,hun,hpair,?_⟩
  exact actual_cap_pair_paths_null T hT v j d ε a b δ β θ ell
    hε ha hab hbh hθ.continuous hell.continuous hlow hhigh houter hinner hm hcol hJ.continuous hs.continuous

theorem twoLiftWhitneyLoop_exact_consumer : twoLiftWhitneyLoopTarget :=
  twoLiftWhitneyLoopExactRaw twoLiftWhitneyLoopTarget_holds
end Poincare4D.ActualPhaseLiftCompression
#print axioms Poincare4D.ActualPhaseLiftCompression.twoLiftWhitneyLoopTarget_holds
