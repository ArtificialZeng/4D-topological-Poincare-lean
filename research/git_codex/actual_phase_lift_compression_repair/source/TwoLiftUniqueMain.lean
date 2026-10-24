import TwoLiftCentralHit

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

theorem twoLiftUniqueOppositeTorusTarget_holds : twoLiftUniqueOppositeTorusTarget := by
  intro T hT v
  letI := lChartedSpace (ieFamily T v)
  letI := lIsManifold (ieFamily T v)
  intro j β δ ρ hδ0 hδ hρ
  obtain ⟨d,ε,a,b,θ,ell,hε,hεR,hερ,hd,_hdrank,hcol,ha,hab,hbh,hθ,_hell,
    _hpos,hlow,hhigh,hclock,hleft,hright,houter,_hinner,hm,hs,hsi,hlo,hup,hmid⟩:=
    actualTwoLiftCompressionTarget_holds T hT v j β δ ρ hδ0 (by linarith [Real.pi_pos]) hρ
  let c:=ieMarkedChart T v hT j
  let S:=twoLiftCompressionMap c d ε β θ ell
  have hε2 : ε≤2 := by norm_num [TorusNeighborhood.collarWidth] at hεR;linarith
  obtain ⟨hln,hun⟩:=cores_nonempty hε2
  have hpair : ∀ p,p∈lowerCore ε → SignedPair S p := by
    intro p hp
    exact signed_pair_from_cap_markings T hT v j β δ ε b d S (-δ)
      hε hεR hd hcol hbh hlo hup p hp.1 hp.2
  have hR : 0<TorusNeighborhood.collarWidth/2 := by norm_num [TorusNeighborhood.collarWidth]
  obtain ⟨_hmono,hbounds⟩:=clock_monotone_of_actual_data
    (by linarith [Real.pi_pos]) (ha.trans hab) hθ.continuous hlow hhigh hclock
  refine ⟨d,ε,a,b,θ,ell,hε,hεR,hερ,ha,hab,hbh,hd,hs,hsi,hln,hun,hpair,?_⟩
  intro u
  obtain ⟨p,hp,hu⟩:=unique_central_opposite_hit c d hR
    (incoming_marked_chart_annulus T hT v j) hδ0 hδ ha hab hbh β θ ell hθ hclock hleft hright hbounds hmid u
  have hpn : p∉lowerCore ε ∪ upperCore ε := by
    intro hc
    have hh:=abs_lt.mp hp.1
    rcases hc with hc|hc <;> have hheight:=hc.1 <;> linarith
  refine ⟨p,⟨hpn,hp.2⟩,?_⟩
  intro q hq
  apply hu q
  refine ⟨?_,hq.2⟩
  by_contra hh
  obtain ⟨z,hz,hmap,hopp⟩:=actual_noncentral_coordinates c d hε hεR hδ0 hδ ha hab hbh
    β θ ell hθ.continuous hlow hhigh hclock hleft hright houter hm q hq.1 (le_of_not_gt hh)
  have hzsrc : z∈c.source:=incoming_marked_chart_annulus T hT v j hz
  have hus : ((u:ℂ),-(β:ℂ))∈c.source := by
    apply incoming_marked_chart_annulus T hT v j
    constructor <;> simpa only [Circle.norm_coe,norm_neg,sub_self,abs_zero] using hR
  have heq:=c.toPartialEquiv.injOn hzsrc hus (hmap.symm.trans hq.2)
  exact hopp (congrArg Prod.snd heq)

theorem twoLiftUnique_exact_consumer : twoLiftUniqueOppositeTorusTarget :=
  twoLiftUniqueExactRaw twoLiftUniqueOppositeTorusTarget_holds
end Poincare4D.ActualPhaseLiftCompression
#print axioms Poincare4D.ActualPhaseLiftCompression.twoLiftUniqueOppositeTorusTarget_holds
