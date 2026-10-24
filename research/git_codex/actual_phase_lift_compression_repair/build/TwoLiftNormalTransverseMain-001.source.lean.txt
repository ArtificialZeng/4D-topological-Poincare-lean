import TwoLiftNativeRadialCore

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

theorem twoLiftNormalTransverseTarget_holds : twoLiftNormalTransverseTarget := by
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
  have hunique : ∀ q, q∉lowerCore ε ∪ upperCore ε →
      twoLiftCompressionMap c d ε β θ ell q=c.toPartialEquiv ((u:ℂ),-(β:ℂ)) → q=p := by
    intro q hqn hqeq
    apply hu q
    refine ⟨?_,hqeq⟩
    by_contra hh
    obtain ⟨z,hz,hmap,hopp⟩:=actual_noncentral_coordinates c d hε hεR hδ0 hδ ha hab hbh
      β θ ell hθ.continuous hlow hhigh hclock hleft hright houter hm q hqn (le_of_not_gt hh)
    have hzsrc : z∈c.source:=incoming_marked_chart_annulus T hT v j hz
    have hus : ((u:ℂ),-(β:ℂ))∈c.source := by
      apply incoming_marked_chart_annulus T hT v j
      constructor <;> simpa only [Circle.norm_coe,norm_neg,sub_self,abs_zero] using hR
    have heq:=c.toPartialEquiv.injOn hzsrc hus (hmap.symm.trans hqeq)
    exact hopp (congrArg Prod.snd heq)
  have htrans : NativeNormalTransverse S (originalRadialDisk c u β) p :=
    native_transverse_from_central c S hR (incoming_marked_chart_annulus T hT v j)
      u β θ hmid p hp.1 (hs.mdifferentiableAt (by simp)) (hsi p) hp.2
  refine ⟨p,hpn,hp.2,htrans,?_⟩
  intro q s t hs ht hqn
  constructor
  · intro hhit
    obtain ⟨hszero,htzero⟩:=actual_radial_normal_hit c d hε hεR
      (by norm_num [TorusNeighborhood.collarWidth]) (incoming_marked_chart_annulus T hT v j)
      hδ0 hδ ha hab hbh β θ ell hθ.continuous hlow hhigh hclock hleft hright houter hm hmid
      u q hs ht hqn hhit
    have hqeq : twoLiftCompressionMap c d ε β θ ell q=c.toPartialEquiv ((u:ℂ),-(β:ℂ)) := by
      simpa only [hszero,htzero,radialNormalDisk_zero] using hhit
    exact ⟨hunique q hqn hqeq,hszero,htzero⟩
  · rintro ⟨rfl,rfl,rfl⟩
    simpa only [radialNormalDisk_zero] using hp.2

theorem twoLiftNormalTransverse_exact_consumer : twoLiftNormalTransverseTarget :=
  twoLiftNormalTransverseExactRaw twoLiftNormalTransverseTarget_holds
end Poincare4D.ActualPhaseLiftCompression
#print axioms Poincare4D.ActualPhaseLiftCompression.twoLiftNormalTransverseTarget_holds
