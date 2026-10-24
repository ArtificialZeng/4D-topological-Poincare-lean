import TwoLiftWindowGeometry
import TwoLiftImageMain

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

/-- No successful avoiding chart or replacement sphere is a premise. The
native two-lift producer supplies all profile, rank and marking hypotheses. -/
theorem twoLiftOppositeFiberTarget_holds : twoLiftOppositeFiberTarget := by
  intro T hT v
  letI := lChartedSpace (ieFamily T v)
  letI := lIsManifold (ieFamily T v)
  intro j β δ ρ hδ0 hδ hρ
  obtain ⟨d,ε,a,b,θ,ell,hε,hεR,hερ,hd,_hdrank,hcol,ha,hab,hbh,hθ,_hell,
    _hpos,hlow,hhigh,hclock,hleft,hright,houter,_hinner,hm,hs,hsi,hlo,hup,_hmid⟩:=
    actualTwoLiftCompressionTarget_holds T hT v j β δ ρ hδ0 (by linarith [Real.pi_pos]) hρ
  let c:=ieMarkedChart T v hT j
  let S:=twoLiftCompressionMap c d ε β θ ell
  have hε2 : ε≤2 := by norm_num [TorusNeighborhood.collarWidth] at hεR;linarith
  obtain ⟨hln,hun⟩:=cores_nonempty hε2
  have hpair : ∀ p,p∈lowerCore ε → SignedPair S p := by
    intro p hp
    exact signed_pair_from_cap_markings T hT v j β δ ε b d S (-δ)
      hε hεR hd hcol hbh hlo hup p hp.1 hp.2
  refine ⟨d,ε,a,b,θ,ell,hε,hεR,hερ,ha,hab,hbh,hd,hs,hsi,hln,hun,hpair,?_⟩
  intro p z hz hz2 he
  by_cases hcore : p∈lowerCore ε ∪ upperCore ε
  · exact Or.inl hcore
  right
  by_contra hp
  obtain ⟨z',hz',hmap,hopp⟩:=actual_noncentral_coordinates c d hε hεR hδ0 hδ ha hab hbh
    β θ ell hθ.continuous hlow hhigh hclock hleft hright houter hm p hcore (le_of_not_gt hp)
  have hzsrc : z'∈c.source:=incoming_marked_chart_annulus T hT v j hz'
  have heq:=c.toPartialEquiv.injOn hzsrc hz (hmap.symm.trans he)
  exact hopp ((congrArg Prod.snd heq).trans hz2)

theorem twoLiftWindow_exact_consumer : twoLiftOppositeFiberTarget :=
  twoLiftWindowExactRaw twoLiftOppositeFiberTarget_holds
end Poincare4D.ActualPhaseLiftCompression
#print axioms Poincare4D.ActualPhaseLiftCompression.twoLiftOppositeFiberTarget_holds
