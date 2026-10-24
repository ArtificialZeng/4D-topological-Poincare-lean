import FixedCapTwoLiftCore
import TwoLiftOpposingAvoidance
import TwoLiftNativeRadialCore
import TwoLiftCentralHit
import TwoLiftCapSigns

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
namespace Poincare4D.ActualSamePreparedCapTwoLift
open Set Metric Function Topology
open scoped Manifold ContDiff
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualIncomingJointCollar ActualCompressionCapPairing ActualCompressionWholeImage
open ActualIncomingNativeCutNextSpec ActualPhaseLiftCompression
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageMeridian ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming

/-- Construct the original opposing ledger from a fixed actual cap.
The opposing avoidance radius is chosen first, and the new fixed-cap sphere
producer uses that same input d. No old fresh-cap producer is called. -/
theorem fixedCapOpposingLedgerTarget_holds : fixedCapOpposingLedgerTarget := by
  intro T hT v
  letI := lChartedSpace (ieFamily T v)
  letI := lIsManifold (ieFamily T v)
  intro j u β d ε₀ hε₀ hε₀R hd hrank hcol₀ δ ρ hδ0 hδ hρ Y _ _ f y0 hf hi
  let c:=ieMarkedChart T v hT j
  have hR : 0<TorusNeighborhood.collarWidth/2 := by norm_num [TorusNeighborhood.collarWidth]
  have hunit : ∀ z : ℂ × ℂ, ‖z.1‖=1 → ‖z.2‖=1 → z∈c.source := by
    intro z h1 h2
    apply incoming_marked_chart_annulus T hT v j
    constructor <;> simpa only [h1,h2,sub_self,abs_zero] using hR
  obtain ⟨r,hr,havoid⟩:=exists_transition_annulus_avoiding_opposing c u β f y0 hf hunit hi
  obtain ⟨ε,a,b,θ,ell,hε,hεR,hεmin,hεε₀,_hd,_hdrank,hcol,ha,hab,hbh,hθ,hell,
    hpos,hlow,hhigh,hclock,hleft,hright,houter,hinner,hm,hs,hsi,hlo,hup,hmid⟩:=
    fixedCapTwoLiftTarget_holds T hT v j β d ε₀ hε₀ hε₀R hd hrank hcol₀ δ (min ρ r) hδ0
      (by linarith [Real.pi_pos]) (lt_min hρ hr)
  have hερ : ε<ρ:=hεmin.trans_le (min_le_left _ _)
  have hεr : ε<r:=hεmin.trans_le (min_le_right _ _)
  have hfull : FixedSphereData T hT v j β d ε₀ δ ρ ε a b θ ell :=
    ⟨hε,hεR,hερ,hεε₀,hd,hrank,hcol,ha,hab,hbh,hθ,hell,hpos,hlow,hhigh,
      hclock,hleft,hright,houter,hinner,hm,hs,hsi,hlo,hup,hmid⟩
  let S:=twoLiftCompressionMap c d ε β θ ell
  have hε2 : ε≤2 := by norm_num [TorusNeighborhood.collarWidth] at hεR;linarith
  obtain ⟨hln,hun⟩:=cores_nonempty hε2
  have hpair : ∀ q,q∈lowerCore ε → SignedPair S q := by
    intro q hq
    exact signed_pair_from_cap_markings T hT v j β δ ε b d S (-δ)
      hε hεR hd hcol hbh hlo hup q hq.1 hq.2
  obtain ⟨_hmono,hbounds⟩:=clock_monotone_of_actual_data
    (by linarith [Real.pi_pos]) (ha.trans hab) hθ.continuous hlow hhigh hclock
  obtain ⟨p,hp,hu⟩:=unique_central_opposite_hit c d hR
    (incoming_marked_chart_annulus T hT v j) hδ0 hδ ha hab hbh β θ ell hθ hclock hleft hright hbounds hmid u
  have hpn : p∉lowerCore ε ∪ upperCore ε := by
    intro hc
    have hh:=abs_lt.mp hp.1
    rcases hc with hc|hc <;> have hheight:=hc.1 <;> linarith
  have hpy : S p=f y0:=hp.2.trans hi.1.symm
  have htrans : NativeNormalTransverse S (originalRadialDisk c u β) p :=
    native_transverse_from_central c S hR (incoming_marked_chart_annulus T hT v j)
      u β θ hmid p hp.1 (hs.mdifferentiableAt (by simp)) (hsi p) hp.2
  refine ⟨ε,a,b,θ,ell,hfull,hε,hεR,hερ,ha,hab,hbh,hd,hs,hsi,hln,hun,hpair,p,hpn,hpy,htrans,?_⟩
  intro q y
  constructor
  · rintro ⟨hmap,hqn⟩
    have hqmid : |CompressionSphere.sh q|<a := by
      by_contra hn
      obtain ⟨z,hz,he,hpos⟩:=actual_noncentral_positive_coordinates c d hε hεr hδ0 hδ
        ha hab hbh β θ ell hθ.continuous hlow hhigh hclock hleft hright houter hm q hqn (le_of_not_gt hn)
      exact havoid z hz hpos y (he.symm.trans hmap)
    have hcyl := hmid q hqmid.le
    have hnorm : ‖(β:ℂ)*phase (θ (CompressionSphere.sh q))‖=1 := by
      simp only [norm_mul,Circle.norm_coe,phase_norm,mul_one]
    obtain ⟨hz,hy⟩:=hi.2 ((CompressionSphere.cylDir q:ℂ),(β:ℂ)*phase (θ (CompressionSphere.sh q)))
      (Circle.norm_coe _) hnorm y (hcyl.symm.trans hmap)
    have hqhit : S q=c.toPartialEquiv ((u:ℂ),-(β:ℂ)) := by
      rw [←hz]
      exact hcyl
    exact ⟨hu q ⟨hqmid,hqhit⟩,hy⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨hpy,hpn⟩

end Poincare4D.ActualSamePreparedCapTwoLift
#print axioms Poincare4D.ActualSamePreparedCapTwoLift.fixedCapOpposingLedgerTarget_holds
