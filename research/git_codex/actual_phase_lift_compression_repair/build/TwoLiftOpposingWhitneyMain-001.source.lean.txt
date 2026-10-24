import TwoLiftOpposingWhitneyTarget
import TwoLiftWhitneyLoopCore
import TwoLiftOpposingAvoidance
import TwoLiftOpposingNativeCore
import TwoLiftNativeRadialCore
import TwoLiftCentralHit
import TwoLiftCapSigns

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

/-- The collar is chosen AFTER the actual opposing map, then ONE sphere is
constructed. No existential witnesses from different producer calls are identified.
This reuses the exact existing transverse/incidence assembly and adds the
proved actual_cap_pair_paths_null on its retained profiles; all substantive
geometric helper proofs are imported unchanged. -/
theorem twoLiftOpposingWhitneyTarget_holds : twoLiftOpposingWhitneyTarget := by
  intro T hT v
  letI := lChartedSpace (ieFamily T v)
  letI := lIsManifold (ieFamily T v)
  intro j u β δ ρ hδ0 hδ hρ HY Y _ _ _ JY _ f y0 hf _hfm hi hTorus
  let c:=ieMarkedChart T v hT j
  have hR : 0<TorusNeighborhood.collarWidth/2 := by norm_num [TorusNeighborhood.collarWidth]
  have hunit : ∀ z : ℂ × ℂ, ‖z.1‖=1 → ‖z.2‖=1 → z∈c.source := by
    intro z h1 h2
    apply incoming_marked_chart_annulus T hT v j
    constructor <;> simpa only [h1,h2,sub_self,abs_zero] using hR
  obtain ⟨r,hr,havoid⟩:=exists_transition_annulus_avoiding_opposing c u β f y0 hf hunit hi
  obtain ⟨d,ε,a,b,θ,ell,hε,hεR,hεmin,hd,_hdrank,hcol,ha,hab,hbh,hθ,hell,
    _hpos,hlow,hhigh,hclock,hleft,hright,houter,hinner,hm,hs,hsi,hlo,hup,hmid⟩:=
    actualTwoLiftCompressionTarget_holds T hT v j β δ (min ρ r) hδ0
      (by linarith [Real.pi_pos]) (lt_min hρ hr)
  have hερ : ε<ρ:=hεmin.trans_le (min_le_left _ _)
  have hεr : ε<r:=hεmin.trans_le (min_le_right _ _)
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
  have hactual : NativeSheetTransverse 𝓘(ℝ,E2) JY S f p y0 :=
    native_opposing_transverse_from_central JY c S f y0 hR (incoming_marked_chart_annulus T hT v j)
      u β θ hmid p hp.1 (hs.mdifferentiableAt (by simp)) (hsi p) hp.2 hTorus
  have hsmall:ε<1/4:=by norm_num [TorusNeighborhood.collarWidth] at hεR;linarith
  have hJ:=jointCap_smooth c hR hε hεR hsmall
    (incoming_marked_chart_annulus T hT v j) β d hcol hd
  have hnull:=actual_cap_pair_paths_null T hT v j d ε a b δ β θ ell
    hε ha hab hbh hθ.continuous hell.continuous hlow hhigh houter hinner hm hcol hJ.continuous hs.continuous
  refine ⟨d,ε,a,b,θ,ell,hε,hεR,hερ,ha,hab,hbh,hd,hs,hsi,hln,hun,hpair,
    ⟨hs.continuous,hnull⟩,p,hpn,hpy,htrans,hactual,?_⟩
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

theorem twoLiftOpposingWhitney_exact_consumer : twoLiftOpposingWhitneyTarget :=
  twoLiftOpposingWhitneyExactRaw twoLiftOpposingWhitneyTarget_holds
end Poincare4D.ActualPhaseLiftCompression
#print axioms Poincare4D.ActualPhaseLiftCompression.twoLiftOpposingWhitneyTarget_holds
