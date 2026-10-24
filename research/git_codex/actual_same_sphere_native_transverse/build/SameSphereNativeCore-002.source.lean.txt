import SameSphereNativeTarget
import TwoLiftCentralHit
import TwoLiftOpposingNativeCore

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualSameSphereNativeTransverse
open ActualSameSphereFiniteEnumeration ActualOriginalC3TransverseAssembly ActualThirdCoreTrack
open ActualSamePreparedCapTwoLift ActualCapFiniteEnumeration
open Set Metric Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour ICoord RelativeReplacement)
open ActualIncomingJointCollar ActualCompressionCapPairing ActualCompressionWholeImage
open ActualPhaseLiftCompression ActualIncomingNativeCutNextSpec
open ActualImmersionSelfPairs ActualFiniteTripleExclusion ActualIncomingImmersedCap
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageMeridian ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualTruncatedThirdCoreIncidence (truncC3Map betaPt)
open ActualOriginalCollaredFiniteCap

/-- The SAME retained point is identified from the original noncap ledger
and the actual central sphere formula. Original C3 tangent data then transport
to this SAME sphere; the actual ordered determinant gives a unit coefficient. -/
theorem sameSphereNativeTransverseTarget_holds : sameSphereNativeTransverseTarget := by
  intro T hT w
  let v := (T.children 1 w).1
  let j := (T.children 1 w).2
  letI := lChartedSpace (ieFamily T v)
  letI := lIsManifold (ieFamily T v)
  let β := betaPt (T.sign 1 v j)
  let u := (ActualThirdCoreTrack.crossingAngles (T.sign 1 v j)).1
  let y0 : ActualTruncatedThirdCoreIncidence.TruncatedC3Source T w ActualTruncatedThirdCoreIncidence.t₁ :=
    Sum.inr ⟨(⟨1/8,by norm_num,by norm_num⟩,
      ActualThirdCoreTrack.crossingSource (T.kinkCount 2 w) (T.sign 1 v j)),
      (ActualTruncatedThirdCoreIncidence.t₁_gt).le⟩
  dsimp only
  intro δ ρ hδ hδπ hρ κ _ e K he hK hcover
  obtain ⟨d0,d,ε,hε,hεR,hd0,hr0,hd,hr,hi,hcol,hrel,ht,hn,hpairs,hinvolution,himages,
    hcollarinj,hunit,havoid,a,ha,haε,ha1,preparedCap,hpc,hpcr,hpci,hpct,hpcn,
    hpcpairs,hpcinvolution,hpcimages,hrelpc,hrel0pc,heqpc,hpcmark,hpcinj,hpcunit,hpcavoid,
    hannulus,hfinite,εL,aL,bL,θ,ell,hledger,p0,hp0,hp0hit,htrans,hunique,
    n,enum,henum,hlower,hrightEnum,hsame,hnot,hexact⟩ :=
    sameSphereFiniteEnumerationTarget_holds T hT w δ ρ hδ hδπ hρ κ e K he hK hcover
  rcases hledger.1 with ⟨_hεL,_hεLR,_hεLρ,_hεLa,_hpc,_hpcr,_hcolL,haL,habL,hbL,
    hθ,_hell,_hpos,hlow,hhigh,hclock,hleft,hright,_houter,_hinner,_hm,
    hs,hsi,_hlo,_hup,hmid⟩
  let negative := T.sign 1 v j
  let c := ieMarkedChart T v hT j
  let S := twoLiftCompressionMap c preparedCap εL β θ ell
  obtain ⟨χ,hsrc,hcross,hform,hcomp⟩ := ActualC3LocalSourceChart.c3LocalSourceChartTarget_holds T hT w
  have hg : chartedC3 T w χ =ᶠ[𝓝 nativeCrossing] nativeTrack c negative :=
    original_chart_germ T hT w χ hsrc hcomp
  obtain ⟨hnd,hnt,-⟩ := thirdCoreNativeTarget_holds T hT w
  have hmd : MDifferentiableAt 𝓘(ℝ,E2) JFour (chartedC3 T w χ) nativeCrossing :=
    hnd.congr_of_eventuallyEq hg
  have hb : β=-(crossingAngles negative).2 := by
    apply Circle.ext
    have hh := congrArg (fun z : ℂ => -z)
      (ActualTruncatedThirdCoreIncidence.neg_betaPt negative)
    simpa only [β,negative,Circle.coe_neg,neg_neg] using hh
  have htorus0 : NativeSheetTransverse 𝓘(ℝ,ℝ × ℝ) 𝓘(ℝ,E2)
      (originalTorusPatch c u (-(crossingAngles negative).2)) (chartedC3 T w χ) 0 nativeCrossing :=
    native_transverse_congr_germ 𝓘(ℝ,ℝ × ℝ)
      (originalTorusPatch c u (-(crossingAngles negative).2))
      (nativeTrack c negative) (chartedC3 T w χ) 0 nativeCrossing hg hnt
  have htorus : NativeSheetTransverse 𝓘(ℝ,ℝ × ℝ) 𝓘(ℝ,E2)
      (originalTorusPatch c u β) (chartedC3 T w χ) 0 nativeCrossing := by
    simpa only [hb] using htorus0
  have hmeet : truncC3Map T w y0=chartedC3 T w χ nativeCrossing := by
    dsimp [chartedC3,nativeCrossing]
    rw [ContinuousLinearEquiv.apply_symm_apply,hcross]
  have hinc : OriginalSingleTorusIncidence c u β (truncC3Map T w) y0 :=
    ActualTruncatedThirdCoreIncidence.truncC3Map_single_torus_incidence T hT w
  have hR : 0<TorusNeighborhood.collarWidth/2 := by norm_num [TorusNeighborhood.collarWidth]
  obtain ⟨_hmono,hbounds⟩ := clock_monotone_of_actual_data
    (by linarith [Real.pi_pos]) (haL.trans habL) hθ.continuous hlow hhigh hclock
  obtain ⟨p,hp,_hu⟩ := unique_central_opposite_hit c preparedCap hR
    (incoming_marked_chart_annulus T hT v j) hδ hδπ haL habL hbL β θ ell
    hθ hclock hleft hright hbounds hmid u
  have hpn : p∉lowerCore εL ∪ upperCore εL := by
    intro hc
    have hh := abs_lt.mp hp.1
    rcases hc with hc|hc <;> have hheight := hc.1 <;> linarith
  have hpy : S p=truncC3Map T w y0 := hp.2.trans hinc.1.symm
  have hpp0 : p=p0 := ((hunique p y0).mp ⟨hpy,hpn⟩).1
  have hp0central : |CompressionSphere.sh p0|<aL := hpp0 ▸ hp.1
  have hp0marked : S p0=c.toPartialEquiv ((u:ℂ),-(β:ℂ)) := hpp0 ▸ hp.2
  have hactual : NativeSheetTransverse 𝓘(ℝ,E2) 𝓘(ℝ,E2) S
      (chartedC3 T w χ) p0 nativeCrossing :=
    native_opposing_transverse_from_central 𝓘(ℝ,E2) c S (chartedC3 T w χ) nativeCrossing
      hR (incoming_marked_chart_annulus T hT v j) u β θ hmid p0 hp0central
      (hs.mdifferentiableAt (by simp)) (hsi p0) hp0marked htorus
  obtain ⟨hdet,hcoeff⟩ := native_transverse_unit S (chartedC3 T w χ) p0 nativeCrossing hactual
  exact ⟨d0,d,ε,hε,hεR,hd0,hr0,hd,hr,hi,hcol,hrel,ht,hn,hpairs,hinvolution,himages,
    hcollarinj,hunit,havoid,a,ha,haε,ha1,preparedCap,hpc,hpcr,hpci,hpct,hpcn,
    hpcpairs,hpcinvolution,hpcimages,hrelpc,hrel0pc,heqpc,hpcmark,hpcinj,hpcunit,hpcavoid,
    hannulus,hfinite,εL,aL,bL,θ,ell,hledger,p0,hp0,hp0hit,htrans,hunique,
    n,enum,henum,hlower,hrightEnum,hsame,hnot,hexact,
    χ,hsrc,hcross,hform,hcomp,hg,hmd,hmeet,hactual,hdet,hcoeff⟩

end Poincare4D.ActualSameSphereNativeTransverse
#print axioms Poincare4D.ActualSameSphereNativeTransverse.sameSphereNativeTransverseTarget_holds
