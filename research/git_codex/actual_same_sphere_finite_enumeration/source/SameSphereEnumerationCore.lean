import SameSphereEnumerationTarget
import TwoLiftResidualIncidence

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualSameSphereFiniteEnumeration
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

/-- Exact enumeration on the SAME sphere produced from the SAME prepared cap.
The whole-disk finite source hit set is restricted, not assumed anew. -/
theorem sameSphereFiniteEnumerationTarget_holds : sameSphereFiniteEnumerationTarget := by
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
    hannulus,hfinite,εL,aL,bL,θ,ell,hledger⟩ :=
    samePreparedCapTwoLiftTarget_holds T hT w δ ρ hδ hδπ hρ κ e K he hK hcover
  rcases hledger with ⟨hfull,hεL,hεLR,hεLρ,haL,habL,hbL,_hd,_hs,_hsi,_hln,_hun,
    hpair,p0,hp0,hp0hit,htrans,hunique⟩
  have hledger : FixedOpposingLedgerData T hT v j u β preparedCap (a/2) δ ρ
      εL aL bL θ ell _ (truncC3Map T w) y0 :=
    ⟨hfull,hεL,hεLR,hεLρ,haL,habL,hbL,_hd,_hs,_hsi,_hln,_hun,
      hpair,p0,hp0,hp0hit,htrans,hunique⟩
  rcases hfull with ⟨_hεL,_hεLR,_hεLρ,_hεLa,_hpc,_hpcr,hcolL,_haL,_habL,_hbL,
    _hθ,_hell,_hpos,_hlow,_hhigh,_hclock,_hleft,_hright,_houter,_hinner,_hm,
    _hsfull,_hsifull,hlo,_hup,_hmid⟩
  let S := twoLiftCompressionMap (ieMarkedChart T v hT j) preparedCap εL β θ ell
  have hsmall : εL<1/4 := by
    norm_num [TorusNeighborhood.collarWidth] at hεLR
    linarith
  have hfixed : ∀ q ∈ lowerCore εL, S q=preparedCap (CompressionSphere.capCoord q) := by
    intro q hq
    have hheight : CompressionSphere.sh q ≤ -1/2 := hq.1
    have hnorm : ‖CompressionSphere.capCoord q‖ ≤ 1-εL/2 := hq.2
    have hfar : εL/2 ≤ |‖CompressionSphere.capCoord q‖-1| := by
      rw [abs_of_nonpos (by linarith)]
      linarith
    exact (hlo q (by linarith)).trans
      (jointCap_fixed (ieMarkedChart T v hT j) hεL β preparedCap hcolL hfar)
  have hfiniteL : {z:ℂ | ‖z‖ ≤ 1-εL/2 ∧ preparedCap z∈range (truncC3Map T w)}.Finite := by
    apply hfinite.subset
    intro z hz
    refine ⟨?_,hz.2⟩
    rw [mem_closedBall,dist_zero_right]
    linarith [hz.1]
  have hreflect : ∀ q,q∈lowerCore εL ∪ upperCore εL → S (capReflect q)=S q :=
    fun _ hq => signed_caps_reflect S hpair hq
  have hnoncap : ∀ q,q∉lowerCore εL ∪ upperCore εL →
      (S q∈range (truncC3Map T w) ↔ q=p0) := by
    intro q hq
    constructor
    · rintro ⟨y,hy⟩
      exact ((hunique q y).mp ⟨hy.symm,hq⟩).1
    · rintro rfl
      exact ⟨y0,hp0hit.symm⟩
  obtain ⟨n,enum,henum,hlower,hright,hsame,hnot,hexact⟩ :=
    capDiskEnumerationTarget_holds _ _ S (truncC3Map T w) preparedCap εL p0
      hεL hsmall hp0 hreflect hnoncap hfixed hfiniteL
  exact ⟨d0,d,ε,hε,hεR,hd0,hr0,hd,hr,hi,hcol,hrel,ht,hn,hpairs,hinvolution,himages,
    hcollarinj,hunit,havoid,a,ha,haε,ha1,preparedCap,hpc,hpcr,hpci,hpct,hpcn,
    hpcpairs,hpcinvolution,hpcimages,hrelpc,hrel0pc,heqpc,hpcmark,hpcinj,hpcunit,hpcavoid,
    hannulus,hfinite,εL,aL,bL,θ,ell,hledger,p0,hp0,hp0hit,htrans,hunique,
    n,enum,henum,hlower,hright,hsame,hnot,hexact⟩

end Poincare4D.ActualSameSphereFiniteEnumeration
#print axioms Poincare4D.ActualSameSphereFiniteEnumeration.sameSphereFiniteEnumerationTarget_holds
