import SamePreparedTwoLiftTarget
import FixedCapOpposingCore

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualSamePreparedCapTwoLift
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

/-- The original-data finite-hit prepared cap is passed as the FIXED filling
of the actual sphere. All cap properties survive in the same witness tuple. -/
theorem samePreparedCapTwoLiftTarget_holds : samePreparedCapTwoLiftTarget := by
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
    hannulus,hfinite⟩ := originalCollaredFiniteCapTarget_holds T hT w κ e K he hK hcover
  have haR : a/2<TorusNeighborhood.collarWidth/2 := (by linarith : a/2<ε).trans hεR
  have hledger := fixedCapOpposingLedgerTarget_holds T hT v j u β preparedCap (a/2)
    (half_pos ha) haR hpc hpcr hpcmark δ ρ hδ hδπ hρ _ (truncC3Map T w) y0
    (ActualTruncatedThirdCoreIncidence.continuous_truncC3Map T w)
    (ActualTruncatedThirdCoreIncidence.truncC3Map_single_torus_incidence T hT w)
  exact ⟨d0,d,ε,hε,hεR,hd0,hr0,hd,hr,hi,hcol,hrel,ht,hn,hpairs,hinvolution,himages,
    hcollarinj,hunit,havoid,a,ha,haε,ha1,preparedCap,hpc,hpcr,hpci,hpct,hpcn,
    hpcpairs,hpcinvolution,hpcimages,hrelpc,hrel0pc,heqpc,hpcmark,hpcinj,hpcunit,hpcavoid,
    hannulus,hfinite,hledger⟩

end Poincare4D.ActualSamePreparedCapTwoLift
#print axioms Poincare4D.ActualSamePreparedCapTwoLift.samePreparedCapTwoLiftTarget_holds
