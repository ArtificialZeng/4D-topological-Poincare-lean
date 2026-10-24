import OriginalCollaredCapTarget

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalCollaredFiniteCap
open Set Metric Function Filter Topology TopologicalSpace unitInterval
open scoped Manifold ContDiff Classical
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ManifoldRelativeImmersion
open ActualImmersionSelfPairs ActualFiniteTripleExclusion ActualIncomingImmersedCap
open ActualTruncatedThirdCoreIncidence (truncC3Map betaPt)
open ActualIncomingGenericCap ActualCollaredFiniteHits

/-- Consume the ORIGINAL tree-data cap and its original-C3 collar avoidance,
then prepare that SAME cap against the actual finite image cover. The final
attaching circle remains pointwise marked, not merely setwise equivalent. -/
theorem originalCollaredFiniteCapTarget_holds : originalCollaredFiniteCapTarget := by
  intro T hT w
  let v := (T.children 1 w).1
  let j := (T.children 1 w).2
  letI := lChartedSpace (ieFamily T v)
  letI := lIsManifold (ieFamily T v)
  let β := betaPt (T.sign 1 v j)
  dsimp only
  intro κ _ e K he hK hcover
  obtain ⟨d0,d,ε,hε,hεR,hd0,hr0,hd,hr,hi,hcol,hrel,ht,hn,hpairs,
    hinvolution,himages,hcollarinj,hunit,havoid⟩ :=
    originalC3GenericCapAvoidanceTarget_holds T hT w
  obtain ⟨a,ha,haε,ha1,preparedCap,hpc,hpcr,hpciS,hpct,hpcn,hrelpc,
    heqpc,hannulus,hfinite⟩ := collaredFiniteHitsTarget_holds
      (ieSet T v) _ (truncC3Map T w)
      (ActualTruncatedThirdCoreIncidence.continuous_truncC3Map T w)
      κ e K he hK hcover d hd hr (fun z _=>hi z) ht hn ε hε havoid
  have hpci (z : ℂ) : JFour.IsInteriorPoint (preparedCap z) :=
    lIsInteriorPoint (ieFamily T v) (preparedCap z)
  obtain ⟨_hlocal,hpcpairs,hpcinvolution,hpcimages⟩ :=
    finiteTransverseSelfPairsTarget_holds (ieSet T v) preparedCap hpc
      (closedBall (0:ℂ) 1) (isCompact_closedBall _ _) hpcr hpciS hpct
  have hhalf : a/2<ε := by linarith
  have hrel0pc : RelativeReplacement d0 preparedCap (ball (0:ℂ) (1-a/2)) := by
    apply relativeReplacement_mono (relativeReplacement_trans hd0.continuous hrel hrelpc)
    exact union_subset (ball_subset_ball (by linarith)) (Subset.refl _)
  have hpcmark (z : ℂ) (hz : |‖z‖-1|<a/2) :
      preparedCap z=(ieMarkedChart T v hT j).toPartialEquiv (z,(β:ℂ)) :=
    (heqpc z hz).trans ((hcol z (hz.trans hhalf)).2)
  have hpcinj : InjOn preparedCap (compactSourceCollar (a/4)) := by
    intro x hx y hy heq
    have hx' : |‖x‖-1|<a/2 := hx.trans_lt (by linarith)
    have hy' : |‖y‖-1|<a/2 := hy.trans_lt (by linarith)
    have hxd : x∈compactSourceCollar (ε/2) := by
      change |‖x‖-1|≤ε/2
      exact hx.trans (by linarith)
    have hyd : y∈compactSourceCollar (ε/2) := by
      change |‖y‖-1|≤ε/2
      exact hy.trans (by linarith)
    exact hcollarinj hxd hyd ((heqpc x hx').symm.trans (heq.trans (heqpc y hy')))
  have hpcunit (z : Circle) : fVal T v (preparedCap (z:ℂ))=
      TorusNeighborhood.innerTorPoint T v j (z,β) := by
    rw [heqpc (z:ℂ) (by simpa only [Circle.norm_coe,sub_self,abs_zero] using half_pos ha)]
    exact hunit z
  have hpcavoid (z : ℂ) (hz : |‖z‖-1|<a/2) : ∀ y, preparedCap z≠truncC3Map T w y := by
    rw [heqpc z hz]
    exact havoid z (hz.trans hhalf)
  exact ⟨d0,d,ε,hε,hεR,hd0,hr0,hd,hr,hi,hcol,hrel,ht,hn,hpairs,hinvolution,himages,
    hcollarinj,hunit,havoid,a,ha,haε,ha1,preparedCap,hpc,hpcr,hpci,hpct,hpcn,
    hpcpairs,hpcinvolution,hpcimages,hrelpc,hrel0pc,heqpc,hpcmark,hpcinj,hpcunit,hpcavoid,
    hannulus,hfinite⟩

end Poincare4D.ActualOriginalCollaredFiniteCap
#print axioms Poincare4D.ActualOriginalCollaredFiniteCap.originalCollaredFiniteCapTarget_holds
