import ImmersedOpposingCapAvoidance

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualImmersedOpposingCapPreparation
open Set Metric Function Filter Topology TopologicalSpace unitInterval
open scoped Manifold ContDiff Classical
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ManifoldRelativeImmersion
open ActualImmersionSelfPairs ActualFiniteTripleExclusion ActualIncomingImmersedCap
open ActualTruncatedThirdCoreIncidence (betaPt)
open ActualOriginalC3TransverseAssembly
open ActualIncomingGenericCap ActualCollaredFiniteHits

/-- Consume the ORIGINAL tree-data cap and its new-immersion collar avoidance,
then prepare that SAME cap against the internally constructed singleton image cover. The final
attaching circle remains pointwise marked, not merely setwise equivalent. -/
theorem immersedOpposingCapPreparationTarget_holds : immersedOpposingCapPreparationTarget := by
  intro T hT w
  let v := (T.children 1 w).1
  let j := (T.children 1 w).2
  letI := lChartedSpace (ieFamily T v)
  letI := lIsManifold (ieFamily T v)
  let β := betaPt (T.sign 1 v j)
  dsimp only
  intro g hg hgRank hgInt hgInc
  let f : OriginalExpandedDisk T w → ieSet T v := fun y => g (y:ℂ)
  have hf : Continuous f := hg.continuous.comp continuous_subtype_val
  have hcover : range f ⊆ ⋃ _ : Unit, g '' (OriginalExpandedDisk T w : Set ℂ) := by
    rintro _ ⟨y,rfl⟩
    exact mem_iUnion.mpr ⟨(),(y:ℂ),y.property,rfl⟩
  obtain ⟨d0,d,ε,hε,hεR,hd0,hr0,hd,hr,hi,hcol,hrel,ht,hn,hpairs,
    hinvolution,himages,hcollarinj,hunit,havoid⟩ :=
    immersedGenericCapAvoidanceTarget_holds T hT w g hg hgRank hgInt hgInc
  obtain ⟨a,ha,haε,ha1,preparedCap,hpc,hpcr,hpciS,hpct,hpcn,hrelpc,
    heqpc,hannulus,hfinite⟩ := collaredFiniteHitsTarget_holds
      (ieSet T v) (OriginalExpandedDisk T w) f hf
      Unit (fun _ => g) (fun _ => (OriginalExpandedDisk T w : Set ℂ))
      (fun _ => hg) (fun _ => isCompact_closedBall _ _) hcover d hd hr (fun z _=>hi z) ht hn ε hε havoid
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
  have hpcavoid (z : ℂ) (hz : |‖z‖-1|<a/2) : ∀ y, preparedCap z≠f y := by
    rw [heqpc z hz]
    exact havoid z (hz.trans hhalf)
  exact ⟨d0,d,ε,hε,hεR,hd0,hr0,hd,hr,hi,hcol,hrel,ht,hn,hpairs,hinvolution,himages,
    hcollarinj,hunit,havoid,a,ha,haε,ha1,preparedCap,hpc,hpcr,hpci,hpct,hpcn,
    hpcpairs,hpcinvolution,hpcimages,hrelpc,hrel0pc,heqpc,hpcmark,hpcinj,hpcunit,hpcavoid,
    hannulus,hfinite⟩

end Poincare4D.ActualImmersedOpposingCapPreparation
#print axioms Poincare4D.ActualImmersedOpposingCapPreparation.immersedOpposingCapPreparationTarget_holds
