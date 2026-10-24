import IncomingGenericCapTarget

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualIncomingGenericCap
open Set Metric Function Filter Topology TopologicalSpace unitInterval
open scoped Manifold ContDiff Classical
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ManifoldRelativeImmersion
open ActualImmersionSelfPairs ActualFiniteTripleExclusion ActualIncomingImmersedCap
open ActualFiniteSelfTransversality

/-- Two actual relative perturbations of one incoming cap. The collar is fixed
throughout; no general-position property is assumed of the initial filling. -/
theorem actualIncomingGenericCapTarget_holds : actualIncomingGenericCapTarget := by
  intro T hT v
  letI := lChartedSpace (ieFamily T v)
  letI := lIsManifold (ieFamily T v)
  intro j β
  obtain ⟨d0,hd0,hr0,ε0,hε0,hε0R,hcol0,hunit0,κ,hκ,hκε,
    _hcompact,hcollarinj,_hcollarrank,_himage,_hmark,_H,_hH⟩ :=
    actualIncomingImmersedCapTarget_holds T hT v j β
  let ε : ℝ := κ/2
  have hε : 0<ε := half_pos hκ
  have hεκ : ε<κ := half_lt_self hκ
  have hεε0 : ε<ε0 := hεκ.trans hκε
  have hεR : ε<TorusNeighborhood.collarWidth/2 := hεε0.trans hε0R
  let S : Set ℂ := closedBall 0 1
  let U : Set ℂ := ball 0 (1-ε)
  have hprotected : InjOn d0 (S\U) := by
    apply hcollarinj.mono
    intro z hz
    have hhi := mem_closedBall_zero_iff.mp hz.1
    have hlo : 1-ε≤‖z‖ := not_lt.mp (fun h=>hz.2 (mem_ball_zero_iff.mpr h))
    change |‖z‖-1|≤κ
    rw [abs_of_nonpos (by linarith)]
    linarith
  obtain ⟨d1,hd1,hr1,_hi1,h01,ht1,_hp1,_hv1,_hm1⟩ :=
    finiteSelfTransversalityTarget_holds (ieSet T v) d0 hd0 S U
      (isCompact_closedBall _ _) isOpen_ball hr0
      (fun z _=>lIsInteriorPoint (ieFamily T v) (d0 z)) hprotected
  have heq01 (z : ℂ) (hz : z∉U) : d1 z=d0 z :=
    (h01.2.choose_spec.2.2.1 z (fun hh=>hz (h01.2.choose_spec.2.1 hh))).self_of_nhds
  have hprotected1 : InjOn d1 (S\U) := by
    intro x hx y hy he
    apply hprotected hx hy
    simpa only [heq01 x hx.2,heq01 y hy.2] using he
  obtain ⟨d,hd,hr,_hi,ht,h12,hn,hpairs,hinvolution,himages⟩ :=
    finiteTripleExclusionTarget_holds (ieSet T v) d1 hd1 S U
      (isCompact_closedBall _ _) isOpen_ball hr1
      (fun z _=>lIsInteriorPoint (ieFamily T v) (d1 z)) ht1 hprotected1
  have hrel : RelativeReplacement d0 d U := by
    simpa only [union_self] using relativeReplacement_trans hd0.continuous h01 h12
  have heq (z : ℂ) (hz : z∉U) : d z=d0 z :=
    (hrel.2.choose_spec.2.2.1 z (fun hh=>hz (hrel.2.choose_spec.2.1 hh))).self_of_nhds
  have hcol (z : ℂ) (hz : |‖z‖-1|<ε) :
      d0 z=(ieMarkedChart T v hT j).toPartialEquiv (z,(β:ℂ)) ∧
      d z=(ieMarkedChart T v hT j).toPartialEquiv (z,(β:ℂ)) := by
    have hout : z∉U := by
      intro hu
      have hu' := mem_ball_zero_iff.mp hu
      have hh := (abs_lt.mp hz).1
      linarith
    exact ⟨hcol0 z (hz.trans hεε0),(heq z hout).trans (hcol0 z (hz.trans hεε0))⟩
  refine ⟨d0,d,ε,hε,hεR,hd0,hr0,hd,hr,
    fun z=>lIsInteriorPoint (ieFamily T v) (d z),hcol,hrel,ht,hn,hpairs,hinvolution,himages,?_,?_⟩
  · intro x hx y hy he
    have hx' : |‖x‖-1|<ε := hx.trans_lt (half_lt_self hε)
    have hy' : |‖y‖-1|<ε := hy.trans_lt (half_lt_self hε)
    apply hcollarinj (hx'.le.trans hεκ.le) (hy'.le.trans hεκ.le)
    exact (hcol x hx').1.trans ((hcol x hx').2.symm.trans
      (he.trans ((hcol y hy').2.trans (hcol y hy').1.symm)))
  · intro z
    have hz : |‖(z:ℂ)‖-1|<ε := by simpa only [Circle.norm_coe,sub_self,abs_zero] using hε
    rw [(hcol (z:ℂ) hz).2]
    rw [← (hcol (z:ℂ) hz).1]
    exact hunit0 z

end Poincare4D.ActualIncomingGenericCap
#print axioms Poincare4D.ActualIncomingGenericCap.actualIncomingGenericCapTarget_holds
