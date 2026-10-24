import OriginalGenericCapAvoidanceTarget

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
open ActualTruncatedThirdCoreIncidence (truncC3Map betaPt)
open ActualPhaseLiftCompression ActualIncomingNativeCutNextSpec

/-- Choose actual collar avoidance from the original unique torus incidence,
then shrink the already protected cap collar, keeping SAME d0 and d. -/
theorem originalC3GenericCapAvoidanceTarget_holds : originalC3GenericCapAvoidanceTarget := by
  intro T hT w
  let v := (T.children 1 w).1
  let j := (T.children 1 w).2
  letI := lChartedSpace (ieFamily T v)
  letI := lIsManifold (ieFamily T v)
  let β := betaPt (T.sign 1 v j)
  let c := ieMarkedChart T v hT j
  dsimp only
  obtain ⟨d0,d,ε0,hε0,hε0R,hd0,hr0,hd,hr,hi,hcol,hrel,ht,hn,hp,hv,hm,hcollarinj,hunit⟩ :=
    actualIncomingGenericCapTarget_holds T hT v j β
  have hR : 0<TorusNeighborhood.collarWidth/2 := by norm_num [TorusNeighborhood.collarWidth]
  have hs : ∀ z : ℂ × ℂ, ‖z.1‖=1 → ‖z.2‖=1 → z∈c.source := by
    intro z h1 h2
    apply incoming_marked_chart_annulus T hT v j
    constructor <;> simpa only [h1,h2,sub_self,abs_zero] using hR
  obtain ⟨r,hradius,havoid⟩ := exists_transition_annulus_avoiding_opposing c _ β
    (truncC3Map T w) _ (ActualTruncatedThirdCoreIncidence.continuous_truncC3Map T w) hs
    (ActualTruncatedThirdCoreIncidence.truncC3Map_single_torus_incidence T hT w)
  let ε : ℝ := min (ε0/2) (r/2)
  have hε : 0<ε := lt_min (half_pos hε0) (half_pos hradius)
  have hεε0 : ε<ε0 := (min_le_left _ _).trans_lt (half_lt_self hε0)
  have hεr : ε<r := (min_le_right _ _).trans_lt (half_lt_self hradius)
  refine ⟨d0,d,ε,hε,hεε0.trans hε0R,hd0,hr0,hd,hr,hi,
    fun z hz=>hcol z (hz.trans hεε0),?_,ht,hn,hp,hv,hm,?_,hunit,?_⟩
  · exact relativeReplacement_mono hrel (ball_subset_ball (by linarith))
  · apply hcollarinj.mono
    intro z hz
    change |‖z‖-1|≤ε0/2
    exact hz.trans (by linarith)
  · intro z hz y
    rw [(hcol z (hz.trans hεε0)).2]
    apply havoid (z,(β:ℂ))
    · exact ⟨hz.trans hεr,by simpa only [Circle.norm_coe,sub_self,abs_zero] using hradius⟩
    · simp [relativePhaseRe]

end Poincare4D.ActualIncomingGenericCap
#print axioms Poincare4D.ActualIncomingGenericCap.originalC3GenericCapAvoidanceTarget_holds
