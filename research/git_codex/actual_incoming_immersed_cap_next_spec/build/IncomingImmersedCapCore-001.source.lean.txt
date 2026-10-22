import IncomingImmersedCapTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualIncomingImmersedCap
open Set Metric Function Filter Topology TopologicalSpace unitInterval
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageMeridian ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualIncomingNativeCutNextSpec

/-- Both closed rims of the full source annulus are compact. -/
theorem isCompact_source_collar (κ : ℝ) : IsCompact (compactSourceCollar κ) := by
  have hc : IsClosed (compactSourceCollar κ) :=
    isClosed_le ((continuous_norm.sub continuous_const).abs) continuous_const
  refine (isCompact_closedBall (0:ℂ) (1+κ)).of_isClosed_subset hc ?_
  intro z hz
  rw [mem_closedBall_zero_iff]
  have hl : ‖z‖-1≤|‖z‖-1| := le_abs_self _
  change |‖z‖-1|≤κ at hz
  linarith

/-- Actual original incoming generator cap; all native and topological prerequisites
are discharged by the actual new atlas and original range-controlled nullity. -/
theorem actualIncomingImmersedCapTarget_holds : actualIncomingImmersedCapTarget := by
  intro T hT v
  letI := lChartedSpace (ieFamily T v)
  letI := lIsManifold (ieFamily T v)
  intro j β
  let c := ieMarkedChart T v hT j
  have hε : 0<TorusNeighborhood.collarWidth/2 := by norm_num [TorusNeighborhood.collarWidth]
  obtain ⟨hsrc,hnull⟩ := actualIncomingNativeCutNullity_holds T hT v j
  obtain ⟨d,hd,himm,ε',hε',hεε,hcol,H,hH1,_hH0,hHcol⟩ :=
    NativeImmersedCap.immersedCap_holds (ieSet T v) (⊤ : Opens (ieSet T v))
      (fun x _=>lIsInteriorPoint (ieFamily T v) x) c (TorusNeighborhood.collarWidth/2)
      hε hsrc (fun _ _=>Set.mem_univ _) β (hnull β)
  let κ := ε'/2
  have hκ : 0<κ := half_pos hε'
  have hκε : κ<ε' := half_lt_self hε'
  have hnear {z:ℂ} (hz:z∈compactSourceCollar κ) : |‖z‖-1|<ε' := hz.trans_lt hκε
  have hmem {z:ℂ} (hz:z∈compactSourceCollar κ) :
      (z,(β:ℂ))∈NativeImmersedCap.annulus (TorusNeighborhood.collarWidth/2) :=
    ⟨(hnear hz).trans hεε,by simp [Circle.norm_coe,hε]⟩
  have hcpt := isCompact_source_collar κ
  have hinj : InjOn d (compactSourceCollar κ) := by
    intro z hz w hw he
    have hh : c.toPartialEquiv (z,(β:ℂ))=c.toPartialEquiv (w,(β:ℂ)) :=
      (hcol z (hnear hz)).symm.trans (he.trans (hcol w (hnear hw)))
    exact congrArg Prod.fst (c.toPartialEquiv.injOn (hsrc (hmem hz)) (hsrc (hmem hw)) hh)
  have hrank : ∀ z∈compactSourceCollar κ,Injective (mfderiv IPlane JFour d z) := by
    intro z hz
    have hO : IsOpen {w:ℂ | |‖w‖-1|<ε'} :=
      isOpen_lt ((continuous_norm.sub continuous_const).abs) continuous_const
    have heq : d =ᶠ[𝓝 z] fun w:ℂ=>c.toPartialEquiv (w,(β:ℂ)) := by
      filter_upwards [hO.mem_nhds (hnear hz)] with w hw
      exact hcol w hw
    rw [heq.mfderiv_eq]
    exact NativeImmersedCap.chartLine_injective c β (hsrc (hmem hz))
  refine ⟨d,hd,himm,ε',hε',hεε,hcol,?_,κ,hκ,hκε,hcpt,hinj,hrank,
    hcpt.image hd.continuous,?_,H,hH1,hHcol⟩
  · intro z
    have hunit : |‖(z:ℂ)‖-1|<ε' := by simpa only [Circle.norm_coe,sub_self,abs_zero] using hε'
    rw [hcol (z:ℂ) hunit]
    exact incoming_marked_chart_unit T hT v j z β
  · intro z hz
    have hp : (z,(β:ℂ))∈ThreeStageSmoothAtlas.annulus (TorusNeighborhood.collarWidth/2) := hmem hz
    refine ⟨hp,?_⟩
    rw [hcol z (hnear hz)]
    exact incoming_marked_chart_apply T hT v j hp

end Poincare4D.ActualIncomingImmersedCap
#print axioms Poincare4D.ActualIncomingImmersedCap.actualIncomingImmersedCapTarget_holds
