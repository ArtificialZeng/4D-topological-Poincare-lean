import IncomingMarkedChartConsumer

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualIncomingNativeCutNextSpec
open Set Metric Topology unitInterval
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageMeridian ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming

/-- Exact native reduction only. The geometric marked-cut target is deliberately
NOT asserted here: Claude must construct its genuine ieSet-valued homotopy.
Once supplied as a proved theorem, no extra native chart/nullity premise remains. -/
theorem native_cut_of_marked_cut
    (h : actualIncomingMarkedCutNullityTarget) : actualIncomingNativeCutNullityTarget := by
  intro T hT v
  letI := lChartedSpace (ieFamily T v)
  letI := lIsManifold (ieFamily T v)
  intro j
  let hsrc := incoming_marked_chart_annulus T hT v j
  refine ⟨hsrc,?_⟩
  intro β
  obtain ⟨H,h0,h1⟩ := h T hT v j β
  let F : C(I×Circle,(⊤ : TopologicalSpace.Opens (ieSet T v))) :=
    ⟨fun p=>⟨H p,Set.mem_univ _⟩,H.continuous.subtype_mk _⟩
  refine ⟨⟨H (1,1),Set.mem_univ _⟩,⟨{
    toContinuousMap := F
    map_zero_left := ?_
    map_one_left := ?_ }⟩⟩
  · intro z
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    exact (h0 z).trans (incoming_marked_chart_unit T hT v j z β).symm
  · intro z
    apply Subtype.ext
    exact h1 z

#print axioms native_cut_of_marked_cut
end Poincare4D.ActualIncomingNativeCutNextSpec
