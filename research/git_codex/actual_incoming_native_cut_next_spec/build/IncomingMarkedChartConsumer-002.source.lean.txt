import IncomingRangeTransfer

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualIncomingNativeCutNextSpec
open Set Metric Topology unitInterval
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageMeridian ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming

variable (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T)
  (v : Vertex T 1) (j : Fin (T.kinkCount 1 v))

/-- The whole ORIGINAL annulus is genuinely in the SAME marked native chart. -/
theorem incoming_marked_chart_annulus :
    NativeImmersedCap.annulus (TorusNeighborhood.collarWidth/2) ⊆
      (ieMarkedChart T v hT j).source := by
  letI := lChartedSpace (ieFamily T v)
  letI := lIsManifold (ieFamily T v)
  intro p hp
  refine ⟨hp,?_⟩
  change markFwd _ _ p ∈
    (lChartDiffeo (ieFamily T v)
      (Sum.inl (Sum.inl (Sum.inl (Sum.inl (markIndex T v hT j)))))).toPartialEquiv.source
  rw [lChartDiffeo_source]
  exact markFwd_wSrc T v hT j hp

/-- Full pointwise original marking, rather than a renamed source-circle loop. -/
theorem incoming_marked_chart_apply {p : ℂ × ℂ}
    (hp : p∈ThreeStageSmoothAtlas.annulus (TorusNeighborhood.collarWidth/2)) :
    letI := lChartedSpace (ieFamily T v)
    fVal T v ((ieMarkedChart T v hT j).toPartialEquiv p) =
      TorusNeighborhood.innerOpenPoint T v j (annulusMark p hp) := by
  letI := lChartedSpace (ieFamily T v)
  letI := lIsManifold (ieFamily T v)
  change fVal T v ((lChartDiffeo (ieFamily T v)
      (Sum.inl (Sum.inl (Sum.inl (Sum.inl (markIndex T v hT j)))))).toPartialEquiv
    (markFwd _ _ p)) = _
  rw [lChartDiffeo_apply (ieFamily T v)
    (Sum.inl (Sum.inl (Sum.inl (Sum.inl (markIndex T v hT j))))) _
    (markFwd_wSrc T v hT j hp)]
  exact gMap_markFwd T v j hp

/-- The literal unit cut of ieMarkedChart is EXACTLY the original (1,0) marked
cut, with the same beta and both original torus parameters. No nullity input. -/
theorem incoming_marked_chart_unit (z β : Circle) :
    letI := lChartedSpace (ieFamily T v)
    fVal T v ((ieMarkedChart T v hT j).toPartialEquiv ((z:ℂ),(β:ℂ))) =
      TorusNeighborhood.innerTorPoint T v j (z,β) := by
  letI := lChartedSpace (ieFamily T v)
  exact (incoming_marked_chart_apply T hT v j
    (ActualCassonMarkedNullityNextSpec.unit_mem_annulus z β)).trans
      (ActualCassonMarkedNullityNextSpec.innerOpenPoint_unit T v j z β)

#print axioms incoming_marked_chart_annulus
#print axioms incoming_marked_chart_apply
#print axioms incoming_marked_chart_unit
end Poincare4D.ActualIncomingNativeCutNextSpec
