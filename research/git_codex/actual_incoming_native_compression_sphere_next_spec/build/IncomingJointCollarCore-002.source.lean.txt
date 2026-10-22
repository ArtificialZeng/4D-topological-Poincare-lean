import JointCollarSeparation

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualIncomingJointCollar
open Set Metric Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageMeridian ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualIncomingImmersedCap ActualIncomingNativeCutNextSpec

/-- Genuine original incoming generator, with no extra cap/nullity/immersion inputs. -/
theorem actualIncomingJointCollarTarget_holds : actualIncomingJointCollarTarget := by
  intro T hT v
  letI := lChartedSpace (ieFamily T v)
  letI := lIsManifold (ieFamily T v)
  intro j β
  obtain ⟨d,hd,hrank,ε,hε,hεR,hcol,_⟩ := actualIncomingImmersedCapTarget_holds T hT v j β
  have hR:0<TorusNeighborhood.collarWidth/2 := by norm_num [TorusNeighborhood.collarWidth]
  have hsmall:ε<1/4 := by
    norm_num [TorusNeighborhood.collarWidth] at hεR
    linarith
  obtain ⟨hs,hr,_h0,_hfixed,hplateau,_hinj,hdis⟩ := jointCollarTarget_holds
    (ieSet T v) (ieMarkedChart T v hT j) (TorusNeighborhood.collarWidth/2) ε
    hR hε hεR hsmall (incoming_marked_chart_annulus T hT v j) β d hd hrank hcol
  refine ⟨d,ε,hε,hεR,hd,hrank,hcol,hs,hr,?_,hdis⟩
  intro t z
  rw [hplateau t (z:ℂ) (by simp only [Circle.norm_coe,sub_self,abs_zero]; positivity)]
  exact incoming_marked_chart_apply T hT v j _
end Poincare4D.ActualIncomingJointCollar
#print axioms Poincare4D.ActualIncomingJointCollar.actualIncomingJointCollarTarget_holds
