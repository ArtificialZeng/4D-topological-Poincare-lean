import OriginalNormalCollapseTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Topology TopologicalSpace
namespace Poincare4D.ActualOriginalNormalTubeCollapse
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts

/-- An actual positive normal disk is homeomorphic to its genuine native plane. -/
def normalBallPlaneHomeomorph (s : ℝ) (hs : 0<s) : NormalBall s ≃ₜ E2 := by
  let e := OpenPartialHomeomorph.univBall (0:E2) s
  have hS : e.source=(univ : Set E2) := OpenPartialHomeomorph.univBall_source _ _
  have hT : e.target={x : E2 | ‖x‖<s} := by
    rw [OpenPartialHomeomorph.univBall_target _ hs]
    ext x
    simp only [mem_ball,dist_zero_right,mem_ofPred_eq]
  exact (Homeomorph.setCongr hT.symm).trans
    (e.toHomeomorphSourceTarget.symm.trans
      ((Homeomorph.setCongr hS).trans (Homeomorph.Set.univ E2)))

/-- A true two-sphere target for the original geometric collapse, not an assigned degree. -/
def normalDiskOnePointSphere (s : ℝ) (hs : 0<s) :
    OnePoint (NormalBall s) ≃ₜ CleanSphereArcs.SphereTwo :=
  (normalBallPlaneHomeomorph s hs).onePointCongr.trans
    (onePointEquivSphereOfFinrankEq (V:=E2) (ι:=Fin 3) (by simp))

end Poincare4D.ActualOriginalNormalTubeCollapse
#print axioms Poincare4D.ActualOriginalNormalTubeCollapse.normalDiskOnePointSphere
