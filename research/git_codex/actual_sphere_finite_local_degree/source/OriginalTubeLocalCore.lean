import SphereFiniteLocalMain
import OriginalTubeLocalTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.ActualSphereFiniteLocalDegree
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts ManifoldRelativeImmersion
open NormalTubeParallelTransversality ActualOriginalNormalTubeCollapse
open ActualOriginalHomologicalIncidence ActualWhitneyMeetingEndpointSignComparison

theorem originalTubeFiniteLocalDegreeTarget_holds : originalTubeFiniteLocalDegreeTarget := by
  intro X _ _ _ _ s Q S e f b hf
  refine ⟨fun _=>rfl,?_⟩
  let hZ := tubeSphereFibreFinite Q S e f b hf
  have h := sphere_degree_eq_finsum_actual_local (collapsedSphereMap Q S e f)
    (e (b : OnePoint (NormalBall s))) hZ
  calc
    tubeIncidenceDegree Q S e f =
        ∑ᶠ p : sphereFibre (collapsedSphereMap Q S e f) (e (b : OnePoint (NormalBall s))),
          actualSphereLocalIndex (collapsedSphereMap Q S e f) (e (b : OnePoint (NormalBall s))) hZ p := h
    _ = ∑ᶠ p : {z | f z∈range (sliceMap Q S b)},actualTubeSourceIndex Q S e f b hf p :=
      (finsum_comp_equiv (tubeSphereFibreEquiv Q S e f b).symm
        (f:=actualSphereLocalIndex (collapsedSphereMap Q S e f) (e (b : OnePoint (NormalBall s))) hZ)).symm

end Poincare4D.ActualSphereFiniteLocalDegree
#print axioms Poincare4D.ActualSphereFiniteLocalDegree.originalTubeFiniteLocalDegreeTarget_holds
