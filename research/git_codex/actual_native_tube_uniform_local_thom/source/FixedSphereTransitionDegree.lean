import FixedSphereTransition
import SphereOutwardConventionMain
import SphereChartRestriction
import NativeThomInjectiveOrientationCharacter

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits Set Function Filter Topology TopologicalSpace Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeTubeUniformLocalThom
open DifferentialGeometry.Homology DifferentialGeometry.LocalDegree DifferentialGeometry.Topology
open ActualSphereFiniteLocalDegree ActualSphereChartLocalIndex
open ActualOriginalFiniteSphereChart
open ActualSphereHomologyOutwardComparison (sphereOutwardConventionTarget_holds actualSphereOutwardOrientation)
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2+1) := ⟨by simp⟩

/-- The genuine transition degree is locally constant on the full actual
source chart, by continuity/injectivity and the real boundary-homotopy theorem. -/
theorem chart_transition_degree_locallyConstant (c d : OpenPartialHomeomorph Sphere E)
    (hm : c.source ⊆ d.source) :
    let f := sphereCoordinateMap (ContinuousMap.id Sphere) c d
    let hf := sphereCoordinateMap_continuousOn (ContinuousMap.id Sphere) c d hm
    let hi := actual_chart_transition_injective c d hm
    IsLocallyConstant (fun p : c.source =>
      euclideanLocalDegree (fun w => f w - f (c p.val)) (c p.val)
        (isolatedZero_sub_of_injOn c.open_target hf hi (c.map_source p.property))) := by
  let f : E → E := sphereCoordinateMap (ContinuousMap.id Sphere) c d
  have hf : ContinuousOn f c.target :=
    sphereCoordinateMap_continuousOn (ContinuousMap.id Sphere) c d hm
  have hinj : InjOn f c.target := actual_chart_transition_injective c d hm
  let D : c.target → ℤ := fun z =>
    euclideanLocalDegree (fun w => f w-f z.val) z.val
      (isolatedZero_sub_of_injOn c.open_target hf hinj z.property)
  have hD : IsLocallyConstant D :=
    isLocallyConstant_euclideanLocalDegree_sub_of_injOn c.open_target hf hinj
  let j : c.source → c.target := c.toHomeomorphSourceTarget
  have hj : Continuous j := c.toHomeomorphSourceTarget.continuous
  change IsLocallyConstant (D ∘ j)
  exact hD.comp_continuous hj



#print axioms chart_transition_degree_locallyConstant
end Poincare4D.ActualNativeTubeUniformLocalThom
