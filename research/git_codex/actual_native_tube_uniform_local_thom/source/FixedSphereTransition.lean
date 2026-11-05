import FixedSphereIdentity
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

/-- The actual coordinate transition is a continuous injection on the ENTIRE
real chart target, without a differentiability hypothesis. -/
theorem actual_chart_transition_injective (c d : OpenPartialHomeomorph Sphere E)
    (hm : c.source ⊆ d.source) :
    InjOn (sphereCoordinateMap (ContinuousMap.id Sphere) c d) c.target := by
  intro x hx y hy h
  have h' : c.symm x = c.symm y :=
    d.injOn (hm (c.map_target hx)) (hm (c.map_target hy)) h
  exact (c.right_inv hx).symm.trans ((congrArg c h').trans (c.right_inv hy))

/-- Identity naturality calibrates BOTH genuine chart generator factors against
the local degree of the actual injective transition. -/
theorem actual_chart_generator_transition (c d : OpenPartialHomeomorph Sphere E)
    (hm : c.source ⊆ d.source) (p : c.source) :
    let f := sphereCoordinateMap (ContinuousMap.id Sphere) c d
    let hf := sphereCoordinateMap_continuousOn (ContinuousMap.id Sphere) c d hm
    let hi := actual_chart_transition_injective c d hm
    sphereChartFactor d p.val (hm p.property) =
      sphereChartFactor c p.val p.property *
        euclideanLocalDegree (fun w => f w - f (c p.val)) (c p.val)
          (isolatedZero_sub_of_injOn c.open_target hf hi (c.map_source p.property)) := by
  let f := sphereCoordinateMap (ContinuousMap.id Sphere) c d
  have hf := sphereCoordinateMap_continuousOn (ContinuousMap.id Sphere) c d hm
  have hinj := actual_chart_transition_injective c d hm
  have hpoint : f (c p.val) = d p.val := by
    change d (c.symm (c p.val)) = d p.val
    rw [c.left_inv p.property]
  have hisub := isolatedZero_sub_of_injOn c.open_target hf hinj (c.map_source p.property)
  have hcenter : sphereCoordinateCentered (ContinuousMap.id Sphere) c d p.val =
      (fun w => f w-f (c p.val)) := by
    funext w
    change f w-d p.val = f w-f (c p.val)
    rw [hpoint]
  have hicentered : isolatedZero
      (sphereCoordinateCentered (ContinuousMap.id Sphere) c d p.val) (c p.val) := by
    rw [hcenter]
    exact hisub
  have hfinite : (sphereFibre (ContinuousMap.id Sphere) p.val).Finite := by
    exact (finite_singleton p.val).subset (fun _ hz => hz)
  have heq := sphere_local_index_eq_chart_degree (ContinuousMap.id Sphere) c d hm
    p.val p.property (fun z _ hz => hz) hfinite hicentered
  simp only [ContinuousMap.coe_id,id_eq] at heq
  rw [identity_actual_local_index p.val hfinite] at heq
  have heq' : (1:ℤ) = sphereChartFactor c p.val p.property *
      sphereChartFactor d p.val (hm p.property) *
        euclideanLocalDegree (fun w => f w-f (c p.val)) (c p.val) hisub := by
    simpa only [hcenter] using heq
  have hunit : sphereChartFactor d p.val (hm p.property) *
      sphereChartFactor d p.val (hm p.property) = 1 := by
    rcases sphereChartFactor_unit d p.val (hm p.property) with h|h <;> rw [h] <;> norm_num
  calc
    _ = sphereChartFactor d p.val (hm p.property) * 1 := (mul_one _).symm
    _ = sphereChartFactor d p.val (hm p.property) *
        (sphereChartFactor c p.val p.property * sphereChartFactor d p.val (hm p.property) *
          euclideanLocalDegree (fun w => f w-f (c p.val)) (c p.val) hisub) :=
      congrArg (fun z : ℤ => sphereChartFactor d p.val (hm p.property)*z) heq'
    _ = sphereChartFactor c p.val p.property *
        (sphereChartFactor d p.val (hm p.property) * sphereChartFactor d p.val (hm p.property)) *
          euclideanLocalDegree (fun w => f w-f (c p.val)) (c p.val) hisub := by ring
    _ = _ := by rw [hunit,mul_one]


#print axioms actual_chart_generator_transition
end Poincare4D.ActualNativeTubeUniformLocalThom
