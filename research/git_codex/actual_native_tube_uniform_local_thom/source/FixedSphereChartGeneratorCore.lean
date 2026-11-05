import FixedSphereCanonicalGenerator
import FixedSphereTransitionDegree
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

/-- Fixed-chart local homology orientation coherence, proved by identity
naturality and actual injective transition degrees. -/
theorem fixedSphereChartGeneratorTarget_holds : fixedSphereChartGeneratorTarget := by
  intro d
  apply (IsLocallyConstant.iff_exists_open
    (fun y : d.source => sphereChartFactor d y.val y.property)).mpr
  intro x
  let c : OpenPartialHomeomorph Sphere E := chartAt E x.val
  let U : Opens Sphere := ⟨d.source,d.open_source⟩
  let k : OpenPartialHomeomorph Sphere E := c.restrOpen U U.isOpen
  have hxk : x.val∈k.source := ⟨mem_chart_source E x.val,x.property⟩
  have hk : k.source ⊆ d.source := fun _ hz => hz.2
  let j : k.source → c.source := fun z => ⟨z.val,z.property.1⟩
  have hval : Continuous (Subtype.val : k.source → Sphere) := continuous_subtype_val
  have hj : Continuous j := hval.subtype_mk (fun z => z.property.1)
  have hcanonical : IsLocallyConstant
      (fun q : c.source => sphereChartFactor c q.val q.property) :=
    canonical_chart_generator_locallyConstant x.val
  have hckj : IsLocallyConstant
      (fun z : k.source => sphereChartFactor c (j z).val (j z).property) :=
    hcanonical.comp_continuous hj
  have hck : IsLocallyConstant (fun z : k.source => sphereChartFactor k z.val z.property) := by
    have hfun : (fun z : k.source => sphereChartFactor k z.val z.property) =
        (fun z => sphereChartFactor c (j z).val (j z).property) := by
      funext z
      exact sphere_chart_factor_restrOpen c U z.val z.property.1 z.property.2
    rw [hfun]
    exact hckj
  let f : E → E := sphereCoordinateMap (ContinuousMap.id Sphere) k d
  have hf : ContinuousOn f k.target :=
    sphereCoordinateMap_continuousOn (ContinuousMap.id Sphere) k d hk
  have hinj : InjOn f k.target := actual_chart_transition_injective k d hk
  let D : k.source → ℤ := fun z =>
    euclideanLocalDegree (fun w => f w-f (k z.val)) (k z.val)
      (isolatedZero_sub_of_injOn k.open_target hf hinj (k.map_source z.property))
  have hdegree : IsLocallyConstant D := chart_transition_degree_locallyConstant k d hk
  have hproduct : IsLocallyConstant
      (fun z : k.source => sphereChartFactor k z.val z.property*D z) := hck.mul hdegree
  have hd : IsLocallyConstant (fun z : k.source => sphereChartFactor d z.val (hk z.property)) := by
    have hfun : (fun z : k.source => sphereChartFactor d z.val (hk z.property)) =
        (fun z => sphereChartFactor k z.val z.property*D z) := by
      funext z
      exact actual_chart_generator_transition k d hk z
    rw [hfun]
    exact hproduct
  obtain ⟨V,hV,hxV,hVeq⟩ := hd.exists_open (⟨x.val,hxk⟩ : k.source)
  let W : Set Sphere := (Subtype.val : k.source → Sphere) '' V
  have hW : IsOpen W := k.open_source.isOpenEmbedding_subtypeVal.isOpenMap V hV
  refine ⟨(Subtype.val : d.source → Sphere) ⁻¹' W,
    hW.preimage (show Continuous (Subtype.val : d.source → Sphere) from continuous_subtype_val),
    ⟨⟨x.val,hxk⟩,hxV,rfl⟩,?_⟩
  intro y hy
  obtain ⟨z,hz,heq⟩ := hy
  have h := hVeq z hz
  simpa only [heq] using h

#print axioms fixedSphereChartGeneratorTarget_holds
end Poincare4D.ActualNativeTubeUniformLocalThom
