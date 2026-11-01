import SphereOutwardClassCore
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits Set Function Filter Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualSphereHomologyOutwardComparison
open DifferentialGeometry.Homology DifferentialGeometry.Topology DifferentialGeometry.LocalDegree
open ActualSphereFiniteLocalDegree ActualSphereChartLocalIndex
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))=2+1) := ⟨by simp⟩
theorem actual_sphere_outward_class : sphereOutwardClassTarget := sphereOutwardClassTarget_holds

theorem actual_sphere_outward_class_literal :
  ∃ a : integralSingularHomology 2 Sphere,
    Function.Bijective (fun k : ℤ=>k • a) ∧
    (∀ (p x : Sphere) (hx : x∈(chartAt E p).source),
      integralCenteredChart (chartAt E p) x hx
        (integralAbsoluteToRelative 2 ({x}ᶜ : Set Sphere) a)=
      outwardChartSign p x hx • integralOriginGenerator) ∧
    ∀ x : Sphere,Function.Bijective (integralAbsoluteToRelative 2 ({x}ᶜ : Set Sphere))
 := sphereOutwardClassTarget_holds

end Poincare4D.ActualSphereHomologyOutwardComparison
#print axioms Poincare4D.ActualSphereHomologyOutwardComparison.actual_sphere_outward_class
