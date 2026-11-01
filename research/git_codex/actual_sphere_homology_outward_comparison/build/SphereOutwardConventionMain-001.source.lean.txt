import SphereOutwardConventionCore
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits Set Function Filter Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualSphereHomologyOutwardComparison
open DifferentialGeometry.Homology DifferentialGeometry.Topology DifferentialGeometry.LocalDegree
open ActualSphereFiniteLocalDegree ActualSphereChartLocalIndex
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))=2+1) := ⟨by simp⟩
theorem actual_sphere_homology_outward_convention : sphereOutwardConventionTarget := sphereOutwardConventionTarget_holds

theorem actual_sphere_homology_outward_convention_literal :
  sphereOutwardClassTarget ∧
  ∃ κ : ℤ,(κ=1 ∨ κ= -1) ∧
    ∀ (p x : Sphere) (hx : x∈(chartAt E p).source),
      sphereChartFactor (chartAt E p) x hx=κ * outwardChartSign p x hx
 := sphereOutwardConventionTarget_holds

end Poincare4D.ActualSphereHomologyOutwardComparison
#print axioms Poincare4D.ActualSphereHomologyOutwardComparison.actual_sphere_homology_outward_convention
