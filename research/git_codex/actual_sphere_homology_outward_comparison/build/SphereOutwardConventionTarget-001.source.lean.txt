import SphereOutwardClassTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits Set Function Filter Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualSphereHomologyOutwardComparison
open DifferentialGeometry.Homology DifferentialGeometry.Topology DifferentialGeometry.LocalDegree
open ActualSphereFiniteLocalDegree ActualSphereChartLocalIndex
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))=2+1) := ⟨by simp⟩

/-- SAME genuine sphere generator, through actual reduced/ordinary and coefficient isomorphisms. -/
def integralCanonicalSphereClass : integralSingularHomology 2 Sphere :=
  (integerAbsoluteIso (TopCat.of Sphere) 2).hom
    ((reducedSingularHomologySuccIso coeff (TopCat.of Sphere) 1).hom (euclideanSphereTopGenerator 2))

/-- ONE global unit chosen BEFORE ALL points and actual canonical charts.
The factor is the genuine homological generator image; outward sign is the actual
ambient volume/tangent orientation. No successful comparison or favourable sign input. -/
def sphereOutwardConventionTarget : Prop :=
  sphereOutwardClassTarget ∧
  ∃ κ : ℤ,(κ=1 ∨ κ= -1) ∧
    ∀ (p x : Sphere) (hx : x∈(chartAt E p).source),
      sphereChartFactor (chartAt E p) x hx=κ * outwardChartSign p x hx

end Poincare4D.ActualSphereHomologyOutwardComparison
#print axioms Poincare4D.ActualSphereHomologyOutwardComparison.sphereOutwardConventionTarget
