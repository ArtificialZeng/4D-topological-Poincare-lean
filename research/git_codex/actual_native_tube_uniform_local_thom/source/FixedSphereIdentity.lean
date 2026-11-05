import FixedSphereChartGeneratorTarget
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

/-- The identity has one genuine fibre point; local-to-global therefore reads its
actual local index as one. No arbitrary-map global degree is used pointwise. -/
theorem identity_actual_local_index (p : Sphere)
    (hf : (sphereFibre (ContinuousMap.id Sphere) p).Finite) :
    actualSphereLocalIndex (ContinuousMap.id Sphere) p hf ⟨p,rfl⟩ = 1 := by
  classical
  have h := sphere_degree_eq_finsum_actual_local (ContinuousMap.id Sphere) p hf
  have hsum := finsum_eq_single
    (fun q : sphereFibre (ContinuousMap.id Sphere) p =>
      actualSphereLocalIndex (ContinuousMap.id Sphere) p hf q) ⟨p,rfl⟩
    (fun q hq => (hq (Subtype.ext q.property)).elim)
  rw [euclideanSphereDegree_id,hsum] at h
  exact h.symm



#print axioms identity_actual_local_index
end Poincare4D.ActualNativeTubeUniformLocalThom
