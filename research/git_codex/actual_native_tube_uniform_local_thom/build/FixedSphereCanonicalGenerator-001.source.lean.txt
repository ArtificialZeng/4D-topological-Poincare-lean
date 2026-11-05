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

/-- A fixed actual canonical chart reads a locally constant actual outward
orientation. All function types and the final equality are kept explicit. -/
theorem canonical_chart_generator_locallyConstant (p : Sphere) :
    IsLocallyConstant (fun x : (chartAt E p).source =>
      sphereChartFactor (chartAt E p) x.val x.property) := by
  classical
  let c := chartAt E p
  let F := fun x : c.source => Orientation.map (Fin 2)
    ((trivializationAt E (TangentSpace 𝓘(ℝ,E)) p).continuousLinearEquivAt ℝ (x:Sphere)
      (by simpa only [TangentBundle.trivializationAt_baseSet] using x.property)).toLinearEquiv
      (actualSphereOutwardOrientation x)
  have hF : IsLocallyConstant F := sphereOutwardOrientation_chart_isLocallyConstant 2
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation p
  let sign : c.source → ℤ := fun x => ActualSphereHomologyOutwardComparison.outwardChartSign
    p x.val x.property
  have hsign : IsLocallyConstant sign := by
    have h := hF.comp (fun o => if o =
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation then (1:ℤ) else -1)
    exact h
  obtain ⟨_hout,κ,_hκ,hκall⟩ := sphereOutwardConventionTarget_holds
  have hfun : (fun x : c.source => sphereChartFactor c x.val x.property) =
      (fun x => κ*sign x) := by
    funext x
    exact hκall p x.val x.property
  change IsLocallyConstant (fun x : c.source => sphereChartFactor c x.val x.property)
  rw [hfun]
  exact hsign.comp (fun z : ℤ => κ*z)

#print axioms canonical_chart_generator_locallyConstant
end Poincare4D.ActualNativeTubeUniformLocalThom
