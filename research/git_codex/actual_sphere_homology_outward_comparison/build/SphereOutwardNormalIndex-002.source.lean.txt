import SphereOutwardConventionTarget
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualSphereHomologyOutwardComparison
open ActualSmoothMorseNormalProducts NormalTubeParallelTransversality ManifoldRelativeImmersion
open ActualWhitneyMeetingEndpointSignComparison ActualTransverseSphereCornerChart
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))=2+1) := ⟨by simp⟩

/-- Real outward tangent convention times actual ambient-normal coordinate derivative sign.
No homological local index, global degree or desired zero is used in this definition. -/
def outwardNormalIndex {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] {s : ℝ}
    (Q : TopologicalSpace.Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (f : C(Sphere,X)) (b : NormalBall s) (p : Sphere) : ℤ :=
  let c := chartAt E p
  let n := fun z=>ambientNormal Q S (f (c.symm z))-b.val
  outwardChartSign p p (mem_chart_source E p) *
    (SignType.sign (LinearMap.det (fderiv ℝ n (c p)).toLinearMap) : ℤ)

end Poincare4D.ActualSphereHomologyOutwardComparison

