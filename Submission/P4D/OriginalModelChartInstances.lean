import Submission.P4D.Port436
import Submission.P4D.TwoHandleGeometry
import Submission.P4D.ThreeHandleGeometry
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.ChartedSpace

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Concrete original handle-model instances for general-source comparison.
All constructions reuse existing mathlib equivalences and chart composition;
no topology, model norm, original core or attaching carrier is replaced. -/
noncomputable section
set_option autoImplicit false
open Poincare4D

namespace LashofOriginalModelChartInstances

/-- Original product norm on the two-handle model, original Euclidean target. -/
def twoToEuclidean4 : LashofTwoHandleGeometry.Space ≃L[ℝ] Euclidean4 :=
  ContinuousLinearEquiv.ofFinrankEq (by
    simpa only [Euclidean4, finrank_euclideanSpace_fin] using
      LashofTwoHandleGeometry.finrank_space)

/-- Original product norm on the three-handle model, original Euclidean target. -/
def threeToEuclidean4 : LashofThreeHandleGeometry.Space ≃L[ℝ] Euclidean4 :=
  ContinuousLinearEquiv.ofFinrankEq (by
    simpa only [Euclidean4, finrank_euclideanSpace_fin] using
      LashofThreeHandleGeometry.finrank_space)

/-- Existing mathlib model composition, retaining the given topology of M. -/
@[instance_reducible]
def chartedSpaceOfModelHomeomorph {H H' : Type*}
    [TopologicalSpace H] [TopologicalSpace H'] (e : H' ≃ₜ H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] : ChartedSpace H' M := by
  letI : ChartedSpace H' H := e.chartedSpace (H := H')
  exact ChartedSpace.comp H' H M

/-- Install explicitly using `letI := twoChartedSpace M`; no global instance
is registered, so the original atlas is not silently shadowed. -/
@[instance_reducible]
def twoChartedSpace (M : Type*) [TopologicalSpace M] [ChartedSpace Euclidean4 M] :
    ChartedSpace LashofTwoHandleGeometry.Space M :=
  chartedSpaceOfModelHomeomorph twoToEuclidean4.toHomeomorph M

/-- Same original M and topology, with the legitimate three-handle model. -/
@[instance_reducible]
def threeChartedSpace (M : Type*) [TopologicalSpace M] [ChartedSpace Euclidean4 M] :
    ChartedSpace LashofThreeHandleGeometry.Space M :=
  chartedSpaceOfModelHomeomorph threeToEuclidean4.toHomeomorph M

/-- The original two-handle space itself with Euclidean4 as chart model. -/
@[instance_reducible]
def euclideanChartedSpaceOnTwo : ChartedSpace Euclidean4 LashofTwoHandleGeometry.Space :=
  twoToEuclidean4.symm.toHomeomorph.chartedSpace (H := Euclidean4)

/-- The original three-handle space itself with Euclidean4 as chart model. -/
@[instance_reducible]
def euclideanChartedSpaceOnThree : ChartedSpace Euclidean4 LashofThreeHandleGeometry.Space :=
  threeToEuclidean4.symm.toHomeomorph.chartedSpace (H := Euclidean4)

end LashofOriginalModelChartInstances
#print axioms LashofOriginalModelChartInstances.twoToEuclidean4
#print axioms LashofOriginalModelChartInstances.threeToEuclidean4
#print axioms LashofOriginalModelChartInstances.chartedSpaceOfModelHomeomorph
#print axioms LashofOriginalModelChartInstances.twoChartedSpace
#print axioms LashofOriginalModelChartInstances.threeChartedSpace
#print axioms LashofOriginalModelChartInstances.euclideanChartedSpaceOnTwo
#print axioms LashofOriginalModelChartInstances.euclideanChartedSpaceOnThree
