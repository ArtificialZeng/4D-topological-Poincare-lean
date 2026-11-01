import OriginalNormalTransverseRegular

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.ActualOriginalFiniteSphereChart
open DifferentialGeometry.Homology DifferentialGeometry.LocalDegree DifferentialGeometry.Topology
open ActualSphereFiniteLocalDegree ActualSphereChartLocalIndex ActualSmoothMorseNormalProducts
open ManifoldRelativeImmersion NormalTubeParallelTransversality ActualOriginalNormalTubeCollapse
open ActualWhitneyMeetingEndpointSignComparison ActualTransverseSphereCornerChart
open TransverseSphereIntersections
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))=2+1) := ⟨by simp⟩

theorem actual_original_transverse_normal_regularity : originalTransverseNormalTarget := originalTransverseNormalTarget_holds

theorem actual_original_transverse_normal_regularity_literal :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (r s : ℝ) (O : Opens X) (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (a : NormalBall r) (b : NormalBall s) (u v : CellBoundary 3)
    (h : normalSlice O T a u=normalSlice Q S b v),
    MeetTransverseAt (normalSlice O T a) (normalSlice Q S b) u v h →
    let p := sourceSphere u
    let c := chartAt E p
    let n := fun z=>ambientNormal Q S (sliceMap O T a (c.symm z))-b.val
    DifferentiableAt ℝ n (c p) ∧ (fderiv ℝ n (c p)).IsInvertible ∧
      LinearMap.det (fderiv ℝ n (c p)).toLinearMap≠0
 := originalTransverseNormalTarget_holds

end Poincare4D.ActualOriginalFiniteSphereChart
#print axioms Poincare4D.ActualOriginalFiniteSphereChart.actual_original_transverse_normal_regularity
