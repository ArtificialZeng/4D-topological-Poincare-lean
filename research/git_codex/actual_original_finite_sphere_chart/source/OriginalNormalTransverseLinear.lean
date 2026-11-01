import OriginalTransverseNormalTarget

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
open TransverseSphereIntersections ActualMorseSphereNormalFraming
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))=2+1) := ⟨by simp⟩

/-- The SAME original slice has an injective actual derivative, from its genuine whole-tube equivalence. -/
theorem original_slice_derivative_injective {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    {r : ℝ} (O : Opens X) (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (a : NormalBall r) (u : CellBoundary 3) :
    Injective (mfderiv 𝓘(ℝ,E) JFour (normalSlice O T a) u) := by
  rw [normalSlice_derivative]
  intro z w he
  exact congrArg Prod.snd ((wholeTubeDerivativeAt O T (a,u)).injective he)

/-- Actual two-slice transversality internally gives an invertible restricted normal differential.
Both normal kernels and source reparametrizations are the genuine original ones. -/
theorem original_transverse_normal_derivative_invertible {X : Type} [TopologicalSpace X]
    [T2Space X] [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    {r s : ℝ} (O : Opens X) (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (a : NormalBall r) (b : NormalBall s) (u v : CellBoundary 3)
    (h : normalSlice O T a u=normalSlice Q S b v)
    (ht : MeetTransverseAt (normalSlice O T a) (normalSlice Q S b) u v h) :
    ((mfderiv JFour 𝓘(ℝ,E) (ambientNormal Q S) (normalSlice O T a u)).comp
      (mfderiv 𝓘(ℝ,E) JFour (normalSlice O T a) u)).IsInvertible := by
  let A := mfderiv 𝓘(ℝ,E) JFour (normalSlice O T a) u
  let B := mfderiv JFour 𝓘(ℝ,E) (ambientNormal Q S) (normalSlice O T a u)
  let N := mfderiv JFour 𝓘(ℝ,E) (ambientNormal O T) (normalSlice O T a u)
  let C := B.comp A
  have hAi : Injective A := original_slice_derivative_injective O T a u
  have hpair := paired_normal_linear_injective O T Q S a b u v h ht
  have hzero (z : TangentSpace 𝓘(ℝ,E) u) : N (A z)=0 := by
    change A z∈(mfderiv JFour 𝓘(ℝ,E) (ambientNormal O T) (normalSlice O T a u)).ker
    rw [ambientNormal_ker_eq_slice_range O T a u]
    exact ⟨z,rfl⟩
  have hCi : Injective C := by
    intro z w he
    apply hAi
    apply hpair
    exact Prod.ext ((hzero z).trans (hzero w).symm) he
  let J := chartTangentEquiv 𝓘(ℝ,E) u
  have hEi : Injective (C.comp J.symm.toContinuousLinearMap) := hCi.comp J.symm.injective
  have hEs : Surjective (C.comp J.symm.toContinuousLinearMap) :=
    (LinearMap.injective_iff_surjective (f:=(C.comp J.symm.toContinuousLinearMap).toLinearMap)).mp hEi
  have hCs : Surjective C := by
    intro z
    obtain ⟨w,hw⟩ := hEs z
    exact ⟨J.symm w,hw⟩
  exact ⟨(LinearEquiv.ofBijective C.toLinearMap ⟨hCi,hCs⟩).toContinuousLinearEquiv,rfl⟩

end Poincare4D.ActualOriginalFiniteSphereChart
#print axioms Poincare4D.ActualOriginalFiniteSphereChart.original_transverse_normal_derivative_invertible
