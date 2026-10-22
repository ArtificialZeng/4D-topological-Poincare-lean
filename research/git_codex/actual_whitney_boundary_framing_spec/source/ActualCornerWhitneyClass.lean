import WhitneyBoundaryFrameTarget

noncomputable section
set_option autoImplicit false
open Set Function Metric Bundle Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualWhitneyBoundaryFraming
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open NormalTubeParallelTransversality ActualTransverseSphereCornerChart
open PrescribedLocalCornerPatch PrescribedCornerNormalFrame WholeWhitneyCollar

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {r s : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
  (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q)
  (a : NormalBall r) (b : NormalBall s)

/-- The selected actual quarter-turn column survives in the TRUE normal
quotient. Local native coordinate regularity suffices. -/
theorem localCornerWhitneyClassTarget_holds : localCornerWhitneyClassTarget O T Q S a b := by
  intro p C A B hA hB ε H hH hAv hBv
  refine ⟨actualNormalVector_continuous O T Q S a b C A B hA hB H hH 1,?_,?_⟩
  · intro z
    obtain ⟨bq,hbq⟩ := RawIntervalCorner.exists_actual_normal_quotient_basis_local
      O T Q S a b C A B hA hB hAv hBv H hH z
    change Submodule.Quotient.mk (actualNormalVector O T Q S a b C A B H hH z 1) ≠ 0
    rw [←hbq 1]
    exact bq.ne_zero 1
  · intro z
    exact (actualNormalVector_chart_coordinates O T Q S a b C A B H hH z 1).trans
      (by simp [coordinateNormalVector])

/-- The corner's complementary column has the OTHER surviving factor.
This distinguishes the geometric Whitney choice from an arbitrary free
normal-basis column. Both identities retain the original chart and H. -/
theorem corner_complementary_coordinates {p : X}
    (C : ActualCornerChart O T Q S a b p) (A B : ℝ → X)
    {ε : ℝ} (H : Plane → X)
    (hH : PrescribedPatchData O T Q S a b C A B ε H)
    (z : {z : Plane // z ∈ openSquare ε}) :
    chartNormedDerivative O T Q S a b C (H z.val) (hH.image_source z.val z.property)
      (actualNormalVector O T Q S a b C A B H hH z 0) =
    (Poincare4D.MixedCornerFrame.quarterTurn
      (secondCoordinateVelocity O T Q S a b C B z.val.2),0) := by
  exact (actualNormalVector_chart_coordinates O T Q S a b C A B H hH z 0).trans
    (by simp [coordinateNormalVector])

end Poincare4D.ActualWhitneyBoundaryFraming
#print axioms Poincare4D.ActualWhitneyBoundaryFraming.localCornerWhitneyClassTarget_holds
#print axioms Poincare4D.ActualWhitneyBoundaryFraming.corner_complementary_coordinates
