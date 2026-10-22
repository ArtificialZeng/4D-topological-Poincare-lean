import ActualCornerWhitneyClass

noncomputable section
set_option autoImplicit false
open Set Function Metric Bundle Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualWhitneyBoundaryFraming
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open NormalTubeParallelTransversality ActualTransverseSphereCornerChart
open PrescribedLocalCornerPatch PrescribedCornerNormalFrame WholeWhitneyCollar

/-- Expanded raw local consumer, unchanged actual chart/H/derivative quotient;
not an assumption of a successful whole-boundary or global framing. -/
theorem original_corner_whitney_class
    (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
    (r s : ℝ) (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
    (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q)
    (a : NormalBall r) (b : NormalBall s)
    (p : X) (C : ActualCornerChart O T Q S a b p) (A B : ℝ → X)
    (hA : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ A)
    (hB : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ B)
    (ε : ℝ) (H : Plane → X)
    (hH : PrescribedPatchData O T Q S a b C A B ε H)
    (hAv : ∀ t ∈ Ioo (-2*ε) (2*ε), firstCoordinateVelocity O T Q S a b C A t ≠ 0)
    (hBv : ∀ t ∈ Ioo (-2*ε) (2*ε), secondCoordinateVelocity O T Q S a b C B t ≠ 0) :
    Continuous (fun z : {z : Plane // z ∈ openSquare ε} =>
      (⟨H z.val,actualNormalVector O T Q S a b C A B H hH z 1⟩ : TangentBundle (𝓡∂ 4) X)) ∧
    (∀ z : {z : Plane // z ∈ openSquare ε},
      (Submodule.Quotient.mk (actualNormalVector O T Q S a b C A B H hH z 1) :
        TangentSpace (𝓡∂ 4) (H z.val) ⧸
          (mfderiv 𝓘(ℝ,Plane) (𝓡∂ 4) H z.val).range) ≠ 0) ∧
    (∀ z : {z : Plane // z ∈ openSquare ε},
      chartNormedDerivative O T Q S a b C (H z.val) (hH.image_source z.val z.property)
        (actualNormalVector O T Q S a b C A B H hH z 1) =
      (0,Poincare4D.MixedCornerFrame.quarterTurn
        (firstCoordinateVelocity O T Q S a b C A z.val.1))) :=
  localCornerWhitneyClassTarget_holds O T Q S a b p C A B hA hB ε H hH hAv hBv

end Poincare4D.ActualWhitneyBoundaryFraming
#print axioms Poincare4D.ActualWhitneyBoundaryFraming.original_corner_whitney_class
