import ActualPatchNormalFrame

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
open DifferentialGeometry.Topology
open Poincare4D.ActualSmoothMorseNormalProducts
open Poincare4D.NormalTubeParallelTransversality
open Poincare4D.TransverseSphereIntersections
open Poincare4D.ActualTransverseSphereCornerChart
open Poincare4D.PrescribedLocalCornerPatch
open Poincare4D.PrescribedCornerImmersion

namespace Poincare4D.PrescribedCornerNormalFrame

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X]
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {r s : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
  (Q : Opens X)
  (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q)
  (a : NormalBall r) (b : NormalBall s)

/-- Invoke the actual immersed-patch producer ONCE and retain its SAME chart,
radius, patch and complete original patch data. The added frame has the exact
actual inverse-chart quarter-turn lifts on the WHOLE original open square.
This is a local normal-quotient frame, with no prescribed boundary framing. -/
theorem exists_actual_two_tube_prescribed_corner_normal_frame
    (u v : CellBoundary 3)
    (h : normalSlice O T a u=normalSlice Q S b v)
    (ht : MeetTransverseAt (normalSlice O T a) (normalSlice Q S b) u v h)
    (A B : ℝ→X)
    (hA : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ A)
    (hB : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ B)
    (hAinj : Injective A) (hBinj : Injective B)
    (hA0 : A 0=normalSlice O T a u)
    (hB0 : B 0=normalSlice O T a u)
    (hAfirst : ∀τ : ℝ,A τ∈range (normalSlice O T a))
    (hBsecond : ∀τ : ℝ,B τ∈range (normalSlice Q S b))
    (hAvel : ∀τ : ℝ,mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A τ (1:ℝ)≠0)
    (hBvel : ∀τ : ℝ,mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) B τ (1:ℝ)≠0) :
    ∃C : ActualCornerChart O T Q S a b (normalSlice O T a u),
      ∃ε : ℝ,0<ε ∧ ∃H : (ℝ×ℝ)→X,
        ∃hH : PrescribedPatchData O T Q S a b C A B ε H,
          ∃F : ContinuousNormalFrameOn H (openSquare ε),
            ∀(z : {z : ℝ×ℝ // z∈openSquare ε}) (i : Fin 2),
              F.vector z i=actualNormalVector O T Q S a b C A B H hH z i := by
  obtain ⟨C,ε,hε,H,hH,_hImm⟩ :=
    Poincare4D.PrescribedCornerImmersion.exists_actual_two_tube_immersed_prescribed_corner_patch
      O T Q S a b u v h ht A B hA hB hAinj hBinj hA0 hB0 hAfirst hBsecond hAvel hBvel
  refine ⟨C,ε,hε,H,hH,
    actualPrescribedCornerNormalFrame O T Q S a b C A B hA hB hAfirst hBsecond
      hAvel hBvel hε H hH,?_⟩
  intro z i
  rfl

end Poincare4D.PrescribedCornerNormalFrame
