import PrescribedCornerImmersion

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

namespace Poincare4D.PrescribedCornerImmersion

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X]
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {r s : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
  (Q : Opens X)
  (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q)
  (a : NormalBall r) (b : NormalBall s)

/-- The SAME actual two-tube prescribed patch also has injective derivative
on its entire original open square. DS102 is invoked exactly once and its
chart, positive radius, parametrization and complete patch proof are retained. -/
theorem exists_actual_two_tube_immersed_prescribed_corner_patch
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
        PrescribedPatchData O T Q S a b C A B ε H ∧
        (∀z∈openSquare ε,
          Injective (mfderiv 𝓘(ℝ,ℝ×ℝ) (𝓡∂ 4) H z)) := by
  obtain ⟨C,ε,hε,H,hH⟩ :=
    Poincare4D.PrescribedLocalCornerPatch.exists_actual_two_tube_prescribed_corner_patch
      O T Q S a b u v h ht A B hA hB hAinj hBinj hA0 hB0 hAfirst hBsecond
  exact ⟨C,ε,hε,H,hH,
    prescribed_patch_mfderiv_injective O T Q S a b C A B hA hB hAfirst hBsecond
      hAvel hBvel hε H hH⟩

end Poincare4D.PrescribedCornerImmersion
