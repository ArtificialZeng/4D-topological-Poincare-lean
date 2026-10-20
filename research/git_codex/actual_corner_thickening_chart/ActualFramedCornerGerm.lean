import ActualCornerThickeningChart
import ActualTwoTubeCornerNormalFrame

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
open Poincare4D.PrescribedCornerNormalFrame

namespace Poincare4D.CornerThickeningChart

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
variable {r s : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
  (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q)
  (a : NormalBall r) (b : NormalBall s)

/-- The actual prescribed normal-framed corner producer is consumed ONCE.
Its C/epsilon/H/full patch proof and exact vector representatives are kept;
the genuine inverse theorem supplies ambient thickening charts at EVERY
point of that same open patch. No desired chart or normal frame is input. -/
theorem exists_actual_framed_corner_germs
    (u v : CellBoundary 3)
    (h : normalSlice O T a u=normalSlice Q S b v)
    (ht : MeetTransverseAt (normalSlice O T a) (normalSlice Q S b) u v h)
    (A B : ℝ→X)
    (hA : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ A)
    (hB : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ B)
    (hAinj : Injective A) (hBinj : Injective B)
    (hA0 : A 0=normalSlice O T a u)
    (hB0 : B 0=normalSlice O T a u)
    (hAfirst : ∀t:ℝ,A t∈range (normalSlice O T a))
    (hBsecond : ∀t:ℝ,B t∈range (normalSlice Q S b))
    (hAvel : ∀t:ℝ,mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A t (1:ℝ)≠0)
    (hBvel : ∀t:ℝ,mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) B t (1:ℝ)≠0) :
    ∃C : ActualCornerChart O T Q S a b (normalSlice O T a u),
      ∃ε:ℝ,0<ε ∧ ∃H:(ℝ×ℝ)→X,
        ∃hH : PrescribedPatchData O T Q S a b C A B ε H,
          ∃F : ContinuousNormalFrameOn H (openSquare ε),
            (∀(z : {z:ℝ×ℝ // z∈openSquare ε}) (i:Fin 2),
              F.vector z i=actualNormalVector O T Q S a b C A B H hH z i) ∧
            ∀z∈openSquare ε,HasActualPatchGermChart O T Q S a b C H (openSquare ε) z := by
  obtain ⟨C,ε,hε,H,hH,F,hF⟩ :=
    exists_actual_two_tube_prescribed_corner_normal_frame O T Q S a b u v h ht
      A B hA hB hAinj hBinj hA0 hB0 hAfirst hBsecond hAvel hBvel
  refine ⟨C,ε,hε,H,hH,F,hF,?_⟩
  intro z hz
  exact exists_actual_patch_germ_chart O T Q S a b C A B hA hB hAfirst hBsecond
    hAvel hBvel H hH hz

end Poincare4D.CornerThickeningChart
