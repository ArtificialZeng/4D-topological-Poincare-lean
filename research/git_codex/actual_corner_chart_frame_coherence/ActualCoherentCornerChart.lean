import CoherentCornerPairChart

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
open Poincare4D.CornerThickeningChart
open Poincare4D.WholeOpenCornerEmbedding

namespace Poincare4D.CornerChartFrameCoherence

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X]
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {r s : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
  (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q)
  (a : NormalBall r) (b : NormalBall s)

/-- Invoke the existing whole-image framed producer ONCE and retain every
original object and conclusion. Append centered actual inverse-vertical
derivative coherence for the SAME explicit F at EVERY original patch point. -/
theorem exists_actual_coherent_framed_corner_charts
    (u v : CellBoundary 3)
    (h : normalSlice O T a u=normalSlice Q S b v)
    (ht : MeetTransverseAt (normalSlice O T a) (normalSlice Q S b) u v h)
    (A B : ℝ→X)
    (hA : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ A)
    (hB : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ B)
    (hAinj : Injective A) (hBinj : Injective B)
    (hA0 : A 0=normalSlice O T a u)
    (hB0 : B 0=normalSlice O T a u)
    (hAfirst : ∀t : ℝ,A t∈range (normalSlice O T a))
    (hBsecond : ∀t : ℝ,B t∈range (normalSlice Q S b))
    (hAvel : ∀t : ℝ,mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A t (1:ℝ)≠0)
    (hBvel : ∀t : ℝ,mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) B t (1:ℝ)≠0) :
    ∃C : ActualCornerChart O T Q S a b (normalSlice O T a u),
      ∃ε : ℝ,0<ε ∧ ∃H : (ℝ×ℝ)→X,
        ∃hH : PrescribedPatchData O T Q S a b C A B ε H,
          ∃F : ContinuousNormalFrameOn H (openSquare ε),
            (∀(z : {z : ℝ×ℝ // z∈openSquare ε}) (i : Fin 2),
              F.vector z i=actualNormalVector O T Q S a b C A B H hH z i) ∧
            (∀z∈openSquare ε,HasActualPatchGermChart O T Q S a b C H (openSquare ε) z) ∧
            Topology.IsEmbedding (fun y : {y : ℝ×ℝ // y∈openSquare ε}=>H y.val) ∧
            (∀z∈openSquare ε,∃Ψ : OpenPartialHomeomorph X D4,
              H z∈Ψ.source ∧ Ψ (H z)=(z,0) ∧
              ContMDiffOn (𝓡∂ 4) 𝓘(ℝ,D4) ∞ Ψ Ψ.source ∧
              ContMDiffOn 𝓘(ℝ,D4) (𝓡∂ 4) ∞ Ψ.symm Ψ.target ∧
              (∀x∈Ψ.source,(Ψ x).2=0 ↔
                x∈range (fun y : {y : ℝ×ℝ // y∈openSquare ε}=>H y.val))) ∧
            ∀z : {z : ℝ×ℝ // z∈openSquare ε},
              HasCenteredFrameCoherentChart H (openSquare ε) F z := by
  obtain ⟨C,ε,hε,H,hH,F,hF,hG,hEmb,hPairs⟩ :=
    Poincare4D.WholeOpenCornerEmbedding.exists_actual_framed_whole_image_corner_charts
      O T Q S a b u v h ht A B hA hB hAinj hBinj hA0 hB0 hAfirst hBsecond hAvel hBvel
  refine ⟨C,ε,hε,H,hH,F,hF,hG,hEmb,hPairs,?_⟩
  intro z
  exact exists_centered_frame_coherent_chart O T Q S a b C A B hA hB hAinj hBinj
    hAfirst hBsecond hAvel hBvel hε H hH F hF z

end Poincare4D.CornerChartFrameCoherence
