import EdgeNormalTangency

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
open DifferentialGeometry.Topology
open Poincare4D.ActualSmoothMorseNormalProducts
open Poincare4D.NormalTubeParallelTransversality
open Poincare4D.TransverseSphereIntersections
open Poincare4D.ActualTransverseSphereCornerChart
open Poincare4D.PrescribedLocalCornerPatch
open Poincare4D.PrescribedCornerImmersion
open Poincare4D.PrescribedCornerNormalFrame
open Poincare4D.CornerSphereTangency

namespace Poincare4D.PrescribedEdgeNormalTangency

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X]
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {r s : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
  (Q : Opens X)
  (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q)
  (a : NormalBall r) (b : NormalBall s)

/-- The SAME actual two-tube corner normal frame produced once from the original
telescope, now with both original-sphere edge tangency statements on the SAME
`F`, the SAME `C`, `ε`, `H`, `hH`, and the literal `F.vector` normals.  The first
edge uses normal index `1`; the second edge uses normal index `0`.  No prescribed
boundary framing, global Whitney framing, disk embedding, Whitney move, or
2/3-handle cancellation is asserted. -/
theorem exists_actual_two_tube_edge_tangent_normal_frame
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
            (∀(z : {z : ℝ×ℝ // z∈openSquare ε}) (i : Fin 2),
              F.vector z i=actualNormalVector O T Q S a b C A B H hH z i) ∧
            (∀(z : {z : ℝ×ℝ // z∈openSquare ε}), z.val.2=0 →
              ∃u' : CellBoundary 3,
              ∃hu : normalSlice O T a u'=H z.val,
              ∃w : TangentSpace 𝓘(ℝ,E2) u',
                (hu ▸ (mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) (normalSlice O T a) u' w)) =
                  F.vector z (1:Fin 2)) ∧
            (∀(z : {z : ℝ×ℝ // z∈openSquare ε}), z.val.1=0 →
              ∃u' : CellBoundary 3,
              ∃hu : normalSlice Q S b u'=H z.val,
              ∃w : TangentSpace 𝓘(ℝ,E2) u',
                (hu ▸ (mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) (normalSlice Q S b) u' w)) =
                  F.vector z (0:Fin 2)) := by
  obtain ⟨C,ε,hε,H,hH,F,hF⟩ :=
    exists_actual_two_tube_prescribed_corner_normal_frame
      O T Q S a b u v h ht A B hA hB hAinj hBinj hA0 hB0 hAfirst hBsecond hAvel hBvel
  refine ⟨C,ε,hε,H,hH,F,hF,?_,?_⟩
  · intro z hz
    obtain ⟨u',hu,w,hw⟩ :=
      actualNormalVector_first_edge_tangent O T Q S a b C A B H hH z hz
    refine ⟨u',hu,w,?_⟩
    rw [hF z (1:Fin 2)]
    exact hw
  · intro z hz
    obtain ⟨u',hu,w,hw⟩ :=
      actualNormalVector_second_edge_tangent O T Q S a b C A B H hH z hz
    refine ⟨u',hu,w,?_⟩
    rw [hF z (0:Fin 2)]
    exact hw

end Poincare4D.PrescribedEdgeNormalTangency
