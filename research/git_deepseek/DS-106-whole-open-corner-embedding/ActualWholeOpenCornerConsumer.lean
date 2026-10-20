import WholeOpenCornerEmbedding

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

namespace Poincare4D.WholeOpenCornerEmbedding

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X]
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {r s : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
  (Q : Opens X)
  (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q)
  (a : NormalBall r) (b : NormalBall s)

/-- Mandatory actual two-tube consumer. The EXACT Codex0805 producer is
invoked once on the same literal two tubes, meeting, curves, endpoints,
memberships and nonzero velocities. Its `C`, positive `ε`, `H`, complete
`PrescribedPatchData` and whole-square derivative injectivity are all retained;
the only new conjunct is the generic whole-open-square `IsEmbedding`. -/
theorem exists_actual_two_tube_embedded_immersed_corner_patch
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
          Injective (mfderiv 𝓘(ℝ,ℝ×ℝ) (𝓡∂ 4) H z)) ∧
        Topology.IsEmbedding
          (fun z : {z : ℝ×ℝ // z∈openSquare ε} => H z.val) := by
  obtain ⟨C, ε, hε, H, hH, hderiv⟩ :=
    Poincare4D.PrescribedCornerImmersion.exists_actual_two_tube_immersed_prescribed_corner_patch
      O T Q S a b u v h ht A B hA hB hAinj hBinj hA0 hB0 hAfirst hBsecond
      hAvel hBvel
  exact ⟨C, ε, hε, H, hH, hderiv,
    prescribed_patch_isEmbedding O T Q S a b C A B hA hB hAinj hBinj
      hAfirst hBsecond hε H hH⟩

end Poincare4D.WholeOpenCornerEmbedding
