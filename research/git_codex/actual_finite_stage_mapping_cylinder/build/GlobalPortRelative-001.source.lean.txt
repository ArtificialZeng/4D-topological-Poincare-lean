import GlobalPortRelativeTarget
import GlobalPortCylinder
import GlobalPortNegative

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualGlobalPortRay
open Set Metric Topology ContinuousMap
open DifferentialGeometry.Topology GlobalSelfPlumbing
open ActualReembeddingContract ActualStageSpineRelativeCollapse
open ActualGlobalPortNegativeNext
variable {n : ℕ} (sign : Fin n → Bool) (W R : Fin n → ℝ)
variable (hscope : ∀ k, univ ×ˢ closedBall (0:Plane) (W k) ⊆ originalOpenCoordinates sign k)
variable (hr : ∀ k, ExplicitFiniteGeneratorTubes.radius sign k < R k) (hRW : ∀ k, R k < W k)

/-- Claude's whole-face theorem applies to this SAME actual homeomorphism. -/
theorem globalHomeomorph_negative :
    globalHomeomorph sign W R hscope hr hRW '' expandedNegativeCylinder sign W R hscope hr hRW =
      negativeFace sign :=
  ActualGlobalPortNegativeProof.globalRealization_negative sign W R hscope hr hRW

theorem globalHomeomorph_negative_preimage :
    globalHomeomorph sign W R hscope hr hRW ⁻¹' negativeFace sign =
      expandedNegativeCylinder sign W R hscope hr hRW := by
  rw [← globalHomeomorph_negative sign W R hscope hr hRW]
  exact Set.preimage_image_eq _ (globalHomeomorph sign W R hscope hr hRW).injective

theorem relativeBlockCylinderTarget_holds : relativeBlockCylinderTarget := by
  intro n sign W R hscope hr hRW
  refine ⟨globalHomeomorph sign W R hscope hr hRW,fun _ => rfl,fun _ => rfl,
    globalRay_one sign W R hscope hr hRW,
    ActualGlobalPortNegativeProof.globalProjection_edge sign W R hscope hr hRW,
    globalHomeomorph_negative sign W R hscope hr hRW,
    globalHomeomorph_negative_preimage sign W R hscope hr hRW⟩

example : relativeBlockCylinderTarget := relativeBlockCylinderRaw relativeBlockCylinderTarget_holds
#print axioms relativeBlockCylinderTarget_holds
end Poincare4D.ActualGlobalPortRay
