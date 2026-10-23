import MultiportAnnularTarget
import MultiportNDRGeometry

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualMultiportAnnularProof
open Set Metric Topology DifferentialGeometry.Topology
open GlobalSelfPlumbing (Plane)
open ActualStageSpineRelativeCollapse (TubeCoordinates widePositiveChart originalOpenCoordinates
  isOpenEmbedding_widePositiveChart widePositiveChart_restrict exists_original_larger_radius)
open Poincare4D.ActualMultiportAnnularNext

example {n : ℕ} (sign : Fin n → Bool) : T2Space (ActualReembeddingContract.PositiveBoundary sign) := inferInstance
example : CompactSpace (loopCircle × (sphere (0 : Plane) 1 × unitInterval)) := inferInstance

section
variable {n : ℕ} (sign : Fin n → Bool) (W R : Fin n → ℝ)
  (hscope : ∀ k, univ ×ˢ closedBall (0 : Plane) (W k) ⊆ originalOpenCoordinates sign k)

theorem originalTube_eq_chart (k : Fin n) (hrW : ExplicitFiniteGeneratorTubes.radius sign k < W k)
    (z : loopCircle) (w : closedBall (0 : Plane) (ExplicitFiniteGeneratorTubes.radius sign k)) :
    ActualAttachingCoreNDR.originalPositiveTube sign k (z,w) =
      widePositiveChart sign k (W k) (hscope k)
        (z,⟨w.val,mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp w.2).trans_lt hrW)⟩) :=
  Subtype.ext (widePositiveChart_restrict sign k (W k) (hscope k) hrW z w).symm

/-- `inner k` is the expanded chart's open `r_k`-disk (the original tube IS the chart there). -/
theorem inner_eq (k : Fin n) (hrW : ExplicitFiniteGeneratorTubes.radius sign k < W k) :
    inner sign k = widePositiveChart sign k (W k) (hscope k) ''
      {p : TubeCoordinates (W k) | ‖(p.2 : Plane)‖ < ExplicitFiniteGeneratorTubes.radius sign k} := by
  ext x
  constructor
  · rintro ⟨⟨z,w⟩,hw,rfl⟩
    exact ⟨_,hw,(originalTube_eq_chart sign W hscope k hrW z w).symm⟩
  · rintro ⟨⟨z,w⟩,hw,rfl⟩
    exact ⟨(z,⟨w.val,mem_closedBall_zero_iff.mpr (le_of_lt hw)⟩),hw,
      originalTube_eq_chart sign W hscope k hrW z _⟩

theorem isOpen_normLT (W' c : ℝ) : IsOpen {p : TubeCoordinates W' | ‖(p.2 : Plane)‖ < c} :=
  isOpen_lt (continuous_norm.comp (continuous_subtype_val.comp continuous_snd)) continuous_const

end

end Poincare4D.ActualMultiportAnnularProof
