import NativeInteriorWorkingCore
import SourceSaturationTarget
import RoundTransportGeometry
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Filter Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeInteriorWorkingRegion

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold JFour ∞ X]

/-- Compact-disk interiority gives an ACTUAL larger original source ball;
the whole old complex source is never assumed interior-valued. -/
theorem native_disk_interior_radius (δ : ℂ → X) (hδ : Continuous δ)
    (hint : ∀ z ∈ closedBall (0 : ℂ) 1, JFour.IsInteriorPoint (δ z)) :
    ∃ R : ℝ, 1 < R ∧ ∀ z ∈ ball (0 : ℂ) R, JFour.IsInteriorPoint (δ z) := by
  have ho : IsOpen (δ ⁻¹' (nativeInteriorOpen X : Set X)) :=
    (nativeInteriorOpen X).isOpen.preimage hδ
  obtain ⟨ε, hε, hsub⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open ho hint
  rw [thickening_closedBall hε (by norm_num) (0 : ℂ)] at hsub
  refine ⟨1 + ε, by linarith, ?_⟩
  intro z hz
  apply hsub
  simpa only [add_comm] using hz

/-- Exact original beta/round-source application: the original whole-lens
field supplies every point of the CLOSED unit disk, including its corners. -/
theorem original_round_disk_interior
    (β : ℂ → X)
    (hint : ∀ z ∈ ActualCollarImmersionBridge.planeCoordinates ⁻¹' WholeWhitneyCollar.lens,
      JFour.IsInteriorPoint (β z))
    (h : (closedBall (0 : ℂ) 1) ≃ₜ WholeWhitneyCollar.Lens)
    (hh : ∀ z, (h z).val = ActualRoundLensSource.roundLensFormula z.val)
    (α : ℂ → WholeWhitneyCollar.Plane)
    (hα : EqOn α ActualRoundLensSource.roundLensFormula (closedBall (0 : ℂ) 1)) :
    ∀ z ∈ closedBall (0 : ℂ) 1,
      JFour.IsInteriorPoint (ActualRoundMixedTransport.roundDiskMap β α z) := by
  intro z hz
  exact hint _ (ActualRoundMixedTransport.source_mem h hh α hα z hz)

/-- Saturation does not introduce new preimages of an exceptional parameter
contained in the original unit disk. Global injectivity of sigma is unnecessary. -/
theorem saturation_preimage_exceptional (σ : ℂ → ℂ) (ε : ℝ) (hε : 0 < ε)
    (hid : EqOn σ id (ball (0 : ℂ) (1 + ε)))
    (hout : ∀ z : ℂ, 1 < ‖z‖ → 1 < ‖σ z‖)
    (E : Set ℂ) (hE : E ⊆ closedBall (0 : ℂ) 1) : σ ⁻¹' E = E := by
  ext z
  by_cases hz : ‖z‖ ≤ 1
  · have heq : σ z = z := hid (mem_ball_zero_iff.mpr (lt_of_le_of_lt hz (by linarith)))
    simp only [mem_preimage, heq]
  · have hz' : 1 < ‖z‖ := lt_of_not_ge hz
    have hnot : σ z ∉ E := fun h => (not_lt_of_ge (mem_closedBall_zero_iff.mp (hE h))) (hout z hz')
    have hnot' : z ∉ E := fun h => hz (mem_closedBall_zero_iff.mp (hE h))
    simp only [mem_preimage, hnot, hnot']

#print axioms native_disk_interior_radius
#print axioms original_round_disk_interior
#print axioms saturation_preimage_exceptional
end Poincare4D.NativeInteriorWorkingRegion
