import ActualBandParallelSlices
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

noncomputable section
set_option autoImplicit false
open Set Function Manifold
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualTubeParallelAmbientIsotopy
open ActualSmoothMorseNormalProducts

/-- A genuine fixed normal-plane cutoff, with room before the old tube boundary. -/
def normalBump (r : ℝ) (hr : 0 < r) : ContDiffBump (0 : E2) where
  rIn := r / 2
  rOut := 3*r/4
  rIn_pos := by linarith
  rIn_lt_rOut := by linarith

/-- The actual normal-plane vector field, not a desired flow or transport. -/
def normalPlaneField (r : ℝ) (hr : 0 < r) (a : E2) (x : E2) :
    TangentSpace 𝓘(ℝ,E2) x := normalBump r hr x • a

theorem normalPlaneField_contDiff (r : ℝ) (hr : 0 < r) (a : E2) :
    ContDiff ℝ ∞ (normalPlaneField r hr a) :=
  (normalBump r hr).contDiff.smul contDiff_const

theorem normalPlaneField_smooth (r : ℝ) (hr : 0 < r) (a : E2) :
    ContMDiff 𝓘(ℝ,E2) (𝓘(ℝ,E2)).tangent ∞
      (fun x => (⟨x,normalPlaneField r hr a x⟩ : TangentBundle 𝓘(ℝ,E2) E2)) :=
  contMDiff_vectorSpace_iff_contDiff.mpr (normalPlaneField_contDiff r hr a)

theorem normalPlaneField_eq_a (r : ℝ) (hr : 0 < r) (a x : E2)
    (hx : ‖x‖ ≤ r/2) : normalPlaneField r hr a x = a := by
  unfold normalPlaneField
  rw [(normalBump r hr).one_of_mem_closedBall]
  · exact one_smul ℝ a
  · simpa only [Metric.mem_closedBall,dist_zero_right,normalBump] using hx

theorem normalPlaneField_eq_zero (r : ℝ) (hr : 0 < r) (a x : E2)
    (hx : 3*r/4 ≤ ‖x‖) : normalPlaneField r hr a x = 0 := by
  unfold normalPlaneField
  rw [(normalBump r hr).zero_of_le_dist]
  · exact zero_smul ℝ a
  · simpa only [dist_zero_right,normalBump] using hx

theorem normalPlaneField_support_subset (r : ℝ) (hr : 0 < r) (a : E2) :
    tsupport (normalPlaneField r hr a) ⊆ Metric.closedBall 0 (3*r/4) := by
  apply closure_minimal
  · intro x hx
    rw [Metric.mem_closedBall,dist_zero_right]
    apply le_of_lt
    by_contra! hn
    exact hx (normalPlaneField_eq_zero r hr a x hn)
  · exact Metric.isClosed_closedBall

/-- Real compact support; no global compactness assumption on the plane. -/
theorem normalPlaneField_compactSupport (r : ℝ) (hr : 0 < r) (a : E2) :
    IsCompact (tsupport (normalPlaneField r hr a)) :=
  (isCompact_closedBall (0 : E2) (3*r/4)).of_isClosed_subset isClosed_closure
    (normalPlaneField_support_subset r hr a)

end Poincare4D.ActualTubeParallelAmbientIsotopy
