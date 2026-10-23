import CorrectedChildCollarCore
import CorrectedChildCollarRawType

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualCorrectedChildCollar
open Set Metric Topology Function
open GlobalSelfPlumbing (Plane normalRadius)
open FiniteKinkPorts (OuterTorus)
open unitInterval

theorem actualCorrectedChildCollarTarget_holds : actualCorrectedChildCollarTarget := by
  intro n sign
  exact ⟨correctedCollar sign,correctedCollar_apply sign,
    isClosedEmbedding_correctedCollar sign,correctedCollar_zero sign,
    isOpen_corrected_initial_image sign,isOpen_corrected_strict_image sign,
    strict_openEmbedding sign,correctedCollar_in_mark_iff sign⟩

/-- A genuine open neighborhood of every strict-normal original seam point,
with the full original corrected marking, not just the center circle. -/
theorem original_seam_open_neighborhood {n : ℕ} (sign : Fin n → Bool)
    (a : OuterTorus n) (ha : ‖(a.2 : Plane)‖ < normalRadius) :
    IsOpen (correctedCollar sign '' strictStrip n) ∧
    FiniteCorrectedOuterMark.correctedMark sign a ∈
      correctedCollar sign '' strictStrip n ∧
    IsOpenEmbedding (fun p : strictStrip n => correctedCollar sign p.val) := by
  refine ⟨isOpen_corrected_strict_image sign,?_,strict_openEmbedding sign⟩
  exact ⟨(a,0),⟨ha,by norm_num⟩,correctedCollar_zero sign a⟩

/-- Zero-kink case keeps every original normal parameter and is not excluded. -/
theorem zero_kink_collar_zero (sign : Fin 0 → Bool) (a : OuterTorus 0) :
    correctedCollar sign (a,0) = FiniteKinkPlumbing.outerMark sign a :=
  (correctedCollar_zero sign a).trans
    (FiniteCorrectedOuterMark.correctedMark_zero_kinks sign a)

/-- Every positive time is genuinely off the full original corrected seam. -/
theorem positive_time_away {n : ℕ} (sign : Fin n → Bool) (a : OuterTorus n)
    (t : I) (ht : 0 < t) :
    correctedCollar sign (a,t) ∉ range (FiniteCorrectedOuterMark.correctedMark sign) := by
  intro h
  exact (ne_of_gt ht) ((correctedCollar_in_mark_iff sign (a,t)).mp h)

end Poincare4D.ActualCorrectedChildCollar
