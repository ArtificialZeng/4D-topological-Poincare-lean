import LocalParameterMeetings
import PairedDerivativeEquiv

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped Manifold ContDiff Classical

namespace Poincare4D.TransverseSphereIntersections
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts OriginalSmoothSphereTubes

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X]

/-- The actual complementary tangent ranges, with equality-certified common
fiber, force the genuine paired-coordinate derivative to be invertible.
The linear equivalence is the independently produced DeepSeek DS089 result. -/
theorem meetingDifference_derivative_invertible
    (e f : CellBoundary 3→X)
    (he : ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ e)
    (hf : ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ f)
    (Ce : ContinuousNormalFrame e) (Cf : ContinuousNormalFrame f)
    (u v : CellBoundary 3) (h : e u=f v) (ht : MeetTransverseAt e f u v h) :
    (fderiv ℝ (meetingDifference e f u v)
      (extChartAt 𝓘(ℝ,E2) u u,extChartAt 𝓘(ℝ,E2) v v)).IsInvertible := by
  let p := (extChartAt 𝓘(ℝ,E2) u u,extChartAt 𝓘(ℝ,E2) v v)
  let a := writtenInExtChartAt 𝓘(ℝ,E2) (𝓡∂ 4) u e
  let b := writtenInExtChartAt 𝓘(ℝ,E2) (𝓡∂ 4) v f
  let A := fderiv ℝ a p.1
  let B := fderiv ℝ b p.2
  obtain ⟨hA,hB,hAB⟩ := transverse_written_derivatives e f he hf Ce Cf u v h ht
  let D := pairedDerivativeEquiv A B hA hB hAB
  have ha : HasFDerivAt a A p.1 :=
    ((written_sphere_contDiffAt e he u).differentiableAt (by simp)).hasFDerivAt
  have hb : HasFDerivAt b B p.2 :=
    ((written_sphere_contDiffAt f hf v).differentiableAt (by simp)).hasFDerivAt
  have hder : HasFDerivAt (meetingDifference e f u v) (pairedDerivative A B) p :=
    (ha.comp p hasFDerivAt_fst).sub (hb.comp p hasFDerivAt_snd)
  refine ⟨D,?_⟩
  calc
    (D : E2×E2→L[ℝ] EuclideanSpace ℝ (Fin 4))=pairedDerivative A B := by
      apply ContinuousLinearMap.ext
      intro z
      exact pairedDerivativeEquiv_apply A B hA hB hAB z
    _=fderiv ℝ (meetingDifference e f u v) p := hder.fderiv.symm

/-- Actual local uniqueness of transverse meetings. The hypotheses contain
neither isolatedness nor finiteness nor an already invertible paired map. -/
theorem local_unique_transverse_meeting
    (e f : CellBoundary 3→X)
    (he : ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ e)
    (hf : ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ f)
    (Ce : ContinuousNormalFrame e) (Cf : ContinuousNormalFrame f)
    (u v : CellBoundary 3) (h : e u=f v) (ht : MeetTransverseAt e f u v h) :
    ∃V : Set (CellBoundary 3×CellBoundary 3), V∈𝓝 (u,v) ∧
      ∀q∈V, e q.1=f q.2→q=(u,v) :=
  local_unique_meeting_of_written_difference e f he hf u v h
    (meetingDifference_derivative_invertible e f he hf Ce Cf u v h ht)

end Poincare4D.TransverseSphereIntersections
