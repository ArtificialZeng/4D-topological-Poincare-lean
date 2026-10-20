import ActualIndexTwoCircleTube
import ClosedTubeComplementCoordinates
import ClosedTubeImages

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.NativeClosedTubeImage
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualCriticalSurgeryComplement ActualCriticalBeltBarrier ActualCriticalSafeSlab
open ActualSmoothMorseNormalProducts ActualGlobalCriticalSurgeryComplement
open ProperCobordism NativeComparisonTransport
open CodimThreeCircleComplement
open Poincare4D.ClosedTubeComplementCoordinates
open Poincare4D.ActualIndexTwoCircleTube
open Poincare4D.ActualLiteralCriticalTubeComplements

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ} {c : ℝ}
  (Dq : MorseChart 5 2 two_le_five c fiveModel g)

omit [T2Space P] in
/-- The generic closed tube image of the ORIGINAL attaching circle tube is
exactly the ORIGINAL closed attaching tube image, for every `s`. -/
theorem closedTubeSet_eq_closedAttachingTubeImage {s : ℝ}
    (hsr : s < handleRadius Dq) :
    closedTubeSet hsr (attachingCircleTubeOpen Dq) (attachingCircleTubeHomeomorph Dq) =
      closedAttachingTubeImage Dq s := by
  ext x
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨(closedNormalInclusion hsr w.1, circleCellBoundaryHomeomorph w.2), ?_, rfl⟩
    simpa only [closedNormalInclusion, Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right] using w.1.property
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨n, u⟩ := v
    let w0 : ClosedBall3 s := ⟨n.val, by
      simpa only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right] using hv⟩
    refine ⟨(w0, circleCellBoundaryHomeomorph.symm u), ?_⟩
    change (attachingCircleTubeHomeomorph Dq
      (closedNormalInclusion hsr w0, circleCellBoundaryHomeomorph.symm u)).val =
        attachingTubeMap Dq (n, u)
    rw [attachingCircleTubeHomeomorph_apply, circleCellBoundaryHomeomorph.apply_symm_apply]
    rw [show closedNormalInclusion hsr w0 = n from Subtype.ext rfl]

variable {ρ : ℝ}

/-- At the literal radius `ρ/2` the generic closed tube is exactly the ORIGINAL
closed attaching tube, so their exteriors are the same set. -/
theorem closedTubeExterior_eq_incomingTubeComplement_of_lt
    (hsr : ρ/2 < handleRadius Dq) :
    (closedTubeExterior hsr (attachingCircleTubeOpen Dq)
      (attachingCircleTubeHomeomorph Dq) : Set (AttachingLevel Dq)) =
      incomingTubeComplement Dq (ρ := ρ) := by
  ext x
  change (x ∉ closedTubeSet hsr (attachingCircleTubeOpen Dq)
      (attachingCircleTubeHomeomorph Dq)) ↔
    x ∉ closedAttachingTubeImage Dq (ρ/2)
  rw [closedTubeSet_eq_closedAttachingTubeImage (Dq := Dq) hsr]

/-- The exact `ρ/2` corollary under the genuine endpoint hypotheses. -/
theorem closedTubeExterior_eq_incomingTubeComplement
    (hρ : 0 < ρ) (hρr : ρ < handleRadius Dq) :
    (closedTubeExterior (show ρ/2 < handleRadius Dq by linarith)
      (attachingCircleTubeOpen Dq) (attachingCircleTubeHomeomorph Dq) :
      Set (AttachingLevel Dq)) =
      incomingTubeComplement Dq (ρ := ρ) :=
  closedTubeExterior_eq_incomingTubeComplement_of_lt Dq
    (show ρ/2 < handleRadius Dq by linarith)

/-- The point-preserving homeomorphism between the generic closed-tube exterior
subtype and the ORIGINAL literal incoming complement subtype. -/
def exteriorIncomingHomeomorph
    (hρ : 0 < ρ) (hρr : ρ < handleRadius Dq) :
    (closedTubeExterior (show ρ/2 < handleRadius Dq by linarith)
      (attachingCircleTubeOpen Dq) (attachingCircleTubeHomeomorph Dq) :
      Set (AttachingLevel Dq)) ≃ₜ incomingTubeComplement Dq (ρ := ρ) :=
  Homeomorph.setCongr (closedTubeExterior_eq_incomingTubeComplement Dq hρ hρr)

theorem exteriorIncomingHomeomorph_apply
    (hρ : 0 < ρ) (hρr : ρ < handleRadius Dq)
    (x : (closedTubeExterior (show ρ/2 < handleRadius Dq by linarith)
      (attachingCircleTubeOpen Dq) (attachingCircleTubeHomeomorph Dq) :
      Set (AttachingLevel Dq))) :
    (exteriorIncomingHomeomorph Dq hρ hρr x).val = x.val := rfl

end Poincare4D.NativeClosedTubeImage
