import NativeClosedTubeImage
import ClosedTubeExteriorPi1
import CanonicalLiteralOpens

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.NativeLiteralComplementPi1
open DifferentialGeometry.Topology DifferentialGeometry.Topology.VanKampen
open DifferentialGeometry.Topology.Morse DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualCriticalSurgeryComplement ActualCriticalBeltBarrier ActualCriticalSafeSlab
open ActualSmoothMorseNormalProducts ActualGlobalCriticalSurgeryComplement
open ProperCobordism NativeComparisonTransport
open CodimThreeCircleComplement
open Poincare4D.ClosedTubeComplementCoordinates
open Poincare4D.ClosedTubeExteriorPi1
open Poincare4D.NativeClosedTubeImage
open Poincare4D.ActualIndexTwoCircleTube
open Poincare4D.ActualLiteralCriticalTubeComplements
open Poincare4D.ActualSmoothLiteralCriticalComplement

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ} {c : ℝ}
  (Dq : MorseChart 5 2 two_le_five c fiveModel g)
variable {ρ : ℝ}

/-- The literal incoming tube complement inherits path connectedness from the
ORIGINAL lower full level.  The generic closed-tube exterior at `s = ρ/2` is
identified with the literal complement by DS111's point-preserving
homeomorphism. -/
theorem incomingTubeComplement_pathConnected
    (hρ : 0 < ρ) (hρr : ρ < handleRadius Dq)
    [PathConnectedSpace (AttachingLevel Dq)] :
    PathConnectedSpace (incomingTubeComplement Dq (ρ := ρ)) := by
  let : PathConnectedSpace (closedTubeExterior
      (show ρ/2 < handleRadius Dq by linarith)
      (attachingCircleTubeOpen Dq) (attachingCircleTubeHomeomorph Dq) :
      Set (AttachingLevel Dq)) :=
    closedTubeExterior_pathConnected (s := ρ/2)
      (show 0 ≤ ρ/2 by linarith)
      (show ρ/2 < handleRadius Dq by linarith)
      (attachingCircleTubeOpen Dq) (attachingCircleTubeHomeomorph Dq)
  exact (exteriorIncomingHomeomorph Dq hρ hρr).pathConnectedSpace

/-- The literal incoming tube complement inherits simple connectedness from
the ORIGINAL lower full level.  No substitute space and no desired
simple-connectivity certificate enter the proof. -/
theorem incomingTubeComplement_simplyConnected
    (hρ : 0 < ρ) (hρr : ρ < handleRadius Dq)
    [SimplyConnectedSpace (AttachingLevel Dq)] :
    SimplyConnectedSpace (incomingTubeComplement Dq (ρ := ρ)) := by
  let : SimplyConnectedSpace (closedTubeExterior
      (show ρ/2 < handleRadius Dq by linarith)
      (attachingCircleTubeOpen Dq) (attachingCircleTubeHomeomorph Dq) :
      Set (AttachingLevel Dq)) :=
    closedTubeExterior_simplyConnected (s := ρ/2)
      (show 0 ≤ ρ/2 by linarith)
      (show ρ/2 < handleRadius Dq by linarith)
      (attachingCircleTubeOpen Dq) (attachingCircleTubeHomeomorph Dq)
  exact (exteriorIncomingHomeomorph Dq hρ hρr).symm.toHomotopyEquiv.simplyConnectedSpace

/-- The ACTUAL inclusion of the literal incoming tube complement into the
ORIGINAL lower full level is bijective on fundamental groups at every actual
basepoint.  The whole forall predicate is transported across DS111's literal
set equality, avoiding a dependent basepoint rewrite. -/
theorem incomingTubeComplement_inclusion_bijective
    (hρ : 0 < ρ) (hρr : ρ < handleRadius Dq)
    [PathConnectedSpace (AttachingLevel Dq)]
    (x : incomingTubeComplement Dq (ρ := ρ)) :
    Bijective (FundamentalGroup.map
      (subsetToAmbient (incomingTubeComplement Dq (ρ := ρ))) x) := by
  have h : (fun S : Set (AttachingLevel Dq) =>
      ∀ x : S, Bijective (FundamentalGroup.map (subsetToAmbient S) x))
      ((closedTubeExterior
        (show ρ/2 < handleRadius Dq by linarith)
        (attachingCircleTubeOpen Dq) (attachingCircleTubeHomeomorph Dq) :
        Set (AttachingLevel Dq))) :=
    closedTubeExterior_inclusion_bijective (s := ρ/2)
      (show 0 ≤ ρ/2 by linarith)
      (show ρ/2 < handleRadius Dq by linarith)
      (attachingCircleTubeOpen Dq) (attachingCircleTubeHomeomorph Dq)
  have hset : ((closedTubeExterior
        (show ρ/2 < handleRadius Dq by linarith)
        (attachingCircleTubeOpen Dq) (attachingCircleTubeHomeomorph Dq) :
        Set (AttachingLevel Dq))) =
      incomingTubeComplement Dq (ρ := ρ) :=
    closedTubeExterior_eq_incomingTubeComplement Dq hρ hρr
  exact (hset ▸ h) x

/-- The bundled literal open complement consumed by the actual upper-level
proof has exactly the upstream simple-connectivity type.  The only change is
the inherited `Opens` bundle and the definitional equality of the attaching
level with the original lower full level. -/
theorem incomingLiteralOpen_simplyConnected
    (hρ : 0 < ρ) (hρr : ρ < handleRadius Dq)
    [SimplyConnectedSpace (AttachingLevel Dq)] :
    SimplyConnectedSpace (incomingLiteralOpen hρ hρr) := by
  change SimplyConnectedSpace (incomingTubeComplement Dq (ρ := ρ))
  exact incomingTubeComplement_simplyConnected (Dq := Dq) (ρ := ρ) hρ hρr

end Poincare4D.NativeLiteralComplementPi1
