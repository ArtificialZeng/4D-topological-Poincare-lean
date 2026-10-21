import TargetActualFullProduct
import ActualMultiChildGluing

/-! The actual literal window product discharges the explicit geometric input
of the previously proved one-child and simultaneous finite-child comparisons.
This is a finite boundary result, not infinite Casson standardness or DET. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualFiniteFramedAssembly
open Set Metric Topology
open Poincare4D.ActualSignedRamifiedDesignBridge
open Poincare4D.ActualBoundaryPsi
open Poincare4D.ActualFilledCutBallBoundary
open Poincare4D.ActualCofaceSmallRadiusTransport
open Poincare4D.ActualBoundaryPsi.TargetWindowSignedQuadrantPasting
open Poincare4D.CassonDesignRealization.ArbitraryFinite (CompactHandle)

/-- The original actual one-child boundary identification, with its computed
longitude and normal gauge, has no remaining product hypothesis. -/
theorem actualBoundaryPsi_gauge (s : Bool) :
    ∃ ψ : actualBoundary s ≃ₜ BoundarySphere 1,
      (∀ a : FiniteKinkPorts.OuterTorus 1,
        ψ ⟨_, filledToSingle_outerIn_mem s a⟩ = parentOuter a) ∧
      (∀ a : Parameters,
        (ψ ⟨_, filledToSingle_coface_mem s a⟩ : CompactHandle 1) =
          cofaceParam 1 (signedTubeParam₀ (xor s true) (parameterGauge true s a))) :=
  exists_actual_boundary_psi_gauge s (actualFullProductExists s)

theorem actualCorrectedSignedFramedCheckpoint : CorrectedSignedFramedCheckpoint true :=
  corrected_signed_framed_checkpoint_of_product actualFullProductExists

/-- ONE boundary homeomorphism for every original child of the same finite
signed parent; the original complete parent torus is fixed pointwise. -/
theorem actualMultiChildFramed {n : ℕ} (sign : Fin n → Bool) :
    ActualMultiChildFramed.MultiChildFramedStatement sign (fun _ => true) sign :=
  ActualMultiChildFramed.multiChildFramed_of_product sign
    (fun k => actualFullProductExists (sign k))

theorem actualCorrectedMultiChildCheckpoint :
    ActualMultiChildFramed.CorrectedMultiChildCheckpoint :=
  ActualMultiChildFramed.correctedMultiChild_of_product actualFullProductExists

end Poincare4D.ActualFiniteFramedAssembly
