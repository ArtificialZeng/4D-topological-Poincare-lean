import HalfDiskSmoothExtensionConsumer
import RoundLensImageMain
import OriginalSingleClearingTarget
import Mathlib.Topology.OpenPartialHomeomorph.IsImage

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology Metric
open scoped Manifold ContDiff
namespace Poincare4D.ActualHalfDiskInteriorFrontier
open ActualHalfDiskLensCoordinates ActualHalfDiskSmoothDomainExtension
open ActualLensEdgeExchange WholeWhitneyCollar ActualRoundLensSource ActualRoundMixedTransport
open ManifoldRelativeImmersion ActualCollarImmersionBridge ActualRoundLensImageTransport
open ManifoldArcRealization.FiniteFamilyDiskClearing

/-- Exact interior and frontier images of the existing halfdisk and original
lens, including the actual globally smooth map built from the same beta. -/
def halfDiskInteriorFrontierTarget : Prop :=
  IsCompact upperHalfDisk ∧ IsClosed upperHalfDisk ∧
  frontier upperHalfDisk ⊆ sourceHalfPlane ∧
  originalCoordinates '' interior upperHalfDisk = interior lens ∧
  originalCoordinates '' frontier upperHalfDisk = frontier lens ∧
  ∀ (X : Type) (β : ℂ → X),
    globalHalfDiskMap β '' interior upperHalfDisk =
      β '' (planeCoordinates ⁻¹' interior lens) ∧
    globalHalfDiskMap β '' frontier upperHalfDisk =
      β '' (planeCoordinates ⁻¹' frontier lens)

/-- Transfer the fields of the already-produced clearing for the SAME given
f and g; no new clearing, original-sheet avoidance or embedding is assumed. -/
def halfDiskClearingTransportTarget : Prop :=
  ∀ (X Z : Type) [TopologicalSpace X] [TopologicalSpace Z]
    (f g : C(Z,X)) (β : ℂ → X) (α : ℂ → WholeWhitneyCollar.Plane),
    EqOn α roundLensFormula (closedBall (0:ℂ) 1) →
    Disjoint (range g) (roundDiskMap β α '' ball (0:ℂ) 1) →
    BoundaryAgreement f g (fun _ : Unit => roundDiskMap β α) →
    Disjoint (range g) (globalHalfDiskMap β '' interior upperHalfDisk) ∧
    (∀ x y, y ∈ globalHalfDiskMap β '' frontier upperHalfDisk → (g x = y ↔ f x = y)) ∧
    ∀ x, f x ∈ globalHalfDiskMap β '' frontier upperHalfDisk → g =ᶠ[𝓝 x] f

end Poincare4D.ActualHalfDiskInteriorFrontier
