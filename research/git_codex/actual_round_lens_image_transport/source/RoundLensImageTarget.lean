import RoundTransportTarget
import RoundLensHomeomorph

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
namespace Poincare4D.ActualRoundLensImageTransport
open WholeWhitneyCollar ActualRoundLensSource ActualRoundMixedTransport
open ManifoldRelativeImmersion ActualCollarImmersionBridge

/-- Complete original boundary image. No injectivity or continuity of beta
is needed, and alpha is constrained only on the original closed unit disk. -/
def roundBoundaryImageTarget : Prop :=
  ∀ (X : Type) (β : ℂ → X) (α : ℂ → WholeWhitneyCollar.Plane),
    EqOn α roundLensFormula (closedBall (0:ℂ) 1) →
    roundDiskMap β α '' sphere (0:ℂ) 1 =
      β '' (planeCoordinates ⁻¹' frontier lens)

/-- Complete original interior image of the same beta and alpha. -/
def roundInteriorImageTarget : Prop :=
  ∀ (X : Type) (β : ℂ → X) (α : ℂ → WholeWhitneyCollar.Plane),
    EqOn α roundLensFormula (closedBall (0:ℂ) 1) →
    roundDiskMap β α '' ball (0:ℂ) 1 =
      β '' (planeCoordinates ⁻¹' interior lens)

end Poincare4D.ActualRoundLensImageTransport
