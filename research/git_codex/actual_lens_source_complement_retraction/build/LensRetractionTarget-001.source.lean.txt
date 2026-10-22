import SourceCore
import ThreeSideFrameCore
import PrescribedRelativeEulerTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualLensSourceComplementRetraction
open Set Topology
open ActualWholeWhitneyBoundarySection ActualPrescribedFramingConsumerSpec
open ActualGlobalBoundaryTwistInsertion

/-- The actual unchanged part of the SAME original complex lens. -/
def OriginalComplement (τ ε : ℝ) : Set complexLens :=
  {z | z.val ∉ relativePatchInterior τ ε}

/-- The containment premise is an actual output of native fittingData,
not an extension, frame, or retraction hypothesis. -/
def lensComplementRetractionTarget : Prop :=
  ∀ (τ ε : ℝ), 0 < ε →
    (∀ q ∈ ClosedBoundaryTwistPatch.rectangle, sourceMap τ ε q ∈ complexLens) →
    ∃ R : complexLens → OriginalComplement τ ε,
      Continuous R ∧ ∀ z : OriginalComplement τ ε, R z.val = z

end Poincare4D.ActualLensSourceComplementRetraction
#print axioms Poincare4D.ActualLensSourceComplementRetraction.lensComplementRetractionTarget
