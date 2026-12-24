import Submission.P4D.Port436
import Submission.P4D.ActualPunctureSmoothing

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section

/-! Precise transport obligation, no axiom or proof supplied. -/
universe u v
open Poincare4D
open scoped Manifold ContDiff
namespace DS066Contract
def TransportCheckpoint
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace Euclidean4 Y] [IsManifold 𝓘(ℝ, Euclidean4) ∞ Y]
    (_e : X ≃ₜ Y) : Prop :=
  ∃ atlas : ChartedSpace Euclidean4 X,
    let : ChartedSpace Euclidean4 X := atlas
    IsManifold 𝓘(ℝ, Euclidean4) ∞ X
#check TransportCheckpoint
end DS066Contract
