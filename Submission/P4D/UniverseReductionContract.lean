import Submission.P4D.Port436
import Mathlib.Topology.Bases
import Mathlib.Topology.Separation.Basic
import Mathlib.Topology.Instances.Shrink
import Mathlib.Logic.Small.Basic

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Typed obligations only. These are not proved theorems or axioms. -/
universe u
namespace DS065Contract
variable (X : Type u) [TopologicalSpace X] [T0Space X] [SecondCountableTopology X]
def SmallCheckpoint : Prop := Small.{0} X
def HomeomorphCheckpoint : Prop :=
  ∃ (Y : Type) (t : TopologicalSpace Y),
    Nonempty (@Homeomorph X Y inferInstance t)
#check SmallCheckpoint
#check HomeomorphCheckpoint
end DS065Contract
