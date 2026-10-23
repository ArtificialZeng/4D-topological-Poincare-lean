import TwoBlockCollapseTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualTwoBlockRelativeCollapse
open DifferentialGeometry.Topology.Homotopy

def exactTwoBlockStatement : Prop :=
  ∀ (n m : ℕ) (sign : Fin n → Bool) (childSign : Fin m → Bool) (k : Fin n),
    Nonempty (StrongDeformationRetract (pairSpine sign childSign k))

example : exactTwoBlockStatement = actualTwoBlockRelativeCollapseTarget := rfl
end Poincare4D.ActualTwoBlockRelativeCollapse
