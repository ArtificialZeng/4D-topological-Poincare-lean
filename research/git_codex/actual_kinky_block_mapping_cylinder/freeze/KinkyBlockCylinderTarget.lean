import ReembeddingCoreTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualKinkyBlockMappingCylinder
open ActualReembeddingContract

/-- Exact original p.379 topological prefix, with every actual relative field. -/
def kinkyBlockMappingCylinderTarget : Prop :=
  ∀ (n : ℕ) (sign : Fin n → Bool), Nonempty (BlockMappingCylinderPresentation sign)

example : kinkyBlockMappingCylinderTarget = actualBlockMappingCylinderTarget := rfl
end Poincare4D.ActualKinkyBlockMappingCylinder
