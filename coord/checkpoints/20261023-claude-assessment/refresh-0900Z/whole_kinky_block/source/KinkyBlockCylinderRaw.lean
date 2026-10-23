import KinkyBlockCylinderMain
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualKinkyBlockMappingCylinder
open ActualReembeddingContract

theorem raw_kinkyBlockMappingCylinderTarget :
  ∀ (n : ℕ) (sign : Fin n → Bool), Nonempty (BlockMappingCylinderPresentation sign) := by
  exact kinkyBlockMappingCylinderTarget_holds

end Poincare4D.ActualKinkyBlockMappingCylinder
#print axioms Poincare4D.ActualKinkyBlockMappingCylinder.raw_kinkyBlockMappingCylinderTarget
