import ReembeddingCoreTarget
import ActualKinkyCornerCore
import Poincare4D.FiniteChildOuterCollar
import RelativeCylinderTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualCornerEdgeNDR
open ActualReembeddingContract RelativeMappingCylinderCollapse

/-- The original whole corner edge is an actual NDR pair, without an existence premise. -/
def actualCornerEdgeNDRTarget : Prop :=
  ∀ (n : ℕ) (sign : Fin n → Bool),
    Nonempty (NDRData (PositiveBoundary sign) (edge sign))

end Poincare4D.ActualCornerEdgeNDR
