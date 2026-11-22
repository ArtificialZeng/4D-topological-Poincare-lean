import R10FUnarySource
import R34Row3R2

set_option autoImplicit false
namespace Poincare4D.R10F.Unary

/-- The canonical R4 host satisfies the actual R3 Row 8 pinning premise. -/
theorem host_blockPin : Thm51Rows34.R2.BlockPin host := by
  intro d v
  exact SpinesR3Assembly.finiteSpines_block JointAssociation.unary 5 d v

end Poincare4D.R10F.Unary
