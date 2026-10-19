import Poincare4D.PlumbingFrameTransport
import Poincare4D.NormalGraphCoreFrame
import Mathlib.Basic.Sign.Defs

/-! Compatibility of the actual plumbing-frame determinant sign with the
integer sign used by the reference local-degree theorem. -/
noncomputable section
set_option autoImplicit false

namespace Poincare4D.NormalFrameIndex
open KinkyPlumbing PlumbingFrameTransport NormalSectionLocalIndices

theorem frameSign_eq_sign_det (F : Ambient →L[ℝ] Ambient) :
    frameSign F = (SignType.sign F.toLinearMap.det : ℤ) := by
  simp only [frameSign, sign_apply]
  split_ifs <;> rfl

/-- The actual ordered graph/core frame has exactly the normal-derivative
index sign, in the already proved coherent physical chart orientation. -/
theorem graphFrame_sign (D : Plane →L[ℝ] Plane) :
    frameSign (graphFrame D) = (SignType.sign D.toLinearMap.det : ℤ) := by
  rw [frameSign_eq_sign_det, det_graphFrame]

end Poincare4D.NormalFrameIndex
