import OriginalSignedMatrixLiteral

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalSignedMatrix

theorem originalSignedMatrix_full_expansion :
    originalSignedMatrixTarget ↔ originalSignedMatrixLiteral := Iff.rfl

#print axioms originalSignedMatrix_full_expansion
end Poincare4D.ActualOriginalSignedMatrix
