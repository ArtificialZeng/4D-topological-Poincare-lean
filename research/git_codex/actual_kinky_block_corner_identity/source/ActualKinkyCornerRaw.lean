import ActualKinkyCornerCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualKinkyBlockCorner
open Set

theorem actual_original_kinky_block_corner (n : ℕ) (sign : Fin n → Bool) :
    closure (FiniteKinkBoundary.boundarySet sign \
      range (FiniteCorrectedOuterMark.correctedMark sign)) ∩
      range (FiniteCorrectedOuterMark.correctedMark sign) =
      FiniteCorrectedOuterMark.correctedMark sign '' FiniteCorrectedOuterMark.torusBoundary n :=
  actualKinkyCornerTarget_holds n sign

end Poincare4D.ActualKinkyBlockCorner
