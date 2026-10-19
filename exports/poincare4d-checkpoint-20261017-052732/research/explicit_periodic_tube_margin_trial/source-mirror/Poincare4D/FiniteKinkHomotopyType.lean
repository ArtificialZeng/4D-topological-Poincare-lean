import Poincare4D.FiniteKinkCoreRange
import Poincare4D.FiniteKinkIntervalQuotient

/-! The entire actual finite-kink plumbing space has the constructed
n-pair interval quotient as its homotopy type, including n=0. -/
noncomputable section
set_option autoImplicit false

namespace Poincare4D.FiniteKinkHomotopyType
open ContinuousMap
variable {n : ℕ}

/-- Both stages are the proved homotopies on the actual quotient spaces. -/
def homotopyEquivPinchedInterval (sign : Fin n → Bool) :
    FiniteKinkPlumbing.Space sign ≃ₕ FiniteKinkCoreGraph.PinchedInterval n :=
  (FiniteKinkRetraction.homotopyEquivActualCore sign).trans
    (FiniteKinkCoreGraph.homotopyEquivPinchedInterval sign)

/-- The inverse has the actual core-disk formula on every representative. -/
theorem inverse_quotient_mk (sign : Fin n → Bool)
    (a : FiniteKinkCoreGraph.AxisInterval n) :
    (homotopyEquivPinchedInterval sign).invFun
      (Quotient.mk (FiniteKinkCoreGraph.intervalSetoid n) a) =
        FiniteKinkCore.coreDisk sign (FiniteKinkCoreGraph.axisInclusion n a) := rfl

end Poincare4D.FiniteKinkHomotopyType
