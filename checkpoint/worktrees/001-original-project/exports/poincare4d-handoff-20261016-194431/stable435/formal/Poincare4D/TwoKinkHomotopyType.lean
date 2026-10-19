import Poincare4D.TwoKinkRetraction
import Poincare4D.TwoKinkIntervalQuotient

/-! The homotopy type of the entire actual two-kink plumbing space,
with an explicit formula for the inverse on quotient representatives. -/
noncomputable section
set_option autoImplicit false

namespace Poincare4D.TwoKinkHomotopyType

open ContinuousMap

/-- Both homotopies are constructed on the actual quotient spaces. -/
def homotopyEquivPinchedInterval (sign : Bool → Bool) :
    TwoKinkPlumbing.Space sign ≃ₕ TwoKinkCoreGraph.PinchedInterval :=
  (TwoKinkRetraction.homotopyEquivActualCore sign).trans
    (TwoKinkCoreGraph.homotopyEquivPinchedInterval sign)

/-- The inverse is the actual core disk on the real interval, rather than
an unspecified map from an abstract graph. -/
theorem inverse_quotient_mk (sign : Bool → Bool) (a : TwoKinkCoreGraph.AxisInterval) :
    (homotopyEquivPinchedInterval sign).invFun
      (Quotient.mk TwoKinkCoreGraph.intervalSetoid a) =
        TwoKinkCore.coreDisk sign (TwoKinkCoreGraph.axisInclusion a) := rfl

end Poincare4D.TwoKinkHomotopyType
