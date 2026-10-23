import TerminalNormalProductsAssembly
import TerminalOpenTubes

/-! All original normal products, with the exact boundary-tube input discharged. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualTerminalNormalProducts

theorem terminalNormalProductsTarget_holds : terminalNormalProductsTarget :=
  terminalNormalProducts_of_openTubes
    ActualTerminalOpenTubesProof.terminalOpenTubesTarget_holds

end Poincare4D.ActualTerminalNormalProducts
#print axioms Poincare4D.ActualTerminalNormalProducts.terminalNormalProductsTarget_holds
