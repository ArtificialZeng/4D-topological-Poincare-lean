import RawGenericDiskInsertionConsumer
import RawWholeCollarInsertionConsumer

set_option autoImplicit false
namespace Poincare4D.CollarFillingInsertion
universe u

/-- The genuine generic pasting result and its exact original C3 consumer.
The whole collar remains an honest upstream input, not a claimed producer. -/
theorem collarFillingInsertionFinal :
    genericDiskInsertionTarget.{u} ∧ wholeCollarInsertionTarget :=
  ⟨genericDiskInsertionTarget_holds,wholeCollarInsertionTarget_holds⟩

end Poincare4D.CollarFillingInsertion
#print axioms Poincare4D.CollarFillingInsertion.collarFillingInsertionFinal
