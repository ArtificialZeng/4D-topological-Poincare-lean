import AnnularMajorantTarget

/-!
Statement-only R2 of the ideal handle reduction. The eighth premise of the old
frozen reduction is replaced; every other premise and the conclusion are kept.
Neither this reduction nor its annular premise is proved in this packet.
-/
set_option autoImplicit false
namespace Poincare4D.IdealHandleModel
open Poincare4D.IdealDesign
open Poincare4D.IdealWholeModel

/-- The application-specific annular construction replaces the single use of
general manifold MSP. Step 3 and all other frozen premises remain explicit. -/
def idealTheorem81ReductionR2Target : Prop :=
  idealStepThreeTarget → idealAmbientRelationTarget → idealAmbientLocalizationTarget →
    annularSaturationTarget → typeIIIFlatTarget → handleQuotientTopologyTarget →
    ambientManifoldTarget → annularMajorantTarget → majorantTransportTarget →
    annularCollarGluingTarget → singleFlatCellCompletionTarget → idealTheorem81Target

end Poincare4D.IdealHandleModel
