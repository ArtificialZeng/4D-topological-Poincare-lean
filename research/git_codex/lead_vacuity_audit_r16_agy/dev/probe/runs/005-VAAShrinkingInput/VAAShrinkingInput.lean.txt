import Poincare4D.RelativeSphereShrinking

/-!
# VAA Shrinking Input Inhabitance

Confirms that the shrinking tool's input structure `Poincare4D.AdmissibleDiagram`
(`formal435/Poincare4D/AdmissibleDiagram.lean:26`) is inhabited (`Nonempty`).
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.VAA

open Set Poincare4D

/-- The shrinking tool's input `AdmissibleDiagram` is inhabited on `DiagramSphere`. -/
theorem admissibleDiagram_inhabited :
    Nonempty (AdmissibleDiagram DiagramSphere DiagramSphere DiagramSphere) :=
  ⟨AdmissibleDiagram.initial id continuous_id Function.surjective_id
    (by
      rw [AdmissibleDiagram.singularValues_id]
      exact fun _ hp => False.elim hp)
    (by
      rw [AdmissibleDiagram.singularValues_id]
      exact isNowhereDense_empty)⟩

end Poincare4D.VAA
