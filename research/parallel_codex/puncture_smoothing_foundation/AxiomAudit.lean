import ActualSmoothingConsumer
import Lean.Util.CollectAxioms

open Lean Elab Command

/-! Check every declaration under the new namespace, including generated
structure declarations. No axioms outside the standard three are allowed. -/
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  for (name, _) in env.constants.toList do
    if (`PunctureSmoothing).isPrefixOf name then
      let axioms ← collectAxioms name
      let unexpected := axioms.filter fun a =>
        a != `propext && a != `Classical.choice && a != `Quot.sound
      if !unexpected.isEmpty then
        throwError "Unexpected axioms in {name}: {unexpected}"
      logInfo m!"AUDIT|{name}|{axioms}"
      count := count + 1
  logInfo m!"AUDIT_COUNT|{count}"

#print axioms PunctureSmoothing.tangentMicrobundle
#print axioms PunctureSmoothing.actualPunctureTangent
#print axioms PunctureSmoothing.euclidean4_tangent_isTrivial
#print axioms PunctureSmoothing.actualPuncture_noncompact
#print axioms PunctureSmoothing.exists_actual_puncture_smoothing_of_microbundle_inputs
#print axioms PunctureSmoothing.poincare_of_actual_tangent_inputs_and_bare_proper_product
