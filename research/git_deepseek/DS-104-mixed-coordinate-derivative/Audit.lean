import MixedCoordinateDerivative
import Lean

/-!
Audit of every declaration owned by the module `MixedCoordinateDerivative`.

The audit enumerates the module's constant data (ordinary and generated
auxiliary names) from the imported environment, rejects own axioms, unsafe,
partial or `implementedBy` declarations, and checks that the transitive axiom
closure of every owned declaration is contained in
`{propext, Classical.choice, Quot.sound}` and does not contain `sorryAx`.
-/

open Lean

namespace Poincare4D.MixedCoordinateDerivative

run_cmd do
  let env ← getEnv
  let moduleName : Name := `MixedCoordinateDerivative
  let mut owned : Array Name := #[]
  for (m, d) in env.header.moduleNames.toList.zip env.header.moduleData.toList do
    if m == moduleName then
      owned := owned ++ d.constNames ++ d.extraConstNames
  if owned.isEmpty then
    throwError "audit: no declarations owned by {moduleName}"
  unless owned.contains ``mixed_fderiv_injective do
    throwError "audit: expected theorem mixed_fderiv_injective is not owned by {moduleName}"
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for n in owned do
    -- Reject declarations which are not plain safe theorems.
    match env.constants.find? n with
    | none => throwError "audit: no constant info for owned declaration {n}"
    | some (.axiomInfo _) =>
        throwError "audit: owned axiom declaration {n}"
    | some (.defnInfo v) =>
        if v.safety != .safe then
          throwError "audit: unsafe/partial definition {n} (safety {repr v.safety})"
    | some (.opaqueInfo _) =>
        throwError "audit: opaque declaration {n}"
    | some (.thmInfo _) => pure ()
    | some (.quotInfo _) => pure ()
    | some (.inductInfo _) => pure ()
    | some (.ctorInfo _) => pure ()
    | some (.recInfo _) => pure ()
    -- Reject compiler implementations attached via `implementedBy`.
    if let some impl := Lean.Compiler.getImplementedBy? env n then
      throwError "audit: implementedBy {impl} on {n}"
    -- Axiom closure: only the three standard axioms, and no sorry.
    let axs ← Lean.collectAxioms n
    for a in axs do
      if a == ``sorryAx then
        throwError "audit: {n} depends on sorryAx"
      unless allowed.contains a do
        throwError "audit: {n} depends on nonstandard axiom {a}"
    logInfo m!"audit: {n} OK; axioms = {axs.toList}"
  logInfo m!"AUDIT OK: {owned.size} owned declarations audited for {moduleName}; \
    every declaration is safe, non-partial, not implementedBy, not an own axiom, \
    and uses only propext / Classical.choice / Quot.sound (no sorryAx)"

#print axioms mixed_fderiv_injective

end Poincare4D.MixedCoordinateDerivative
