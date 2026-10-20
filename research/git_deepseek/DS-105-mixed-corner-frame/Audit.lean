import MixedCornerFrame
import Lean

/-!
Audit of every declaration owned by `MixedCornerFrame`, including private and
compiler-generated auxiliary names. It rejects own axioms, unsafe/partial
definitions and `implementedBy`, and checks each declaration's transitive axiom
closure against `{propext, Classical.choice, Quot.sound}`.
-/

open Lean

namespace Poincare4D.MixedCornerFrame

run_cmd do
  let env ← getEnv
  let moduleName : Name := `MixedCornerFrame
  let mut owned : Array Name := #[]
  for (m, d) in env.header.moduleNames.toList.zip env.header.moduleData.toList do
    if m == moduleName then
      owned := owned ++ d.constNames ++ d.extraConstNames
  if owned.isEmpty then
    throwError "audit: no declarations owned by {moduleName}"
  unless owned.contains ``exists_mixed_frame_equiv do
    throwError "audit: expected theorem exists_mixed_frame_equiv is not owned by {moduleName}"
  unless owned.contains ``quarterTurn_apply_zero do
    throwError "audit: expected quarterTurn_apply_zero is not owned by {moduleName}"
  unless owned.contains ``quarterTurn_apply_one do
    throwError "audit: expected quarterTurn_apply_one is not owned by {moduleName}"

  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut collected : Array Name := #[]
  for n in owned do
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
    if let some impl := Lean.Compiler.getImplementedBy? env n then
      throwError "audit: implementedBy {impl} on {n}"
    let axs ← Lean.collectAxioms n
    for a in axs do
      if a == ``sorryAx then
        throwError "audit: {n} depends on a forbidden placeholder axiom"
      unless allowed.contains a do
        throwError "audit: {n} depends on nonstandard axiom {a}"
      unless collected.contains a do
        collected := collected.push a
    logInfo m!"audit: {n} OK; axioms = {axs.toList}"
  logInfo m!"AUDIT OK: {owned.size} owned declarations audited for {moduleName}; \
    every declaration is safe, non-partial, not implementedBy, not an own axiom, \
    and uses only the allowed standard axioms. Collected allowed axioms = {collected.toList}"

end Poincare4D.MixedCornerFrame
