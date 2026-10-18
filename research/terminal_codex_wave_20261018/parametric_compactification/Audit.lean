import ParametricRadialCompactification
import Lean

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let target := `ParametricRadialCompactification
  let names := env.constants.toList.filterMap fun (name, _) =>
    match env.getModuleIdxFor? name with
    | some idx => if env.header.moduleNames[idx.toNat]! == target then some name else none
    | none => none
  if names.isEmpty then throwError "No compiled declarations found for target module"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut records : Array Json := #[]
  for name in names.toArray.qsort Name.quickLt do
    let some info := env.find? name | throwError "Missing declaration {name}"
    let axioms ← collectAxioms name
    let bad := axioms.filter fun ax => !allowed.contains ax
    if !bad.isEmpty then throwError "Forbidden axioms for {name}: {bad}"
    if info.isUnsafe then throwError "Unsafe declaration {name}"
    if info.isPartial then throwError "Partial declaration {name}"
    if (Compiler.getImplementedBy? env name).isSome then
      throwError "implemented_by declaration {name}"
    match info with
    | .axiomInfo _ => throwError "New axiom {name}"
    | _ => pure ()
    records := records.push (Json.mkObj [
      ("declaration", toJson name.toString),
      ("axioms", toJson (axioms.map Name.toString)),
      ("unsafe", toJson info.isUnsafe),
      ("partial", toJson info.isPartial)])
  let result := Json.mkObj [
    ("module", toJson target.toString),
    ("method", toJson "Native Lean.collectAxioms on all constants selected by compiled module provenance"),
    ("count", toJson records.size),
    ("allowed_axioms", toJson (allowed.map Name.toString)),
    ("declarations", Json.arr records),
    ("passed", toJson true)]
  liftIO <| IO.FS.writeFile "axiom-audit.json" (result.pretty ++ "\n")
  logInfo m!"Audited {records.size} declarations from {target}; all passed"
