import SmallTorusLift
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Lean Elab Command

/- Enumerate by owning compiled module, not by namespace: private and generated
constants are included. Fail if any declaration uses a non-approved axiom. -/
run_cmd do
  let env ← getEnv
  let names := (env.constants.toList.filter fun (name, _) =>
    match env.getModuleIdxFor? name with
    | some idx => env.header.moduleNames[idx.toNat]! == `SmallTorusLift
    | none => false).map Prod.fst
  let names := names.toArray.qsort Name.quickLt
  if names.isEmpty then throwError "No compiled SmallTorusLift declarations found"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut rows : Array Json := #[]
  for name in names do
    let axioms ← collectAxioms name
    let info := env.find? name
    if info.any ConstantInfo.isUnsafe then
      throwError "Unsafe declaration: {name}"
    if axioms.any (fun a => !allowed.contains a) then
      throwError "Disallowed axioms for {name}: {axioms}"
    rows := rows.push <| Json.mkObj
      [("declaration", toJson name.toString),
       ("axioms", toJson (axioms.map Name.toString)),
       ("pass", toJson true)]
  let report := Json.mkObj
    [("module", toJson "SmallTorusLift"),
     ("method", toJson "Lean.collectAxioms on every declaration owned by imported compiled module"),
     ("declaration_count", toJson names.size),
     ("allowed_axioms", toJson (allowed.map Name.toString)),
     ("all_pass", toJson true),
     ("declarations", Json.arr rows)]
  liftIO <| IO.FS.writeFile "axiom_audit.json" (report.pretty ++ "\n")
  logInfo m!"Audited {names.size} compiled declarations, including private/generated: all pass"
