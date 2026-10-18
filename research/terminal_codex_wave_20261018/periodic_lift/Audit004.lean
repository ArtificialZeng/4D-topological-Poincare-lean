import OriginalCubeDeformation
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Lean Elab Command

/- The owning-module census includes every private and generated declaration
from the freshly compiled whole source. -/
run_cmd do
  let env ← getEnv
  let names := ((env.constants.toList.filter fun (name, _) =>
    match env.getModuleIdxFor? name with
    | some idx => env.header.moduleNames[idx.toNat]! == `OriginalCubeDeformation
    | none => false).map Prod.fst).toArray.qsort Name.quickLt
  if names.isEmpty then throwError "Missing compiled module declarations"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut rows : Array Json := #[]
  for name in names do
    let axioms ← collectAxioms name
    let some info := env.find? name | throwError "Missing declaration: {name}"
    if info.isUnsafe then throwError "Unsafe declaration: {name}"
    if info matches .axiomInfo _ then throwError "Own axiom declaration: {name}"
    if axioms.any (fun a => !allowed.contains a) then
      throwError "Disallowed axiom dependency for {name}: {axioms}"
    rows := rows.push <| Json.mkObj
      [("declaration", toJson name.toString),
       ("axioms", toJson (axioms.map Name.toString)),
       ("unsafe", toJson false), ("pass", toJson true)]
  let report := Json.mkObj
    [("module", toJson "OriginalCubeDeformation"),
     ("method", toJson "native Lean.collectAxioms census by owning imported compiled module, without a namespace filter"),
     ("declaration_count", toJson names.size),
     ("allowed_axioms", toJson (allowed.map Name.toString)),
     ("all_pass", toJson true), ("declarations", Json.arr rows)]
  liftIO <| IO.FS.writeFile "resume-004/axiom-census.json" (report.pretty ++ "\n")
  logInfo m!"OriginalCubeDeformation: all {names.size} compiled declarations pass (private/generated included)"
