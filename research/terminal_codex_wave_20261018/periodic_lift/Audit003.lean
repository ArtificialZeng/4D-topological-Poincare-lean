import ParametricAlexander
import OriginalLocalExtensionAlexander
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Lean Elab Command

/- Audit imported compiled modules by owning module, with no namespace filter.
Private and generated declarations are included, and all output stays in the
current resume evidence directory. -/
run_cmd do
  let env ← getEnv
  let modules := #[`ParametricAlexander, `OriginalLocalExtensionAlexander]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut reports : Array Json := #[]
  let mut total := 0
  for mod in modules do
    let names := ((env.constants.toList.filter fun (name, _) =>
      match env.getModuleIdxFor? name with
      | some idx => env.header.moduleNames[idx.toNat]! == mod
      | none => false).map Prod.fst).toArray.qsort Name.quickLt
    if names.isEmpty then throwError "No compiled declarations in {mod}"
    let mut rows : Array Json := #[]
    for name in names do
      let axioms ← collectAxioms name
      let some info := env.find? name | throwError "Missing declaration: {name}"
      if info.isUnsafe then throwError "Unsafe declaration: {name}"
      if axioms.any (fun a => !allowed.contains a) then
        throwError "Disallowed axioms for {name}: {axioms}"
      if info matches .axiomInfo _ then throwError "Own axiom declaration: {name}"
      rows := rows.push <| Json.mkObj
        [("declaration", toJson name.toString),
         ("axioms", toJson (axioms.map Name.toString)),
         ("unsafe", toJson false),
         ("pass", toJson true)]
    total := total + names.size
    reports := reports.push <| Json.mkObj
      [("module", toJson mod.toString),
       ("declaration_count", toJson names.size),
       ("all_pass", toJson true),
       ("declarations", Json.arr rows)]
    logInfo m!"{mod}: all {names.size} compiled declarations pass"
  let report := Json.mkObj
    [("method", toJson "native Lean.collectAxioms on every declaration owned by each imported compiled module"),
     ("allowed_axioms", toJson (allowed.map Name.toString)),
     ("total_declaration_count", toJson total),
     ("all_pass", toJson true),
     ("modules", Json.arr reports)]
  liftIO <| IO.FS.writeFile "resume-003/axiom-census.json" (report.pretty ++ "\n")
  logInfo m!"Complete native census: all {total} declarations pass"
