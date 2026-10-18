import OriginalIndexThreeDeformation
import PriorLoader007
import Lean

open Lean Elab Command

/- Enumerate by owning compiled module, including private/generated constants. -/
run_cmd do
  let env := (← getEnv).setExporting false
  let targets := #[`ThreeSideDoubling, `RelativeThreeSideTorus, `IndexThreeModel, `IndexThreeConjugatedFamily, `IndexThreeTorusFamily, `IndexThreeBoundedLift, `IndexThreeSupportedFamily, `OriginalIndexThreeDeformation, `PriorLoader007]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut loader : Array Json := #[]
  for name in env.header.moduleNames do
    let file ← liftIO <| findOLean name
    loader := loader.push <| Json.mkObj [("module", toJson name.toString),
      ("selected_path", toJson file.toString)]
  liftIO <| IO.FS.writeFile
    "/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/terminal_codex_wave_20261018/periodic_lift/resume-007/actual-loader-paths.json"
    ((Json.arr loader).pretty ++ "\n")
  let mut modules : Array Json := #[]
  let mut total := 0
  for mod in targets do
    let names := ((env.constants.toList.filter fun (name, _) =>
      match env.getModuleIdxFor? name with
      | some idx => env.header.moduleNames[idx.toNat]! == mod
      | none => false).map Prod.fst).toArray.qsort Name.quickLt
    if names.isEmpty && mod != `PriorLoader007 then
      throwError "No owned compiled declarations for {mod}"
    let mut rows : Array Json := #[]
    for name in names do
      let some info := env.find? name | throwError "Missing declaration: {name}"
      let ax ← collectAxioms name
      if info.isUnsafe then throwError "Unsafe target declaration: {name}"
      if info.isPartial then throwError "Partial target declaration: {name}"
      if (Compiler.getImplementedBy? env name).isSome then
        throwError "implemented_by target declaration: {name}"
      if info matches .axiomInfo _ then throwError "Own axiom declaration: {name}"
      if ax.any (fun a => !allowed.contains a) then
        throwError "Disallowed axiom dependency for {name}: {ax}"
      rows := rows.push <| Json.mkObj
        [("declaration", toJson name.toString),
         ("internal", toJson name.isInternalDetail), ("private", toJson (isPrivateName name)),
         ("axioms", toJson (ax.map Name.toString)), ("unsafe", toJson false),
         ("partial", toJson false), ("implemented_by", toJson false),
         ("own_axiom", toJson false), ("pass", toJson true)]
    total := total + names.size
    modules := modules.push <| Json.mkObj
      [("module", toJson mod.toString), ("declaration_count", toJson names.size),
       ("declarations", Json.arr rows), ("all_pass", toJson true)]
    logInfo m!"{mod}: all {names.size} owned compiled declarations pass"
  let report := Json.mkObj
    [("method", toJson "native collectAxioms and declaration safety/partial/implemented_by/axiom census by owning fresh compiled module"),
     ("all_pass", toJson true), ("declaration_count", toJson total),
     ("allowed_axioms", toJson (allowed.map Name.toString)), ("modules", Json.arr modules)]
  liftIO <| IO.FS.writeFile
    "/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/terminal_codex_wave_20261018/periodic_lift/resume-007/compiled-declarations.json"
    (report.pretty ++ "\n")
  logInfo m!"Complete native census: all {total} declarations pass"
