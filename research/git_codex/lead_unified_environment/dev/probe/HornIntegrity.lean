import IdealTheorem81
import ActualIdealRootComparison
import CollarEndpoint
import CommonQuotientTarget
import OriginalRealizationTerminal
import Lean.Util.FoldConsts
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let moduleNames := env.header.moduleNames
  let missingNames : Array Name := #[
    `PunctureSmoothing.Microbundle.HornSpatial.retargetRepresentativeBase,
    `PunctureSmoothing.Microbundle.HornSpatial.closedRestrictionPoint,
    `PunctureSmoothing.Microbundle.HornSpatial.exists_closed_restriction_values,
    `PunctureSmoothing.Microbundle.HornSpatial.closedRestrictionPoint_section]
  let referring : Array Name := #[
    `LashofFormalClosedGluing.exists_unique_union_germ,
    `PunctureSmoothing.Microbundle.HornSpatial.glue_finite_closed_representatives,
    `LashofFormalHornGermRepresentatives.exists_representative_horn_of_double_faces]
  let mut roots : Array (Name × String) := #[
    (`Poincare4D.TopChainTerminal.originalRealizationTerminal_holds, "requested"),
    (`Poincare4D.IdealHandleModel.idealTheorem81_holds, "requested"),
    (`Poincare4D.IdealAdapter.actualIdealRootComparison_holds, "requested")]
  for index in [:moduleNames.size] do
    if moduleNames[index]! == `CollarEndpoint then
      for name in env.header.moduleData[index]!.constNames do
        if let some (.thmInfo _) := env.find? name then
          roots := roots.push (name, "requested")
  roots := roots ++ referring.map (fun name => (name, "positive_control"))
  let mut cache : Std.HashMap Name (Array Name) := {}
  let mut affected : Nat := 0
  let mut unresolved : Nat := 0
  for (root, kind) in roots do
    IO.println <| (Json.mkObj [("starting_root", toJson root.toString)]).compress
    (← IO.getStdout).flush
    let mut queue := #[root]
    let mut index := 0
    let mut seen : Std.HashSet Name := {}
    let mut scheduled : Std.HashSet Name := ({} : Std.HashSet Name).insert root
    let mut parents : Std.HashMap Name Name := {}
    let mut modules : Std.HashSet Name := {}
    let mut unknown : Array Name := #[]
    let mut hits : Array Json := #[]
    while index < queue.size do
      let name := queue[index]!
      index := index + 1
      if seen.contains name then continue
      seen := seen.insert name
      if missingNames.contains name || referring.contains name then
        let mut path := #[name]
        let mut cursor := name
        while let some parent := parents[cursor]? do
          path := path.push parent
          cursor := parent
        hits := hits.push <| Json.mkObj [
          ("name", toJson name.toString),
          ("path", toJson (path.reverse.map Name.toString))]
      let some info := env.find? name | do
        unknown := unknown.push name
        continue
      if let some moduleIndex := env.getModuleIdxFor? name then
        modules := modules.insert moduleNames[moduleIndex.toNat]!
      let deps ← match cache[name]? with
        | some deps => pure deps
        | none => do
          -- This traverses types, theorem/definition/opaque values, and inductive auxiliaries.
          let deps := info.getUsedConstantsAsSet.toArray
          cache := cache.insert name deps
          pure deps
      for dep in deps do
        if !scheduled.contains dep then
          scheduled := scheduled.insert dep
          parents := parents.insert dep name
          queue := queue.push dep
    let axioms ← try
        let names ← collectAxioms root
        pure <| Json.mkObj [("ok", toJson true), ("names", toJson (names.map Name.toString))]
      catch ex => pure <| Json.mkObj [("ok", toJson false), ("error", toJson (← ex.toMessageData.toString))]
    if kind == "requested" then
      if !hits.isEmpty then affected := affected + 1
      if !unknown.isEmpty then unresolved := unresolved + 1
    let report := Json.mkObj [
      ("root", toJson root.toString), ("kind", toJson kind),
      ("constants_visited", toJson seen.size),
      ("modules", toJson (modules.toArray.map Name.toString)),
      ("hits", toJson hits), ("unknown", toJson (unknown.map Name.toString)),
      ("collectAxioms", axioms)]
    IO.println report.compress
    (← IO.getStdout).flush
  for name in missingNames do
    let axioms ← collectAxioms name
    IO.println <| (Json.mkObj [
      ("missing_name_control", toJson name.toString),
      ("present", toJson (env.contains name)),
      ("collectAxioms", toJson (axioms.map Name.toString))]).compress
  IO.println <| (Json.mkObj [
    ("requested_count", toJson (roots.size - referring.size)),
    ("reaches_watched_names_count", toJson affected),
    ("unresolved_root_count", toJson unresolved)]).compress
  if unresolved > 0 then throwError "Requested theorems with unresolved constants {unresolved}"
