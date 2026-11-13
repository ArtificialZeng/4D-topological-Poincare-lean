import Lean

open Lean

def watched : Array Name := #[
  `PunctureSmoothing.Microbundle.HornSpatial.retargetRepresentativeBase,
  `PunctureSmoothing.Microbundle.HornSpatial.closedRestrictionPoint,
  `PunctureSmoothing.Microbundle.HornSpatial.exists_closed_restriction_values,
  `PunctureSmoothing.Microbundle.HornSpatial.closedRestrictionPoint_section]

unsafe def main (args : List String) : IO UInt32 := do
  for path in args do
    let file : System.FilePath := ⟨path⟩
    let first ← readModuleData file
    let mut parts := #[first]
    if first.1.isModule then
      parts ← readModuleDataParts #[file, ⟨path ++ ".server"⟩, ⟨path ++ ".private"⟩]
    let mut definitions : Array String := #[]
    let mut references : Array Json := #[]
    for (data, _) in parts do
      for info in data.constants do
        if watched.contains info.name then definitions := definitions.push info.name.toString
        let used := info.getUsedConstantsAsSet
        let hits := watched.filter used.contains
        if !hits.isEmpty then
          references := references.push <| Json.mkObj [
            ("declaration", toJson info.name.toString),
            ("missing_names", toJson (hits.map Name.toString))]
    IO.println <| Json.compress <| Json.mkObj [
      ("object", toJson path), ("definitions", toJson definitions),
      ("references", toJson references)]
  return 0
