import H7SAudit

open Lean Elab Command

#eval show CommandElabM Unit from do
  let env := (← getEnv).setExporting false
  let modules : Array Name := #[`H7SStatements, `H7SSeam, `H7SCounter, `H7SLive, `H7SAudit]
  let mut owned : Array Name := #[]
  for mod in modules do
    let some idx := env.header.moduleNames.idxOf? mod | throwError "Owned module missing: {mod}"
    owned := owned ++ env.header.moduleData[idx]!.constNames
  unless owned.any (fun name => name.toString.endsWith ".resultHead") do
    throwError "Private resultHead was not listed in the owned modules"
  for name in owned do
    if (name.toString.splitOn "_unsafe_rec").length > 1 then
      throwError "Owned auxiliary: {name}"
    let some info := env.constants.find? name | throwError "Owned constant missing: {name}"
    if info.isUnsafe || info.isPartial || (Lean.Compiler.getImplementedBy? env name).isSome then
      throwError "Owned constant has a prohibited flag: {name}"
  let companions := env.constants.fold (init := (#[] : Array Name)) fun names name _ =>
    match name with
    | .str _ "_unsafe_rec" =>
      match env.getModuleIdxFor? name with
      | some idx => if modules.contains env.header.moduleNames[idx.toNat]! then names.push name else names
      | none => names
    | _ => names
  unless companions.isEmpty do
    throwError "Owned generated companions in env.constants: {companions}"
  logInfo m!"H7S owned-declaration probe PASS ({owned.size} constants across {modules.size} modules)"
