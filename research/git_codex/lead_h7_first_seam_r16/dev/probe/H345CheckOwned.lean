import H345Audit

open Lean Elab Command

#eval show CommandElabM Unit from do
  let env := (← getEnv).setExporting false
  let mods : Array Name := #[`H345Joint, `H345Init, `H345Pairs, `H345Placement,
    `H345Motion, `H345Leaves, `H345Sanity, `H345Audit]
  let mut owned : Array Name := #[]
  for mod in mods do
    let some idx := env.header.moduleNames.idxOf? mod | throwError "Missing owned module {mod}"
    owned := owned ++ env.header.moduleData[idx]!.constNames
  for n in owned do
    let some ci := env.constants.find? n | throwError "Missing owned declaration {n}"
    if (n.toString.splitOn "_unsafe_rec").length > 1 ||
        ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Prohibited owned declaration {n}"
  let aux := env.constants.fold (init := (#[] : Array Name)) fun names name _ =>
    match name with
    | .str _ "_unsafe_rec" =>
      match env.getModuleIdxFor? name with
      | some idx => if mods.contains env.header.moduleNames[idx.toNat]! then names.push name else names
      | none => names
    | _ => names
  unless aux.isEmpty do throwError "Owned generated companions {aux}"
  logInfo m!"H345 owned-declaration probe PASS ({owned.size} constants across {mods.size} modules)"
