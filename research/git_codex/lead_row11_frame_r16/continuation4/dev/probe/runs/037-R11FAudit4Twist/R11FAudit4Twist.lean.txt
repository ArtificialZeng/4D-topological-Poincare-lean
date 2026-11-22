import R11FTwistedPerimeter
import Lean

open Lean Elab Command

private def requireOwner (env : Environment) (name module : Name) : CommandElabM Unit := do
  let some idx := env.getModuleIdxFor? name | throwError "Declaration missing: {name}"
  unless env.header.moduleNames[idx.toNat]! == module do
    throwError "{name} must come from {module}"

run_cmd do
  let env := (← getEnv).setExporting false
  let owners : Array Name := #[`R11FTwistedPerimeter]
  let known : Array Name := #[`Classical.choice,`Quot.sound,`propext]
  let mut roots : Array Name := #[]
  for owner in owners do
    let some idx := env.header.moduleNames.idxOf? owner | throwError "Module missing: {owner}"
    let names := env.header.moduleData[idx]!.constNames
    if names.isEmpty then throwError "No declarations in {owner}"
    for name in names do
      let some ci := env.find? name | throwError "Owned declaration missing: {name}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
          (Lean.Compiler.getImplementedBy? env name).isSome then
        throwError "Disallowed owned declaration: {name}"
    roots := roots ++ names
    liftIO <| IO.println s!"MODULE {owner} {names.size}"
  requireOwner env `Poincare4D.R11F.measured_twist_nonzero `R11FTwistedPerimeter
  let mut pending := roots.toList
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  while !pending.isEmpty do
    let name := pending.head!
    pending := pending.tail!
    unless seen.contains name do
      seen := seen.insert name
      let some ci := env.find? name | throwError "Closure constant missing: {name}"
      pending := ci.type.getUsedConstants.toList ++ pending
      if let some val := ci.value? (allowOpaque := true) then
        pending := val.getUsedConstants.toList ++ pending
      match ci with
      | .inductInfo v => pending := v.all ++ v.ctors ++ pending
      | .recInfo v =>
        for rule in v.rules do
          pending := rule.ctor :: (rule.rhs.getUsedConstants.toList ++ pending)
      | .axiomInfo _ =>
        unless known.contains name do throwError "Disallowed closure axiom: {name}"
        axioms := axioms.insert name
      | _ => pure ()
  liftIO <| IO.println s!"OWNED {roots.size}; CLOSURE {seen.size}; AXIOMS {axioms.toArray}"
  liftIO <| IO.println "R11F_MEASURED_TWIST_THROWING_PASS"
