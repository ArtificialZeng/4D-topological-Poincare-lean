import Lean

open Lean Elab Command

private def requireOwner (env : Environment) (name owner : Name) : CommandElabM Unit := do
  let some idx := env.getModuleIdxFor? name | throwError "Declaration missing: {name}"
  unless env.header.moduleNames[idx.toNat]! == owner do
    throwError "{name} must come from {owner}"

private def requireUse (env : Environment) (name dependency : Name) : CommandElabM Unit := do
  let some decl := env.find? name | throwError "Declaration missing: {name}"
  let some body := decl.value? (allowOpaque := true) | throwError "Body missing: {name}"
  unless body.getUsedConstants.contains dependency do
    throwError "{name} must use {dependency}"

private def dependencies (ci : ConstantInfo) : List Name :=
  let iface := ci.type.getUsedConstants.toList
  let term := (ci.value? (allowOpaque := true)).toList.flatMap
    (fun v => v.getUsedConstants.toList)
  let extra := match ci with
    | .inductInfo v => v.all ++ v.ctors
    | .recInfo v => v.rules.flatMap (fun r => r.ctor :: r.rhs.getUsedConstants.toList)
    | _ => []
  iface ++ term ++ extra

private def visit (env : Environment) (fuel : Nat) (roots : List Name) :
    Except String (Nat × Array Name) := do
  let mut pending := roots
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  for _ in [:fuel] do
    let n :: more := pending | return (seen.size, axioms.toArray)
    pending := more
    if seen.contains n then
      continue
    let some ci := env.find? n | throw s!"Missing dependency {n}"
    if ci.isAxiom then
      unless #[`Quot.sound, `Classical.choice, `propext].contains n do
        throw s!"Forbidden closure axiom {n}"
      axioms := axioms.insert n
    seen := seen.insert n
    pending := dependencies ci ++ pending
  if pending.isEmpty then
    return (seen.size, axioms.toArray)
  throw "Audit fuel exhausted"

run_cmd do
  let env := (← getEnv).setExporting false
  match visit env 200000 [`Nat.add] with
  | .error msg => throwError "{msg}"
  | .ok (n,axes) => liftIO <| IO.println s!"FUEL_TEST {n} {axes}"
