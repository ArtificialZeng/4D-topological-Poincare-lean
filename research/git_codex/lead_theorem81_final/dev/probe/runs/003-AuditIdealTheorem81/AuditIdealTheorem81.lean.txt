import IdealTheorem81
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let N := `Poincare4D.IdealHandleModel
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut names : Array Name := #[]
  let mut seen := false
  for i in [0:env.header.moduleNames.size] do
    if env.header.moduleNames[i]! == `IdealTheorem81 then
      seen := true
      names := names ++ env.header.moduleData[i]!.constNames
  unless seen do throwError "Missing module IdealTheorem81"
  for n in names do
    let some ci := env.find? n | throwError "Missing owned constant {n}"
    if ci.isAxiom then throwError "Owned axiom {n}"
    if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Unsafe/partial/implementedBy declaration {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard transitive axioms {n}: {axs}"
  let proof := N ++ `idealTheorem81_holds
  let target := N ++ `idealTheorem81Target
  let some ci := env.find? proof | throwError "Missing final proof"
  unless ci.type == mkConst target do throwError "Final proof does not have exactly the frozen target type"
  unless names.contains proof do throwError "Owned enumeration misses final proof"
  let some idx := env.getModuleIdxFor? target | throwError "Missing target constant"
  unless env.header.moduleNames[idx.toNat]! == `IdealHandleTargets do
    throwError "Target origin is not IdealHandleTargets"
  let body (n : Name) : Array Name :=
    match env.find? n with
    | some (.thmInfo v) => v.value.getUsedConstants
    | some (.defnInfo v) => v.value.getUsedConstants
    | some (.opaqueInfo v) => v.value.getUsedConstants
    | _ => #[]
  for (dep, origin) in #[(N ++ `idealTheorem81_of_annularMajorant, `IdealTheorem81Conditional),
      (N ++ `annularMajorant_holds, `AnnularMajorant)] do
    let some depIdx := env.getModuleIdxFor? dep | throwError "Missing dependency {dep}"
    unless env.header.moduleNames[depIdx.toNat]! == origin do
      throwError "Dependency origin changed for {dep}"
    let mut todo := #[proof]
    let mut visited : Array Name := #[]
    let mut found := false
    while !todo.isEmpty do
      let n := todo.back!
      todo := todo.pop
      if visited.contains n then continue
      visited := visited.push n
      let children := body n
      if children.contains dep then found := true
      todo := todo ++ children.filter (fun c => names.contains c && !visited.contains c)
    unless found do throwError "Final proof does not consume {dep} through owned declarations"
    liftIO <| IO.println s!"CONSUMED\t{dep}\t{origin}"
  liftIO <| IO.println s!"OWNED_TOTAL\t{names.size}"
  liftIO <| IO.println "IDEAL_THEOREM81_EXACT_TYPE_STD3_CONSUMES_PASS"

#print axioms Poincare4D.IdealHandleModel.idealTheorem81_holds
