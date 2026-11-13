import JointAuditOwned
import JointAuditContracts
set_option autoImplicit false
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`OriginalJointDataTarget,`ProtectedMidpointTarget,
    `ProtectedMidpointCore,`JointPreparationTarget,`JointCorrectionCore,
    `ThickenedPreparationTarget,`ThickenedPairTarget,`ThickenedPreparationCore,`JointMixedTarget,
    `JointDataCore,`JointDataIteration,`GPDimensionObstruction]
  let mut ownedNames : Array Name := #[]
  for modName in owned do
    let some idx := env.getModuleIdx? modName | throwError "Missing root module {modName}"
    let some data := env.header.moduleData[idx.toNat]? | throwError "Missing root module data {modName}"
    for name in data.constNames do ownedNames := ownedNames.push name
  let inheritedCoreRuntime : Array (Name × Name) := #[
    (`Lean.Name.anonymous, `Lean.Name.anonymous._override),
    (`Lean.Name.str, `Lean.Name.str._override),
    (`Lean.Name.num, `Lean.Name.num._override),
    (`Nat.repr, `Nat.reprFast),
    (`List.attachWith, Lean.mkPrivateNameCore `Init.Data.List.Attach `List.attachWithImpl),
    (`Array.foldlM, `Array.foldlMUnsafe)]
  let mut seen : Std.HashSet Name := {}
  let mut closureAxioms : Array Name := #[]
  let mut stack := ownedNames
  while !stack.isEmpty do
    let name := stack.back!
    stack := stack.pop
    unless seen.contains name do
      seen := seen.insert name
      let some info := env.find? name | throwError "Unknown closure declaration {name}"
      if info.isUnsafe || info.isPartial then throwError "Unsafe/partial closure {name}"
      if let some imp := Lean.Compiler.getImplementedBy? env name then
        unless inheritedCoreRuntime.contains (name,imp) do throwError "Replaced closure {name} {imp}"
        liftIO <| IO.println s!"INHERITED_CORE_IMPLEMENTATION {name} {imp}"
      if info.isAxiom then
        unless allowed.contains name do throwError "Nonstandard closure axiom {name}"
        closureAxioms := closureAxioms.push name
      let values : Array Expr := match info with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | .recInfo v => v.rules.toArray.map (·.rhs)
        | _ => #[]
      let structural : List Name := match info with
        | .inductInfo v => v.all ++ v.ctors
        | .ctorInfo v => [v.induct]
        | .recInfo v => v.all ++ v.rules.map (·.ctor)
        | _ => []
      for dep in structural do
        unless seen.contains dep do stack := stack.push dep
      for expr in values.push info.type do
        for dep in expr.getUsedConstants do
          unless seen.contains dep do stack := stack.push dep
  liftIO <| IO.println s!"ROOT_CLOSURE_PASS ROOTS {ownedNames.size} CONSTANTS {seen.size} UNKNOWN_THROWS"
  for modName in #[`JointAuditOwned,`JointAuditContracts] do
    let some idx := env.getModuleIdx? modName | throwError "Missing audit {modName}"
    let some data := env.header.moduleData[idx.toNat]? | throwError "Missing module data {modName}"
    unless data.constNames.isEmpty do throwError "Uncovered audit declarations {modName}"
  liftIO <| IO.println "JOINT_DATA_AUDIT_PASS: safe/std3; exact conditional contracts; SAME selected data; R3 supplied; R1/R2 remain. Original theorem INCOMPLETE."
