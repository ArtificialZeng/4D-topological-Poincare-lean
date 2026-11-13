import JointDataIteration
import ThickenedPreparationCore
import GPDimensionObstruction
import Lean

set_option autoImplicit false
set_option maxRecDepth 4096
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`OriginalJointDataTarget,`ProtectedMidpointTarget,
    `ProtectedMidpointCore,`JointPreparationTarget,`JointCorrectionCore,
    `ThickenedPreparationTarget,`ThickenedPairTarget,`ThickenedPreparationCore,`JointMixedTarget,
    `JointDataCore,`JointDataIteration,`GPDimensionObstruction]
  let mut ownedNames : Array Name := #[]
  let mut privateCount := 0
  let mut generatedCount := 0
  for modName in owned do
    let some idx := env.getModuleIdx? modName | throwError "Missing owned module {modName}"
    let some data := env.header.moduleData[idx.toNat]? | throwError "Missing owned module data {modName}"
    if data.constNames.isEmpty && modName != `ThickenedPreparationTarget then throwError "No owned declarations in {modName}"
    for name in data.constNames do
      unless (env.getModuleIdxFor? name).map (·.toNat) == some idx.toNat do
        throwError "Changed declaration origin {modName} {name}"
      let some info := env.find? name | throwError "Missing owned declaration {name}"
      if info.isAxiom || info.isUnsafe || info.isPartial ||
          (Lean.Compiler.getImplementedBy? env name).isSome then
        throwError "Unaccepted owned declaration {name}"
      let axioms ← collectAxioms name
      unless axioms.all allowed.contains do throwError "Nonstandard owned axioms {name}: {axioms}"
      ownedNames := ownedNames.push name
      if isPrivateName name then privateCount := privateCount + 1
      if name.isInternalDetail then generatedCount := generatedCount + 1
      liftIO <| IO.println s!"AUDIT {modName} {name} {axioms}"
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
  unless allowed.all closureAxioms.contains do throwError "Expected standard axioms {closureAxioms}"
  liftIO <| IO.println s!"ALL {ownedNames.size} private {privateCount} generated {generatedCount} CLOSURE {seen.size} EXACT_CONTRACTS 6 RESIDUAL_PACKETS 2 STD3 {allowed}"
