import PlacementSanityR3
import FiniteSpinesInstances
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut pending : Array Name := #[]
  let modules : Array Name := #[`CorrectedStageR3, `PlacementGeometryR3, `ControlledSBPlacementTargetR3, `RawComparisonTargetR3, `PlacementSuppliersR3, `PlacementProjectionR3, `PlacementSanityR3, `FiniteSpinesInstances]
  for m in modules do
    let mut found := false
    for i in [0:env.header.moduleNames.size] do
      if env.header.moduleNames[i]! == m then
        found := true
        let ns := env.header.moduleData[i]!.constNames
        if ns.isEmpty then throwError "Empty gate module {m}"
        pending := pending ++ ns
    unless found do throwError "Missing gate module {m}"
  if pending.isEmpty then throwError "Vacuous closure gate"
  let rootCount := pending.size
  let initialRoots := pending
  let mut seen : Std.HashSet Name := {}
  let mut ax : Std.HashSet Name := {}
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "UNKNOWN_CONSTANT_IN_CLOSURE {n}"
      if ci.isUnsafe || ci.isPartial then
        throwError "Unsafe/partial closure constant {n}"
      if initialRoots.contains n && (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Root has implementedBy {n}"
      if ci.isAxiom then
        unless allowed.contains n do throwError "Nonstandard closure axiom {n}"
        ax := ax.insert n
      pending := pending ++ ci.type.getUsedConstants
      if let some value := ci.value? (allowOpaque := true) then
        pending := pending ++ value.getUsedConstants
      match ci with
      | .inductInfo v => pending := pending ++ v.ctors.toArray
      | .recInfo v =>
        for r in v.rules do pending := pending ++ r.rhs.getUsedConstants
      | _ => pure ()
  liftIO <| IO.println s!"REVIEW_CLOSURE_UNKNOWN_CHECK_PASS roots={rootCount} constants={seen.size} axioms={ax.size}"
