import IdealStepThreeReduce
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let N := `Poincare4D.IdealDesign
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`IdealStepThreeTarget, `IdealStepThreeReduce]
  let ownedNames : Array Name := Id.run do
    let mut acc : Array Name := #[]
    for i in [0:env.header.moduleNames.size] do
      if owned.contains env.header.moduleNames[i]! then
        acc := acc ++ env.header.moduleData[i]!.constNames
    return acc
  let mut count := 0
  for n in ownedNames do
    let some ci := env.find? n | throwError "Missing owned constant {n}"
    if ci.isAxiom then throwError "Owned axiom: {n}"
    if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Unsafe/partial/implementedBy: {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard axioms for {n}: {axs}"
    count := count + 1
  for t in #[`idealHoleETarget, `idealHoleCTarget, `idealHoleMTarget, `idealStepThreeTarget, `holeSet] do
    let some tidx := env.getModuleIdxFor? (N ++ t) | throwError "Missing frozen declaration {t}"
    unless env.header.moduleNames[tidx.toNat]! == `IdealStepThreeTarget do
      throwError "Frozen declaration not in the frozen module: {t}"
  let body (n : Name) : Option (Array Name) :=
    match env.find? n with
    | some (.thmInfo v) => some v.value.getUsedConstants
    | some (.defnInfo v) => some v.value.getUsedConstants
    | _ => none
  let closure (a : Name) : CommandElabM (Array Name) := do
    let some b0 := body a | throwError "Missing body {a}"
    let mut acc := b0
    let mut todo := b0.filter (fun c => ownedNames.contains c && c != a)
    let mut done : Array Name := #[a]
    while !todo.isEmpty do
      let c := todo.back!
      todo := todo.pop
      if done.contains c then continue
      done := done.push c
      if let some bc := body c then
        acc := acc ++ bc
        todo := todo ++ bc.filter (fun d => ownedNames.contains d && !done.contains d)
    return acc
  let p := N ++ `idealStepThree_reduce
  let some ci := env.find? p | throwError "Missing proof {p}"
  unless ownedNames.contains p do throwError "Owned enumeration misses the proof"
  match ci.type with
  | .forallE _ d1 (.forallE _ d2 (.forallE _ d3 b _) _) _ =>
    unless d1 == mkConst (N ++ `idealHoleETarget) && d2 == mkConst (N ++ `idealHoleCTarget) &&
        d3 == mkConst (N ++ `idealHoleMTarget) && b == mkConst (N ++ `idealStepThreeTarget) do
      throwError "{p} is not the reduction (E') -> (C') -> (M) -> Step 3 of the frozen targets"
  | _ => throwError "{p} is not an implication of three hypotheses"
  let acc ← closure p
  unless acc.contains (N ++ `idealHoleCone_holds) do throwError "{p} does not consume idealHoleCone_holds"
  let some idx := env.getModuleIdxFor? (N ++ `idealHoleCone_holds) | throwError "Missing idealHoleCone_holds"
  unless env.header.moduleNames[idx.toNat]! == `IdealHoleCone do throwError "idealHoleCone_holds replaced"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println "IDEAL_STEP_THREE_REDUCE_CONDITIONAL_EXACT_SHAPE_OWNED_STD3_PASS"

#print axioms Poincare4D.IdealDesign.idealStepThree_reduce
