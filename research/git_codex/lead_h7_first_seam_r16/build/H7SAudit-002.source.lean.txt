import H7SSeam
import H7SCounter
import H7SLive
import Lean

open Lean Elab Command

private def resultHead (e : Expr) : Option Name :=
  e.getForallBody.getAppFn.constName?

private def dependencies (info : ConstantInfo) : Array Name :=
  let ty := info.type.getUsedConstants
  match info with
  | .thmInfo v => ty ++ v.value.getUsedConstants
  | .defnInfo v => ty ++ v.value.getUsedConstants
  | .opaqueInfo v => ty ++ v.value.getUsedConstants
  | _ => ty

run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let modules : Array Name := #[`H7SStatements, `H7SSeam, `H7SCounter, `H7SLive]
  let mut names : Array Name := #[]
  for mod in modules do
    let some i := env.header.moduleNames.idxOf? mod | throwError "Missing worker module {mod}"
    names := names ++ env.header.moduleData[i]!.constNames
  let checkedNames := names
  for n in checkedNames do
    let some ci := env.find? n | throwError "Missing worker constant {n}"
    if ci.isAxiom then throwError "Worker axiom {n}"
    if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Unsafe, partial or implementedBy worker constant {n}"
  let checkTarget (p t mod : Name) : CommandElabM Unit := do
    unless checkedNames.contains p do throwError "Missing local proof {p}"
    let some ci := env.find? p | throwError "Missing proof information {p}"
    unless resultHead ci.type == some t do throwError "{p} does not prove {t}"
    let some i := env.getModuleIdxFor? t | throwError "Missing target {t}"
    unless env.header.moduleNames[i.toNat]! == mod do throwError "Wrong module for {t}"
    let axs ← collectAxioms p
    unless axs.all allowed.contains do throwError "Nonstandard axioms for {p}: {axs}"
  let consumes (p q : Name) : CommandElabM Unit := do
    let some ci := env.find? p | throwError "Missing consumer {p}"
    unless (dependencies ci).contains q do throwError "{p} does not directly consume {q}"

  checkTarget `Poincare4D.H7S.firstExchangeIncidence_holds
    `Poincare4D.H7S.FirstExchangeIncidenceTarget `H7SStatements
  checkTarget `Poincare4D.H7S.continuationPasting_holds
    `Poincare4D.H7S.ContinuationPastingTarget `H7SStatements
  checkTarget `Poincare4D.H7S.firstSeamAdapter_holds
    `Poincare4D.H7S.FirstSeamAdapterTarget `H7SStatements
  checkTarget `Poincare4D.H7S.transferEquations_counterexample
    `Poincare4D.H7S.TransferEquationsCounterTarget `H7SCounter

  consumes `Poincare4D.H7S.firstSeamAdapter_holds `Poincare4D.H7S.firstExchangeIncidence_holds
  consumes `Poincare4D.H7S.firstSeamAdapter_holds `Poincare4D.H7S.continuationPasting_holds
  consumes `Poincare4D.H7S.forwardFirst_of_successorCarrier
    `Poincare4D.H7S.firstExchangeIncidence_holds
  consumes `Poincare4D.H7S.continuationAt `Poincare4D.Section10H6.Itinerary.continuation
  consumes `Poincare4D.H7S.first_exchange_formulas `Poincare4D.Section10H6.ExchangedChunk.exchange
  consumes `Poincare4D.H7S.initial_carrier_eq `Poincare4D.H456.LegacyH6.ActionR4.added_eq_successor
  consumes `Poincare4D.H7S.Live.firstSeamAdapterR4 `Poincare4D.H456.PortH6.ActionR4.added_eq_successor
  consumes `Poincare4D.H7S.Live.firstSeamAdapterR4 `Poincare4D.H7S.continuationPasting_holds
  consumes `Poincare4D.H7S.Live.continuationAt `Poincare4D.H2R5PortH6.Itinerary.continuation
  consumes `Poincare4D.H7S.transferEquations_counterexample
    `Poincare4D.Section10H6.Sanity.certificate

  let mut todo := checkedNames
  let mut visited : Std.HashSet Name := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if visited.contains n then continue
    visited := visited.insert n
    let some ci := env.find? n | throwError "Unknown constant in proof closure {n}"
    if ci.isAxiom && !allowed.contains n then throwError "Nonstandard axiom in proof closure {n}"
    -- Imported constants are checked through their kernel declarations. The
    -- compiler stores a generated override even for the constructor Lean.Name.anonymous.
    if ci.isUnsafe || ci.isPartial then throwError "Unsafe or partial in proof closure {n}"
    for d in dependencies ci do
      unless visited.contains d do todo := todo.push d
  liftIO <| IO.println s!"H7SAudit PASS: {checkedNames.size} local constants, {visited.size} transitive constants"
