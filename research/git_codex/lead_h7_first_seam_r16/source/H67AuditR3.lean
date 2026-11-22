import H67PhysicalClockModelR3
import H67FrontierOwnershipR3
import H67BottomReadR3
import H67ExactResidualsR3
import H67IncidenceCounterR3
import H67SideModelR3
import Lean

open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let modules : Array Name := #[
    `H67IdentObstructionR3, `H67ExchangeGeometryR3, `H67ExchangeR3, `H67ExchangeModelR3,
    `H67SideModelR3, `H67WindowSupportR3, `H67IncidenceR3, `H67ExactResidualsR3,
    `H67IncidenceCounterR3, `H67CoverR3, `H67RootedPastingR3, `H67RootedItineraryR3,
    `H67BottomReadR3, `H67IncomingSideR3, `H67MarkUniquenessR3, `H67PastingModelR3,
    `H67LiveAssemblyR3, `H67AssemblyModelR3, `H67EndpointClocksR3,
    `H67PhysicalTrajectoryR3, `H67FrontierOwnershipR3, `H67PhysicalClockModelR3]
  let mut owned : Array Name := #[]
  for mod in modules do
    let some idx := env.header.moduleNames.idxOf? mod | throwError "Missing module {mod}"
    owned := owned ++ env.header.moduleData[idx]!.constNames
  for n in owned do
    let some ci := env.find? n | throwError "Missing owned declaration {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Prohibited flag on {n}"
    if (n.toString.splitOn "_unsafe_rec").length > 1 then
      throwError "Generated recursion companion {n}"
  let used (ci : ConstantInfo) : Array Name :=
    ci.type.getUsedConstants ++ ((ci.value? true).map fun value => value.getUsedConstants).getD #[]
  let closure (roots : Array Name) (known : Std.HashSet Name) :
      CommandElabM (Std.HashSet Name) := do
    let mut pending := roots
    let mut seen := known
    while !pending.isEmpty do
      let n := pending.back!
      pending := pending.pop
      unless seen.contains n do
        seen := seen.insert n
        let some ci := env.find? n | throwError "Unknown kernel dependency {n}"
        if ci.isUnsafe || ci.isPartial || (ci.isAxiom && !allowed.contains n) then
          throwError "Prohibited kernel dependency {n}"
        for d in used ci do
          unless seen.contains d do pending := pending.push d
    return seen
  let root := `Poincare4D.H67.R3.h67At_of_exchange_leaves
  unless owned.contains root do throwError "Missing live exchange root"
  let live ← closure #[root] {}
  for n in #[
    `Poincare4D.H67.R3.exchangeFamily_of_h56,
    `Poincare4D.H67.R3.live_carrier_eq_preChunk,
    `Poincare4D.H3X.reflected_g0,
    `Poincare4D.H345.R3.h3b_of_export,
    `Poincare4D.H67.R3.exchangeIncidence_of_h56,
    `Poincare4D.H345.R2.ambientCover_of_preExchangeCover,
    `Poincare4D.H345.R2.localFiniteness_of_preExchange,
    `Poincare4D.H67.R3.incomingAgreement_of_evenSides,
    `Poincare4D.H67.R3.markInjectivity_of_remaining,
    `Poincare4D.H67.R3.rootedRemainder,
    `Poincare4D.H7S.R3.allSeamsAdapter_holds,
    `Poincare4D.Section10H6.cancellationProductTarget_holds] do
    unless live.contains n do throwError "Live exchange root does not use {n}"
  for n in #[`Poincare4D.H345.H5ReadR4, `Poincare4D.H3.FinalBeltDataR4,
      `Poincare4D.H7S.ExchangedSeamIncidence, `Poincare4D.H7S.flipEven] do
    if live.contains n then throwError "Legacy dependency in live exchange: {n}"
  for n in #[
    `Poincare4D.H67.R3.Model.constructed0_certified,
    `Poincare4D.H67.R3.Model.retained_side_chart_nonvacuous,
    `Poincare4D.H67.R3.Model.duplicate_exchange_refutes_incidence,
    `Poincare4D.H67.R3.Model.model_seamPasting_exact,
    `Poincare4D.H67.R3.Model.model_seamPasting_physical,
    `Poincare4D.H67.R3.endpoint_owners_of_frontier,
    `Poincare4D.H67.R3.live_active_empty,
    `Poincare4D.H67.R3.marked_exchangeFamily_iff] do
    unless owned.contains n do throwError "Missing component result {n}"
  let transfer ← closure #[`Poincare4D.H67.R3.exchangeChunk_of_collar_and_charts] {}
  if transfer.contains `Poincare4D.H67.R3.live_no_K then
    throwError "Generic transfer constructor depends on the master R3 obstruction"
  let deps ← closure owned (live.union transfer)
  liftIO <| IO.println s!"H67AuditR3 PASS: {owned.size} owned, {deps.size} closure, live {live.size}, axioms {allowed.filter fun n => deps.contains n}"
