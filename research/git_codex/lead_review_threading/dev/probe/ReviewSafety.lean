import ThreadingTransport
import Lean

/-! Throwing gate: schemas and conditional lemmas, never geometric existence. -/
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let modules : Array Name := #[`ThreadingChartTarget, `ThreadingReturnTarget, `ThreadingTransport]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut owned : Array Name := #[]
  for m in modules do
    let mut found := false
    for i in [0:env.header.moduleNames.size] do
      if env.header.moduleNames[i]! == m then
        found := true
        let ns := env.header.moduleData[i]!.constNames
        if ns.isEmpty then throwError "Empty owned module {m}"
        owned := owned ++ ns
    unless found do throwError "Missing owned module {m}"
  if owned.isEmpty then throwError "Empty owned declaration audit"
  for n in owned do
    let some ci := env.find? n | throwError "Missing owned constant {n}"
    if ci.isAxiom then throwError "Owned axiom {n}"
    if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Unsafe/partial/implementedBy constant {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard axioms for {n}: {axs}"
  let ns := `Poincare4D.ThreadingContract
  for (short, module) in #[
      (`openCassonPairToChartObligation, `ThreadingChartTarget),
      (`modelCollarTransportTarget, `ThreadingChartTarget),
      (`actualReturnObligation, `ThreadingReturnTarget)] do
    let n := ns ++ short
    let some ci := env.find? n | throwError "Missing target {n}"
    match ci with
    | .defnInfo _ => pure ()
    | _ => throwError "Target must remain a definition {n}"
    let some idx := env.getModuleIdxFor? n | throwError "Target has no module {n}"
    unless env.header.moduleNames[idx.toNat]! == module do throwError "Wrong module for {n}"
    logInfo m!"TARGET {n}\n{ci.type}"
  let proofName := ns ++ `modelCollarTransportTarget_holds
  match env.find? proofName with
  | some (.thmInfo v) =>
    unless v.type.isConstOf (ns ++ `modelCollarTransportTarget) do
      throwError "Conditional transport theorem changed its exact target"
  | _ => throwError "Missing conditional transport theorem"
  for short in #[`FramedTower, `ChosenHandle, `ModelCollarChart, `OpenCassonPlacement,
      `RelativeOpenStandard, `ActualFramedTower, `LocalMorseFlow, `SameTrackTube, `ReturnedHandle] do
    let n := ns ++ short
    unless owned.contains n do throwError "Record not owned {n}"
    match env.find? n with
    | some (.inductInfo _) => pure ()
    | _ => throwError "Not a data structure {n}"
  for (short, supplier) in #[
      (`chosenHandleOfModel, ns ++ `compactInOpen),
      (`chosenHandleOfModel, ns ++ `compactInOpen_injective),
      (`modelChartOfRelative, ns ++ `RelativeOpenStandard.e),
      (`modelChartOfRelative, ns ++ `OpenCassonPlacement.intoTower),
      (`chosenHandleOfRelative, ns ++ `chosenHandleOfModel),
      (`chosenHandleOfRelative, ns ++ `modelChartOfRelative),
      (`modelCollarTransportTarget_holds, ns ++ `chosenHandleOfModel),
      (`returned_on_same_track, ns ++ `ReturnedHandle.transport_eq),
      (`returned_on_same_track, ns ++ `SameTrackTube.box_flow)] do
    let n := ns ++ short
    -- Lean can hoist proof fields into private owned helpers. Follow those
    -- helpers, without traversing the entire historical dependency closure.
    let mut pending : Array Name := #[n]
    let mut seen : Array Name := #[]
    let mut found := false
    while !pending.isEmpty && !found do
      let c := pending.back!
      pending := pending.pop
      unless seen.contains c do
        seen := seen.push c
        let body ← match env.find? c with
          | some (.defnInfo v) => pure v.value
          | some (.thmInfo v) => pure v.value
          | _ => throwError "Missing definition/theorem {c}"
        for d in body.getUsedConstants do
          if d == supplier then found := true
          if owned.contains d && !seen.contains d then
            match env.find? d with
            | some (.defnInfo _) | some (.thmInfo _) => pending := pending.push d
            | _ => pure ()
    unless found do throwError "Missing owned-closure supplier use {n}: {supplier}"
  for (n, module) in #[
      (`Poincare4D.Consumers.TowerIn, `TowerConsumer),
      (`Poincare4D.Consumers.ModelTowerStandard, `TowerConsumer),
      (`Poincare4D.Consumers.handleThrough_of_modelTowerStandard, `TowerConsumer),
      (`Poincare4D.CoreCassonTarget.CandidatePairStandard, `CandidateTargets),
      (`Poincare4D.CoreCassonTarget.CandidateMarkedStandard, `CandidateTargets),
      (`Poincare4D.CoreCassonTarget.candidate_cassonHandle_standard, `CandidateTargets),
      (`Poincare4D.OriginalCountableMorseDecomposition.OriginalRealization, `OriginalCountableMorseDecomposition)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing upstream {n}"
    unless env.header.moduleNames[idx.toNat]! == module do throwError "Rebound upstream {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard upstream axioms {n}: {axs}"
  liftIO <| IO.println s!"ALL_OWNED_COUNT {owned.size}"
  liftIO <| IO.println "THREADING_CONTRACT_SAFE_STD3_PASS"
  liftIO <| IO.println "STATEMENTS_AND_CONDITIONAL_TRANSPORT_ONLY; ORIGINAL_THEOREM_INCOMPLETE"

#print axioms Poincare4D.ThreadingContract.chosenHandleOfModel
#print axioms Poincare4D.ThreadingContract.chosenHandleOfRelative
#print axioms Poincare4D.ThreadingContract.returned_on_same_track
