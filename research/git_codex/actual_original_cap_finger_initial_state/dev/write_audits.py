from pathlib import Path
r=Path(__file__).resolve().parent.parent
old=(r.parent/'actual_original_accumulated_cap_finger_step/source/CapFingerAuditOwned.lean').read_text()
old=old.replace('import CapFingerMain\nimport CapFingerIteration','import InitialStateAssembly')
a=old.index('  let owned : Array Name :=')
b=old.index('\n  let mut ownedNames',a)
old=old[:a]+'''  let owned : Array Name := #[`InitialEmptyTarget, `InitialEmptyCore,
    `InitialLensTarget, `InitialLensCore, `InitialExitTarget, `InitialExitCore,
    `InitialResidualTarget, `InitialStateAssemblyTarget, `InitialStateAssembly]'''+old[b:]
old=old.replace('SUPPLIERS 13 EXACT_TARGETS 3 LITERALS 1','SUPPLIERS 6 EXACT_TARGETS 4 RESIDUAL_PACKETS 3')
(r/'dev/probe/InitialAuditOwned.lean').write_text(old)
(r/'dev/probe/InitialAuditContracts.lean').write_text('''import InitialStateAssembly
import Lean

set_option autoImplicit false
set_option maxRecDepth 8192
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let pairs : Array (Name × Name) := #[
    (`Poincare4D.ActualOriginalCapFingerInitialState.initialEmptyTarget_holds,
     `Poincare4D.ActualOriginalCapFingerInitialState.initialEmptyTarget),
    (`Poincare4D.ActualOriginalCapFingerInitialState.initialLensTarget_holds,
     `Poincare4D.ActualOriginalCapFingerInitialState.initialLensTarget),
    (`Poincare4D.ActualOriginalCapFingerInitialState.initialExitTarget_holds,
     `Poincare4D.ActualOriginalCapFingerInitialState.initialExitTarget),
    (`Poincare4D.ActualOriginalCapFingerInitialState.initialStateAssemblyTarget_holds,
     `Poincare4D.ActualOriginalCapFingerInitialState.initialStateAssemblyTarget)]
  for (proof,target) in pairs do
    let some (.thmInfo pi) := env.find? proof | throwError "Missing theorem {proof}"
    let some (.defnInfo ti) := env.find? target | throwError "Missing frozen target {target}"
    unless pi.levelParams.length == ti.levelParams.length &&
        pi.type == mkConst target (pi.levelParams.map Level.param) do
      throwError "Changed exact frozen type {proof} {target}"
    liftIO <| IO.println s!"EXACT {proof} {target}"
  let assembly := `Poincare4D.ActualOriginalCapFingerInitialState.initialStateAssemblyTarget_holds
  let target := `Poincare4D.ActualOriginalCapFingerInitialState.initialStateAssemblyTarget
  let empty := `Poincare4D.ActualOriginalCapFingerInitialState.initialEmptyTarget_holds
  let lens := `Poincare4D.ActualOriginalCapFingerInitialState.initialLensTarget_holds
  let exit := `Poincare4D.ActualOriginalCapFingerInitialState.initialExitTarget_holds
  let iteration := `Poincare4D.ActualOriginalAccumulatedCapFingerStep.originalAccumulatedCapFingerIterationTarget_holds
  let step := `Poincare4D.ActualOriginalAccumulatedCapFingerStep.originalAccumulatedCapFingerStepTarget_holds
  let selfPairs := `Poincare4D.ActualNativeWhitneyTwistSelfPairs.nativeWhitneyTwistSelfPairsTarget_holds
  let markPacket := `Poincare4D.ActualOriginalCapFingerInitialState.initialMarkPacket
  let mixedPacket := `Poincare4D.ActualOriginalCapFingerInitialState.initialMixedPacket
  let exitPacket := `Poincare4D.ActualOriginalCapFingerInitialState.initialExitPacket
  let providers : Array (Name × Name) := #[(empty,`InitialEmptyCore),(lens,`InitialLensCore),
    (exit,`InitialExitCore),(iteration,`CapFingerIteration),(step,`CapFingerCore),
    (selfPairs,`NativeWhitneyTwistSelfPairsCore),
    (markPacket,`InitialResidualTarget),(mixedPacket,`InitialResidualTarget),(exitPacket,`InitialResidualTarget)]
  for (name,expected) in providers do
    let some idx := env.getModuleIdxFor? name | throwError "Missing provider {name}"
    let actual := env.header.modules[idx.toNat]!.module
    unless actual == expected do throwError "Changed supplier origin {name}: {actual}"
    liftIO <| IO.println s!"PROVIDER {actual} {name}"
  let rec occurrences (n : Name) (e : Expr) : Nat :=
    match e with
    | .const m _ => if n == m then 1 else 0
    | .app f a => occurrences n f + occurrences n a
    | .lam _ t b _ | .forallE _ t b _ => occurrences n t + occurrences n b
    | .letE _ t v b _ => occurrences n t + occurrences n v + occurrences n b
    | .mdata _ b | .proj _ _ b => occurrences n b
    | _ => 0
  let reads := #[(assembly,iteration),(assembly,step),(assembly,empty),
    (assembly,lens),(assembly,exit),(lens,selfPairs)]
  for (reader,supplier) in reads do
    let mut todo := #[reader]
    let mut seen : Std.HashSet Name := {}
    let mut calls : Nat := 0
    while !todo.isEmpty do
      let name := todo.back!
      todo := todo.pop
      unless seen.contains name do
        seen := seen.insert name
        let some info := env.find? name | throwError "Missing consumer {name}"
        let some value := info.value? (allowOpaque := true) | throwError "Missing body {name}"
        calls := calls + occurrences supplier value
        for dep in value.getUsedConstants do
          if reader.isPrefixOf dep && dep != reader then todo := todo.push dep
    unless calls == 1 do throwError "Expected one actual constant occurrence {reader} {supplier}: {calls}"
    liftIO <| IO.println s!"SINGLE_CALL {reader} {supplier} {calls} AUX_CLOSURE {seen.size}"
  let some (.defnInfo ti) := env.find? target | throwError "Missing assembly target"
  let targetUsed := ti.value.getUsedConstants
  for name in #[markPacket,mixedPacket,exitPacket] do
    unless targetUsed.contains name do throwError "Dropped residual packet {name}"
    unless occurrences name ti.value == 1 do throwError "Duplicated residual packet {name}"
  -- Check the actual top-level implication binders after the original tuple/let binders.
  let residuals ← liftTermElabM do
    Meta.forallTelescopeReducing ti.value fun xs _ => do
      let mut residuals : Array Name := #[]
      for x in xs do
        let type ← Meta.inferType x
        for name in #[markPacket,mixedPacket,exitPacket] do
          if type.getAppFn.isConstOf name then residuals := residuals.push name
      pure residuals
  unless residuals == #[markPacket,mixedPacket,exitPacket] do
    throwError "Changed named residual hypothesis list {residuals}"
  liftIO <| IO.println "FROZEN_TYPES_4 RESIDUAL_HYPOTHESES_3 SUPPLIER_ORIGINS_9 SINGLE_CALLS_6 PASS"
''')
