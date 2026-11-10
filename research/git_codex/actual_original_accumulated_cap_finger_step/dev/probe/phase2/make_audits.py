from pathlib import Path
import re
r=Path(__file__).resolve().parents[3];old=r.parent/'actual_original_accumulated_sphere_qt_matched_window'
mods=['OriginalAccumulatedCapFingerStepTarget','OriginalAccumulatedCapFingerStepLiteral','OriginalAccumulatedCapFingerIterationTarget','CapFingerTypes','CapFingerWindow','CapFingerUpdate','CapFingerFinish','CapFingerCore','CapFingerMain','CapFingerFiniteWalk','CapFingerIteration']
imports='import CapFingerMain\nimport CapFingerIteration\nimport Lean\n\nset_option autoImplicit false\nset_option maxRecDepth 4096\n'
start='open Lean Elab Command in\nrun_cmd do\n  let env := (← getEnv).setExporting false\n'
s=(old/'source/OriginalAccumulatedSphereQtMatchedWindowAuditOwned.lean').read_text();s=s[s.index('open Lean Elab Command in'):]
s=re.sub(r'let owned : Array Name := #\[.*?\]', 'let owned : Array Name := #['+','.join('`'+m for m in mods)+']',s,flags=re.S)
s=s.replace('SUPPLIERS 7 EXACT_TARGETS 2','SUPPLIERS 13 EXACT_TARGETS 3')
(r/'dev/probe/CapFingerAuditOwned.lean').write_text(imports+s)
contracts='''  let raw := `Poincare4D.ActualOriginalAccumulatedCapFingerStep.originalAccumulatedCapFingerStepTarget
  let lit := `Poincare4D.ActualOriginalAccumulatedCapFingerStep.originalAccumulatedCapFingerStepFullLiteralTarget
  let core := `Poincare4D.ActualOriginalAccumulatedCapFingerStep.originalAccumulatedCapFingerStepTarget_holds
  let iter := `Poincare4D.ActualOriginalAccumulatedCapFingerStep.originalAccumulatedCapFingerIterationTarget
  let iterProof := `Poincare4D.ActualOriginalAccumulatedCapFingerStep.originalAccumulatedCapFingerIterationTarget_holds
  let iffName := `Poincare4D.ActualOriginalAccumulatedCapFingerStep.originalAccumulatedCapFingerStep_full_literal_iff
  let main := `Poincare4D.ActualOriginalAccumulatedCapFingerStep.exact_raw_original_accumulated_cap_finger_step
  for (proof,target) in #[(core,raw),(iterProof,iter),(main,lit)] do
    let some (.thmInfo pi) := env.find? proof | throwError "Missing theorem {proof}"
    let some (.defnInfo ti) := env.find? target | throwError "Missing target {target}"
    unless pi.levelParams.length == ti.levelParams.length &&
        pi.type == mkConst target (pi.levelParams.map Level.param) do
      throwError "Changed frozen type {proof} {target}"
    liftIO <| IO.println s!"EXACT {proof} {target}"
  let some (.defnInfo ri) := env.find? raw | throwError "Missing raw"
  let some (.defnInfo li) := env.find? lit | throwError "Missing literal"
  let some (.thmInfo ci) := env.find? iffName | throwError "Missing literal equivalence"
  let levels := ri.levelParams.map Level.param
  let ct := ci.type.instantiateLevelParams ci.levelParams levels
  unless ct.isAppOfArity `Iff 2 && ct.getArg! 0 == mkConst raw levels && ct.getArg! 1 == mkConst lit levels do
    throwError "Changed literal equivalence"
  unless (← liftTermElabM <| Meta.isDefEq ri.value (li.value.instantiateLevelParams li.levelParams levels)) do
    throwError "Literal no longer expands raw"
  let some (.thmInfo mi) := env.find? main | throwError "Missing literal consumer"
  unless mi.value.getUsedConstants.contains core && mi.value.getUsedConstants.contains iffName do
    throwError "Literal consumer does not consume core and frozen equivalence"
  liftIO <| IO.println "FROZEN_RAW_LITERAL_ITERATION_EXACT LITERAL_CONSUMPTION_PASS"
'''
(r/'dev/probe/CapFingerAuditContracts.lean').write_text(imports+start+contracts)
cons='''  let core := `Poincare4D.ActualOriginalAccumulatedCapFingerStep.originalAccumulatedCapFingerStepTarget_holds
  let window := `Poincare4D.ActualOriginalAccumulatedCapFingerStep.cap_finger_original_window
  let finish := `Poincare4D.ActualOriginalAccumulatedCapFingerStep.cap_finger_original_finish
  let update := `Poincare4D.ActualOriginalAccumulatedCapFingerStep.cap_finger_state_update
  let q1 := `Poincare4D.ActualOriginalAccumulatedSphereQtMatchedWindow.originalAccumulatedSphereQtMatchedWindowTarget_holds
  let native := `Poincare4D.ActualOriginalQtProtectedSecondCapFinger.actual_second_cap_finger_native
  let witness := `Poincare4D.ActualOriginalProtectedFingerWitnessTransfer.originalProtectedFingerWitnessTransferTarget_holds
  let room := `Poincare4D.ActualOriginalFingerAccumulatedRoom.accumulatedRoomTarget_holds
  let clearance := `Poincare4D.ActualNativePipingCompactCapClearance.nativePipingCompactCapClearanceTarget_holds
  let doubles := `Poincare4D.ActualNativeWhitneyCapFingerDoubleLedger.doubleLedger_of_fingerRead
  let signs := `Poincare4D.ActualNativeWhitneyCapFingerSignedDoubles.signedDoubles_of_fingerRead
  let trans := `Poincare4D.ActualNativeWhitneyCapFingerSignedDoubles.nativeSelfTransverse_of_finger_ledger
  let iteration := `Poincare4D.ActualOriginalAccumulatedCapFingerStep.originalAccumulatedCapFingerIterationTarget_holds
  let walk := `Poincare4D.ActualOriginalAccumulatedCapFingerStep.FiniteIteration.finite_walk
  let terminal := `Poincare4D.ActualOriginalAccumulatedCapFingerStep.FiniteIteration.terminal_removed
  let providers : Array (Name × Name) := #[(window,`CapFingerWindow),(finish,`CapFingerFinish),
    (update,`CapFingerUpdate),(q1,`OriginalAccumulatedSphereQtMatchedWindowCore),
    (native,`OriginalQtProtectedSecondCapFingerMoveNative),(witness,`OriginalProtectedFingerWitnessTransferCore),
    (room,`AccumulatedRoomCore),(clearance,`NativePipingCompactCapClearanceCore),
    (doubles,`NativeWhitneyCapFingerDoubleLedgerGeometry),(signs,`NativeWhitneyCapFingerSignedDoublesGeometry),
    (trans,`NativeWhitneyCapFingerSignedDoublesTransfer),(walk,`CapFingerFiniteWalk),(terminal,`CapFingerFiniteWalk)]
  for (name,expected) in providers do
    let some idx := env.getModuleIdxFor? name | throwError "Missing provider {name}"
    let actual := env.header.modules[idx.toNat]!.module
    unless actual == expected do throwError "Changed origin {name}: {actual}"
    liftIO <| IO.println s!"PROVIDER {actual} {name}"
  let reads := #[(core,window),(core,finish),(window,q1),(finish,native),(finish,witness),
    (finish,update),(update,room),(native,clearance),(native,doubles),(native,signs),(native,trans),
    (iteration,walk),(walk,terminal)]
  for (reader,supplier) in reads do
    let mut todo := #[reader]
    let mut seen : Std.HashSet Name := {}
    let mut calls : Nat := 0
    while !todo.isEmpty do
      let name := todo.back!
      todo := todo.pop
      unless seen.contains name do
        seen := seen.insert name
        let some info := env.find? name | throwError "Missing reader {name}"
        let some value := info.value? (allowOpaque := true) | throwError "Missing reader value {name}"
        let used := value.getUsedConstants
        if used.contains supplier then calls := calls + 1
        for dep in used do
          if reader.isPrefixOf dep && dep != reader then todo := todo.push dep
    unless calls == 1 do throwError "Expected unique consuming declaration {reader} {supplier}, got {calls}"
    liftIO <| IO.println s!"SINGLE_CALL {reader} {supplier} {calls} AUX_CLOSURE {seen.size}"
  -- The iteration theorem consumes its step as a bound hypothesis, not a second geometric implementation.
  let mut todo := #[iteration]
  let mut seen : Std.HashSet Name := {}
  while !todo.isEmpty do
    let name := todo.back!
    todo := todo.pop
    unless seen.contains name do
      seen := seen.insert name
      let some info := env.find? name | throwError "Missing iteration helper {name}"
      if let some value := info.value? (allowOpaque := true) then
        for dep in value.getUsedConstants do
          if dep == core || dep == window || dep == finish || dep == native then
            throwError "Iteration directly consumes implementation geometry {dep}"
          if iteration.isPrefixOf dep && dep != iteration then todo := todo.push dep
  liftIO <| IO.println "ITERATION_ONLY_STEP_HYPOTHESIS_PASS"
'''
(r/'dev/probe/CapFingerAuditConsumption.lean').write_text(imports+start+cons)
aggregate='''import CapFingerAuditOwned
import CapFingerAuditContracts
import CapFingerAuditConsumption
import Lean
set_option autoImplicit false
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for name in #[`CapFingerAuditOwned,`CapFingerAuditContracts,`CapFingerAuditConsumption] do
    let some idx := env.getModuleIdx? name | throwError "Missing audit {name}"
    let some data := env.header.moduleData[idx.toNat]? | throwError "Missing audit data {name}"
    unless data.constNames.isEmpty do throwError "Unchecked audit declarations {name}"
  liftIO <| IO.println "AUDIT_AGGREGATE_PASS CONDITIONAL_MIXED_CLEARING CAP_DOUBLES_ADDED INITIAL_STATE_ASSUMED"
'''
(r/'dev/probe/CapFingerAudit.lean').write_text(aggregate)
print('Drafted four throwing audit modules')
