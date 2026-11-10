import CapFingerMain
import CapFingerIteration
import Lean

set_option autoImplicit false
set_option maxRecDepth 4096
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let core := `Poincare4D.ActualOriginalAccumulatedCapFingerStep.originalAccumulatedCapFingerStepTarget_holds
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
