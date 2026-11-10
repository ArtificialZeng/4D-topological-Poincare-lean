import OriginalAccumulatedSphereQtMatchedWindowMain
import Lean

set_option autoImplicit false
set_option maxRecDepth 4096
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let main := `Poincare4D.ActualOriginalAccumulatedSphereQtMatchedWindow.originalAccumulatedSphereQtMatchedWindowTarget_holds
  let ambient := `Poincare4D.ActualOriginalAccumulatedSphereQtMatchedWindow.cumulative_protected_ambient_on_same_arc
  let transport := `Poincare4D.ActualOriginalAccumulatedSphereQtMatchedWindow.accumulated_terminal_transport_of_protected_detour
  let b1 := `Poincare4D.ActualNativeAccumulatedSphereSafeArc.nativeAccumulatedSphereSafeArcTarget_holds
  let lens := `Poincare4D.ActualOriginalRelativeLensGeometry.originalRelativeLensGeometryTarget_holds
  let matcher := `Poincare4D.ActualNativePipingAccumulatedSuppliedMatch.nativePipingAccumulatedSuppliedMatchTarget_holds
  let direct : Array (Name × Name) := #[
    (b1, `AccumulatedSphereSafeArcCore),
    (ambient, `OriginalAccumulatedSphereQtMatchedWindowAmbient),
    (lens, `OriginalRelativeLensGeometryCore),
    (transport, `OriginalAccumulatedSphereQtMatchedWindowTransport),
    (matcher, `AccumulatedSuppliedMatchCore),
    (`Poincare4D.ActualOriginalQtCapFingerCurrentMatchedWindow.ambient_window_of_fresh_piping_arc,
      `OriginalQtCapFingerCurrentMatchedWindowAmbientAux),
    (`Poincare4D.ActualNativePipingRelativeArcTransport.nativePipingRelativeArcTransportTarget_holds,
      `NativePipingRelativeArcTransportCore)]
  let reads : Array (Name × Name) := #[
    (main,b1), (main,ambient), (main,lens), (main,transport), (main,matcher),
    (ambient,direct[5]!.1), (transport,direct[6]!.1)]
  -- Follow the reader's generated proof_k/match_k declarations. Require a unique consuming
  -- declaration and one source invocation, never accepting an import as consumption.
  for (reader,supplier) in reads do
    let mut todo := #[reader]
    let mut visited : Std.HashSet Name := {}
    let mut calls : Nat := 0
    while !todo.isEmpty do
      let name := todo.back!
      todo := todo.pop
      unless visited.contains name do
        visited := visited.insert name
        let some info := env.find? name | throwError "Missing reader/auxiliary {name}"
        let some value := info.value? (allowOpaque := true) | throwError "Missing reader value {name}"
        for dep in value.getUsedConstants do
          if reader.isPrefixOf dep && dep != reader then todo := todo.push dep
        if value.getUsedConstants.contains supplier then calls := calls + 1
    unless calls == 1 do throwError "Expected one supplier call {reader} {supplier}, got {calls}"
    liftIO <| IO.println s!"SINGLE_CALL {reader} {supplier} {calls} AUX_CLOSURE {visited.size}"
  for (supplier,expected) in direct do
    let some idx := env.getModuleIdxFor? supplier | throwError "Missing supplier origin {supplier}"
    let provider := env.header.modules[idx.toNat]!.module
    unless provider == expected do throwError "Changed supplier origin {supplier}: {provider}"
    liftIO <| IO.println s!"PROVIDER {provider} {supplier}"
  let source ← liftIO <| IO.FS.readFile "/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_accumulated_sphere_qt_matched_window/source/OriginalAccumulatedSphereQtMatchedWindowCore.lean"
  let parts := source.splitOn " := by\n"
  unless parts.length ≥ 2 do throwError "Changed Core source structure"
  let body := String.intercalate " := by\n" (parts.drop 1)
  for supplier in #[b1,ambient,lens,transport,matcher] do
    let token := supplier.getString!
    unless (body.splitOn token).length == 2 do throwError "Expected one source invocation {supplier}"
    liftIO <| IO.println s!"SOURCE_SINGLE_CALL {supplier}"
