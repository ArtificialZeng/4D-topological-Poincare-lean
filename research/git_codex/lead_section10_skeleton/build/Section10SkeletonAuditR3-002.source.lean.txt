import Section10SkeletonR3
import Section10SupplierImportsR3
import Lean

/-!
Throwing R3 all-owned safety and dependency audit. Original theorem INCOMPLETE.
This does not certify remaining geometric interpretations, honest triad instances,
standardness, placement, Whitney action, cancellation or marked assembly.
-/
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let modules : Array Name := #[`Section10CanonicalR3, `Section10PhasesR3, `Section10ActionR3,
    `Section10SkeletonTargetR3, `Section10SkeletonR3, `Section10SupplierImportsR3]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let ns := `Poincare4D.Section10SkeletonR3
  let forbidden : Array Name := #[
    `Poincare4D.Section10SkeletonR2.MiddleTowersR2,
    `Poincare4D.Section10SkeletonR2.ChosenReturnR2,
    `Poincare4D.Section10SkeletonR2.ReturnedHandlesR2,
    `Poincare4D.Section10SkeletonR2.PendingGeometryR2,
    `Poincare4D.CompactTriadInterface.RelativeModification,
    `Poincare4D.CompactTriadInterface.ActualRelativePresentation]
  let mut owned : Array Name := #[]
  for m in modules do
    let mut found := false
    for i in [0:env.header.moduleNames.size] do
      if env.header.moduleNames[i]! == m then
        found := true
        let names := env.header.moduleData[i]!.constNames
        if names.isEmpty then throwError "Empty R3 module {m}"
        owned := owned ++ names
    unless found do throwError "Missing R3 module {m}"
  for n in owned do
    let some ci := env.find? n | throwError "Missing owned constant {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
        (Lean.Compiler.getImplementedBy? env n).isSome then throwError "Unsafe/axiom/partial/implementedBy {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard axioms {n}: {axs}"
    let body := match ci with
      | .defnInfo v => v.value.getUsedConstants
      | .thmInfo v => v.value.getUsedConstants
      | _ => #[]
    let used := ci.type.getUsedConstants ++ body
    if used.any (fun c => forbidden.any (fun f => f.isPrefixOf c)) then
      throwError "Consumed obsolete stand-in or blocked full triad: {n}"
    if (ns ++ `RawMiddleR3).isPrefixOf n && used.any (fun c =>
        (ns ++ `PassNormalizationR3).isPrefixOf c) then
      throwError "Raw phase already contains normalization: {n}"
  for short in #[`H1TargetR3, `H2TargetR3, `H3TargetR3, `HandlePassTargetR3, `H4TargetR3,
      `H5TargetR3, `H6TargetR3, `H7TargetR3, `H8TargetR3, `OwnH7TargetR3,
      `OwnH8TargetR3, `H9TargetR3] do
    let n := ns ++ short
    unless owned.contains n do throwError "Target not enumerated {n}"
    let some (.defnInfo ci) := env.find? n | throwError "Target not definition {n}"
    let some idx := env.getModuleIdxFor? n | throwError "No target module {n}"
    let m := env.header.moduleNames[idx.toNat]!
    unless m == `Section10SkeletonTargetR3 do throwError "Wrong target module {n}"
    logInfo m!"NODE_R3 {n} MODULE {m}\nTYPE {ci.type}\nSTATEMENT {ci.value}"
  for n in #[ns ++ `PresentationExportR3.boundary, ns ++ `BlueprintR3.BhandleTrace,
      ns ++ `WhitneyActionR3.removed, ns ++ `WhitneyActionR3.added] do
    if (env.getProjectionFnInfo? n).isSome then throwError "Derived method became mutable field {n}"
    match env.find? n with
    | some (.defnInfo _) => pure ()
    | _ => throwError "Expected derived definition {n}"
  for (a,b) in #[
      (ns ++ `reindexedIncidenceR3, `Poincare4D.CompactTriadInterface.incidence),
      (ns ++ `ExchangedBoundaryIdentificationTargetR3, ns ++ `PresentationExportR3.boundary),
      (ns ++ `BlueprintR3.BhandleTrace, `Poincare4D.CompactTriadInterface.RelativeLayer.cells),
      (ns ++ `returned_same_trackR3, `Poincare4D.ThreadingContract.returned_on_same_track),
      (ns ++ `H7_to_H8R3, `Poincare4D.Section10Skeleton.H7_to_H8)] do
    let some ci := env.find? a | throwError "Missing dependency source {a}"
    let used := match ci with
      | .defnInfo v => v.value.getUsedConstants
      | .thmInfo v => v.value.getUsedConstants
      | _ => #[]
    unless used.contains b do throwError "Required actual dependency missing {a}: {b}"
  for (a,b) in #[
      (ns ++ `WhitneyActionR3.Bcoordinate_action, `Poincare4D.ThreadingContract.ReturnedHandle.chart),
      (ns ++ `WhitneyActionR3.Xcoordinate_action, `Poincare4D.ThreadingContract.ReturnedHandle.chart),
      (ns ++ `ReturnedChartR3.returned, `Poincare4D.ThreadingContract.ReturnedHandle)] do
    let some ci := env.find? a | throwError "Missing typed dependency {a}"
    unless ci.type.getUsedConstants.contains b do throwError "Missing chosen-map/triad binding {a}: {b}"
  for (n,m) in #[
      (`Poincare4D.CompactTriadInterface.incidence, `TriadPresentationTarget),
      (`Poincare4D.ThreadingContract.ChosenHandle, `ThreadingChartTarget),
      (`Poincare4D.ThreadingContract.ReturnedHandle, `ThreadingReturnTarget),
      (`Poincare4D.ThreadingContract.returned_on_same_track, `ThreadingTransport),
      (`Poincare4D.CollarEndpoint.RelativeCollarNormalization, `CollarEndpointTarget),
      (`Poincare4D.CollarEndpoint.commonQuotientConsumerStatement_holds, `CollarEndpoint),
      (`Poincare4D.CollarEndpoint.normalization_iff, `CollarEndpoint),
      (`Poincare4D.PlacementContract.controlledSBPlacementTarget, `ControlledSBPlacementTarget)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing frozen supplier {n}"
    unless env.header.moduleNames[idx.toNat]! == m do throwError "Rebound supplier {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Supplier nonstandard axioms {n}: {axs}"
    liftIO <| IO.println s!"SUPPLIER_R3 {n} {m}"
  liftIO <| IO.println s!"R3_ALL_OWNED_COUNT {owned.size}"
  liftIO <| IO.println "SECTION10_R3_ALL_OWNED_SAFE_STD3_AND_BINDINGS_PASS"
  liftIO <| IO.println "DESIGN_OPEN_GEOMETRY; NO_NODE_PROVED; ORIGINAL_THEOREM_INCOMPLETE"

#print axioms Poincare4D.Section10SkeletonR3.returned_same_trackR3
#print axioms Poincare4D.Section10SkeletonR3.characteristic_trace_nonemptyR3
#print axioms Poincare4D.Section10SkeletonR3.ownH7_to_H9R3
