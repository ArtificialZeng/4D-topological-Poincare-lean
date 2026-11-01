import RepairedFiniteMain
import AuditRepairedFiniteLocal
import CapPairingCompletionCharts
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualRepairedFiniteGate
theorem actual_raw_0 : Poincare4D.ActualRepairedCapFinitePlumbing.repairedFinitePlumbingChosenTarget :=
  Poincare4D.ActualRepairedCapFinitePlumbing.actual_repaired_cap_finite_plumbing
theorem actual_raw_1 : Poincare4D.ActualRepairedCapFinitePlumbing.repairedFinitePlumbingPrimitiveTarget :=
  Poincare4D.ActualRepairedCapFinitePlumbing.actual_repaired_cap_finite_plumbing_primitive
end Poincare4D.ActualRepairedFiniteGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`RepairedFiniteCore,`RepairedFiniteMain,`AuditRepairedFinite]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (name,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? name with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditRepairedFinite
    if owned.contains m then
      let axs ← collectAxioms name
      unless axs.all allowed.contains do throwError "Nonstandard axioms {name}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env name).isSome then
        throwError "Unsafe/unproved/partial/implemented owned declaration {name}"
      count := count+1
      if isPrivateName name then priv := priv+1
      if name.isInternalDetail then gen := gen+1
      modules := modules.insert m (modules.getD m 0+1)
      liftIO <| IO.println s!"AUDIT {m} {name} {axs}"
  for m in owned do
    if modules.getD m 0 == 0 then throwError "Missing owned module {m}"
  let old := `Poincare4D.ManifoldRelativeCompletion.mem_nativeInteriorChart_source
  let current := `Poincare4D.ActualNativeInteriorPair.nativeInteriorPoint
  let some oi := env.getModuleIdxFor? old | throwError "Missing exact existing completion chart"
  let some ni := env.getModuleIdxFor? current | throwError "Current native chart lost"
  unless env.header.moduleNames[oi.toNat]! == `CapPairingCompletionCharts do
    throwError "Unexpected completion chart provider"
  unless env.header.moduleNames[ni.toNat]! == `NativeInteriorCharts do
    throwError "Current native chart provider was replaced"
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := #[
    `Poincare4D.ActualRepairedCapFinitePlumbing.actual_repaired_cap_finite_plumbing,
    `Poincare4D.ActualRepairedCapFinitePlumbing.actual_repaired_cap_finite_plumbing_literal,
    `Poincare4D.ActualRepairedCapFinitePlumbing.actual_repaired_cap_finite_plumbing_primitive,
    `Poincare4D.ActualRepairedCapFinitePlumbing.actual_repaired_cap_finite_plumbing_primitive_literal]
  while !stack.isEmpty do
    let name := stack.back!
    stack := stack.pop
    unless seen.contains name do
      seen := seen.insert name
      let some ci := env.find? name | throwError "Unknown closure constant {name}"
      if ci.isUnsafe then throwError "Unsafe closure constant {name}"
      let values : Array Expr := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | _ => #[]
      for e in values.push ci.type do
        for c in e.getUsedConstants do
          unless seen.contains c do stack := stack.push c
  let required : Array Name := #[
    `Poincare4D.ActualRepairedCapFinitePlumbing.actual_plane_mixed_native_surjective,
    `Poincare4D.ActualRepairedCapFinitePlumbing.actual_repaired_cap_interior,
    `Poincare4D.ActualRepairedCapFinitePlumbing.actual_finite_plumbing_from_ledger,
    `Poincare4D.ActualRepairedCapNativeLedger.actual_repaired_cap_native_ledger,
    `Poincare4D.ActualRepairedCapNativeLedger.actual_repaired_cap_native_ledger_primitive,
    `Poincare4D.ActualUnitCapIntegerInsertion.UnitCapIntegerInsertionData.changed_in_U,
    `Poincare4D.ActualUnitGClearIntegerRepair.UnitGClearIntegerRepairData.subset_U,
    `Poincare4D.ActualUnitCapSelfPairPreservation.UnitSelfIsolationRoom.subset_U,
    `Poincare4D.ActualUnitGClearIntegerRepair.UnitGClearIntegerRepairData.mixed,
    `Poincare4D.ActualOriginalIsolatedMixedPlumbing.mixed_source_unique,
    `Poincare4D.ActualOriginalIsolatedMixedPlumbing.isolatedMixedPlumbingTarget_holds,
    `Poincare4D.ActualOriginalFiniteMixedPlumbing.finiteMixedPlumbingTarget_holds,
    `Poincare4D.ActualOriginalClosedMixedPairs.finiteMixedPairRecognitionTarget_holds,
    `Poincare4D.ActualOriginalBoundarySelfCleaning.boundary_clean_pair_interior,
    `Poincare4D.ActualOriginalInteriorSelfPlumbing.interiorSelfPlumbingTarget_holds,
    `Poincare4D.ActualOriginalInteriorSelfPlumbing.no_self_triples_two_preimages,
    `Poincare4D.ActualOriginalFiniteSelfPlumbing.finiteSelfPlumbingTarget_holds,
    `Poincare4D.ActualDoublePointNormalForm.transport_apply,
    `mfderiv_comp]
  for name in required do
    unless (env.find? name).isSome do throwError "Misnamed actual supplier {name}"
    unless seen.contains name do throwError "Missing actual supplier {name}"
    liftIO <| IO.println s!"USES {name}"
  let pairs : Array (Name × Name) := #[
    (`Poincare4D.ActualRepairedCapFinitePlumbing.actual_repaired_cap_finite_plumbing,
     `Poincare4D.ActualRepairedCapFinitePlumbing.repairedFinitePlumbingChosenTarget),
    (`Poincare4D.ActualRepairedCapFinitePlumbing.actual_repaired_cap_finite_plumbing_primitive,
     `Poincare4D.ActualRepairedCapFinitePlumbing.repairedFinitePlumbingPrimitiveTarget)]
  for (producer,target) in pairs do
    let some ci := env.find? producer | throwError "Missing producer {producer}"
    unless ci.type == mkConst target do throwError "Changed frozen exact target type {producer}"
    liftIO <| IO.println s!"SUPPLIED {producer} {target}"
  for (producer,target) in pairs do
    let literal := producer.appendAfter "_literal"
    let some expanded := env.find? literal | throwError "Missing literal original contract"
    unless (← liftTermElabM <| Meta.isDefEq expanded.type (mkConst target)) do
      throwError "Expanded original SAME-data contract differs from frozen raw"
    liftIO <| IO.println s!"LITERAL {literal} {target}"
  liftIO <| IO.println "EXACT_TWO_REPAIRED_FINITE_RAW_TWO_LITERAL_SAME_R_Q_ALL_M_ACTUAL_INTERIORS_AND_PLUMBING"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS {pairs.size} STD3 {allowed}"
