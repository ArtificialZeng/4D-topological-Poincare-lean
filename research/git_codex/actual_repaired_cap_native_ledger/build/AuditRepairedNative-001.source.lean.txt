import RepairedNativeMain
import AuditRepairedNativeLocal
import CapPairingCompletionCharts
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualRepairedNativeGate
theorem actual_raw_0 : Poincare4D.ActualRepairedCapNativeLedger.repairedNativeLedgerChosenTarget :=
  Poincare4D.ActualRepairedCapNativeLedger.actual_repaired_cap_native_ledger
theorem actual_raw_1 : Poincare4D.ActualRepairedCapNativeLedger.repairedNativeLedgerPrimitiveTarget :=
  Poincare4D.ActualRepairedCapNativeLedger.actual_repaired_cap_native_ledger_primitive
end Poincare4D.ActualRepairedNativeGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`RepairedNativeCore,`RepairedNativeMain,`AuditRepairedNative]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (name,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? name with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditRepairedNative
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
    `Poincare4D.ActualRepairedCapNativeLedger.actual_repaired_cap_native_ledger,
    `Poincare4D.ActualRepairedCapNativeLedger.actual_repaired_cap_native_ledger_literal,
    `Poincare4D.ActualRepairedCapNativeLedger.actual_repaired_cap_native_ledger_primitive,
    `Poincare4D.ActualRepairedCapNativeLedger.actual_repaired_cap_native_ledger_primitive_literal]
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
    `Poincare4D.ActualRepairedCapNativeLedger.same_R_generic,
    `Poincare4D.ActualRepairedCapNativeLedger.same_R_ledger,
    `Poincare4D.ActualRepairedCapNativeLedger.actual_native_from_germ,
    `Poincare4D.ActualRepairedCapNativeLedger.actual_transported_native,
    `Poincare4D.ActualRepairedCapNativeLedger.actual_self_transverse_transfer,
    `Poincare4D.ActualRepairedCapNativeLedger.actual_self_difference_transfer,
    `Poincare4D.ActualRepairedCapNativeLedger.actual_self_difference_surjective,
    `Poincare4D.ActualRepairedCapNativeLedger.actual_mixed_difference_from_germ,
    `Poincare4D.ActualRepairedCapNativeLedger.actual_mixed_transverse_transfer,
    `Poincare4D.ActualRepairedCapNativeLedger.actual_self_images_eq,
    `Poincare4D.ActualRepairedCapNativeLedger.actual_self_triples_eq,
    `Poincare4D.ActualRepairedCapNativeLedger.actual_boundary_clean_transfer,
    `Poincare4D.ActualRepairedCapNativeLedger.actual_two_cap_transfer,
    `Poincare4D.ActualRepairedCapNativeLedger.actual_one_cap_transfer,
    `Poincare4D.ActualRepairedCapNativeLedger.actual_mixed_image_injective,
    `Poincare4D.ActualRepairedCapNativeLedger.actual_g_double_images_clear,
    `Poincare4D.ActualUnitCapSelfPairPreservation.actual_unit_self_g_clear_integer_repair,
    `Poincare4D.ActualUnitCapSelfPairPreservation.UnitCapSelfPairData.germs,
    `Poincare4D.ActualUnitCapSelfPairPreservation.UnitCapSelfPairData.actual_point_equalities,
    `Poincare4D.ActualUnitGClearIntegerRepair.UnitGClearIntegerRepairData.mixed_germ,
    `Poincare4D.ActualImmersionSelfPairs.actual_pair_swap_involution,
    `Poincare4D.ActualDoublePointNormalForm.transport_apply,
    `Poincare4D.ActualOriginalIsolatedMixedPlumbing.nativeComplementaryDifferenceTarget_holds,
    `Filter.EventuallyEq.mfderiv_eq]
  for name in required do
    unless (env.find? name).isSome do throwError "Misnamed actual supplier {name}"
    unless seen.contains name do throwError "Missing actual supplier {name}"
    liftIO <| IO.println s!"USES {name}"
  let pairs : Array (Name × Name) := #[
    (`Poincare4D.ActualRepairedCapNativeLedger.actual_repaired_cap_native_ledger,
     `Poincare4D.ActualRepairedCapNativeLedger.repairedNativeLedgerChosenTarget),
    (`Poincare4D.ActualRepairedCapNativeLedger.actual_repaired_cap_native_ledger_primitive,
     `Poincare4D.ActualRepairedCapNativeLedger.repairedNativeLedgerPrimitiveTarget)]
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
  liftIO <| IO.println "EXACT_TWO_REPAIRED_NATIVE_RAW_TWO_LITERAL_SAME_R_F_ALL_M_REAL_TRANSPORT_AND_PHYSICAL_IMAGES"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS {pairs.size} STD3 {allowed}"
