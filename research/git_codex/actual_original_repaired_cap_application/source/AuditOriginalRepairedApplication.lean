import OriginalRepairedApplicationConsumer
import AuditOriginalRepairedOld
import CapPairingCompletionCharts
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalRepairedApplicationGate
 theorem checked_raw : ActualOriginalRepairedCapApplication.originalRepairedCapApplicationTarget :=
   ActualOriginalRepairedCapApplication.actual_original_repaired_cap_application
end Poincare4D.ActualOriginalRepairedApplicationGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`OriginalRepairedApplicationTarget,`OriginalRepairedGeometry,
    `OriginalRepairedFamily,`OriginalRepairedApplicationCore,`OriginalRepairedApplicationMain,
    `OriginalRepairedApplicationConsumer,`AuditOriginalRepairedApplication]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditOriginalRepairedApplication
    if owned.contains m then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard owned axioms {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unaccepted owned declaration {n}"
      count := count+1
      if isPrivateName n then priv := priv+1
      if n.isInternalDetail then gen := gen+1
      modules := modules.insert m (modules.getD m 0+1)
      liftIO <| IO.println s!"AUDIT {m} {n} {axs}"
  for m in owned do
    if modules.getD m 0==0 then throwError "Missing owned module {m}"
  let producer := `Poincare4D.ActualOriginalRepairedCapApplication.actual_original_repaired_cap_application
  let target := `Poincare4D.ActualOriginalRepairedCapApplication.originalRepairedCapApplicationTarget
  let literal := `Poincare4D.ActualOriginalRepairedCapApplication.actual_original_repaired_cap_application_literal
  let some pi := env.find? producer | throwError "Missing actual producer"
  unless pi.type==mkConst target do throwError "Changed frozen raw producer type"
  liftIO <| IO.println s!"SUPPLIED {producer} {target}"
  let some li := env.find? literal | throwError "Missing literal consumer"
  let some (.defnInfo ti) := env.find? target | throwError "Missing raw definition"
  unless (← liftTermElabM <| Meta.isDefEq li.type ti.value) do throwError "Changed expanded literal raw"
  liftIO <| IO.println s!"LITERAL {literal} {target}"
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := #[producer,literal,
    `Poincare4D.ActualOriginalRepairedApplicationGate.checked_raw]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unknown actual closure constant {n}"
      if ci.isUnsafe then throwError "Unsafe actual closure {n}"
      if ci.isAxiom && !allowed.contains n then throwError "Nonstandard actual closure axiom {n}"
      let vals : Array Expr := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | _ => #[]
      for e in vals.push ci.type do
        for k in e.getUsedConstants do
          unless seen.contains k do stack := stack.push k
  let required : Array Name := #[
    `Poincare4D.ActualOriginalRepairedCapApplication.originalRepairedCapApplicationTarget_holds,
    `Poincare4D.ActualOriginalRepairedCapApplication.original_old_choice_basic,
    `Poincare4D.ActualOriginalRepairedCapApplication.original_old_choice_feeds,
    `Poincare4D.ActualOriginalRepairedCapApplication.original_old_rank,
    `Poincare4D.ActualOriginalRepairedCapApplication.original_old_interior,
    `Poincare4D.ActualOriginalRepairedCapApplication.original_old_collar,
    `Poincare4D.ActualOriginalRepairedCapApplication.original_old_self_transverse,
    `Poincare4D.ActualOriginalRepairedCapApplication.original_old_no_self_triples,
    `Poincare4D.ActualOriginalRepairedCapApplication.original_old_self_pairs_finite,
    `Poincare4D.ActualOriginalRepairedCapApplication.original_old_mixed_pairs_finite,
    `Poincare4D.ActualOriginalRepairedCapApplication.original_old_mixed_transverse,
    `Poincare4D.ActualOriginalRepairedCapApplication.original_old_two_cap_one_g,
    `Poincare4D.ActualOriginalRepairedCapApplication.original_old_one_cap_two_g,
    `Poincare4D.ActualOriginalRepairedCapApplication.original_old_collar_avoids,
    `Poincare4D.ActualOriginalRepairedCapApplication.original_old_boundary_avoids,
    `Poincare4D.ActualOriginalRepairedCapApplication.original_old_boundary_clean,
    `Poincare4D.ActualOriginalRepairedCapApplication.originalRepairRoom,
    `Poincare4D.ActualOriginalRepairedCapApplication.original_repaired_geometry,
    `Poincare4D.ActualOriginalRepairedCapApplication.original_repaired_family,
    `Poincare4D.ActualOriginalProtectedFieldEuler.originalProtectedFieldEulerPairTarget_holds,
    `Poincare4D.ActualOriginalSameCapBoundaryFrame.markedBoundaryFrameTarget_holds,
    `Poincare4D.ActualIntegerFramingObstruction.producedFramingData,
    `Poincare4D.ActualRepairedCapNativeLedger.actual_repaired_cap_native_ledger_primitive,
    `Poincare4D.ActualUnitCapTorusAngularExtension.actual_unit_family_torus_angular_extension,
    `Poincare4D.ActualOriginalIsolatedMixedPlumbing.mixed_source_interiors,
    `Poincare4D.ActualIncomingNativeCutNextSpec.incoming_marked_chart_annulus,
    `Poincare4D.ActualUnitCapIntegerInsertion.UnitCapIntegerInsertionData.changed_in_U,
    `Poincare4D.ActualUnitGClearIntegerRepair.UnitGClearIntegerRepairData.subset_U,
    `Poincare4D.ActualUnitCapSelfPairPreservation.UnitSelfIsolationRoom.subset_U,
    `Poincare4D.ActualUnitCapRelativeIntegerChange.UnitRelativeIntegerData.repair_integer_zero,
    `ModelWithCorners.isOpen_interior]
  for n in required do
    unless (env.find? n).isSome do throwError "Misnamed actual supplier {n}"
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
  liftIO <| IO.println "ACTUAL_ORIGINAL_T_HT_W_ARBITRARY_CALLER_SAME_FULL_OLD_READY_CHOICE_CAP_SAME_R_F_ALL_M_EXACT_ANGULAR_REPAIR_NO_NEW_READY_COPY"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS 1 LITERALS 1 STD3 {allowed}"
