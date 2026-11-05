import ColevelThreeNativeColumnMain
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualColevelThreeNativeColumn

theorem checked_frozen_raw : colevelThreeNativeColumnTarget := actual_colevel_three_native_column

theorem checked_complete_forget_raw : colevelThreeNativeColumnForgetTarget :=
  actual_colevel_three_native_column_forget

end Poincare4D.ActualColevelThreeNativeColumn

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`ColevelThreeCoreIdentity,`ColevelThreeNativeColumnCore,`ColevelThreeNativeColumnMain,`ColevelThreeNativeColumnTarget,`AuditColevelThreeNativeColumn]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditColevelThreeNativeColumn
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
    if modules.getD m 0 == 0 then throwError "Missing owned module {m}"
  let producers : Array Name := #[`Poincare4D.ActualColevelThreeNativeColumn.actual_colevel_three_native_column,
    `Poincare4D.ActualColevelThreeNativeColumn.actual_colevel_three_native_column_forget]
  let targets : Array Name := #[`Poincare4D.ActualColevelThreeNativeColumn.colevelThreeNativeColumnTarget,
    `Poincare4D.ActualColevelThreeNativeColumn.colevelThreeNativeColumnForgetTarget]
  let literals : Array Name := #[`Poincare4D.ActualColevelThreeNativeColumn.actual_colevel_three_native_column_literal,
    `Poincare4D.ActualColevelThreeNativeColumn.actual_colevel_three_native_column_forget_literal]
  for i in [:producers.size] do
    let some ci := env.find? producers[i]! | throwError "Missing actual native column/forget producer"
    unless ci.type == mkConst targets[i]! do throwError "Changed exact frozen column/forget raw"
    let some (.defnInfo ti) := env.find? targets[i]! | throwError "Missing frozen raw"
    let some li := env.find? literals[i]! | throwError "Missing entire output property literal"
    unless (← liftTermElabM <| Meta.isDefEq li.type ti.value) do throwError "Changed entire property literal"
    liftIO <| IO.println s!"SUPPLIED {producers[i]!} {targets[i]!}"
    liftIO <| IO.println s!"LITERAL {literals[i]!} {targets[i]!}"
  let roots := producers ++ literals
  let mut seen : Std.HashSet Name := {}
  let mut stack := roots
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unknown actual closure constant {n}"
      if ci.isUnsafe || ci.isPartial then throwError "Unsafe/partial actual closure {n}"
      if let some imp := Lean.Compiler.getImplementedBy? env n then
        let coreRuntime : Array Name := #[`Lean.Name.anonymous,`Lean.Name.str,`Nat.repr,`List.attachWith,`Array.foldlM]
        unless coreRuntime.contains n do throwError "Replaced mathematical closure {n} {imp}"
        liftIO <| IO.println s!"INHERITED_CORE_IMPLEMENTATION {n} {imp}"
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
    `Poincare4D.ActualColevelThreeNativeColumn.core3IndexCast_eq_threeHandleIndexCast,
    `Poincare4D.ActualColevelThreeNativeColumn.allUpperCore3_normalized_point,
    `Poincare4D.ActualColevelThreeNativeColumn.allUpperCore3_eq_normalizedThreeCore,
    `Poincare4D.ActualColevelThreeNativeColumn.nativePacketCore_eq_allUpperCore3,
    `Poincare4D.ActualColevelThreeNativeColumn.nativePacketClass_eq_basis_single,
    `Poincare4D.ActualColevelThreeNativeColumn.colevelThreeNativeColumnProperty_holds,
    `Poincare4D.ActualColevelThreeNativeColumn.colevelThreeNativeColumnProperty_forget,
    `Poincare4D.ActualColevelThreeNativeColumn.colevelThreeNativeColumnTarget_holds,
    `Poincare4D.ActualColevelThreeNativeColumn.colevelThreeNativeColumnForgetTarget_holds,
    `Poincare4D.ActualColevelThreeBasis.colevelThreeBasisMap,
    `Poincare4D.ActualColevelThreeBasis.allUpperCore3,
    `Poincare4D.ActualColevelThreeBasis.allCellCore3,
    `Poincare4D.ActualColevelThreeBasis.closedCellThreeIndexHomeomorph,
    `Poincare4D.ActualOriginalNativeThreeBoundary.nativeThreeBoundaryProperty,
    `Poincare4D.ActualOriginalNativeThreeBoundary.actual_native_three_boundary,
    `Poincare4D.ActualOriginalNativeThreeBoundary.nativeThreeBoundaryProperty_holds,
    `Poincare4D.ActualOriginalThreeCoreConnecting.normalizedThreeCore,
    `Poincare4D.ActualOriginalThreeCoreConnecting.normalizedThreeCore_connecting,
    `Poincare4D.ActualOriginalThreeCoreConnecting.normalizedThreeCore_boundary_maps,
    `Poincare4D.ActualOriginalThreeCoreBoundaryRadial.threeCellParameters,
    `Poincare4D.ActualOriginalThreeCoreBoundaryRadial.threeHandleIndexHomeomorph,
    `Poincare4D.ActualNativeAttachingGapFlow.actual_native_attaching_gap_flow,
    `Poincare4D.ActualOriginalHandleBoundary.coreFundamentalClass,
    `Poincare4D.ActualOriginalHandleBoundary.coreFundamentalClass_boundary,
    `DifferentialGeometry.Topology.integralRelativeConnecting_natural,
    `DifferentialGeometry.Topology.integralSingularHomologyMap_homotopic,
    `Finsupp.linearCombination_single]
  for n in required do
    unless seen.contains n do throwError "Missing actual cell-pair supplier {n}"
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  liftIO <| IO.println "SAME_A_INTERIOR_C3_COLUMN_ENTIRE_OLD_NATIVE_PACKET_ACTUAL_WHOLE3_CAST_POINT_ID_AND_TRUE_OLD_NATIVE_LES_NO_SUCCESS_INPUT"
  liftIO <| IO.println "COLUMN_AND_ENTIRE_OLD_PROPERTY_FORGET_ONLY_NO_WHOLE_OLD_GENERIC_T_RAW_EXPANSION_BOUNDARY_MATRIX_VANISHING_UNIT_WHITNEY_DET_CASSON_CANCELLATION_OR_FULL_THEOREM"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS 2 LITERALS 2 STD3 {allowed}"
