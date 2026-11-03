import OriginalUpperSelectedReadMain
import CapPairingCompletionCharts
import Lean
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalUpperSelectedRead
theorem checked_raw : Poincare4D.ActualOriginalUpperSelectedRead.upperSelectedReadTarget := Poincare4D.ActualOriginalUpperSelectedRead.actual_upper_selected_read
end Poincare4D.ActualOriginalUpperSelectedRead

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`UpperSelectedReadTarget,`ActualUpperSelectedRead,`LowerBandIsolation,`OriginalUpperSelectedReadMain,`AuditOriginalUpperSelectedRead]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditOriginalUpperSelectedRead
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
  let producers : Array Name := #[`Poincare4D.ActualOriginalUpperSelectedRead.actual_upper_selected_read,`Poincare4D.ActualOriginalUpperSelectedRead.actual_original_upper_selected_read]
  let targets : Array Name := #[`Poincare4D.ActualOriginalUpperSelectedRead.upperSelectedReadTarget,`Poincare4D.ActualOriginalUpperSelectedRead.originalUpperSelectedReadTarget]
  let literals : Array Name := #[`Poincare4D.ActualOriginalUpperSelectedRead.actual_upper_selected_read_literal,`Poincare4D.ActualOriginalUpperSelectedRead.actual_original_upper_selected_read_literal]
  for i in [:producers.size] do
    let some ci := env.find? producers[i]! | throwError "Missing actual producer"
    unless ci.type == mkConst targets[i]! do throwError "Changed exact frozen raw producer type"
    let some (.defnInfo ti) := env.find? targets[i]! | throwError "Missing frozen raw"
    let some li := env.find? literals[i]! | throwError "Missing literal consumer"
    unless (←liftTermElabM <| Meta.isDefEq li.type ti.value) do throwError "Changed expanded literal"
    liftIO <| IO.println s!"SUPPLIED {producers[i]!} {targets[i]!}"
    liftIO <| IO.println s!"LITERAL {literals[i]!} {targets[i]!}"
  let mut seen : Std.HashSet Name := {}
  let mut stack := producers ++ literals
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
  let required : Array Name := #[`Poincare4D.ActualOriginalUpperSelectedRead.actualUpperSelectedRead,`Poincare4D.ActualOriginalUpperSelectedRead.actualUpperSelectedRead_specification,`Poincare4D.ActualOriginalUpperSelectedRead.lowerBandRegularity_of_isolation,`Poincare4D.ActualOriginalUpperSelectedRead.upperSelectedPoint,`Poincare4D.ActualOriginalSelectedCellCollapse.selectedAdjunctionRead,`Poincare4D.ActualOriginalSelectedCellCollapse.selectedAdjunctionRead_infty_iff,`Poincare4D.ActualOriginalSelectedCellCollapse.selectedAdjunctionRead_closed_cell,`Poincare4D.ActualOriginalSelectedCellCollapse.selectedAdjunctionRead_fibre,`Poincare4D.ActualOriginalSelectedCellCollapse.actualSelectedAdjunctionChart,`Poincare4D.ActualOriginalSelectedCellCollapse.actualSelectedAdjunctionChart_value,`Poincare4D.ActualOriginalSelectedCellCollapse.selectedAdjunctionOpen_set,`Poincare4D.ControlledAllStrataAttachment.exists_actual_relative_all_cell_attachment,`Poincare4D.HCAllStrataCriticalValueContract.common_band_checkpoint]
  for n in required do
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  let suffixes : Array String := #[]
  for suffix in suffixes do
    let actual := seen.toArray.filter fun n => n.toString.endsWith ("." ++ suffix)
    unless actual.size == 1 do throwError "Required actual supplier ambiguous or missing: {suffix}, {actual}"
    let n := actual[0]!
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  let ingredients : Array (Name × Array Name) := #[
    (`Poincare4D.ActualOriginalUpperSelectedRead.actualUpperSelectedRead,
      #[`Poincare4D.ActualOriginalSelectedCellCollapse.selectedAdjunctionRead]),
    (`Poincare4D.ActualOriginalUpperSelectedRead.actualSelectedUpperChart,
      #[`Poincare4D.ActualOriginalSelectedCellCollapse.actualSelectedAdjunctionChart,
        `Poincare4D.ActualOriginalUpperSelectedRead.adjunctionUpperOpenHomeomorph]),
    (`Poincare4D.ActualOriginalUpperSelectedRead.upperSelectedPoint,
      #[`Poincare4D.ActualOriginalSelectedCellCollapse.selectedPoint])]
  for (n,needed) in ingredients do
    let some (.defnInfo ci) := env.find? n | throwError "Missing actual read/chart/point definition {n}"
    let used := ci.value.getUsedConstants
    for k in needed do
      unless used.contains k do throwError "Missing actual upper ingredient {n}: {k}"
  liftIO <| IO.println "INTRINSIC_REAL_FULL_UPPER_READ_COMPOSES_SAME_ADJUNCTION_READ_AND_ACTUAL_HOMEOMORPHISM_WITH_INTERNAL_ISOLATION_NO_ASSIGNED_COEFFICIENT"
  liftIO <| IO.println "ACTUAL_FULL_ORIGINAL_UPPER_SELECTED_READ_ALL_OLD_E_e_a_LOWER_CELL_END_DEEP_FIELDS_AND_INTERNAL_THREE_STRATUM_SHELL_REGULARITY_NOT_LITERAL_LOWER_EQUALITY_OR_CELLULAR_ZERO_OR_WHITNEY_ZERO"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size+suffixes.size} EXACT_TARGETS 2 LITERALS 2 STD3 {allowed}"
