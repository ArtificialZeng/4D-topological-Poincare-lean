import OriginalTwoHandleCollapseMain
import CapPairingCompletionCharts
import Lean
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalTwoHandleCollapseGate
theorem checked_raw : Poincare4D.ActualOriginalTwoHandleCollapse.actualChartCollapseTarget := Poincare4D.ActualOriginalTwoHandleCollapse.actual_chart_collapse
end Poincare4D.ActualOriginalTwoHandleCollapseGate

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`TwoHandleCollapseTarget,`ActualOpenHandleChart,`ActualCarrierCollapse,`OriginalTwoHandleCollapseMain,`AuditOriginalTwoHandleCollapse]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditOriginalTwoHandleCollapse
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
  let producers : Array Name := #[`Poincare4D.ActualOriginalTwoHandleCollapse.actual_chart_collapse,`Poincare4D.ActualOriginalTwoHandleCollapse.actual_original_two_handle_collapse]
  let targets : Array Name := #[`Poincare4D.ActualOriginalTwoHandleCollapse.actualChartCollapseTarget,`Poincare4D.ActualOriginalTwoHandleCollapse.originalTwoHandleCollapseTarget]
  let literals : Array Name := #[`Poincare4D.ActualOriginalTwoHandleCollapse.actual_chart_collapse_literal,`Poincare4D.ActualOriginalTwoHandleCollapse.actual_original_two_handle_collapse_literal]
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
  let required : Array Name := #[`Poincare4D.ActualOriginalTwoHandleCollapse.chartCollapseProperty_holds,`Poincare4D.ActualOriginalTwoHandleCollapse.actualOpenHandleChart,`Poincare4D.ActualOriginalTwoHandleCollapse.actualOpenHandleChart_value,`Poincare4D.ActualOriginalTwoHandleCollapse.physicalOpenPoint_surjective,`Poincare4D.ActualOriginalTwoHandleCollapse.isEmbedding_physicalOpenPoint,`Poincare4D.ActualOriginalTwoHandleCollapse.interiorHandle_above_lower,`Poincare4D.ActualOriginalTwoHandleCollapse.actualCarrierCollapse,`Poincare4D.ActualOriginalTwoHandleCollapse.actualCarrierCollapse_apply,`Poincare4D.ActualOriginalTwoHandleCollapse.actualCarrierCollapse_fibre,`Poincare4D.ActualOriginalTwoHandleCollapse.actualCarrierCollapse_infty_iff,`Poincare4D.ProperMorseHandleAttachment.closedHandle_lower_iff,`Poincare4D.ProperMorseHandleAttachment.isClosedEmbedding_closedHandle,`Poincare4D.ActualOriginalNormalTubeCollapse.openProductCollapse_continuous,`Poincare4D.ActualOriginalNormalTubeCollapse.openProductCollapse_apply,`Poincare4D.ActualOriginalNormalTubeCollapse.openProductCollapse_preimage_finite]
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
  for (n,needed) in #[
    (`Poincare4D.ActualOriginalTwoHandleCollapse.carrier, #[`Poincare4D.ProperMorseHandleAttachment.closedHandle,`Poincare4D.ProperMorseHandleAttachment.handleHeight]),
    (`Poincare4D.ActualOriginalTwoHandleCollapse.carrierCollapse, #[`Poincare4D.ActualOriginalNormalTubeCollapse.openProductCollapse]),
    (`Poincare4D.ActualOriginalTwoHandleCollapse.actualCarrierCollapse, #[`Poincare4D.ActualOriginalTwoHandleCollapse.actualOpenHandleChart,`Poincare4D.ActualOriginalNormalTubeCollapse.openProductCollapse_continuous])
  ] do
    let some (.defnInfo di) := env.find? n | throwError "Missing actual geometric definition {n}"
    let mut used : Std.HashSet Name := {}
    let mut aux := #[di.value]
    while !aux.isEmpty do
      let e := aux.back!
      aux := aux.pop
      for k in e.getUsedConstants do
        unless used.contains k do
          used := used.insert k
          if k.toString.startsWith (n.toString ++ ".") then
            match env.find? k with
            | some (.thmInfo ti) => aux := aux.push ti.value
            | some (.defnInfo vi) => aux := aux.push vi.value
            | _ => pure ()
    for k in needed do
      unless used.contains k do throwError "Missing actual geometric ingredient {n}: {k}"
  liftIO <| IO.println "INTRINSIC_SAME_CLOSED_HANDLE_AND_ACTUAL_OPEN_PRODUCT_COLLAPSE_NOT_ASSIGNED_COEFFICIENT_OR_SUCCESSFUL_READ_INPUT"
  liftIO <| IO.println "ACTUAL_SAME_ORIGINAL_TWO_HANDLE_CARRIER_OPEN_PRODUCT_COMPLETE_COCORE_FIBRES_AND_LOWER_COLLAPSE_NOT_FULL_UPPER_PAIR_OR_PRIMITIVE_IMAGE_OR_CELLULAR_ZERO"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size+suffixes.size} EXACT_TARGETS 2 LITERALS 2 STD3 {allowed}"
