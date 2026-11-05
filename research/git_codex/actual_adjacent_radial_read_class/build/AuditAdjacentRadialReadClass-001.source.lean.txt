import AdjacentRadialReadClassMain
import CapPairingCompletionCharts
import Lean
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualAdjacentRadialReadClassGate
theorem checked_raw : Poincare4D.ActualAdjacentRadialReadClass.sameStageRadialBandReadTarget := Poincare4D.ActualAdjacentRadialReadClass.actual_same_stage_radial_band_read
end Poincare4D.ActualAdjacentRadialReadClassGate

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`AdjacentRadialReadClassTarget,`AdjacentRadialReadClassCore,`AdjacentRadialReadClassMain,`AuditAdjacentRadialReadClass]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditAdjacentRadialReadClass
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
  let producers : Array Name := #[`Poincare4D.ActualAdjacentRadialReadClass.actual_same_stage_radial_band_read,`Poincare4D.ActualAdjacentRadialReadClass.actual_original_adjacent_radial_native_read]
  let targets : Array Name := #[`Poincare4D.ActualAdjacentRadialReadClass.sameStageRadialBandReadTarget,`Poincare4D.ActualAdjacentRadialReadClass.originalAdjacentRadialNativeReadTarget]
  let literals : Array Name := #[`Poincare4D.ActualAdjacentRadialReadClass.actual_same_stage_radial_band_read_literal,`Poincare4D.ActualAdjacentRadialReadClass.actual_original_adjacent_radial_native_read_literal]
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
  let required : Array Name := #[`Poincare4D.ActualAdjacentRadialReadClass.sameStageRadialBandReadTarget_holds,`Poincare4D.ActualAdjacentRadialReadClass.originalAdjacentRadialNativeReadTarget_holds,`Poincare4D.ActualRadialReadCollapse.actual_radial_read_collapse,`Poincare4D.ActualFixedRoundingRadialComparison.fixedRoundingRadialSourceProperty_holds,`Poincare4D.ActualSuspensionFinalRegularity.actual_normalized_final_regularity,`Poincare4D.ActualOriginalAdjacentStageRead.actual_original_adjacent_stage_class_read,`Poincare4D.ActualOriginalAdjacentStageRead.nativeThreeWorkingRead_of_lowerRead,`Poincare4D.ActualFinalLevelChoiceHomology.actualFinalLevelChoice,`Poincare4D.ActualOriginalNormalTubeCollapse.normalTubeCollapse_apply]
  for n in required do
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  let suffixes : Array String := #["OriginalMorseData.sublevels"]
  for suffix in suffixes do
    let actual := seen.toArray.filter fun n => n.toString.endsWith ("." ++ suffix)
    unless actual.size == 1 do throwError "Required actual supplier ambiguous or missing: {suffix}, {actual}"
    let n := actual[0]!
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  liftIO <| IO.println "SAME_BOTH_ORIGINAL_STAGES_CHOSEN_R2_FULL_NATIVE3_K_HK_N_LES_SAME_FIXED_A_S_T_ALL_WORKING_SOURCE_CLASS_REAL_NORMAL_COLLAPSE_NOT_ZERO_UNIT_FRAME_OR_FULL_THEOREM"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size+suffixes.size} EXACT_TARGETS 2 LITERALS 2 STD3 {allowed}"
