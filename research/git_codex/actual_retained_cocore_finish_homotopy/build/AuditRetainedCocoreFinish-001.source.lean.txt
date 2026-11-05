import RetainedCocoreFinishMain
import CapPairingCompletionCharts
import Lean
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualRetainedCocoreFinishHomotopy
theorem checked_raw : Poincare4D.ActualRetainedCocoreFinishHomotopy.retainedCocoreFinishTarget := Poincare4D.ActualRetainedCocoreFinishHomotopy.actual_retained_cocore_finish
end Poincare4D.ActualRetainedCocoreFinishHomotopy

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`RetainedCocoreFinishTarget,`RetainedCocoreFinishCore,`RetainedCocoreFinishMain,`AuditRetainedCocoreFinish]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditRetainedCocoreFinish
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
  let producers : Array Name := #[`Poincare4D.ActualRetainedCocoreFinishHomotopy.actual_retained_cocore_finish,`Poincare4D.ActualRetainedCocoreFinishHomotopy.actual_original_retained_cocore_finish]
  let targets : Array Name := #[`Poincare4D.ActualRetainedCocoreFinishHomotopy.retainedCocoreFinishTarget,`Poincare4D.ActualRetainedCocoreFinishHomotopy.originalRetainedSphereFinishTarget]
  let literals : Array Name := #[`Poincare4D.ActualRetainedCocoreFinishHomotopy.actual_retained_cocore_finish_literal,`Poincare4D.ActualRetainedCocoreFinishHomotopy.actual_original_retained_cocore_finish_literal]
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
  let required : Array Name := #[`Poincare4D.ActualRetainedCocoreFinishHomotopy.retainedSphereFinish_of_model,`Poincare4D.ActualRetainedCocoreFinishHomotopy.actual_retained_cocore_finish,`Poincare4D.ActualModelZeroCocoreAxis.actual_model_zero_cocore_axis,`Poincare4D.ActualSuspensionZeroFinish.axisFinishHomotopyProperty_holds,`Poincare4D.ActualSuspensionZeroFinish.zero_from,`Poincare4D.ActualJointGlobalRegularFamily.normalizedFamily_one,`Poincare4D.ActualFreeFaceLevelIsotopy.normalizedFamily_chart_formula,`Poincare4D.ActualOriginalSameBandReadExtension.actual_original_same_band_read_extension]
  for n in required do
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  let suffixes : Array String := #["initialCocoreAxisTarget_holds"]
  for suffix in suffixes do
    let actual := seen.toArray.filter fun n => n.toString.endsWith ("." ++ suffix)
    unless actual.size == 1 do throwError "Required actual supplier ambiguous or missing: {suffix}, {actual}"
    let n := actual[0]!
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  for forbidden in #[`Poincare4D.ActualFreeFaceLevelIsotopy.radial_suspension_endpoint,
      `Poincare4D.ActualFreeFaceLevelIsotopy.radialSuspensionTarget_holds] do
    if seen.contains forbidden then throwError "Unaccepted replacement special suspension {forbidden}"
  liftIO <| IO.println "INTRINSIC_RETAINED_S_CONSTRUCTOR_EQUATIONS_ACTUAL_AXIS_ZERO_AND_REAL_ORIGINAL_FULL_TUPLE_NO_SRAD_REPLACEMENT"
  liftIO <| IO.println "ACTUAL_ORIGINAL_SAME_S_E_E_A_C_FULL_TUPLE_RETAINED_CURRENT_COCORE_SPHERE_TO_SAME_ANGLE_SMALL_POSITIVE_SPHERE_HOMOTOPY_INSIDE_LITERAL_UPPER_LEVEL_NO_REPLACEMENT_SRAD_NO_NATIVE_TUBE_FRAME_INCIDENCE_WHITNEY"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size+suffixes.size} EXACT_TARGETS 2 LITERALS 2 STD3 {allowed}"
