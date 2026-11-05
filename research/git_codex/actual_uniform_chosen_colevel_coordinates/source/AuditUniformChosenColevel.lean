import UniformChosenColevelMain
import CapPairingCompletionCharts
import Lean
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualUniformChosenColevelCoordinates.Gate
theorem checked_raw : Poincare4D.ActualUniformChosenColevelCoordinates.uniformChosenColevelCoordinatesTarget := Poincare4D.ActualUniformChosenColevelCoordinates.actual_uniform_chosen_colevel_coordinates
theorem checked_forget : Poincare4D.ActualUniformNativeThreeRead.uniformNativeRadialReadTarget :=
  Poincare4D.ActualUniformChosenColevelCoordinates.actual_uniform_chosen_colevel_coordinates_forget
end Poincare4D.ActualUniformChosenColevelCoordinates.Gate

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`UniformChosenColevelTarget,`UniformChosenColevelCore,`UniformChosenColevelMain,`AuditUniformChosenColevel]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditUniformChosenColevel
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
  let producers : Array Name := #[`Poincare4D.ActualUniformChosenColevelCoordinates.actual_uniform_chosen_colevel_coordinates]
  let targets : Array Name := #[`Poincare4D.ActualUniformChosenColevelCoordinates.uniformChosenColevelCoordinatesTarget]
  let literals : Array Name := #[`Poincare4D.ActualUniformChosenColevelCoordinates.actual_uniform_chosen_colevel_coordinates_literal]
  for i in [:producers.size] do
    let some ci := env.find? producers[i]! | throwError "Missing actual producer"
    unless ci.type == mkConst targets[i]! do throwError "Changed exact frozen raw producer type"
    let some (.defnInfo ti) := env.find? targets[i]! | throwError "Missing frozen raw"
    let some li := env.find? literals[i]! | throwError "Missing literal consumer"
    unless (←liftTermElabM <| Meta.isDefEq li.type ti.value) do throwError "Changed expanded literal"
    liftIO <| IO.println s!"SUPPLIED {producers[i]!} {targets[i]!}"
    liftIO <| IO.println s!"LITERAL {literals[i]!} {targets[i]!}"
  let forget : Name := `Poincare4D.ActualUniformChosenColevelCoordinates.actual_uniform_chosen_colevel_coordinates_forget
  let some fi := env.find? forget | throwError "Missing exact old-target forget theorem"
  unless fi.type == mkConst `Poincare4D.ActualUniformNativeThreeRead.uniformNativeRadialReadTarget do
    throwError "Changed entire old original target"
  liftIO <| IO.println "EXACT_OLD_TARGET_FORGET SAME_ORIGINAL_WITNESSES"
  let mut seen : Std.HashSet Name := {}
  let mut stack := producers ++ literals ++ #[forget]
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
  let required : Array Name := #[`Poincare4D.ActualUniformChosenColevelCoordinates.uniformChosenColevelCoordinatesTarget_holds,`Poincare4D.ActualUniformChosenColevelCoordinates.uniformChosenColevelRowsProperty_of_radialRows,`Poincare4D.ActualUniformChosenColevelCoordinates.uniformChosenColevelRowsProperty_forget,`Poincare4D.ActualUniformChosenColevelCoordinates.uniformChosenColevelCoordinatesTarget_forget,`Poincare4D.ActualChosenColevelCoordinates.actual_chosen_colevel_coordinates,`Poincare4D.ActualChosenColevelCoordinates.colevelCoordinates,`Poincare4D.ActualChosenColevelCoordinates.chosenRead_maps,`Poincare4D.ActualUniformNativeThreeRead.actual_uniform_native_radial_read,`Poincare4D.ActualUniformNativeThreeRead.uniformNativeRadialRowsProperty,`Poincare4D.ActualUniformNativeThreeRead.uniformNativeRadialReadTarget,`Poincare4D.ActualColevelTwoBasis.actual_colevel_two_basis,`Poincare4D.ActualColevelTwoBasis.colevelBasisMap,`Poincare4D.ActualAllStrataLocalTwoPair.normalizedSourceClass]
  for n in required do
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  let suffixes : Array String := #["ChosenStageRead","BandReadFacts","StageWitness","uniformBandFacts","sameStageRadialBandReadProperty","nativeThreeWorkingReadProperty"]
  for suffix in suffixes do
    let actual := seen.toArray.filter fun n => n.toString.endsWith ("." ++ suffix)
    unless actual.size == 1 do throwError "Required actual original tuple field ambiguous or missing: {suffix}, {actual}"
    let n := actual[0]!
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  liftIO <| IO.println "ACTUAL_ENTIRE_ORIGINAL_UNIFORM_NATIVE_RADIAL_TUPLE_RETAINED_SAME_R2_ANY_CLASS_TRUE_COLEVEL_INVERSE_COORDINATES_BEFORE_ALL_COLUMNS_EXACT_FORGET_NO_NEW_SUCCESS_INPUT_NO_ACTUAL_MATRIX_VANISHING_FRAMING_WHITNEY_DET_CASSON_CANCELLATION_FULL_THEOREM"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size+suffixes.size} EXACT_TARGETS 1 LITERALS 1 STD3 {allowed}"
