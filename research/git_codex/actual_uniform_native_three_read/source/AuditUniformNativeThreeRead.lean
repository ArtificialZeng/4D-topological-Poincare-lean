import UniformNativeRadialMain
import Lean
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualUniformNativeThreeRead
theorem checked_raw : uniformNativeRadialReadTarget := actual_uniform_native_radial_read
end Poincare4D.ActualUniformNativeThreeRead

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`UniformNativeThreeTarget,`UniformNativeThreeCore,`UniformNativeThreeMain,`UniformNativeRadialTarget,`UniformNativeRadialCore,`UniformNativeRadialMain,`AuditUniformNativeThreeRead]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditUniformNativeThreeRead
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
  let producers : Array Name := #[`Poincare4D.ActualUniformNativeThreeRead.actual_uniform_native_three_read,`Poincare4D.ActualUniformNativeThreeRead.actual_uniform_native_radial_read]
  let targets : Array Name := #[`Poincare4D.ActualUniformNativeThreeRead.uniformNativeThreeReadTarget,`Poincare4D.ActualUniformNativeThreeRead.uniformNativeRadialReadTarget]
  let literals : Array Name := #[`Poincare4D.ActualUniformNativeThreeRead.actual_uniform_native_three_read_literal,`Poincare4D.ActualUniformNativeThreeRead.actual_uniform_native_radial_read_literal]
  for i in [:producers.size] do
    let some ci := env.find? producers[i]! | throwError "Missing actual producer"
    unless ci.type == mkConst targets[i]! do throwError "Changed exact frozen raw producer type"
    let some (.defnInfo ti) := env.find? targets[i]! | throwError "Missing frozen raw"
    let some li := env.find? literals[i]! | throwError "Missing literal consumer"
    unless (←liftTermElabM <| Meta.isDefEq li.type ti.value) do throwError "Changed expanded literal"
    liftIO <| IO.println s!"SUPPLIED {producers[i]!} {targets[i]!}"
    liftIO <| IO.println s!"LITERAL {literals[i]!} {targets[i]!}"
  let consumers : Array Name := #[`Poincare4D.ActualUniformNativeThreeRead.actual_uniform_native_three_read_forget,`Poincare4D.ActualUniformNativeThreeRead.actual_uniform_native_radial_read_forget]
  let oldTargets : Array Name := #[`Poincare4D.ActualUniformAdjacentStageWitnesses.uniformAdjacentStageRowsTarget,`Poincare4D.ActualUniformNativeThreeRead.uniformNativeThreeReadTarget]
  for i in [:consumers.size] do
    let some ci := env.find? consumers[i]! | throwError "Missing exact preservation consumer"
    unless ci.type == mkConst oldTargets[i]! do throwError "Changed original old tuple type"
    liftIO <| IO.println s!"PRESERVES {consumers[i]!} {oldTargets[i]!}"
  let mut seen : Std.HashSet Name := {}
  let mut stack := producers ++ literals ++ consumers
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unknown actual closure constant {n}"
      if ci.isUnsafe || ci.isPartial then throwError "Unsafe/partial actual closure {n}"
      if let some imp := Lean.Compiler.getImplementedBy? env n then
        let some i := env.getModuleIdxFor? n | throwError "Unowned implementation mapping {n}"
        let m := env.header.moduleNames[i.toNat]!
        unless m.toString.startsWith "Init." || m.toString.startsWith "Lean." do
          throwError "Replaced mathematical closure {m} {n} {imp}"
        liftIO <| IO.println s!"INHERITED_CORE_IMPLEMENTATION {m} {n} {imp}"
      if ci.isAxiom && !allowed.contains n then throwError "Nonstandard actual closure axiom {n}"
      let vals : Array Expr := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | _ => #[]
      for e in vals.push ci.type do
        for k in e.getUsedConstants do
          unless seen.contains k do stack := stack.push k
  let required : Array Name := #[`Poincare4D.ActualUniformNativeThreeRead.uniformNativeThreeRowsProperty_forget,`Poincare4D.ActualUniformNativeThreeRead.uniformNativeThreeRowsProperty_of_uniformRows,`Poincare4D.ActualUniformNativeThreeRead.uniformNativeThreeReadTarget_holds,`Poincare4D.ActualUniformNativeThreeRead.uniformNativeRadialRowsProperty_forget,`Poincare4D.ActualUniformNativeThreeRead.uniformNativeRadialRowsProperty_of_nativeRows,`Poincare4D.ActualUniformNativeThreeRead.uniformNativeRadialReadTarget_holds,`Poincare4D.ActualUniformAdjacentStageWitnesses.actual_uniform_adjacent_stage_rows,`Poincare4D.ActualNativeThreeLowerRead.actual_native_three_lower_read,`Poincare4D.ActualOriginalAdjacentStageRead.nativeThreeWorkingRead_of_lowerRead,`Poincare4D.ActualAdjacentRadialReadClass.sameStageRadialBandReadTarget_holds,`Poincare4D.RegularLevelSmoothTransport.SmoothTransportFamily.inverse_flow,`Poincare4D.ActualOriginalCellularReadNormalization.ReadGeometry.deep,`Poincare4D.ActualOriginalCellularReadNormalization.ReadGeometry.sublevels,`Poincare4D.ActualOriginalHandleBoundary.coreFundamentalClass,`DifferentialGeometry.Topology.integralRelativeConnecting,`Poincare4D.ActualFixedRoundingRadialComparison.fixedRoundingRadialSourceProperty_holds,`Poincare4D.ActualSuspensionFinalRegularity.actual_normalized_final_regularity,`Poincare4D.ActualRadialReadCollapse.actual_radial_read_collapse]
  for n in required do
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  let suffixes : Array String := #[]
  let some (.defnInfo nt) := env.find? `Poincare4D.ActualUniformNativeThreeRead.uniformNativeThreeRowsProperty | throwError "Missing full native property"
  for n in #[`Poincare4D.ActualOriginalAdjacentStageRead.ChosenStageRead,
      `Poincare4D.ActualOriginalAdjacentStageRead.BandReadFacts,
      `Poincare4D.ActualOriginalAdjacentStageRead.nativeThreeWorkingReadProperty] do
    unless nt.value.getUsedConstants.contains n do throwError "Uniform native property lost complete original ingredient {n}"
  let some (.defnInfo rt) := env.find? `Poincare4D.ActualUniformNativeThreeRead.uniformNativeRadialRowsProperty | throwError "Missing full radial property"
  for n in #[`Poincare4D.ActualOriginalAdjacentStageRead.ChosenStageRead,
      `Poincare4D.ActualOriginalAdjacentStageRead.BandReadFacts,
      `Poincare4D.ActualOriginalAdjacentStageRead.nativeThreeWorkingReadProperty,
      `Poincare4D.ActualAdjacentRadialReadClass.sameStageRadialBandReadProperty] do
    unless rt.value.getUsedConstants.contains n do throwError "Radial property lost complete native/row or real fixed-stage ingredient {n}"
  liftIO <| IO.println "INTRINSIC_WHOLE_OLD_UNIFORM_ROW_NATIVE_K_HK_N_LES_AND_SAME_STAGE_RADIAL_ALL_ROWS_SAME_WITNESSES_EXACT_FORGET_TYPES"
  liftIO <| IO.println "ACTUAL_UNIFORM_WORKING_READ_FAMILY_BEFORE_ALL_NATIVE_THREE_COLUMNS_AND_FIXED_STAGE_RADIAL_EVERY_ROW_NO_PAIRWISE_RESELECTION_BASIS_ZERO_SIGN_FRAME"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size+suffixes.size} EXACT_TARGETS 2 LITERALS 2 STD3 {allowed}"
