import OriginalMatrixForwardZeroMain
import CapPairingCompletionCharts
import Lean
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalMatrixForwardZeroGate
theorem checked_raw : Poincare4D.ActualOriginalMatrixForwardZero.originalMatrixForwardZeroTarget := Poincare4D.ActualOriginalMatrixForwardZero.actual_original_matrix_forward_zero
end Poincare4D.ActualOriginalMatrixForwardZeroGate

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`OriginalMatrixForwardZeroTarget,`OriginalMatrixForwardZeroAlgebra,`OriginalMatrixForwardZeroPacket,`OriginalMatrixForwardZeroRows,`OriginalMatrixForwardZeroCore,`OriginalMatrixForwardZeroMain,`AuditOriginalMatrixForwardZero]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditOriginalMatrixForwardZero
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
  let producers : Array Name := #[`Poincare4D.ActualOriginalMatrixForwardZero.actual_original_matrix_forward_zero]
  let targets : Array Name := #[`Poincare4D.ActualOriginalMatrixForwardZero.originalMatrixForwardZeroTarget]
  let literals : Array Name := #[`Poincare4D.ActualOriginalMatrixForwardZero.actual_original_matrix_forward_zero_literal]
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
      if ci.isUnsafe || ci.isPartial then throwError "Unsafe or partial actual closure {n}"
      if let some impl := Lean.Compiler.getImplementedBy? env n then
        let coreRuntime : Array Name := #[`Lean.Name.anonymous,`Lean.Name.str,`Nat.repr,`List.attachWith,`Array.foldlM]
        unless coreRuntime.contains n do throwError "Mathematical implementedBy actual closure {n}: {impl}"
        liftIO <| IO.println s!"INHERITED_RUNTIME_MAPPING {n} {impl}"
      if ci.isAxiom && !allowed.contains n then throwError "Nonstandard actual closure axiom {n}"
      let vals : Array Expr := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | _ => #[]
      for e in vals.push ci.type do
        for k in e.getUsedConstants do
          unless seen.contains k do stack := stack.push k
  let required : Array Name := #[`Poincare4D.ActualOriginalMatrixForwardZero.originalMatrixForwardZeroTarget_holds,`Poincare4D.ActualOriginalMatrixForwardZero.uniformMatrixForwardZeroRowsProperty_of_matrix,`Poincare4D.ActualOriginalMatrixForwardZero.entry_zero_iff_working_class_zero,`Poincare4D.ActualOriginalColevelBoundaryMatrix.actual_original_colevel_boundary_matrix,`Poincare4D.ActualOriginalNativeReadZero.nativeOriginalReadZero_of_sameStage,`Poincare4D.ActualRegularLevelOrientation.original_puncture_simply_connected,`Poincare4D.ActualAllStrataLocalTwoPair.targetGenerator_primitive,`Poincare4D.ActualOriginalTwoCoreRelativeRead.targetPoint_contractible]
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
  liftIO <| IO.println "SAME_ORIGINAL_REALIZATION_ENTIRE_UNIFORM_MATRIX_NATIVE_RADIAL_WITNESSES_TRUE_ENTRY_ZERO_IFF_FORWARD_ORIGINAL_TUBE_COUNT_ZERO_ALL_NORMALS_NO_ACTUAL_VANISHING_INPUT_OR_RESULT_NO_LEVEL_PI1_SUBSTITUTION_OR_FULL_THEOREM"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size+suffixes.size} EXACT_TARGETS 1 LITERALS 1 STD3 {allowed}"
