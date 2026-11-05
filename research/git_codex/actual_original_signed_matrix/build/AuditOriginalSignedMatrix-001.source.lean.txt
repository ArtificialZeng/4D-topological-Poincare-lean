import OriginalSignedMatrixMain
import OriginalSignedPhysicalLiteral
import CapPairingCompletionCharts
import Lean
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalSignedMatrixGate
theorem checked_raw : Poincare4D.ActualOriginalSignedMatrix.originalSignedMatrixTarget := Poincare4D.ActualOriginalSignedMatrix.actual_original_signed_matrix
theorem checked_physical_raw : Poincare4D.ActualOriginalSignedMatrix.originalPhysicalFamilyTarget := Poincare4D.ActualOriginalSignedMatrix.actual_original_physical_family
theorem checked_entire_old_forget : Poincare4D.ActualOriginalMatrixForwardZero.originalMatrixForwardZeroTarget := Poincare4D.ActualOriginalSignedMatrix.actual_original_signed_matrix_forget
end Poincare4D.ActualOriginalSignedMatrixGate

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`OriginalSignedMatrixTarget,`OriginalSignedMatrixLiteral,`OriginalSignedMatrixExpansion,`OriginalSignedPhysicalTarget,`OriginalSignedPhysicalRows,`OriginalSignedPhysicalCore,`OriginalSignedPhysicalLiteral,`OriginalSignedMatrixFamily,`OriginalSignedMatrixRows,`OriginalSignedMatrixCore,`OriginalSignedMatrixMain,`AuditOriginalSignedMatrix]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditOriginalSignedMatrix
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
  let producers : Array Name := #[`Poincare4D.ActualOriginalSignedMatrix.actual_original_signed_matrix,`Poincare4D.ActualOriginalSignedMatrix.actual_original_physical_family]
  let targets : Array Name := #[`Poincare4D.ActualOriginalSignedMatrix.originalSignedMatrixTarget,`Poincare4D.ActualOriginalSignedMatrix.originalPhysicalFamilyTarget]
  let literals : Array Name := #[`Poincare4D.ActualOriginalSignedMatrix.actual_original_signed_matrix_literal,`Poincare4D.ActualOriginalSignedMatrix.actual_original_physical_family_literal]
  for i in [:producers.size] do
    let some ci := env.find? producers[i]! | throwError "Missing actual producer"
    unless ci.type == mkConst targets[i]! do throwError "Changed exact frozen raw producer type"
    let some (.defnInfo ti) := env.find? targets[i]! | throwError "Missing frozen raw"
    let some li := env.find? literals[i]! | throwError "Missing literal consumer"
    unless (←liftTermElabM <| Meta.isDefEq li.type ti.value) do throwError "Changed expanded literal"
    liftIO <| IO.println s!"SUPPLIED {producers[i]!} {targets[i]!}"
    liftIO <| IO.println s!"LITERAL {literals[i]!} {targets[i]!}"
  let some fi := env.find? `Poincare4D.ActualOriginalSignedMatrix.actual_original_signed_matrix_forget | throwError "Missing old complete target forget"
  unless fi.type == mkConst `Poincare4D.ActualOriginalMatrixForwardZero.originalMatrixForwardZeroTarget do throwError "Changed entire old target type"
  let some fl := env.find? `Poincare4D.ActualOriginalSignedMatrix.actual_original_signed_matrix_forget_literal | throwError "Missing old full native/count literal forget"
  unless fl.type == mkConst `Poincare4D.ActualOriginalMatrixForwardZero.originalMatrixForwardZeroLiteral do throwError "Changed entire old literal target type"
  liftIO <| IO.println "EXACT_ENTIRE_OLD_ORIGINAL_TARGET_AND_FULL_LITERAL_FORGET SAME_WITNESSES"
  let mut seen : Std.HashSet Name := {}
  let mut stack := producers ++ literals ++ #[`Poincare4D.ActualOriginalSignedMatrix.actual_original_signed_matrix_forget,`Poincare4D.ActualOriginalSignedMatrix.actual_original_signed_matrix_forget_literal]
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
  let required : Array Name := #[`Poincare4D.ActualOriginalSignedMatrix.originalSignedMatrixTarget_holds,`Poincare4D.ActualOriginalSignedMatrix.uniformSignedMatrixRowsProperty_of_forwardZero,`Poincare4D.ActualOriginalSignedMatrix.coherentEntries_of_physical,`Poincare4D.ActualOriginalSignedMatrix.originalPhysicalFamilyTarget_holds,`Poincare4D.ActualOriginalSignedMatrix.originalPhysicalRow,`Poincare4D.ActualNativeCoherentFixedGen.actual_native_coherent_fixed_gen,`Poincare4D.ActualOriginalMatrixForwardZero.actual_original_matrix_forward_zero,`Poincare4D.ActualOriginalMatrixForwardZero.nativeThreeMatrixReadProperty_entry_value,`Poincare4D.ActualRegularLevelOrientation.original_puncture_simply_connected,`Poincare4D.ActualRegularLevelOrientation.exists_actual_full_level_orientation_of_simply_connected,`Poincare4D.ActualAllStrataLocalTwoPair.targetGenerator_primitive,`Poincare4D.ActualRadialNativeSourceIdentity.actual_native_three_inverse_source_identity,`Poincare4D.ActualOriginalNativeReadZero.actual_native_three_zero_slice,`Poincare4D.ActualSmallNativeBeltBandShell.actual_small_native_belt_band_shell,`Poincare4D.ActualRadialNativeSourceIdentity.actual_radial_zero_source_identity]
  for n in required do
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  let suffixes : Array String := #["tube_incidence_parallel","euclideanSphereDegree_eq_of_homotopy","original_selected_family_sheet_identities","collapseHomotopy"]
  for suffix in suffixes do
    let actual := seen.toArray.filter fun n => n.toString.endsWith ("." ++ suffix)
    unless actual.size == 1 do throwError "Required actual supplier ambiguous or missing: {suffix}, {actual}"
    let n := actual[0]!
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  liftIO <| IO.println "SAME_ORIGINAL_REALIZATION_ENTIRE_OLD_MATRIX_NATIVE_RADIAL_ZERO_TUPLE_SAME_R2_RT_SHARED_ALPHA_B_ORIENTATION_ROW_COLUMN_SIGNS_BEFORE_ALL_PAIRS_NORMALS_TRUE_FORWARD_NATIVE_DEGREES_NO_VANISHING_OR_INVERTIBILITY_OR_FULL_THEOREM"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size+suffixes.size} EXACT_TARGETS 2 LITERALS 2 STD3 {allowed}"
