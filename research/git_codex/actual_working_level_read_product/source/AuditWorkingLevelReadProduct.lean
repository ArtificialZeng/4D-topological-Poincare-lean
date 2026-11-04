import WorkingLevelReadProductMain
import Lean
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualWorkingLevelReadProduct
theorem checked_raw : workingLevelReadProductTarget := actual_working_level_read_product
end Poincare4D.ActualWorkingLevelReadProduct

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`WorkingLevelReadProductTarget,`WorkingLevelReadProductCore,
    `WorkingLevelReadProductMain,`AuditWorkingLevelReadProduct]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditWorkingLevelReadProduct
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
  let producers : Array Name := #[
    `Poincare4D.ActualWorkingLevelReadProduct.actual_working_level_read_product]
  let targets : Array Name := #[
    `Poincare4D.ActualWorkingLevelReadProduct.workingLevelReadProductTarget]
  let literals : Array Name := #[
    `Poincare4D.ActualWorkingLevelReadProduct.actual_working_level_read_product_literal]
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
  let required : Array Name := #[
    `Poincare4D.ActualWorkingLevelReadProduct.workingLevelReadProductProperty_holds,
    `Poincare4D.ActualOriginalUpperLevelNormalProduct.upperLevelNormalProductProperty,
    `Poincare4D.ActualSameBandReadExtension.sameBandRetractionSpecification,
    `Poincare4D.RegularLevelSmoothTransport.SmoothTransportFamily.apply_flow,
    `Poincare4D.RegularLevelSmoothTransport.SmoothTransportFamily.maps,
    `Diffeomorph.toHomeomorph,
    `Homeomorph.subtype,
    `Homeomorph.symm_apply_apply,
    `Homeomorph.apply_symm_apply,
    `Homeomorph.isClosedEmbedding]
  for n in required do
    unless seen.contains n do throwError "Missing genuine supplier {n}"
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  let intrinsicSpecs : Array (Name × Array String) := #[
    (`Poincare4D.ActualWorkingLevelReadProduct.workingLevelReadProductProperty,
      #["upperSelectedPoint","closedCore","closedPositiveSphere","upperLevelInclusion","flow","maps"]),
    (`Poincare4D.ActualWorkingLevelReadProduct.workingLevelReadProductTarget,
      #["upperLevelNormalProductProperty","sameBandRetractionSpecification","workingLevelReadProductProperty","retract"])]
  for (n,ss) in intrinsicSpecs do
    let some (.defnInfo d) := env.find? n | throwError "Missing intrinsic definition {n}"
    let names := d.value.getUsedConstants
    for suffix in ss do
      unless names.any (fun k => k.toString.endsWith ("." ++ suffix)) do
        throwError "Wrong intrinsic construction {n}: missing {suffix}"
  liftIO <| IO.println "INTRINSIC_SAME_B_LEVEL_HOMEO_ALL_BETA_INVERSE_READ_WHOLE_FINITE_LOCUS_PRODUCT_SAME_PHYSICAL_SOURCE_ANGLES_FLOW_TIME_COMPLETE_FIBRES_CLOSED_EMBEDDINGS"
  liftIO <| IO.println "GENERIC_ACTUAL_PRIOR_PRODUCT_SAME_B_SPEC_PARTICULAR_EXTENDED_READ_ZERO_GAP_ALLOWED_TOP_ONLY_ORIGINAL_APPLICATION_PENDING_NO_SMOOTH_NATIVE_BELT_RADIUS_ROLE_COEFFICIENT_ZERO_WHITNEY"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS 1 LITERALS 1 STD3 {allowed}"
